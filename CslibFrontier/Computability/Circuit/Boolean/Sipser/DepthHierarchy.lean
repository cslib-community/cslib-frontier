/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.Circuit.Depth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
import CslibFrontier.Computability.Circuit.Boolean.Sipser.Switching
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.DNF
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-depth exponential Sipser lower bounds and the AC⁰ depth hierarchy

This file formalizes the strict depth hierarchy inside **AC⁰**: for every depth `d : ℕ`, there is
a language computable by linear-size unbounded fan-in circuits of depth `d + 1` (even counting
negations) that cannot be computed by any polynomial-size unbounded fan-in circuit of AND/OR depth
`d` (with negations free) [Sipser1983Borel], [Hastad1986], [Jukna2012], [AroraBarak09].

## Construction and lower bound

* `Cslib.Circuits.Boolean.Sipser.altTree`: bottom-up read-once alternating `AND`/`OR` trees with
  level fan-in list `w : List ℕ` (listed from bottom to top) and bottom polarity `botIsAnd`.
* `Cslib.Circuits.Boolean.Sipser.altTreeCircuit`: the canonical negation-free circuit of depth at
  most `w.length` and size at most `treeLeaves w` (when every fan-in is at least `2`).
* `Cslib.Circuits.Boolean.Sipser.sipserWidths`: the multi-stage width schedule for depth
  `d = h + 2` at security parameter `s`, built iteratively via `inflateWidths` so each stage
  satisfies the hypotheses of the block-projection switching lemma
  (`Cslib.Circuits.Boolean.Sipser.exists_blockValid_stage`).
* Multi-stage depth collapse (`two_pow_le_card_andOr_of_computes_sipser`,
  `two_pow_le_size_of_computes_sipser`, `two_rpow_le_size_of_computes_sipser`): for every `d ≥ 2`
  and `s ≥ 2`, any unbounded fan-in circuit of AND/OR depth at most `d - 1` computing the depth-`d`
  Sipser tree on `N = treeLeaves (sipserWidths s (d - 2))` inputs has at least `2 ^ s` AND/OR
  gates, yielding the explicit exponential lower bound
  `2 ^ (N ^ (1 / sipserExp (d - 2)) / sipserConst (d - 2)) ≤ C.size`, where
  `sipserExp h = 6 * 2 ^ h - 4`. As noted in
  `CslibFrontier/Computability/Circuit/Boolean/Sipser/Switching.lean`, using the unconditioned
  block-projection distribution gives exponent `1 / (6 * 2 ^ (d - 2) - 4)` rather than Håstad's
  `1 / (c * d)` [Hastad1986], while still yielding an unconditional exponential lower bound at
  every fixed depth `d` and the full strict AC⁰ depth hierarchy.

## Main definitions

* `Cslib.Circuits.Boolean.Sipser.treeLeaves`, `altTree`, `altTreeCircuit`: alternating read-once
  `AND`/`OR` trees and their canonical circuits.
* `Cslib.Circuits.Boolean.Sipser.inflateWidths`, `sipserWidths`, `sipserExp`, `sipserConst`: the
  Sipser width schedule and its explicit polynomial leaf-count parameters.
* `Cslib.Circuits.Boolean.Sipser.sipserSlice`, `sipserLang`: the depth-`d` Sipser language.
* `Cslib.Circuits.Boolean.AC0Depth`, `Cslib.Circuits.Boolean.AC0GateDepth`: the depth-`d` levels of
  AC⁰ (with negations free vs. counted).

## Main results

* `Cslib.Circuits.Boolean.Sipser.eval_altTreeCircuit`, `depth_altTreeCircuit_le`,
  `depthWith_altTreeCircuit_le`, `size_altTreeCircuit_le`: circuit upper bounds for alternating
  trees.
* `Cslib.Circuits.Boolean.Sipser.two_pow_le_card_andOr_of_computes_sipser`,
  `two_pow_le_size_of_computes_sipser`, `two_pow_le_size_of_computes_sipser_of_depth_le`,
  `two_rpow_le_size_of_computes_sipser`,
  `two_pow_le_card_andOr_of_computes_sipser_of_depthOne_shallow`,
  `two_pow_le_size_of_computes_sipser_of_depthOne_shallow`: exponential circuit size lower bounds
  for depth-`(d - 1)` circuits (and depth-`d` circuits with `s`-shallow depth-`≤ 1` gates)
  computing depth-`d` Sipser trees.
* `Cslib.Circuits.Boolean.iUnion_AC0GateDepth_eq_AC0`: `AC0` is the union of `AC0GateDepth d`.
* `Cslib.Circuits.Boolean.Sipser.sipserLang_mem_AC0GateDepth`, `sipserLang_notMem_AC0Depth`:
  separation of consecutive levels by the Sipser language.
* `Cslib.Circuits.Boolean.AC0Depth_ssubset_succ`,
  `Cslib.Circuits.Boolean.AC0GateDepth_ssubset_succ`,
  `Cslib.Circuits.Boolean.AC0Depth_ssubset_of_lt`,
  `Cslib.Circuits.Boolean.AC0GateDepth_ssubset_of_lt`: the strict AC⁰ depth hierarchy for all
  `d : ℕ`.

## References

* [M. Sipser, *Borel sets and circuit complexity*][Sipser1983Borel]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Circuits Cslib.DecisionTree Cslib.Logic.PL Finset

/-! ### Exact-depth AC⁰ hierarchy classes -/

/-- **`AC⁰_d` (AND/OR depth, negations free)**: languages decided, at every input length `n`, by
unbounded fan-in circuits of polynomially bounded size and AND/OR depth at most `d`. -/
@[expose] def AC0Depth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (L.slice n)) ∧
      C.depthWith Unbounded.andOrCost ≤ d ∧ C.size ≤ s n}

/-- **`AC⁰` at gate depth `d` (counting negations)**: languages decided, at every input length `n`,
by unbounded fan-in circuits of polynomially bounded size and gate depth at most `d`. -/
@[expose] def AC0GateDepth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (L.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ s n}

/-- Counting negations in depth gives a subset of the free-negation depth class. -/
theorem AC0GateDepth_subset_AC0Depth (d : ℕ) : AC0GateDepth d ⊆ AC0Depth d :=
  fun _ ⟨s, hs, hC⟩ => ⟨s, hs, fun n =>
    let ⟨C, hcomp, hdep, hsz⟩ := hC n
    ⟨C, hcomp, (C.depthWith_le_depth Unbounded.andOrCost_le_one).trans hdep, hsz⟩⟩

/-- `AC0Depth` is monotone in the depth bound. -/
theorem AC0Depth_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : AC0Depth d₁ ⊆ AC0Depth d₂ :=
  fun _ ⟨s, hs, hC⟩ => ⟨s, hs, fun n =>
    let ⟨C, hcomp, hdep, hsz⟩ := hC n
    ⟨C, hcomp, hdep.trans h, hsz⟩⟩

/-- `AC0GateDepth` is monotone in the depth bound. -/
theorem AC0GateDepth_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : AC0GateDepth d₁ ⊆ AC0GateDepth d₂ :=
  fun _ ⟨s, hs, hC⟩ => ⟨s, hs, fun n =>
    let ⟨C, hcomp, hdep, hsz⟩ := hC n
    ⟨C, hcomp, hdep.trans h, hsz⟩⟩

/-- Every exact gate-depth level lies inside `AC0`. -/
theorem AC0GateDepth_subset_AC0 (d : ℕ) : AC0GateDepth d ⊆ AC0 :=
  fun _ ⟨s, hs, hC⟩ => ConstDepth.mem_iff.2 ⟨d, s, hs, hC⟩

/-- **`AC0` is the union of its exact gate-depth levels.** -/
theorem iUnion_AC0GateDepth_eq_AC0 : (⋃ d, AC0GateDepth d) = AC0 :=
  Set.Subset.antisymm (Set.iUnion_subset AC0GateDepth_subset_AC0) fun _ hL =>
    let ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
    Set.mem_iUnion.2 ⟨d, s, hs, hC⟩

namespace Sipser

/-! ### Alternating read-once `AND`/`OR` trees -/

/-- Number of leaves of an alternating read-once tree whose level fan-ins from bottom to top are
given by `w`. -/
@[expose] def treeLeaves : List ℕ → ℕ
  | [] => 1
  | b :: ws => treeLeaves ws * b

/-- A single leaf tree has `1` leaf. -/
@[simp] theorem treeLeaves_nil : treeLeaves [] = 1 := rfl

/-- Adding a bottom layer of fan-in `b` multiplies the leaf count by `b`. -/
@[simp] theorem treeLeaves_cons (b : ℕ) (ws : List ℕ) :
    treeLeaves (b :: ws) = treeLeaves ws * b := rfl

/-- A list of `D` copies of fan-in `b` has `b ^ D` leaves. -/
theorem treeLeaves_replicate (D b : ℕ) : treeLeaves (List.replicate D b) = b ^ D := by
  induction D with
  | zero => rfl
  | succ D ih => simp only [List.replicate_succ, treeLeaves_cons, ih, pow_succ]

/-- If every level fan-in is positive, the tree has at least one leaf. -/
theorem treeLeaves_pos {w : List ℕ} (hw : ∀ b ∈ w, 1 ≤ b) : 1 ≤ treeLeaves w := by
  induction w with
  | nil => exact le_rfl
  | cons b ws ih =>
    have hb : 1 ≤ b := hw b List.mem_cons_self
    have hws : 1 ≤ treeLeaves ws := ih fun c hc => hw c (List.mem_cons_of_mem b hc)
    exact Nat.mul_pos hws hb

/-- Bottom-up alternating read-once `AND`/`OR` tree function with bottom polarity `botIsAnd`
(`true` for `AND`, `false` for `OR`) and level fan-ins `w` listed from bottom to top. -/
@[expose] def altTree (botIsAnd : Bool) : (w : List ℕ) → BitString (treeLeaves w) → Bool
  | [], x => x ⟨0, Nat.zero_lt_one⟩
  | b :: ws, x =>
    altTree (!botIsAnd) ws fun i =>
      if botIsAnd then decide (∀ j : Fin b, x (finProdFinEquiv (i, j)) = true)
      else decide (∃ j : Fin b, x (finProdFinEquiv (i, j)) = true)

/-- Canonical negation-free unbounded fan-in circuit computing `altTree botIsAnd w`. -/
@[expose] def altTreeCircuit (botIsAnd : Bool) :
    (w : List ℕ) → Circuit Unbounded.signature (treeLeaves w) 1
  | [] => Circuit.wiring Unbounded.signature fun _ => ⟨0, Nat.zero_lt_one⟩
  | b :: ws =>
    (altTreeCircuit (!botIsAnd) ws).comp
      (Circuit.pi fun i =>
        if botIsAnd then
          Circuit.oneGate (.and b) fun j => finProdFinEquiv (i, j)
        else
          Circuit.oneGate (.or b) fun j => finProdFinEquiv (i, j))

/-- `altTreeCircuit botIsAnd w` computes `altTree botIsAnd w`. -/
@[simp] theorem eval_altTreeCircuit (botIsAnd : Bool) (w : List ℕ)
    (x : BitString (treeLeaves w)) :
    (altTreeCircuit botIsAnd w).eval Unbounded.interpretation x 0 = altTree botIsAnd w x := by
  induction w generalizing botIsAnd with
  | nil => rfl
  | cons b ws ih =>
    rw [altTreeCircuit, Circuit.eval_comp, ih (!botIsAnd), Circuit.eval_pi]
    congr 1
    funext i
    cases botIsAnd <;> rfl

/-- `altTreeCircuit botIsAnd w` computes `single (altTree botIsAnd w)`. -/
theorem computes_altTreeCircuit (botIsAnd : Bool) (w : List ℕ) :
    (altTreeCircuit botIsAnd w).Computes Unbounded.interpretation
      (single (altTree botIsAnd w)) := fun x =>
  funext fun j => by
    rw [Subsingleton.elim j 0, eval_altTreeCircuit]
    rfl

/-- `altTreeCircuit botIsAnd w` has gate depth at most `w.length`. -/
theorem depth_altTreeCircuit_le (botIsAnd : Bool) (w : List ℕ) :
    (altTreeCircuit botIsAnd w).depth ≤ w.length := by
  induction w generalizing botIsAnd with
  | nil => simp [altTreeCircuit]
  | cons b ws ih =>
    rw [altTreeCircuit, List.length_cons]
    refine (Circuit.depth_comp_le _ _).trans ?_
    refine Nat.add_le_add (ih (!botIsAnd)) (Circuit.depth_pi_le _ fun _ => ?_)
    cases botIsAnd <;> simp

/-- `altTreeCircuit botIsAnd w` has AND/OR depth at most `w.length`. -/
theorem depthWith_altTreeCircuit_le (botIsAnd : Bool) (w : List ℕ) :
    (altTreeCircuit botIsAnd w).depthWith Unbounded.andOrCost ≤ w.length :=
  (Circuit.depthWith_le_depth Unbounded.andOrCost_le_one _).trans
    (depth_altTreeCircuit_le botIsAnd w)

/-- Exact gate count recurrence for `altTreeCircuit`. -/
@[simp] theorem size_altTreeCircuit_cons (botIsAnd : Bool) (b : ℕ) (ws : List ℕ) :
    (altTreeCircuit botIsAnd (b :: ws)).size =
      (altTreeCircuit (!botIsAnd) ws).size + treeLeaves ws := by
  cases botIsAnd <;>
    simp [altTreeCircuit, Circuit.size_comp, Circuit.size_pi, Nat.add_comm]

/-- Whenever every level fan-in is at least `2`, `altTreeCircuit` has at most `treeLeaves w`
gates (linear size). -/
theorem size_altTreeCircuit_le (botIsAnd : Bool) {w : List ℕ} (hw : ∀ b ∈ w, 2 ≤ b) :
    (altTreeCircuit botIsAnd w).size ≤ treeLeaves w := by
  induction w generalizing botIsAnd with
  | nil => simp [altTreeCircuit]
  | cons b ws ih =>
    have hb : 2 ≤ b := hw b List.mem_cons_self
    have hws := ih (!botIsAnd) fun c hc => hw c (List.mem_cons_of_mem b hc)
    rw [size_altTreeCircuit_cons, treeLeaves_cons]
    calc (altTreeCircuit (!botIsAnd) ws).size + treeLeaves ws
        ≤ treeLeaves ws + treeLeaves ws := Nat.add_le_add_right hws _
      _ = treeLeaves ws * 2 := by ring
      _ ≤ treeLeaves ws * b := Nat.mul_le_mul_left _ hb

/-- Transport `altTree` along an equality of width lists. -/
private theorem altTree_cast {botIsAnd : Bool} {w₁ w₂ : List ℕ} (hw : w₁ = w₂)
    (x : BitString (treeLeaves w₂)) :
    altTree botIsAnd w₁ (fun i => x (Fin.cast (congrArg treeLeaves hw) i)) =
      altTree botIsAnd w₂ x := by
  subst hw
  rfl

/-! ### Depth-2 base case: narrow DNFs cannot compute alternating depth-2 trees -/

/-- Explicit `Fin b × Fin a` form of a depth-2 alternating tree with bottom fan-in `a` and top
fan-in `b`. -/
private def altTreeTwo (botIsAnd : Bool) (a b : ℕ) (x : Fin b × Fin a → Bool) : Bool :=
  if botIsAnd then decide (∃ i : Fin b, ∀ j : Fin a, x (i, j) = true)
  else decide (∀ i : Fin b, ∃ j : Fin a, x (i, j) = true)

/-- Equivalence indexing the leaves of a depth-2 alternating tree `[a, b]` by `Fin b × Fin a`. -/
private def pairToTwoEquiv (a b : ℕ) : Fin b × Fin a ≃ Fin (treeLeaves [a, b]) where
  toFun p :=
    finProdFinEquiv (m := 1 * b) (n := a)
      (finProdFinEquiv (m := 1) (n := b) (⟨0, Nat.zero_lt_one⟩, p.1), p.2)
  invFun q :=
    (((finProdFinEquiv (m := 1) (n := b)).symm
      ((finProdFinEquiv (m := 1 * b) (n := a)).symm q).1).2,
     ((finProdFinEquiv (m := 1 * b) (n := a)).symm q).2)
  left_inv := fun ⟨i, j⟩ => by
    change (((finProdFinEquiv (m := 1) (n := b)).symm
      ((finProdFinEquiv (m := 1 * b) (n := a)).symm
        (finProdFinEquiv (m := 1 * b) (n := a)
          (finProdFinEquiv (m := 1) (n := b) (⟨0, Nat.zero_lt_one⟩, i), j))).1).2,
      ((finProdFinEquiv (m := 1 * b) (n := a)).symm
        (finProdFinEquiv (m := 1 * b) (n := a)
          (finProdFinEquiv (m := 1) (n := b) (⟨0, Nat.zero_lt_one⟩, i), j))).2) = (i, j)
    simp
  right_inv q := by
    have h1 : ((finProdFinEquiv (m := 1) (n := b)).symm
        ((finProdFinEquiv (m := 1 * b) (n := a)).symm q).1).1 = ⟨0, Nat.zero_lt_one⟩ :=
      Subsingleton.elim _ _
    change finProdFinEquiv (m := 1 * b) (n := a)
      (finProdFinEquiv (m := 1) (n := b)
        (⟨0, Nat.zero_lt_one⟩,
          ((finProdFinEquiv (m := 1) (n := b)).symm
            ((finProdFinEquiv (m := 1 * b) (n := a)).symm q).1).2),
        ((finProdFinEquiv (m := 1 * b) (n := a)).symm q).2) = q
    rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply, Prod.mk.eta]
    exact (finProdFinEquiv (m := 1 * b) (n := a)).apply_symm_apply q

/-- `altTree botIsAnd [a, b]` agrees with `altTreeTwo botIsAnd a b` via `pairToTwoEquiv`. -/
private theorem altTree_two_eq (botIsAnd : Bool) (a b : ℕ) (x : BitString (treeLeaves [a, b])) :
    altTree botIsAnd [a, b] x = altTreeTwo botIsAnd a b (x ∘ pairToTwoEquiv a b) := by
  rw [Bool.eq_iff_iff]
  cases botIsAnd <;>
    simp only [altTree, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      altTreeTwo, decide_eq_true_iff] <;>
    exact Iff.rfl

/-- Flipping all inputs and negating turns `altTreeTwo true` into `altTreeTwo false`. -/
private theorem altTreeTwo_false_eq (a b : ℕ) (x : Fin b × Fin a → Bool) :
    altTreeTwo false a b x = !altTreeTwo true a b (fun p => !x p) := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true']
  simp only [altTreeTwo, Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff,
    decide_eq_false_iff_not]
  push Not
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, by simp [hj]⟩
  · intro h i
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, by cases hx : x (i, j) <;> simp_all⟩

/-- Flipping the polarity of every literal in a DNF corresponds to complementing the input. -/
private def flipDNF {V : Type*} (D : DNF V) : DNF V :=
  D.map fun t => t.map fun l => (l.1, !l.2)

/-- Evaluating `flipDNF D` on `y` equals evaluating `D` on the bitwise complement
`fun v => !y v`. -/
private theorem eval_flipDNF {V : Type*} (D : DNF V) (y : V → Bool) :
    DNF.eval y (flipDNF D) = DNF.eval (fun v => !y v) D := by
  simp only [flipDNF, DNF.eval, Term.eval, List.any_map, List.all_map, Function.comp_def]
  congr 1
  funext t
  congr 1
  funext l
  simp only [Literal.eval]
  cases y l.1 <;> cases l.2 <;> rfl

/-- A DNF of width `< s` cannot compute `OR_b` of `AND_a`s (`altTreeTwo true a b`) along an
embedding when `1 ≤ s`, `s ≤ a`, `s ≤ b`. -/
private theorem not_forall_dnf_eval_eq_altTreeTwo_true {n a b s : ℕ}
    (hs : 1 ≤ s) (ha : s ≤ a) (hb : s ≤ b) (emb : Fin b × Fin a ↪ Fin n)
    {D : DNF (Fin n)} (hD : ∀ t ∈ D, t.length < s) :
    ¬ ∀ y : BitString n, DNF.eval y D = altTreeTwo true a b (y ∘ emb) := by
  intro h
  let i₀ : Fin b := ⟨0, by omega⟩
  let y : BitString n := fun v => decide (∃ j : Fin a, emb (i₀, j) = v)
  have hy_val : altTreeTwo true a b (y ∘ emb) = true := by
    simp only [altTreeTwo, ↓reduceIte, decide_eq_true_iff, Function.comp_apply]
    exact ⟨i₀, fun j => decide_eq_true_iff.2 ⟨j, rfl⟩⟩
  obtain ⟨t, ht, hty⟩ := (DNF.eval_eq_true_iff y D).1 ((h y).trans hy_val)
  have hlt : t.length < a := (hD t ht).trans_le ha
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin a, emb (i₀, j₀) ∉ t.map Prod.fst := by
    by_contra! hall
    have hcard : a ≤ (t.map Prod.fst).toFinset.card := by
      have hsub : univ.image (fun j : Fin a => emb (i₀, j)) ⊆ (t.map Prod.fst).toFinset := by
        intro v hv
        obtain ⟨j, -, rfl⟩ := mem_image.1 hv
        exact List.mem_toFinset.2 (hall j)
      have hinj : Function.Injective (fun j : Fin a => emb (i₀, j)) := fun j₁ j₂ heq =>
        (Prod.mk.inj (emb.injective heq)).2
      calc a = #(univ.image (fun j : Fin a => emb (i₀, j))) := by
              rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
        _ ≤ #(t.map Prod.fst).toFinset := card_le_card hsub
    have hle : (t.map Prod.fst).toFinset.card ≤ t.length :=
      (List.toFinset_card_le _).trans_eq (List.length_map _)
    omega
  let y' : BitString n := Function.update y (emb (i₀, j₀)) false
  have hty' : t.eval y' = true :=
    (Term.eval_update_of_forall_ne
      (fun l hl hli => hj₀ (List.mem_map.2 ⟨l, hl, hli⟩)) y false).trans hty
  have hD' : DNF.eval y' D = true := (DNF.eval_eq_true_iff y' D).2 ⟨t, ht, hty'⟩
  have hf' : altTreeTwo true a b (y' ∘ emb) = false := by
    simp only [altTreeTwo, ↓reduceIte, decide_eq_false_iff_not, Function.comp_apply, not_exists]
    intro i hi
    by_cases hi0 : i = i₀
    · subst hi0
      have := hi j₀
      simp [y'] at this
    · have := hi ⟨0, by omega⟩
      have hne : emb (i, ⟨0, by omega⟩) ≠ emb (i₀, j₀) := fun heq =>
        hi0 (Prod.mk.inj (emb.injective heq)).1
      simp only [y', Function.update_of_ne hne, y, decide_eq_true_eq] at this
      obtain ⟨j', hj'⟩ := this
      exact hi0 (Prod.mk.inj (emb.injective hj')).1.symm
  rw [h y', hf'] at hD'
  exact Bool.false_ne_true hD'

/-- A DNF of width `< s` cannot compute the negation of `OR_b` of `AND_a`s along an embedding when
`1 ≤ s`, `s ≤ a`, `s ≤ b`. -/
private theorem not_forall_dnf_eval_eq_not_altTreeTwo_true {n a b s : ℕ}
    (hs : 1 ≤ s) (ha : s ≤ a) (hb : s ≤ b) (emb : Fin b × Fin a ↪ Fin n)
    {D : DNF (Fin n)} (hD : ∀ t ∈ D, t.length < s) :
    ¬ ∀ y : BitString n, DNF.eval y D = !altTreeTwo true a b (y ∘ emb) := by
  intro h
  let y : BitString n := fun _ => false
  have hy_val : (!altTreeTwo true a b (y ∘ emb)) = true := by
    rw [Bool.not_eq_true']
    simp only [altTreeTwo, ↓reduceIte, decide_eq_false_iff_not, Function.comp_apply, y, not_exists]
    intro i hi
    exact Bool.false_ne_true (hi ⟨0, by omega⟩)
  obtain ⟨t, ht, hty⟩ := (DNF.eval_eq_true_iff y D).1 ((h y).trans hy_val)
  have hlt : t.length < b := (hD t ht).trans_le hb
  let touched : Finset (Fin b) :=
    (t.filterMap fun l => Function.extend emb (fun p => some p.1) (fun _ => none) l.1).toFinset
  have hcard : #touched ≤ t.length :=
    (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin b, i₀ ∉ touched := by
    by_contra! hall
    have hsub : (univ : Finset (Fin b)) ⊆ touched := fun i _ => hall i
    have := (card_le_card hsub).trans hcard
    simp only [card_univ, Fintype.card_fin] at this
    omega
  let y' : BitString n := fun v => decide (∃ j : Fin a, emb (i₀, j) = v)
  have hty' : t.eval y' = true := by
    rw [Term.eval_eq_true_iff] at hty ⊢
    intro l hl
    have hl_false : y' l.1 = false := by
      simp only [y', decide_eq_false_iff_not, not_exists]
      intro j hj
      apply hi₀
      refine List.mem_toFinset.2 (List.mem_filterMap.2 ⟨l, hl, ?_⟩)
      rw [← hj, emb.injective.extend_apply]
    exact hl_false.trans (hty l hl)
  have hD' : DNF.eval y' D = true := (DNF.eval_eq_true_iff y' D).2 ⟨t, ht, hty'⟩
  have hf' : (!altTreeTwo true a b (y' ∘ emb)) = false := by
    rw [Bool.not_eq_false']
    simp only [altTreeTwo, ↓reduceIte, decide_eq_true_iff, Function.comp_apply]
    exact ⟨i₀, fun j => decide_eq_true_iff.2 ⟨j, rfl⟩⟩
  rw [h y', hf'] at hD'
  exact Bool.false_ne_true hD'

/-- A DNF of width `< s` cannot compute `altTree botIsAnd [a, b]` (up to negation) along an
embedding when `1 ≤ s`, `s ≤ a`, `s ≤ b`. -/
private theorem not_forall_dnf_eval_eq_altTree_two_bne {n a b s : ℕ}
    (botIsAnd : Bool) (hs : 1 ≤ s) (ha : s ≤ a) (hb : s ≤ b)
    (emb : Fin (treeLeaves [a, b]) ↪ Fin n) {D : DNF (Fin n)} (hD : ∀ t ∈ D, t.length < s)
    (c : Bool) :
    ¬ ∀ y : BitString n, DNF.eval y D = (altTree botIsAnd [a, b] (y ∘ emb) != c) := by
  let emb₂ : Fin b × Fin a ↪ Fin n := (pairToTwoEquiv a b).toEmbedding.trans emb
  intro h
  have h2 : ∀ y : BitString n, DNF.eval y D = (altTreeTwo botIsAnd a b (y ∘ emb₂) != c) := by
    intro y
    rw [h y, altTree_two_eq]
    rfl
  cases botIsAnd with
  | true =>
    cases c with
    | false =>
      exact not_forall_dnf_eval_eq_altTreeTwo_true hs ha hb emb₂ hD fun y => by
        simpa [Bool.bne_false] using h2 y
    | true =>
      exact not_forall_dnf_eval_eq_not_altTreeTwo_true hs ha hb emb₂ hD fun y => by
        simpa [Bool.bne_true] using h2 y
  | false =>
    have hflip_len : ∀ t ∈ flipDNF D, t.length < s := fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      rw [List.length_map]
      exact hD t₀ ht₀
    cases c with
    | false =>
      refine not_forall_dnf_eval_eq_not_altTreeTwo_true hs ha hb emb₂ hflip_len fun y => ?_
      rw [eval_flipDNF, h2 (fun v => !y v), Bool.bne_false, altTreeTwo_false_eq]
      congr 2
      funext p
      simp [Function.comp_apply]
    | true =>
      refine not_forall_dnf_eval_eq_altTreeTwo_true hs ha hb emb₂ hflip_len fun y => ?_
      rw [eval_flipDNF, h2 (fun v => !y v), Bool.bne_true, altTreeTwo_false_eq, Bool.not_not]
      congr 1
      funext p
      simp [Function.comp_apply]

/-- Every input coordinate under a partial assignment `ρ` is represented by a DNF of width `≤ 1`. -/
private theorem exists_dnf_width_le_one_of_fill {n : ℕ} (ρ : PartialAssignment (Fin n))
    (i : Fin n) :
    ∃ D : DNF (Fin n), (∀ t ∈ D, t.length ≤ 1) ∧ ∀ y : BitString n, DNF.eval y D = ρ.fill y i := by
  cases hρi : ρ i with
  | none =>
    refine ⟨[[(i, true)]], ?_, fun y => ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      simp
    · rw [PartialAssignment.fill_of_eq_none hρi]
      simp [DNF.eval, Term.eval, Literal.eval]
  | some val =>
    cases val with
    | false =>
      exact ⟨[], fun _ ht => by simp at ht, fun y => by
        rw [PartialAssignment.fill_of_eq_some hρi]
        rfl⟩
    | true =>
      refine ⟨[[]], ?_, fun y => ?_⟩
      · intro t ht
        simp only [List.mem_singleton] at ht
        subst ht
        simp
      · rw [PartialAssignment.fill_of_eq_some hρi]
        rfl

/-- Under a restriction `ρ` making every gate of AND/OR depth at most `j` `s`-shallow, no wire of
AND/OR depth at most `j + 1` computes `altTree botIsAnd [a, b]` on `emb` (up to negation) when
`2 ≤ s`, `s ≤ a`, `s ≤ b`. -/
private theorem not_forall_trace_fill_eq_altTree_two_bne {n g s a b j : ℕ}
    {p : Program Unbounded.signature n g} {ρ : PartialAssignment (Fin n)}
    (botIsAnd : Bool) (hs : 2 ≤ s) (ha : s ≤ a) (hb : s ≤ b)
    (emb : Fin (treeLeaves [a, b]) ↪ Fin n)
    (h : ∀ k, p.depthsWith Unbounded.andOrCost k ≤ j →
      Shallow s ρ fun x => p.eval Unbounded.interpretation x k)
    (w : Wire n g) (hw : p.wireDepthsWith Unbounded.andOrCost w ≤ j + 1) (c : Bool) :
    ¬ ∀ y : BitString n,
      p.trace Unbounded.interpretation (ρ.fill y) w = (altTree botIsAnd [a, b] (y ∘ emb) != c) := by
  refine p.wire_induction (P := fun w => p.wireDepthsWith Unbounded.andOrCost w ≤ j + 1 → ∀ c,
    ¬ ∀ y : BitString n, p.trace Unbounded.interpretation (ρ.fill y) w =
      (altTree botIsAnd [a, b] (y ∘ emb) != c)) ?_ ?_ w hw c
  · intro i _ c hi
    obtain ⟨D, hD, heval⟩ := exists_dnf_width_le_one_of_fill ρ i
    refine not_forall_dnf_eval_eq_altTree_two_bne botIsAnd (by omega) ha hb emb
      (fun t ht => (hD t ht).trans_lt (by omega)) c fun y => ?_
    exact (heval y).trans (hi y)
  · intro k ih hk c hk'
    by_cases hop : (p.lines k).op = .not
    · refine ih ⟨0, by simp [hop]⟩ ((Nat.le_add_right _ _).trans
        ((p.wireDepthsWith_lines_add_le Unbounded.andOrCost k _).trans hk)) (!c) fun y => ?_
      have hy := ((p.trace_gate Unbounded.interpretation (ρ.fill y) k).trans
        (Unbounded.interpretation_of_op_eq_not hop
          (p.trace Unbounded.interpretation (ρ.fill y)))).symm.trans (hk' y)
      revert hy
      cases p.trace Unbounded.interpretation (ρ.fill y) ((p.lines k).wires ⟨0, by simp [hop]⟩) <;>
        cases altTree botIsAnd [a, b] (y ∘ emb) <;> cases c <;> simp
    · have hargs : ∀ idx,
          Shallow s ρ fun x => p.trace Unbounded.interpretation x ((p.lines k).wires idx) :=
        fun idx => by
          have hlt := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k idx
          rw [Unbounded.andOrCost_eq_one_of_ne_not hop] at hlt
          cases hw' : (p.lines k).wires idx with
          | input v => exact shallow_proj hs ρ v
          | gate k' =>
            rw [hw', Program.wireDepthsWith_gateWire] at hlt
            have hk'le : p.depthsWith Unbounded.andOrCost k ≤ j + 1 := hk
            exact h k' (by omega)
      obtain ⟨D, b', hD, heval⟩ := Unbounded.exists_dnf_of_shallow hop hargs
      refine not_forall_dnf_eval_eq_altTree_two_bne botIsAnd (by omega) ha hb emb
        (fun t ht => (hD t ht).1) (c != b') fun y => ?_
      rw [heval y]
      refine (congrArg (· != b')
        ((p.lines_eval Unbounded.interpretation (ρ.fill y) k).trans (hk' y))).trans ?_
      cases altTree botIsAnd [a, b] (y ∘ emb) <;> cases c <;> cases b' <;> rfl

/-! ### Sipser width schedule and single-stage depth collapse -/

/-- Inflate a width list `w₀ :: rest` by prepending a new bottom layer of fan-in `4 * r` and
multiplying `w₀` by `gSize = 32 * s * (Nat.log 2 (4 * R) + 1)`, where `R = treeLeaves (w₀ :: rest)`
and `r = R * gSize`. -/
@[expose] def inflateWidths (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | w₀ :: rest =>
    let R := treeLeaves (w₀ :: rest)
    let gSize := 32 * s * (Nat.log 2 (4 * R) + 1)
    let r := R * gSize
    (4 * r) :: (w₀ * gSize) :: rest

/-- Width schedule (from bottom to top) for the depth-`(h + 2)` Sipser alternating tree at security
parameter `s`. -/
@[expose] def sipserWidths (s : ℕ) : ℕ → List ℕ
  | 0 => [s, s]
  | h + 1 => inflateWidths s (sipserWidths s h)

/-- `sipserWidths s h` has length `h + 2`. -/
@[simp] theorem length_sipserWidths (s h : ℕ) : (sipserWidths s h).length = h + 2 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases hw : sipserWidths s h with
    | nil => simp [hw] at ih
    | cons w₀ rest =>
      rw [hw, List.length_cons] at ih
      simp only [sipserWidths, hw, inflateWidths, List.length_cons]
      omega

/-- Every fan-in in `sipserWidths s h` is at least `2` when `2 ≤ s`. -/
theorem two_le_mem_sipserWidths {s : ℕ} (hs : 2 ≤ s) (h : ℕ) :
    ∀ b ∈ sipserWidths s h, 2 ≤ b := by
  induction h with
  | zero =>
    intro b hb
    simp only [sipserWidths, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact hs
  | succ h ih =>
    cases hw : sipserWidths s h with
    | nil =>
      have := length_sipserWidths s h
      simp [hw] at this
    | cons w₀ rest =>
      rw [hw] at ih
      have hw1 : ∀ c ∈ w₀ :: rest, 1 ≤ c := fun c hc => le_trans (by decide) (ih c hc)
      have hR : 1 ≤ treeLeaves (w₀ :: rest) := treeLeaves_pos hw1
      have hw0 : 2 ≤ w₀ := ih w₀ List.mem_cons_self
      intro b hb
      simp only [sipserWidths, hw, inflateWidths, List.mem_cons] at hb
      rcases hb with rfl | rfl | hrest
      · have hg : 1 ≤ 32 * s * (Nat.log 2 (4 * treeLeaves (w₀ :: rest)) + 1) :=
          Nat.mul_pos (by omega) (Nat.succ_pos _)
        have hr : 1 ≤ treeLeaves (w₀ :: rest) *
            (32 * s * (Nat.log 2 (4 * treeLeaves (w₀ :: rest)) + 1)) := Nat.mul_pos hR hg
        omega
      · have hg : 1 ≤ 32 * s * (Nat.log 2 (4 * treeLeaves (w₀ :: rest)) + 1) :=
          Nat.mul_pos (by omega) (Nat.succ_pos _)
        exact le_trans hw0 (Nat.le_mul_of_pos_right w₀ hg)
      · exact ih b (List.mem_cons_of_mem w₀ hrest)

/-- Exact recurrence for the leaf count of `sipserWidths s (h + 1)`. -/
theorem treeLeaves_sipserWidths_succ (s h : ℕ) :
    treeLeaves (sipserWidths s (h + 1)) =
      4 * (treeLeaves (sipserWidths s h) *
        (32 * s * (Nat.log 2 (4 * treeLeaves (sipserWidths s h)) + 1))) ^ 2 := by
  cases hw : sipserWidths s h with
  | nil =>
    have := length_sipserWidths s h
    simp [hw] at this
  | cons w₀ rest =>
    simp only [sipserWidths, hw, inflateWidths, treeLeaves_cons]
    ring

/-- At `s = 0`, `sipserWidths 0 h` has `0` leaves. -/
@[simp] theorem treeLeaves_sipserWidths_zero (h : ℕ) : treeLeaves (sipserWidths 0 h) = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [treeLeaves_sipserWidths_succ, ih]

/-- The leaf count of `sipserWidths s h` is at least `1` whenever `1 ≤ s`. -/
theorem treeLeaves_sipserWidths_pos {s : ℕ} (hs : 1 ≤ s) (h : ℕ) :
    1 ≤ treeLeaves (sipserWidths s h) := by
  induction h with
  | zero =>
    simp only [sipserWidths, treeLeaves_cons, treeLeaves_nil, one_mul]
    exact Nat.mul_pos hs hs
  | succ h ih =>
    rw [treeLeaves_sipserWidths_succ]
    have hg : 1 ≤ 32 * s * (Nat.log 2 (4 * treeLeaves (sipserWidths s h)) + 1) :=
      Nat.mul_pos (by omega) (Nat.succ_pos _)
    have hr : 1 ≤ treeLeaves (sipserWidths s h) *
        (32 * s * (Nat.log 2 (4 * treeLeaves (sipserWidths s h)) + 1)) := Nat.mul_pos ih hg
    have hr2 : 1 ≤ (treeLeaves (sipserWidths s h) *
        (32 * s * (Nat.log 2 (4 * treeLeaves (sipserWidths s h)) + 1))) ^ 2 :=
      Nat.pow_pos hr
    omega

/-- The leaf count `s ↦ treeLeaves (sipserWidths s h)` is strictly increasing on `ℕ`. -/
theorem strictMono_treeLeaves_sipserWidths (h : ℕ) :
    StrictMono fun s => treeLeaves (sipserWidths s h) := by
  induction h with
  | zero =>
    intro s₁ s₂ hlt
    simp only [sipserWidths, treeLeaves_cons, treeLeaves_nil, one_mul]
    exact Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  | succ h ih =>
    intro s₁ s₂ hlt
    dsimp only
    rcases Nat.eq_zero_or_pos s₁ with rfl | hs₁
    · rw [treeLeaves_sipserWidths_zero]
      exact treeLeaves_sipserWidths_pos hlt (h + 1)
    rw [treeLeaves_sipserWidths_succ, treeLeaves_sipserWidths_succ]
    have hRlt : treeLeaves (sipserWidths s₁ h) < treeLeaves (sipserWidths s₂ h) := ih hlt
    have hlog : Nat.log 2 (4 * treeLeaves (sipserWidths s₁ h)) ≤
        Nat.log 2 (4 * treeLeaves (sipserWidths s₂ h)) :=
      Nat.log_mono_right (Nat.mul_le_mul_left 4 hRlt.le)
    have hglt : 32 * s₁ * (Nat.log 2 (4 * treeLeaves (sipserWidths s₁ h)) + 1) <
        32 * s₂ * (Nat.log 2 (4 * treeLeaves (sipserWidths s₂ h)) + 1) := by
      calc 32 * s₁ * (Nat.log 2 (4 * treeLeaves (sipserWidths s₁ h)) + 1)
          < 32 * s₂ * (Nat.log 2 (4 * treeLeaves (sipserWidths s₁ h)) + 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos _)
        _ ≤ 32 * s₂ * (Nat.log 2 (4 * treeLeaves (sipserWidths s₂ h)) + 1) :=
            Nat.mul_le_mul_left _ (by omega)
    have hrlt : treeLeaves (sipserWidths s₁ h) *
          (32 * s₁ * (Nat.log 2 (4 * treeLeaves (sipserWidths s₁ h)) + 1)) <
        treeLeaves (sipserWidths s₂ h) *
          (32 * s₂ * (Nat.log 2 (4 * treeLeaves (sipserWidths s₂ h)) + 1)) :=
      Nat.mul_lt_mul_of_lt_of_lt hRlt hglt
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hrlt (by decide)) (by decide)

/-- For every fixed `h`, the Sipser leaf count `s ↦ treeLeaves (sipserWidths s h)` is polynomially
bounded in `s`. -/
theorem polynomiallyBounded_treeLeaves_sipserWidths (h : ℕ) :
    PolynomiallyBounded fun s => treeLeaves (sipserWidths s h) := by
  induction h with
  | zero =>
    have heq : (fun s => treeLeaves (sipserWidths s 0)) = fun s => 1 * s * s := by
      funext s
      simp [sipserWidths]
    rw [heq]
    fun_prop
  | succ h ih =>
    have heq : (fun s => treeLeaves (sipserWidths s (h + 1))) = fun s =>
        4 * (treeLeaves (sipserWidths s h) *
          (32 * s * (Nat.log 2 (4 * treeLeaves (sipserWidths s h)) + 1))) ^ 2 := by
      funext s
      exact treeLeaves_sipserWidths_succ s h
    rw [heq]
    fun_prop

/-- Exponent `6 * 2 ^ h - 4` in the explicit polynomial leaf-count bound for `sipserWidths s h`. -/
@[expose] def sipserExp (h : ℕ) : ℕ :=
  6 * 2 ^ h - 4

/-- Explicit constant `A_h` such that
`treeLeaves (sipserWidths s h) ≤ (sipserConst h * s) ^ sipserExp h` for all `s`. -/
@[expose] def sipserConst : ℕ → ℕ
  | 0 => 1
  | h + 1 => 32 * (3 + sipserExp h * sipserConst h)

/-- `sipserExp h ≥ 2` for every `h`. -/
theorem two_le_sipserExp (h : ℕ) : 2 ≤ sipserExp h := by
  have : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
  dsimp only [sipserExp]
  omega

/-- `sipserConst h ≥ 1` for every `h`. -/
theorem one_le_sipserConst (h : ℕ) : 1 ≤ sipserConst h := by
  cases h with
  | zero => exact le_rfl
  | succ h =>
    dsimp only [sipserConst]
    omega

/-- Logarithmic upper bound used in the inductive leaf-count estimate for `sipserWidths`. -/
private theorem log_four_mul_succ_le_of_le_pow {R A s E : ℕ} (hs : 1 ≤ s) (hR1 : 1 ≤ R)
    (hR : R ≤ (A * s) ^ E) :
    Nat.log 2 (4 * R) + 1 ≤ (3 + E * A) * s := by
  have hR_pow : R ≤ 2 ^ (E * A * s) := by
    calc R ≤ (A * s) ^ E := hR
      _ ≤ (2 ^ (A * s)) ^ E := Nat.pow_le_pow_left Nat.lt_two_pow_self.le E
      _ = 2 ^ (E * A * s) := by
          rw [← pow_mul]
          congr 1
          ring
  have h4R_lt : 4 * R < 2 ^ (3 + E * A * s) := by
    calc 4 * R ≤ 4 * 2 ^ (E * A * s) := Nat.mul_le_mul_left 4 hR_pow
      _ < 2 ^ 3 * 2 ^ (E * A * s) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2 ^ (3 + E * A * s) := (pow_add 2 3 (E * A * s)).symm
  have hlog_lt : Nat.log 2 (4 * R) < 3 + E * A * s :=
    Nat.log_lt_of_lt_pow (by omega) h4R_lt
  have h3 : 3 + E * A * s ≤ (3 + E * A) * s := by
    rw [Nat.add_mul]
    have : 3 ≤ 3 * s := by omega
    linarith [mul_assoc E A s]
  omega

/-- Explicit polynomial upper bound on the leaf count of `sipserWidths s h` for every `s : ℕ`. -/
theorem treeLeaves_sipserWidths_le (s h : ℕ) :
    treeLeaves (sipserWidths s h) ≤ (sipserConst h * s) ^ sipserExp h := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  induction h with
  | zero =>
    simp [sipserWidths, sipserConst, sipserExp, sq]
  | succ h ih =>
    set R := treeLeaves (sipserWidths s h)
    set E := sipserExp h
    set A := sipserConst h
    set B := sipserConst (h + 1)
    have hE2 : 2 ≤ E := two_le_sipserExp h
    have hR1 : 1 ≤ R := treeLeaves_sipserWidths_pos hs h
    have hlog : Nat.log 2 (4 * R) + 1 ≤ (3 + E * A) * s :=
      log_four_mul_succ_le_of_le_pow hs hR1 ih
    have hg_le : 32 * s * (Nat.log 2 (4 * R) + 1) ≤ B * s ^ 2 := by
      calc 32 * s * (Nat.log 2 (4 * R) + 1)
          ≤ 32 * s * ((3 + E * A) * s) := Nat.mul_le_mul_left _ hlog
        _ = B * s ^ 2 := by
            dsimp only [B, sipserConst]
            ring
    have h2_le_B : 2 ≤ B := by
      dsimp only [B, sipserConst]
      omega
    have hA_le_B : A ≤ B := by
      have h1 : A ≤ E * A := Nat.le_mul_of_pos_left A (by omega)
      have h2 : E * A ≤ B := by
        dsimp only [B, sipserConst, E, A]
        omega
      exact h1.trans h2
    have hhalf : 2 * (R * (32 * s * (Nat.log 2 (4 * R) + 1))) ≤ (B * s) ^ (E + 2) := by
      calc 2 * (R * (32 * s * (Nat.log 2 (4 * R) + 1)))
          ≤ 2 * ((A * s) ^ E * (B * s ^ 2)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul ih hg_le)
        _ = (2 * A ^ E * B) * s ^ (E + 2) := by
            rw [mul_pow, pow_add]
            ring
        _ ≤ (B * B ^ E * B) * s ^ (E + 2) :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right B (Nat.mul_le_mul h2_le_B (Nat.pow_le_pow_left hA_le_B E)))
        _ = (B * s) ^ (E + 2) := by
            rw [mul_pow, pow_add]
            ring
    have hEsucc : sipserExp (h + 1) = (E + 2) * 2 := by
      have : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
      dsimp only [E, sipserExp]
      rw [pow_succ]
      omega
    rw [treeLeaves_sipserWidths_succ, hEsucc, pow_mul]
    calc 4 * (R * (32 * s * (Nat.log 2 (4 * R) + 1))) ^ 2
        = (2 * (R * (32 * s * (Nat.log 2 (4 * R) + 1)))) ^ 2 := by ring
      _ ≤ ((B * s) ^ (E + 2)) ^ 2 := Nat.pow_le_pow_left hhalf 2

/-- Precomposing an embedding by an equivalence does not change the image of `univ`. -/
private theorem image_equiv_trans_emb {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (e : α ≃ β) (emb : β ↪ γ) :
    univ.image (e.toEmbedding.trans emb) = univ.image emb := by
  ext v
  simp only [mem_image, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨a, h⟩ => ⟨e a, h⟩,
    fun ⟨b, h⟩ => ⟨e.symm b, (congrArg emb (e.apply_symm_apply b)).trans h⟩⟩

/-- `liftBlock` is monotone with respect to `PartialAssignment.Extends`. -/
private theorem liftBlock_extends_of_extends {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} {σ σ' : PartialAssignment (Fin r × Fin m)}
    (h : σ'.Extends σ) :
    (liftBlock ρ emb σ').Extends (liftBlock ρ emb σ) := by
  intro i c hi
  by_cases hex : ∃ ij, emb ij = i
  · obtain ⟨ij, rfl⟩ := hex
    rw [liftBlock_apply_emb] at hi ⊢
    exact h ij c hi
  · have hnot : ∀ ij, emb ij ≠ i := not_exists.1 hex
    rw [liftBlock_apply_notMem _ _ _ hnot] at hi ⊢
    exact hi

/-- Extend a block-valid restriction `σ` by fixing every free coordinate outside the chosen
surviving pairs `(iSurv a, kSurv a)` to the killing polarity `!botIsAnd`. -/
private noncomputable def killNonSurviving {r m R : ℕ} (botIsAnd : Bool)
    (σ : PartialAssignment (Fin r × Fin m)) (iSurv : Fin R → Fin r) (kSurv : Fin R → Fin m) :
    PartialAssignment (Fin r × Fin m) := fun q =>
  if ∃ a : Fin R, q = (iSurv a, kSurv a) then none
  else match σ q with
    | some c => some c
    | none => some (!botIsAnd)

private theorem killNonSurviving_extends {r m R : ℕ} (botIsAnd : Bool)
    {σ : PartialAssignment (Fin r × Fin m)} {iSurv : Fin R → Fin r} {kSurv : Fin R → Fin m}
    (hkSurv_none : ∀ a, σ (iSurv a, kSurv a) = none) :
    (killNonSurviving botIsAnd σ iSurv kSurv).Extends σ := by
  intro q c hq
  have hnot : ¬ ∃ a : Fin R, q = (iSurv a, kSurv a) := by
    rintro ⟨a, rfl⟩
    rw [hkSurv_none a] at hq
    exact Option.some_ne_none c hq.symm
  simp only [killNonSurviving, hnot, ↓reduceIte, hq]

private theorem killNonSurviving_free {r m R : ℕ} (botIsAnd : Bool)
    (σ : PartialAssignment (Fin r × Fin m)) (iSurv : Fin R → Fin r) (kSurv : Fin R → Fin m) :
    (killNonSurviving botIsAnd σ iSurv kSurv).free =
      univ.image (fun a : Fin R => (iSurv a, kSurv a)) := by
  ext q
  simp only [PartialAssignment.mem_free, mem_image, mem_univ, true_and]
  constructor
  · intro hq
    by_cases hex : ∃ a : Fin R, q = (iSurv a, kSurv a)
    · obtain ⟨a, rfl⟩ := hex
      exact ⟨a, rfl⟩
    · simp only [killNonSurviving, hex, ↓reduceIte] at hq
      cases hσq : σ q <;> simp [hσq] at hq
  · rintro ⟨a, rfl⟩
    have hex : ∃ a' : Fin R, (iSurv a, kSurv a) = (iSurv a', kSurv a') := ⟨a, rfl⟩
    simp only [killNonSurviving, hex, ↓reduceIte]

/-- Evaluate a single bottom-level block gate under a filled partial assignment `σ'`. -/
private def blockGateEval {r m : ℕ} (botIsAnd : Bool) (σ' : PartialAssignment (Fin r × Fin m))
    (z : Fin r × Fin m → Bool) (i : Fin r) : Bool :=
  if botIsAnd then decide (∀ j : Fin m, σ'.fill z (i, j) = true)
  else decide (∃ j : Fin m, σ'.fill z (i, j) = true)

/-- On a surviving block `iSurv a`, the bottom block gate reduces to the single free variable
`z (iSurv a, kSurv a)`. -/
private theorem blockGateEval_surv {r m R : ℕ} (botIsAnd : Bool)
    {σ : PartialAssignment (Fin r × Fin m)} {iSurv : Fin R → Fin r} {kSurv : Fin R → Fin m}
    (hkSurv_none : ∀ a, σ (iSurv a, kSurv a) = none)
    (hkSurv_other : ∀ a, ∀ j : Fin m, j ≠ kSurv a → σ (iSurv a, j) = some botIsAnd)
    (z : Fin r × Fin m → Bool) (a : Fin R) :
    blockGateEval botIsAnd (killNonSurviving botIsAnd σ iSurv kSurv) z (iSurv a) =
      z (iSurv a, kSurv a) := by
  set σ' := killNonSurviving botIsAnd σ iSurv kSurv
  have hnone : σ' (iSurv a, kSurv a) = none := by
    have hex : ∃ a' : Fin R, (iSurv a, kSurv a) = (iSurv a', kSurv a') := ⟨a, rfl⟩
    simp only [σ', killNonSurviving, hex, ↓reduceIte]
  have hother : ∀ j : Fin m, j ≠ kSurv a → σ' (iSurv a, j) = some botIsAnd := fun j hj =>
    killNonSurviving_extends botIsAnd hkSurv_none (iSurv a, j) botIsAnd (hkSurv_other a j hj)
  cases hbot : botIsAnd with
  | true =>
    simp only [blockGateEval, ↓reduceIte]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro hall
      simpa [PartialAssignment.fill_of_eq_none hnone] using hall (kSurv a)
    · intro hz j
      by_cases hj : j = kSurv a
      · subst hj
        rwa [PartialAssignment.fill_of_eq_none hnone]
      · rw [PartialAssignment.fill_of_eq_some (hother j hj), hbot]
  | false =>
    simp only [blockGateEval, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hjk : j = kSurv a
      · subst hjk
        rwa [PartialAssignment.fill_of_eq_none hnone] at hj
      · rw [PartialAssignment.fill_of_eq_some (hother j hjk), hbot] at hj
        exact absurd hj Bool.false_ne_true
    · intro hz
      exact ⟨kSurv a, by rwa [PartialAssignment.fill_of_eq_none hnone]⟩

/-- On every non-surviving block `i ∉ range iSurv`, the bottom block gate evaluates to
`!botIsAnd`. -/
private theorem blockGateEval_dead {r m R : ℕ} (botIsAnd : Bool)
    {σ : PartialAssignment (Fin r × Fin m)} {iSurv : Fin R → Fin r} {kSurv : Fin R → Fin m}
    (hvalid : IsBlockValid botIsAnd σ) (hnotNeutral : ∀ i : Fin r, ¬ IsAllNeutral botIsAnd σ i)
    (hkSurv_none : ∀ a, σ (iSurv a, kSurv a) = none) (z : Fin r × Fin m → Bool)
    {i : Fin r} (hdead : ∀ a : Fin R, i ≠ iSurv a) :
    blockGateEval botIsAnd (killNonSurviving botIsAnd σ iSurv kSurv) z i = !botIsAnd := by
  set σ' := killNonSurviving botIsAnd σ iSurv kSurv
  have hex_kill : ∃ k : Fin m, σ' (i, k) = some (!botIsAnd) := by
    by_cases halive : IsAliveBlock σ i
    · obtain ⟨k, hk⟩ := halive
      refine ⟨k, ?_⟩
      have hnot : ¬ ∃ a : Fin R, (i, k) = (iSurv a, kSurv a) := by
        rintro ⟨a, ha⟩
        exact hdead a (Prod.mk.inj ha).1
      simp only [σ', killNonSurviving, hnot, ↓reduceIte, hk]
    · obtain ⟨k, hk, -⟩ :=
        hvalid.eq_some_not_of_not_allNeutral_not_alive (hnotNeutral i) halive
      exact ⟨k, killNonSurviving_extends botIsAnd hkSurv_none (i, k) (!botIsAnd) hk⟩
  obtain ⟨k, hk⟩ := hex_kill
  cases hbot : botIsAnd with
  | true =>
    simp only [blockGateEval, ↓reduceIte, Bool.not_true, decide_eq_false_iff_not]
    intro hall
    have hk' := hall k
    rw [PartialAssignment.fill_of_eq_some hk, hbot] at hk'
    exact Bool.false_ne_true hk'
  | false =>
    simp only [blockGateEval, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      decide_eq_true_eq]
    refine ⟨k, ?_⟩
    rw [PartialAssignment.fill_of_eq_some hk, hbot]
    rfl

/-- Equivalence grouping the `treeLeaves ((w₀ * gSize) :: rest)` blocks into
`treeLeaves (w₀ :: rest)` groups of size `gSize`. -/
private abbrev stageGroupEquiv (w₀ gSize : ℕ) (rest : List ℕ) :
    Fin (treeLeaves rest * w₀) × Fin gSize ≃ Fin (treeLeaves rest * (w₀ * gSize)) :=
  ((finProdFinEquiv (m := treeLeaves rest) (n := w₀)).symm.prodCongr (Equiv.refl (Fin gSize))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (finProdFinEquiv (m := w₀) (n := gSize))).trans
        (finProdFinEquiv (m := treeLeaves rest) (n := w₀ * gSize))))

/-- Value of the bottom block gate at group position `(u, v, t)` under `killNonSurviving`:
reduces to the surviving input when `t = tSurv`, and to the killing constant `!botIsAnd`
otherwise. -/
private theorem blockGateEval_group_eq {n w₀ gSize m : ℕ} (botIsAnd : Bool)
    (rest : List ℕ) {emb : Fin (treeLeaves (m :: (w₀ * gSize) :: rest)) ↪ Fin n}
    {σ : PartialAssignment (Fin (treeLeaves ((w₀ * gSize) :: rest)) × Fin m)}
    (hvalid : IsBlockValid botIsAnd σ)
    (hnotNeutral : ∀ i, ¬ IsAllNeutral botIsAnd σ i)
    (tSurv : Fin (treeLeaves (w₀ :: rest)) → Fin gSize)
    (kSurv : Fin (treeLeaves (w₀ :: rest)) → Fin m)
    (hkSurv_none : ∀ a, σ (stageGroupEquiv w₀ gSize rest (a, tSurv a), kSurv a) = none)
    (hkSurv_other : ∀ a j, j ≠ kSurv a →
      σ (stageGroupEquiv w₀ gSize rest (a, tSurv a), j) = some botIsAnd)
    (x : BitString n) (u : Fin (treeLeaves rest)) (v : Fin w₀) (t : Fin gSize) :
    let eBlocks := stageGroupEquiv w₀ gSize rest
    let iSurv : Fin (treeLeaves (w₀ :: rest)) → Fin (treeLeaves ((w₀ * gSize) :: rest)) :=
      fun a => eBlocks (a, tSurv a)
    let embBlock : Fin (treeLeaves ((w₀ * gSize) :: rest)) × Fin m ↪ Fin n :=
      finProdFinEquiv.toEmbedding.trans emb
    let eUV : Fin (treeLeaves rest) × Fin w₀ ≃ Fin (treeLeaves rest * w₀) := finProdFinEquiv
    let eVT : Fin w₀ × Fin gSize ≃ Fin (w₀ * gSize) := finProdFinEquiv
    blockGateEval botIsAnd (killNonSurviving botIsAnd σ iSurv kSurv) (x ∘ embBlock)
        (finProdFinEquiv (u, eVT (v, t))) =
      if t = tSurv (eUV (u, v)) then x (embBlock (iSurv (eUV (u, v)), kSurv (eUV (u, v))))
      else !botIsAnd := by
  intro eBlocks iSurv embBlock eUV eVT
  have hidx : finProdFinEquiv (u, eVT (v, t)) = eBlocks (eUV (u, v), t) := by
    simp [eBlocks, eUV, eVT]
  rw [hidx]
  by_cases ht : t = tSurv (eUV (u, v))
  · subst ht
    simp only [↓reduceIte]
    exact blockGateEval_surv botIsAnd hkSurv_none hkSurv_other (x ∘ embBlock) (eUV (u, v))
  · simp only [ht, ↓reduceIte]
    refine blockGateEval_dead botIsAnd hvalid hnotNeutral hkSurv_none (x ∘ embBlock)
      fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := Prod.mk.inj (eBlocks.injective ha)
    exact ht (ha1 ▸ ha2)

/-- Under `killNonSurviving`, two bottom layers of `altTree botIsAnd (m :: (w₀ * gSize) :: rest)`
collapse to one layer of `altTree (!botIsAnd) (w₀ :: rest)`. -/
private theorem altTree_collapse_two_layers {n w₀ gSize m : ℕ} (botIsAnd : Bool)
    (rest : List ℕ) {ρ : PartialAssignment (Fin n)}
    {emb : Fin (treeLeaves (m :: (w₀ * gSize) :: rest)) ↪ Fin n}
    {σ : PartialAssignment (Fin (treeLeaves ((w₀ * gSize) :: rest)) × Fin m)}
    (hvalid : IsBlockValid botIsAnd σ)
    (hnotNeutral : ∀ i, ¬ IsAllNeutral botIsAnd σ i)
    (tSurv : Fin (treeLeaves (w₀ :: rest)) → Fin gSize)
    (kSurv : Fin (treeLeaves (w₀ :: rest)) → Fin m)
    (hkSurv_none : ∀ a, σ (stageGroupEquiv w₀ gSize rest (a, tSurv a), kSurv a) = none)
    (hkSurv_other : ∀ a j, j ≠ kSurv a →
      σ (stageGroupEquiv w₀ gSize rest (a, tSurv a), j) = some botIsAnd)
    (x : BitString n) :
    let eBlocks := stageGroupEquiv w₀ gSize rest
    let iSurv : Fin (treeLeaves (w₀ :: rest)) → Fin (treeLeaves ((w₀ * gSize) :: rest)) :=
      fun a => eBlocks (a, tSurv a)
    let embBlock : Fin (treeLeaves ((w₀ * gSize) :: rest)) × Fin m ↪ Fin n :=
      finProdFinEquiv.toEmbedding.trans emb
    let ρ' := liftBlock ρ embBlock (killNonSurviving botIsAnd σ iSurv kSurv)
    altTree botIsAnd (m :: (w₀ * gSize) :: rest) (fun q => (ρ'.fill x) (emb q)) =
      altTree (!botIsAnd) (w₀ :: rest) (fun a => x (embBlock (iSurv a, kSurv a))) := by
  intro eBlocks iSurv embBlock ρ'
  let σ' := killNonSurviving botIsAnd σ iSurv kSurv
  simp only [altTree, Bool.not_not]
  congr 1
  funext u
  let eUV : Fin (treeLeaves rest) × Fin w₀ ≃ Fin (treeLeaves rest * w₀) := finProdFinEquiv
  let eVT : Fin w₀ × Fin gSize ≃ Fin (w₀ * gSize) := finProdFinEquiv
  have heval_vt (v : Fin w₀) (t : Fin gSize) :
      blockGateEval botIsAnd σ' (x ∘ embBlock) (finProdFinEquiv (u, eVT (v, t))) =
        if t = tSurv (eUV (u, v)) then x (embBlock (iSurv (eUV (u, v)), kSurv (eUV (u, v))))
        else !botIsAnd :=
    blockGateEval_group_eq botIsAnd rest (emb := emb) hvalid hnotNeutral tSurv kSurv
      hkSurv_none hkSurv_other x u v t
  have hbot_eq (w : Fin (w₀ * gSize)) :
      (if botIsAnd then
          decide (∀ j : Fin m,
            (ρ'.fill x) (emb (finProdFinEquiv (finProdFinEquiv (u, w), j))) = true)
        else
          decide (∃ j : Fin m,
            (ρ'.fill x) (emb (finProdFinEquiv (finProdFinEquiv (u, w), j))) = true)) =
        blockGateEval botIsAnd σ' (x ∘ embBlock) (finProdFinEquiv (u, w)) := by
    have hfill (j : Fin m) :
        (ρ'.fill x) (emb (finProdFinEquiv (finProdFinEquiv (u, w), j))) =
          σ'.fill (x ∘ embBlock) (finProdFinEquiv (u, w), j) :=
      fill_liftBlock_apply_emb ρ embBlock σ' x (finProdFinEquiv (u, w), j)
    simp only [blockGateEval, hfill]
  cases hbot : botIsAnd with
  | true =>
    simp only [hbot, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbot_eq heval_vt ⊢
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨⟨v, t⟩, rfl⟩ := eVT.surjective w
      rw [hbot_eq, heval_vt] at hw
      split_ifs at hw with ht
      exact ⟨v, hw⟩
    · rintro ⟨v, hv⟩
      refine ⟨eVT (v, tSurv (eUV (u, v))), ?_⟩
      rw [hbot_eq, heval_vt, ite_eq_left rfl]
      exact hv
  | false =>
    simp only [hbot, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hbot_eq heval_vt ⊢
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro hall v
      have hv := hall (eVT (v, tSurv (eUV (u, v))))
      rw [hbot_eq, heval_vt, ite_eq_left rfl] at hv
      exact hv
    · intro hall w
      obtain ⟨⟨v, t⟩, rfl⟩ := eVT.surjective w
      rw [hbot_eq, heval_vt]
      split_ifs with ht
      · exact hall v
      · rfl

/-- Single-stage collapse of `inflateWidths s (w₀ :: rest)` to `w₀ :: rest` while advancing
`Shallow s` from AND/OR depth `j` to `j + 1`. -/
private theorem exists_next_stage_of_inflateWidths {n g s j : ℕ}
    {p : Program Unbounded.signature n g} (hs : 2 ≤ s)
    (hsize : #{idx | (p.lines idx).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost idx = j + 1} ≤
      2 ^ s)
    (botIsAnd : Bool) (w₀ : ℕ) (rest : List ℕ)
    {ρ : PartialAssignment (Fin n)}
    {emb : Fin (treeLeaves (inflateWidths s (w₀ :: rest))) ↪ Fin n}
    (hfree : ρ.free = univ.image emb)
    (hgood : ∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j →
      Shallow s ρ fun x => p.eval Unbounded.interpretation x idx) :
    ∃ (ρ' : PartialAssignment (Fin n)) (emb' : Fin (treeLeaves (w₀ :: rest)) ↪ Fin n),
      ρ'.Extends ρ ∧
      ρ'.free = univ.image emb' ∧
      (∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 →
        Shallow s ρ' fun x => p.eval Unbounded.interpretation x idx) ∧
      (∀ x : BitString n,
        altTree botIsAnd (inflateWidths s (w₀ :: rest)) (fun q => (ρ'.fill x) (emb q)) =
          altTree (!botIsAnd) (w₀ :: rest) (fun a => x (emb' a))) := by
  let R := treeLeaves (w₀ :: rest)
  let b := Nat.log 2 (4 * R) + 1
  let Q := 16 * s
  let gSize := 32 * s * b
  let r := treeLeaves ((w₀ * gSize) :: rest)
  let m := 4 * (R * gSize)
  have hr_eq : r = R * gSize := by
    dsimp only [r, R, treeLeaves]
    ring
  let embBlock : Fin r × Fin m ↪ Fin n := finProdFinEquiv.toEmbedding.trans emb
  have hfree_block : ρ.free = univ.image embBlock :=
    hfree.trans (image_equiv_trans_emb finProdFinEquiv emb).symm
  let eBlocks : Fin R × Fin gSize ≃ Fin r := stageGroupEquiv w₀ gSize rest
  let G : Fin R → Finset (Fin r) := fun a => univ.image fun t : Fin gSize => eBlocks (a, t)
  have hG : ∀ a, #(G a) = 2 * Q * b := fun a => by
    have hinj : Function.Injective (fun t : Fin gSize => eBlocks (a, t)) := fun _ _ h =>
      (Prod.mk.inj (eBlocks.injective h)).2
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    dsimp only [gSize, Q]
    ring
  obtain ⟨σ, hvalid, hnotNeutral, hsurv, hshallow⟩ :=
    exists_blockValid_stage (k := s - 1) (Q := Q) (b := b) hfree_block botIsAnd
      (by omega) (by omega) hG
      (fun idx hidx => by
        rw [Nat.sub_add_cancel (by omega)]
        exact hgood idx hidx)
      (Nat.mul_le_mul_left 16 (Nat.sub_le s 1)) hsize (by rw [hr_eq])
      (Nat.lt_pow_succ_log_self one_lt_two (4 * R))
  have hsurv_t : ∀ a : Fin R, ∃ t : Fin gSize, IsAliveBlock σ (eBlocks (a, t)) := fun a => by
    obtain ⟨i, hi, halive⟩ := hsurv a
    obtain ⟨t, -, rfl⟩ := mem_image.1 hi
    exact ⟨t, halive⟩
  choose tSurv htSurv using hsurv_t
  let iSurv : Fin R → Fin r := fun a => eBlocks (a, tSurv a)
  have hiSurv_inj : Function.Injective iSurv := fun _ _ h =>
    (Prod.mk.inj (eBlocks.injective h)).1
  choose kSurv hkSurv_none hkSurv_other using fun a =>
    hvalid.exists_unique_free_of_alive (htSurv a)
  let σ' := killNonSurviving botIsAnd σ iSurv kSurv
  let ρ' : PartialAssignment (Fin n) := liftBlock ρ embBlock σ'
  let emb' : Fin R ↪ Fin n :=
    ⟨fun a => embBlock (iSurv a, kSurv a), fun _ _ h =>
      hiSurv_inj (Prod.mk.inj (embBlock.injective h)).1⟩
  refine ⟨ρ', emb',
    extends_liftBlock (fun ij => hfree_block ▸ mem_image_of_mem embBlock (mem_univ ij)) σ',
    ?_,
    fun idx hidx =>
      (hshallow idx hidx).mono (liftBlock_extends_of_extends
        (killNonSurviving_extends botIsAnd hkSurv_none)),
    fun x => altTree_collapse_two_layers botIsAnd rest hvalid hnotNeutral tSurv kSurv
      hkSurv_none hkSurv_other x⟩
  rw [free_liftBlock hfree_block σ', killNonSurviving_free, Finset.image_image]
  rfl

/-! ### Multi-stage depth collapse and exponential circuit lower bounds -/

/-- Multi-stage induction collapsing `sipserWidths s h` down to `[s, s]` across `h` stages. -/
private theorem exists_restriction_sipser {n g s : ℕ} (hs : 2 ≤ s)
    {p : Program Unbounded.signature n g}
    (hsize : #{idx | (p.lines idx).op ≠ .not} ≤ 2 ^ s) :
    ∀ (h j : ℕ) (botIsAnd : Bool) (ρ : PartialAssignment (Fin n))
      (emb : Fin (treeLeaves (sipserWidths s h)) ↪ Fin n),
      ρ.free = univ.image emb →
      (∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j →
        Shallow s ρ fun x => p.eval Unbounded.interpretation x idx) →
      ∃ (ρ' : PartialAssignment (Fin n)) (emb' : Fin (treeLeaves [s, s]) ↪ Fin n)
        (bot' : Bool),
        ρ'.Extends ρ ∧
        ρ'.free = univ.image emb' ∧
        (∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + h →
          Shallow s ρ' fun x => p.eval Unbounded.interpretation x idx) ∧
        (∀ x : BitString n,
          altTree botIsAnd (sipserWidths s h) (fun q => (ρ'.fill x) (emb q)) =
            altTree bot' [s, s] (fun q => x (emb' q))) := by
  intro h
  induction h with
  | zero =>
    intro j botIsAnd ρ emb hfree hgood
    refine ⟨ρ, emb, botIsAnd, PartialAssignment.Extends.refl ρ, hfree,
      by simpa only [Nat.add_zero] using hgood, fun x => ?_⟩
    congr 1
    funext q
    have hqfree : emb q ∈ ρ.free := hfree ▸ mem_image_of_mem emb (mem_univ q)
    exact PartialAssignment.fill_of_eq_none (PartialAssignment.mem_free.1 hqfree) x
  | succ h ih =>
    intro j botIsAnd ρ emb hfree hgood
    have hstage_size :
        #{idx | (p.lines idx).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost idx = j + 1} ≤
          2 ^ s :=
      (card_le_card fun idx hidx =>
        mem_filter.2 ⟨mem_univ idx, (mem_filter.1 hidx).2.1⟩).trans hsize
    cases hw : sipserWidths s h with
    | nil =>
      have := length_sipserWidths s h
      simp [hw] at this
    | cons w₀ rest =>
      have hsucc : sipserWidths s (h + 1) = inflateWidths s (w₀ :: rest) := by
        simp only [sipserWidths, hw]
      let emb₁ : Fin (treeLeaves (inflateWidths s (w₀ :: rest))) ↪ Fin n :=
        (finCongr (congrArg treeLeaves hsucc.symm)).toEmbedding.trans emb
      have hfree₁ : ρ.free = univ.image emb₁ :=
        hfree.trans (image_equiv_trans_emb _ emb).symm
      obtain ⟨ρ₁, emb₂, hρ₁_ext, hρ₁_free, hρ₁_good, hρ₁_tree⟩ :=
        exists_next_stage_of_inflateWidths hs hstage_size botIsAnd w₀ rest hfree₁ hgood
      let emb₂' : Fin (treeLeaves (sipserWidths s h)) ↪ Fin n :=
        (finCongr (congrArg treeLeaves hw)).toEmbedding.trans emb₂
      have hfree₂ : ρ₁.free = univ.image emb₂' :=
        hρ₁_free.trans (image_equiv_trans_emb _ emb₂).symm
      obtain ⟨ρ', emb', bot', hρ'_ext, hρ'_free, hρ'_good, hρ'_tree⟩ :=
        ih (j + 1) (!botIsAnd) ρ₁ emb₂' hfree₂ hρ₁_good
      refine ⟨ρ', emb', bot', hρ'_ext.trans hρ₁_ext, hρ'_free,
        fun idx hidx => hρ'_good idx (by omega), fun x => ?_⟩
      calc altTree botIsAnd (sipserWidths s (h + 1)) (fun q => (ρ'.fill x) (emb q))
          = altTree botIsAnd (inflateWidths s (w₀ :: rest)) (fun q => (ρ'.fill x) (emb₁ q)) :=
              (altTree_cast hsucc.symm _).symm
        _ = altTree botIsAnd (inflateWidths s (w₀ :: rest))
              (fun q => (ρ₁.fill (ρ'.fill x)) (emb₁ q)) := by
              simp only [PartialAssignment.fill_fill_of_extends hρ'_ext]
        _ = altTree (!botIsAnd) (w₀ :: rest) (fun a => (ρ'.fill x) (emb₂ a)) :=
              hρ₁_tree (ρ'.fill x)
        _ = altTree (!botIsAnd) (sipserWidths s h) (fun a => (ρ'.fill x) (emb₂' a)) :=
              (altTree_cast hw _).symm
        _ = altTree bot' [s, s] (fun q => x (emb' q)) := hρ'_tree x

/-- Unified multi-stage lower bound starting from any base depth `j` whose gates are `s`-shallow
under `PartialAssignment.empty`. -/
private theorem two_pow_le_card_andOr_of_computes_sipser_of_shallow {d s j : ℕ}
    (hd : 2 ≤ d) (hs : 2 ≤ s) (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ j + (d - 1))
    (hgood : ∀ idx, C.program.depthsWith Unbounded.andOrCost idx ≤ j →
      Shallow s PartialAssignment.empty fun x =>
        C.program.eval Unbounded.interpretation x idx) :
    2 ^ s ≤ #{idx | (C.program.lines idx).op ≠ .not} := by
  by_contra! hlt
  have hfree0 : (PartialAssignment.empty :
      PartialAssignment (Fin (treeLeaves (sipserWidths s (d - 2))))).free =
      univ.image (Function.Embedding.refl _) := by
    ext q
    simp
  obtain ⟨ρ', emb', bot', -, -, hgood', htree'⟩ :=
    exists_restriction_sipser hs hlt.le (d - 2) j botIsAnd
      PartialAssignment.empty (Function.Embedding.refl _) hfree0 hgood
  have hwdepth :
      C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ (j + (d - 2)) + 1 := by
    have := (C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hdepth
    omega
  refine not_forall_trace_fill_eq_altTree_two_bne bot' hs le_rfl le_rfl emb'
    (fun idx hidx => hgood' idx hidx) (C.outputs 0) hwdepth false fun y => ?_
  have hcomp := congrFun (hC (ρ'.fill y)) 0
  simp only [Circuit.eval, single, Bool.bne_false] at hcomp ⊢
  exact hcomp.trans (htree' y)

/-- **Block-switching exponential lower bound for Sipser trees** (counting AND/OR gates): for
`d ≥ 2` and `s ≥ 2`, any unbounded fan-in circuit of AND/OR depth at most `d - 1` computing the
depth-`d` inflated Sipser tree `altTree botIsAnd (sipserWidths s (d - 2))` has at least `2 ^ s`
AND/OR gates [Sipser1983Borel], [Jukna2012]. Note that `sipserWidths s (d - 2)` has
`N ≤ (C_d * s) ^ (6 * 2 ^ (d - 2) - 4)` leaves under unconditioned block projections (rather than
Håstad's `2 ^ Ω(N ^ (1 / (d - 1)))` bound [Hastad1986]). -/
theorem two_pow_le_card_andOr_of_computes_sipser {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ d - 1) :
    2 ^ s ≤ #{idx | (C.program.lines idx).op ≠ .not} :=
  two_pow_le_card_andOr_of_computes_sipser_of_shallow hd hs botIsAnd hC (by omega)
    fun idx hidx =>
      (Unbounded.shallow_two_trace_of_wireDepthsWith_eq_zero _ (.gate idx)
        (Nat.le_zero.1 hidx)).of_le hs

/-- **Block-switching exponential lower bound for Sipser trees** (counting all gates): for `d ≥ 2`
and `s ≥ 2`, any unbounded fan-in circuit of AND/OR depth at most `d - 1` computing the depth-`d`
inflated Sipser tree `altTree botIsAnd (sipserWidths s (d - 2))` has at least `2 ^ s` gates. -/
theorem two_pow_le_size_of_computes_sipser {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ d - 1) :
    2 ^ s ≤ C.size :=
  (two_pow_le_card_andOr_of_computes_sipser hd hs botIsAnd hC hdepth).trans
    ((card_filter_le _ _).trans (by simp))

/-- **Block-switching exponential lower bound for depth-`d` circuits with `s`-shallow depth-`1`
gates** (counting AND/OR gates), after [Sipser1983Borel] and [Hastad1986]: for `d ≥ 2` and
`s ≥ 2`, if every gate of AND/OR depth at most `1` is already `s`-shallow under
`PartialAssignment.empty` (for instance, bottom fan-in `< s`), then any unbounded fan-in circuit of
AND/OR depth at most `d` computing the depth-`d` inflated Sipser tree
`altTree botIsAnd (sipserWidths s (d - 2))` has at least `2 ^ s` AND/OR gates. As in
`two_pow_le_card_andOr_of_computes_sipser`, `sipserWidths s (d - 2)` has
`N ≤ (C_d * s) ^ (6 * 2 ^ (d - 2) - 4)` leaves under unconditioned block projections (giving a
`2 ^ Ω(N ^ (2 ^ (-Θ(d))))` size bound rather than Håstad's `2 ^ Ω(N ^ (1 / (d - 1)))` bound). -/
theorem two_pow_le_card_andOr_of_computes_sipser_of_depthOne_shallow {d s : ℕ}
    (hd : 2 ≤ d) (hs : 2 ≤ s) (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ d)
    (hdepth1 : ∀ idx, C.program.depthsWith Unbounded.andOrCost idx ≤ 1 →
      Shallow s PartialAssignment.empty fun x =>
        C.program.eval Unbounded.interpretation x idx) :
    2 ^ s ≤ #{idx | (C.program.lines idx).op ≠ .not} :=
  two_pow_le_card_andOr_of_computes_sipser_of_shallow hd hs botIsAnd hC (by omega) hdepth1

/-- **Block-switching exponential lower bound for depth-`d` circuits with `s`-shallow depth-`1`
gates** (counting all gates). -/
theorem two_pow_le_size_of_computes_sipser_of_depthOne_shallow {d s : ℕ}
    (hd : 2 ≤ d) (hs : 2 ≤ s) (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ d)
    (hdepth1 : ∀ idx, C.program.depthsWith Unbounded.andOrCost idx ≤ 1 →
      Shallow s PartialAssignment.empty fun x =>
        C.program.eval Unbounded.interpretation x idx) :
    2 ^ s ≤ C.size :=
  (two_pow_le_card_andOr_of_computes_sipser_of_depthOne_shallow hd hs botIsAnd hC hdepth
    hdepth1).trans ((card_filter_le _ _).trans (by simp))

/-- **Block-switching exponential lower bound for Sipser trees**, counting negations in depth. -/
theorem two_pow_le_size_of_computes_sipser_of_depth_le {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depth ≤ d - 1) :
    2 ^ s ≤ C.size :=
  two_pow_le_size_of_computes_sipser hd hs botIsAnd hC
    ((C.depthWith_le_depth Unbounded.andOrCost_le_one).trans hdepth)

/-- Converting the Sipser parameter `s` to a stretched-exponential lower bound in the leaf count
`N = treeLeaves (sipserWidths s h)`: `2 ^ (N ^ (1 / sipserExp h) / sipserConst h) ≤ 2 ^ s`. -/
theorem two_rpow_treeLeaves_le_two_pow (s h : ℕ) :
    (2 : ℝ) ^
      ((treeLeaves (sipserWidths s h) : ℝ) ^ ((sipserExp h : ℝ)⁻¹) / sipserConst h) ≤
      ((2 ^ s : ℕ) : ℝ) := by
  let N := treeLeaves (sipserWidths s h)
  let E := sipserExp h
  let A := sipserConst h
  have hE0 : E ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) (two_le_sipserExp h))
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.2 (one_le_sipserConst h)
  have hN_le : (N : ℝ) ≤ ((A * s : ℕ) : ℝ) ^ E := by
    exact_mod_cast treeLeaves_sipserWidths_le s h
  have hroot : (N : ℝ) ^ ((E : ℝ)⁻¹) ≤ (A : ℝ) * (s : ℝ) := by
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by positivity : (0 : ℝ) ≤ (E : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg (A * s)) hE0] at hpow
    simpa [Nat.cast_mul] using hpow
  have hexp : (N : ℝ) ^ ((E : ℝ)⁻¹) / (A : ℝ) ≤ (s : ℝ) :=
    (div_le_iff₀ hApos).2 (by linarith)
  calc (2 : ℝ) ^ ((N : ℝ) ^ ((E : ℝ)⁻¹) / (A : ℝ))
      ≤ (2 : ℝ) ^ (s : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ s : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        norm_cast

/-- **Fixed-depth explicit `2 ^ (N ^ (1 / (6 * 2 ^ (d - 2) - 4)) / C_d)` lower bound (`Real.rpow`
form):** for every `d ≥ 2` and `s ≥ 2`, any unbounded fan-in circuit of AND/OR depth at most `d - 1`
computing the depth-`d` inflated Sipser tree on `N = treeLeaves (sipserWidths s (d - 2))` inputs has
size at least `2 ^ (N ^ (1 / sipserExp (d - 2)) / sipserConst (d - 2))`, where
`sipserExp (d - 2) = 6 * 2 ^ (d - 2) - 4` (giving an unconditional exponential lower bound at every
fixed depth `d`, with exponent `2 ^ (-Θ(d))` rather than Håstad's `1 / (d - 1)` [Hastad1986]). -/
theorem two_rpow_le_size_of_computes_sipser {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ d - 1) :
    (2 : ℝ) ^
      ((treeLeaves (sipserWidths s (d - 2)) : ℝ) ^ ((sipserExp (d - 2) : ℝ)⁻¹) /
        sipserConst (d - 2)) ≤ C.size :=
  (two_rpow_treeLeaves_le_two_pow s (d - 2)).trans (by
    exact_mod_cast two_pow_le_size_of_computes_sipser hd hs botIsAnd hC hdepth)

/-! ### Sipser languages and separation of AC⁰ depth levels -/

open scoped Classical in
/-- Slice function of the depth-`(h + 2)` Sipser language: evaluates
`altTree true (sipserWidths s h)` at the unique `s ≥ 2` with
`treeLeaves (sipserWidths s h) = n`, and returns `false` on all other input lengths. -/
@[expose] noncomputable def sipserSlice (h n : ℕ) (x : BitString n) : Bool :=
  if hn : ∃ s, 2 ≤ s ∧ treeLeaves (sipserWidths s h) = n then
    altTree true (sipserWidths (Classical.choose hn) h)
      (fun i => x (Fin.cast (Classical.choose_spec hn).2 i))
  else
    false

/-- On the canonical Sipser input length `treeLeaves (sipserWidths s h)` (`s ≥ 2`), `sipserSlice`
evaluates `altTree true (sipserWidths s h)`. -/
theorem sipserSlice_treeLeaves {s : ℕ} (hs : 2 ≤ s) (h : ℕ)
    (x : BitString (treeLeaves (sipserWidths s h))) :
    sipserSlice h (treeLeaves (sipserWidths s h)) x = altTree true (sipserWidths s h) x := by
  have hex : ∃ s', 2 ≤ s' ∧ treeLeaves (sipserWidths s' h) = treeLeaves (sipserWidths s h) :=
    ⟨s, hs, rfl⟩
  rw [sipserSlice, dite_eq_left hex]
  have heq : Classical.choose hex = s :=
    (strictMono_treeLeaves_sipserWidths h).injective (Classical.choose_spec hex).2
  exact altTree_cast (congrArg (fun k => sipserWidths k h) heq) x

/-- The depth-`d` Sipser language (`d ≥ 2`), separating `AC0Depth (d - 1)` from `AC0GateDepth d`. -/
@[expose] noncomputable def sipserLang (d : ℕ) : Language Bool :=
  Language.ofSlices (sipserSlice (d - 2))

/-- For every `d ≥ 2`, `sipserLang d` is in `AC0GateDepth d` (with linear-size circuits). -/
theorem sipserLang_mem_AC0GateDepth {d : ℕ} (hd : 2 ≤ d) : sipserLang d ∈ AC0GateDepth d := by
  refine ⟨fun n => n + 1, by fun_prop, fun n => ?_⟩
  by_cases hn : ∃ s, 2 ≤ s ∧ treeLeaves (sipserWidths s (d - 2)) = n
  · obtain ⟨s, hs, rfl⟩ := hn
    refine ⟨altTreeCircuit true (sipserWidths s (d - 2)), fun x => ?_, ?_, ?_⟩
    · funext j
      rw [Subsingleton.elim j 0, eval_altTreeCircuit]
      simp only [single, sipserLang, Language.slice_ofSlices, sipserSlice_treeLeaves hs]
    · exact (depth_altTreeCircuit_le true _).trans (by
        rw [length_sipserWidths]
        omega)
    · exact (size_altTreeCircuit_le true (two_le_mem_sipserWidths hs (d - 2))).trans
        (Nat.le_succ _)
  · refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, fun x => ?_, ?_, ?_⟩
    · funext j
      simp only [Unbounded.eval_constCircuit, single, sipserLang, Language.slice_ofSlices,
        sipserSlice, dite_eq_right hn]
    · exact (Unbounded.depth_constCircuit_le false).trans (by omega)
    · simp only [Unbounded.size_constCircuit]
      omega

/-- For every `d ≥ 2`, `sipserLang d` is in `AC0Depth d`. -/
private theorem sipserLang_mem_AC0Depth {d : ℕ} (hd : 2 ≤ d) : sipserLang d ∈ AC0Depth d :=
  AC0GateDepth_subset_AC0Depth d (sipserLang_mem_AC0GateDepth hd)

/-- For every `d ≥ 1`, `sipserLang (d + 1)` is NOT in `AC0Depth d`. -/
theorem sipserLang_notMem_AC0Depth {d : ℕ} (hd : 1 ≤ d) : sipserLang (d + 1) ∉ AC0Depth d := by
  obtain ⟨h, rfl⟩ : ∃ h, d = h + 1 := ⟨d - 1, by omega⟩
  intro hmem
  obtain ⟨size, hsize, hC⟩ := hmem
  have hN : PolynomiallyBounded fun s => treeLeaves (sipserWidths s h) :=
    polynomiallyBounded_treeLeaves_sipserWidths h
  have hpoly : PolynomiallyBounded fun s => size (treeLeaves (sipserWidths s h)) :=
    hsize.comp hN
  obtain ⟨s, hlt, hs⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 2)).exists
  obtain ⟨C, hcomp, hdep, hsz⟩ := hC (treeLeaves (sipserWidths s h))
  have hcomp' : C.Computes Unbounded.interpretation
      (single (altTree true (sipserWidths s h))) := fun x => by
    funext j
    have hx := congrFun (hcomp x) j
    simp only [single, sipserLang, Language.slice_ofSlices, show (h + 1) + 1 - 2 = h by omega,
      sipserSlice_treeLeaves hs h] at hx ⊢
    exact hx
  have hlb := two_pow_le_size_of_computes_sipser (d := h + 2) (by omega) hs true hcomp'
    (by omega)
  omega

/-- For every `d ≥ 1`, `sipserLang (d + 1)` is NOT in `AC0GateDepth d`. -/
private theorem sipserLang_notMem_AC0GateDepth {d : ℕ} (hd : 1 ≤ d) :
    sipserLang (d + 1) ∉ AC0GateDepth d :=
  fun h => sipserLang_notMem_AC0Depth hd (AC0GateDepth_subset_AC0Depth d h)

end Sipser

/-! ### Depth `0` vs. depth `1` and the complete strict AC⁰ hierarchy -/

/-- Every wire of AND/OR depth `0` computes a literal `x i != b`. -/
private theorem exists_input_bne_of_wireDepthsWith_eq_zero {n g : ℕ}
    (p : Program Unbounded.signature n g) (w : Wire n g)
    (hw : p.wireDepthsWith Unbounded.andOrCost w = 0) :
    ∃ (i : Fin n) (b : Bool), ∀ x, p.trace Unbounded.interpretation x w = (x i != b) := by
  refine p.wire_induction (P := fun w => p.wireDepthsWith Unbounded.andOrCost w = 0 →
    ∃ (i : Fin n) (b : Bool), ∀ x, p.trace Unbounded.interpretation x w = (x i != b)) ?_ ?_ w hw
  · intro i _
    exact ⟨i, false, fun x => by simp⟩
  · intro k ih hk
    have hop : (p.lines k).op = .not := by
      by_contra hne
      have hcost := p.cost_le_depthsWith Unbounded.andOrCost k
      rw [Unbounded.andOrCost_eq_one_of_ne_not hne] at hcost
      change p.depthsWith Unbounded.andOrCost k = 0 at hk
      omega
    have harg0 : p.wireDepthsWith Unbounded.andOrCost ((p.lines k).wires ⟨0, by simp [hop]⟩) = 0 :=
      Nat.eq_zero_of_le_zero <| (Nat.le_add_right _ _).trans
        ((p.wireDepthsWith_lines_add_le Unbounded.andOrCost k _).trans hk.le)
    obtain ⟨i, b, hi⟩ := ih ⟨0, by simp [hop]⟩ harg0
    refine ⟨i, !b, fun x => ?_⟩
    rw [p.trace_gate, Unbounded.interpretation_of_op_eq_not hop, hi x]
    cases x i <;> cases b <;> rfl

/-- The all-ones language (`AND_n`), separating `AC0Depth 0` from `AC0GateDepth 1`. -/
private def allTrueLang : Language Bool :=
  Language.ofSlices fun n x => decide (∀ i : Fin n, x i = true)

private theorem allTrueLang_mem_AC0GateDepth_one : allTrueLang ∈ AC0GateDepth 1 := by
  refine ⟨fun _ => 1, by fun_prop, fun n => ?_⟩
  refine ⟨Circuit.oneGate (.and n) id, fun x => ?_, (Circuit.depth_oneGate _ _).le,
    (Circuit.size_oneGate _ _).le⟩
  funext j
  simp [allTrueLang, single]

private theorem allTrueLang_notMem_AC0Depth_zero : allTrueLang ∉ AC0Depth 0 := by
  rintro ⟨_, -, hC⟩
  obtain ⟨C, hcomp, hdep, -⟩ := hC 2
  have hw0 : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) = 0 :=
    Nat.eq_zero_of_le_zero
      ((C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hdep)
  obtain ⟨i, b, hi⟩ := exists_input_bne_of_wireDepthsWith_eq_zero C.program (C.outputs 0) hw0
  have heq : ∀ x : BitString 2, (x i != b) = decide (∀ j : Fin 2, x j = true) := fun x => by
    have h := congrFun (hcomp x) 0
    simp only [Circuit.eval, single, allTrueLang, Language.slice_ofSlices] at h
    exact (hi x).symm.trans h
  fin_cases i <;> cases b
  · have h0 := heq ![true, false]
    simp at h0
  · have h0 := heq ![false, false]
    simp at h0
  · have h0 := heq ![false, true]
    simp at h0
  · have h0 := heq ![false, false]
    simp at h0

/-- **Strict AC⁰ depth hierarchy (AND/OR depth, negations free):** for every `d : ℕ`,
`AC0Depth d ⊂ AC0Depth (d + 1)` [Sipser1983Borel], [Hastad1986]. -/
theorem AC0Depth_ssubset_succ (d : ℕ) : AC0Depth d ⊂ AC0Depth (d + 1) := by
  refine Set.ssubset_iff_subset_ne.2 ⟨AC0Depth_mono (Nat.le_succ d), fun heq => ?_⟩
  cases d with
  | zero =>
    exact allTrueLang_notMem_AC0Depth_zero
      (heq ▸ AC0GateDepth_subset_AC0Depth 1 allTrueLang_mem_AC0GateDepth_one)
  | succ d =>
    exact Sipser.sipserLang_notMem_AC0Depth (Nat.succ_pos d)
      (heq ▸ Sipser.sipserLang_mem_AC0Depth (by omega))

/-- **Strict AC⁰ depth hierarchy (gate depth, counting negations):** for every `d : ℕ`,
`AC0GateDepth d ⊂ AC0GateDepth (d + 1)` [Sipser1983Borel], [Hastad1986]. -/
theorem AC0GateDepth_ssubset_succ (d : ℕ) : AC0GateDepth d ⊂ AC0GateDepth (d + 1) := by
  refine Set.ssubset_iff_subset_ne.2 ⟨AC0GateDepth_mono (Nat.le_succ d), fun heq => ?_⟩
  cases d with
  | zero =>
    exact allTrueLang_notMem_AC0Depth_zero
      (AC0GateDepth_subset_AC0Depth 0 (heq ▸ allTrueLang_mem_AC0GateDepth_one))
  | succ d =>
    exact Sipser.sipserLang_notMem_AC0GateDepth (Nat.succ_pos d)
      (heq ▸ Sipser.sipserLang_mem_AC0GateDepth (by omega))

/-- Strict inclusion `AC0Depth d₁ ⊂ AC0Depth d₂` whenever `d₁ < d₂`. -/
theorem AC0Depth_ssubset_of_lt {d₁ d₂ : ℕ} (h : d₁ < d₂) : AC0Depth d₁ ⊂ AC0Depth d₂ :=
  (AC0Depth_ssubset_succ d₁).trans_subset (AC0Depth_mono h)

/-- Strict inclusion `AC0GateDepth d₁ ⊂ AC0GateDepth d₂` whenever `d₁ < d₂`. -/
theorem AC0GateDepth_ssubset_of_lt {d₁ d₂ : ℕ} (h : d₁ < d₂) :
    AC0GateDepth d₁ ⊂ AC0GateDepth d₂ :=
  (AC0GateDepth_ssubset_succ d₁).trans_subset (AC0GateDepth_mono h)

end Cslib.Circuits.Boolean
