/-
Copyright (c) 2026 Michael Amir, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Alexey Cherepanov
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Monotone.Clique.Negative
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polymorphic Monotone Ordered-Value Circuits and Sunflower Clique–Coloring Lower Bounds

Formalizes Pudlák's monotone real/ordered-value circuit model (`MonRealDAG`, Section 4 Definition 1
of [Pudlak1997]) parameterized over an arbitrary `[Preorder V]` / `[LinearOrder V]` and proves
unconditional exponential binary-gate lower bounds of order `2 ^ Ω((n / log² n) ^ (1 / 8))` on
Clique vs. Coloring via Erdős–Rado sunflower step-function approximation (after [Pudlak1997],
[Razborov1985]). This does **not** formalize Pudlák's sharper Alon–Boppana closure bound
`2 ^ Ω((n / log n) ^ (1 / 3))` ([Pudlak1997], Section 5 Theorem 6; tracked in #12269):

1. **Polymorphic monotone ordered-value circuits (`MonRealDAG`):** acyclic circuits on `n` Boolean
   inputs over any `[Preorder V]` supporting constants, monotone input wires (`v₀ ≤ v₁`), arbitrary
   monotone unary gates (`Monotone f`), and arbitrary coordinatewise-monotone binary gates, counting
   only binary gates in `MonRealDAG.binCount`. Because `V` ranges over any `[LinearOrder V]`, the
   same lower bound applies natively to `ℝ`, `ℚ`, `ℤ`, `WithBot ℤ`, and `Bool`.
2. **Step-function method of approximations:** each wire over `[LinearOrder V]` is approximated by a
   step function `max ({bot} ∪ {val s | s ∈ terms, Contains x s})` over vertex subsets `2 ≤ |s| ≤ w`
   whose uniform size slices have cardinality at most `Cslib.sunflowerBound p d`. Overflowing slices
   are reduced by plucking a `p`-petal sunflower (`Cslib.containsSunflower_of_forall_card_le`),
   removing only a minimum-valued petal `m` and merging `(K, val m)` so positive evaluation never
   drops while negative errors on multipartite graphs are bounded via
   `Cslib.Circuits.Monotone.Negative.card_sunflowerBad_le`.
3. **Sunflower Clique–Coloring lower bounds (`monRealDAG_clique_coloring_exp_lb`,
   `monRealDAG_clique_coloring_exp_lb_of_le`):** for every `t ≥ 1`, at `rpR t = 2 ^ t`,
   `rpK t = 4 * (rpR t) ^ 2 + 1`, and `rpN t = Θ(t ^ 2 * 2 ^ (8 * t))`, every
   `D : MonRealDAG (edgeCount (rpN t)) V` separating `rpK t`-cliques from `(rpK t - 1)`-colorable
   graphs satisfies `2 ^ (2 * rpR t) ≤ D.binCount`. For **every** vertex count `n ≥ rpN 1`,
   choosing the largest index `rpT n` with `rpN (rpT n) ≤ n` extends the `2 ^ (2 * rpR (rpT n))`
   bound to all sufficiently large `n` with `n < 737280 * (Nat.log 2 n + 2) ^ 2 * rpR (rpT n) ^ 8`,
   yielding `2 ^ Ω((n / log² n) ^ (1 / 8))` binary gates and ruling out every `PolynomiallyBounded`
   upper bound for all sufficiently large `n` (`eventually_lt_binCount_monRealDAG_cliqueColoring`).

## Main definitions

* `Cslib.Logic.PL.CuttingPlanes.MonRealGate`, `Cslib.Logic.PL.CuttingPlanes.MonRealDAG`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.binCount`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.evalWire`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.eval`: polymorphic monotone ordered-value circuits.
* `Cslib.Logic.PL.CuttingPlanes.MonRealPrefix`: growing circuits, including the empty prefix,
  with stable wire evaluation and an incremental binary-gate count.
* `Cslib.Logic.PL.CuttingPlanes.rpR`, `Cslib.Logic.PL.CuttingPlanes.rpK`,
  `Cslib.Logic.PL.CuttingPlanes.rpN`, `Cslib.Logic.PL.CuttingPlanes.rpT`: explicit sunflower
  Clique–Coloring parameter family and all-`n` index map.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.binCount_le_size`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.eval_mono`: structural and monotonicity properties of
  `MonRealDAG`.
* `Cslib.Logic.PL.CuttingPlanes.monRealDAG_stepApprox_dichotomy`: general sunflower step-function
  dichotomy for `MonRealDAG` over any `[LinearOrder Val]` and abstract term lattice.
* `Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_exp_lb`,
  `Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_exp_lb_of_le`: sunflower-approximation
  `2 ^ Ω((n / log² n) ^ (1 / 8))` binary-gate lower bounds over any `[LinearOrder V]`, along
  `rpN t` (`t ≥ 1`) and for every vertex count `n ≥ rpN 1` (after [Pudlak1997], [Razborov1985];
  weaker in exponent than Pudlák's Alon–Boppana Theorem 6, tracked in #12269).
* `Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_log_lb`: logarithmic-clique
  `2 ^ (m ^ 3)` binary-gate lower bound at `k = 4 * m ^ 2 + 1`, `n = 2 ^ k` (`m ≥ 11`), separating
  `MonRealDAG`s from `poly(n)`-size circuits.
* `Cslib.Logic.PL.CuttingPlanes.eventually_lt_binCount_monRealDAG_cliqueColoring`,
  `Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_monRealDAG_cliqueColoring`:
  every polynomially bounded function of `edgeCount n` is eventually strictly below `D.binCount`
  for all sufficiently large `n` (and in particular along `rpN t`).

## References

* [P. Erdős, R. Rado, *Intersection theorems for systems of sets*][ErdosRado1960]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

namespace Cslib.Logic.PL.CuttingPlanes

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique
open Cslib.Circuits.Monotone Finset

/-! ### Polymorphic Monotone Ordered-Value Circuits (`MonRealDAG`) -/

/-- Single gate of a polymorphic monotone ordered-value circuit on `n` Boolean inputs at step `t`.
Arbitrary monotone unary gates (`unary`) and coordinatewise-monotone binary gates (`bin`) are
permitted. -/
public inductive MonRealGate (n : ℕ) (V : Type*) [Preorder V] (t : ℕ) : Type _ where
  | const (c : V)
  | var (e : Fin n) (v₀ v₁ : V) (hle : v₀ ≤ v₁)
  | unary (i : Fin t) (f : V → V) (hmono : Monotone f)
  | bin (i j : Fin t) (g : V → V → V)
      (hmono : ∀ ⦃a₁ a₂ b₁ b₂⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → g a₁ b₁ ≤ g a₂ b₂)

/-- Boolean test for whether a `MonRealGate` is a binary gate. -/
@[expose] public def MonRealGate.isBin {n : ℕ} {V : Type*} [Preorder V] {t : ℕ} :
    MonRealGate n V t → Bool
  | .bin _ _ _ _ => true
  | _ => false

/-- Acyclic polymorphic monotone ordered-value circuit (`MonRealDAG`) on `n` Boolean inputs over
`[Preorder V]` with `size ≥ 1` gates, evaluated at its final gate `size - 1`. -/
public structure MonRealDAG (n : ℕ) (V : Type*) [Preorder V] where
  /-- Total number of gates `size ≥ 1`. -/
  size : ℕ
  /-- Non-emptiness witness `0 < size`. -/
  hPos : 0 < size
  /-- Gate specification at each wire index `t : Fin size`. -/
  gates : (t : Fin size) → MonRealGate n V t.val

/-- Number of binary gates in `D : MonRealDAG n V` (constants, variables, and monotone unary gates
cost `0`). -/
@[expose] public def MonRealDAG.binCount {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) : ℕ :=
  (List.finRange D.size).countP fun t => (D.gates t).isBin

/-- The binary-gate count `D.binCount` of a `MonRealDAG` never exceeds its total gate count
`D.size`. -/
public theorem MonRealDAG.binCount_le_size {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) : D.binCount ≤ D.size :=
  List.countP_le_length.trans_eq List.length_finRange

private def evalGatesAux {n : ℕ} {V : Type*} [Preorder V] {size : ℕ}
    (gates : (t : Fin size) → MonRealGate n V t.val)
    (x : Fin n → Bool) (t : ℕ) (ht : t < size) : V :=
  match gates ⟨t, ht⟩ with
  | .const c => c
  | .var e v₀ v₁ _ => if x e then v₁ else v₀
  | .unary i f _ => f (evalGatesAux gates x i.val (Nat.lt_trans i.isLt ht))
  | .bin i j g _ =>
      g (evalGatesAux gates x i.val (Nat.lt_trans i.isLt ht))
        (evalGatesAux gates x j.val (Nat.lt_trans j.isLt ht))
termination_by t
decreasing_by
  all_goals first | exact i.isLt | exact j.isLt

/-- Value computed at wire `t : Fin D.size` of `D : MonRealDAG n V` on input `x : Fin n → Bool`. -/
public def MonRealDAG.evalWire {n : ℕ} {V : Type*} [Preorder V] (D : MonRealDAG n V)
    (x : Fin n → Bool) (t : Fin D.size) : V :=
  evalGatesAux D.gates x t.val t.isLt

/-- Wire evaluation at a `.const c` gate. -/
public theorem MonRealDAG.evalWire_const {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) (x : Fin n → Bool) (t : Fin D.size) (c : V)
    (h : D.gates t = .const c) :
    D.evalWire x t = c := by
  unfold MonRealDAG.evalWire
  rw [evalGatesAux]
  simp only [Fin.eta, h]

/-- Wire evaluation at a `.var e v₀ v₁ hle` gate. -/
public theorem MonRealDAG.evalWire_var {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) (x : Fin n → Bool) (t : Fin D.size)
    (e : Fin n) (v₀ v₁ : V) (hle : v₀ ≤ v₁) (h : D.gates t = .var e v₀ v₁ hle) :
    D.evalWire x t = if x e then v₁ else v₀ := by
  unfold MonRealDAG.evalWire
  rw [evalGatesAux]
  simp only [Fin.eta, h]

/-- Wire evaluation at a `.unary i f hm` gate. -/
public theorem MonRealDAG.evalWire_unary {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) (x : Fin n → Bool) (t : Fin D.size)
    (i : Fin t.val) (f : V → V) (hm : Monotone f) (h : D.gates t = .unary i f hm) :
    D.evalWire x t = f (D.evalWire x ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) := by
  unfold MonRealDAG.evalWire
  conv_lhs => rw [evalGatesAux]
  simp only [Fin.eta, h]

/-- Wire evaluation at a `.bin i j g hm` gate. -/
public theorem MonRealDAG.evalWire_bin {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) (x : Fin n → Bool) (t : Fin D.size)
    (i j : Fin t.val) (g : V → V → V)
    (hm : ∀ ⦃a₁ a₂ b₁ b₂⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → g a₁ b₁ ≤ g a₂ b₂)
    (h : D.gates t = .bin i j g hm) :
    D.evalWire x t =
      g (D.evalWire x ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
        (D.evalWire x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩) := by
  unfold MonRealDAG.evalWire
  conv_lhs => rw [evalGatesAux]
  simp only [Fin.eta, h]

/-- Output value of `D : MonRealDAG n V` on `x : Fin n → Bool`, read at wire `D.size - 1`. -/
@[expose] public def MonRealDAG.eval {n : ℕ} {V : Type*} [Preorder V] (D : MonRealDAG n V)
    (x : Fin n → Bool) : V :=
  D.evalWire x ⟨D.size - 1, Nat.sub_lt D.hPos Nat.zero_lt_one⟩

/-! ### Building monotone circuits one gate at a time -/

/-- A possibly empty sequence of gates, with no designated output yet. -/
public structure MonRealPrefix (n : ℕ) (V : Type*) [Preorder V] where
  /-- Number of gates already emitted. -/
  size : ℕ
  /-- Each gate reads only earlier wires. -/
  gates : (t : Fin size) → MonRealGate n V t.val

/-- Append one gate reading from the prefix. -/
@[expose] public def MonRealPrefix.snoc {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : MonRealGate n V P.size) :
    MonRealPrefix n V where
  size := P.size + 1
  gates t :=
    if ht : t.val < P.size then P.gates ⟨t.val, ht⟩
    else
      have hEq : P.size = t.val := by
        have := t.isLt
        omega
      hEq ▸ g

/-- Evaluate a previously emitted wire using the same evaluator as the final DAG. -/
public def MonRealPrefix.evalWire {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (x : Fin n → Bool) (t : ℕ) (ht : t < P.size) : V :=
  evalGatesAux P.gates x t ht

/-- Appending a gate preserves every earlier wire. -/
public theorem MonRealPrefix.evalWire_snoc_lt {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : MonRealGate n V P.size)
    (x : Fin n → Bool) (t : ℕ) (ht : t < P.size) :
    (P.snoc g).evalWire x t (Nat.lt_succ_of_lt ht) = P.evalWire x t ht := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have ht' : t < (P.snoc g).size := Nat.lt_succ_of_lt ht
    change (P.snoc g).evalWire x t ht' = P.evalWire x t ht
    conv_lhs => rw [MonRealPrefix.evalWire, evalGatesAux]
    conv_rhs => rw [MonRealPrefix.evalWire, evalGatesAux]
    have hgate : (P.snoc g).gates ⟨t, ht'⟩ = P.gates ⟨t, ht⟩ := dite_eq_left ht
    rw [hgate]
    cases P.gates ⟨t, ht⟩ with
    | const c => rfl
    | var e v₀ v₁ hle => rfl
    | unary i f hm => exact congrArg f (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
    | bin i j op hm =>
      exact congrArg₂ op (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
        (ih j.val j.isLt (Nat.lt_trans j.isLt ht))

/-- The appended gate reads its operands in the original prefix. -/
public theorem MonRealPrefix.evalWire_snoc_last {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : MonRealGate n V P.size)
    (x : Fin n → Bool) :
    (P.snoc g).evalWire x P.size (Nat.lt_succ_self P.size) =
      match g with
      | .const c => c
      | .var e v₀ v₁ _ => if x e then v₁ else v₀
      | .unary i f _ => f (P.evalWire x i.val i.isLt)
      | .bin i j op _ => op (P.evalWire x i.val i.isLt) (P.evalWire x j.val j.isLt) := by
  have hsz : P.size < (P.snoc g).size := Nat.lt_succ_self P.size
  change (P.snoc g).evalWire x P.size hsz = _
  conv_lhs => rw [MonRealPrefix.evalWire, evalGatesAux]
  have hgate : (P.snoc g).gates ⟨P.size, hsz⟩ = g := dite_eq_right (Nat.lt_irrefl P.size)
  rw [hgate]
  cases g with
  | const c => rfl
  | var e v₀ v₁ hle => rfl
  | unary i f hm => exact congrArg f (P.evalWire_snoc_lt _ x i.val i.isLt)
  | bin i j op hm =>
    exact congrArg₂ op (P.evalWire_snoc_lt _ x i.val i.isLt)
      (P.evalWire_snoc_lt _ x j.val j.isLt)

/-- Truncate the prefix immediately after the selected output. -/
@[expose] public def MonRealPrefix.toDAG {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (out : ℕ) (hout : out < P.size) :
    MonRealDAG n V where
  size := out + 1
  hPos := Nat.zero_lt_succ out
  gates t := P.gates ⟨t.val, Nat.lt_of_lt_of_le t.isLt hout⟩

/-- The resulting circuit computes the chosen wire. -/
public theorem MonRealPrefix.eval_toDAG {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (out : ℕ) (hout : out < P.size) (x : Fin n → Bool) :
    (P.toDAG out hout).eval x = P.evalWire x out hout := by
  have hwire : ∀ (t : ℕ) (ht : t < out + 1),
      (P.toDAG out hout).evalWire x ⟨t, ht⟩ = P.evalWire x t (Nat.lt_of_lt_of_le ht hout) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      have htP : t < P.size := Nat.lt_of_lt_of_le ht hout
      conv_rhs => rw [MonRealPrefix.evalWire, evalGatesAux]
      cases hg : P.gates ⟨t, htP⟩ with
      | const c => exact (P.toDAG out hout).evalWire_const x ⟨t, ht⟩ c hg
      | var e v₀ v₁ hle => exact (P.toDAG out hout).evalWire_var x ⟨t, ht⟩ e v₀ v₁ hle hg
      | unary i f hm =>
        rw [(P.toDAG out hout).evalWire_unary x ⟨t, ht⟩ i f hm hg]
        exact congrArg f (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
      | bin i j g hm =>
        rw [(P.toDAG out hout).evalWire_bin x ⟨t, ht⟩ i j g hm hg]
        exact congrArg₂ g (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
          (ih j.val j.isLt (Nat.lt_trans j.isLt ht))
  exact hwire out (Nat.lt_succ_self out)

/-- Count only binary gates in the prefix. -/
@[expose] public def MonRealPrefix.binCount {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) : ℕ :=
  (List.finRange P.size).countP fun t => (P.gates t).isBin

private theorem countP_finRange_succ (n : ℕ) (f : Fin (n + 1) → Bool) :
    (List.finRange (n + 1)).countP f =
      (List.finRange n).countP (fun i => f i.castSucc) + cond (f (Fin.last n)) 1 0 := by
  rw [List.finRange_succ_last, List.countP_append, List.countP_map, List.countP_singleton]
  have hfn : (f ∘ Fin.castSucc) = (fun i => f i.castSucc) := rfl
  rw [hfn]
  cases f (Fin.last n) <;> simp

/-- Appending a binary gate costs one. Every other append is free. -/
public theorem MonRealPrefix.binCount_snoc {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : MonRealGate n V P.size) :
    MonRealPrefix.binCount (P.snoc g) = MonRealPrefix.binCount P + cond g.isBin 1 0 := by
  unfold MonRealPrefix.binCount
  have h1 := countP_finRange_succ P.size (fun t => ((P.snoc g).gates t).isBin)
  change MonRealPrefix.binCount (P.snoc g) = _ at h1
  unfold MonRealPrefix.binCount at h1
  rw [h1]
  congr 1
  · refine List.countP_congr fun t _ => ?_
    cases t with
    | mk tv htv =>
      dsimp only [MonRealPrefix.snoc, Fin.castSucc_mk]
      rw [dite_eq_left htv]
  · dsimp only [MonRealPrefix.snoc, Fin.last]
    rw [dite_eq_right (Nat.lt_irrefl P.size)]

/-- Truncating a prefix does not increase its binary-gate count. -/
public theorem MonRealPrefix.binCount_toDAG_le {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (out : ℕ) (hout : out < P.size) :
    (P.toDAG out hout).binCount ≤ P.binCount := by
  have hmono : ∀ {k m : ℕ} (hkm : k ≤ m) (f : Fin m → Bool),
      (List.finRange k).countP (fun i => f (Fin.castLE hkm i)) ≤
        (List.finRange m).countP f := by
    intro k m hkm
    induction hkm with
    | refl => exact fun _ => le_rfl
    | @step m hkm ih =>
      intro f
      rw [countP_finRange_succ]
      exact (ih fun i => f i.castSucc).trans (Nat.le_add_right _ _)
  exact hmono hout fun t => (P.gates t).isBin

/-- Every `MonRealDAG` computes a monotone function with respect to the coordinatewise order on
`Fin n → Bool`. -/
public theorem MonRealDAG.eval_mono {n : ℕ} {V : Type*} [Preorder V] (D : MonRealDAG n V)
    {x y : Fin n → Bool} (hxy : x ≤ y) : D.eval x ≤ D.eval y := by
  have hwire : ∀ (t : ℕ) (ht : t < D.size),
      evalGatesAux D.gates x t ht ≤ evalGatesAux D.gates y t ht := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      rw [evalGatesAux, evalGatesAux]
      cases hg : D.gates ⟨t, ht⟩ with
      | const c => exact le_rfl
      | var e v₀ v₁ hle =>
        dsimp only
        have he : x e ≤ y e := hxy e
        cases hx : x e <;> cases hy : y e
        · exact le_rfl
        · exact hle
        · rw [hx, hy] at he
          exact absurd he (by decide)
        · exact le_rfl
      | unary i f hf => exact hf (ih i.val i.isLt _)
      | bin i j g hgm => exact hgm (ih i.val i.isLt _) (ih j.val j.isLt _)
  exact hwire _ _

/-! ### Step-Function Method of Approximations over `[LinearOrder V]` -/

section StepApproximation

/-- Ordered-value step function over finite subsets of `α`: evaluates to the maximum of `bot` and
`val s` over all `s ∈ terms` satisfied under `Sat`. -/
private structure StepApprox (α Val : Type*) where
  bot : Val
  terms : Finset (Finset α)
  val : Finset α → Val

/-- Well-formedness at minimum term size `cmin`, width `w`, and petal threshold `p`: every term has
cardinality in `[cmin, w]`, and each uniform slice `d ∈ [cmin, w]` has size at most
`sunflowerBound p d`. -/
private def StepApprox.Wf {α Val : Type*} (cmin w p : ℕ) (A : StepApprox α Val) : Prop :=
  (∀ s ∈ A.terms, cmin ≤ s.card ∧ s.card ≤ w) ∧
    (∀ d, cmin ≤ d → d ≤ w → (A.terms.filter fun s => s.card = d).card ≤ sunflowerBound p d)

/-- Upper bound `w * sunflowerBound p w` on `A.terms.card + 1` for Clique–Coloring (`cmin = 2`). -/
private def termCap (p w : ℕ) : ℕ := w * sunflowerBound p w

private theorem sunflowerBound_mono_right (p : ℕ) {d w : ℕ} (hp : 2 ≤ p) (hdw : d ≤ w) :
    sunflowerBound p d ≤ sunflowerBound p w :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hdw) (Nat.factorial_le hdw)

private theorem StepApprox.card_terms_succ_le {cmin w p cap : ℕ} {α Val : Type*}
    {A : StepApprox α Val} (hp : 2 ≤ p)
    (hcap : (w + 1 - cmin + 1) * sunflowerBound p w ≤ cap) (hA : A.Wf cmin w p) :
    A.terms.card + 1 ≤ cap := by
  classical
  have hcover : A.terms ⊆ (Finset.Icc cmin w).biUnion fun d => A.terms.filter (·.card = d) :=
    fun s hs => mem_biUnion.2 ⟨s.card, mem_Icc.2 (hA.1 s hs), mem_filter.2 ⟨hs, rfl⟩⟩
  have hcard : A.terms.card ≤ (w + 1 - cmin) * sunflowerBound p w := by
    calc A.terms.card
        ≤ ∑ d ∈ Finset.Icc cmin w, (A.terms.filter (·.card = d)).card :=
          (card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ _d ∈ Finset.Icc cmin w, sunflowerBound p w :=
          sum_le_sum fun d hd => (hA.2 d (mem_Icc.1 hd).1 (mem_Icc.1 hd).2).trans
            (sunflowerBound_mono_right p hp (mem_Icc.1 hd).2)
      _ = (Finset.Icc cmin w).card * sunflowerBound p w := by rw [sum_const, smul_eq_mul]
      _ = (w + 1 - cmin) * sunflowerBound p w := by rw [Nat.card_Icc]
  calc A.terms.card + 1
      ≤ (w + 1 - cmin) * sunflowerBound p w + sunflowerBound p w :=
        Nat.add_le_add hcard (sunflowerBound_pos hp w)
    _ = (w + 1 - cmin + 1) * sunflowerBound p w := by rw [← Nat.succ_mul]
    _ ≤ cap := hcap

private noncomputable def StepApprox.eval {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) (A : StepApprox α Val) : Val :=
  have := Classical.decPred P
  (insert A.bot ((A.terms.filter P).image A.val)).max' (insert_nonempty _ _)

private theorem StepApprox.bot_le_eval {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) (A : StepApprox α Val) :
    A.bot ≤ A.eval P :=
  le_max' _ _ (mem_insert_self _ _)

private theorem StepApprox.val_le_eval {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) (A : StepApprox α Val) {s : Finset α}
    (hs : s ∈ A.terms) (hc : P s) :
    A.val s ≤ A.eval P := by
  classical
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _
    (@mem_filter _ P (Classical.decPred P) A.terms s |>.2 ⟨hs, hc⟩)))

private theorem StepApprox.eval_le_iff {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) (A : StepApprox α Val) {u : Val} :
    A.eval P ≤ u ↔ A.bot ≤ u ∧ ∀ s ∈ A.terms, P s → A.val s ≤ u := by
  rw [StepApprox.eval, max'_le_iff]
  simp only [mem_insert, mem_image, @mem_filter _ P (Classical.decPred P),
    forall_eq_or_imp, forall_exists_index, and_imp]
  exact ⟨fun ⟨hb, h⟩ => ⟨hb, fun s hs hc => h _ s hs hc rfl⟩,
    fun ⟨hb, h⟩ => ⟨hb, fun _ s hs hc hval => hval ▸ h s hs hc⟩⟩

private theorem StepApprox.eval_eq_bot_or_exists {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) (A : StepApprox α Val) :
    A.eval P = A.bot ∨ ∃ s ∈ A.terms, P s ∧ A.eval P = A.val s := by
  let filt := @Finset.filter _ P (Classical.decPred P) A.terms
  have hm := max'_mem (insert A.bot (filt.image A.val)) (insert_nonempty _ _)
  rcases mem_insert.1 hm with heq | himg
  · exact Or.inl heq
  · obtain ⟨s, hsf, hval⟩ := mem_image.1 himg
    have hsf' := @mem_filter _ P (Classical.decPred P) A.terms s |>.1 hsf
    exact Or.inr ⟨s, hsf'.1, hsf'.2, hval.symm⟩

private def StepApprox.mapUnary {α Val : Type*} (f : Val → Val) (A : StepApprox α Val) :
    StepApprox α Val :=
  ⟨f A.bot, A.terms, fun s => f (A.val s)⟩

private theorem StepApprox.eval_mapUnary {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) {f : Val → Val} (hf : Monotone f)
    (A : StepApprox α Val) :
    (A.mapUnary f).eval P = f (A.eval P) := by
  refine le_antisymm ((StepApprox.eval_le_iff P _).2
    ⟨hf (A.bot_le_eval P), fun s hs hc => hf (A.val_le_eval P hs hc)⟩) ?_
  rcases A.eval_eq_bot_or_exists P with hbot | ⟨s, hs, hc, hval⟩
  · rw [hbot]
    exact (A.mapUnary f).bot_le_eval P
  · rw [hval]
    exact (A.mapUnary f).val_le_eval P hs hc

/-- Plucking replacement: remove a minimum-valued petal `pet` and merge `(K, v)` into `bot` when
`K.card < cmin`, or into `terms` when `cmin ≤ K.card`. -/
private noncomputable def StepApprox.replaceTerm {α Val : Type*} [DecidableEq α] [LinearOrder Val]
    (cmin : ℕ) (A : StepApprox α Val) (pet K : Finset α) (v : Val) : StepApprox α Val :=
  if K.card < cmin then
    { bot := max A.bot v
      terms := A.terms.erase pet
      val := A.val }
  else if K ∈ A.terms.erase pet then
    { bot := A.bot
      terms := A.terms.erase pet
      val := Function.update A.val K (max (A.val K) v) }
  else
    { bot := A.bot
      terms := insert K (A.terms.erase pet)
      val := Function.update A.val K v }

private theorem StepApprox.replaceTerm_cards {cmin w : ℕ} {α Val : Type*} [DecidableEq α]
    [LinearOrder Val] (hcmin : 1 ≤ cmin) {A : StepApprox α Val} {pet K : Finset α} {v : Val}
    (hpet : pet ∈ A.terms) (hKlt : K.card < pet.card)
    (hA : ∀ s ∈ A.terms, cmin ≤ s.card ∧ s.card ≤ w) :
    (∀ s ∈ (A.replaceTerm cmin pet K v).terms, cmin ≤ s.card ∧ s.card ≤ w) ∧
      ∑ s ∈ (A.replaceTerm cmin pet K v).terms, s.card < ∑ s ∈ A.terms, s.card := by
  have hpet_card := hA pet hpet
  have hsum_erase : pet.card + ∑ s ∈ A.terms.erase pet, s.card = ∑ s ∈ A.terms, s.card :=
    add_sum_erase A.terms Finset.card hpet
  unfold StepApprox.replaceTerm
  split_ifs with hKc hKmem
  · refine ⟨fun s hs => hA s (mem_of_mem_erase hs), ?_⟩
    dsimp only
    omega
  · refine ⟨fun s hs => hA s (mem_of_mem_erase hs), ?_⟩
    dsimp only
    omega
  · refine ⟨fun s hs => ?_, ?_⟩
    · rcases mem_insert.1 hs with rfl | hs'
      · exact ⟨by omega, by omega⟩
      · exact hA s (mem_of_mem_erase hs')
    · dsimp only
      rw [sum_insert hKmem]
      omega

private theorem StepApprox.eval_le_replaceTerm {cmin : ℕ} {α Val : Type*} [DecidableEq α]
    [LinearOrder Val] {P : Finset α → Prop}
    (hanti : ∀ ⦃s t : Finset α⦄, s ⊆ t → P t → P s)
    {A : StepApprox α Val} {pet K : Finset α}
    (hpet : pet ∈ A.terms) (hKpet : K ⊆ pet) :
    A.eval P ≤ (A.replaceTerm cmin pet K (A.val pet)).eval P := by
  unfold StepApprox.replaceTerm
  split_ifs with hKc hKmem
  · let A' : StepApprox α Val := ⟨max A.bot (A.val pet), A.terms.erase pet, A.val⟩
    change A.eval P ≤ A'.eval P
    rw [StepApprox.eval_le_iff]
    refine ⟨(le_max_left _ _).trans (A'.bot_le_eval P), fun s hs hc => ?_⟩
    by_cases hsp : s = pet
    · subst hsp
      exact (le_max_right _ _).trans (A'.bot_le_eval P)
    · exact A'.val_le_eval P (mem_erase.2 ⟨hsp, hs⟩) hc
  · let A' : StepApprox α Val :=
      ⟨A.bot, A.terms.erase pet, Function.update A.val K (max (A.val K) (A.val pet))⟩
    change A.eval P ≤ A'.eval P
    rw [StepApprox.eval_le_iff]
    refine ⟨A'.bot_le_eval P, fun s hs hc => ?_⟩
    by_cases hsp : s = pet
    · subst hsp
      have hK_le : A'.val K ≤ A'.eval P := A'.val_le_eval P hKmem (hanti hKpet hc)
      dsimp only [A'] at hK_le
      rw [Function.update_self] at hK_le
      exact (le_max_right _ _).trans hK_le
    · have hs_le : A'.val s ≤ A'.eval P := A'.val_le_eval P (mem_erase.2 ⟨hsp, hs⟩) hc
      dsimp only [A'] at hs_le
      by_cases hsK : s = K
      · subst hsK
        rw [Function.update_self] at hs_le
        exact (le_max_left _ _).trans hs_le
      · rwa [Function.update_of_ne hsK] at hs_le
  · let A' : StepApprox α Val :=
      ⟨A.bot, insert K (A.terms.erase pet), Function.update A.val K (A.val pet)⟩
    change A.eval P ≤ A'.eval P
    rw [StepApprox.eval_le_iff]
    refine ⟨A'.bot_le_eval P, fun s hs hc => ?_⟩
    by_cases hsp : s = pet
    · subst hsp
      have hK_le : A'.val K ≤ A'.eval P :=
        A'.val_le_eval P (mem_insert_self K _) (hanti hKpet hc)
      dsimp only [A'] at hK_le
      rwa [Function.update_self] at hK_le
    · have hser : s ∈ A.terms.erase pet := mem_erase.2 ⟨hsp, hs⟩
      have hsK : s ≠ K := fun h => hKmem (h ▸ hser)
      have hs_le : A'.val s ≤ A'.eval P := A'.val_le_eval P (mem_insert_of_mem hser) hc
      dsimp only [A'] at hs_le
      rwa [Function.update_of_ne hsK] at hs_le

private theorem StepApprox.replaceTerm_eval_le_of_dom {cmin : ℕ} {α Val : Type*} [DecidableEq α]
    [LinearOrder Val] {P : Finset α → Prop}
    {A : StepApprox α Val} {S : Finset (Finset α)} {pet K : Finset α}
    (hSA : S ⊆ A.terms) (hmin : ∀ s ∈ S, A.val pet ≤ A.val s)
    (hsmall : K.card < cmin → P K) (hsound : P K → ∃ s ∈ S, P s) :
    (A.replaceTerm cmin pet K (A.val pet)).eval P ≤ A.eval P := by
  have hdom : P K → A.val pet ≤ A.eval P := fun hK => by
    obtain ⟨s, hsS, hPs⟩ := hsound hK
    exact (hmin s hsS).trans (A.val_le_eval P (hSA hsS) hPs)
  rw [StepApprox.eval_le_iff]
  unfold StepApprox.replaceTerm
  split_ifs with hKc hKmem
  · exact ⟨max_le (A.bot_le_eval P) (hdom (hsmall hKc)),
      fun t ht hct => A.val_le_eval P (mem_of_mem_erase ht) hct⟩
  · refine ⟨A.bot_le_eval P, fun t ht hct => ?_⟩
    dsimp only at ht ⊢
    by_cases htK : t = K
    · subst htK
      rw [Function.update_self]
      exact max_le (A.val_le_eval P (mem_of_mem_erase ht) hct) (hdom hct)
    · rw [Function.update_of_ne htK]
      exact A.val_le_eval P (mem_of_mem_erase ht) hct
  · refine ⟨A.bot_le_eval P, fun t ht hct => ?_⟩
    dsimp only at ht ⊢
    rcases mem_insert.1 ht with rfl | ht'
    · rw [Function.update_self]
      exact hdom hct
    · have htK : t ≠ K := fun h => hKmem (h ▸ ht')
      rw [Function.update_of_ne htK]
      exact A.val_le_eval P (mem_of_mem_erase ht') hct

/-- Bundled domain specification for the general step-function approximation engine. -/
private structure StepSpec (m : ℕ) (α ιU ιV : Type*) [DecidableEq α] where
  cmin : ℕ
  w : ℕ
  p : ℕ
  cap : ℕ
  capU : ℕ
  errCap : ℕ
  Sat : (Fin m → Bool) → Finset α → Prop
  PosSat : ιU → Finset α → Prop
  uMap : ιU → Fin m → Bool
  vMap : ιV → Fin m → Bool
  U : Finset ιU
  V : Finset ιV
  bad : Finset (Finset α) → Finset α → Finset ιV
  varTerm : Fin m → Finset α
  hcmin : 1 ≤ cmin
  hp : 2 ≤ p
  hcap : (w + 1 - cmin + 1) * sunflowerBound p w ≤ cap
  hSat_anti : ∀ (x : Fin m → Bool) ⦃s t : Finset α⦄, s ⊆ t → Sat x t → Sat x s
  hSat_small : ∀ b ∈ V, ∀ ⦃K : Finset α⦄, K.card < cmin → Sat (vMap b) K
  hPos_empty : ∀ a ∈ U, PosSat a ∅
  hPos_of_sat : ∀ a ∈ U, ∀ ⦃s : Finset α⦄, cmin ≤ s.card → Sat (uMap a) s → PosSat a s
  hPos_union : ∀ a ∈ U, ∀ ⦃s₁ s₂ : Finset α⦄, PosSat a s₁ → PosSat a s₂ → PosSat a (s₁ ∪ s₂)
  hPos_anti : ∀ a ∈ U, ∀ ⦃t s : Finset α⦄, t ⊆ s → PosSat a s → PosSat a t
  hSat_of_pos : ∀ a ∈ U, ∀ ⦃u : Finset α⦄, cmin ≤ u.card → PosSat a u → Sat (uMap a) u
  hcapU : ∀ t : Finset α, t.card = w + 1 → ∀ S ⊆ U, (∀ a ∈ S, PosSat a t) → S.card ≤ capU
  hbad_card : ∀ (S : Finset (Finset α)) (K : Finset α),
    S.card = p → IsSunflower S K → (∀ s ∈ S, s.card ≤ w) → (bad S K).card ≤ errCap
  hbad_sound : ∀ (S : Finset (Finset α)) (K : Finset α),
    ∀ b ∈ V, b ∉ bad S K → Sat (vMap b) K → ∃ s ∈ S, Sat (vMap b) s
  hvar_card : ∀ e : Fin m, cmin ≤ (varTerm e).card ∧ (varTerm e).card ≤ w
  hvar_sat : ∀ (x : Fin m → Bool) (e : Fin m), Sat x (varTerm e) ↔ x e = true

private theorem exists_plucked_step {m d : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV) (A : StepApprox α Val)
    (hA : ∀ s ∈ A.terms, SP.cmin ≤ s.card ∧ s.card ≤ SP.w)
    (hdw : d ≤ SP.w) (hbig : sunflowerBound SP.p d < (A.terms.filter fun s => s.card = d).card) :
    ∃ (A₁ : StepApprox α Val) (badSet : Finset ιV),
      (∀ s ∈ A₁.terms, SP.cmin ≤ s.card ∧ s.card ≤ SP.w) ∧
      ∑ s ∈ A₁.terms, s.card < ∑ s ∈ A.terms, s.card ∧
      badSet.card ≤ SP.errCap ∧
      (∀ x, A.eval (SP.Sat x) ≤ A₁.eval (SP.Sat x)) ∧
      (∀ b ∈ SP.V, b ∉ badSet → A₁.eval (SP.Sat (SP.vMap b)) ≤ A.eval (SP.Sat (SP.vMap b))) := by
  classical
  set Fd := A.terms.filter fun s => s.card = d
  obtain ⟨S, hSFd, hScard, K, hSK⟩ := containsSunflower_of_forall_card_le SP.p d Fd
    (fun s hs => (mem_filter.1 hs).2.le) hbig
  have hp := SP.hp
  obtain ⟨pet, hpetS, hmin⟩ := exists_min_image S A.val (card_pos.1 (by omega))
  have hpetA : pet ∈ A.terms := (mem_filter.1 (hSFd hpetS)).1
  have hpetd : pet.card = d := (mem_filter.1 (hSFd hpetS)).2
  have hSA : S ⊆ A.terms := fun s hs => (mem_filter.1 (hSFd hs)).1
  have hKlt : K.card < pet.card := by
    obtain ⟨pet', hpet'S, hne⟩ := exists_mem_ne (by omega : 1 < S.card) pet
    have hpet'd : pet'.card = d := (mem_filter.1 (hSFd hpet'S)).2
    have hKsub : K ⊆ pet := hSK.1 pet hpetS
    have hKne : K ≠ pet := fun hKeq =>
      hne (eq_of_subset_of_card_le (hKeq ▸ hSK.1 pet' hpet'S) (by omega)).symm
    exact Nat.lt_of_le_of_ne (card_le_card hKsub) fun hce =>
      hKne (eq_of_subset_of_card_le hKsub (by omega))
  obtain ⟨hA₁_cards, hpot_lt⟩ := StepApprox.replaceTerm_cards SP.hcmin hpetA hKlt hA
  have hbad_le : (SP.bad S K).card ≤ SP.errCap :=
    SP.hbad_card S K hScard hSK fun s hs => (mem_filter.1 (hSFd hs)).2.trans_le hdw
  exact ⟨A.replaceTerm SP.cmin pet K (A.val pet), SP.bad S K, hA₁_cards, hpot_lt, hbad_le,
    fun x => StepApprox.eval_le_replaceTerm (SP.hSat_anti x) hpetA (hSK.1 pet hpetS),
    fun b hbV hbn => StepApprox.replaceTerm_eval_le_of_dom hSA hmin
      (fun hK => SP.hSat_small b hbV hK) (SP.hbad_sound S K b hbV hbn)⟩

private theorem exists_plucked {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV)
    (A : StepApprox α Val) (hA : ∀ s ∈ A.terms, SP.cmin ≤ s.card ∧ s.card ≤ SP.w) :
    ∃ (B : StepApprox α Val) (negEx : Finset ιV),
      B.Wf SP.cmin SP.w SP.p ∧
      negEx.card ≤ (∑ s ∈ A.terms, s.card) * SP.errCap ∧
      (∀ x, A.eval (SP.Sat x) ≤ B.eval (SP.Sat x)) ∧
      (∀ b ∈ SP.V, b ∉ negEx → B.eval (SP.Sat (SP.vMap b)) ≤ A.eval (SP.Sat (SP.vMap b))) := by
  classical
  suffices hrec : ∀ (M : ℕ) (A : StepApprox α Val),
      ∑ s ∈ A.terms, s.card = M →
      (∀ s ∈ A.terms, SP.cmin ≤ s.card ∧ s.card ≤ SP.w) →
      ∃ (B : StepApprox α Val) (negEx : Finset ιV),
        B.Wf SP.cmin SP.w SP.p ∧
        negEx.card ≤ M * SP.errCap ∧
        (∀ x, A.eval (SP.Sat x) ≤ B.eval (SP.Sat x)) ∧
        (∀ b ∈ SP.V, b ∉ negEx → B.eval (SP.Sat (SP.vMap b)) ≤ A.eval (SP.Sat (SP.vMap b))) from
    hrec _ A rfl hA
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro A hM hA
    by_cases hov : ∃ d ∈ Finset.Icc SP.cmin SP.w,
        sunflowerBound SP.p d < (A.terms.filter fun s => s.card = d).card
    · obtain ⟨d, hdIcc, hbig⟩ := hov
      obtain ⟨A₁, badSet, hA₁_cards, hpot_lt, hbad_le, hpos₀, hv₀⟩ :=
        exists_plucked_step SP A hA (mem_Icc.1 hdIcc).2 hbig
      rw [hM] at hpot_lt
      obtain ⟨B, negEx₁, hBWf, hneg₁, hpos₁, hv₁⟩ :=
        ih (∑ s ∈ A₁.terms, s.card) hpot_lt A₁ rfl hA₁_cards
      refine ⟨B, badSet ∪ negEx₁, hBWf, ?_, fun x => (hpos₀ x).trans (hpos₁ x),
        fun b hbV hbn => ?_⟩
      · calc (badSet ∪ negEx₁).card
            ≤ badSet.card + negEx₁.card := card_union_le _ _
          _ ≤ SP.errCap + (∑ s ∈ A₁.terms, s.card) * SP.errCap := Nat.add_le_add hbad_le hneg₁
          _ = ((∑ s ∈ A₁.terms, s.card) + 1) * SP.errCap := by ring
          _ ≤ M * SP.errCap := Nat.mul_le_mul_right _ hpot_lt
      · exact (hv₁ b hbV fun h => hbn (mem_union_right _ h)).trans
          (hv₀ b hbV fun h => hbn (mem_union_left _ h))
    · push Not at hov
      exact ⟨A, ∅, ⟨hA, fun d hdc hdw => hov d (mem_Icc.2 ⟨hdc, hdw⟩)⟩,
        by simp only [card_empty, Nat.zero_le], fun _ => le_rfl, fun _ _ _ => le_rfl⟩

private def StepApprox.extTerms {α Val : Type*} [DecidableEq α] (A : StepApprox α Val) :
    Finset (Finset α) :=
  insert ∅ A.terms

private def StepApprox.extVal {α Val : Type*} [DecidableEq α] (A : StepApprox α Val)
    (s : Finset α) : Val :=
  if s = ∅ then A.bot else A.val s

private theorem StepApprox.ne_empty_of_cards {cmin w : ℕ} {α Val : Type*} (hcmin : 1 ≤ cmin)
    {A : StepApprox α Val} (hA : ∀ s ∈ A.terms, cmin ≤ s.card ∧ s.card ≤ w) {s : Finset α}
    (hs : s ∈ A.terms) : s ≠ ∅ :=
  ne_empty_iff_nonempty.2 (card_pos.1 (hcmin.trans (hA s hs).1))

private theorem StepApprox.extVal_le_eval {α Val : Type*} [DecidableEq α] [LinearOrder Val]
    {P : Finset α → Prop} {A : StepApprox α Val} {s : Finset α}
    (hs : s ∈ A.extTerms) (hPs : s ≠ ∅ → P s) : A.extVal s ≤ A.eval P := by
  by_cases hs0 : s = ∅
  · subst hs0
    simpa only [StepApprox.extVal, ↓reduceIte] using A.bot_le_eval P
  · have hs' : s ∈ A.terms := by
      rcases mem_insert.1 hs with rfl | h
      · exact absurd rfl hs0
      · exact h
    simpa only [StepApprox.extVal, hs0, ↓reduceIte] using A.val_le_eval P hs' (hPs hs0)

private def binPairs {α Val : Type*} [DecidableEq α] (A₁ A₂ : StepApprox α Val) :
    Finset (Finset α × Finset α) :=
  A₁.extTerms ×ˢ A₂.extTerms

private def binMidPairs {α Val : Type*} [DecidableEq α] (cmin w : ℕ) (A₁ A₂ : StepApprox α Val) :
    Finset (Finset α × Finset α) :=
  (binPairs A₁ A₂).filter fun st => cmin ≤ (st.1 ∪ st.2).card ∧ (st.1 ∪ st.2).card ≤ w

private def binBigPairs {α Val : Type*} [DecidableEq α] (w : ℕ) (A₁ A₂ : StepApprox α Val) :
    Finset (Finset α × Finset α) :=
  (binPairs A₁ A₂).filter fun st => w < (st.1 ∪ st.2).card

private def binFiber {α Val : Type*} [DecidableEq α] (cmin w : ℕ) (A₁ A₂ : StepApprox α Val)
    (u : Finset α) : Finset (Finset α × Finset α) :=
  (binMidPairs cmin w A₁ A₂).filter fun st => st.1 ∪ st.2 = u

private noncomputable def binRawVal {α Val : Type*} [DecidableEq α] [LinearOrder Val]
    (cmin w : ℕ) (g : Val → Val → Val) (A₁ A₂ : StepApprox α Val) (u : Finset α) : Val :=
  if hu : (binFiber cmin w A₁ A₂ u).Nonempty then
    ((binFiber cmin w A₁ A₂ u).image fun st => g (A₁.extVal st.1) (A₂.extVal st.2)).max'
      (hu.image _)
  else
    g A₁.bot A₂.bot

private noncomputable def binRawApprox {α Val : Type*} [DecidableEq α] [LinearOrder Val]
    (cmin w : ℕ) (g : Val → Val → Val) (A₁ A₂ : StepApprox α Val) : StepApprox α Val where
  bot := g A₁.bot A₂.bot
  terms := (binMidPairs cmin w A₁ A₂).image fun st => st.1 ∪ st.2
  val := binRawVal cmin w g A₁ A₂

private theorem card_binPairs_le {cmin w p cap : ℕ} {α Val : Type*} [DecidableEq α]
    (hp : 2 ≤ p) (hcap : (w + 1 - cmin + 1) * sunflowerBound p w ≤ cap)
    {A₁ A₂ : StepApprox α Val} (hA₁ : A₁.Wf cmin w p) (hA₂ : A₂.Wf cmin w p) :
    (binPairs A₁ A₂).card ≤ cap ^ 2 := by
  have hc1 := (card_insert_le ∅ A₁.terms).trans (A₁.card_terms_succ_le hp hcap hA₁)
  have hc2 := (card_insert_le ∅ A₂.terms).trans (A₂.card_terms_succ_le hp hcap hA₂)
  rw [binPairs, card_product, sq]
  exact Nat.mul_le_mul hc1 hc2

private theorem binRawApprox_cards {cmin w : ℕ} {α Val : Type*} [DecidableEq α] [LinearOrder Val]
    (g : Val → Val → Val) (A₁ A₂ : StepApprox α Val) :
    ∀ u ∈ (binRawApprox cmin w g A₁ A₂).terms, cmin ≤ u.card ∧ u.card ≤ w := by
  intro u hu
  obtain ⟨st, hst, rfl⟩ := mem_image.1 hu
  exact (mem_filter.1 hst).2

private theorem sum_card_binRawApprox_le {cmin w p cap : ℕ} {α Val : Type*} [DecidableEq α]
    [LinearOrder Val] (hp : 2 ≤ p) (hcap : (w + 1 - cmin + 1) * sunflowerBound p w ≤ cap)
    (g : Val → Val → Val) {A₁ A₂ : StepApprox α Val}
    (hA₁ : A₁.Wf cmin w p) (hA₂ : A₂.Wf cmin w p) :
    ∑ u ∈ (binRawApprox cmin w g A₁ A₂).terms, u.card ≤ w * cap ^ 2 := by
  have hcards := binRawApprox_cards (cmin := cmin) (w := w) g A₁ A₂
  calc ∑ u ∈ (binRawApprox cmin w g A₁ A₂).terms, u.card
      ≤ ∑ _u ∈ (binRawApprox cmin w g A₁ A₂).terms, w := sum_le_sum fun u hu => (hcards u hu).2
    _ = (binRawApprox cmin w g A₁ A₂).terms.card * w := by rw [sum_const, smul_eq_mul]
    _ ≤ (binPairs A₁ A₂).card * w :=
        Nat.mul_le_mul_right w (card_image_le.trans (card_filter_le _ _))
    _ ≤ cap ^ 2 * w := Nat.mul_le_mul_right w (card_binPairs_le hp hcap hA₁ hA₂)
    _ = w * cap ^ 2 := Nat.mul_comm _ _

private theorem card_binPosEx_le {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α] [DecidableEq ιU]
    (SP : StepSpec m α ιU ιV) [∀ a s, Decidable (SP.PosSat a s)]
    {A₁ A₂ : StepApprox α Val} (hA₁ : A₁.Wf SP.cmin SP.w SP.p) (hA₂ : A₂.Wf SP.cmin SP.w SP.p) :
    ((binBigPairs SP.w A₁ A₂).biUnion fun st =>
        SP.U.filter fun a => SP.PosSat a (st.1 ∪ st.2)).card ≤ SP.cap ^ 2 * SP.capU := by
  have hbig : ∀ {u : Finset α}, SP.w < u.card →
      (SP.U.filter fun a => SP.PosSat a u).card ≤ SP.capU := fun {u} hu => by
    obtain ⟨t, htu, ht⟩ := exists_subset_card_eq (s := u) (n := SP.w + 1) (by omega)
    exact SP.hcapU t ht _ (filter_subset _ _) fun a ha =>
      SP.hPos_anti a (mem_filter.1 ha).1 htu (mem_filter.1 ha).2
  calc ((binBigPairs SP.w A₁ A₂).biUnion fun st =>
        SP.U.filter fun a => SP.PosSat a (st.1 ∪ st.2)).card
      ≤ ∑ st ∈ binBigPairs SP.w A₁ A₂, (SP.U.filter fun a => SP.PosSat a (st.1 ∪ st.2)).card :=
        card_biUnion_le
    _ ≤ ∑ _st ∈ binBigPairs SP.w A₁ A₂, SP.capU :=
        sum_le_sum fun st hst => hbig (mem_filter.1 hst).2
    _ = (binBigPairs SP.w A₁ A₂).card * SP.capU := by rw [sum_const, smul_eq_mul]
    _ ≤ SP.cap ^ 2 * SP.capU :=
        Nat.mul_le_mul_right _ ((card_filter_le _ _).trans
          (card_binPairs_le SP.hp SP.hcap hA₁ hA₂))

private theorem eval_binRawApprox_pos {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV) (g : Val → Val → Val)
    {A₁ A₂ : StepApprox α Val} (hA₁ : A₁.Wf SP.cmin SP.w SP.p) (hA₂ : A₂.Wf SP.cmin SP.w SP.p)
    {a : ιU} (haU : a ∈ SP.U)
    (ha : ∀ st ∈ binBigPairs SP.w A₁ A₂, ¬ SP.PosSat a (st.1 ∪ st.2)) :
    g (A₁.eval (SP.Sat (SP.uMap a))) (A₂.eval (SP.Sat (SP.uMap a))) ≤
      (binRawApprox SP.cmin SP.w g A₁ A₂).eval (SP.Sat (SP.uMap a)) := by
  have hatt : ∀ {A : StepApprox α Val}, A.Wf SP.cmin SP.w SP.p →
      ∃ s ∈ A.extTerms, SP.PosSat a s ∧ A.eval (SP.Sat (SP.uMap a)) = A.extVal s := by
    intro A hAW
    rcases A.eval_eq_bot_or_exists (SP.Sat (SP.uMap a)) with hbot | ⟨s, hs, hcs, heq⟩
    · exact ⟨∅, mem_insert_self _ _, SP.hPos_empty a haU,
        by simp only [StepApprox.extVal, ↓reduceIte, hbot]⟩
    · exact ⟨s, mem_insert_of_mem hs, SP.hPos_of_sat a haU (hAW.1 s hs).1 hcs,
        by simp only [StepApprox.extVal, StepApprox.ne_empty_of_cards SP.hcmin hAW.1 hs,
          ↓reduceIte, heq]⟩
  obtain ⟨s₁, hs₁, hP₁, heq₁⟩ := hatt hA₁
  obtain ⟨s₂, hs₂, hP₂, heq₂⟩ := hatt hA₂
  have hmemP : (s₁, s₂) ∈ binPairs A₁ A₂ := mem_product.2 ⟨hs₁, hs₂⟩
  have hPu : SP.PosSat a (s₁ ∪ s₂) := SP.hPos_union a haU hP₁ hP₂
  rw [heq₁, heq₂]
  by_cases hemp : s₁ = ∅ ∧ s₂ = ∅
  · rcases hemp with ⟨rfl, rfl⟩
    simp only [StepApprox.extVal, ↓reduceIte]
    exact (binRawApprox SP.cmin SP.w g A₁ A₂).bot_le_eval _
  · have hcard_lo : SP.cmin ≤ (s₁ ∪ s₂).card := by
      by_cases h1 : s₁ = ∅
      · have h2 : s₂ ≠ ∅ := fun h => hemp ⟨h1, h⟩
        have hs₂' : s₂ ∈ A₂.terms := (mem_insert.1 hs₂).resolve_left h2
        exact (hA₂.1 s₂ hs₂').1.trans (card_le_card subset_union_right)
      · have hs₁' : s₁ ∈ A₁.terms := (mem_insert.1 hs₁).resolve_left h1
        exact (hA₁.1 s₁ hs₁').1.trans (card_le_card subset_union_left)
    have hcard_hi : (s₁ ∪ s₂).card ≤ SP.w := by
      by_contra hgt
      exact ha (s₁, s₂) (mem_filter.2 ⟨hmemP, Nat.lt_of_not_ge hgt⟩) hPu
    have hmid : (s₁, s₂) ∈ binMidPairs SP.cmin SP.w A₁ A₂ :=
      mem_filter.2 ⟨hmemP, hcard_lo, hcard_hi⟩
    have hu_mem : s₁ ∪ s₂ ∈ (binRawApprox SP.cmin SP.w g A₁ A₂).terms := mem_image_of_mem _ hmid
    have hfib : (s₁, s₂) ∈ binFiber SP.cmin SP.w A₁ A₂ (s₁ ∪ s₂) := mem_filter.2 ⟨hmid, rfl⟩
    have hle_val : g (A₁.extVal s₁) (A₂.extVal s₂) ≤
        binRawVal SP.cmin SP.w g A₁ A₂ (s₁ ∪ s₂) := by
      rw [binRawVal, dite_eq_left ⟨(s₁, s₂), hfib⟩]
      exact le_max' _ _ (mem_image_of_mem (fun st => g (A₁.extVal st.1) (A₂.extVal st.2)) hfib)
    exact hle_val.trans ((binRawApprox SP.cmin SP.w g A₁ A₂).val_le_eval _ hu_mem
      (SP.hSat_of_pos a haU hcard_lo hPu))

private theorem eval_binRawApprox_neg {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV) (g : Val → Val → Val)
    (hmono : ∀ ⦃a₁ a₂ b₁ b₂⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → g a₁ b₁ ≤ g a₂ b₂)
    (A₁ A₂ : StepApprox α Val) (x : Fin m → Bool) :
    (binRawApprox SP.cmin SP.w g A₁ A₂).eval (SP.Sat x) ≤
      g (A₁.eval (SP.Sat x)) (A₂.eval (SP.Sat x)) := by
  rw [StepApprox.eval_le_iff]
  refine ⟨hmono (A₁.bot_le_eval _) (A₂.bot_le_eval _), fun u hu hcu => ?_⟩
  obtain ⟨st₀, hst₀, rfl⟩ := mem_image.1 hu
  change binRawVal SP.cmin SP.w g A₁ A₂ (st₀.1 ∪ st₀.2) ≤ _
  rw [binRawVal, dite_eq_left ⟨st₀, mem_filter.2 ⟨hst₀, rfl⟩⟩, max'_le_iff]
  intro v hv
  obtain ⟨st, hst_fib, rfl⟩ := mem_image.1 hv
  have hst_P : st ∈ binPairs A₁ A₂ := (mem_filter.1 (mem_filter.1 hst_fib).1).1
  have hcu' : SP.Sat x (st.1 ∪ st.2) := (mem_filter.1 hst_fib).2.symm ▸ hcu
  exact hmono
    (A₁.extVal_le_eval (mem_product.1 hst_P).1 fun _ => SP.hSat_anti x subset_union_left hcu')
    (A₂.extVal_le_eval (mem_product.1 hst_P).2 fun _ => SP.hSat_anti x subset_union_right hcu')

private theorem exists_approx_of_bin {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV)
    (g : Val → Val → Val) (hmono : ∀ ⦃a₁ a₂ b₁ b₂⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → g a₁ b₁ ≤ g a₂ b₂)
    {A₁ A₂ : StepApprox α Val} (hA₁ : A₁.Wf SP.cmin SP.w SP.p) (hA₂ : A₂.Wf SP.cmin SP.w SP.p) :
    ∃ (B : StepApprox α Val) (posEx : Finset ιU) (negEx : Finset ιV),
      B.Wf SP.cmin SP.w SP.p ∧
      posEx.card ≤ SP.cap ^ 2 * SP.capU ∧
      negEx.card ≤ SP.w * SP.cap ^ 2 * SP.errCap ∧
      (∀ a ∈ SP.U, a ∉ posEx →
        g (A₁.eval (SP.Sat (SP.uMap a))) (A₂.eval (SP.Sat (SP.uMap a))) ≤
          B.eval (SP.Sat (SP.uMap a))) ∧
      (∀ b ∈ SP.V, b ∉ negEx →
        B.eval (SP.Sat (SP.vMap b)) ≤
          g (A₁.eval (SP.Sat (SP.vMap b))) (A₂.eval (SP.Sat (SP.vMap b)))) := by
  classical
  let raw := binRawApprox SP.cmin SP.w g A₁ A₂
  let posEx : Finset ιU :=
    (binBigPairs SP.w A₁ A₂).biUnion fun st => SP.U.filter fun a => SP.PosSat a (st.1 ∪ st.2)
  obtain ⟨B, negEx, hBWf, hneg_card, hraw_le_B, hB_le_raw⟩ :=
    exists_plucked SP raw (binRawApprox_cards g A₁ A₂)
  refine ⟨B, posEx, negEx, hBWf, card_binPosEx_le SP hA₁ hA₂,
    hneg_card.trans (Nat.mul_le_mul_right _ (sum_card_binRawApprox_le SP.hp SP.hcap g hA₁ hA₂)),
    fun a haU ha => ?_,
    fun b hbV hb => (hB_le_raw b hbV hb).trans (eval_binRawApprox_neg SP g hmono A₁ A₂ _)⟩
  have ha' : ∀ st ∈ binBigPairs SP.w A₁ A₂, ¬ SP.PosSat a (st.1 ∪ st.2) :=
    fun st hst hP => ha (mem_biUnion.2 ⟨st, hst, mem_filter.2 ⟨haU, hP⟩⟩)
  exact (eval_binRawApprox_pos SP g hA₁ hA₂ haU ha').trans (hraw_le_B (SP.uMap a))

private theorem exists_wire_approx_step {m t : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV) (D : MonRealDAG m Val)
    (ht_lt : t < D.size) (approx₀ : (i : Fin t) → StepApprox α Val)
    (posEx₀ : Finset ιU) (negEx₀ : Finset ιV)
    (hWf₀ : ∀ i : Fin t, (approx₀ i).Wf SP.cmin SP.w SP.p)
    (hU₀ : ∀ a ∈ SP.U, a ∉ posEx₀ → ∀ i : Fin t,
      D.evalWire (SP.uMap a) ⟨i.val, Nat.lt_trans i.isLt ht_lt⟩ ≤
        (approx₀ i).eval (SP.Sat (SP.uMap a)))
    (hV₀ : ∀ b ∈ SP.V, b ∉ negEx₀ → ∀ i : Fin t,
      (approx₀ i).eval (SP.Sat (SP.vMap b)) ≤
        D.evalWire (SP.vMap b) ⟨i.val, Nat.lt_trans i.isLt ht_lt⟩) :
    ∃ (A : StepApprox α Val) (pos₁ : Finset ιU) (neg₁ : Finset ιV),
      A.Wf SP.cmin SP.w SP.p ∧
      pos₁.card ≤ (if (D.gates ⟨t, ht_lt⟩).isBin then 1 else 0) * (SP.cap ^ 2 * SP.capU) ∧
      neg₁.card ≤ (if (D.gates ⟨t, ht_lt⟩).isBin then 1 else 0) *
        (SP.w * SP.cap ^ 2 * SP.errCap) ∧
      (∀ a ∈ SP.U, a ∉ posEx₀ → a ∉ pos₁ →
        D.evalWire (SP.uMap a) ⟨t, ht_lt⟩ ≤ A.eval (SP.Sat (SP.uMap a))) ∧
      (∀ b ∈ SP.V, b ∉ negEx₀ → b ∉ neg₁ →
        A.eval (SP.Sat (SP.vMap b)) ≤ D.evalWire (SP.vMap b) ⟨t, ht_lt⟩) := by
  cases hg : D.gates ⟨t, ht_lt⟩ with
  | const c =>
    let A : StepApprox α Val := ⟨c, ∅, fun _ => c⟩
    refine ⟨A, ∅, ∅, ⟨by simp [A], by simp [A]⟩, by simp, by simp,
      fun a _ _ _ => ?_, fun b _ _ _ => ?_⟩
    · rw [D.evalWire_const (SP.uMap a) ⟨t, ht_lt⟩ c hg]
      exact A.bot_le_eval _
    · rw [D.evalWire_const (SP.vMap b) ⟨t, ht_lt⟩ c hg, StepApprox.eval_le_iff]
      exact ⟨le_rfl, by simp [A]⟩
  | var e v₀ v₁ hle =>
    let A : StepApprox α Val := ⟨v₀, {SP.varTerm e}, fun _ => v₁⟩
    have hAWf : A.Wf SP.cmin SP.w SP.p := ⟨fun s hs => by
        rw [mem_singleton.1 hs]
        exact SP.hvar_card e,
      fun d _ _ => (card_filter_le _ _).trans
        ((card_singleton _).trans_le (sunflowerBound_pos SP.hp d))⟩
    refine ⟨A, ∅, ∅, hAWf, by simp, by simp, fun a _ _ _ => ?_, fun b _ _ _ => ?_⟩
    · rw [D.evalWire_var (SP.uMap a) ⟨t, ht_lt⟩ e v₀ v₁ hle hg]
      cases hue : SP.uMap a e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact A.bot_le_eval _
      · simp only [↓reduceIte]
        exact A.val_le_eval _ (mem_singleton_self _) ((SP.hvar_sat (SP.uMap a) e).2 hue)
    · rw [D.evalWire_var (SP.vMap b) ⟨t, ht_lt⟩ e v₀ v₁ hle hg, StepApprox.eval_le_iff]
      refine ⟨by cases SP.vMap b e <;> simp [A, hle], fun s hs hc => ?_⟩
      rw [mem_singleton.1 hs, SP.hvar_sat] at hc
      simp [A, hc]
  | unary i f hf =>
    refine ⟨(approx₀ i).mapUnary f, ∅, ∅, hWf₀ i, by simp, by simp,
      fun a haU ha0 _ => ?_, fun b hbV hb0 _ => ?_⟩
    · rw [D.evalWire_unary (SP.uMap a) ⟨t, ht_lt⟩ i f hf hg, StepApprox.eval_mapUnary _ hf]
      exact hf (hU₀ a haU ha0 i)
    · rw [D.evalWire_unary (SP.vMap b) ⟨t, ht_lt⟩ i f hf hg, StepApprox.eval_mapUnary _ hf]
      exact hf (hV₀ b hbV hb0 i)
  | bin i j g hgm =>
    obtain ⟨B, pos₁, neg₁, hBWf, hpos₁, hneg₁, hU₁, hV₁⟩ :=
      exists_approx_of_bin SP g hgm (hWf₀ i) (hWf₀ j)
    refine ⟨B, pos₁, neg₁, hBWf, by simpa [MonRealGate.isBin] using hpos₁,
      by simpa [MonRealGate.isBin] using hneg₁,
      fun a haU ha0 ha1 => ?_, fun b hbV hb0 hb1 => ?_⟩
    · rw [D.evalWire_bin (SP.uMap a) ⟨t, ht_lt⟩ i j g hgm hg]
      exact (hgm (hU₀ a haU ha0 i) (hU₀ a haU ha0 j)).trans (hU₁ a haU ha1)
    · rw [D.evalWire_bin (SP.vMap b) ⟨t, ht_lt⟩ i j g hgm hg]
      exact (hV₁ b hbV hb1).trans (hgm (hV₀ b hbV hb0 i) (hV₀ b hbV hb0 j))

private theorem exists_wire_approxs {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV) (D : MonRealDAG m Val) :
    ∀ (t : ℕ) (ht : t ≤ D.size),
      ∃ (approx : (i : Fin t) → StepApprox α Val) (posEx : Finset ιU) (negEx : Finset ιV),
        (∀ i : Fin t, (approx i).Wf SP.cmin SP.w SP.p) ∧
        posEx.card ≤ ((List.finRange t).countP fun i =>
          (D.gates ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩).isBin) * (SP.cap ^ 2 * SP.capU) ∧
        negEx.card ≤ ((List.finRange t).countP fun i =>
          (D.gates ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩).isBin) *
          (SP.w * SP.cap ^ 2 * SP.errCap) ∧
        (∀ a ∈ SP.U, a ∉ posEx → ∀ i : Fin t,
          D.evalWire (SP.uMap a) ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩ ≤
            (approx i).eval (SP.Sat (SP.uMap a))) ∧
        (∀ b ∈ SP.V, b ∉ negEx → ∀ i : Fin t,
          (approx i).eval (SP.Sat (SP.vMap b)) ≤
            D.evalWire (SP.vMap b) ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun i => i.elim0, ∅, ∅, fun i => i.elim0, by simp, by simp,
      fun _ _ _ i => i.elim0, fun _ _ _ i => i.elim0⟩
  | succ t ih =>
    intro ht
    have ht_lt : t < D.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
    obtain ⟨approx₀, posEx₀, negEx₀, hWf₀, hpos₀, hneg₀, hU₀, hV₀⟩ := ih (Nat.le_of_lt ht_lt)
    have hcount_eq : ((List.finRange (t + 1)).countP fun i =>
          (D.gates ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩).isBin) =
        ((List.finRange t).countP fun i =>
          (D.gates ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt ht_lt)⟩).isBin) +
        (if (D.gates ⟨t, ht_lt⟩).isBin then 1 else 0) := by
      rw [List.finRange_succ_last, List.countP_append, List.countP_singleton, List.countP_map]
      rfl
    obtain ⟨A, pos₁, neg₁, hAWf, hpos₁, hneg₁, hU₁, hV₁⟩ :=
      exists_wire_approx_step SP D ht_lt approx₀ posEx₀ negEx₀ hWf₀ hU₀ hV₀
    let extend : (i : Fin (t + 1)) → StepApprox α Val := fun i =>
      if h : i.val < t then approx₀ ⟨i.val, h⟩ else A
    have hext_last {i : Fin (t + 1)} (h : ¬ i.val < t) :
        (⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩ : Fin D.size) = ⟨t, ht_lt⟩ := by
      have hi := i.isLt
      have hit : i.val = t := by omega
      exact Fin.ext hit
    refine ⟨extend, posEx₀ ∪ pos₁, negEx₀ ∪ neg₁, fun i => ?_, ?_, ?_,
      fun a haU ha i => ?_, fun b hbV hb i => ?_⟩
    · dsimp only [extend]
      split_ifs with h
      · exact hWf₀ ⟨i.val, h⟩
      · exact hAWf
    · rw [hcount_eq, Nat.add_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hpos₀ hpos₁)
    · rw [hcount_eq, Nat.add_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hneg₀ hneg₁)
    · dsimp only [extend]
      split_ifs with h
      · exact hU₀ a haU (fun hm => ha (mem_union_left _ hm)) ⟨i.val, h⟩
      · rw [hext_last h]
        exact hU₁ a haU (fun hm => ha (mem_union_left _ hm)) (fun hm => ha (mem_union_right _ hm))
    · dsimp only [extend]
      split_ifs with h
      · exact hV₀ b hbV (fun hm => hb (mem_union_left _ hm)) ⟨i.val, h⟩
      · rw [hext_last h]
        exact hV₁ b hbV (fun hm => hb (mem_union_left _ hm)) (fun hm => hb (mem_union_right _ hm))

/-- **Unified Pudlák–Razborov step-function dichotomy for `MonRealDAG`** [Pudlak1997],
[Razborov1985]. Over any `[LinearOrder Val]` and term universe `α`, if
`D : MonRealDAG m Val` separates `(U, uMap)` (`∀ a ∈ U, τ ≤ D.eval (uMap a)`) from `(V, vMap)`
(`∀ b ∈ V, ¬ τ ≤ D.eval (vMap b)`), then either positive truncation covers `U`, negative plucking
errors cover `V`, or there is a nonempty family `F` of terms with cardinalities in `[cmin, w]`
whose `Sat`-accepted subset of `V` has size at most `D.binCount * (w * cap ^ 2 * errCap)`. -/
public theorem monRealDAG_stepApprox_dichotomy {m cmin w p cap capU errCap : ℕ}
    {α ιU ιV Val : Type*} [DecidableEq α] [LinearOrder Val]
    {Sat : (Fin m → Bool) → Finset α → Prop} {PosSat : ιU → Finset α → Prop}
    {uMap : ιU → Fin m → Bool} {vMap : ιV → Fin m → Bool}
    {U : Finset ιU} {V : Finset ιV}
    {bad : Finset (Finset α) → Finset α → Finset ιV} {varTerm : Fin m → Finset α}
    (hcmin : 1 ≤ cmin) (hp : 2 ≤ p)
    (hcap : (w + 1 - cmin + 1) * sunflowerBound p w ≤ cap)
    (hSat_anti : ∀ (x : Fin m → Bool) ⦃s t : Finset α⦄, s ⊆ t → Sat x t → Sat x s)
    (hSat_small : ∀ b ∈ V, ∀ ⦃K : Finset α⦄, K.card < cmin → Sat (vMap b) K)
    (hPos_empty : ∀ a ∈ U, PosSat a ∅)
    (hPos_of_sat : ∀ a ∈ U, ∀ ⦃s : Finset α⦄, cmin ≤ s.card → Sat (uMap a) s → PosSat a s)
    (hPos_union : ∀ a ∈ U, ∀ ⦃s₁ s₂ : Finset α⦄,
      PosSat a s₁ → PosSat a s₂ → PosSat a (s₁ ∪ s₂))
    (hPos_anti : ∀ a ∈ U, ∀ ⦃t s : Finset α⦄, t ⊆ s → PosSat a s → PosSat a t)
    (hSat_of_pos : ∀ a ∈ U, ∀ ⦃u : Finset α⦄, cmin ≤ u.card → PosSat a u → Sat (uMap a) u)
    (hcapU : ∀ t : Finset α, t.card = w + 1 →
      ∀ S ⊆ U, (∀ a ∈ S, PosSat a t) → S.card ≤ capU)
    (hbad_card : ∀ (S : Finset (Finset α)) (K : Finset α),
      S.card = p → IsSunflower S K → (∀ s ∈ S, s.card ≤ w) → (bad S K).card ≤ errCap)
    (hbad_sound : ∀ (S : Finset (Finset α)) (K : Finset α),
      ∀ b ∈ V, b ∉ bad S K → Sat (vMap b) K → ∃ s ∈ S, Sat (vMap b) s)
    (hvar_card : ∀ e : Fin m, cmin ≤ (varTerm e).card ∧ (varTerm e).card ≤ w)
    (hvar_sat : ∀ (x : Fin m → Bool) (e : Fin m), Sat x (varTerm e) ↔ x e = true)
    (D : MonRealDAG m Val) (τ : Val)
    (hU : ∀ a ∈ U, τ ≤ D.eval (uMap a)) (hV : ∀ b ∈ V, ¬ τ ≤ D.eval (vMap b)) :
    U.card ≤ D.binCount * (cap ^ 2 * capU) ∨
      V.card ≤ D.binCount * (w * cap ^ 2 * errCap) ∨
      ∃ (F : Finset (Finset α)) (acc : Finset ιV),
        F.Nonempty ∧
        (∀ s ∈ F, cmin ≤ s.card ∧ s.card ≤ w) ∧
        (∀ b ∈ V, (∃ s ∈ F, Sat (vMap b) s) → b ∈ acc) ∧
        acc.card ≤ D.binCount * (w * cap ^ 2 * errCap) := by
  classical
  refine or_iff_not_imp_left.2 fun hpos_lt => ?_
  replace hpos_lt := Nat.lt_of_not_ge hpos_lt
  let SP : StepSpec m α ιU ιV :=
    { cmin, w, p, cap, capU, errCap, Sat, PosSat, uMap, vMap, U, V, bad, varTerm
      hcmin, hp, hcap, hSat_anti, hSat_small, hPos_empty, hPos_of_sat, hPos_union, hPos_anti
      hSat_of_pos, hcapU, hbad_card, hbad_sound, hvar_card, hvar_sat }
  obtain ⟨approx, posEx, negEx, hWf, hpos_card, hneg_card, hU_apx, hV_apx⟩ :=
    exists_wire_approxs SP D D.size le_rfl
  let lastIdx : Fin D.size := ⟨D.size - 1, Nat.sub_lt D.hPos Nat.zero_lt_one⟩
  set B := approx lastIdx
  have hBWf : B.Wf cmin w p := hWf lastIdx
  obtain ⟨a, haU, ha_not⟩ : ∃ a ∈ U, a ∉ posEx := by
    by_contra! hall
    exact absurd (card_le_card fun x hx => hall x hx) (not_le_of_gt (hpos_card.trans_lt hpos_lt))
  have hτ_le_Bu : τ ≤ B.eval (Sat (uMap a)) := (hU a haU).trans (hU_apx a haU ha_not lastIdx)
  by_cases hbot : τ ≤ B.bot
  · refine Or.inl ((card_le_card fun b hbV => ?_).trans hneg_card)
    by_contra hbn
    exact hV b hbV (hbot.trans ((B.bot_le_eval _).trans (hV_apx b hbV hbn lastIdx)))
  · refine Or.inr ⟨B.terms.filter fun s => τ ≤ B.val s, negEx, ?_,
      fun s hs => hBWf.1 s (mem_filter.1 hs).1, fun b hbV ⟨s, hsF, hsb⟩ => ?_, hneg_card⟩
    · rcases B.eval_eq_bot_or_exists (Sat (uMap a)) with heq | ⟨s, hs, _, heq⟩
      · exact absurd (heq ▸ hτ_le_Bu) hbot
      · exact ⟨s, mem_filter.2 ⟨hs, heq ▸ hτ_le_Bu⟩⟩
    · by_contra hbn
      have hτ_b : τ ≤ B.eval (Sat (vMap b)) :=
        (mem_filter.1 hsF).2.trans (B.val_le_eval _ (mem_filter.1 hsF).1 hsb)
      exact hV b hbV (hτ_b.trans (hV_apx b hbV hbn lastIdx))

/-- **Razborov–Pudlák dichotomy for `MonRealDAG`:** any `MonRealDAG (edgeCount n) V` separating
`k`-cliques from `(k - 1)`-colorings at threshold `tau` exhausts either the positive truncation
budget or the negative plucking budget. -/
private theorem choose_le_or_pow_le_mul_binCount {n k w p : ℕ} {V : Type*} [LinearOrder V]
    (hp : 2 ≤ p) (hw : 2 ≤ w) (hwk : w + 1 ≤ k) (hr : 2 * w ^ 2 ≤ k - 1)
    (D : MonRealDAG (edgeCount n) V) (tau : V)
    (hPos : ∀ s : Finset (Fin n), s.card = k → tau ≤ D.eval (ofFinset s))
    (hNeg : ∀ col : Fin n → Fin (k - 1), ¬ tau ≤ D.eval (ofColoring col)) :
    n.choose k ≤ D.binCount * (termCap p w ^ 2 * (n - (w + 1)).choose (k - (w + 1))) ∨
      (k - 1) ^ n ≤
        2 * (D.binCount * (w * termCap p w ^ 2 * Negative.pluckErrorCap n (k - 1) p w)) := by
  by_cases hkn : k ≤ n
  · have hn : 0 < n := by omega
    have hdich := monRealDAG_stepApprox_dichotomy (Val := V) (cmin := 2) (w := w) (p := p)
      (cap := termCap p w) (capU := (n - (w + 1)).choose (k - (w + 1)))
      (errCap := Negative.pluckErrorCap n (k - 1) p w)
      (Sat := Contains) (PosSat := fun (c : CliqueSet n k) s => s ⊆ c.val)
      (uMap := fun c => ofFinset c.val) (vMap := ofColoring (r := k - 1))
      (U := univ) (V := univ) (bad := Negative.sunflowerBad (k - 1))
      (varTerm := fun e => ((edgeEquiv n).symm e).val.toFinset)
      (by omega) hp (by rw [show w + 1 - 2 + 1 = w by omega]; exact Nat.le_refl _)
      (fun _ _ _ hst ht => ht.mono hst)
      (fun _ _ _ hK => contains_of_card_le_one _ (by omega))
      (fun _ _ => empty_subset _)
      (fun _ _ _ hs hcs => subset_of_contains_ofFinset hs hcs)
      (fun _ _ _ _ h1 h2 => union_subset h1 h2)
      (fun _ _ _ _ hts hs => hts.trans hs)
      (fun c _ _ _ hsub => (contains_ofFinset c.val).mono hsub)
      (fun t ht S _ hS => (card_le_card fun c hc => Positive.mem_superCliques.2 (hS c hc)).trans
        (by rw [Positive.card_superCliques (by omega), ht]))
      (fun S K hSc hSK hSw => Negative.card_sunflowerBad_le hSc
        (hSK.2.imp fun _ _ h => h.subset) hSw)
      (fun S K col _ hgood hcK => by
        have hex : ∃ s ∈ S, Set.InjOn col s := by
          by_contra! hnone
          exact hgood (mem_filter.2 ⟨mem_univ _, contains_ofColoring_iff.1 hcK, hnone⟩)
        obtain ⟨s, hsS, hinj⟩ := hex
        exact ⟨s, hsS, contains_ofColoring_iff.2 hinj⟩)
      (fun e => by
        have h2 := Sym2.card_toFinset_of_not_isDiag _ ((edgeEquiv n).symm e).property
        exact ⟨by omega, by omega⟩)
      (fun x e => by rw [contains_toFinset_iff, Equiv.apply_symm_apply])
      D tau
      (fun c _ => hPos c.val (mem_powersetCard.1 c.property).2)
      (fun col _ => hNeg col)
    have hUcard : (univ : Finset (CliqueSet n k)).card = n.choose k := by
      rw [card_univ, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    have hVcard : (univ : Finset (Coloring n (k - 1))).card = (k - 1) ^ n := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rcases hdich with h1 | h2 | ⟨F, acc, hFne, hFw, hacc_sub, hacc_le⟩
    · exact Or.inl (hUcard ▸ h1)
    · refine Or.inr ?_
      have hV := hVcard ▸ h2
      omega
    · have hhalf := Negative.half_le_card_acceptedColorings (r := k - 1) hn hr
        (fun s hs => (hFw s hs).2) hFne
      have hsub : Negative.acceptedColorings (k - 1) F ⊆ acc :=
        fun col hcol => hacc_sub col (mem_univ _) (mem_filter.1 hcol).2
      exact Or.inr (hhalf.trans ((Nat.mul_le_mul_left 2 (card_le_card hsub)).trans
        (Nat.mul_le_mul_left 2 hacc_le)))
  · refine Or.inl ?_
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
    exact Nat.zero_le _

end StepApproximation

/-! ### Explicit Parameter Schedule and Exponential `MonRealDAG` Lower Bound -/

/-- Truncation width `rpR t = 2 ^ t` for the sunflower Clique–Coloring schedule. -/
@[expose] public def rpR (t : ℕ) : ℕ := 2 ^ t

/-- Internal sunflower petal count `rpP t = 8 * (t + 2) * rpR t`. -/
private def rpP (t : ℕ) : ℕ := 8 * (t + 2) * rpR t

/-- Clique size `rpK t = 4 * (rpR t) ^ 2 + 1` (chromatic threshold `rpK t - 1 = 4 * (rpR t) ^ 2`).
-/
@[expose] public def rpK (t : ℕ) : ℕ := 4 * (rpR t) ^ 2 + 1

/-- Vertex count `rpN t = 4 * (rpP t) ^ 2 * (rpR t) ^ 4 * rpK t` for the sunflower Clique–Coloring
schedule. -/
public def rpN (t : ℕ) : ℕ := 4 * (rpP t) ^ 2 * (rpR t) ^ 4 * rpK t

/-- Largest schedule index `t` with `rpN t ≤ n`, used to instantiate the sunflower step-function
lower bound on every vertex count `n ≥ rpN 1`. -/
public def rpT (n : ℕ) : ℕ := Nat.findGreatest (fun t => rpN t ≤ n) n

private theorem rpR_succ (t : ℕ) : rpR (t + 1) = 2 * rpR t := by
  simp only [rpR, pow_succ]
  ring

private theorem rpP_lt_succ (t : ℕ) : rpP t < rpP (t + 1) := by
  have hr : 1 ≤ rpR t := Nat.one_le_two_pow
  dsimp only [rpP]
  rw [rpR_succ]
  nlinarith

private theorem rpP_succ_le (t : ℕ) : rpP (t + 1) ≤ 3 * rpP t := by
  have hr : 1 ≤ rpR t := Nat.one_le_two_pow
  dsimp only [rpP]
  rw [rpR_succ]
  nlinarith

private theorem rpK_lt_succ (t : ℕ) : rpK t < rpK (t + 1) := by
  have hr : 1 ≤ rpR t := Nat.one_le_two_pow
  dsimp only [rpK]
  rw [rpR_succ]
  nlinarith

private theorem rpK_succ_le (t : ℕ) : rpK (t + 1) ≤ 4 * rpK t := by
  dsimp only [rpK]
  rw [rpR_succ]
  nlinarith

private theorem rpN_strictMono : StrictMono rpN := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  have hr_lt : rpR t < rpR (t + 1) := by
    change 2 ^ t < 2 ^ (t + 1)
    exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self t)
  have hp_lt : rpP t < rpP (t + 1) := rpP_lt_succ t
  have hk_lt : rpK t < rpK (t + 1) := rpK_lt_succ t
  have hp1_pos : 0 < rpP (t + 1) := by omega
  have hr1_pos : 0 < rpR (t + 1) := by omega
  have h1 : (rpP t) ^ 2 ≤ (rpP (t + 1)) ^ 2 := Nat.pow_le_pow_left hp_lt.le 2
  have h2 : (rpR t) ^ 4 ≤ (rpR (t + 1)) ^ 4 := Nat.pow_le_pow_left hr_lt.le 4
  dsimp only [rpN]
  calc 4 * (rpP t) ^ 2 * (rpR t) ^ 4 * rpK t
      ≤ 4 * (rpP (t + 1)) ^ 2 * (rpR (t + 1)) ^ 4 * rpK t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2)
    _ < 4 * (rpP (t + 1)) ^ 2 * (rpR (t + 1)) ^ 4 * rpK (t + 1) :=
        Nat.mul_lt_mul_of_pos_left hk_lt (by positivity)

private theorem rpN_succ_le (t : ℕ) : rpN (t + 1) ≤ 576 * rpN t := by
  calc rpN (t + 1) = 4 * (rpP (t + 1)) ^ 2 * (2 * rpR t) ^ 4 * rpK (t + 1) := by
        dsimp only [rpN]
        rw [rpR_succ]
    _ ≤ 4 * (3 * rpP t) ^ 2 * (2 * rpR t) ^ 4 * (4 * rpK t) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (rpP_succ_le t) 2)))
          (rpK_succ_le t)
    _ = 576 * rpN t := by
        dsimp only [rpN]
        ring

private theorem rpR_le_rpN (t : ℕ) : rpR t ≤ rpN t := by
  have hr : 1 ≤ rpR t := Nat.one_le_two_pow
  have hp : 1 ≤ rpP t := by dsimp only [rpP]; nlinarith
  have hk : 1 ≤ rpK t := by dsimp only [rpK]; omega
  have hp2 : 1 ≤ (rpP t) ^ 2 := one_le_pow₀ hp
  have hr4 : rpR t ≤ (rpR t) ^ 4 := by
    calc rpR t = rpR t * 1 := (mul_one _).symm
      _ ≤ rpR t * (rpR t) ^ 3 := Nat.mul_le_mul_left _ (one_le_pow₀ hr)
      _ = (rpR t) ^ 4 := by ring
  dsimp only [rpN]
  calc rpR t ≤ (rpR t) ^ 4 := hr4
    _ = 1 * 1 * (rpR t) ^ 4 * 1 := by ring
    _ ≤ 4 * (rpP t) ^ 2 * (rpR t) ^ 4 * rpK t :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hp2)) hk

private theorem succ_le_rpN (t : ℕ) : t + 1 ≤ rpN t :=
  (Nat.lt_two_pow_self (n := t)).trans_le (rpR_le_rpN t)

/-- `rpT` recovers `t` exactly on the schedule vertex counts `rpN t`. -/
public theorem rpT_rpN (t : ℕ) : rpT (rpN t) = t := by
  have hle : t ≤ rpT (rpN t) :=
    Nat.le_findGreatest (P := fun s => rpN s ≤ rpN t)
      ((Nat.le_succ t).trans (succ_le_rpN t)) le_rfl
  have hspec : rpN (rpT (rpN t)) ≤ rpN t :=
    Nat.findGreatest_spec (P := fun s => rpN s ≤ rpN t) (m := t)
      ((Nat.le_succ t).trans (succ_le_rpN t)) le_rfl
  have hge : rpT (rpN t) ≤ t := by
    by_contra hlt
    exact not_le.2 (rpN_strictMono (Nat.lt_of_not_ge hlt)) hspec
  omega

/-- The schedule index map `rpT` is monotone in the vertex count `n`. -/
public theorem rpT_mono : Monotone rpT := by
  intro n₁ n₂ h₁₂
  by_cases h0 : rpN 0 ≤ n₁
  · have hspec : rpN (rpT n₁) ≤ n₁ :=
      Nat.findGreatest_spec (P := fun s => rpN s ≤ n₁) (m := 0) (Nat.zero_le n₁) h0
    exact Nat.le_findGreatest (P := fun s => rpN s ≤ n₂)
      ((Nat.findGreatest_le _).trans h₁₂) (hspec.trans h₁₂)
  · have hzero : rpT n₁ = 0 := by
      by_contra hne
      have hspec : rpN (rpT n₁) ≤ n₁ :=
        Nat.findGreatest_of_ne_zero (P := fun s => rpN s ≤ n₁) rfl hne
      exact h0 ((rpN_strictMono.monotone (Nat.zero_le _)).trans hspec)
    rw [hzero]
    exact Nat.zero_le _

private theorem rpN_rpT_le {n : ℕ} (hn : rpN 1 ≤ n) : rpN (rpT n) ≤ n :=
  Nat.findGreatest_spec (P := fun s => rpN s ≤ n) (m := 1)
    ((Nat.le_succ 1).trans ((succ_le_rpN 1).trans hn)) hn

private theorem lt_rpN_rpT_succ {n : ℕ} (hn : rpN 1 ≤ n) : n < rpN (rpT n + 1) := by
  have hle : rpT n + 1 ≤ n := (succ_le_rpN (rpT n)).trans (rpN_rpT_le hn)
  exact Nat.lt_of_not_ge
    (Nat.findGreatest_is_greatest (P := fun s => rpN s ≤ n) (Nat.lt_succ_self (rpT n)) hle)

private theorem rpN_le_mul_sq_mul_pow_eight {t : ℕ} (ht : 1 ≤ t) :
    rpN t ≤ 1280 * (t + 2) ^ 2 * rpR t ^ 8 := by
  have hr2 : 2 ≤ rpR t := by
    change 2 ^ 1 ≤ 2 ^ t
    exact Nat.pow_le_pow_right (by omega) ht
  have hk_le : rpK t ≤ 5 * (rpR t) ^ 2 := by
    change 4 * (rpR t) ^ 2 + 1 ≤ 5 * (rpR t) ^ 2
    nlinarith
  calc rpN t = 4 * (8 * (t + 2) * rpR t) ^ 2 * (rpR t) ^ 4 * rpK t := rfl
    _ ≤ 4 * (8 * (t + 2) * rpR t) ^ 2 * (rpR t) ^ 4 * (5 * (rpR t) ^ 2) :=
        Nat.mul_le_mul_left _ hk_le
    _ = 1280 * (t + 2) ^ 2 * rpR t ^ 8 := by ring

private theorem lt_mul_log_sq_mul_rpR_rpT_pow_eight {n : ℕ} (hn : rpN 1 ≤ n) :
    n < 737280 * (Nat.log 2 n + 2) ^ 2 * rpR (rpT n) ^ 8 := by
  set t := rpT n
  have ht1 : 1 ≤ t := rpT_rpN 1 ▸ rpT_mono hn
  have hpow : 2 ^ t ≤ n := (rpR_le_rpN t).trans (rpN_rpT_le hn)
  have hlog : t ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) hpow
  calc n < rpN (t + 1) := lt_rpN_rpT_succ hn
    _ ≤ 576 * rpN t := rpN_succ_le t
    _ ≤ 576 * (1280 * (t + 2) ^ 2 * rpR t ^ 8) :=
        Nat.mul_le_mul_left 576 (rpN_le_mul_sq_mul_pow_eight ht1)
    _ = 737280 * (t + 2) ^ 2 * rpR t ^ 8 := by ring
    _ ≤ 737280 * (Nat.log 2 n + 2) ^ 2 * rpR t ^ 8 :=
        Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left 737280 (Nat.pow_le_pow_left (by omega) 2))

private theorem termCap_sq_le (p w : ℕ) (hw : 1 ≤ w) :
    termCap p w ^ 2 ≤ (p ^ 2 * w ^ 4) ^ w := by
  have hB : termCap p w ≤ (p * w ^ 2) ^ w := by
    calc termCap p w = w * ((p - 1) ^ w * w.factorial) := rfl
      _ ≤ w ^ w * (p ^ w * w ^ w) :=
          Nat.mul_le_mul (Nat.le_self_pow (by omega) w)
            (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le p 1) w) (Nat.factorial_le_pow w))
      _ = (p * w ^ 2) ^ w := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
  calc termCap p w ^ 2
      ≤ ((p * w ^ 2) ^ w) ^ 2 := Nat.pow_le_pow_left hB 2
    _ = ((p * w ^ 2) ^ 2) ^ w := pow_right_comm _ w 2
    _ = (p ^ 2 * w ^ 4) ^ w := by
        congr 1
        ring

private theorem pos_budget_lt_choose {b n k w p q : ℕ} (hq : 0 < q) (hwk : w + 1 ≤ k)
    (hkn : k ≤ n) (hqn : q * k ≤ n) (hcore : b * termCap p w ^ 2 < q ^ (w + 1)) :
    b * (termCap p w ^ 2 * (n - (w + 1)).choose (k - (w + 1))) < n.choose k := by
  have hrem_pos : 0 < (n - (w + 1)).choose (k - (w + 1)) :=
    Nat.choose_pos (Nat.sub_le_sub_right hkn _)
  calc b * (termCap p w ^ 2 * (n - (w + 1)).choose (k - (w + 1)))
      = (b * termCap p w ^ 2) * (n - (w + 1)).choose (k - (w + 1)) := by ring
    _ < q ^ (w + 1) * (n - (w + 1)).choose (k - (w + 1)) :=
        Nat.mul_lt_mul_of_pos_right hcore hrem_pos
    _ ≤ n.choose k := Nat.pow_mul_choose_sub_le_choose hq hwk hqn

private theorem neg_budget_lt_pow {b n k w p : ℕ} (hw : 1 ≤ w) (hpn : p ≤ n)
    (hk1_eq : k - 1 = 4 * w ^ 2) (hcore : 2 * (b * (w * termCap p w ^ 2)) < 4 ^ p) :
    2 * (b * (w * termCap p w ^ 2 * Negative.pluckErrorCap n (k - 1) p w)) < (k - 1) ^ n := by
  have htail_pos : 0 < Negative.pluckErrorCap n (k - 1) p w := by
    dsimp only [Negative.pluckErrorCap]
    have hk1 : 0 < k - 1 := by
      rw [hk1_eq]
      positivity
    positivity
  calc 2 * (b * (w * termCap p w ^ 2 * Negative.pluckErrorCap n (k - 1) p w))
      = (2 * (b * (w * termCap p w ^ 2))) * Negative.pluckErrorCap n (k - 1) p w := by ring
    _ < 4 ^ p * ((w ^ 2) ^ p * (k - 1) ^ (n - p)) :=
        Nat.mul_lt_mul_of_pos_right hcore htail_pos
    _ = (4 * w ^ 2) ^ p * (k - 1) ^ (n - p) := by rw [mul_pow, mul_assoc]
    _ = (k - 1) ^ p * (k - 1) ^ (n - p) := by rw [hk1_eq]
    _ = (k - 1) ^ n := by rw [← pow_add, Nat.add_sub_of_le hpn]

private theorem exp_lb_neg_core_lt {t b : ℕ} (ht : 1 ≤ t) (hb_lt : b < 4 ^ rpR t) :
    2 * (b * (rpR t * termCap (rpP t) (rpR t) ^ 2)) < 4 ^ rpP t := by
  let w := rpR t
  let p := rpP t
  have hw2 : 2 ≤ w := by
    change 2 ^ 1 ≤ 2 ^ t
    exact Nat.pow_le_pow_right (by omega) ht
  have hp2 : 2 ≤ p := by
    change 2 ≤ 8 * (t + 2) * w
    nlinarith
  have h4w : 2 ^ (2 * w) = 4 ^ w := by
    rw [pow_mul]
    norm_num
  have h2w_lt : 2 * w < 4 ^ w := by
    rw [← h4w]
    nat_log
  have hp_pow : p ≤ 2 ^ (2 * t + 4) := by
    have : p = 8 * (t + 2) * 2 ^ t := rfl
    have : t + 2 ≤ 2 ^ (t + 1) := Nat.lt_two_pow_self
    rw [‹p = _›]
    nat_log
  have h16_le : 16 * p ^ 2 * w ^ 4 ≤ 2 ^ (8 * t + 12) := by
    have : w = 2 ^ t := rfl
    rw [this]
    nat_log
  have h16w : (16 * p ^ 2 * w ^ 4) ^ w ≤ 4 ^ p := by
    have h4p : 4 ^ p = 2 ^ (2 * p) := by
      rw [pow_mul]
      norm_num
    have hexp : (8 * t + 12) * w ≤ 2 * p := by
      change (8 * t + 12) * w ≤ 2 * (8 * (t + 2) * w)
      nlinarith
    rw [h4p]
    nat_log
  calc 2 * (b * (w * termCap p w ^ 2))
      = (2 * w) * (b * termCap p w ^ 2) := by ring
    _ ≤ 4 ^ w * (b * termCap p w ^ 2) := Nat.mul_le_mul_right _ h2w_lt.le
    _ < 4 ^ w * (4 ^ w * (p ^ 2 * w ^ 4) ^ w) :=
        Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_lt_of_le hb_lt (termCap_sq_le p w (by omega)) (by positivity))
          (by positivity)
    _ = (16 * p ^ 2 * w ^ 4) ^ w := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring
    _ ≤ 4 ^ p := h16w

private theorem monRealDAG_clique_coloring_exp_lb_aux {t n : ℕ} (ht : 1 ≤ t) (hn : rpN t ≤ n)
    {V : Type*} [LinearOrder V]
    (D : MonRealDAG (edgeCount n) V) (tau : V)
    (hPos : ∀ x : Fin (edgeCount n) → Bool,
      clique n (rpK t) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x : Fin (edgeCount n) → Bool,
      (graph x).Colorable (rpK t - 1) → ¬ tau ≤ D.eval x) :
    2 ^ (2 * rpR t) ≤ D.binCount := by
  by_contra hlt
  replace hlt := Nat.lt_of_not_ge hlt
  let w := rpR t
  let p := rpP t
  let k := rpK t
  have hw2 : 2 ≤ w := by
    change 2 ^ 1 ≤ 2 ^ t
    exact Nat.pow_le_pow_right (by omega) ht
  have hp2 : 2 ≤ p := by
    change 2 ≤ 8 * (t + 2) * w
    nlinarith
  have hwk : w + 1 ≤ k := by
    change w + 1 ≤ 4 * w ^ 2 + 1
    nlinarith
  have hr : 2 * w ^ 2 ≤ k - 1 := by
    change 2 * w ^ 2 ≤ 4 * w ^ 2
    omega
  have h4w : 2 ^ (2 * w) = 4 ^ w := by
    rw [pow_mul]
    norm_num
  have hb_lt : D.binCount < 4 ^ w := h4w ▸ hlt
  let q := 4 * p ^ 2 * w ^ 4
  have hq_gt1 : 1 < q := by
    have : 1 ≤ p ^ 2 := one_le_pow₀ (by omega)
    have : 1 ≤ w ^ 4 := one_le_pow₀ (by omega)
    dsimp only [q]
    nlinarith
  have hqn : q * k ≤ n := hn
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left k (by omega)).trans hqn
  have hpn : p ≤ n := by
    have hp_le_q : p ≤ q := by
      dsimp only [q]
      have : 1 ≤ p := by omega
      have : 1 ≤ w ^ 4 := one_le_pow₀ (by omega)
      nlinarith
    exact hp_le_q.trans ((Nat.le_mul_of_pos_right q (by omega : 0 < k)).trans hqn)
  rcases choose_le_or_pow_le_mul_binCount hp2 hw2 hwk hr D tau
      (fun s hs => hPos (ofFinset s) (clique_ofFinset hs))
      (fun col => hNeg (ofColoring col) (colorable_graph_ofColoring col)) with
    hpos_case | hneg_case
  · have hcore : D.binCount * termCap p w ^ 2 < q ^ (w + 1) := by
      calc D.binCount * termCap p w ^ 2
          ≤ 4 ^ w * (p ^ 2 * w ^ 4) ^ w :=
            Nat.mul_le_mul hb_lt.le (termCap_sq_le p w (by omega))
        _ = q ^ w := by
            rw [← mul_pow]
            congr 1
            dsimp only [q]
            ring
        _ < q ^ (w + 1) := by
            rw [pow_succ]
            exact (Nat.lt_mul_iff_one_lt_right (pow_pos (by omega) w)).2 hq_gt1
    exact absurd hpos_case (not_le.2 (pos_budget_lt_choose (by omega) hwk hkn hqn hcore))
  · exact absurd hneg_case (not_le.2
      (neg_budget_lt_pow (by omega) hpn rfl (exp_lb_neg_core_lt ht hb_lt)))

/-- **Sunflower-approximation exponential `MonRealDAG` lower bound on Clique vs. Coloring along
`rpN t`** (after [Pudlak1997], [Razborov1985]; does not formalize the sharper
`2 ^ Ω((n / log n) ^ (1 / 3))` Alon–Boppana closure bound of Pudlák's Section 5 Theorem 6, tracked
in #12269). For every `t ≥ 1`, over any `[LinearOrder V]` and threshold `tau : V`, every
`MonRealDAG` on `edgeCount (rpN t)` inputs separating graphs with an `rpK t`-clique from
`(rpK t - 1)`-colorable graphs has at least `2 ^ (2 * rpR t)` binary gates (giving
`2 ^ Ω((n / log² n) ^ (1 / 8))` at `n = rpN t`). -/
public theorem monRealDAG_clique_coloring_exp_lb {t : ℕ} (ht : 1 ≤ t)
    {V : Type*} [LinearOrder V]
    (D : MonRealDAG (edgeCount (rpN t)) V) (tau : V)
    (hPos : ∀ x : Fin (edgeCount (rpN t)) → Bool,
      clique (rpN t) (rpK t) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x : Fin (edgeCount (rpN t)) → Bool,
      (graph x).Colorable (rpK t - 1) → ¬ tau ≤ D.eval x) :
    2 ^ (2 * rpR t) ≤ D.binCount :=
  monRealDAG_clique_coloring_exp_lb_aux ht le_rfl D tau hPos hNeg

/-- **All-`n` sunflower-approximation exponential `MonRealDAG` lower bound on Clique vs. Coloring**
(after [Pudlak1997], [Razborov1985]; does not formalize the sharper `2 ^ Ω((n / log n) ^ (1 / 3))`
Alon–Boppana closure bound of Pudlák's Section 5 Theorem 6, tracked in #12269). For **every**
vertex count `n ≥ rpN 1`, over any `[LinearOrder V]` and threshold `tau : V`, every `MonRealDAG` on
`edgeCount n` inputs separating `rpK (rpT n)`-cliques from `(rpK (rpT n) - 1)`-colorable graphs
has at least `2 ^ (2 * rpR (rpT n))` binary gates, where
`n < 737280 * (Nat.log 2 n + 2) ^ 2 * rpR (rpT n) ^ 8` (explicitly witnessing a
`2 ^ Ω((n / log² n) ^ (1 / 8))` lower bound for all sufficiently large `n`). -/
public theorem monRealDAG_clique_coloring_exp_lb_of_le {n : ℕ} (hn : rpN 1 ≤ n)
    {V : Type*} [LinearOrder V]
    (D : MonRealDAG (edgeCount n) V) (tau : V)
    (hPos : ∀ x : Fin (edgeCount n) → Bool,
      clique n (rpK (rpT n)) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x : Fin (edgeCount n) → Bool,
      (graph x).Colorable (rpK (rpT n) - 1) → ¬ tau ≤ D.eval x) :
    2 ^ (2 * rpR (rpT n)) ≤ D.binCount ∧
      n < 737280 * (Nat.log 2 n + 2) ^ 2 * rpR (rpT n) ^ 8 :=
  ⟨monRealDAG_clique_coloring_exp_lb_aux (rpT_rpN 1 ▸ rpT_mono hn) (rpN_rpT_le hn) D tau hPos hNeg,
    lt_mul_log_sq_mul_rpR_rpT_pow_eight hn⟩

private theorem edgeCount_le_const_mul_rpR_rpT_pow {n : ℕ} (hn : rpN 1 ≤ n) :
    edgeCount n ≤ (2949120 * (2 * rpR (rpT n)) ^ 10) ^ 2 := by
  set t := rpT n
  have ht1 : 1 ≤ t := rpT_rpN 1 ▸ rpT_mono hn
  let r := rpR t
  have hr2 : 2 ≤ r := by
    change 2 ^ 1 ≤ 2 ^ t
    exact Nat.pow_le_pow_right (by omega) ht1
  have htr : t ≤ r := Nat.lt_two_pow_self.le
  have ht2 : t + 2 ≤ 2 * r := by omega
  have hrpN_le : rpN t ≤ 5120 * (2 * r) ^ 10 := by
    calc rpN t ≤ 1280 * (t + 2) ^ 2 * r ^ 8 := rpN_le_mul_sq_mul_pow_eight ht1
      _ ≤ 1280 * (2 * r) ^ 2 * r ^ 8 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1280 (Nat.pow_le_pow_left ht2 2))
      _ = 5120 * r ^ 10 := by ring
      _ ≤ 5120 * (2 * r) ^ 10 := Nat.mul_le_mul_left 5120 (Nat.pow_le_pow_left (by omega) 10)
  have hn_le : n ≤ 2949120 * (2 * r) ^ 10 := by
    calc n ≤ rpN (t + 1) := (lt_rpN_rpT_succ hn).le
      _ ≤ 576 * rpN t := rpN_succ_le t
      _ ≤ 576 * (5120 * (2 * r) ^ 10) := Nat.mul_le_mul_left 576 hrpN_le
      _ = 2949120 * (2 * r) ^ 10 := by ring
  rw [edgeCount_eq_choose, Nat.choose_two_right]
  calc n * (n - 1) / 2
      ≤ n * n := (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    _ = n ^ 2 := (sq _).symm
    _ ≤ (2949120 * (2 * r) ^ 10) ^ 2 := Nat.pow_le_pow_left hn_le 2

/-- For every `PolynomiallyBounded` function `f`, eventually for **all** vertex counts `n` (not
only along `rpN t`), every `MonRealDAG` on `edgeCount n` inputs over any `[LinearOrder V]`
separating `rpK (rpT n)`-cliques from `(rpK (rpT n) - 1)`-colorable graphs satisfies
`f (edgeCount n) < D.binCount`. -/
public theorem eventually_lt_binCount_monRealDAG_cliqueColoring {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {V : Type*} [LinearOrder V]
      (D : MonRealDAG (edgeCount n) V) (tau : V),
      (∀ x, clique n (rpK (rpT n)) x = true → tau ≤ D.eval x) →
      (∀ x, (graph x).Colorable (rpK (rpT n) - 1) → ¬ tau ≤ D.eval x) →
      f (edgeCount n) < D.binCount := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hf
  let g : ℕ → ℕ := fun m => c * ((2949120 * m ^ 10) ^ 2 + 1) ^ d
  have hg : PolynomiallyBounded g := by
    dsimp only [g]
    fun_prop
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hg.eventually_lt_two_pow
  refine ⟨rpN (m₀ + 1), fun n hn V _ D tau hPos hNeg => ?_⟩
  have hn1 : rpN 1 ≤ n :=
    (rpN_strictMono.monotone (by omega : 1 ≤ m₀ + 1)).trans hn
  have hm₀1_le_t : m₀ + 1 ≤ rpT n := rpT_rpN (m₀ + 1) ▸ rpT_mono hn
  have hm₀_le : m₀ ≤ 2 * rpR (rpT n) := by
    have htr : rpT n ≤ rpR (rpT n) := Nat.lt_two_pow_self.le
    omega
  have hec_le := edgeCount_le_const_mul_rpR_rpT_pow hn1
  have hlb := (monRealDAG_clique_coloring_exp_lb_of_le hn1 D tau hPos hNeg).1
  calc f (edgeCount n)
      ≤ c * (edgeCount n + 1) ^ d := hcd _
    _ ≤ g (2 * rpR (rpT n)) :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hec_le 1) d)
    _ < 2 ^ (2 * rpR (rpT n)) := hm₀ (2 * rpR (rpT n)) hm₀_le
    _ ≤ D.binCount := hlb

/-- No `PolynomiallyBounded` function of `edgeCount (rpN t)` upper-bounds the binary-gate count of
`MonRealDAG`s separating `rpK t`-cliques from `(rpK t - 1)`-colorable graphs. -/
public theorem not_exists_polynomiallyBounded_monRealDAG_cliqueColoring :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ t ≥ 1, ∃ (V : Type) (_ : LinearOrder V)
        (D : MonRealDAG (edgeCount (rpN t)) V) (tau : V),
        D.binCount ≤ f (edgeCount (rpN t)) ∧
        (∀ x, clique (rpN t) (rpK t) x = true → tau ≤ D.eval x) ∧
        (∀ x, (graph x).Colorable (rpK t - 1) → ¬ tau ≤ D.eval x) := by
  rintro ⟨f, hf, hfam⟩
  obtain ⟨N₀, hN₀⟩ := eventually_lt_binCount_monRealDAG_cliqueColoring hf
  let t := max 1 N₀
  have ht1 : 1 ≤ t := le_max_left 1 N₀
  have hN₀_le : N₀ ≤ rpN t := (le_max_right 1 N₀).trans ((Nat.le_succ t).trans (succ_le_rpN t))
  obtain ⟨V, _, D, tau, hbin, hPos, hNeg⟩ := hfam t ht1
  have hlt := hN₀ (rpN t) hN₀_le D tau (by simpa [rpT_rpN] using hPos)
    (by simpa [rpT_rpN] using hNeg)
  omega

private theorem four_mul_add_one_le_two_pow_succ {x : ℕ} (hx : 4 ≤ x) :
    4 * x + 1 ≤ 2 ^ (x + 1) := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [pow_succ]
    omega

private theorem log_lb_neg_core_lt {m b : ℕ} (hm : 11 ≤ m) (hb_lt : b < 2 ^ (m ^ 3))
    (htc : termCap (m ^ 3) m ^ 2 ≤ 2 ^ (10 * m ^ 2)) :
    2 * (b * (m * termCap (m ^ 3) m ^ 2)) < 4 ^ (m ^ 3) := by
  have h4 : 4 ^ (m ^ 3) = 2 ^ (2 * m ^ 3) := by rw [pow_mul]; norm_num
  have hexp : 1 + (m ^ 3 + (m + 10 * m ^ 2)) ≤ 2 * m ^ 3 := by
    have : m ^ 3 = m * m ^ 2 := by ring
    nlinarith
  rw [h4]
  nat_log

private theorem termCap_log_sq_le {m : ℕ} (hm : 1 ≤ m) :
    termCap (m ^ 3) m ^ 2 ≤ 2 ^ (10 * m ^ 2) := by
  have h1 := termCap_sq_le (m ^ 3) m hm
  have hbase : (m ^ 3) ^ 2 * m ^ 4 = m ^ 10 := by ring
  rw [hbase, ← pow_mul] at h1
  have : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have : m * (10 * m) = 10 * m ^ 2 := by ring
  nat_log

/-- **Logarithmic-clique `MonRealDAG` superpolynomial lower bound** (after [Pudlak1997],
re-instantiating the dichotomy at `w = m`, `p = m ^ 3`): for every `m ≥ 11`, at clique size
`k = 4 * m ^ 2 + 1` and vertex count `n = 2 ^ k`, every `MonRealDAG` on `edgeCount n` inputs over
any `[LinearOrder V]` separating `k`-cliques from `(k - 1)`-colorable graphs has at least
`2 ^ (m ^ 3)` binary gates (`n ^ Ω(√(log n))` in `n`). -/
public theorem monRealDAG_clique_coloring_log_lb {m : ℕ} (hm : 11 ≤ m)
    {V : Type*} [LinearOrder V]
    (D : MonRealDAG (edgeCount (2 ^ (4 * m ^ 2 + 1))) V) (tau : V)
    (hPos : ∀ x : Fin (edgeCount (2 ^ (4 * m ^ 2 + 1))) → Bool,
      clique (2 ^ (4 * m ^ 2 + 1)) (4 * m ^ 2 + 1) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x : Fin (edgeCount (2 ^ (4 * m ^ 2 + 1))) → Bool,
      (graph x).Colorable (4 * m ^ 2) → ¬ tau ≤ D.eval x) :
    2 ^ (m ^ 3) ≤ D.binCount := by
  by_contra hlt
  replace hlt := Nat.lt_of_not_ge hlt
  let k := 4 * m ^ 2 + 1
  let n := 2 ^ k
  have hp2 : 2 ≤ m ^ 3 := by
    have : 2 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hwk : m + 1 ≤ k := by
    dsimp only [k]
    nlinarith
  have hr : 2 * m ^ 2 ≤ k - 1 := by
    dsimp only [k]
    omega
  have htc : termCap (m ^ 3) m ^ 2 ≤ 2 ^ (10 * m ^ 2) := termCap_log_sq_le (by omega)
  let q := 2 ^ (3 * m ^ 2)
  have hqn : q * k ≤ n := by
    have h4k : k ≤ 2 ^ (m ^ 2 + 1) := four_mul_add_one_le_two_pow_succ (by nlinarith)
    nat_log
  have hq_pos : 0 < q := by positivity
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left k hq_pos).trans hqn
  have hpn : m ^ 3 ≤ n := by
    have : 3 * m ≤ 4 * m ^ 2 + 1 := by nlinarith
    nat_log
  have hk1_eq : k - 1 = 4 * m ^ 2 := by
    dsimp only [k]
    omega
  rcases choose_le_or_pow_le_mul_binCount hp2 (by omega : 2 ≤ m) hwk hr D tau
      (fun s hs => hPos (ofFinset s) (clique_ofFinset hs))
      (fun col => hNeg (ofColoring col) (colorable_graph_ofColoring col)) with
    hpos_case | hneg_case
  · have hcore : D.binCount * termCap (m ^ 3) m ^ 2 < q ^ (m + 1) := by
      have hexp : m ^ 3 + 10 * m ^ 2 ≤ 3 * m ^ 2 * (m + 1) := by
        have hm3 : m ^ 3 = m * m ^ 2 := by ring
        nlinarith
      nat_log
    exact absurd hpos_case (not_le.2 (pos_budget_lt_choose hq_pos hwk hkn hqn hcore))
  · exact absurd hneg_case (not_le.2
      (neg_budget_lt_pow (by omega) hpn hk1_eq (log_lb_neg_core_lt hm hlt htc)))

end Cslib.Logic.PL.CuttingPlanes
