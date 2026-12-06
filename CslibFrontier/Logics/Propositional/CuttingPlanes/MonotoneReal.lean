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
import CslibFrontier.Computability.Circuit.Monotone.Clique.Negative
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polymorphic Monotone Ordered-Value Circuits and Pudlák's Exponential Lower Bound

Formalizes Pudlák's monotone real/ordered-value circuit model (`MonRealDAG`) parameterized over an
arbitrary `[Preorder V]` / `[LinearOrder V]` and proves Pudlák's unconditional exponential
binary-gate lower bound on Clique vs. Coloring [Pudlak1997], [Razborov1985]:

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
3. **Exponential Clique–Coloring lower bound (`monRealDAG_clique_coloring_exp_lb`):** for every
   `t ≥ 1`, at `rpR t = 2 ^ t`, `rpK t = 4 * (rpR t) ^ 2 + 1`, and `rpN t`, every
   `D : MonRealDAG (edgeCount (rpN t)) V` separating `rpK t`-cliques from `(rpK t - 1)`-colorable
   graphs satisfies `2 ^ (2 * rpR t) ≤ D.binCount`.

## Main definitions

* `Cslib.Logic.PL.CuttingPlanes.MonRealGate`, `Cslib.Logic.PL.CuttingPlanes.MonRealDAG`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.binCount`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.evalWire`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.eval`: polymorphic monotone ordered-value circuits.
* `Cslib.Logic.PL.CuttingPlanes.MonRealPrefix`: incremental prefix builder for constructing
  `MonRealDAG` interpolants from line derivations.
* `Cslib.Logic.PL.CuttingPlanes.rpR`, `Cslib.Logic.PL.CuttingPlanes.rpK`,
  `Cslib.Logic.PL.CuttingPlanes.rpN`: explicit Razborov–Pudlák parameter family.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.binCount_le_size`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.eval_mono`: structural and monotonicity properties of
  `MonRealDAG`.
* `Cslib.Logic.PL.CuttingPlanes.monRealDAG_stepApprox_dichotomy`: general sunflower step-function
  dichotomy for `MonRealDAG` over any `[LinearOrder Val]` and abstract term lattice.
* `Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_exp_lb`: Pudlák's `2 ^ (2 * rpR t)`
  binary-gate lower bound over any `[LinearOrder V]` [Pudlak1997].
* `Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_log_lb`: logarithmic-clique
  `2 ^ (m ^ 3)` binary-gate lower bound at `k = 4 * m ^ 2 + 1`, `n = 2 ^ k` (`m ≥ 11`), separating
  `MonRealDAG`s from `poly(n)`-size proofs.
* `Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_monRealDAG_cliqueColoring`:
  no polynomially bounded function of `edgeCount (rpN t)` bounds `D.binCount`.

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

/-! ### Incremental Prefix Builder (`MonRealPrefix`) -/

/-- Possibly empty gate prefix used to construct a `MonRealDAG` line-by-line from a derivation. -/
public structure MonRealPrefix (n : ℕ) (V : Type*) [Preorder V] where
  /-- Current number of gates in the prefix. -/
  size : ℕ
  /-- Gate at each wire index `t : Fin size`. -/
  gates : (t : Fin size) → MonRealGate n V t.val

/-- Value of wire `t < P.size` in `P : MonRealPrefix n V` on input `x`. -/
public def MonRealPrefix.evalWire {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (x : Fin n → Bool) (t : ℕ) (ht : t < P.size) : V :=
  evalGatesAux P.gates x t ht

/-- Append a new gate `g` at wire index `P.size`. -/
@[expose] public def MonRealPrefix.snoc {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : MonRealGate n V P.size) : MonRealPrefix n V where
  size := P.size + 1
  gates k :=
    if hk : k.val < P.size then P.gates ⟨k.val, hk⟩
    else (show P.size = k.val by omega) ▸ g

private theorem evalGatesAux_congr {n : ℕ} {V : Type*} [Preorder V] {s₁ s₂ : ℕ}
    {g₁ : (t : Fin s₁) → MonRealGate n V t.val}
    {g₂ : (t : Fin s₂) → MonRealGate n V t.val}
    (x : Fin n → Bool) {m : ℕ} (hm₁ : m ≤ s₁) (hm₂ : m ≤ s₂)
    (heq : ∀ (t : ℕ) (ht : t < m),
      g₁ ⟨t, Nat.lt_of_lt_of_le ht hm₁⟩ = g₂ ⟨t, Nat.lt_of_lt_of_le ht hm₂⟩) :
    ∀ (t : ℕ) (ht : t < m),
      evalGatesAux g₁ x t (Nat.lt_of_lt_of_le ht hm₁) =
        evalGatesAux g₂ x t (Nat.lt_of_lt_of_le ht hm₂) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    rw [evalGatesAux.eq_1, evalGatesAux.eq_1, heq t ht]
    cases g₂ ⟨t, Nat.lt_of_lt_of_le ht hm₂⟩ with
    | const _ => rfl
    | var _ _ _ _ => rfl
    | unary i f _ => exact congrArg f (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
    | bin i j fn _ =>
      exact congrArg₂ fn (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
        (ih j.val j.isLt (Nat.lt_trans j.isLt ht))

/-- Appending a gate preserves the evaluation of all earlier wires `t < P.size`. -/
public theorem MonRealPrefix.evalWire_snoc_lt {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : MonRealGate n V P.size) (x : Fin n → Bool) :
    ∀ (t : ℕ) (ht : t < P.size),
      (P.snoc g).evalWire x t (Nat.lt_succ_of_lt ht) = P.evalWire x t ht :=
  evalGatesAux_congr x (Nat.le_succ P.size) le_rfl fun _ ht => by
    dsimp only [MonRealPrefix.snoc]
    exact dite_eq_left ht

/-- Evaluation of the newly appended gate at wire `P.size`. -/
public theorem MonRealPrefix.evalWire_snoc_last {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : MonRealGate n V P.size) (x : Fin n → Bool) :
    (P.snoc g).evalWire x P.size (Nat.lt_succ_self P.size) =
      match g with
      | .const c => c
      | .var e v₀ v₁ _ => if x e then v₁ else v₀
      | .unary i f _ => f (P.evalWire x i.val i.isLt)
      | .bin i j fn _ => fn (P.evalWire x i.val i.isLt) (P.evalWire x j.val j.isLt) := by
  have hlt : P.size < (P.snoc g).size := Nat.lt_succ_self P.size
  change evalGatesAux (P.snoc g).gates x P.size hlt = _
  rw [evalGatesAux.eq_1]
  have hdg : (P.snoc g).gates ⟨P.size, hlt⟩ = g := by
    dsimp only [MonRealPrefix.snoc]
    exact dite_eq_right (Nat.lt_irrefl _)
  rw [hdg]
  cases g with
  | const _ => rfl
  | var _ _ _ _ => rfl
  | unary i f hf =>
    exact congrArg f (P.evalWire_snoc_lt (.unary i f hf) x i.val i.isLt)
  | bin i j fn hfn =>
    exact congrArg₂ fn (P.evalWire_snoc_lt (.bin i j fn hfn) x i.val i.isLt)
      (P.evalWire_snoc_lt (.bin i j fn hfn) x j.val j.isLt)

/-- Truncate `P : MonRealPrefix n V` at wire `k < P.size` to obtain a `MonRealDAG` of size
`k + 1` with output wire `k`. -/
@[expose] public def MonRealPrefix.toDAG {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (k : ℕ) (hk : k < P.size) : MonRealDAG n V where
  size := k + 1
  hPos := Nat.zero_lt_succ k
  gates t := P.gates ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩

/-- The output of `P.toDAG k hk` equals wire `k` of `P`. -/
public theorem MonRealPrefix.eval_toDAG {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (k : ℕ) (hk : k < P.size) (x : Fin n → Bool) :
    (P.toDAG k hk).eval x = P.evalWire x k hk :=
  evalGatesAux_congr (g₁ := (P.toDAG k hk).gates) (g₂ := P.gates) x le_rfl hk
    (fun _ _ => rfl) k (Nat.lt_succ_self k)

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
    [LinearOrder Val] (SP : StepSpec m α ιU ιV) [∀ a s, Decidable (SP.PosSat a s)]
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

/-- Truncation width `rpR t = 2 ^ t` for Pudlák's Clique–Coloring schedule. -/
@[expose] public def rpR (t : ℕ) : ℕ := 2 ^ t

/-- Internal sunflower petal count `rpP t = 8 * (t + 2) * rpR t`. -/
private def rpP (t : ℕ) : ℕ := 8 * (t + 2) * rpR t

/-- Clique size `rpK t = 4 * (rpR t) ^ 2 + 1` (chromatic threshold `rpK t - 1 = 4 * (rpR t) ^ 2`).
-/
@[expose] public def rpK (t : ℕ) : ℕ := 4 * (rpR t) ^ 2 + 1

/-- Vertex count `rpN t = 4 * (rpP t) ^ 2 * (rpR t) ^ 4 * rpK t` for Pudlák's schedule. -/
public def rpN (t : ℕ) : ℕ := 4 * (rpP t) ^ 2 * (rpR t) ^ 4 * rpK t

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

private theorem add_two_le_two_pow_succ (t : ℕ) : t + 2 ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    omega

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
    calc 2 * w < 2 ^ (w + 1) := by
          have h1 : w < 2 ^ w := Nat.lt_two_pow_self
          rw [pow_succ']
          omega
      _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 4 ^ w := h4w
  have hp_pow : p ≤ 2 ^ (2 * t + 4) := by
    calc p = 8 * (t + 2) * 2 ^ t := rfl
      _ ≤ 8 * 2 ^ (t + 1) * 2 ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (add_two_le_two_pow_succ t))
      _ = 2 ^ (2 * t + 4) := by
          rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add, ← pow_add]
          congr 1
          omega
  have h16_le : 16 * p ^ 2 * w ^ 4 ≤ 2 ^ (8 * t + 12) := by
    calc 16 * p ^ 2 * w ^ 4
        ≤ 2 ^ 4 * (2 ^ (2 * t + 4)) ^ 2 * (2 ^ t) ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hp_pow 2))
      _ = 2 ^ (8 * t + 12) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          congr 1
          omega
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
    _ ≤ (2 ^ (8 * t + 12)) ^ w := Nat.pow_le_pow_left h16_le w
    _ = 2 ^ ((8 * t + 12) * w) := (pow_mul 2 (8 * t + 12) w).symm
    _ ≤ 2 ^ (2 * p) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        change (8 * t + 12) * w ≤ 2 * (8 * (t + 2) * w)
        nlinarith
    _ = 4 ^ p := by
        rw [pow_mul]
        norm_num

/-- **Pudlák's unconditional exponential `MonRealDAG` lower bound on Clique vs. Coloring**
[Pudlak1997], [Razborov1985]. For every `t ≥ 1`, over any `[LinearOrder V]` and threshold
`tau : V`, every `MonRealDAG` on `edgeCount (rpN t)` inputs separating graphs with an
`rpK t`-clique from `(rpK t - 1)`-colorable graphs has at least `2 ^ (2 * rpR t)` binary gates. -/
public theorem monRealDAG_clique_coloring_exp_lb {t : ℕ} (ht : 1 ≤ t)
    {V : Type*} [LinearOrder V]
    (D : MonRealDAG (edgeCount (rpN t)) V) (tau : V)
    (hPos : ∀ x : Fin (edgeCount (rpN t)) → Bool,
      clique (rpN t) (rpK t) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x : Fin (edgeCount (rpN t)) → Bool,
      (graph x).Colorable (rpK t - 1) → ¬ tau ≤ D.eval x) :
    2 ^ (2 * rpR t) ≤ D.binCount := by
  by_contra hlt
  replace hlt := Nat.lt_of_not_ge hlt
  let w := rpR t
  let p := rpP t
  let k := rpK t
  let n := rpN t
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
  have hqn : q * k ≤ n := le_rfl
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

/-- Upper bound on the number of edges in the Razborov-Pudlák instance graph `rpN t` in terms
of `rpR t`. -/
public theorem edgeCount_rpN_le {t : ℕ} (ht : 1 ≤ t) :
    edgeCount (rpN t) ≤ (5120 * (2 * rpR t) ^ 10) ^ 2 := by
  let r := rpR t
  have hr2 : 2 ≤ r := by
    change 2 ^ 1 ≤ 2 ^ t
    exact Nat.pow_le_pow_right (by omega) ht
  have htr : t ≤ r := Nat.lt_two_pow_self.le
  have hp_le : rpP t ≤ 16 * r ^ 2 := by
    change 8 * (t + 2) * r ≤ 16 * r ^ 2
    nlinarith
  have hk_le : rpK t ≤ 5 * r ^ 2 := by
    change 4 * r ^ 2 + 1 ≤ 5 * r ^ 2
    nlinarith
  have hn_le : rpN t ≤ 5120 * (2 * r) ^ 10 := by
    have hrm : r ≤ 2 * r := by omega
    calc rpN t = 4 * (rpP t) ^ 2 * r ^ 4 * rpK t := rfl
      _ ≤ 4 * (16 * r ^ 2) ^ 2 * r ^ 4 * (5 * r ^ 2) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp_le 2)))
            hk_le
      _ = 5120 * r ^ 10 := by ring
      _ ≤ 5120 * (2 * r) ^ 10 := Nat.mul_le_mul_left 5120 (Nat.pow_le_pow_left hrm 10)
  rw [edgeCount_eq_choose, Nat.choose_two_right]
  calc rpN t * (rpN t - 1) / 2
      ≤ rpN t * rpN t :=
        (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    _ = (rpN t) ^ 2 := (sq _).symm
    _ ≤ (5120 * (2 * r) ^ 10) ^ 2 := Nat.pow_le_pow_left hn_le 2

/-- Every `PolynomiallyBounded` function of `edgeCount (rpN t)` eventually falls strictly below
`2 ^ (2 * rpR t)`. -/
public theorem exists_lt_two_pow_two_mul_rpR {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) :
    ∃ t ≥ 1, f (edgeCount (rpN t)) < 2 ^ (2 * rpR t) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hf
  let g : ℕ → ℕ := fun m => c * ((5120 * m ^ 10) ^ 2 + 1) ^ d
  have hg : PolynomiallyBounded g := by
    dsimp only [g]
    fun_prop
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hg.eventually_lt_two_pow
  let t₀ := m₀ + 1
  have ht₀ : 1 ≤ t₀ := by omega
  let r := rpR t₀
  have htr : t₀ ≤ r := Nat.lt_two_pow_self.le
  have hec_le := edgeCount_rpN_le ht₀
  have hm₀_le : m₀ ≤ 2 * r := by
    have : m₀ + 1 ≤ r := htr
    omega
  refine ⟨t₀, ht₀, ?_⟩
  calc f (edgeCount (rpN t₀))
      ≤ c * (edgeCount (rpN t₀) + 1) ^ d := hcd _
    _ ≤ g (2 * r) := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hec_le 1) d)
    _ < 2 ^ (2 * r) := hm₀ (2 * r) hm₀_le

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
  obtain ⟨t, ht, hlt⟩ := exists_lt_two_pow_two_mul_rpR hf
  obtain ⟨V, _, D, tau, hbin, hPos, hNeg⟩ := hfam t ht
  have hlb := monRealDAG_clique_coloring_exp_lb ht D tau hPos hNeg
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
  have hm_pow : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have h2m : 2 * m ≤ 2 ^ (m ^ 2) := by
    calc 2 * m ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hm_pow
      _ = 2 ^ (m + 1) := by rw [pow_succ']
      _ ≤ 2 ^ (m ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc 2 * (b * (m * termCap (m ^ 3) m ^ 2))
      = (2 * m) * (b * termCap (m ^ 3) m ^ 2) := by ring
    _ ≤ 2 ^ (m ^ 2) * (b * termCap (m ^ 3) m ^ 2) := Nat.mul_le_mul_right _ h2m
    _ < 2 ^ (m ^ 2) * (2 ^ (m ^ 3) * 2 ^ (10 * m ^ 2)) :=
        Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_lt_of_le hb_lt htc (by positivity)) (by positivity)
    _ = 2 ^ (m ^ 3 + 11 * m ^ 2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ (2 * m ^ 3) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have hm3 : m ^ 3 = m * m ^ 2 := by ring
        nlinarith
    _ = 4 ^ (m ^ 3) := by
        rw [pow_mul]
        norm_num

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
  have hm_pow : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have htc : termCap (m ^ 3) m ^ 2 ≤ 2 ^ (10 * m ^ 2) := by
    have h1 := termCap_sq_le (m ^ 3) m (by omega)
    have hbase : (m ^ 3) ^ 2 * m ^ 4 = m ^ 10 := by ring
    rw [hbase, ← pow_mul] at h1
    calc termCap (m ^ 3) m ^ 2
        ≤ m ^ (10 * m) := h1
      _ ≤ (2 ^ m) ^ (10 * m) := Nat.pow_le_pow_left hm_pow (10 * m)
      _ = 2 ^ (10 * m ^ 2) := by
          rw [← pow_mul]
          congr 1
          ring
  let q := 2 ^ (3 * m ^ 2)
  have hqn : q * k ≤ n := by
    have h4k : k ≤ 2 ^ (m ^ 2 + 1) := four_mul_add_one_le_two_pow_succ (by nlinarith)
    calc q * k
        ≤ 2 ^ (3 * m ^ 2) * 2 ^ (m ^ 2 + 1) := Nat.mul_le_mul_left _ h4k
      _ = 2 ^ (4 * m ^ 2 + 1) := by
          rw [← pow_add]
          congr 1
          ring
  have hq_pos : 0 < q := by positivity
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left k hq_pos).trans hqn
  have hpn : m ^ 3 ≤ n := by
    calc m ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left hm_pow 3
      _ = 2 ^ (3 * m) := by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ 2 ^ (4 * m ^ 2 + 1) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hk1_eq : k - 1 = 4 * m ^ 2 := by
    dsimp only [k]
    omega
  rcases choose_le_or_pow_le_mul_binCount hp2 (by omega : 2 ≤ m) hwk hr D tau
      (fun s hs => hPos (ofFinset s) (clique_ofFinset hs))
      (fun col => hNeg (ofColoring col) (colorable_graph_ofColoring col)) with
    hpos_case | hneg_case
  · have hcore : D.binCount * termCap (m ^ 3) m ^ 2 < q ^ (m + 1) := by
      calc D.binCount * termCap (m ^ 3) m ^ 2
          < 2 ^ (m ^ 3) * 2 ^ (10 * m ^ 2) :=
            Nat.mul_lt_mul_of_lt_of_le hlt htc (by positivity)
        _ = 2 ^ (m ^ 3 + 10 * m ^ 2) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (3 * m ^ 2 * (m + 1)) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            have hm3 : m ^ 3 = m * m ^ 2 := by ring
            nlinarith
        _ = q ^ (m + 1) := by
            dsimp only [q]
            rw [← pow_mul]
    exact absurd hpos_case (not_le.2 (pos_budget_lt_choose hq_pos hwk hkn hqn hcore))
  · exact absurd hneg_case (not_le.2
      (neg_budget_lt_pow (by omega) hpn hk1_eq (log_lb_neg_core_lt hm hlt htc)))

/-- For every `t : ℕ`, the clique size `rpK t` does not exceed the vertex count `rpN t`. -/
public theorem rpK_le_rpN (t : ℕ) : rpK t ≤ rpN t := by
  have hp : 1 ≤ rpP t := by
    change 1 ≤ 8 * (t + 2) * 2 ^ t
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    nlinarith
  have hr : 1 ≤ rpR t := Nat.one_le_two_pow
  have h1 : 1 ≤ 4 * (rpP t) ^ 2 * (rpR t) ^ 4 := by
    have : 1 ≤ (rpP t) ^ 2 := one_le_pow₀ hp
    have : 1 ≤ (rpR t) ^ 4 := one_le_pow₀ hr
    nlinarith
  exact Nat.le_mul_of_pos_left (rpK t) h1

end Cslib.Logic.PL.CuttingPlanes
