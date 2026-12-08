/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree

import CslibFrontier.Computability.Circuit.Boolean.Formula.ConstantFree
import CslibFrontier.Foundations.Data.Polynomial.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reichardt's `O(√L · log(1 / ε))` approximate degree for De Morgan formulas

This module proves Reichardt's approximate-degree upper bound for arbitrary (possibly unbalanced)
De Morgan formulas via purely real symmetric linear algebra and Chebyshev polynomials, without
quantum walks or complex numbers [Reichardt2011], [Tal2014]:

1. **Polynomial closure in `BitString.lowDegree`:**
   Real functions in `BitString.lowDegree ℝ (Fin n) d` are closed under composition with univariate
   polynomials and matrix polynomials `Polynomial.aeval (M x) P` for degree-`1` matrix families.
2. **Series–parallel weighted resistor networks:**
   Every constant-free De Morgan formula `F` in negation normal form with `L = F.leafSize ≥ 1`
   compiles inductively to a finite directed graph with terminals `(s, t)` and positive edge weights
   `w_e > 0` such that:
   - whenever `F.eval interpretation x = true`, there is an active unit `s → t` flow of energy
     `≤ √L`;
   - whenever `F.eval interpretation x = false`, there is a unit `s-t` vertex potential
     (`φ s = 1, φ t = 0`), constant across active edges, of closed-edge energy `≤ √L`.
3. **Real symmetric PSD operator `M(x) = Π_{ker B} (I - D(x)) Π_{ker B}`:**
   Adjoining a root edge `e₀ = (t, s)` of weight `w₀ = 1 / (4 √L)` and projecting onto `ker B`
   via the real spectral theorem on `Bᵀ * B`, every entry of `M(x)` lies in `lowDegree ℝ (Fin n) 1`,
   all eigenvalues lie in `[0, 1]`, and for `u₀ = Π_{ker B} e₀`:
   - `F.eval interpretation x = true` yields a circulation in `ker(B) ∩ ker(M(x))` with
     `⟨u₀, ψ⟩² / ‖ψ‖² ≥ 4 / 5`;
   - `F.eval interpretation x = false` yields `‖Π_{λ < δ} u₀‖² ≤ 4 L δ`.
4. **Chebyshev separation & Bernstein majority amplification:**
   Evaluating a squared shifted Chebyshev polynomial `Q(λ)` of degree `≤ 20 * (Nat.sqrt L + 1)` at
   `M(x)` separates `true` (`≥ 4 / 5`) from `false` (`≤ 1 / 5`). Composing with the
   degree-`(2 r + 1)` Bernstein majority polynomial boosts the pointwise error to
   `(1 / 5) * (16 / 25) ^ r` in degree at most `20 * (2 * r + 1) * (Nat.sqrt L + 1)`.

## Main results

* `Cslib.Circuits.Boolean.approxDegree_le_formulaSize`: for every `f : BooleanFunction n` and
  `r : ℕ`, `adeg_{(1/5)(16/25)^r}(f) ≤ 20 * (2 * r + 1) * (Nat.sqrt (formulaSize f) + 1)`.
* `Cslib.Circuits.Boolean.approxDegree_one_third_le_formulaSize`: Reichardt's `O(√L)` bound
  `adeg_{1/3}(f) ≤ 20 * (Nat.sqrt (formulaSize f) + 1)`.

## References

* [B. W. Reichardt, *Reflections for quantum query algorithms*][Reichardt2011]
* [A. Tal, *Shrinkage of De Morgan formulae by spectral techniques*][Tal2014]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open scoped NNReal
open Cslib.BitString Finset Function Matrix Polynomial

/-! ### Part 1: Polynomial and matrix-polynomial closure in `BitString.lowDegree` -/

section LowDegreeClosure

variable {n : ℕ}

private theorem sum_apply_mem_lowDegree {α : Type*} (s : Finset α) {d : ℕ}
    (f : α → BitString n → ℝ) (hf : ∀ i ∈ s, f i ∈ lowDegree ℝ (Fin n) d) :
    (fun x => ∑ i ∈ s, f i x) ∈ lowDegree ℝ (Fin n) d := by
  convert sum_mem_lowDegree s hf using 1
  funext x
  exact (Finset.sum_apply x s f).symm

private theorem litIndicator_mem_lowDegree (i : Fin n) (pos : Bool) :
    (fun x : BitString n => if (x i == pos) then (1 : ℝ) else 0) ∈ lowDegree ℝ (Fin n) 1 := by
  cases pos
  · have h : (fun x : BitString n => if (x i == false) then (1 : ℝ) else 0) =
        1 - fun x : BitString n => bitVal ℝ (x i) := by
      funext x
      cases hx : x i <;> simp [hx]
    rw [h]
    exact one_sub_mem_lowDegree (bitVal_mem_lowDegree i)
  · have h : (fun x : BitString n => if (x i == true) then (1 : ℝ) else 0) =
        fun x : BitString n => bitVal ℝ (x i) := by
      funext x
      cases x i <;> simp
    rw [h]
    exact bitVal_mem_lowDegree i

private theorem eval_comp_mem_lowDegree {f : BitString n → ℝ} {d : ℕ}
    (hf : f ∈ lowDegree ℝ (Fin n) d) (P : ℝ[X]) :
    (fun x => P.eval (f x)) ∈ lowDegree ℝ (Fin n) (P.natDegree * d) := by
  have heval : (fun x => P.eval (f x)) =
      fun x => ∑ k ∈ range (P.natDegree + 1), P.coeff k * f x ^ k := by
    funext x
    exact Polynomial.eval_eq_sum_range (p := P) (f x)
  rw [heval]
  refine sum_apply_mem_lowDegree _ _ fun k hk => ?_
  have hkd : k * d ≤ P.natDegree * d :=
    Nat.mul_le_mul_right d (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have hpow : (fun x => f x ^ k) ∈ lowDegree ℝ (Fin n) (k * d) := by
    convert pow_mem_lowDegree hf k using 1
  exact lowDegree_mono hkd (Submodule.smul_mem _ (P.coeff k) hpow)

private theorem matrix_pow_mem_lowDegree {m : ℕ} (M : BitString n → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a b, (fun x => M x a b) ∈ lowDegree ℝ (Fin n) 1) (k : ℕ) :
    ∀ a b, (fun x => (M x ^ k) a b) ∈ lowDegree ℝ (Fin n) k := by
  induction k with
  | zero =>
    intro a b
    have heq : (fun x : BitString n => (M x ^ 0) a b) = fun _ => if a = b then 1 else 0 := by
      funext x
      simp [Matrix.one_apply]
    rw [heq]
    exact const_mem_lowDegree 0 _
  | succ k ih =>
    intro a b
    have heq : (fun x : BitString n => (M x ^ (k + 1)) a b) =
        fun x => ∑ c : Fin m, (M x ^ k) a c * M x c b := by
      funext x
      rw [pow_succ, Matrix.mul_apply]
    rw [heq]
    exact sum_apply_mem_lowDegree univ _ fun c _ => mul_mem_lowDegree (ih a c) (hM c b)

private theorem matrix_aeval_mem_lowDegree {m : ℕ} (M : BitString n → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a b, (fun x => M x a b) ∈ lowDegree ℝ (Fin n) 1) (P : ℝ[X]) (a b : Fin m) :
    (fun x => (Polynomial.aeval (M x) P) a b) ∈ lowDegree ℝ (Fin n) P.natDegree := by
  have heq : (fun x : BitString n => (Polynomial.aeval (M x) P) a b) =
      fun x => ∑ k ∈ range (P.natDegree + 1), P.coeff k * (M x ^ k) a b := by
    funext x
    rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.smul_apply]
  rw [heq]
  refine sum_apply_mem_lowDegree _ _ fun k hk => ?_
  have hle : k ≤ P.natDegree := Nat.lt_succ_iff.1 (mem_range.1 hk)
  exact lowDegree_mono hle (Submodule.smul_mem _ (P.coeff k) (matrix_pow_mem_lowDegree M hM k a b))

end LowDegreeClosure

/-! ### Part 2: Weighted series–parallel resistor networks -/

section SeriesParallelGraph

private theorem fin_natAdd_ne_castAdd {a b : ℕ} (v : Fin b) (u : Fin a) :
    Fin.natAdd a v ≠ Fin.castAdd b u := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
  omega

/-- A finite directed weighted switch network between two distinct terminals `s, t ∈ Fin numV`,
with `numE` edges labeled by literals `(var e, pos e)` and positive weights `weight e > 0`. -/
private structure SPGraph (n : ℕ) where
  numV : ℕ
  numE : ℕ
  s : Fin numV
  t : Fin numV
  hst : s ≠ t
  src : Fin numE → Fin numV
  dst : Fin numE → Fin numV
  var : Fin numE → Fin n
  pos : Fin numE → Bool
  weight : Fin numE → ℝ
  weight_pos : ∀ e, 0 < weight e

/-- Net outflow of a flow `f` at vertex `v`. -/
private def SPGraph.netOutflow {n : ℕ} (G : SPGraph n) (f : Fin G.numE → ℝ) (v : Fin G.numV) : ℝ :=
  (∑ e : Fin G.numE, if G.src e = v then f e else 0) -
    ∑ e : Fin G.numE, if G.dst e = v then f e else 0

/-- Flow conservation at vertex `v` for a flow `f : Fin G.numE → ℝ`: active edges only, with net
outflow `+1` at `s`, `-1` at `t`, and `0` elsewhere. -/
private def SPGraph.IsUnitFlow {n : ℕ} (G : SPGraph n) (x : BitString n)
    (f : Fin G.numE → ℝ) : Prop :=
  (∀ e, (x (G.var e) == G.pos e) = false → f e = 0) ∧
  ∀ v : Fin G.numV,
    G.netOutflow f v = if v = G.s then (1 : ℝ) else if v = G.t then (-1 : ℝ) else 0

/-- Energy of a flow `f` in `G`: `∑ e, f e ^ 2 / G.weight e`. -/
private noncomputable def SPGraph.flowEnergy {n : ℕ} (G : SPGraph n) (f : Fin G.numE → ℝ) : ℝ :=
  ∑ e : Fin G.numE, f e ^ 2 / G.weight e

/-- Unit `s-t` vertex potential `φ : Fin G.numV → ℝ` that is constant across every active edge. -/
private def SPGraph.IsUnitPotential {n : ℕ} (G : SPGraph n) (x : BitString n)
    (φ : Fin G.numV → ℝ) : Prop :=
  φ G.s = 1 ∧ φ G.t = 0 ∧
  ∀ e : Fin G.numE, (x (G.var e) == G.pos e) = true → φ (G.src e) = φ (G.dst e)

/-- Energy of a vertex potential `φ` in `G`: `∑ e, G.weight e * (φ (G.src e) - φ (G.dst e)) ^ 2`.
-/
private noncomputable def SPGraph.potEnergy {n : ℕ} (G : SPGraph n) (φ : Fin G.numV → ℝ) : ℝ :=
  ∑ e : Fin G.numE, G.weight e * (φ (G.src e) - φ (G.dst e)) ^ 2

private theorem netOutflow_image {k m₁ m₂ : ℕ} (src dst : Fin k → Fin m₁) (f : Fin k → ℝ)
    (ι : Fin m₁ → Fin m₂) (hι : Function.Injective ι) (u : Fin m₁) :
    ((∑ e : Fin k, if ι (src e) = ι u then f e else 0) -
      ∑ e : Fin k, if ι (dst e) = ι u then f e else 0) =
    (∑ e : Fin k, if src e = u then f e else 0) -
      ∑ e : Fin k, if dst e = u then f e else 0 := by
  simp only [hι.eq_iff]

private theorem netOutflow_not_mem_range {k m₁ m₂ : ℕ} (src dst : Fin k → Fin m₁) (f : Fin k → ℝ)
    (ι : Fin m₁ → Fin m₂) {v : Fin m₂} (hv : ∀ u, ι u ≠ v) :
    ((∑ e : Fin k, if ι (src e) = v then f e else 0) -
      ∑ e : Fin k, if ι (dst e) = v then f e else 0) = 0 := by
  have h1 : ∀ e, (if ι (src e) = v then f e else 0) = 0 :=
    fun e => ite_eq_right fun h => absurd h (hv (src e))
  have h2 : ∀ e, (if ι (dst e) = v then f e else 0) = 0 :=
    fun e => ite_eq_right fun h => absurd h (hv (dst e))
  simp [h1, h2]

private theorem sum_flowEnergy_scale {n : ℕ} (G : SPGraph n) (f : Fin G.numE → ℝ) (c : ℝ) :
    ∑ e : Fin G.numE, f e ^ 2 / (c * G.weight e) = G.flowEnergy f / c := by
  unfold SPGraph.flowEnergy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => by ring

private theorem sum_potEnergy_scale {n : ℕ} (G : SPGraph n) (φ : Fin G.numV → ℝ) (c : ℝ) :
    ∑ e : Fin G.numE, c * G.weight e * (φ (G.src e) - φ (G.dst e)) ^ 2 = c * G.potEnergy φ := by
  unfold SPGraph.potEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- Single-edge literal switch network. -/
private abbrev SPGraph.lit {n : ℕ} (i : Fin n) (pos : Bool) : SPGraph n where
  numV := 2
  numE := 1
  s := 0
  t := 1
  hst := by decide
  src := fun _ => 0
  dst := fun _ => 1
  var := fun _ => i
  pos := fun _ => pos
  weight := fun _ => 1
  weight_pos := fun _ => zero_lt_one

private theorem SPGraph.lit_spec {n : ℕ} (i : Fin n) (pos : Bool) :
    (∀ x : BitString n, (x i == pos) = true →
      ∃ f, (SPGraph.lit i pos).IsUnitFlow x f ∧ (SPGraph.lit i pos).flowEnergy f ≤ 1) ∧
    (∀ x : BitString n, (x i == pos) = false →
      ∃ φ, (SPGraph.lit i pos).IsUnitPotential x φ ∧ (SPGraph.lit i pos).potEnergy φ ≤ 1) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · refine ⟨fun _ => 1, ⟨fun _ hfalse => ?_, fun v => ?_⟩, by simp [SPGraph.flowEnergy]⟩
    · rw [hx] at hfalse
      cases hfalse
    · fin_cases v <;> simp [SPGraph.netOutflow]
  · refine ⟨fun v => if v = 0 then 1 else 0, ⟨by simp, by simp, fun _ htrue => ?_⟩,
      by simp [SPGraph.potEnergy]⟩
    rw [hx] at htrue
    cases htrue

/-! #### Series composition (for conjunction) -/

private def seriesInB {n : ℕ} (GA GB : SPGraph n) (v : Fin GB.numV) : Fin (GA.numV + GB.numV) :=
  if v = GB.s then Fin.castAdd GB.numV GA.t else Fin.natAdd GA.numV v

private theorem seriesInB_ne_castAdd {n : ℕ} (GA GB : SPGraph n) {v : Fin GB.numV}
    (hv : v ≠ GB.s) (u : Fin GA.numV) :
    seriesInB GA GB v ≠ Fin.castAdd GB.numV u := by
  simp only [seriesInB, hv, ↓reduceIte]
  exact fin_natAdd_ne_castAdd v u

private theorem seriesInB_injective {n : ℕ} (GA GB : SPGraph n) :
    Function.Injective (seriesInB GA GB) := by
  intro v₁ v₂ heq
  dsimp only [seriesInB] at heq
  split_ifs at heq with h1 h2 h2'
  · rw [h1, h2]
  · exact absurd heq.symm (fin_natAdd_ne_castAdd v₂ GA.t)
  · exact absurd heq (fin_natAdd_ne_castAdd v₁ GA.t)
  · exact Fin.natAdd_injective _ _ heq

/-- Series composition of `GA` and `GB` with edge weight scalings `cA, cB > 0`, identifying
`GB.s` with `GA.t`. -/
private abbrev SPGraph.series {n : ℕ} (GA GB : SPGraph n) {cA cB : ℝ}
    (hcA : 0 < cA) (hcB : 0 < cB) : SPGraph n where
  numV := GA.numV + GB.numV
  numE := GA.numE + GB.numE
  s := Fin.castAdd GB.numV GA.s
  t := seriesInB GA GB GB.t
  hst := fun h => seriesInB_ne_castAdd GA GB GB.hst.symm GA.s h.symm
  src := Fin.addCases (fun e => Fin.castAdd GB.numV (GA.src e))
    (fun e => seriesInB GA GB (GB.src e))
  dst := Fin.addCases (fun e => Fin.castAdd GB.numV (GA.dst e))
    (fun e => seriesInB GA GB (GB.dst e))
  var := Fin.addCases GA.var GB.var
  pos := Fin.addCases GA.pos GB.pos
  weight := Fin.addCases (fun e => cA * GA.weight e) (fun e => cB * GB.weight e)
  weight_pos := fun e => by
    cases e using Fin.addCases with
    | left e => simpa using mul_pos hcA (GA.weight_pos e)
    | right e => simpa using mul_pos hcB (GB.weight_pos e)

private theorem series_netOutflow_eq {n : ℕ} (GA GB : SPGraph n) {cA cB : ℝ}
    (hcA : 0 < cA) (hcB : 0 < cB) (fA : Fin GA.numE → ℝ) (fB : Fin GB.numE → ℝ)
    (v : Fin (GA.numV + GB.numV)) :
    (SPGraph.series GA GB hcA hcB).netOutflow (Fin.addCases fA fB) v =
      ((∑ e : Fin GA.numE, if Fin.castAdd GB.numV (GA.src e) = v then fA e else 0) -
        ∑ e : Fin GA.numE, if Fin.castAdd GB.numV (GA.dst e) = v then fA e else 0) +
      ((∑ e : Fin GB.numE, if seriesInB GA GB (GB.src e) = v then fB e else 0) -
        ∑ e : Fin GB.numE, if seriesInB GA GB (GB.dst e) = v then fB e else 0) := by
  unfold SPGraph.netOutflow
  dsimp only [SPGraph.series]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  ring

private theorem series_flow_conservation {n : ℕ} (GA GB : SPGraph n) {cA cB : ℝ}
    (hcA : 0 < cA) (hcB : 0 < cB) {x : BitString n} {fA : Fin GA.numE → ℝ} {fB : Fin GB.numE → ℝ}
    (hfA : GA.IsUnitFlow x fA) (hfB : GB.IsUnitFlow x fB) (v : Fin (GA.numV + GB.numV)) :
    (SPGraph.series GA GB hcA hcB).netOutflow (Fin.addCases fA fB) v =
      if v = (SPGraph.series GA GB hcA hcB).s then 1
      else if v = (SPGraph.series GA GB hcA hcB).t then -1 else 0 := by
  rw [series_netOutflow_eq]
  have hA_inj : Function.Injective (Fin.castAdd GB.numV : Fin GA.numV → _) :=
    Fin.castAdd_injective _ _
  have hB_inj := seriesInB_injective GA GB
  cases v using Fin.addCases with
  | left u =>
    rw [netOutflow_image GA.src GA.dst fA _ hA_inj u, ← SPGraph.netOutflow, hfA.2 u]
    by_cases hut : u = GA.t
    · subst hut
      have hvb : Fin.castAdd GB.numV GA.t = seriesInB GA GB GB.s := by simp [seriesInB]
      rw [hvb, netOutflow_image GB.src GB.dst fB _ hB_inj GB.s, ← SPGraph.netOutflow, hfB.2 GB.s,
        ← hvb]
      have hne_s : GA.t ≠ GA.s := GA.hst.symm
      have hne_t : Fin.castAdd GB.numV GA.t ≠ seriesInB GA GB GB.t :=
        fun h => seriesInB_ne_castAdd GA GB GB.hst.symm GA.t h.symm
      simp only [hne_s, ↓reduceIte, hA_inj.eq_iff, hne_t]
      norm_num
    · have hB0 : ∀ w : Fin GB.numV, seriesInB GA GB w ≠ Fin.castAdd GB.numV u := by
        intro w hw
        by_cases hws : w = GB.s
        · simp only [seriesInB, hws, ↓reduceIte] at hw
          exact hut (hA_inj hw).symm
        · exact seriesInB_ne_castAdd GA GB hws u hw
      rw [netOutflow_not_mem_range GB.src GB.dst fB _ hB0, add_zero]
      have hne_t : Fin.castAdd GB.numV u ≠ seriesInB GA GB GB.t :=
        fun h => seriesInB_ne_castAdd GA GB GB.hst.symm u h.symm
      simp only [hut, ↓reduceIte, hA_inj.eq_iff, hne_t]
  | right w =>
    have hA0 : ∀ u : Fin GA.numV, Fin.castAdd GB.numV u ≠ Fin.natAdd GA.numV w :=
      fun u => (fin_natAdd_ne_castAdd w u).symm
    rw [netOutflow_not_mem_range GA.src GA.dst fA _ hA0, zero_add]
    by_cases hws : w = GB.s
    · subst hws
      have hB0 : ∀ w' : Fin GB.numV, seriesInB GA GB w' ≠ Fin.natAdd GA.numV GB.s := by
        intro w' hw'
        dsimp only [seriesInB] at hw'
        split_ifs at hw' with h
        · exact fin_natAdd_ne_castAdd GB.s GA.t hw'.symm
        · exact h (Fin.natAdd_injective _ _ hw')
      rw [netOutflow_not_mem_range GB.src GB.dst fB _ hB0]
      have hne_s : Fin.natAdd GA.numV GB.s ≠ Fin.castAdd GB.numV GA.s := fin_natAdd_ne_castAdd _ _
      have hne_t : Fin.natAdd GA.numV GB.s ≠ seriesInB GA GB GB.t := (hB0 GB.t).symm
      simp only [hne_s, hne_t, ↓reduceIte]
    · have hvw : Fin.natAdd GA.numV w = seriesInB GA GB w := by simp [seriesInB, hws]
      rw [hvw, netOutflow_image GB.src GB.dst fB _ hB_inj w, ← SPGraph.netOutflow, hfB.2 w]
      have hne_s : seriesInB GA GB w ≠ Fin.castAdd GB.numV GA.s :=
        seriesInB_ne_castAdd GA GB hws GA.s
      simp only [hws, hne_s, ↓reduceIte, hB_inj.eq_iff]

private theorem series_flow {n : ℕ} (GA GB : SPGraph n) {cA cB : ℝ}
    (hcA : 0 < cA) (hcB : 0 < cB) {x : BitString n} {fA : Fin GA.numE → ℝ} {fB : Fin GB.numE → ℝ}
    (hfA : GA.IsUnitFlow x fA) (hfB : GB.IsUnitFlow x fB) :
    (SPGraph.series GA GB hcA hcB).IsUnitFlow x (Fin.addCases fA fB) ∧
    (SPGraph.series GA GB hcA hcB).flowEnergy (Fin.addCases fA fB) =
      GA.flowEnergy fA / cA + GB.flowEnergy fB / cB := by
  refine ⟨⟨fun e => ?_, series_flow_conservation GA GB hcA hcB hfA hfB⟩, ?_⟩
  · cases e using Fin.addCases with
    | left e =>
      intro h
      simpa using hfA.1 e (by simpa using h)
    | right e =>
      intro h
      simpa using hfB.1 e (by simpa using h)
  · conv_lhs => unfold SPGraph.flowEnergy
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [sum_flowEnergy_scale, sum_flowEnergy_scale]

private theorem series_pot_left {n : ℕ} (GA GB : SPGraph n) {cA cB : ℝ}
    (hcA : 0 < cA) (hcB : 0 < cB) {x : BitString n} {φA : Fin GA.numV → ℝ}
    (hφA : GA.IsUnitPotential x φA) :
    (SPGraph.series GA GB hcA hcB).IsUnitPotential x (Fin.addCases φA fun _ => 0) ∧
    (SPGraph.series GA GB hcA hcB).potEnergy (Fin.addCases φA fun _ => 0) =
      cA * GA.potEnergy φA := by
  set φ : Fin (GA.numV + GB.numV) → ℝ := Fin.addCases φA fun _ => 0
  have hvalB (w : Fin GB.numV) : φ (seriesInB GA GB w) = 0 := by
    dsimp only [φ, seriesInB]
    split_ifs <;> simp [hφA.2.1]
  refine ⟨⟨by simp [φ, hφA.1], hvalB GB.t, fun e => ?_⟩, ?_⟩
  · cases e using Fin.addCases with
    | left e =>
      intro he
      simp only [Fin.addCases_left, φ] at he ⊢
      exact hφA.2.2 e he
    | right e =>
      intro _
      simp only [Fin.addCases_right]
      rw [hvalB, hvalB]
  · conv_lhs => unfold SPGraph.potEnergy
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    have hB0 : ∑ e : Fin GB.numE,
        cB * GB.weight e * (φ (seriesInB GA GB (GB.src e)) - φ (seriesInB GA GB (GB.dst e))) ^ 2 =
        0 := Finset.sum_eq_zero fun e _ => by
          rw [hvalB, hvalB, sub_self, zero_pow two_ne_zero, mul_zero]
    rw [hB0, add_zero]
    simpa [φ] using sum_potEnergy_scale GA φA cA

private theorem series_pot_right {n : ℕ} (GA GB : SPGraph n) {cA cB : ℝ}
    (hcA : 0 < cA) (hcB : 0 < cB) {x : BitString n} {φB : Fin GB.numV → ℝ}
    (hφB : GB.IsUnitPotential x φB) :
    (SPGraph.series GA GB hcA hcB).IsUnitPotential x (Fin.addCases (fun _ => 1) φB) ∧
    (SPGraph.series GA GB hcA hcB).potEnergy (Fin.addCases (fun _ => 1) φB) =
      cB * GB.potEnergy φB := by
  set φ : Fin (GA.numV + GB.numV) → ℝ := Fin.addCases (fun _ => 1) φB
  have hvalB (w : Fin GB.numV) : φ (seriesInB GA GB w) = φB w := by
    dsimp only [φ, seriesInB]
    split_ifs with hs
    · subst hs
      simp [hφB.1]
    · simp
  refine ⟨⟨by simp [φ], by rw [hvalB, hφB.2.1], fun e => ?_⟩, ?_⟩
  · cases e using Fin.addCases with
    | left e =>
      intro _
      simp [φ]
    | right e =>
      intro he
      simp only [Fin.addCases_right] at he ⊢
      rw [hvalB, hvalB]
      exact hφB.2.2 e he
  · conv_lhs => unfold SPGraph.potEnergy
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    have hA0 : ∑ e : Fin GA.numE,
        cA * GA.weight e * (φ (Fin.castAdd GB.numV (GA.src e)) -
          φ (Fin.castAdd GB.numV (GA.dst e))) ^ 2 = 0 :=
      Finset.sum_eq_zero fun e _ => by simp [φ]
    rw [hA0, zero_add]
    simpa only [hvalB] using sum_potEnergy_scale GB φB cB

/-! #### Parallel composition (for disjunction) -/

private def parallelInB {n : ℕ} (GA GB : SPGraph n) (v : Fin GB.numV) : Fin (GA.numV + GB.numV) :=
  if v = GB.s then Fin.castAdd GB.numV GA.s
  else if v = GB.t then Fin.castAdd GB.numV GA.t
  else Fin.natAdd GA.numV v

private theorem parallelInB_injective {n : ℕ} (GA GB : SPGraph n) :
    Function.Injective (parallelInB GA GB) := by
  intro v₁ v₂ heq
  dsimp only [parallelInB] at heq
  have hA := Fin.castAdd_injective GA.numV GB.numV
  split_ifs at heq with h1s h2s h2t h1t h2s' h2t' h2s'' h2t''
  · rw [h1s, h2s]
  · exact absurd (hA heq) GA.hst
  · exact absurd heq.symm (fin_natAdd_ne_castAdd _ _)
  · exact absurd (hA heq) GA.hst.symm
  · rw [h1t, h2t']
  · exact absurd heq.symm (fin_natAdd_ne_castAdd _ _)
  · exact absurd heq (fin_natAdd_ne_castAdd _ _)
  · exact absurd heq (fin_natAdd_ne_castAdd _ _)
  · exact Fin.natAdd_injective _ _ heq

/-- Parallel composition of `GA` and `GB` with edge weight scalings `cA, cB > 0`, identifying
`(GB.s, GB.t)` with `(GA.s, GA.t)`. -/
private abbrev SPGraph.parallel {n : ℕ} (GA GB : SPGraph n) {cA cB : ℝ}
    (hcA : 0 < cA) (hcB : 0 < cB) : SPGraph n where
  numV := GA.numV + GB.numV
  numE := GA.numE + GB.numE
  s := Fin.castAdd GB.numV GA.s
  t := Fin.castAdd GB.numV GA.t
  hst := fun h => GA.hst (Fin.castAdd_injective _ _ h)
  src := Fin.addCases (fun e => Fin.castAdd GB.numV (GA.src e))
    (fun e => parallelInB GA GB (GB.src e))
  dst := Fin.addCases (fun e => Fin.castAdd GB.numV (GA.dst e))
    (fun e => parallelInB GA GB (GB.dst e))
  var := Fin.addCases GA.var GB.var
  pos := Fin.addCases GA.pos GB.pos
  weight := Fin.addCases (fun e => cA * GA.weight e) (fun e => cB * GB.weight e)
  weight_pos := fun e => by
    cases e using Fin.addCases with
    | left e => simpa using mul_pos hcA (GA.weight_pos e)
    | right e => simpa using mul_pos hcB (GB.weight_pos e)

private theorem parallel_flow_left {n : ℕ} (GA GB : SPGraph n) {cA cB : ℝ}
    (hcA : 0 < cA) (hcB : 0 < cB) {x : BitString n} {fA : Fin GA.numE → ℝ}
    (hfA : GA.IsUnitFlow x fA) :
    (SPGraph.parallel GA GB hcA hcB).IsUnitFlow x (Fin.addCases fA fun _ => 0) ∧
    (SPGraph.parallel GA GB hcA hcB).flowEnergy (Fin.addCases fA fun _ => 0) =
      GA.flowEnergy fA / cA := by
  have hA_inj : Function.Injective (Fin.castAdd GB.numV : Fin GA.numV → _) :=
    Fin.castAdd_injective _ _
  refine ⟨⟨fun e => ?_, fun v => ?_⟩, ?_⟩
  · cases e using Fin.addCases with
    | left e =>
      intro h
      simpa using hfA.1 e (by simpa using h)
    | right e =>
      intro _
      simp
  · unfold SPGraph.netOutflow
    dsimp only [SPGraph.parallel]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ite_self, Finset.sum_const_zero, add_zero]
    cases v using Fin.addCases with
    | left u =>
      rw [netOutflow_image GA.src GA.dst fA _ hA_inj u, ← SPGraph.netOutflow, hfA.2 u]
      simp only [hA_inj.eq_iff]
    | right w =>
      have hA0 : ∀ u : Fin GA.numV, Fin.castAdd GB.numV u ≠ Fin.natAdd GA.numV w :=
        fun u => (fin_natAdd_ne_castAdd w u).symm
      rw [netOutflow_not_mem_range GA.src GA.dst fA _ hA0]
      simp [fin_natAdd_ne_castAdd]
  · conv_lhs => unfold SPGraph.flowEnergy
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, zero_pow two_ne_zero, zero_div,
      Finset.sum_const_zero, add_zero]
    exact sum_flowEnergy_scale GA fA cA

private theorem parallel_flow_right {n : ℕ} (GA GB : SPGraph n) {cA cB : ℝ}
    (hcA : 0 < cA) (hcB : 0 < cB) {x : BitString n} {fB : Fin GB.numE → ℝ}
    (hfB : GB.IsUnitFlow x fB) :
    (SPGraph.parallel GA GB hcA hcB).IsUnitFlow x (Fin.addCases (fun _ => 0) fB) ∧
    (SPGraph.parallel GA GB hcA hcB).flowEnergy (Fin.addCases (fun _ => 0) fB) =
      GB.flowEnergy fB / cB := by
  have hB_inj := parallelInB_injective GA GB
  refine ⟨⟨fun e => ?_, fun v => ?_⟩, ?_⟩
  · cases e using Fin.addCases with
    | left e =>
      intro _
      simp
    | right e =>
      intro h
      simpa using hfB.1 e (by simpa using h)
  · unfold SPGraph.netOutflow
    dsimp only [SPGraph.parallel]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ite_self, Finset.sum_const_zero, zero_add]
    by_cases hex : ∃ w : Fin GB.numV, v = parallelInB GA GB w
    · obtain ⟨w, rfl⟩ := hex
      rw [netOutflow_image GB.src GB.dst fB _ hB_inj w, ← SPGraph.netOutflow, hfB.2 w]
      have hs : Fin.castAdd GB.numV GA.s = parallelInB GA GB GB.s := by simp [parallelInB]
      have ht : Fin.castAdd GB.numV GA.t = parallelInB GA GB GB.t := by
        simp [parallelInB, GB.hst.symm]
      simp only [hs, ht, hB_inj.eq_iff]
    · push Not at hex
      rw [netOutflow_not_mem_range GB.src GB.dst fB _ (fun w => (hex w).symm)]
      have hne_s : v ≠ Fin.castAdd GB.numV GA.s := by
        simpa [parallelInB] using hex GB.s
      have hne_t : v ≠ Fin.castAdd GB.numV GA.t := by
        simpa [parallelInB, GB.hst.symm] using hex GB.t
      simp [hne_s, hne_t]
  · conv_lhs => unfold SPGraph.flowEnergy
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, zero_pow two_ne_zero, zero_div,
      Finset.sum_const_zero, zero_add]
    exact sum_flowEnergy_scale GB fB cB

private theorem parallel_pot {n : ℕ} (GA GB : SPGraph n) {cA cB : ℝ}
    (hcA : 0 < cA) (hcB : 0 < cB) {x : BitString n}
    {φA : Fin GA.numV → ℝ} {φB : Fin GB.numV → ℝ}
    (hφA : GA.IsUnitPotential x φA) (hφB : GB.IsUnitPotential x φB) :
    (SPGraph.parallel GA GB hcA hcB).IsUnitPotential x (Fin.addCases φA φB) ∧
    (SPGraph.parallel GA GB hcA hcB).potEnergy (Fin.addCases φA φB) =
      cA * GA.potEnergy φA + cB * GB.potEnergy φB := by
  set φ : Fin (GA.numV + GB.numV) → ℝ := Fin.addCases φA φB
  have hvalB (w : Fin GB.numV) : φ (parallelInB GA GB w) = φB w := by
    dsimp only [φ, parallelInB]
    split_ifs with hs ht
    · subst hs
      simp [hφA.1, hφB.1]
    · subst ht
      simp [hφA.2.1, hφB.2.1]
    · simp
  refine ⟨⟨by simp [φ, hφA.1], by simp [φ, hφA.2.1], fun e => ?_⟩, ?_⟩
  · cases e using Fin.addCases with
    | left e =>
      intro he
      simp only [Fin.addCases_left, φ] at he ⊢
      exact hφA.2.2 e he
    | right e =>
      intro he
      simp only [Fin.addCases_right] at he ⊢
      rw [hvalB, hvalB]
      exact hφB.2.2 e he
  · conv_lhs => unfold SPGraph.potEnergy
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [show ∑ e : Fin GA.numE, cA * GA.weight e * (φ (Fin.castAdd GB.numV (GA.src e)) -
        φ (Fin.castAdd GB.numV (GA.dst e))) ^ 2 = cA * GA.potEnergy φA from
      by simpa [φ] using sum_potEnergy_scale GA φA cA]
    rw [show ∑ e : Fin GB.numE, cB * GB.weight e * (φ (parallelInB GA GB (GB.src e)) -
        φ (parallelInB GA GB (GB.dst e))) ^ 2 = cB * GB.potEnergy φB from
      by simpa only [hvalB] using sum_potEnergy_scale GB φB cB]

private theorem isConstFree_one_le_leafSize {n : ℕ} {F : Formula Boolean.signature n}
    (hNNF : F.IsNNF) (hCF : F.IsConstantFree) : 1 ≤ F.leafSize := by
  induction hNNF with
  | input _ => simp
  | not_input _ => simp
  | const _ => exact hCF.elim
  | and _ _ ihA _ =>
    rw [Formula.leafSize_and]
    have := ihA hCF.1
    omega
  | or _ _ ihA _ =>
    rw [Formula.leafSize_or]
    have := ihA hCF.1
    omega

private theorem sqrt_mul_div_cancel {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    Real.sqrt (L / a) * Real.sqrt a = Real.sqrt L := by
  rw [← Real.sqrt_mul (div_nonneg hL.le ha.le), div_mul_cancel₀ _ ha.ne']

private theorem sqrt_div_sqrt_div {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    Real.sqrt a / Real.sqrt (a / L) = Real.sqrt L := by
  rw [Real.sqrt_div ha.le]
  have hsq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  field_simp

private theorem sqrt_div_sum_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt a / Real.sqrt ((a + b) / a) + Real.sqrt b / Real.sqrt ((a + b) / b) =
      Real.sqrt (a + b) := by
  have hL : 0 < a + b := add_pos ha hb
  rw [Real.sqrt_div hL.le, Real.sqrt_div hL.le]
  have hsqL : Real.sqrt (a + b) ≠ 0 := (Real.sqrt_pos.2 hL).ne'
  field_simp
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt hL.le]

private theorem sqrt_mul_sum_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / (a + b)) * Real.sqrt a + Real.sqrt (b / (a + b)) * Real.sqrt b =
      Real.sqrt (a + b) := by
  have h1 : Real.sqrt (a / (a + b)) * Real.sqrt a = Real.sqrt a / Real.sqrt ((a + b) / a) := by
    rw [Real.sqrt_div ha.le, Real.sqrt_div (add_pos ha hb).le, div_div_eq_mul_div]
    ring
  have h2 : Real.sqrt (b / (a + b)) * Real.sqrt b = Real.sqrt b / Real.sqrt ((a + b) / b) := by
    rw [Real.sqrt_div hb.le, Real.sqrt_div (add_pos ha hb).le, div_div_eq_mul_div]
    ring
  rw [h1, h2]
  exact sqrt_div_sum_identity ha hb

/-- Specification satisfied by the series–parallel switch network compiled from `F`. -/
private def SPGraphSpec {n : ℕ} (F : Formula Boolean.signature n) (G : SPGraph n) : Prop :=
  (∀ x, F.eval interpretation x = true →
    ∃ f, G.IsUnitFlow x f ∧ G.flowEnergy f ≤ Real.sqrt (F.leafSize : ℝ)) ∧
  (∀ x, F.eval interpretation x = false →
    ∃ φ, G.IsUnitPotential x φ ∧ G.potEnergy φ ≤ Real.sqrt (F.leafSize : ℝ))

private theorem spGraph_and_step {n : ℕ} {A B : Formula Boolean.signature n}
    (ha1 : 1 ≤ A.leafSize) (hb1 : 1 ≤ B.leafSize)
    {GA GB : SPGraph n} (hGA : SPGraphSpec A GA) (hGB : SPGraphSpec B GB) :
    ∃ G : SPGraph n, SPGraphSpec (A.and B) G := by
  have ha : (0 : ℝ) < A.leafSize := Nat.cast_pos.2 ha1
  have hb : (0 : ℝ) < B.leafSize := Nat.cast_pos.2 hb1
  have hL : (0 : ℝ) < (A.leafSize : ℝ) + (B.leafSize : ℝ) := add_pos ha hb
  set cA := Real.sqrt (((A.leafSize : ℝ) + B.leafSize) / A.leafSize)
  set cB := Real.sqrt (((A.leafSize : ℝ) + B.leafSize) / B.leafSize)
  have hcA : 0 < cA := Real.sqrt_pos.2 (div_pos hL ha)
  have hcB : 0 < cB := Real.sqrt_pos.2 (div_pos hL hb)
  refine ⟨SPGraph.series GA GB hcA hcB, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Formula.eval_and, Bool.and_eq_true] at hx
    obtain ⟨fA, hfA, henA⟩ := hGA.1 x hx.1
    obtain ⟨fB, hfB, henB⟩ := hGB.1 x hx.2
    obtain ⟨hflow, hen⟩ := series_flow GA GB hcA hcB hfA hfB
    refine ⟨Fin.addCases fA fB, hflow, ?_⟩
    rw [hen, Formula.leafSize_and, Nat.cast_add, ← sqrt_div_sum_identity ha hb]
    exact add_le_add (div_le_div_of_nonneg_right henA hcA.le)
      (div_le_div_of_nonneg_right henB hcB.le)
  · simp only [Formula.eval_and, Bool.and_eq_false_iff] at hx
    rcases hx with hAx | hBx
    · obtain ⟨φA, hφA, henA⟩ := hGA.2 x hAx
      obtain ⟨hpot, hen⟩ := series_pot_left GA GB hcA hcB hφA
      refine ⟨_, hpot, ?_⟩
      rw [hen, Formula.leafSize_and, Nat.cast_add, ← sqrt_mul_div_cancel ha hL]
      exact mul_le_mul_of_nonneg_left henA hcA.le
    · obtain ⟨φB, hφB, henB⟩ := hGB.2 x hBx
      obtain ⟨hpot, hen⟩ := series_pot_right GA GB hcA hcB hφB
      refine ⟨_, hpot, ?_⟩
      rw [hen, Formula.leafSize_and, Nat.cast_add, ← sqrt_mul_div_cancel hb hL]
      exact mul_le_mul_of_nonneg_left henB hcB.le

private theorem spGraph_or_step {n : ℕ} {A B : Formula Boolean.signature n}
    (ha1 : 1 ≤ A.leafSize) (hb1 : 1 ≤ B.leafSize)
    {GA GB : SPGraph n} (hGA : SPGraphSpec A GA) (hGB : SPGraphSpec B GB) :
    ∃ G : SPGraph n, SPGraphSpec (A.or B) G := by
  have ha : (0 : ℝ) < A.leafSize := Nat.cast_pos.2 ha1
  have hb : (0 : ℝ) < B.leafSize := Nat.cast_pos.2 hb1
  have hL : (0 : ℝ) < (A.leafSize : ℝ) + (B.leafSize : ℝ) := add_pos ha hb
  set cA := Real.sqrt (A.leafSize / ((A.leafSize : ℝ) + B.leafSize))
  set cB := Real.sqrt (B.leafSize / ((A.leafSize : ℝ) + B.leafSize))
  have hcA : 0 < cA := Real.sqrt_pos.2 (div_pos ha hL)
  have hcB : 0 < cB := Real.sqrt_pos.2 (div_pos hb hL)
  refine ⟨SPGraph.parallel GA GB hcA hcB, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Formula.eval_or, Bool.or_eq_true] at hx
    rcases hx with hAx | hBx
    · obtain ⟨fA, hfA, henA⟩ := hGA.1 x hAx
      obtain ⟨hflow, hen⟩ := parallel_flow_left GA GB hcA hcB hfA
      refine ⟨_, hflow, ?_⟩
      rw [hen, Formula.leafSize_or, Nat.cast_add, ← sqrt_div_sqrt_div ha hL]
      exact div_le_div_of_nonneg_right henA hcA.le
    · obtain ⟨fB, hfB, henB⟩ := hGB.1 x hBx
      obtain ⟨hflow, hen⟩ := parallel_flow_right GA GB hcA hcB hfB
      refine ⟨_, hflow, ?_⟩
      rw [hen, Formula.leafSize_or, Nat.cast_add, ← sqrt_div_sqrt_div hb hL]
      exact div_le_div_of_nonneg_right henB hcB.le
  · simp only [Formula.eval_or, Bool.or_eq_false_iff] at hx
    obtain ⟨φA, hφA, henA⟩ := hGA.2 x hx.1
    obtain ⟨φB, hφB, henB⟩ := hGB.2 x hx.2
    obtain ⟨hpot, hen⟩ := parallel_pot GA GB hcA hcB hφA hφB
    refine ⟨_, hpot, ?_⟩
    rw [hen, Formula.leafSize_or, Nat.cast_add, ← sqrt_mul_sum_identity ha hb]
    exact add_le_add (mul_le_mul_of_nonneg_left henA hcA.le)
      (mul_le_mul_of_nonneg_left henB hcB.le)

/-- Every constant-free `F : Formula Boolean.signature n` in negation normal form compiles to an
`SPGraph n` with `√F.leafSize` flow and potential energies (Reichardt's recursive series–parallel
weighting). -/
private theorem exists_spGraph_of_isNNF_isConstFree {n : ℕ} {F : Formula Boolean.signature n}
    (hNNF : F.IsNNF) (hCF : F.IsConstantFree) :
    ∃ G : SPGraph n, SPGraphSpec F G := by
  induction hNNF with
  | input i =>
    refine ⟨SPGraph.lit i true, fun x hx => ?_, fun x hx => ?_⟩
    · simpa using (SPGraph.lit_spec i true).1 x (by simpa using hx)
    · simpa using (SPGraph.lit_spec i true).2 x (by simpa using hx)
  | not_input i =>
    refine ⟨SPGraph.lit i false, fun x hx => ?_, fun x hx => ?_⟩
    · simpa using (SPGraph.lit_spec i false).1 x (by simpa using hx)
    · simpa using (SPGraph.lit_spec i false).2 x (by simpa using hx)
  | const _ => exact hCF.elim
  | and hA hB ihA ihB =>
    obtain ⟨GA, hGA⟩ := ihA hCF.1
    obtain ⟨GB, hGB⟩ := ihB hCF.2
    exact spGraph_and_step (isConstFree_one_le_leafSize hA hCF.1)
      (isConstFree_one_le_leafSize hB hCF.2) hGA hGB
  | or hA hB ihA ihB =>
    obtain ⟨GA, hGA⟩ := ihA hCF.1
    obtain ⟨GB, hGB⟩ := ihB hCF.2
    exact spGraph_or_step (isConstFree_one_le_leafSize hA hCF.1)
      (isConstFree_one_le_leafSize hB hCF.2) hGA hGB

end SeriesParallelGraph

/-! ### Part 3: Chebyshev separation & Bernstein majority amplification polynomials -/

section PolynomialGadgets

/-- Chebyshev polynomials are monotone on `[1, ∞)`. -/
private theorem chebyshev_T_mono_one_le (D : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (Chebyshev.T ℝ D).eval x ≤ (Chebyshev.T ℝ D).eval y ∧
    (Chebyshev.T ℝ (D + 1 : ℕ)).eval x - (Chebyshev.T ℝ D).eval x ≤
      (Chebyshev.T ℝ (D + 1 : ℕ)).eval y - (Chebyshev.T ℝ D).eval y := by
  induction D with
  | zero =>
    simp only [Nat.cast_zero, Chebyshev.T_zero, eval_one, le_refl, Nat.zero_add, Nat.cast_one,
      Chebyshev.T_one, eval_X, true_and]
    linarith
  | succ D ih =>
    have hrec (z : ℝ) : (Chebyshev.T ℝ (D + 2 : ℕ)).eval z =
        2 * z * (Chebyshev.T ℝ (D + 1 : ℕ)).eval z - (Chebyshev.T ℝ D).eval z := by
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Chebyshev.T_add_two, eval_sub,
        eval_mul, eval_ofNat, eval_X]
    have hD1_le : (Chebyshev.T ℝ (D + 1 : ℕ)).eval x ≤ (Chebyshev.T ℝ (D + 1 : ℕ)).eval y := by
      linarith [ih.1, ih.2]
    have hD1_nn : 0 ≤ (Chebyshev.T ℝ (D + 1 : ℕ)).eval x := by
      have h := Chebyshev.one_add_sq_mul_le_eval_T (D + 1) (μ := x - 1) (by linarith)
      rw [add_sub_cancel] at h
      have hsq : 0 ≤ ((D + 1 : ℕ) : ℝ) ^ 2 * (x - 1) := by positivity
      linarith
    refine ⟨hD1_le, ?_⟩
    rw [hrec x, hrec y]
    have hmul : (x - 1) * (Chebyshev.T ℝ (D + 1 : ℕ)).eval x ≤
        (y - 1) * (Chebyshev.T ℝ (D + 1 : ℕ)).eval y :=
      mul_le_mul (by linarith) hD1_le hD1_nn (by linarith)
    linarith [ih.2, hmul]

private theorem one_sub_inv_forty_pos {L : ℕ} (hL : 1 ≤ L) :
    0 < 1 - 1 / (40 * (L : ℝ)) := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hle : (1 : ℝ) / (40 * (L : ℝ)) ≤ 1 / 40 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  linarith

private theorem chebyshev_sep_denom_ge {L : ℕ} (hL : 1 ≤ L) :
    6 ≤ (Chebyshev.T ℝ ((10 * (Nat.sqrt L + 1) : ℕ) : ℤ)).eval
      ((1 + 1 / (40 * (L : ℝ))) / (1 - 1 / (40 * (L : ℝ)))) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  set D : ℕ := 10 * (Nat.sqrt L + 1)
  set δ : ℝ := 1 / (40 * (L : ℝ))
  have h1mδ : 0 < 1 - δ := one_sub_inv_forty_pos hL
  set y : ℝ := 2 * δ / (1 - δ)
  have hy_eq : (1 + δ) / (1 - δ) = 1 + y := by
    dsimp only [y]
    field_simp
    ring
  have hy_ge : 2 * δ ≤ y := by
    dsimp only [y]
    rw [le_div_iff₀ h1mδ]
    nlinarith [show 0 < δ by positivity]
  have hD2 : 100 * (L : ℝ) ≤ (D : ℝ) ^ 2 := by
    have hlt : (L : ℝ) ≤ ((Nat.sqrt L + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast (Nat.lt_succ_sqrt L).le
    have hD_r : (D : ℝ) = 10 * ((Nat.sqrt L + 1 : ℕ) : ℝ) := by
      dsimp only [D]
      push_cast
      ring
    rw [hD_r]
    nlinarith
  have h1 := Chebyshev.one_add_sq_mul_le_eval_T D (μ := y) (by positivity)
  have hstep : 100 * (L : ℝ) * (2 * δ) ≤ (D : ℝ) ^ 2 * y :=
    mul_le_mul hD2 hy_ge (by positivity) (by positivity)
  have h5 : 100 * (L : ℝ) * (2 * δ) = 5 := by
    dsimp only [δ]
    field_simp
    ring
  rw [hy_eq]
  linarith

private theorem chebyshev_sep_abs_le_denom (D : ℕ) {δ t : ℝ} (hδ : 0 < δ) (h1mδ : 0 < 1 - δ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hdenom : 1 ≤ (Chebyshev.T ℝ D).eval ((1 + δ) / (1 - δ))) :
    |(Chebyshev.T ℝ D).eval ((1 + δ - 2 * t) / (1 - δ))| ≤
      (Chebyshev.T ℝ D).eval ((1 + δ) / (1 - δ)) := by
  by_cases htd : t ≤ δ
  · have hge1 : 1 ≤ (1 + δ - 2 * t) / (1 - δ) := (le_div_iff₀ h1mδ).2 (by linarith)
    have htop : (1 + δ - 2 * t) / (1 - δ) ≤ (1 + δ) / (1 - δ) :=
      (div_le_div_iff_of_pos_right h1mδ).2 (by linarith)
    have hnn : 0 ≤ (Chebyshev.T ℝ D).eval ((1 + δ - 2 * t) / (1 - δ)) := by
      have h := Chebyshev.one_add_sq_mul_le_eval_T D
        (μ := (1 + δ - 2 * t) / (1 - δ) - 1) (by linarith)
      rw [add_sub_cancel] at h
      have hsq : 0 ≤ (D : ℝ) ^ 2 * ((1 + δ - 2 * t) / (1 - δ) - 1) := by positivity
      linarith
    rw [abs_of_nonneg hnn]
    exact (chebyshev_T_mono_one_le D hge1 htop).1
  · have hu : |(1 + δ - 2 * t) / (1 - δ)| ≤ 1 := by
      rw [abs_le, le_div_iff₀ h1mδ, div_le_iff₀ h1mδ]
      constructor <;> linarith
    exact (Chebyshev.abs_eval_T_real_le_one D hu).trans hdenom

/-- For `L ≥ 1`, construct the squared shifted Chebyshev polynomial `Q : ℝ[X]` of degree
`≤ 20 * (Nat.sqrt L + 1)` satisfying `Q.eval 0 = 1`, `0 ≤ Q.eval λ ≤ 1` for `λ ∈ [0, 1]`, and
`Q.eval λ ≤ 1 / 36` for `λ ∈ [1 / (40 * L), 1]`. -/
private theorem exists_chebyshev_sep_poly {L : ℕ} (hL : 1 ≤ L) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 20 * (Nat.sqrt L + 1) ∧
      Q.eval 0 = 1 ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ Q.eval t ∧ Q.eval t ≤ 1) ∧
      (∀ t : ℝ, 1 / (40 * (L : ℝ)) ≤ t → t ≤ 1 → Q.eval t ≤ 1 / 36) := by
  set D : ℕ := 10 * (Nat.sqrt L + 1)
  set δ : ℝ := 1 / (40 * (L : ℝ))
  have hδ : 0 < δ := one_div_pos.2 (mul_pos (by norm_num) (Nat.cast_pos.2 hL))
  have h1mδ : 0 < 1 - δ := one_sub_inv_forty_pos hL
  let aff : ℝ[X] := C ((1 + δ) / (1 - δ)) - C (2 / (1 - δ)) * X
  set denom : ℝ := (Chebyshev.T ℝ D).eval ((1 + δ) / (1 - δ))
  have hdenom_ge : 6 ≤ denom := chebyshev_sep_denom_ge hL
  have hdenom_pos : 0 < denom := by linarith
  let P : ℝ[X] := C denom⁻¹ * (Chebyshev.T ℝ D).comp aff
  let Q : ℝ[X] := P ^ 2
  have hQ_deg : Q.natDegree ≤ 20 * (Nat.sqrt L + 1) := by
    have haff_deg : aff.natDegree ≤ 1 :=
      natDegree_sub_le_of_le ((natDegree_C _).le.trans zero_le_one)
        ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    have hP_deg : P.natDegree ≤ D := by
      refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
      rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
      nlinarith
    exact natDegree_pow_le.trans (by
      dsimp only [D] at hP_deg
      omega)
  have hP_eval (t : ℝ) : P.eval t = (Chebyshev.T ℝ D).eval ((1 + δ - 2 * t) / (1 - δ)) / denom := by
    have haff : aff.eval t = (1 + δ - 2 * t) / (1 - δ) := by
      simp only [aff, eval_sub, eval_C, eval_mul, eval_X]
      field_simp
    simp only [P, eval_mul, eval_C, eval_comp, haff, inv_mul_eq_div]
  refine ⟨Q, hQ_deg, ?_, ?_, ?_⟩
  · simp only [Q, eval_pow, hP_eval, mul_zero, sub_zero]
    rw [show (Chebyshev.T ℝ D).eval ((1 + δ) / (1 - δ)) = denom from rfl,
      div_self hdenom_pos.ne', one_pow]
  · intro t ht0 ht1
    simp only [Q, eval_pow, hP_eval]
    refine ⟨sq_nonneg _, ?_⟩
    have habs := chebyshev_sep_abs_le_denom D hδ h1mδ ht0 ht1 (by linarith)
    have hdiv : |(Chebyshev.T ℝ D).eval ((1 + δ - 2 * t) / (1 - δ)) / denom| ≤ 1 := by
      rw [abs_div, abs_of_pos hdenom_pos, div_le_one hdenom_pos]
      exact habs
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiv 2
  · intro t htδ ht1
    simp only [Q, eval_pow, hP_eval]
    have hu : |(1 + δ - 2 * t) / (1 - δ)| ≤ 1 := by
      rw [abs_le, le_div_iff₀ h1mδ, div_le_iff₀ h1mδ]
      constructor <;> linarith
    have hdiv : |(Chebyshev.T ℝ D).eval ((1 + δ - 2 * t) / (1 - δ)) / denom| ≤ 1 / 6 := by
      rw [abs_div, abs_of_pos hdenom_pos]
      exact (div_le_div_of_nonneg_right (Chebyshev.abs_eval_T_real_le_one D hu) hdenom_pos.le).trans
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) hdenom_ge)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
    rw [sq_abs] at hsq
    linarith

/-- The degree-`(2 m + 1)` univariate Bernstein majority amplification polynomial
`B_m(u) = ∑_{j = m + 1}^{2 m + 1} C(2 m + 1, j) u^j (1 - u)^{2 m + 1 - j}`. -/
private noncomputable def bernsteinMajPoly (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
    C ((Nat.choose (2 * m + 1) j : ℝ)) * X ^ j * (1 - X) ^ (2 * m + 1 - j)

private theorem natDegree_bernsteinMajPoly_le (m : ℕ) :
    (bernsteinMajPoly m).natDegree ≤ 2 * m + 1 := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
  have hj_le : j ≤ 2 * m + 1 := (mem_Icc.mp hj).2
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (C (Nat.choose (2 * m + 1) j : ℝ) * X ^ j).natDegree ≤ j :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le j)
  have h2 : ((1 - X : ℝ[X]) ^ (2 * m + 1 - j)).natDegree ≤ 2 * m + 1 - j := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have h1x : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    nlinarith
  omega

private theorem sum_Icc_eq_sum_range_rev (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), f j =
      ∑ k ∈ range (m + 1), f (2 * m + 1 - k) := by
  refine Finset.sum_bij (fun j _ => 2 * m + 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_range.mpr (by omega)
  · intro a ha b hb h
    have := mem_Icc.mp ha
    have := mem_Icc.mp hb
    omega
  · intro k hk
    have := mem_range.mp hk
    exact ⟨2 * m + 1 - k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    have := mem_Icc.mp hj
    congr 1
    omega

private theorem sum_range_add_sum_Icc (m : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ range (m + 1), f k) + (∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), f j) =
      ∑ k ∈ range (2 * m + 2), f k := by
  rw [← Finset.sum_union]
  · congr 1
    ext k
    simp only [mem_union, mem_range, mem_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    have := mem_range.mp hk1
    have := mem_Icc.mp hk2
    omega

private theorem eval_bernsteinMajPoly_add_one_sub (m : ℕ) (u : ℝ) :
    (bernsteinMajPoly m).eval u + (bernsteinMajPoly m).eval (1 - u) = 1 := by
  simp only [bernsteinMajPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub,
    eval_one, eval_X, sub_sub_cancel]
  have hflip :
      ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
          (Nat.choose (2 * m + 1) j : ℝ) * (1 - u) ^ j * u ^ (2 * m + 1 - j) =
        ∑ k ∈ range (m + 1),
          (Nat.choose (2 * m + 1) k : ℝ) * u ^ k * (1 - u) ^ (2 * m + 1 - k) := by
    rw [sum_Icc_eq_sum_range_rev]
    refine sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ 2 * m + 1 := by
      have := mem_range.mp hk
      omega
    rw [Nat.choose_symm hk_le, show 2 * m + 1 - (2 * m + 1 - k) = k by omega]
    ring
  rw [hflip, add_comm, sum_range_add_sum_Icc]
  have hbin := add_pow u (1 - u) (2 * m + 1)
  rw [add_sub_cancel, one_pow] at hbin
  conv_rhs => rw [hbin]
  refine sum_congr rfl fun k _ => by ring

private theorem eval_bernsteinMajPoly_nonneg (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (bernsteinMajPoly m).eval u := by
  simp only [bernsteinMajPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub,
    eval_one, eval_X]
  exact sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _)) (pow_nonneg (by linarith) _)

private theorem sum_choose_upper_half (m : ℕ) :
    ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), (Nat.choose (2 * m + 1) j : ℝ) = (4 : ℝ) ^ m := by
  have hsymm :
      ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), (Nat.choose (2 * m + 1) j : ℝ) =
        ∑ k ∈ range (m + 1), (Nat.choose (2 * m + 1) k : ℝ) := by
    rw [sum_Icc_eq_sum_range_rev]
    refine sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ 2 * m + 1 := by
      have := mem_range.mp hk
      omega
    rw [Nat.choose_symm hk_le]
  have htot :
      (∑ k ∈ range (m + 1), (Nat.choose (2 * m + 1) k : ℝ)) +
      (∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), (Nat.choose (2 * m + 1) j : ℝ)) =
        (2 : ℝ) ^ (2 * m + 1) := by
    rw [sum_range_add_sum_Icc]
    exact_mod_cast Nat.sum_range_choose (2 * m + 1)
  have h2pow : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
    rw [pow_succ', pow_mul]
    norm_num
  linarith

/-- Sharp exponential tail bound for `bernsteinMajPoly m` on `[0, 1 / 2]`:
`B_m(u) ≤ u * (4 * u * (1 - u)) ^ m`. -/
private theorem eval_bernsteinMajPoly_le_of_le_half (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / 2) :
    (bernsteinMajPoly m).eval u ≤ u * (4 * u * (1 - u)) ^ m := by
  simp only [bernsteinMajPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub,
    eval_one, eval_X]
  have h1u : u ≤ 1 - u := by linarith
  have h1u_nn : 0 ≤ 1 - u := by linarith
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc (m + 1) (2 * m + 1)) :
      u ^ j * (1 - u) ^ (2 * m + 1 - j) ≤ u * (u * (1 - u)) ^ m := by
    have hjm : m + 1 ≤ j := (mem_Icc.mp hj).1
    have hjle : j ≤ 2 * m + 1 := (mem_Icc.mp hj).2
    have hsplit : u ^ j = u * u ^ m * u ^ (j - (m + 1)) := by
      have he : j = 1 + m + (j - (m + 1)) := by omega
      conv_lhs => rw [he]
      simp only [pow_add, pow_one]
    calc u ^ j * (1 - u) ^ (2 * m + 1 - j)
        = (u * u ^ m) * (u ^ (j - (m + 1)) * (1 - u) ^ (2 * m + 1 - j)) := by
          rw [hsplit]
          ring
      _ ≤ (u * u ^ m) * ((1 - u) ^ (j - (m + 1)) * (1 - u) ^ (2 * m + 1 - j)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 h1u _) (pow_nonneg h1u_nn _))
            (mul_nonneg hu0 (pow_nonneg hu0 _))
      _ = u * (u * (1 - u)) ^ m := by
          rw [← pow_add, show j - (m + 1) + (2 * m + 1 - j) = m by omega, mul_pow]
          ring
  calc ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
          (Nat.choose (2 * m + 1) j : ℝ) * u ^ j * (1 - u) ^ (2 * m + 1 - j)
      = ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
          (Nat.choose (2 * m + 1) j : ℝ) * (u ^ j * (1 - u) ^ (2 * m + 1 - j)) :=
        sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ ≤ ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
          (Nat.choose (2 * m + 1) j : ℝ) * (u * (u * (1 - u)) ^ m) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
    _ = (4 : ℝ) ^ m * (u * (u * (1 - u)) ^ m) := by
        rw [← sum_mul, sum_choose_upper_half]
    _ = u * (4 * u * (1 - u)) ^ m := by
        rw [mul_left_comm, ← mul_pow, ← mul_assoc]

end PolynomialGadgets

/-! ### Part 4: Real symmetric spectral helpers and kernel projection -/

section RealSpectral

private theorem eigenvectorUnitary_mul_transpose {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hM.eigenvectorUnitary

private theorem eigenvectorUnitary_transpose_mul {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hM.eigenvectorUnitary

private theorem eigenvectorBasis_dotProduct_eq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (j k : Fin m) :
    dotProduct (⇑(hM.eigenvectorBasis j)) (⇑(hM.eigenvectorBasis k)) =
      if j = k then 1 else 0 := by
  have h := hM.eigenvectorBasis.orthonormal
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have h1 := h.1 j
    rw [EuclideanSpace.norm_eq] at h1
    have hsq : Real.sqrt (∑ i, ‖⇑(hM.eigenvectorBasis j) i‖ ^ 2) ^ 2 = 1 ^ 2 := by rw [h1]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
    rw [dotProduct]
    simpa [Real.norm_eq_abs, sq_abs, sq] using hsq
  · simp only [hjk, ↓reduceIte]
    have h0 : inner ℝ (hM.eigenvectorBasis j) (hM.eigenvectorBasis k) = 0 := h.2 hjk
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h0
    exact h0

private theorem eigenvectorBasis_dotProduct_self {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (j : Fin m) :
    dotProduct (⇑(hM.eigenvectorBasis j)) (⇑(hM.eigenvectorBasis j)) = 1 := by
  simpa using eigenvectorBasis_dotProduct_eq hM j j

private theorem real_isHermitian_pow {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (k : ℕ) :
    M ^ k = (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      diagonal (fun j => hM.eigenvalues j ^ k) *
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  let U : Matrix (Fin m) (Fin m) ℝ := hM.eigenvectorUnitary
  have hspec : M = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem
  induction k with
  | zero =>
    simp only [pow_zero, diagonal_one, mul_one]
    exact (eigenvectorUnitary_mul_transpose hM).symm
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs =>
      arg 2
      rw [hspec]
    calc U * diagonal (fun j => hM.eigenvalues j ^ k) * Uᵀ *
            (U * diagonal hM.eigenvalues * Uᵀ)
        = U * diagonal (fun j => hM.eigenvalues j ^ k) * (Uᵀ * U) *
            diagonal hM.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun j => hM.eigenvalues j ^ k) * diagonal hM.eigenvalues) * Uᵀ := by
          rw [eigenvectorUnitary_transpose_mul hM, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun j => hM.eigenvalues j ^ (k + 1)) * Uᵀ := by
          rw [diagonal_mul_diagonal]
          rfl

/-- Spectral quadratic form of `aeval M Q` for a real symmetric matrix `M`. -/
private theorem real_isHermitian_aeval_quad {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (Q : ℝ[X]) (u : Fin m → ℝ) :
    dotProduct u (Polynomial.aeval M Q *ᵥ u) =
      ∑ j : Fin m, Q.eval (hM.eigenvalues j) *
        (dotProduct (⇑(hM.eigenvectorBasis j)) u) ^ 2 := by
  let U : Matrix (Fin m) (Fin m) ℝ := hM.eigenvectorUnitary
  have haeval : Polynomial.aeval M Q = U * diagonal (fun j => Q.eval (hM.eigenvalues j)) * Uᵀ := by
    rw [Polynomial.aeval_eq_sum_range]
    have hterm : ∀ k ∈ range (Q.natDegree + 1),
        Q.coeff k • M ^ k =
          U * (Q.coeff k • diagonal (fun j => hM.eigenvalues j ^ k)) * Uᵀ := by
      intro k _
      rw [real_isHermitian_pow hM k, ← Matrix.smul_mul, ← Matrix.mul_smul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply,
      Polynomial.eval_eq_sum_range]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  rw [haeval, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_diagonal]
  have hvj : (Uᵀ *ᵥ u) j = dotProduct (⇑(hM.eigenvectorBasis j)) u :=
    congrArg (dotProduct · u) (hM.eigenvectorUnitary_transpose_apply j)
  rw [hvj]
  ring

private theorem real_isHermitian_parseval_dotProduct {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (u v : Fin m → ℝ) :
    dotProduct u v =
      ∑ j : Fin m, dotProduct (⇑(hM.eigenvectorBasis j)) u *
        dotProduct (⇑(hM.eigenvectorBasis j)) v := by
  let U : Matrix (Fin m) (Fin m) ℝ := hM.eigenvectorUnitary
  have hdot : dotProduct u v = dotProduct (Uᵀ *ᵥ u) (Uᵀ *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, eigenvectorUnitary_mul_transpose hM,
      one_mulVec]
  rw [hdot, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrow : Uᵀ j = ⇑(hM.eigenvectorBasis j) := hM.eigenvectorUnitary_transpose_apply j
  exact congrArg₂ (· * ·) (congrArg (dotProduct · u) hrow) (congrArg (dotProduct · v) hrow)

private theorem isHermitian_proj_diag_proj {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : Pᵀ = P) (d : Fin m → ℝ) : (P * diagonal d * P).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, hP, diagonal_transpose, Matrix.mul_assoc]

private theorem dotProduct_proj_diag_proj {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : Pᵀ = P) (d : Fin m → ℝ) (v : Fin m → ℝ) :
    dotProduct v ((P * diagonal d * P) *ᵥ v) = ∑ e : Fin m, d e * ((P *ᵥ v) e) ^ 2 := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hP, dotProduct]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mulVec_diagonal]
  ring

private theorem dotProduct_proj_le {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hPsymm : Pᵀ = P) (hPidem : P * P = P) (v : Fin m → ℝ) :
    dotProduct (P *ᵥ v) (P *ᵥ v) ≤ dotProduct v v := by
  have hdiff : 0 ≤ dotProduct (v - P *ᵥ v) (v - P *ᵥ v) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hcross : dotProduct v (P *ᵥ v) = dotProduct (P *ᵥ v) (P *ᵥ v) := by
    calc dotProduct v (P *ᵥ v)
        = dotProduct v ((P * P) *ᵥ v) := by rw [hPidem]
      _ = dotProduct v (P *ᵥ (P *ᵥ v)) := by rw [← mulVec_mulVec]
      _ = dotProduct (v ᵥ* P) (P *ᵥ v) := by rw [dotProduct_mulVec]
      _ = dotProduct (P *ᵥ v) (P *ᵥ v) := by rw [← Matrix.mulVec_transpose, hPsymm]
  have hexp : dotProduct (v - P *ᵥ v) (v - P *ᵥ v) =
      dotProduct v v - dotProduct (P *ᵥ v) (P *ᵥ v) := by
    simp only [sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm (P *ᵥ v) v, hcross]
    ring
  linarith

private theorem isHermitian_transpose_mul_self {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) :
    (Bᵀ * B).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_mul]

/-- Diagonal kernel-eigenvalue selector for `Bᵀ * B`. -/
private noncomputable def kerProjDiag {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  diagonal fun j => if (isHermitian_transpose_mul_self B).eigenvalues j = 0 then (1 : ℝ) else 0

/-- Orthogonal projection onto `ker B` built spectrally from `Bᵀ * B`. -/
private noncomputable def kerProj {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ((isHermitian_transpose_mul_self B).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
    kerProjDiag B *
    ((isHermitian_transpose_mul_self B).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ

private theorem kerProj_symm {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) :
    (kerProj B)ᵀ = kerProj B := by
  dsimp only [kerProj, kerProjDiag]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

private theorem kerProj_idem {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) :
    kerProj B * kerProj B = kerProj B := by
  let U : Matrix (Fin m) (Fin m) ℝ := (isHermitian_transpose_mul_self B).eigenvectorUnitary
  have hU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul (isHermitian_transpose_mul_self B)
  have hD : kerProjDiag B * kerProjDiag B = kerProjDiag B := by
    dsimp only [kerProjDiag]
    rw [diagonal_mul_diagonal]
    congr 1
    ext j
    split_ifs <;> norm_num
  change U * kerProjDiag B * Uᵀ * (U * kerProjDiag B * Uᵀ) = U * kerProjDiag B * Uᵀ
  calc U * kerProjDiag B * Uᵀ * (U * kerProjDiag B * Uᵀ)
      = U * kerProjDiag B * (Uᵀ * U) * kerProjDiag B * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (kerProjDiag B * kerProjDiag B) * Uᵀ := by
        rw [hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = U * kerProjDiag B * Uᵀ := by rw [hD]

private theorem transpose_mul_self_eigenvalues_nonneg {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (j : Fin m) : 0 ≤ (isHermitian_transpose_mul_self B).eigenvalues j := by
  set hA := isHermitian_transpose_mul_self B
  have h1 : dotProduct (⇑(hA.eigenvectorBasis j)) ((Bᵀ * B) *ᵥ ⇑(hA.eigenvectorBasis j)) =
      hA.eigenvalues j := by
    rw [hA.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul,
      eigenvectorBasis_dotProduct_self hA j, mul_one]
  rw [← h1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem kerProj_fix_iff {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) (v : Fin m → ℝ) :
    kerProj B *ᵥ v = v ↔ B *ᵥ v = 0 := by
  set hA := isHermitian_transpose_mul_self B
  let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
  have hkerA : B *ᵥ v = 0 ↔ dotProduct v ((Bᵀ * B) *ᵥ v) = 0 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    refine ⟨fun h => by rw [h, dotProduct_zero], fun h => funext fun i => ?_⟩
    exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h i (mem_univ i))
  have hquad : dotProduct v ((Bᵀ * B) *ᵥ v) =
      ∑ j : Fin m, hA.eigenvalues j * (dotProduct (⇑(hA.eigenvectorBasis j)) v) ^ 2 := by
    simpa using real_isHermitian_aeval_quad hA X v
  have hcoeff (j : Fin m) : (Uᵀ *ᵥ v) j = dotProduct (⇑(hA.eigenvectorBasis j)) v :=
    congrArg (dotProduct · v) (hA.eigenvectorUnitary_transpose_apply j)
  rw [hkerA, hquad]
  constructor
  · intro hfix
    have hdiag : kerProjDiag B *ᵥ (Uᵀ *ᵥ v) = Uᵀ *ᵥ v := by
      calc kerProjDiag B *ᵥ (Uᵀ *ᵥ v)
          = (Uᵀ * U) *ᵥ (kerProjDiag B *ᵥ (Uᵀ *ᵥ v)) := by
            rw [eigenvectorUnitary_transpose_mul hA, one_mulVec]
        _ = Uᵀ *ᵥ (kerProj B *ᵥ v) := by
            simp only [kerProj, U, Matrix.mul_assoc, ← mulVec_mulVec]
        _ = Uᵀ *ᵥ v := by rw [hfix]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : hA.eigenvalues j = 0
    · rw [hj, zero_mul]
    · have h0 := congrFun hdiag j
      simp only [kerProjDiag, mulVec_diagonal, hj, ↓reduceIte, zero_mul] at h0
      rw [← hcoeff j, ← h0, zero_pow two_ne_zero, mul_zero]
  · intro hsum0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (transpose_mul_self_eigenvalues_nonneg B j) (sq_nonneg _)).1 hsum0
    have hdiag : kerProjDiag B *ᵥ (Uᵀ *ᵥ v) = Uᵀ *ᵥ v := by
      funext j
      simp only [kerProjDiag, mulVec_diagonal]
      by_cases hj : hA.eigenvalues j = 0
      · simp [hj]
      · simp only [hj, ↓reduceIte, zero_mul]
        rcases mul_eq_zero.1 (hall j (mem_univ j)) with h1 | h2
        · exact absurd h1 hj
        · rw [hcoeff j]
          exact (sq_eq_zero_iff.1 h2).symm
    change (U * kerProjDiag B * Uᵀ) *ᵥ v = v
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hdiag, mulVec_mulVec,
      eigenvectorUnitary_mul_transpose hA, one_mulVec]

private theorem mulVec_kerProj {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) (v : Fin m → ℝ) :
    B *ᵥ (kerProj B *ᵥ v) = 0 :=
  (kerProj_fix_iff B (kerProj B *ᵥ v)).1 (by rw [mulVec_mulVec, kerProj_idem])

end RealSpectral

/-! ### Part 5: Spectral separation for `SPGraph` and Reichardt's approximate degree -/

section SpectralSeparation

/-- Edge weights, sources, and destinations of `G` extended by root edge `e₀ = Fin.last G.numE`
oriented `G.t → G.s` of weight `w₀`. -/
private def extWeight {n : ℕ} (G : SPGraph n) (w₀ : ℝ) : Fin (G.numE + 1) → ℝ :=
  Fin.snoc G.weight w₀

private def extSrc {n : ℕ} (G : SPGraph n) : Fin (G.numE + 1) → Fin G.numV :=
  Fin.snoc G.src G.t

private def extDst {n : ℕ} (G : SPGraph n) : Fin (G.numE + 1) → Fin G.numV :=
  Fin.snoc G.dst G.s

/-- Weighted incidence matrix `B` of `G` with adjoined root edge `e₀ = Fin.last G.numE` oriented
`G.t → G.s` of weight `w₀`. -/
private noncomputable def incMat {n : ℕ} (G : SPGraph n) (w₀ : ℝ) :
    Matrix (Fin G.numV) (Fin (G.numE + 1)) ℝ := fun v e =>
  Real.sqrt (extWeight G w₀ e) *
    ((if extSrc G e = v then (1 : ℝ) else 0) - if extDst G e = v then (1 : ℝ) else 0)

/-- Diagonal closed-edge indicator: `0` on root edge `e₀` and active edges, `1` on closed edges. -/
private def closedInd {n : ℕ} (G : SPGraph n) (x : BitString n) (e : Fin (G.numE + 1)) : ℝ :=
  Fin.lastCases 0 (fun e' => if (x (G.var e') == G.pos e') then 0 else 1) e

private theorem closedInd_zero_or_one {n : ℕ} (G : SPGraph n) (x : BitString n)
    (e : Fin (G.numE + 1)) : closedInd G x e = 0 ∨ closedInd G x e = 1 := by
  refine Fin.lastCases (Or.inl (by simp [closedInd])) (fun e' => ?_) e
  simp only [closedInd, Fin.lastCases_castSucc]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem closedInd_mem_lowDegree {n : ℕ} (G : SPGraph n) (e : Fin (G.numE + 1)) :
    (fun x => closedInd G x e) ∈ lowDegree ℝ (Fin n) 1 := by
  refine Fin.lastCases ?_ (fun e' => ?_) e
  · simpa [closedInd] using const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 0
  · have heq : (fun x : BitString n => closedInd G x e'.castSucc) =
        1 - fun x => if (x (G.var e') == G.pos e') then (1 : ℝ) else 0 := by
      funext x
      simp only [closedInd, Fin.lastCases_castSucc, Pi.sub_apply, Pi.one_apply]
      split_ifs <;> norm_num
    rw [heq]
    exact one_sub_mem_lowDegree (litIndicator_mem_lowDegree (G.var e') (G.pos e'))

/-- The real symmetric PSD operator `M(x) = Π_{ker B} diag(closedInd G x) Π_{ker B}`. -/
private noncomputable def specMat {n : ℕ} (G : SPGraph n) (w₀ : ℝ) (x : BitString n) :
    Matrix (Fin (G.numE + 1)) (Fin (G.numE + 1)) ℝ :=
  kerProj (incMat G w₀) * diagonal (closedInd G x) * kerProj (incMat G w₀)

private theorem specMat_isHermitian {n : ℕ} (G : SPGraph n) (w₀ : ℝ) (x : BitString n) :
    (specMat G w₀ x).IsHermitian :=
  isHermitian_proj_diag_proj (kerProj_symm (incMat G w₀)) (closedInd G x)

private theorem specMat_mem_lowDegree {n : ℕ} (G : SPGraph n) (w₀ : ℝ)
    (a b : Fin (G.numE + 1)) :
    (fun x => specMat G w₀ x a b) ∈ lowDegree ℝ (Fin n) 1 := by
  let P := kerProj (incMat G w₀)
  have heq : (fun x : BitString n => specMat G w₀ x a b) =
      fun x => ∑ e : Fin (G.numE + 1), (P a e * P e b) * closedInd G x e := by
    funext x
    dsimp only [specMat, P]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_diagonal]
    ring
  rw [heq]
  exact sum_apply_mem_lowDegree univ _ fun e _ =>
    Submodule.smul_mem _ (P a e * P e b) (closedInd_mem_lowDegree G e)

private theorem specMat_eig_bounds {n : ℕ} (G : SPGraph n) (w₀ : ℝ) (x : BitString n)
    (j : Fin (G.numE + 1)) :
    0 ≤ (specMat_isHermitian G w₀ x).eigenvalues j ∧
      (specMat_isHermitian G w₀ x).eigenvalues j ≤ 1 := by
  set hM := specMat_isHermitian G w₀ x
  set P := kerProj (incMat G w₀)
  set v : Fin (G.numE + 1) → ℝ := ⇑(hM.eigenvectorBasis j)
  have hv_norm : dotProduct v v = 1 := eigenvectorBasis_dotProduct_self hM j
  have heig : hM.eigenvalues j = ∑ e, closedInd G x e * ((P *ᵥ v) e) ^ 2 := by
    calc hM.eigenvalues j
        = dotProduct v (specMat G w₀ x *ᵥ v) := by
          rw [hM.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
      _ = ∑ e, closedInd G x e * ((P *ᵥ v) e) ^ 2 :=
          dotProduct_proj_diag_proj (kerProj_symm (incMat G w₀)) (closedInd G x) v
  have hProjv_le : ∑ e, ((P *ᵥ v) e) ^ 2 ≤ 1 := by
    have hsq : dotProduct (P *ᵥ v) (P *ᵥ v) = ∑ e, ((P *ᵥ v) e) ^ 2 := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun e _ => by ring
    linarith [dotProduct_proj_le (kerProj_symm (incMat G w₀)) (kerProj_idem (incMat G w₀)) v]
  rw [heig]
  refine ⟨Finset.sum_nonneg fun e _ => ?_, ?_⟩
  · rcases closedInd_zero_or_one G x e with h | h <;> simp [h, sq_nonneg]
  · calc ∑ e, closedInd G x e * ((P *ᵥ v) e) ^ 2
        ≤ ∑ e, 1 * ((P *ᵥ v) e) ^ 2 := Finset.sum_le_sum fun e _ => by
          rcases closedInd_zero_or_one G x e with h | h <;> nlinarith [sq_nonneg ((P *ᵥ v) e)]
      _ = ∑ e, ((P *ᵥ v) e) ^ 2 := by simp
      _ ≤ 1 := hProjv_le

private theorem incMat_transpose_mulVec {n : ℕ} (G : SPGraph n) (w₀ : ℝ)
    (φ : Fin G.numV → ℝ) (e : Fin (G.numE + 1)) :
    ((incMat G w₀)ᵀ *ᵥ φ) e =
      Real.sqrt (extWeight G w₀ e) * (φ (extSrc G e) - φ (extDst G e)) := by
  rw [mulVec, dotProduct]
  have hterm (v : Fin G.numV) : (incMat G w₀)ᵀ e v * φ v =
      Real.sqrt (extWeight G w₀ e) *
        ((if extSrc G e = v then φ v else 0) - if extDst G e = v then φ v else 0) := by
    rw [Matrix.transpose_apply]
    simp only [incMat]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- Circulation vector `ψ` induced by a unit `s → t` flow `f` on `G`: lies in `ker(incMat)` and
`ker(specMat)`. -/
private theorem circulation_ker {n : ℕ} (G : SPGraph n) {w₀ : ℝ} (hw₀ : 0 < w₀)
    {x : BitString n} {f : Fin G.numE → ℝ} (hf : G.IsUnitFlow x f) :
    let ψ : Fin (G.numE + 1) → ℝ :=
      Fin.snoc (fun e' => f e' / Real.sqrt (G.weight e')) (1 / Real.sqrt w₀)
    incMat G w₀ *ᵥ ψ = 0 ∧ specMat G w₀ x *ᵥ ψ = 0 := by
  intro ψ
  have hBψ : incMat G w₀ *ᵥ ψ = 0 := by
    funext v
    rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [incMat, extWeight, extSrc, extDst, ψ, Fin.snoc_castSucc, Fin.snoc_last]
    have hlast : Real.sqrt w₀ * ((if G.t = v then (1 : ℝ) else 0) -
        (if G.s = v then (1 : ℝ) else 0)) * (1 / Real.sqrt w₀) =
        (if G.t = v then (1 : ℝ) else 0) - (if G.s = v then (1 : ℝ) else 0) := by
      have hsw : Real.sqrt w₀ ≠ 0 := (Real.sqrt_pos.2 hw₀).ne'
      field_simp
    have hrest :
        ∑ e' : Fin G.numE,
            Real.sqrt (G.weight e') *
              ((if G.src e' = v then (1 : ℝ) else 0) - (if G.dst e' = v then (1 : ℝ) else 0)) *
              (f e' / Real.sqrt (G.weight e')) = G.netOutflow f v := by
      unfold SPGraph.netOutflow
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e' _ => ?_
      have hsw : Real.sqrt (G.weight e') ≠ 0 := (Real.sqrt_pos.2 (G.weight_pos e')).ne'
      split_ifs <;> field_simp <;> ring
    rw [hrest, hlast, hf.2 v]
    by_cases hvs : v = G.s
    · subst hvs
      simp [G.hst.symm]
    · by_cases hvt : v = G.t
      · subst hvt
        simp [G.hst, hvs]
      · simp [hvs, hvt, Ne.symm hvs, Ne.symm hvt]
  refine ⟨hBψ, ?_⟩
  have hProjψ : kerProj (incMat G w₀) *ᵥ ψ = ψ := (kerProj_fix_iff _ _).2 hBψ
  have hDψ : diagonal (closedInd G x) *ᵥ ψ = 0 := by
    funext e
    rw [mulVec_diagonal]
    refine Fin.lastCases (by simp [closedInd]) (fun e' => ?_) e
    simp only [closedInd, Fin.lastCases_castSucc, ψ, Fin.snoc_castSucc]
    cases hact : (x (G.var e') == G.pos e')
    · simp [hf.1 e' hact]
    · simp
  simp only [specMat, Matrix.mul_assoc, ← mulVec_mulVec, hProjψ, hDψ, mulVec_zero]

private theorem circulation_norm_and_dot {n : ℕ} (G : SPGraph n) {W : ℝ} (hW : 0 < W)
    {x : BitString n} {f : Fin G.numE → ℝ} (hf : G.IsUnitFlow x f) (hf_en : G.flowEnergy f ≤ W) :
    let w₀ := 1 / (4 * W)
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    let ψ : Fin (G.numE + 1) → ℝ :=
      Fin.snoc (fun e' => f e' / Real.sqrt (G.weight e')) (1 / Real.sqrt w₀)
    dotProduct ψ ψ ≤ 5 * W ∧ (dotProduct u₀ ψ) ^ 2 = 4 * W := by
  intro w₀ u₀ ψ
  have hw₀ : 0 < w₀ := by positivity
  obtain ⟨hBψ, -⟩ := circulation_ker G hw₀ hf
  have hProjψ : kerProj (incMat G w₀) *ᵥ ψ = ψ := (kerProj_fix_iff _ _).2 hBψ
  have hψ_norm : dotProduct ψ ψ ≤ 5 * W := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [ψ, Fin.snoc_castSucc, Fin.snoc_last]
    have hlast : (1 / Real.sqrt w₀) * (1 / Real.sqrt w₀) = 4 * W := by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt hw₀.le]
      dsimp only [w₀]
      field_simp
    have hrest : ∑ e' : Fin G.numE,
        (f e' / Real.sqrt (G.weight e')) * (f e' / Real.sqrt (G.weight e')) = G.flowEnergy f := by
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [div_mul_div_comm, Real.mul_self_sqrt (G.weight_pos e').le, sq]
    rw [hrest, hlast]
    linarith
  have hdot_u₀ψ : dotProduct u₀ ψ = 1 / Real.sqrt w₀ := by
    calc dotProduct (kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) 1) ψ
        = dotProduct (Pi.single (Fin.last G.numE) 1) (kerProj (incMat G w₀) *ᵥ ψ) := by
          rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose,
            kerProj_symm (incMat G w₀), dotProduct_comm]
      _ = ψ (Fin.last G.numE) := by
          rw [hProjψ]
          simp
      _ = 1 / Real.sqrt w₀ := by simp [ψ]
  refine ⟨hψ_norm, ?_⟩
  rw [hdot_u₀ψ, div_pow, one_pow, Real.sq_sqrt hw₀.le]
  dsimp only [w₀]
  field_simp

/-- True-input lower bound: a unit flow of energy `≤ W` implies `⟨u₀, Q(M x) u₀⟩ ≥ 4 / 5`. -/
private theorem specQuad_true_ge {n : ℕ} (G : SPGraph n) {W : ℝ} (hW : 0 < W)
    {Q : ℝ[X]} (hQ_zero : Q.eval 0 = 1) (hQ_nn : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ Q.eval t)
    {x : BitString n} {f : Fin G.numE → ℝ} (hf : G.IsUnitFlow x f) (hf_en : G.flowEnergy f ≤ W) :
    let w₀ := 1 / (4 * W)
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    4 / 5 ≤ dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀) := by
  intro w₀ u₀
  have hw₀ : 0 < w₀ := by positivity
  set hM := specMat_isHermitian G w₀ x
  let ψ : Fin (G.numE + 1) → ℝ :=
    Fin.snoc (fun e' => f e' / Real.sqrt (G.weight e')) (1 / Real.sqrt w₀)
  obtain ⟨-, hMψ⟩ := circulation_ker G hw₀ hf
  obtain ⟨hψ_norm, hdot_sq⟩ := circulation_norm_and_dot G hW hf hf_en
  have horth (j : Fin (G.numE + 1)) (hj : hM.eigenvalues j ≠ 0) :
      dotProduct (⇑(hM.eigenvectorBasis j)) ψ = 0 := by
    have hMsymm : (specMat G w₀ x)ᵀ = specMat G w₀ x := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM
    have hsym : dotProduct (⇑(hM.eigenvectorBasis j)) (specMat G w₀ x *ᵥ ψ) =
        hM.eigenvalues j * dotProduct (⇑(hM.eigenvectorBasis j)) ψ := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsymm, hM.mulVec_eigenvectorBasis j,
        smul_dotProduct, smul_eq_mul]
    have h0 : hM.eigenvalues j * dotProduct (⇑(hM.eigenvectorBasis j)) ψ = 0 := by
      rw [← hsym, hMψ, dotProduct_zero]
    exact (mul_eq_zero.1 h0).resolve_left hj
  set Z : Finset (Fin (G.numE + 1)) := univ.filter fun j => hM.eigenvalues j = 0
  have hparseval_u₀ψ : dotProduct u₀ ψ =
      ∑ j ∈ Z, dotProduct (⇑(hM.eigenvectorBasis j)) u₀ *
        dotProduct (⇑(hM.eigenvectorBasis j)) ψ := by
    rw [real_isHermitian_parseval_dotProduct hM u₀ ψ]
    symm
    exact Finset.sum_filter_of_ne fun j _ hne => by
      by_contra h0
      exact hne (by rw [horth j h0, mul_zero])
  have hparseval_ψ : ∑ j ∈ Z, (dotProduct (⇑(hM.eigenvectorBasis j)) ψ) ^ 2 ≤ dotProduct ψ ψ := by
    have hall : ∑ j, (dotProduct (⇑(hM.eigenvectorBasis j)) ψ) ^ 2 = dotProduct ψ ψ := by
      simpa using (real_isHermitian_aeval_quad hM 1 ψ).symm
    rw [← hall]
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hzero_le_p : ∑ j ∈ Z, (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 ≤
      dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀) := by
    rw [real_isHermitian_aeval_quad hM Q u₀]
    calc ∑ j ∈ Z, (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2
        = ∑ j ∈ Z, Q.eval (hM.eigenvalues j) * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 :=
          Finset.sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2, hQ_zero, one_mul]
      _ ≤ ∑ j, Q.eval (hM.eigenvalues j) * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
            mul_nonneg (hQ_nn _ (specMat_eig_bounds G w₀ x j).1 (specMat_eig_bounds G w₀ x j).2)
              (sq_nonneg _)
  have hcs := hparseval_u₀ψ ▸ Finset.sum_mul_sq_le_sq_mul_sq Z
    (fun j => dotProduct (⇑(hM.eigenvectorBasis j)) u₀)
    (fun j => dotProduct (⇑(hM.eigenvectorBasis j)) ψ)
  have hp_nn : 0 ≤ dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀) :=
    (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hzero_le_p
  have hmul_le : 4 * W ≤ dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀) * (5 * W) := by
    calc 4 * W = (dotProduct u₀ ψ) ^ 2 := hdot_sq.symm
      _ ≤ (∑ j ∈ Z, (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2) *
            (∑ j ∈ Z, (dotProduct (⇑(hM.eigenvectorBasis j)) ψ) ^ 2) := hcs
      _ ≤ dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀) * dotProduct ψ ψ :=
          mul_le_mul hzero_le_p hparseval_ψ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp_nn
      _ ≤ dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀) * (5 * W) :=
          mul_le_mul_of_nonneg_left hψ_norm hp_nn
  nlinarith

/-- Properties of the small-eigenvalue spectral projection `u` of `u₀` and `u' = kerProj B *ᵥ u`. -/
private theorem smallEigVec_props {n : ℕ} (G : SPGraph n) (w₀ δ : ℝ) (x : BitString n) :
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    let hM := specMat_isHermitian G w₀ x
    let Ssmall := univ.filter fun j : Fin (G.numE + 1) => hM.eigenvalues j < δ
    let u : Fin (G.numE + 1) → ℝ := fun a =>
      ∑ j ∈ Ssmall, dotProduct (⇑(hM.eigenvectorBasis j)) u₀ * ⇑(hM.eigenvectorBasis j) a
    let u' : Fin (G.numE + 1) → ℝ := kerProj (incMat G w₀) *ᵥ u
    dotProduct u u = ∑ j ∈ Ssmall, (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 ∧
    dotProduct (Pi.single (Fin.last G.numE) 1) u' = dotProduct u u ∧
    ∑ e, (closedInd G x e * u' e) ^ 2 ≤ δ * dotProduct u u := by
  intro u₀ hM Ssmall u u'
  have hcoeff_u (j : Fin (G.numE + 1)) :
      dotProduct (⇑(hM.eigenvectorBasis j)) u =
        if j ∈ Ssmall then dotProduct (⇑(hM.eigenvectorBasis j)) u₀ else 0 := by
    rw [dotProduct]
    simp_rw [u, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (k : Fin (G.numE + 1)) :
        ∑ a, ⇑(hM.eigenvectorBasis j) a *
            (dotProduct (⇑(hM.eigenvectorBasis k)) u₀ * ⇑(hM.eigenvectorBasis k) a) =
          dotProduct (⇑(hM.eigenvectorBasis k)) u₀ * (if j = k then 1 else 0) := by
      rw [← eigenvectorBasis_dotProduct_eq hM j k]
      have hdp : dotProduct (⇑(hM.eigenvectorBasis j)) (⇑(hM.eigenvectorBasis k)) =
          ∑ a, ⇑(hM.eigenvectorBasis j) a * ⇑(hM.eigenvectorBasis k) a := rfl
      rw [hdp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hterm]
    by_cases hj : j ∈ Ssmall
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hkj
        simp [Ne.symm hkj]
      · intro h
        exact absurd hj h
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk => by simp [show j ≠ k from fun h => hj (h ▸ hk)]
  have hu_norm : dotProduct u u = ∑ j ∈ Ssmall, (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 := by
    have h1 := real_isHermitian_aeval_quad hM 1 u
    simp only [map_one, one_mulVec, eval_one, one_mul] at h1
    rw [h1]
    have hfilt : univ.filter (· ∈ Ssmall) = Ssmall := by
      ext j
      simp
    simp_rw [hcoeff_u, ite_pow, zero_pow two_ne_zero, ← Finset.sum_filter]
    rw [hfilt]
  refine ⟨hu_norm, ?_, ?_⟩
  · have hu₀u : dotProduct u₀ u = dotProduct u u := by
      rw [real_isHermitian_parseval_dotProduct hM u₀ u, hu_norm]
      simp_rw [hcoeff_u, mul_ite, mul_zero, ← sq, ← Finset.sum_filter]
      rw [show univ.filter (· ∈ Ssmall) = Ssmall from by
        ext j
        simp]
    calc dotProduct (Pi.single (Fin.last G.numE) 1) (kerProj (incMat G w₀) *ᵥ u)
        = dotProduct u₀ u := by
          rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, kerProj_symm (incMat G w₀)]
      _ = dotProduct u u := hu₀u
  · have h1 : ∑ e, (closedInd G x e * u' e) ^ 2 = dotProduct u (specMat G w₀ x *ᵥ u) := by
      dsimp only [specMat]
      rw [dotProduct_proj_diag_proj (kerProj_symm (incMat G w₀)) (closedInd G x) u]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases closedInd_zero_or_one G x e with h | h <;> simp [u', h]
    have hq := real_isHermitian_aeval_quad hM X u
    simp only [aeval_X, eval_X] at hq
    rw [h1, hq, hu_norm, Finset.mul_sum]
    simp_rw [hcoeff_u, ite_pow, zero_pow two_ne_zero, mul_ite, mul_zero, ← Finset.sum_filter]
    rw [show univ.filter (· ∈ Ssmall) = Ssmall from by
      ext j
      simp]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (mem_filter.1 hj).2.le (sq_nonneg _)

/-- Potential-difference vector `η = (incMat G w₀)ᵀ *ᵥ φ` splits cleanly across `e₀` and closed
edges, with closed-edge energy at most `G.potEnergy φ`. -/
private theorem eta_potential_props {n : ℕ} (G : SPGraph n) (w₀ : ℝ) {x : BitString n}
    {φ : Fin G.numV → ℝ} (hφ : G.IsUnitPotential x φ) (u' : Fin (G.numE + 1) → ℝ) :
    let η : Fin (G.numE + 1) → ℝ := (incMat G w₀)ᵀ *ᵥ φ
    dotProduct η u' = -Real.sqrt w₀ * dotProduct (Pi.single (Fin.last G.numE) 1) u' +
      ∑ e, (closedInd G x e * η e) * (closedInd G x e * u' e) ∧
    ∑ e, (closedInd G x e * η e) ^ 2 ≤ G.potEnergy φ := by
  intro η
  constructor
  · rw [dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast_η : η (Fin.last G.numE) = -Real.sqrt w₀ := by
      dsimp only [η]
      rw [incMat_transpose_mulVec]
      simp [extWeight, extSrc, extDst, hφ.1, hφ.2.1]
    have hlast_c : closedInd G x (Fin.last G.numE) = 0 := by simp [closedInd]
    have he₀ : dotProduct (Pi.single (Fin.last G.numE) (1 : ℝ)) u' = u' (Fin.last G.numE) := by
      simp
    have hrest : ∑ e' : Fin G.numE, η e'.castSucc * u' e'.castSucc =
        ∑ e' : Fin G.numE, (closedInd G x e'.castSucc * η e'.castSucc) *
          (closedInd G x e'.castSucc * u' e'.castSucc) := by
      refine Finset.sum_congr rfl fun e' _ => ?_
      simp only [closedInd, Fin.lastCases_castSucc]
      cases hact : (x (G.var e') == G.pos e')
      · simp
      · have hη0 : η e'.castSucc = 0 := by
          dsimp only [η]
          rw [incMat_transpose_mulVec]
          simp [extSrc, extDst, hφ.2.2 e' hact]
        simp [hη0]
    rw [hlast_c, zero_mul, zero_mul, add_zero, he₀, hlast_η, hrest]
    ring
  · rw [Fin.sum_univ_castSucc]
    simp only [closedInd, Fin.lastCases_last, zero_mul, zero_pow two_ne_zero, add_zero]
    calc ∑ e' : Fin G.numE, (closedInd G x e'.castSucc * η e'.castSucc) ^ 2
        ≤ ∑ e' : Fin G.numE, (η e'.castSucc) ^ 2 := Finset.sum_le_sum fun e' _ => by
          rcases closedInd_zero_or_one G x e'.castSucc with h | h <;> simp [h, sq_nonneg]
      _ = G.potEnergy φ := Finset.sum_congr rfl fun e' _ => by
          dsimp only [η]
          rw [incMat_transpose_mulVec]
          simp only [extWeight, extSrc, extDst, Fin.snoc_castSucc, mul_pow,
            Real.sq_sqrt (G.weight_pos e').le]

/-- Small-eigenvalue projection of `u₀` has squared norm `≤ 4 * W ^ 2 * δ` when a unit potential of
energy `≤ W` exists. -/
private theorem smallEig_norm_le {n : ℕ} (G : SPGraph n) {W δ : ℝ} (hW : 0 < W) (hδ : 0 ≤ δ)
    {x : BitString n} {φ : Fin G.numV → ℝ} (hφ : G.IsUnitPotential x φ)
    (hφ_en : G.potEnergy φ ≤ W) :
    let w₀ := 1 / (4 * W)
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    let hM := specMat_isHermitian G w₀ x
    ∑ j ∈ univ.filter (fun j => hM.eigenvalues j < δ),
        (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 ≤ 4 * W ^ 2 * δ := by
  intro w₀ u₀ hM
  have hw₀ : 0 < w₀ := by positivity
  set Ssmall := univ.filter fun j : Fin (G.numE + 1) => hM.eigenvalues j < δ
  let u : Fin (G.numE + 1) → ℝ := fun a =>
    ∑ j ∈ Ssmall, dotProduct (⇑(hM.eigenvectorBasis j)) u₀ * ⇑(hM.eigenvectorBasis j) a
  let u' : Fin (G.numE + 1) → ℝ := kerProj (incMat G w₀) *ᵥ u
  obtain ⟨hu_norm, hu₀u', hu'_en⟩ := smallEigVec_props G w₀ δ x
  let η : Fin (G.numE + 1) → ℝ := (incMat G w₀)ᵀ *ᵥ φ
  have hη_orth : dotProduct η u' = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, mulVec_kerProj, zero_dotProduct]
  obtain ⟨hη_split, hη_en0⟩ := eta_potential_props G w₀ hφ u'
  have hη_en : ∑ e, (closedInd G x e * η e) ^ 2 ≤ W := hη_en0.trans hφ_en
  have heq_dot : Real.sqrt w₀ * dotProduct u u =
      ∑ e, (closedInd G x e * η e) * (closedInd G x e * u' e) := by
    rw [← hu₀u']
    linarith [hη_orth, hη_split]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun e => closedInd G x e * η e) (fun e => closedInd G x e * u' e)
  rw [← heq_dot, mul_pow, Real.sq_sqrt hw₀.le] at hcs
  have hbound : w₀ * (dotProduct u u) ^ 2 ≤ W * (δ * dotProduct u u) :=
    hcs.trans (mul_le_mul hη_en hu'_en (Finset.sum_nonneg fun _ _ => sq_nonneg _) hW.le)
  have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hkey : w₀ * dotProduct u u ≤ W * δ := by
    rcases eq_or_lt_of_le hu_nn with h0 | hpos
    · rw [← h0, mul_zero]
      positivity
    · nlinarith
  have hratio : W * δ / w₀ = 4 * W ^ 2 * δ := by
    dsimp only [w₀]
    field_simp
  rw [← hu_norm]
  exact ((le_div_iff₀ hw₀).2 (by linarith)).trans_eq hratio

private theorem kerProj_e0_norm_le {n : ℕ} (G : SPGraph n) (w₀ : ℝ) :
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    dotProduct u₀ u₀ ≤ 1 := by
  have he₀ : dotProduct (Pi.single (Fin.last G.numE) (1 : ℝ))
      (Pi.single (Fin.last G.numE) (1 : ℝ)) = 1 := by simp
  exact (dotProduct_proj_le (kerProj_symm (incMat G w₀))
    (kerProj_idem (incMat G w₀)) _).trans_eq he₀

/-- False-input upper bound: a unit potential of energy `≤ √L` implies `⟨u₀, Q(M x) u₀⟩ ≤ 1 / 5`. -/
private theorem specQuad_false_le {n L : ℕ} (hL : 1 ≤ L) (G : SPGraph n)
    {Q : ℝ[X]} (hQ_le1 : ∀ t, 0 ≤ t → t ≤ 1 → Q.eval t ≤ 1)
    (hQ_small : ∀ t, 1 / (40 * (L : ℝ)) ≤ t → t ≤ 1 → Q.eval t ≤ 1 / 36)
    {x : BitString n} {φ : Fin G.numV → ℝ} (hφ : G.IsUnitPotential x φ)
    (hφ_en : G.potEnergy φ ≤ Real.sqrt (L : ℝ)) :
    let w₀ := 1 / (4 * Real.sqrt (L : ℝ))
    let u₀ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) (1 : ℝ)
    dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀) ≤ 1 / 5 := by
  intro w₀ u₀
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hW : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 hL_pos
  set δ : ℝ := 1 / (40 * (L : ℝ))
  set hM := specMat_isHermitian G w₀ x
  have hu₀_norm : dotProduct u₀ u₀ ≤ 1 := kerProj_e0_norm_le G w₀
  have hsmall := smallEig_norm_le G hW (by positivity : 0 ≤ δ) hφ hφ_en
  have h4W : 4 * Real.sqrt (L : ℝ) ^ 2 * δ = 1 / 10 := by
    rw [Real.sq_sqrt hL_pos.le]
    dsimp only [δ]
    field_simp
    norm_num
  rw [real_isHermitian_aeval_quad hM Q u₀,
    ← Finset.sum_filter_add_sum_filter_not univ (fun j => hM.eigenvalues j < δ)]
  have hpart1 :
      ∑ j ∈ univ.filter (fun j => hM.eigenvalues j < δ),
          Q.eval (hM.eigenvalues j) * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 ≤ 1 / 10 := by
    calc ∑ j ∈ univ.filter (fun j => hM.eigenvalues j < δ),
            Q.eval (hM.eigenvalues j) * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2
        ≤ ∑ j ∈ univ.filter (fun j => hM.eigenvalues j < δ),
            1 * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (hQ_le1 _ (specMat_eig_bounds G w₀ x j).1 (specMat_eig_bounds G w₀ x j).2) (sq_nonneg _)
      _ ≤ 4 * Real.sqrt (L : ℝ) ^ 2 * δ := by
          simp only [one_mul]
          exact hsmall
      _ = 1 / 10 := h4W
  have hpart2 :
      ∑ j ∈ univ.filter (fun j => ¬ hM.eigenvalues j < δ),
          Q.eval (hM.eigenvalues j) * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 ≤ 1 / 36 := by
    have hparseval : ∑ j, (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 = dotProduct u₀ u₀ := by
      simpa using (real_isHermitian_aeval_quad hM 1 u₀).symm
    calc ∑ j ∈ univ.filter (fun j => ¬ hM.eigenvalues j < δ),
            Q.eval (hM.eigenvalues j) * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2
        ≤ ∑ j ∈ univ.filter (fun j => ¬ hM.eigenvalues j < δ),
            (1 / 36 : ℝ) * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
            (hQ_small _ (not_lt.1 (mem_filter.1 hj).2) (specMat_eig_bounds G w₀ x j).2)
            (sq_nonneg _)
      _ ≤ ∑ j, (1 / 36 : ℝ) * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (1 / 36 : ℝ) * dotProduct u₀ u₀ := by rw [← Finset.mul_sum, hparseval]
      _ ≤ 1 / 36 := by linarith
  linarith

/-- Core spectral separation lemma: every constant-free NNF De Morgan formula `F` admits a real
function `p ∈ lowDegree ℝ (Fin n) (20 * (Nat.sqrt F.leafSize + 1))` with `0 ≤ p x ≤ 1`,
`4 / 5 ≤ p x` whenever `F.eval interpretation x = true`, and `p x ≤ 1 / 5` whenever
`F.eval interpretation x = false`. -/
private theorem exists_lowDegree_sep_of_isNNF_isConstFree {n : ℕ}
    {F : Formula Boolean.signature n} (hNNF : F.IsNNF) (hCF : F.IsConstantFree) :
    ∃ p ∈ lowDegree ℝ (Fin n) (20 * (Nat.sqrt F.leafSize + 1)),
      (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧
      (∀ x, F.eval interpretation x = true → 4 / 5 ≤ p x) ∧
      (∀ x, F.eval interpretation x = false → p x ≤ 1 / 5) := by
  have hL1 : 1 ≤ F.leafSize := isConstFree_one_le_leafSize hNNF hCF
  have hW : 0 < Real.sqrt (F.leafSize : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL1)
  obtain ⟨G, hG_flow, hG_pot⟩ := exists_spGraph_of_isNNF_isConstFree hNNF hCF
  obtain ⟨Q, hQ_deg, hQ_zero, hQ_01, hQ_small⟩ := exists_chebyshev_sep_poly hL1
  let w₀ : ℝ := 1 / (4 * Real.sqrt (F.leafSize : ℝ))
  let u₀ : Fin (G.numE + 1) → ℝ := kerProj (incMat G w₀) *ᵥ Pi.single (Fin.last G.numE) 1
  let p : BitString n → ℝ := fun x => dotProduct u₀ (Polynomial.aeval (specMat G w₀ x) Q *ᵥ u₀)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · have hp_eq : p = fun x =>
        ∑ a, ∑ b, (u₀ a * u₀ b) * (Polynomial.aeval (specMat G w₀ x) Q) a b := by
      funext x
      dsimp only [p]
      rw [dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hp_eq]
    exact lowDegree_mono hQ_deg (sum_apply_mem_lowDegree univ _ fun a _ =>
      sum_apply_mem_lowDegree univ _ fun b _ =>
        Submodule.smul_mem _ (u₀ a * u₀ b)
          (matrix_aeval_mem_lowDegree (specMat G w₀) (specMat_mem_lowDegree G w₀) Q a b))
  · intro x
    set hM := specMat_isHermitian G w₀ x
    have hu₀_norm : dotProduct u₀ u₀ ≤ 1 := kerProj_e0_norm_le G w₀
    have hparseval : ∑ j, (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 = dotProduct u₀ u₀ := by
      simpa using (real_isHermitian_aeval_quad hM 1 u₀).symm
    dsimp only [p]
    rw [real_isHermitian_aeval_quad hM Q u₀]
    refine ⟨Finset.sum_nonneg fun j _ =>
      mul_nonneg (hQ_01 _ (specMat_eig_bounds G w₀ x j).1 (specMat_eig_bounds G w₀ x j).2).1
        (sq_nonneg _), ?_⟩
    calc ∑ j, Q.eval (hM.eigenvalues j) * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2
        ≤ ∑ j, 1 * (dotProduct (⇑(hM.eigenvectorBasis j)) u₀) ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (hQ_01 _ (specMat_eig_bounds G w₀ x j).1 (specMat_eig_bounds G w₀ x j).2).2
            (sq_nonneg _)
      _ = dotProduct u₀ u₀ := by simp [hparseval]
      _ ≤ 1 := hu₀_norm
  · intro x hx
    obtain ⟨f, hf, hen⟩ := hG_flow x hx
    exact specQuad_true_ge G hW hQ_zero (fun t ht0 ht1 => (hQ_01 t ht0 ht1).1) hf hen
  · intro x hx
    obtain ⟨φ, hφ, hen⟩ := hG_pot x hx
    exact specQuad_false_le hL1 G (fun t ht0 ht1 => (hQ_01 t ht0 ht1).2) hQ_small hφ hen

/-- Amplified low-degree approximation for any De Morgan formula
`F : Formula Boolean.signature n`. -/
private theorem exists_mem_lowDegree_approx_formula {n : ℕ} (F : Formula Boolean.signature n)
    (r : ℕ) :
    ∃ p ∈ lowDegree ℝ (Fin n) (20 * (2 * r + 1) * (Nat.sqrt F.leafSize + 1)),
      ∀ x : BitString n,
        |p x - bitVal ℝ (F.eval interpretation x)| ≤ (1 / 5 : ℝ) * (16 / 25 : ℝ) ^ r := by
  rcases Formula.restrict_eq_const_or_isSimplified PartialAssignment.empty F with ⟨b, hb⟩ | hH
  · refine ⟨fun _ => bitVal ℝ b, const_mem_lowDegree _ _, fun x => ?_⟩
    have hFx : F.eval interpretation x = b := by
      have h : (F.restrict PartialAssignment.empty).eval interpretation x =
          F.eval interpretation x := by simp
      rw [hb] at h
      simpa using h.symm
    rw [hFx, sub_self, abs_zero]
    positivity
  · set G : Formula Boolean.signature n := (F.restrict PartialAssignment.empty).nnf false
    have hG_eval (x : BitString n) : G.eval interpretation x = F.eval interpretation x := by
      simp [G]
    have hG_size : G.leafSize ≤ F.leafSize := by
      have hnnf : G.leafSize = (F.restrict PartialAssignment.empty).leafSize :=
        Formula.leafSize_nnf ..
      rw [hnnf]
      simpa only [PartialAssignment.free_empty, Formula.leafSizeIn_univ] using
        Formula.leafSize_restrict_le PartialAssignment.empty F
    obtain ⟨p, hp_deg, hp_01, hp_true, hp_false⟩ :=
      exists_lowDegree_sep_of_isNNF_isConstFree
        (Formula.isNNF_nnf (F.restrict PartialAssignment.empty) false)
        (hH.isConstantFree.nnf false)
    let q : BitString n → ℝ := fun x => (bernsteinMajPoly r).eval (p x)
    have hq_deg : q ∈ lowDegree ℝ (Fin n) (20 * (2 * r + 1) * (Nat.sqrt F.leafSize + 1)) := by
      have hle : (bernsteinMajPoly r).natDegree * (20 * (Nat.sqrt G.leafSize + 1)) ≤
          20 * (2 * r + 1) * (Nat.sqrt F.leafSize + 1) := by
        calc (bernsteinMajPoly r).natDegree * (20 * (Nat.sqrt G.leafSize + 1))
            ≤ (2 * r + 1) * (20 * (Nat.sqrt F.leafSize + 1)) :=
              Nat.mul_le_mul (natDegree_bernsteinMajPoly_le r)
                (Nat.mul_le_mul_left 20 (Nat.add_le_add_right (Nat.sqrt_le_sqrt hG_size) 1))
          _ = 20 * (2 * r + 1) * (Nat.sqrt F.leafSize + 1) := by ring
      exact lowDegree_mono hle (eval_comp_mem_lowDegree hp_deg (bernsteinMajPoly r))
    have htail (t : ℝ) (ht0 : 0 ≤ t) (ht5 : t ≤ 1 / 5) :
        (bernsteinMajPoly r).eval t ≤ (1 / 5 : ℝ) * (16 / 25 : ℝ) ^ r := by
      have h1 := eval_bernsteinMajPoly_le_of_le_half r ht0 (by linarith)
      have h4t : 4 * t * (1 - t) ≤ 16 / 25 := by nlinarith
      have hpow : (4 * t * (1 - t)) ^ r ≤ (16 / 25 : ℝ) ^ r :=
        pow_le_pow_left₀ (by nlinarith) h4t r
      exact h1.trans (mul_le_mul ht5 hpow (pow_nonneg (by nlinarith) _) (by norm_num))
    refine ⟨q, hq_deg, fun x => ?_⟩
    rw [← hG_eval x]
    cases hGx : G.eval interpretation x with
    | false =>
      rw [bitVal_false, sub_zero,
        abs_of_nonneg (eval_bernsteinMajPoly_nonneg r (hp_01 x).1 (hp_01 x).2)]
      exact htail (p x) (hp_01 x).1 (hp_false x hGx)
    | true =>
      rw [bitVal_true, abs_sub_comm]
      have hsym := eval_bernsteinMajPoly_add_one_sub r (p x)
      have hsub : 1 - q x = (bernsteinMajPoly r).eval (1 - p x) := by
        dsimp only [q]
        linarith
      rw [hsub, abs_of_nonneg (eval_bernsteinMajPoly_nonneg r (by linarith [(hp_01 x).2])
        (by linarith [(hp_01 x).1]))]
      exact htail (1 - p x) (by linarith [(hp_01 x).2]) (by linarith [hp_true x hGx])

/-- **Reichardt's amplified approximate-degree bound for De Morgan formulas**:
for every Boolean function `f` and every amplification parameter `r : ℕ`,
`adeg_{(1/5)(16/25)^r}(f) ≤ 20 * (2 * r + 1) * (⌊√(L(f))⌋ + 1)` [Reichardt2011], [Tal2014]. -/
theorem approxDegree_le_formulaSize {n : ℕ} (f : BooleanFunction n) (r : ℕ) :
    QueryComplexity.approxDegree ((1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ r) f ≤
      20 * (2 * r + 1) * (Nat.sqrt (formulaSize f) + 1) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  obtain ⟨p, hp_deg, hp_approx⟩ := exists_mem_lowDegree_approx_formula F r
  rw [← hL]
  refine QueryComplexity.approxDegree_le_of_mem_lowDegree hp_deg fun x => ?_
  have hcoe : (((1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ r : ℝ≥0) : ℝ) =
      (1 / 5 : ℝ) * (16 / 25 : ℝ) ^ r := by
    push_cast
    rfl
  rw [hcoe, ← hF x]
  exact hp_approx x

/-- **Reichardt's `O(√L)` approximate-degree bound for De Morgan formulas**:
every Boolean function `f` satisfies `adeg_{1/3}(f) ≤ 20 * (⌊√(L(f))⌋ + 1)` [Reichardt2011]. -/
theorem approxDegree_one_third_le_formulaSize {n : ℕ} (f : BooleanFunction n) :
    QueryComplexity.approxDegree (1 / 3) f ≤ 20 * (Nat.sqrt (formulaSize f) + 1) := by
  have h0 := approxDegree_le_formulaSize f 0
  have hε : (1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ 0 ≤ (1 / 3 : ℝ≥0) := by
    rw [pow_zero, mul_one]
    exact_mod_cast (show (1 / 5 : ℝ) ≤ 1 / 3 by norm_num)
  exact (QueryComplexity.approxDegree_antitone hε).trans (by simpa using h0)

end SpectralSeparation

end Cslib.Circuits.Boolean
