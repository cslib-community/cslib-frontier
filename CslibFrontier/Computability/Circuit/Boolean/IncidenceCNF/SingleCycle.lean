/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Unconditional
public import CslibFrontier.Computability.Circuit.Arithmetic.Homogenization
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycleSplit
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The single-cycle predicate

The *single-cycle predicate* `B_m` accepts the Boolean `m × m` matrices that are the permutation
matrix of one cycle through all `m` vertices (`Cslib.Circuits.IncidenceCNF.cycleFn`). This module
proves Corollary 6 of the manuscript of #8623 [Anonymous, Corollary 6][Anonymous2026MonotoneCNF]
relative to two results it does not formalize: the projection of `HC_m` onto the 2-CNF's
representative `P_n` that the manuscript obtains from a verifier and
[OpenAI, Lemma 3.4][OpenAI2026HamiltonianPermanent] (`VerifierProjection`), and the bound of
Theorem 1 with some exponent `δ` (`SMLBound`). The steps of the manuscript's proof (Section 11) are
proved here:

* the component of degree `m` of the multilinear representative of `B_m` is `HC_m`
  (`Cslib.Circuits.IncidenceCNF.homogeneousComponent_cycleFn`): each accepted matrix has `m` ones,
  and the lowest component of an indicator polynomial is the product of its positive literals
  (`Cslib.Circuits.IncidenceCNF.homogeneousComponent_indicatorPoly`);
* homogenization keeps a circuit syntactically multilinear
  (`Cslib.Circuits.Circuit.IsSyntacticallyMultilinear.exists_homogeneousComponent`);
* splitting a vertex pads a projection with one variable per arc to every larger order
  (`Cslib.Circuits.IncidenceCNF.ArcLabels.exists_of_le`, from
  `Matrix.hamiltonianCycleSum_splitVertex`);
* substituting the labels of such a projection keeps a circuit syntactically multilinear
  (`Cslib.Circuits.IncidenceCNF.ArcLabels.exists_circuit`);
* choosing the largest `n` with `A₀ N ≤ m` gives `N = Θ(m)`, and the polynomial overhead is
  absorbed for every `γ < δ / 2` (`Cslib.Circuits.IncidenceCNF.rpow_le_size_cycleFn`).

Sizes count gates, as in `SMLBound`; the manuscript counts wires.

## Main definitions

* `Cslib.Circuits.IncidenceCNF.cycleFn`: the single-cycle predicate `B_m`.
* `Cslib.Circuits.IncidenceCNF.ArcLabels`: projections of `HC_m` with each variable on at most one
  arc.
* `Cslib.Circuits.IncidenceCNF.VerifierProjection`, `Cslib.Circuits.IncidenceCNF.SMLBound`: the
  two hypotheses.

## Main results

* `Cslib.Circuits.IncidenceCNF.homogeneousComponent_cycleFn`: the component of degree `m` of `B_m`
  is `HC_m`.
* `Cslib.Circuits.IncidenceCNF.ArcLabels.exists_of_le`: padding.
* `Cslib.Circuits.IncidenceCNF.ArcLabels.exists_circuit`: substitution.
* `Cslib.Circuits.IncidenceCNF.rpow_le_size_cycleFn`: Corollary 6, relative to the two hypotheses.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Corollary 6 and Section 11][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 3.4][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open MvPolynomial Equiv Finset BitString

/-! ### The single-cycle predicate and its homogeneous component -/

/-- The bits of the permutation matrix of `σ`, in row-major order. -/
@[expose] def permBits {m : ℕ} (σ : Perm (Fin m)) (z : Fin (m * m)) : Bool :=
  decide (σ (finProdFinEquiv.symm z).1 = (finProdFinEquiv.symm z).2)

open Classical in
/-- The *single-cycle predicate* `B_m`: the Boolean `m × m` matrix, read in row-major order, is the
permutation matrix of one cycle through all of `Fin m`. -/
@[expose] noncomputable def cycleFn (m : ℕ) (z : Fin (m * m) → Bool) : Bool :=
  decide (∃ σ : Perm (Fin m), σ.IsCycleOn Set.univ ∧ permBits σ = z)

theorem permBits_injective (m : ℕ) : Function.Injective (permBits (m := m)) := by
  intro σ τ h
  refine Equiv.ext fun i => ?_
  have := congrFun h (finProdFinEquiv (i, σ i))
  simp only [permBits, Equiv.symm_apply_apply, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

/-- A permutation matrix has `m` ones. -/
theorem card_permBits {m : ℕ} (σ : Perm (Fin m)) : #{z | permBits σ z = true} = m := by
  rw [Finset.card_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [permBits]

/-- The component of degree `d` of `p * q`, for `p` homogeneous of degree `d`, is `p` times the
constant term of `q`. -/
private theorem homogeneousComponent_mul_of_isHomogeneous {ι R : Type*} [CommRing R]
    {p : MvPolynomial ι R} {d : ℕ} (hp : p.IsHomogeneous d) (q : MvPolynomial ι R) :
    homogeneousComponent d (p * q) = p * C (constantCoeff q) := by
  conv_lhs => rw [← sum_homogeneousComponent q, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [homogeneousComponent_of_mem (hp.mul (homogeneousComponent_isHomogeneous 0 q)),
      homogeneousComponent_zero, constantCoeff_eq]
    simp
  · intro j _ hj
    rw [homogeneousComponent_of_mem (hp.mul (homogeneousComponent_isHomogeneous j q))]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

/-- **The lowest component of an indicator polynomial.** The indicator polynomial of a point `a`
of the cube has no monomial of degree below the number of ones of `a`, and its component of that
degree is the product of the variables where `a` is one. -/
theorem homogeneousComponent_indicatorPoly {ι R : Type*} [Fintype ι] [CommRing R]
    (a : ι → Bool) :
    homogeneousComponent #{i | a i = true} (indicatorPoly a : MvPolynomial ι R) =
      ∏ i, if a i then X i else 1 := by
  have hsplit : (indicatorPoly a : MvPolynomial ι R) =
      (∏ i, if a i then X i else 1) * ∏ i, if a i then 1 else 1 - X i := by
    rw [indicatorPoly, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases a i <;> simp
  have hp : (∏ i, if a i then X i else 1 : MvPolynomial ι R).IsHomogeneous
      #{i | a i = true} := by
    rw [Finset.card_filter]
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    cases a i
    · exact isHomogeneous_one ι R
    · exact isHomogeneous_X R i
  rw [hsplit, homogeneousComponent_mul_of_isHomogeneous hp, map_prod]
  have : ∏ i, constantCoeff (if a i then 1 else 1 - X i : MvPolynomial ι R) = 1 :=
    Finset.prod_eq_one fun i _ => by cases a i <;> simp
  rw [this, C_1, mul_one]

/-- The monomial of the permutation matrix of `σ` is the product of its entries of the generic
matrix. -/
private theorem prod_permBits {F : Type*} [CommRing F] {m : ℕ} (σ : Perm (Fin m)) :
    (∏ z, if permBits σ z then X z else 1 : MvPolynomial (Fin (m * m)) F) =
      ∏ i, Arithmetic.genericMatrix F m i (σ i) := by
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [permBits, Equiv.symm_apply_apply, decide_eq_true_eq]
  rw [Finset.prod_ite_eq]
  simp [Arithmetic.genericMatrix]

/-- **The component of degree `m` of `B_m` is `HC_m`** [Anonymous, Section 11]
[Anonymous2026MonotoneCNF]: each accepted matrix is the indicator of the arcs of one cycle, so its
interpolation term has lowest component the product of its arcs. -/
theorem homogeneousComponent_cycleFn (F : Type*) [Field F] (m : ℕ) :
    homogeneousComponent m (multilinearExtension fun z => bitVal F (cycleFn m z)) =
      (Arithmetic.genericMatrix F m).hamiltonianCycleSum := by
  classical
  rw [multilinearExtension, map_sum]
  simp_rw [homogeneousComponent_C_mul]
  have hb (z : Fin (m * m) → Bool) : bitVal F (cycleFn m z) =
      if z ∈ (univ.filter fun σ : Perm (Fin m) => σ.IsCycleOn Set.univ).image permBits then 1
        else 0 := by
    simp [cycleFn, bitVal]
  simp_rw [hb, apply_ite C, C_1, C_0, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image fun σ _ τ _ h =>
    permBits_injective m h, Matrix.hamiltonianCycleSum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := homogeneousComponent_indicatorPoly (R := F) (permBits σ)
  rw [card_permBits] at h
  rw [h, prod_permBits]

/-! ### Projections of `HC_m` with one arc per variable -/

/-- Arc labels for a projection of `HC_m` onto polynomials in `N` variables: each arc of the
complete directed graph on `Fin m` carries a variable or a constant, and each variable labels at
most one arc. -/
structure ArcLabels (F : Type*) (N m : ℕ) where
  /-- The label of each arc. -/
  label : Fin m × Fin m → Fin N ⊕ F
  /-- Each variable labels at most one arc. -/
  injective : ∀ p q v, label p = .inl v → label q = .inl v → p = q

namespace ArcLabels

variable {F : Type*} [CommRing F] {N m : ℕ}

/-- The arc weights of a labelling: the variable or the constant on each arc. -/
@[expose] noncomputable def matrix (ℓ : ArcLabels F N m) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin N) F) :=
  Matrix.of fun i j => Sum.elim X C (ℓ.label (i, j))

/-- The labels after splitting vertex `a` (`Matrix.splitVertex`), on `Option (Fin m)`. -/
private def splitLabel (ℓ : Fin m × Fin m → Fin N ⊕ F) (a : Fin m) :
    Option (Fin m) × Option (Fin m) → Fin N ⊕ F
  | (some i, some j) => if i = a then .inr 0 else ℓ (i, j)
  | (some i, none) => .inr (if i = a then 1 else 0)
  | (none, some j) => ℓ (a, j)
  | (none, none) => .inr 0

/-- Splitting a vertex moves each variable to at most one arc. -/
private theorem splitLabel_injective (ℓ : ArcLabels F N m) (a : Fin m) :
    ∀ p q v, splitLabel ℓ.label a p = .inl v → splitLabel ℓ.label a q = .inl v → p = q := by
  rintro ⟨_ | i, _ | j⟩ ⟨_ | i', _ | j'⟩ v hp hq <;>
    simp only [splitLabel, reduceCtorEq] at hp hq <;>
    (try split_ifs at hp with hi) <;> (try split_ifs at hq with hi') <;>
    have := ℓ.injective _ _ v hp hq <;> simp_all

/-- **Padding a projection by one vertex.** Splitting vertex `0` along a forced arc gives arc
labels of order `m + 1` with the same Hamiltonian cycle sum. -/
noncomputable def split (ℓ : ArcLabels F N (m + 1)) : ArcLabels F N (m + 2) where
  label p := splitLabel ℓ.label 0 (_root_.finSuccEquiv (m + 1) p.1, _root_.finSuccEquiv (m + 1) p.2)
  injective p q v hp hq := by
    have := splitLabel_injective ℓ 0 _ _ v hp hq
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    exact Prod.ext this.1 this.2

theorem hamiltonianCycleSum_split (ℓ : ArcLabels F N (m + 1)) :
    ℓ.split.matrix.hamiltonianCycleSum = ℓ.matrix.hamiltonianCycleSum := by
  have h : ℓ.split.matrix =
      (Matrix.splitVertex ℓ.matrix 0).submatrix (_root_.finSuccEquiv (m + 1))
        (_root_.finSuccEquiv (m + 1)) := by
    refine Matrix.ext fun i j => ?_
    simp only [matrix, split, Matrix.of_apply, Matrix.submatrix_apply]
    generalize _root_.finSuccEquiv (m + 1) i = o
    generalize _root_.finSuccEquiv (m + 1) j = o'
    rcases o with _ | i <;> rcases o' with _ | j <;>
      simp only [splitLabel, Matrix.splitVertex, Matrix.of_apply] <;> (try split_ifs) <;> simp
  rw [h, Matrix.hamiltonianCycleSum_submatrix_equiv, Matrix.hamiltonianCycleSum_splitVertex]

/-- **Padding a projection.** Arc labels of a positive order `m₀` give arc labels of every larger
order with the same Hamiltonian cycle sum. -/
theorem exists_of_le {m₀ : ℕ} (ℓ₀ : ArcLabels F N m₀) (h₀ : 1 ≤ m₀) {m : ℕ} (hm : m₀ ≤ m) :
    ∃ ℓ : ArcLabels F N m, ℓ.matrix.hamiltonianCycleSum = ℓ₀.matrix.hamiltonianCycleSum := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨ℓ₀, rfl⟩
  | succ m hm ih =>
    obtain ⟨ℓ, hℓ⟩ := ih
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact ⟨ℓ.split, (hamiltonianCycleSum_split ℓ).trans hℓ⟩

/-! ### Substituting the labels into a circuit -/

/-- The circuit of one label: an input, or a constant gate. -/
private noncomputable def labelGate : Fin N ⊕ F → Circuit (arithSignature F) N 1
  | .inl v => Circuit.wiring _ ![v]
  | .inr c => Circuit.oneGate (σ := arithSignature F) (ArithOp.const c) Fin.elim0

omit [CommRing F] in
private theorem size_labelGate_le (x : Fin N ⊕ F) : (labelGate x).size ≤ 1 := by
  cases x <;> simp [labelGate]

private theorem eval_labelGate (x : Fin N ⊕ F) :
    (labelGate x).eval (arithInterpretationWith F C) X 0 = Sum.elim X C x := by
  cases x <;> simp [labelGate, arithInterpretationWith]

omit [CommRing F] in
private theorem wireSupport_labelGate (x : Fin N ⊕ F) :
    (labelGate x).program.wireSupport ((labelGate x).outputs 0) =
      Sum.elim (fun v => {v}) (fun _ => ∅) x := by
  cases x with
  | inl v => simp [labelGate]
  | inr c =>
    change (Program.gate _ _).wireSupport (.gate (Fin.last 0)) = ∅
    rw [Program.wireSupport_gate_last]
    simp [Line.inputSupport]

/-- The circuit whose output `k` is the label of arc `k`, in row-major order. -/
private noncomputable def labelCircuit (ℓ : ArcLabels F N m) :
    Circuit (arithSignature F) N (m * m) :=
  Circuit.pi fun k => labelGate (ℓ.label (finProdFinEquiv.symm k))

omit [CommRing F] in
private theorem size_labelCircuit_le (ℓ : ArcLabels F N m) : (labelCircuit ℓ).size ≤ m * m := by
  rw [labelCircuit, Circuit.size_pi]
  calc ∑ k, (labelGate (ℓ.label (finProdFinEquiv.symm k))).size ≤ ∑ _k : Fin (m * m), 1 :=
        Finset.sum_le_sum fun k _ => size_labelGate_le _
    _ = m * m := by simp

omit [CommRing F] in
private theorem wireSupport_labelCircuit (ℓ : ArcLabels F N m) (k : Fin (m * m)) :
    (labelCircuit ℓ).program.wireSupport ((labelCircuit ℓ).outputs k) =
      Sum.elim (fun v => {v}) (fun _ => ∅) (ℓ.label (finProdFinEquiv.symm k)) := by
  have h := congrFun (Circuit.eval_pi (I := supportInterpretation (arithSignature F) N)
    (fun k => labelGate (ℓ.label (finProdFinEquiv.symm k))) fun i => {i}) k
  exact h.trans (wireSupport_labelGate _)

/-- **Substituting the labels keeps syntactic multilinearity.** A syntactically multilinear circuit
computing `HC_m` gives one with at most `m²` more gates computing the Hamiltonian cycle sum of the
labels: the inputs are replaced by the labels, and distinct arcs carry distinct variables. -/
theorem exists_circuit {c : Circuit (arithSignature F) (m * m) 1}
    (hc : c.IsSyntacticallyMultilinear)
    (hHC : c.eval (arithInterpretationWith F C) X 0 =
      (Arithmetic.genericMatrix F m).hamiltonianCycleSum) (ℓ : ArcLabels F N m) :
    ∃ c' : Circuit (arithSignature F) N 1, c'.IsSyntacticallyMultilinear ∧
      c'.size ≤ c.size + m * m ∧
      c'.eval (arithInterpretationWith F C) X 0 = ℓ.matrix.hamiltonianCycleSum := by
  refine ⟨c.comp (labelCircuit ℓ), ?_, ?_, ?_⟩
  · refine (Program.isDecomposableAt_append_iff _ _ _ _).2 ⟨?_, hc.decomposesOver ?_⟩
    · rw [Program.isDecomposableAt_iff_decomposesOver, labelCircuit,
        Circuit.decomposesOver_pi]
      intro k
      cases ℓ.label (finProdFinEquiv.symm k) with
      | inl v => simp [labelGate]
      | inr c => exact (Circuit.decomposesOver_oneGate _ _ _ _).2 fun h => by cases h
    · intro k k' hkk'
      simp only [wireSupport_labelCircuit]
      rcases hv : ℓ.label (finProdFinEquiv.symm k) with v | a <;>
        rcases hv' : ℓ.label (finProdFinEquiv.symm k') with v' | a' <;> simp only [Sum.elim_inl,
          Sum.elim_inr, Finset.disjoint_singleton, Finset.disjoint_empty_left,
          Finset.disjoint_empty_right]
      rintro rfl
      exact hkk' (finProdFinEquiv.symm.injective (ℓ.injective _ _ v hv hv'))
  · rw [Circuit.size_comp]
    have := size_labelCircuit_le ℓ
    omega
  · rw [Circuit.eval_comp]
    have hρ : (labelCircuit ℓ).eval (arithInterpretationWith F C) X =
        fun k => Sum.elim X C (ℓ.label (finProdFinEquiv.symm k)) := by
      rw [labelCircuit, Circuit.eval_pi]
      funext k
      exact eval_labelGate _
    rw [hρ, ← Circuit.aeval_polynomial_mvPolynomial, Circuit.polynomial, hHC,
      AlgHom.map_hamiltonianCycleSum]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Arithmetic.genericMatrix, matrix, Matrix.map_apply, Matrix.of_apply, aeval_X,
      Equiv.symm_apply_apply]

end ArcLabels

/-! ### The count -/

open Filter Real

/-- The polynomial overhead of the reduction is absorbed: for `2 γ < δ` and every large `x`,
`5 (x + 1)² · 2 ^ (x ^ (2 γ)) < 2 ^ ((c x) ^ δ)`. -/
private theorem eventually_overhead_lt {c δ γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hγδ : 2 * γ < δ) :
    ∀ᶠ x : ℝ in atTop, 5 * (x + 1) ^ 2 * (2 : ℝ) ^ (x ^ (2 * γ)) < (2 : ℝ) ^ ((c * x) ^ δ) := by
  have hδ : 0 < δ := by linarith
  set K := c ^ δ with hK
  have hK0 : 0 < K := rpow_pos_of_pos hc δ
  have hl2 : 0 < log 2 := log_pos one_lt_two
  -- `x ^ (2 γ) ≤ K / 3 · x ^ δ`
  have h1 : ∀ᶠ x : ℝ in atTop, x ^ (2 * γ) ≤ K / 3 * x ^ δ := by
    have ht := tendsto_rpow_neg_atTop (show 0 < δ - 2 * γ by linarith)
    filter_upwards [(ht.eventually (ge_mem_nhds (show (0 : ℝ) < K / 3 by positivity))),
      eventually_gt_atTop 0] with x hx hx0
    have : x ^ (2 * γ) = x ^ (-(δ - 2 * γ)) * x ^ δ := by
      rw [← rpow_add hx0]
      ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right hx (rpow_nonneg hx0.le δ)
  -- `log (5 (x + 1)²) ≤ log 20 + 2 log x ≤ K / 3 · log 2 · x ^ δ`
  have h2 : ∀ᶠ x : ℝ in atTop, log (5 * (x + 1) ^ 2) ≤ K / 3 * log 2 * x ^ δ := by
    have hε : 0 < K / 3 * log 2 / 4 := by positivity
    filter_upwards [(isLittleO_log_rpow_atTop hδ).bound hε,
      (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (log 20 / (K / 3 * log 2 / 2))),
      eventually_ge_atTop 1] with x hlog hbig hx1
    have hx0 : 0 < x := by linarith
    have hpow : 0 < x ^ δ := rpow_pos_of_pos hx0 δ
    have h20 : log (5 * (x + 1) ^ 2) ≤ log 20 + 2 * log x := by
      rw [show log 20 + 2 * log x = log (20 * x ^ 2) by
        rw [log_mul (by norm_num) (by positivity), log_pow]; push_cast; ring]
      exact log_le_log (by positivity) (by nlinarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx1),
      abs_of_pos hpow] at hlog
    have : log 20 ≤ K / 3 * log 2 / 2 * x ^ δ := by
      rw [div_le_iff₀ (by positivity)] at hbig
      linarith
    nlinarith
  filter_upwards [h1, h2, eventually_ge_atTop 1] with x h1 h2 hx1
  have hx0 : 0 < x := by linarith
  have hpos : 0 < 5 * (x + 1) ^ 2 := by positivity
  rw [show 5 * (x + 1) ^ 2 = (2 : ℝ) ^ (logb 2 (5 * (x + 1) ^ 2)) from
    (rpow_logb (by norm_num) (by norm_num) hpos).symm, ← rpow_add (by norm_num)]
  refine rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
  rw [mul_rpow hc.le hx0.le, ← hK]
  have hlogb : logb 2 (5 * (x + 1) ^ 2) ≤ K / 3 * x ^ δ := by
    rw [logb, div_le_iff₀ hl2]
    linarith
  have : 0 < K / 3 * x ^ δ := by positivity
  linarith

/-- The Hamiltonian cycle sum of the empty matrix is `1`: the empty permutation is one cycle
through all of the empty type. -/
private theorem hamiltonianCycleSum_fin_zero {R : Type*} [CommSemiring R]
    (M : Matrix (Fin 0) (Fin 0) R) : M.hamiltonianCycleSum = 1 := by
  classical
  rw [Matrix.hamiltonianCycleSum, Finset.sum_eq_single (1 : Perm (Fin 0))]
  · simp
  · intro σ _ hσ
    exact absurd (Subsingleton.elim σ 1) hσ
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Set.univ_eq_empty_iff.2 inferInstance]; exact Perm.isCycleOn_empty⟩) h

/-- Arc labels for `P_n`, `n ≥ 2`, have positive order: `P_n` vanishes at the all-false point,
while the Hamiltonian cycle sum of order `0` is `1`. -/
private theorem one_le_of_arcLabels {F : Type*} [Field F] {n m : ℕ} (hn : 2 ≤ n)
    (ℓ : ArcLabels F (n + n.choose 2) m)
    (h : ℓ.matrix.hamiltonianCycleSum = multilinearExtension fun z => bitVal F (fn n z)) :
    1 ≤ m := by
  by_contra hm
  obtain rfl : m = 0 := by omega
  rw [hamiltonianCycleSum_fin_zero] at h
  have hH : fn n (fun _ => false) = false := by
    rw [Bool.eq_false_iff]
    intro hf
    rw [fn, H_eq_true_iff] at hf
    rcases hf ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩ with h' | h'
    · simp at h'
    · exact absurd (h' ⟨0, by omega⟩ (Sym2.mem_mk_left _ _)) (by simp)
  have := congrArg (MvPolynomial.eval (bitPoint (fun _ : Fin (n + n.choose 2) => false))) h
  rw [map_one, eval_multilinearExtension, hH] at this
  simp [bitVal] at this

/-- **The verifier projection of `P_n`** ([OpenAI, Lemma 3.4][OpenAI2026HamiltonianPermanent], as
used in [Anonymous, Section 11][Anonymous2026MonotoneCNF]). There is an absolute `A₀` such that,
for every `n`, a projection of `HC_m` of order `m ≤ A₀ N`, `N = n + n (n - 1) / 2`, with each
variable on at most one arc, is the multilinear representative `P_n` of the 2-CNF over `F`. The
manuscript obtains it from a Boolean verifier of size `O(N)` for its expansion of `P_n` over the
disjoint vertex sets `I, J`. Neither the verifier nor Lemma 3.4 is formalized: this is a
hypothesis. -/
def VerifierProjection (F : Type*) [CommRing F] : Prop :=
  ∃ A₀ : ℕ, ∀ n : ℕ, ∃ m ≤ A₀ * (n + n.choose 2), ∃ ℓ : ArcLabels F (n + n.choose 2) m,
    ℓ.matrix.hamiltonianCycleSum = multilinearExtension fun z => bitVal F (fn n z)

/-- **The exponential bound for the 2-CNF with exponent `δ`** over `F`: for every large `n`, every
syntactically multilinear arithmetic circuit computing the multilinear representative of the
2-CNF on `N = n + n (n - 1) / 2` bits has at least `2 ^ (N ^ δ)` gates. Theorem 1 of
[Anonymous][Anonymous2026MonotoneCNF] states this for some `δ > 0`; it is not formalized
unconditionally, so here it is a hypothesis. -/
def SMLBound (F : Type*) [Field F] (δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
    A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
      (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size

/-- The reduction of Section 11: an SML circuit for `B_m` with `s` gates and arc labels of order at
most `m` for `P_n` give an SML circuit for `P_n` with at most `1 + 3 (m + 1)² s + m²` gates. -/
private theorem exists_circuit_P {F : Type*} [Field F] {n m m₀ : ℕ}
    {A : Circuit (arithSignature F) (m * m) 1} (hA : A.IsSyntacticallyMultilinear)
    (hAf : A.ComputesMultilinear (cycleFn m)) (ℓ₀ : ArcLabels F (n + n.choose 2) m₀)
    (h₀ : 1 ≤ m₀) (hm₀ : m₀ ≤ m)
    (hℓ₀ : ℓ₀.matrix.hamiltonianCycleSum = multilinearExtension fun z => bitVal F (fn n z)) :
    ∃ A' : Circuit (arithSignature F) (n + n.choose 2) 1, A'.IsSyntacticallyMultilinear ∧
      A'.ComputesMultilinear (fn n) ∧ A'.size ≤ 1 + 3 * (m + 1) ^ 2 * A.size + m * m := by
  obtain ⟨c₁, hc₁, hs₁, he₁⟩ := hA.exists_homogeneousComponent m
  have hAf' : A.eval (arithInterpretationWith F C) X 0 = _ := hAf
  have he := he₁ 0
  rw [hAf', homogeneousComponent_cycleFn] at he
  obtain ⟨ℓ, hℓ⟩ := ℓ₀.exists_of_le h₀ hm₀
  obtain ⟨c₂, hc₂, hs₂, he₂⟩ := ArcLabels.exists_circuit hc₁ he ℓ
  exact ⟨c₂, hc₂, he₂.trans (hℓ.trans hℓ₀), hs₂.trans (by omega)⟩

/-- The largest `n` with `A₀ N(n) ≤ m`. -/
private noncomputable def sizeFor (A₀ m : ℕ) : ℕ :=
  Nat.findGreatest (fun n => A₀ * (n + n.choose 2) ≤ m) m

private theorem sizeFor_spec (A₀ m : ℕ) : A₀ * (sizeFor A₀ m + (sizeFor A₀ m).choose 2) ≤ m :=
  Nat.findGreatest_spec (P := fun n => A₀ * (n + n.choose 2) ≤ m) (Nat.zero_le m) (by simp)

private theorem lt_sizeFor_succ {A₀ : ℕ} (hA₀ : 1 ≤ A₀) (m : ℕ) :
    m < A₀ * (sizeFor A₀ m + 1 + (sizeFor A₀ m + 1).choose 2) := by
  by_cases h : sizeFor A₀ m + 1 ≤ m
  · have := Nat.findGreatest_is_greatest (P := fun n => A₀ * (n + n.choose 2) ≤ m)
      (Nat.lt_succ_self _) h
    exact not_le.1 this
  · nlinarith

private theorem eventually_le_sizeFor (A₀ n₀ : ℕ) : ∀ᶠ m : ℕ in atTop, n₀ ≤ sizeFor A₀ m := by
  filter_upwards [eventually_ge_atTop (A₀ * (n₀ + n₀.choose 2) + n₀)] with m hm
  exact Nat.le_findGreatest (by omega) (by omega)

/-- **Corollary 6, relative to the verifier projection and Theorem 1**
[Anonymous, Corollary 6][Anonymous2026MonotoneCNF]. This is not Corollary 6 as stated in the
manuscript: it assumes the verifier projection of `P_n` (`VerifierProjection`, from
[OpenAI, Lemma 3.4][OpenAI2026HamiltonianPermanent]) and the bound of Theorem 1 with exponent `δ`
over `F` (`SMLBound`). From these, for every `0 < γ < δ / 2` and every large `m`, every
syntactically multilinear arithmetic circuit over `F` computing the multilinear representative of
the single-cycle predicate `B_m` on `m²` bits has at least `2 ^ ((m²) ^ γ)` gates.

The proof is the manuscript's: the component of degree `m` of `B_m` is `HC_m`
(`homogeneousComponent_cycleFn`); homogenization keeps the circuit syntactically multilinear;
padding the projection to order `m` by splitting a vertex and substituting its labels gives a
syntactically multilinear circuit for `P_n` with `N = Θ(m)`. Sizes count gates, as in `SMLBound`,
where the manuscript counts wires. -/
theorem rpow_le_size_cycleFn {F : Type*} [Field F] (hV : VerifierProjection F) {δ γ : ℝ}
    (hT : SMLBound F δ) (hγ : 0 < γ) (hγδ : γ < δ / 2) :
    ∀ᶠ m : ℕ in atTop, ∀ A : Circuit (arithSignature F) (m * m) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (cycleFn m) →
        (2 : ℝ) ^ (((m * m : ℕ) : ℝ) ^ γ) ≤ A.size := by
  obtain ⟨A₁, hV⟩ := hV
  set A₀ := A₁ + 1 with hA₀
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hT
  have hc : (0 : ℝ) < 1 / (3 * A₀) := by positivity
  filter_upwards [eventually_le_sizeFor A₀ (max n₁ 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_overhead_lt (δ := δ) hc hγ (by linarith)),
    eventually_ge_atTop 1] with m hnm hover hm1 A hA hAf
  set n := sizeFor A₀ m with hn
  obtain ⟨m₀, hm₀, ℓ₀, hℓ₀⟩ := hV n
  have h₀ : 1 ≤ m₀ := one_le_of_arcLabels (by omega) ℓ₀ hℓ₀
  have hm₀m : m₀ ≤ m := hm₀.trans ((Nat.mul_le_mul_right _ (by omega)).trans (sizeFor_spec A₀ m))
  obtain ⟨A', hA', hA'f, hs⟩ := exists_circuit_P hA hAf ℓ₀ h₀ hm₀m hℓ₀
  have hbound := hn₁ n (by omega) A' hA' hA'f
  -- `N ≥ m / (3 A₀)`
  have hN3 : m < 3 * A₀ * (n + n.choose 2) := by
    have h1 := lt_sizeFor_succ (show 1 ≤ A₀ by omega) m
    rw [← hn] at h1
    have h2 : n + 1 + (n + 1).choose 2 = n + n.choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    have h3 : n + 1 ≤ 2 * (n + n.choose 2) := by omega
    rw [h2] at h1
    nlinarith
  have hx0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hcx : 1 / (3 * (A₀ : ℝ)) * m ≤ ((n + n.choose 2 : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : (m : ℝ) ≤ ((3 * A₀ * (n + n.choose 2) : ℕ) : ℝ) := by exact_mod_cast hN3.le
    push_cast at this ⊢
    linarith
  have hmm : ((m * m : ℕ) : ℝ) ^ γ = (m : ℝ) ^ (2 * γ) := by
    rw [Nat.cast_mul, Real.mul_rpow hx0 hx0, ← Real.rpow_add' hx0 (by linarith), two_mul]
  rw [hmm]
  by_contra hlt
  have hlt := not_le.1 hlt
  set T := (2 : ℝ) ^ ((m : ℝ) ^ (2 * γ)) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow (by norm_num) (Real.rpow_nonneg hx0 _)
  have hsize : (A'.size : ℝ) ≤ 1 + 3 * ((m : ℝ) + 1) ^ 2 * A.size + (m : ℝ) * m := by
    exact_mod_cast hs
  have hlow : (2 : ℝ) ^ ((1 / (3 * (A₀ : ℝ)) * m) ^ δ) ≤
      (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow (by positivity) hcx (by linarith))
  have hA0 : (0 : ℝ) ≤ A.size := Nat.cast_nonneg _
  have hup : (A'.size : ℝ) < 5 * ((m : ℝ) + 1) ^ 2 * T := by
    calc (A'.size : ℝ) ≤ 1 + 3 * ((m : ℝ) + 1) ^ 2 * A.size + (m : ℝ) * m := hsize
      _ ≤ 1 + 3 * ((m : ℝ) + 1) ^ 2 * T + (m : ℝ) * m := by gcongr
      _ < 5 * ((m : ℝ) + 1) ^ 2 * T := by nlinarith
  linarith [hbound, hover, hlow, hup]

end Cslib.Circuits.IncidenceCNF
