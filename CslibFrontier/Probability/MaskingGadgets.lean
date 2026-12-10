/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MaskingComponents

/-!
# Domain-oriented masked multipliers under glitches and register transitions

A masked hardware gadget computes on shares with fresh randomness `ω`, uniform on a finite set `Ω`
and drawn afresh for every trace. Its leakage is modelled by *components*: each glitch-extended
combinational cone, together with the registers it feeds, leaks an arbitrary function of the values
it depends on (its *view*). Register transitions `h (old, new)` and glitches between two consecutive
evaluations are covered by letting the secret be the **pair of consecutive inputs** and every
component see its views in both evaluations (`viewLaw`). If every view is a fixed function of a
secret-dependent permutation of the randomness, every component's marginal law is independent of
the secret (`Cslib.Probability.viewLaw_marginal`), and the Gaussian bound of
`Probability/MaskingComponents` applies: `N` traces are `(N c + log (1 / δ), δ)`-pairwise close,
`c = componentCost n A σsq` of second order in the components' signal-to-noise ratios
(`Cslib.Probability.pairwiseClose_pi_gaussianMixture_gadget`).

**The multipliers of OpenTitan's masked AES S-box** (OpenTitan, `hw/ip/aes/rtl/aes_sbox_dom.sv`,
modules `aes_dom_indep_mul_gf2pn` and `aes_dom_dep_mul_gf2pn`, read 2026-12-10), over any finite
commutative ring (the hardware uses `GF(2⁴)` and `GF(2²)`):
* **DOM-independent** (`domIndepView`): shares `(x₀, x - x₀)`, `(y₀, y - y₀)`, cross products
  reshared by `z`; four components (the two domains with their inner products and stored reshared
  cross terms, and the two cross-domain cones). Each view is a permutation of `(x₀, y₀, z)`
  (`Cslib.Probability.domIndepView_equidistributed`).
* **DOM-dependent**, the optimized version with blinding (`domDepView`): `y` blinded by `z₀`, the
  correction terms `xᵢ z₀` reshared by `z₁`; six components (two blinding cones, two correction
  cones, two calculation cones). Each view is a fixed shape of a permutation of `(x₀, y₀, z₀, z₁)`
  (`Cslib.Probability.domDepView_equidistributed`).
The headlines are `Cslib.Probability.pairwiseClose_pi_gaussianMixture_domIndep` and
`Cslib.Probability.pairwiseClose_pi_gaussianMixture_domDep`; with the previous input fixed and its
masks fresh, the current inputs are pairwise close with the same cost
(`Cslib.Probability.pairwiseClose_pi_gaussianMixture_domIndep_prev`).

**Scope.** The input sharings are fresh and uniform (the multiplier stand-alone). In the S-box the
inputs come from earlier stages and the randomness is partly reused across S-box instances; that
composition is a separate step. The functional correctness of the gadgets (the output shares sum to
`x y` in characteristic `2`) is not restated here. The statements and proofs are ours.

## Main definitions

* `Cslib.Probability.viewLaw`: the law of a gadget's component views.
* `Cslib.Probability.componentCost`: the per-trace cost of Gaussian components.
* `Cslib.Probability.domIndepView`, `Cslib.Probability.domDepView`: the multipliers' views.

## Main results

* `Cslib.Probability.viewLaw_marginal`: equidistributed views have secret-independent marginals.
* `Cslib.Probability.pairwiseClose_pi_gaussianMixture_gadget`: the gadget bound.
* `Cslib.Probability.domIndepView_equidistributed`, `Cslib.Probability.domDepView_equidistributed`.
* `Cslib.Probability.pairwiseClose_pi_gaussianMixture_domIndep`,
  `Cslib.Probability.pairwiseClose_pi_gaussianMixture_domIndep_prev`,
  `Cslib.Probability.pairwiseClose_pi_gaussianMixture_domDep`.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

/-- **The per-trace cost of `n + 1` Gaussian leakage components** in
`pairwiseClose_pi_gaussianMixture_components`: `4 K ∑_{|T| ≥ 2} ∏_{i ∈ T} αᵢ ∏_{i ∉ T} βᵢ`, with
`αᵢ = 4 exp (m Aᵢ² / (2 σsq)) (exp (m Aᵢ² / σsq) - 1)`,
`βᵢ = exp (m Aᵢ² / (2 σsq)) exp (m Aᵢ² / σsq)` and `m = n + 1`. -/
@[expose] noncomputable def componentCost (n : ℕ) (A : Fin (n + 1) → ℝ) (σsq : ℝ) : ℝ :=
  4 * (pairsUp (Fin (n + 1))).card * ∑ T ∈ pairsUp (Fin (n + 1)),
    ∏ i, (if i ∈ T then 4 * (Real.exp ((n + 1 : ℕ) * A i ^ 2 / (2 * σsq)) *
      (Real.exp ((n + 1 : ℕ) * A i ^ 2 / σsq) - 1))
    else Real.exp ((n + 1 : ℕ) * A i ^ 2 / (2 * σsq)) * Real.exp ((n + 1 : ℕ) * A i ^ 2 / σsq))

/-! ### Gadgets: views of components as functions of the secret and the randomness -/

section Views

variable {S Ω U : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace U]
  [MeasurableSingletonClass U] {m : ℕ}

/-- **The law of the component views of a gadget.** The randomness `ω` is uniform on the finite
set `Ω`, and under secret `s` component `i` sees the view `V s ω i`. -/
noncomputable def viewLaw (V : S → Ω → Fin m → U) (s : S) : Measure (Fin m → U) :=
  ∑ ω, (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.dirac (V s ω)

instance (V : S → Ω → Fin m → U) (s : S) : IsProbabilityMeasure (viewLaw V s) := by
  constructor
  simp only [viewLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- Averages over the view law are averages over the randomness. -/
theorem sum_measureReal_viewLaw_mul [Fintype U] (V : S → Ω → Fin m → U)
    (s : S) (h : (Fin m → U) → ℝ) :
    ∑ x, (viewLaw V s).real {x} * h x = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, h (V s ω) := by
  classical
  have hreal (x : Fin m → U) : (viewLaw V s).real {x} =
      ∑ ω, (Fintype.card Ω : ℝ)⁻¹ * if V s ω = x then 1 else 0 := by
    rw [measureReal_def, viewLaw, FunLike.coe_sum, Finset.sum_apply,
      ENNReal.toReal_sum fun ω _ => by
        rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)]
    refine sum_congr rfl fun ω _ => ?_
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, Measure.dirac_apply' _
      (measurableSet_singleton x)]
    by_cases hx : V s ω = x <;> simp [hx, Set.indicator]
  simp only [hreal, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun ω _ => by simp

/-- **Equidistributed views give secret-independent marginals.** If for every secret and every
component the view is a fixed function `g i` of a re-parametrization of the randomness, then the
marginal of every component is the same for all secrets: the law `π i` of `g i ω`. -/
theorem viewLaw_marginal [Fintype U] [DecidableEq U] {V : S → Ω → Fin m → U}
    {g : Fin m → Ω → U} (hV : ∀ s i, ∃ e : Ω ≃ Ω, ∀ ω, V s ω i = g i (e ω)) (s : S) (i : Fin m)
    (h : U → ℝ) :
    ∑ x, (viewLaw V s).real {x} * h (x i) =
      ∑ u, ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, if g i ω = u then 1 else 0) * h u := by
  obtain ⟨e, he⟩ := hV s i
  rw [sum_measureReal_viewLaw_mul V s fun x => h (x i)]
  simp only [he, e.sum_comp fun ω => h (g i ω), sum_mul, mul_assoc, ite_mul, one_mul, zero_mul,
    ← mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun ω _ => by simp

omit [Nonempty Ω] [MeasurableSpace U] [MeasurableSingletonClass U] in
/-- The `π`-average of a function is its average over the randomness through `g`. -/
private theorem sum_marginal_mul [Fintype U] [DecidableEq U] (g : Ω → U) (f : U → ℝ) :
    ∑ u, ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, if g ω = u then 1 else 0) * f u =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f (g ω) := by
  simp only [sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, ← mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun ω _ => by simp

/-- **Masked gadgets with equidistributed views are pairwise close (Rényi order 2).** A gadget
with `n + 1` leakage components draws its randomness uniformly on `Ω` afresh for every trace;
under secret `s` component `i` sees `V s ω i`, and every view is a fixed function `g i` of a
re-parametrization of the randomness (so its law does not depend on the secret). If in trace `j`
of `N` every sample is `∑ i, ℓ j i (V s ω i) k` plus Gaussian noise of variance `v ≥ σsq > 0`,
independent across samples and traces, and every leakage vector of component `i` is within `A i`
of its average over the randomness, the records are pairwise close with the second-order cost of
`pairwiseClose_pi_gaussianMixture_components`. -/
theorem pairwiseClose_pi_gaussianMixture_gadget [Fintype U] {n : ℕ}
    {V : S → Ω → Fin (n + 1) → U} {g : Fin (n + 1) → Ω → U}
    (hV : ∀ s i, ∃ e : Ω ≃ Ω, ∀ ω, V s ω i = g i (e ω)) {N d : ℕ}
    {ℓ : Fin N → Fin (n + 1) → U → Fin d → ℝ} {A : Fin (n + 1) → ℝ} {σsq : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, ℓ j i (g i ω) k) ^ 2 ≤
      A i ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose
      (fun s => Measure.pi fun j => gaussianMixture (viewLaw V s) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * componentCost n A σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) := by
  classical
  exact pairwiseClose_pi_gaussianMixture_components (U := fun _ => U) (viewLaw V)
      (fun i u => (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, if g i ω = u then 1 else 0)
      (fun s i h => viewLaw_marginal hV s i h) hσ hv
      (fun j i u => by
        simpa only [sum_marginal_mul (g i) fun u' => ℓ j i u' _] using hA j i u) hδ

end Views

/-! ### Views built from per-evaluation re-parametrizations -/

/-- A family of injective self-maps of a finite set, one per evaluation, is a permutation of the
randomness of both evaluations. -/
theorem exists_equiv_pi_of_injective {T : Type*} [Finite T] (φ : Fin 2 → T → T)
    (hφ : ∀ e, Function.Injective (φ e)) :
    ∃ E : (Fin 2 → T) ≃ (Fin 2 → T), ∀ ω, E ω = fun e => φ e (ω e) :=
  ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp fun _ _ h =>
    funext fun e => hφ e (congrFun h e)), fun _ => rfl⟩

/-! ### The DOM-independent multiplier -/

section DomIndep

variable {F : Type*} [CommRing F]

/-- **The views of a DOM-independent multiplier in one evaluation.** The secret is `(x, y)`, the
randomness `(x₀, y₀, z)`: the shares are `(x₀, x - x₀)` and `(y₀, y - y₀)`, and `z` reshares the
cross-domain products. The four leakage components (glitch-extended cones and the registers they
feed, with their transitions) see:
* domain 0: `(x₀, y₀, x₀ (y - y₀) + z)` — the inner product `x₀ y₀` is a function of the first two,
  and the stored cross term `x₀ y₁ + z` is the domain-0 output register;
* domain 1: `(x₁, y₁, x₁ y₀ + z)`;
* the cross-domain cone of `x₀ y₁ + z`: `(x₀, y₁, z)`; that of `x₁ y₀ + z`: `(x₁, y₀, z)`. -/
@[expose] def domIndepView₁ (s : F × F) (ω : F × F × F) : Fin 4 → F × F × F :=
  ![(ω.1, ω.2.1, ω.1 * (s.2 - ω.2.1) + ω.2.2),
    (s.1 - ω.1, s.2 - ω.2.1, (s.1 - ω.1) * ω.2.1 + ω.2.2),
    (ω.1, s.2 - ω.2.1, ω.2.2),
    (s.1 - ω.1, ω.2.1, ω.2.2)]

/-- **Two consecutive evaluations.** The secret is the pair of consecutive inputs and every
component sees its views in both evaluations, which covers the transition `h (old, new)` of every
register and every glitch of a cone between the two evaluations' inputs. -/
@[expose] def domIndepView (s : Fin 2 → F × F) (ω : Fin 2 → F × F × F) :
    Fin 4 → Fin 2 → F × F × F :=
  fun i e => domIndepView₁ (s e) (ω e) i

/-- The inverses of the views of one evaluation. -/
private def domIndepInv₁ (s : F × F) : Fin 4 → F × F × F → F × F × F :=
  ![fun p => (p.1, p.2.1, p.2.2 - p.1 * (s.2 - p.2.1)),
    fun p => (s.1 - p.1, s.2 - p.2.1, p.2.2 - p.1 * (s.2 - p.2.1)),
    fun p => (p.1, s.2 - p.2.1, p.2.2),
    fun p => (s.1 - p.1, p.2.1, p.2.2)]

/-- Every view of one evaluation is an injective function of the randomness. -/
theorem domIndepView₁_injective (s : F × F) (i : Fin 4) :
    Function.Injective fun ω => domIndepView₁ s ω i := by
  refine Function.LeftInverse.injective (g := domIndepInv₁ s i) fun ω => ?_
  obtain ⟨a, b, z⟩ := ω
  fin_cases i <;> simp [domIndepView₁, domIndepInv₁]

/-- **Component-level first-order security of the DOM-independent multiplier.** Over any finite
commutative ring, under glitches and register transitions across two evaluations, every
component's view is a permutation of the uniform randomness, whatever the pair of secrets. -/
theorem domIndepView_equidistributed [Finite F] (s : Fin 2 → F × F) (i : Fin 4) :
    ∃ e : (Fin 2 → F × F × F) ≃ (Fin 2 → F × F × F), ∀ ω, domIndepView s ω i = id (e ω) := by
  obtain ⟨E, hE⟩ := exists_equiv_pi_of_injective (fun e ω => domIndepView₁ (s e) ω i)
    fun e => domIndepView₁_injective (s e) i
  exact ⟨E, fun ω => by rw [hE]; rfl⟩

end DomIndep

/-! ### The DOM-dependent multiplier -/

section DomDep

variable {F : Type*} [CommRing F]

/-- **The views of a DOM-dependent multiplier in one evaluation** (the optimized version with
blinding). The secret is `(x, y)`, the randomness `(x₀, y₀, z₀, z₁)`: the shares are `(x₀, x₁)`,
`(y₀, y₁)`, `y` is blinded by `z₀` and the correction terms `xᵢ z₀` are reshared by `z₁`. The six
leakage components (cones with the registers they feed, unused coordinates `0`) see:
* the blinding cones `(y₀, z₀)` and `(y₁, z₀)`;
* the correction cones `(x₀, z₀, z₁)` and `(x₁, z₀, z₁)`;
* the two calculation cones, each combining its domain's shares with the other domain's blinded
  register and its own reshared correction: `(x₀, y₀, y₁ + z₀, x₀ z₀ + z₁)` and
  `(x₁, y₁, y₀ + z₀, x₁ z₀ + z₁)`. -/
@[expose] def domDepView₁ (s : F × F) (ω : F × F × F × F) : Fin 6 → F × F × F × F :=
  ![(ω.2.1, ω.2.2.1, 0, 0),
    (s.2 - ω.2.1, ω.2.2.1, 0, 0),
    (ω.1, ω.2.2.1, ω.2.2.2, 0),
    (s.1 - ω.1, ω.2.2.1, ω.2.2.2, 0),
    (ω.1, ω.2.1, s.2 - ω.2.1 + ω.2.2.1, ω.1 * ω.2.2.1 + ω.2.2.2),
    (s.1 - ω.1, s.2 - ω.2.1, ω.2.1 + ω.2.2.1, (s.1 - ω.1) * ω.2.2.1 + ω.2.2.2)]

/-- Two consecutive evaluations, as for `domIndepView`. -/
@[expose] def domDepView (s : Fin 2 → F × F) (ω : Fin 2 → F × F × F × F) :
    Fin 6 → Fin 2 → F × F × F × F :=
  fun i e => domDepView₁ (s e) (ω e) i

/-- The secret-independent shape of each view. -/
@[expose] def domDepShape : Fin 6 → F × F × F × F → F × F × F × F :=
  ![fun p => (p.2.1, p.2.2.1, 0, 0), fun p => (p.2.1, p.2.2.1, 0, 0),
    fun p => (p.1, p.2.2.1, p.2.2.2, 0), fun p => (p.1, p.2.2.1, p.2.2.2, 0), id, id]

/-- The secret-dependent re-parametrization of the randomness behind each view. -/
private def domDepRe (s : F × F) : Fin 6 → F × F × F × F → F × F × F × F :=
  ![id, fun p => (p.1, s.2 - p.2.1, p.2.2), id, fun p => (s.1 - p.1, p.2),
    fun p => (p.1, p.2.1, s.2 - p.2.1 + p.2.2.1, p.1 * p.2.2.1 + p.2.2.2),
    fun p => (s.1 - p.1, s.2 - p.2.1, p.2.1 + p.2.2.1, (s.1 - p.1) * p.2.2.1 + p.2.2.2)]

/-- Inverses of the re-parametrizations. -/
private def domDepReInv (s : F × F) : Fin 6 → F × F × F × F → F × F × F × F :=
  ![id, fun p => (p.1, s.2 - p.2.1, p.2.2), id, fun p => (s.1 - p.1, p.2),
    fun p => (p.1, p.2.1, p.2.2.1 - (s.2 - p.2.1), p.2.2.2 - p.1 * (p.2.2.1 - (s.2 - p.2.1))),
    fun p => (s.1 - p.1, s.2 - p.2.1, p.2.2.1 - (s.2 - p.2.1),
      p.2.2.2 - p.1 * (p.2.2.1 - (s.2 - p.2.1)))]

private theorem domDepView₁_eq (s : F × F) (ω : F × F × F × F) (i : Fin 6) :
    domDepView₁ s ω i = domDepShape i (domDepRe s i ω) := by
  fin_cases i <;> rfl

private theorem domDepRe_injective (s : F × F) (i : Fin 6) :
    Function.Injective (domDepRe s i) := by
  refine Function.LeftInverse.injective (g := domDepReInv s i) fun ω => ?_
  obtain ⟨a, b, c, d⟩ := ω
  fin_cases i <;> simp [domDepRe, domDepReInv]

/-- **Component-level first-order security of the DOM-dependent multiplier.** Over any finite
commutative ring, under glitches and register transitions across two evaluations, every
component's view is a fixed shape of a permutation of the uniform randomness, whatever the pair of
secrets. -/
theorem domDepView_equidistributed [Finite F] (s : Fin 2 → F × F) (i : Fin 6) :
    ∃ e : (Fin 2 → F × F × F × F) ≃ (Fin 2 → F × F × F × F), ∀ ω,
      domDepView s ω i = (fun ω e => domDepShape i (ω e)) (e ω) := by
  obtain ⟨E, hE⟩ := exists_equiv_pi_of_injective (fun e => domDepRe (s e) i)
    fun e => domDepRe_injective (s e) i
  exact ⟨E, fun ω => by rw [hE]; funext e; exact domDepView₁_eq (s e) (ω e) i⟩

end DomDep

/-! ### Gaussian traces of the multipliers -/

section Traces

variable {F : Type*} [CommRing F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
  {N d : ℕ} {σsq : ℝ} {v : ℝ≥0} {δ : ℝ}

/-- **DOM-independent multiplier traces are pairwise close.** A trace records two consecutive
evaluations of a DOM-independent multiplier over the finite ring `F` with fresh uniform randomness;
the secret is the pair of consecutive inputs. Every sample is the sum of arbitrary leakage functions
`ℓ j i` of the four components' views (glitch-extended cones and register transitions across the
two evaluations) plus Gaussian noise of variance `v ≥ σsq > 0`. If every leakage vector of
component `i` is within `A i` of its average over the randomness, the records of all pairs of
inputs are `(N c + log (1 / δ), δ)`-pairwise close with the second-order cost
`c = componentCost 3 A σsq`. -/
theorem pairwiseClose_pi_gaussianMixture_domIndep
    {ℓ : Fin N → Fin 4 → (Fin 2 → F × F × F) → Fin d → ℝ} {A : Fin 4 → ℝ} (hσ : 0 < σsq)
    (hv : σsq ≤ v)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - (Fintype.card (Fin 2 → F × F × F) : ℝ)⁻¹ *
      ∑ ω, ℓ j i ω k) ^ 2 ≤ A i ^ 2) (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s : Fin 2 → F × F => Measure.pi fun j =>
        gaussianMixture (viewLaw domIndepView s) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * componentCost 3 A σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) :=
  pairwiseClose_pi_gaussianMixture_gadget (n := 3) (V := domIndepView) (g := fun _ => id)
    (fun s i => domIndepView_equidistributed s i) hσ hv hA hδ

/-- **The previous evaluation as fresh-masked context.** With the previous input `p` fixed (any
value, its masks fresh), the records of the current inputs are pairwise close with the same cost:
the restriction of `pairwiseClose_pi_gaussianMixture_domIndep` to pairs `(p, x)`. -/
theorem pairwiseClose_pi_gaussianMixture_domIndep_prev
    {ℓ : Fin N → Fin 4 → (Fin 2 → F × F × F) → Fin d → ℝ} {A : Fin 4 → ℝ} (hσ : 0 < σsq)
    (hv : σsq ≤ v)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - (Fintype.card (Fin 2 → F × F × F) : ℝ)⁻¹ *
      ∑ ω, ℓ j i ω k) ^ 2 ≤ A i ^ 2) (hδ : 0 < δ) (p : F × F) :
    Cslib.Privacy.PairwiseClose (fun x : F × F => Measure.pi fun j =>
        gaussianMixture (viewLaw domIndepView ![p, x]) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * componentCost 3 A σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) :=
  fun x x' B hB => pairwiseClose_pi_gaussianMixture_domIndep hσ hv hA hδ ![p, x] ![p, x'] B hB

/-- **DOM-dependent multiplier traces are pairwise close**, as
`pairwiseClose_pi_gaussianMixture_domIndep` for the six components of the optimized
DOM-dependent multiplier; the averages are over the randomness through the views' shapes. -/
theorem pairwiseClose_pi_gaussianMixture_domDep
    {ℓ : Fin N → Fin 6 → (Fin 2 → F × F × F × F) → Fin d → ℝ} {A : Fin 6 → ℝ} (hσ : 0 < σsq)
    (hv : σsq ≤ v)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - (Fintype.card (Fin 2 → F × F × F × F) : ℝ)⁻¹ *
      ∑ ω : Fin 2 → F × F × F × F, ℓ j i (fun e => domDepShape i (ω e)) k) ^ 2 ≤ A i ^ 2)
    (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s : Fin 2 → F × F => Measure.pi fun j =>
        gaussianMixture (viewLaw domDepView s) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * componentCost 5 A σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) :=
  pairwiseClose_pi_gaussianMixture_gadget (n := 5) (V := domDepView)
    (g := fun i ω e => domDepShape i (ω e)) (fun s i => domDepView_equidistributed s i) hσ hv hA hδ

end Traces

end Cslib.Probability
