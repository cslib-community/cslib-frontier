/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Directional

/-!
# Tests for directional affine dispersers and two-point quadratic affine restrictions

Concrete non-vacuity witnesses for
`CslibFrontier.Foundations.Combinatorics.AffineDisperser.Directional`:

* Explicit small-dimension directional affine dispersers (`x 0 * x 1` on `𝔽₂²` with `k = 2`, and
  `x 0 * x 1 * x 2` on `𝔽₂³` with `k = 3`), Boolean bridge witness, `k = 1` impossibility,
  non-affinity, and affine-equivalence invariance.
* Logarithmic counting existence at `n = 32` (`kLog 32 = 11 < 16`) and `n = 64`
  (`kLog 64 = 12 < 32`), plus hyperplane restriction from `64` to `63` variables.
* All four exhaustive cases of `exists_affineHyperplane_mem_pair_mul_eq_affine` and the 1-point
  restriction step `exists_affineHyperplane_mul_eq_affine`.
* A concrete 2-gate `CausalQuadraticSystem` computing `x 0 * x 1 * x 2`, two-point and 1-point
  quadratic elimination, and the pigeonhole bottleneck `le_of_isDirectionalAffineDisperser_decomp`.
* `simp` and `grind` checks exercising the exported automation API.
-/

public section

open Cslib.AffineDisperser
open scoped Cslib.AffineDisperser

namespace Cslib.Tests.DirectionalAffineDisperser

/-! ### Explicit small-`n` directional affine dispersers -/

/-- Auxiliary: an affine subspace of `Fin n → ZMod 2` of dimension at least `n` is `⊤`. -/
private theorem eq_top_of_finrank_ge {n : ℕ}
    {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hVne : (V : Set (Fin n → ZMod 2)).Nonempty)
    (hdim : n ≤ Module.finrank (ZMod 2) V.direction) : V = ⊤ := by
  have htop_dir : V.direction = ⊤ := Submodule.eq_top_of_finrank_eq <|
    le_antisymm (by simpa only [Module.finrank_fin_fun] using Submodule.finrank_le V.direction)
      (by simpa only [Module.finrank_fin_fun] using hdim)
  obtain ⟨v₀, hv₀⟩ := hVne
  ext x
  simp only [AffineSubspace.mem_top, iff_true]
  have hmem : x -ᵥ v₀ ∈ V.direction := by rw [htop_dir]; trivial
  have := AffineSubspace.vadd_mem_of_mem_direction hmem hv₀
  rwa [vsub_vadd] at this

/-- Quadratic product `x 0 * x 1` on `𝔽₂²`. -/
@[expose] def prod2 (x : Fin 2 → ZMod 2) : ZMod 2 := x 0 * x 1

/-- Cubic product `x 0 * x 1 * x 2` on `𝔽₂³`. -/
@[expose] def prod3 (x : Fin 3 → ZMod 2) : ZMod 2 := x 0 * x 1 * x 2

/-- `x 0 * x 1` is a `2`-directional affine disperser on `𝔽₂²`. -/
theorem isDirectionalAffineDisperser_prod2 : IsDirectionalAffineDisperser prod2 2 := by
  intro V hVne hdim h _ hh0
  have htop : V = ⊤ := eq_top_of_finrank_ge hVne hdim
  subst htop
  have hfin : ∀ d : Fin 2 → ZMod 2, d ≠ 0 →
      ∃ x y : Fin 2 → ZMod 2,
        directionalDerivative prod2 d x ≠ directionalDerivative prod2 d y := by
    decide
  obtain ⟨x, y, hxy⟩ := hfin h hh0
  exact ⟨x, trivial, y, trivial, hxy⟩

/-- `x 0 * x 1 * x 2` is a `3`-directional affine disperser on `𝔽₂³`. -/
theorem isDirectionalAffineDisperser_prod3 : IsDirectionalAffineDisperser prod3 3 := by
  intro V hVne hdim h _ hh0
  have htop : V = ⊤ := eq_top_of_finrank_ge hVne hdim
  subst htop
  have hfin : ∀ d : Fin 3 → ZMod 2, d ≠ 0 →
      ∃ x y : Fin 3 → ZMod 2,
        directionalDerivative prod3 d x ≠ directionalDerivative prod3 d y := by
    decide
  obtain ⟨x, y, hxy⟩ := hfin h hh0
  exact ⟨x, trivial, y, trivial, hxy⟩

/-- Boolean conjunction `x 0 && x 1 && x 2` is a `3`-directional affine disperser via the `Bool`
bridge. -/
example : IsBoolDirectionalAffineDisperser (fun x : Fin 3 → Bool => x 0 && x 1 && x 2) 3 := by
  have heq : boolFnToZMod2 (fun x : Fin 3 → Bool => x 0 && x 1 && x 2) = prod3 := by
    funext x
    simp only [boolFnToZMod2_and, boolFnToZMod2_coord, prod3]
  rw [IsBoolDirectionalAffineDisperser, heq]
  exact isDirectionalAffineDisperser_prod3

/-- `k = 1` impossibility, non-affinity, and affine-equivalence invariance on `prod3`. -/
example : ¬ IsDirectionalAffineDisperser prod3 1 :=
  not_isDirectionalAffineDisperser_one (by norm_num) prod3

example : ¬ IsAffineScalarOn prod3 ⊤ :=
  not_isAffineOn_of_isDirectionalAffineDisperser isDirectionalAffineDisperser_prod3 (by norm_num)
    (by rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun])

example : IsDirectionalAffineDisperser
    (prod3 ∘ AffineEquiv.constVAdd (ZMod 2) (Fin 3 → ZMod 2) ![1, 0, 1]) 3 :=
  isDirectionalAffineDisperser_comp_affineEquiv
    (AffineEquiv.constVAdd (ZMod 2) (Fin 3 → ZMod 2) ![1, 0, 1])
    isDirectionalAffineDisperser_prod3

/-! ### Logarithmic counting existence and hyperplane restriction -/

/-- Concrete values `kLog 32 = 11 < 16` and `kLog 64 = 12 < 32`, strictly breaking `n / 2`. -/
example : kLog 32 = 11 ∧ 2 * kLog 32 < 32 ∧ kLog 64 = 12 ∧ 2 * kLog 64 < 64 := by
  refine ⟨by decide, by decide, by decide, kLog_lt_half 64 (by norm_num)⟩

/-- Concrete existence of a `12`-directional affine disperser on `64` variables (both over `ZMod 2`
and `Bool`), its non-vacuous monotonicity lift to `k = 13 < 64`, and its hyperplane restriction to
`63` variables. -/
example :
    (∃ f : (Fin 64 → ZMod 2) → ZMod 2, IsDirectionalAffineDisperser f 12 ∧
      IsDirectionalAffineDisperser f 13 ∧
      IsDirectionalAffineDisperser (f ∘ hyperplaneEmbed (fun _ => 1) ⟨0, by norm_num⟩) 12) ∧
    (∃ g : (Fin 64 → Bool) → Bool, IsBoolDirectionalAffineDisperser g 12) := by
  have hk : kLog 64 = 12 := by decide
  obtain ⟨f, hf⟩ := exists_isDirectionalAffineDisperser_log 64 (by norm_num)
  rw [hk] at hf
  obtain ⟨g, hg⟩ := exists_isBoolDirectionalAffineDisperser_log 64 (by norm_num)
  rw [hk] at hg
  exact ⟨⟨f, hf, isDirectionalAffineDisperser_mono (by decide : 12 ≤ 13) hf,
    isDirectionalAffineDisperser_restrictHyperplane _ _ hf⟩, ⟨g, hg⟩⟩

/-- Concrete hyperplane range and dimension check on `𝔽₂³` (`lam = ![1, 1, 0]`, pivot `0`). -/
example :
    Set.range (hyperplaneEmbed (![1, 1, 0] : Fin 3 → ZMod 2) 0) =
      {x : Fin 3 → ZMod 2 | dotProduct ![1, 1, 0] x = 1} ∧
    Module.finrank (ZMod 2)
      ((⊤ : AffineSubspace (ZMod 2) (Fin 2 → ZMod 2)).map
        (hyperplaneEmbedAffine (![1, 1, 0] : Fin 3 → ZMod 2) 0)).direction = 2 :=
  ⟨range_hyperplaneEmbed ![1, 1, 0] 0 rfl, finrank_direction_map_hyperplaneEmbed ![1, 1, 0] 0⟩

/-! ### All four cases of two-point quadratic linearization and 1-point restriction -/

/-- Helper exercising `exists_affineHyperplane_mem_pair_mul_eq_affine` on coordinate projections
`A x = x 0` and `B x = x 1` for a given pair `(a, b)`. -/
private theorem pair_linearization_proj (a b : Fin 2 → ZMod 2) :
    ∃ (φ L : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (γ c : ZMod 2),
      a ∈ affineEqSubspace φ γ ∧ b ∈ affineEqSubspace φ γ ∧
      ∀ x ∈ affineEqSubspace φ γ, x 0 * x 1 = L x + c := by
  obtain ⟨φ, L, γ, c, ha, hb, hmul⟩ := exists_affineHyperplane_mem_pair_mul_eq_affine
    (LinearMap.proj (R := ZMod 2) (0 : Fin 2))
    (LinearMap.proj (R := ZMod 2) (1 : Fin 2)) 0 0 a b
  refine ⟨φ, L, γ, c, ha, hb, fun x hx => ?_⟩
  simpa only [LinearMap.proj_apply, add_zero] using hmul x hx

/-- Case 1 (`A a = A b`), Case 2 (`B a = B b`), Case 3 (`A = B` on `{a, b}`), and Case 4
(`A + B = 1` on `{a, b}`). -/
example :
    (∃ (φ L : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (γ c : ZMod 2),
      ![0, 0] ∈ affineEqSubspace φ γ ∧ ![0, 1] ∈ affineEqSubspace φ γ ∧
      ∀ x ∈ affineEqSubspace φ γ, x 0 * x 1 = L x + c) ∧
    (∃ (φ L : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (γ c : ZMod 2),
      ![0, 1] ∈ affineEqSubspace φ γ ∧ ![1, 1] ∈ affineEqSubspace φ γ ∧
      ∀ x ∈ affineEqSubspace φ γ, x 0 * x 1 = L x + c) ∧
    (∃ (φ L : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (γ c : ZMod 2),
      ![0, 0] ∈ affineEqSubspace φ γ ∧ ![1, 1] ∈ affineEqSubspace φ γ ∧
      ∀ x ∈ affineEqSubspace φ γ, x 0 * x 1 = L x + c) ∧
    (∃ (φ L : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (γ c : ZMod 2),
      ![0, 1] ∈ affineEqSubspace φ γ ∧ ![1, 0] ∈ affineEqSubspace φ γ ∧
      ∀ x ∈ affineEqSubspace φ γ, x 0 * x 1 = L x + c) :=
  ⟨pair_linearization_proj ![0, 0] ![0, 1],
   pair_linearization_proj ![0, 1] ![1, 1],
   pair_linearization_proj ![0, 0] ![1, 1],
   pair_linearization_proj ![0, 1] ![1, 0]⟩

/-- Standard 1-point quadratic restriction step (`exists_affineHyperplane_mul_eq_affine`) on `𝔽₂²`.
-/
example :
    ∃ (φ L : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (γ c : ZMod 2),
      ((⊤ ⊓ affineEqSubspace φ γ : AffineSubspace (ZMod 2) (Fin 2 → ZMod 2)) :
          Set (Fin 2 → ZMod 2)).Nonempty ∧
      1 ≤ Module.finrank (ZMod 2)
        ((⊤ : AffineSubspace (ZMod 2) (Fin 2 → ZMod 2)) ⊓ affineEqSubspace φ γ).direction ∧
      ∀ x ∈ (⊤ : AffineSubspace (ZMod 2) (Fin 2 → ZMod 2)) ⊓ affineEqSubspace φ γ,
        x 0 * x 1 = L x + c := by
  obtain ⟨φ, L, γ, c, hne, hdim, hmul⟩ := exists_affineHyperplane_mul_eq_affine
    (⊤ : AffineSubspace (ZMod 2) (Fin 2 → ZMod 2)) ⟨0, trivial⟩
    (LinearMap.proj (R := ZMod 2) (0 : Fin 2))
    (LinearMap.proj (R := ZMod 2) (1 : Fin 2)) 0 0
  rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun] at hdim
  refine ⟨φ, L, γ, c, hne, by omega, fun x hx => ?_⟩
  simpa only [LinearMap.proj_apply, add_zero] using hmul x hx

/-! ### Concrete `CausalQuadraticSystem` and bottleneck witnesses -/

/-- Concrete 2-gate causal quadratic system on `𝔽₂³` computing `x 0 * x 1 * x 2`:
gate `0` computes `x 0 * x 1`, gate `1` computes `g 0 * x 2`, and output `0` is `g 1`. -/
private def prod3System : CausalQuadraticSystem 3 1 2 where
  leftConst := ![0, 0]
  leftIn := ![![1, 0, 0], ![0, 0, 0]]
  leftGate := ![![0, 0], ![1, 0]]
  rightConst := ![0, 0]
  rightIn := ![![0, 1, 0], ![0, 0, 1]]
  rightGate := ![![0, 0], ![0, 0]]
  leftCausal := by decide
  rightCausal := by decide
  outConst := ![0]
  outIn := ![![0, 0, 0]]
  outGate := ![![0, 1]]

private theorem prod3System_eval (x : Fin 3 → ZMod 2) :
    prod3System.eval x 0 = prod3 x := by
  have hg0 : prod3System.evalGate x 0 = x 0 * x 1 := by
    rw [prod3System.evalGate_eq x 0]
    simp only [prod3System, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      one_mul, zero_add, add_zero]
  have hg1 : prod3System.evalGate x 1 = x 0 * x 1 * x 2 := by
    rw [prod3System.evalGate_eq x 1, Fin.sum_univ_two, hg0]
    simp only [prod3System, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      one_mul, zero_add, add_zero]
  rw [CausalQuadraticSystem.eval_apply, Fin.sum_univ_two, hg1]
  simp only [prod3System, prod3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
    one_mul, zero_add, add_zero]

/-- Two-point-preserving quadratic elimination (`exists_affineSubspace_mem_pair_of_mulSteps`) on
`prod3System` preserves `![0, 0, 0]` and `![1, 1, 1]` inside a `1`-dimensional affine subspace. -/
example :
    ∃ V : AffineSubspace (ZMod 2) (Fin 3 → ZMod 2),
      ![0, 0, 0] ∈ V ∧ ![1, 1, 1] ∈ V ∧
      Module.finrank (ZMod 2) V.direction = 1 ∧
      IsAffineScalarOn prod3 V := by
  obtain ⟨V, ha, hb, hdim, haff⟩ :=
    exists_affineSubspace_mem_pair_of_mulSteps prod3System (k := 1) (by norm_num) (by norm_num)
      ![0, 0, 0] ![1, 1, 1]
  have h0 := (isAffineOn_iff_forall_coord prod3System.eval V).mp haff 0
  have hfun : (fun x => prod3System.eval x 0) = prod3 := funext prod3System_eval
  exact ⟨V, ha, hb, hdim, hfun ▸ h0⟩

/-- Standard 1-point quadratic elimination (`exists_affineSubspace_of_mulSteps`) on `prod3System`.
-/
example :
    ∃ V : AffineSubspace (ZMod 2) (Fin 3 → ZMod 2),
      (V : Set (Fin 3 → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) V.direction = 1 ∧
      IsAffineOn prod3System.eval V :=
  exists_affineSubspace_of_mulSteps prod3System (by norm_num)

/-- Concrete 0-gate causal quadratic system computing
`(id, 0) : (Fin 3 → ZMod 2) → (Fin 4 → ZMod 2)`, witnessing joint satisfiability of all premises of
`le_of_isDirectionalAffineDisperser_decomp`. -/
private def idZeroSystem3 : CausalQuadraticSystem 3 4 0 where
  leftConst := Fin.elim0
  leftIn := Fin.elim0
  leftGate := Fin.elim0
  rightConst := Fin.elim0
  rightIn := Fin.elim0
  rightGate := Fin.elim0
  leftCausal := fun i => i.elim0
  rightCausal := fun i => i.elim0
  outConst := ![0, 0, 0, 0]
  outIn := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  outGate := fun _ j => j.elim0

/-- Concrete non-vacuous instantiation of `le_of_isDirectionalAffineDisperser_decomp` on `prod3`
with `m = 3`, `T = id`, `c = 0`, `g = prod3`, and `idZeroSystem3`. -/
example : 3 ≤ 3 := by
  have hT : ∀ (x : Fin 3 → ZMod 2) (j : Fin 3), idZeroSystem3.eval x j.castSucc = id x j := by
    intro x j
    fin_cases j <;>
      simp [idZeroSystem3, CausalQuadraticSystem.eval, dotProduct, Fin.sum_univ_three]
  have hc : ∀ x : Fin 3 → ZMod 2, idZeroSystem3.eval x (Fin.last 3) = 0 := fun x => by
    simp [idZeroSystem3, CausalQuadraticSystem.eval, dotProduct, Fin.sum_univ_three]
  exact le_of_isDirectionalAffineDisperser_decomp (T := id) (c := fun _ => 0) (g := prod3)
    isDirectionalAffineDisperser_prod3 (by norm_num) (by norm_num)
    (fun x => (zero_add (prod3 x)).symm) idZeroSystem3 hT hc

/-- Pigeonhole bottleneck (`le_of_isDirectionalAffineDisperser_decomp`): any decomposition
`prod3 x = c x + g (T x)` with affine `(T, c)` requires at least `3` bottleneck bits. -/
example {m : ℕ} (T : (Fin 3 → ZMod 2) → (Fin m → ZMod 2)) (c : (Fin 3 → ZMod 2) → ZMod 2)
    (g : (Fin m → ZMod 2) → ZMod 2) (hdecomp : ∀ x, prod3 x = c x + g (T x))
    (S : CausalQuadraticSystem 3 (m + 1) 0)
    (hT : ∀ x (j : Fin m), S.eval x j.castSucc = T x j)
    (hc : ∀ x, S.eval x (Fin.last m) = c x) : 3 ≤ m :=
  le_of_isDirectionalAffineDisperser_decomp isDirectionalAffineDisperser_prod3
    (by norm_num) (by norm_num) hdecomp S hT hc

/-! ### Automation API (`simp` and `scoped grind`) checks -/

example (f : (Fin 4 → ZMod 2) → ZMod 2) (h x : Fin 4 → ZMod 2) :
    directionalDerivative f 0 x = 0 ∧
    directionalDerivative f h (x + h) = directionalDerivative f h x := by
  grind

example (f : (Fin 3 → ZMod 2) → ZMod 2) (g : (Fin 3 → Bool) → Bool) :
    boolFnToZMod2 (zmod2FnToBool f) = f ∧ zmod2FnToBool (boolFnToZMod2 g) = g := by
  grind

example (n : ℕ) (lam : Fin n → ZMod 2) (i : Fin n) (hi : lam i = 1) (y : Fin (n - 1) → ZMod 2) :
    dotProduct lam (hyperplaneEmbedAffine lam i y) = 1 := by
  grind

example (φ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (γ : ZMod 2) (x : Fin 3 → ZMod 2)
    (hx : φ x = γ) : x ∈ affineEqSubspace φ γ := by
  grind

example (n : ℕ) (hn : 64 ≤ n) : kLog n ≤ 2 * Nat.log 2 n + 6 ∧ 2 * kLog n < n := by
  grind

example (n d s : ℕ) (S : CausalQuadraticSystem n d s) (x : Fin n → ZMod 2) (o : Fin d)
    (h0 : ∑ j : Fin s, S.outGate o j * S.evalGate x j = 0) :
    S.eval x o = S.outConst o + dotProduct (S.outIn o) x := by
  grind

example (f g : (Fin 3 → ZMod 2) → ZMod 2) (p q : (Fin 3 → Bool) → Bool)
    (c : ZMod 2) (h x : Fin 3 → ZMod 2) :
    directionalDerivative (fun y => f y + g y) h x =
      directionalDerivative f h x + directionalDerivative g h x ∧
    directionalDerivative (fun _ => c) h x = 0 ∧
    boolFnToZMod2 (fun y => p y ^^ q y) x = boolFnToZMod2 p x + boolFnToZMod2 q x ∧
    boolFnToZMod2 (fun y => p y && q y) x = boolFnToZMod2 p x * boolFnToZMod2 q x ∧
    boolFnToZMod2 (fun y => y 0) x = x 0 := by
  simp

example (L : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    IsAffineScalarOn (fun x => L x) ⊤ :=
  IsAffineScalarOn.linear L ⊤

end Cslib.Tests.DirectionalAffineDisperser
