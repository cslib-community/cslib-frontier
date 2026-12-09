/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Fusion.AlgebraicSubspace
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Non-vacuity witnesses and axiom guards for `AlgebraicSubspace`

Ordinary-`import` `module`-client checks covering:
1. Field-sensitive exactness of `mulPairCoverComplexity` on `X 0 ^ 2 + X 1 ^ 2`:
   cost `1` over `ZMod 2`, cost `2` over `ZMod 3` (strictly exceeding the 2-jet Hessian lower
   bound `1`), and cost `1` over `ZMod 5`.
2. Sharp finite-field `k = Fintype.card K` hyperplane breakdown witnesses over `ZMod 2`,
   `ZMod 3`, and `ZMod 5` in `DualNumber (QuadraticAlgebra K a b)`.
3. Infinite-field hyperplane completeness witness over `ℚ` on `X 0 * X 1`.
4. Quotient-ideal transport witness for `mulPairCoverComplexity_quotient_le`.
5. Non-vacuous Barrier 2 witness on `det₂ = X 0 * X 3 - X 1 * X 2` over `ZMod 5` with an
   explicit root in `(ZMod 5ˣ)⁴`, certifying `pointEvalAddCoverComplexity = 1`.
6. `#guard_msgs` axiom guards verifying standard Lean axioms on every public headline theorem.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Fusion.AlgebraicSubspace

open Cslib.Circuits Cslib.Circuits.Fusion MvPolynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### Helper: `sourceSpan` in 2 variables and `X 0 ^ 2 + X 1 ^ 2 ∉ sourceSpan` -/

private theorem mem_sourceSpan_fin2_iff {K : Type} [CommRing K]
    (p : MvPolynomial (Fin 2) K) :
    p ∈ sourceSpan K (X : Fin 2 → MvPolynomial (Fin 2) K) ↔
      ∃ a0 a1 a2 : K, p = C a0 + C a1 * X 0 + C a2 * X 1 := by
  constructor
  · intro hp
    refine Submodule.span_induction (p := fun q _ =>
        ∃ a0 a1 a2 : K, q = C a0 + C a1 * X 0 + C a2 * X 1) ?_ ?_ ?_ ?_ hp
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
      · exact ⟨1, 0, 0, by simp only [map_one, map_zero, zero_mul, add_zero]⟩
      · fin_cases i
        · exact ⟨0, 1, 0, by
            simp only [Fin.zero_eta, map_zero, map_one, one_mul, zero_add, zero_mul, add_zero]⟩
        · exact ⟨0, 0, 1, by
            simp only [Fin.mk_one, map_zero, map_one, one_mul, zero_add, zero_mul, add_zero]⟩
    · exact ⟨0, 0, 0, by simp only [map_zero, zero_mul, add_zero]⟩
    · rintro x y _ _ ⟨a0, a1, a2, rfl⟩ ⟨b0, b1, b2, rfl⟩
      refine ⟨a0 + b0, a1 + b1, a2 + b2, ?_⟩
      simp only [map_add]
      ring
    · rintro c x _ ⟨a0, a1, a2, rfl⟩
      refine ⟨c * a0, c * a1, c * a2, ?_⟩
      rw [MvPolynomial.smul_eq_C_mul]
      simp only [map_mul]
      ring
  · rintro ⟨a0, a1, a2, rfl⟩
    have h1 : (1 : MvPolynomial (Fin 2) K) ∈ sourceSpan K X :=
      Submodule.subset_span (Set.mem_insert 1 _)
    have hx0 : (X 0 : MvPolynomial (Fin 2) K) ∈ sourceSpan K X :=
      Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨0, rfl⟩)
    have hx1 : (X 1 : MvPolynomial (Fin 2) K) ∈ sourceSpan K X :=
      Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨1, rfl⟩)
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · rw [← mul_one (C a0), ← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ a0 h1
    · rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ a1 hx0
    · rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ a2 hx1

private theorem sumSq_notMem_sourceSpan (K : Type) [CommRing K] [Nontrivial K] :
    (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) K) ∉
      sourceSpan K (X : Fin 2 → MvPolynomial (Fin 2) K) := by
  intro hmem
  obtain ⟨a0, a1, a2, heq⟩ := (mem_sourceSpan_fin2_iff _).mp hmem
  have hpoly := congrArg
    (MvPolynomial.aeval (![Polynomial.X, 0] : Fin 2 → Polynomial K)) heq
  simp only [map_add, map_pow, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0), add_zero,
    mul_zero, Polynomial.algebraMap_eq] at hpoly
  have hc2 := congrArg (fun p : Polynomial K => p.coeff 2) hpoly
  simp only [Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X, (by decide : 2 ≠ 0), (by decide : 2 ≠ 1), add_zero] at hc2
  exact one_ne_zero hc2

private theorem one_le_mulPairCoverComplexity_sumSq (K : Type) [CommRing K] [Nontrivial K] :
    1 ≤ mulPairCoverComplexity K (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) K) X := by
  refine le_mulPairCoverComplexity_iff.mpr fun c => ?_
  let w : SubspaceWitness K (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) K) X :=
    { subspace := sourceSpan K X
      one_mem := Submodule.subset_span (Set.mem_insert 1 _)
      source_mem := fun i => Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨i, rfl⟩)
      target_not_mem := sumSq_notMem_sourceSpan K }
  obtain ⟨p, hp, -⟩ := c.covers w
  exact_mod_cast List.length_pos_of_mem hp

/-! ### Field-sensitive exactness on `X 0 ^ 2 + X 1 ^ 2` -/

/-- Over `ZMod 2`, `X 0 ^ 2 + X 1 ^ 2 = (X 0 + X 1) * (X 0 + X 1)` has exact cost `1`. -/
theorem mulPairCoverComplexity_sumSq_zmod2 :
    mulPairCoverComplexity (ZMod 2) (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) X = 1 := by
  refine le_antisymm ?_ (one_le_mulPairCoverComplexity_sumSq (ZMod 2))
  let c : MulPairCover (ZMod 2) (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) X :=
    { pairs := [(X 0 + X 1, X 0 + X 1)]
      covers := fun w => by
        have hmem : X 0 + X 1 ∈ w.subspace := w.subspace.add_mem (w.source_mem 0) (w.source_mem 1)
        refine ⟨(X 0 + X 1, X 0 + X 1), List.mem_cons_self, hmem, hmem, ?_⟩
        have heq : (X 0 + X 1) * (X 0 + X 1) =
            (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) := by
          have h2z : (2 : ZMod 2) = 0 := by decide
          have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
            rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 2) (ZMod 2)) 2,
              h2z, map_zero]
          calc ((X (0 : Fin 2) + X 1) * (X 0 + X 1) : MvPolynomial (Fin 2) (ZMod 2))
              = X 0 ^ 2 + 2 * (X 0 * X 1) + X 1 ^ 2 := by ring
            _ = X 0 ^ 2 + 0 * (X 0 * X 1) + X 1 ^ 2 := by rw [h2]
            _ = X 0 ^ 2 + X 1 ^ 2 := by ring
        rw [heq]
        exact w.target_not_mem }
  exact mulPairCoverComplexity_le c

/-- Over `ZMod 5`, `X 0 ^ 2 + X 1 ^ 2 = (X 0 + 2 X 1) * (X 0 + 3 X 1)` has exact cost `1`. -/
theorem mulPairCoverComplexity_sumSq_zmod5 :
    mulPairCoverComplexity (ZMod 5) (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 5)) X = 1 := by
  refine le_antisymm ?_ (one_le_mulPairCoverComplexity_sumSq (ZMod 5))
  let u : MvPolynomial (Fin 2) (ZMod 5) := X 0 + (2 : ZMod 5) • X 1
  let v : MvPolynomial (Fin 2) (ZMod 5) := X 0 + (3 : ZMod 5) • X 1
  let c : MulPairCover (ZMod 5) (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 5)) X :=
    { pairs := [(u, v)]
      covers := fun w => by
        have hu : u ∈ w.subspace :=
          w.subspace.add_mem (w.source_mem 0) (w.subspace.smul_mem 2 (w.source_mem 1))
        have hv : v ∈ w.subspace :=
          w.subspace.add_mem (w.source_mem 0) (w.subspace.smul_mem 3 (w.source_mem 1))
        refine ⟨(u, v), List.mem_cons_self, hu, hv, ?_⟩
        have heq : u * v = (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 5)) := by
          dsimp only [u, v]
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
          have h5 : (C (2 : ZMod 5) + C (3 : ZMod 5) : MvPolynomial (Fin 2) (ZMod 5)) = 0 := by
            rw [← map_add]
            have : (2 : ZMod 5) + 3 = 0 := by decide
            rw [this, map_zero]
          have h6 : (C (2 : ZMod 5) * C (3 : ZMod 5) : MvPolynomial (Fin 2) (ZMod 5)) = 1 := by
            rw [← map_mul]
            have : (2 : ZMod 5) * 3 = 1 := by decide
            rw [this, map_one]
          calc ((X (0 : Fin 2) + C 2 * X 1) * (X 0 + C 3 * X 1) :
                MvPolynomial (Fin 2) (ZMod 5))
              = X 0 ^ 2 + (C 2 + C 3) * (X 0 * X 1) + (C 2 * C 3) * X 1 ^ 2 := by ring
            _ = X 0 ^ 2 + 0 * (X 0 * X 1) + 1 * X 1 ^ 2 := by rw [h5, h6]
            _ = X 0 ^ 2 + X 1 ^ 2 := by ring
        rw [heq]
        exact w.target_not_mem }
  exact mulPairCoverComplexity_le c

/-- Over `ZMod 3`, `X 0 ^ 2 + X 1 ^ 2` has exact `mulPairCoverComplexity = 2` (strictly exceeding
the 2-jet Hessian lower bound `⌈2 / 2⌉ = 1`). -/
theorem mulPairCoverComplexity_sumSq_zmod3 :
    mulPairCoverComplexity (ZMod 3) (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 3)) X = 2 := by
  refine le_antisymm ?_ ?_
  · let c : MulPairCover (ZMod 3) (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 3)) X :=
      { pairs := [(X 0, X 0), (X 1, X 1)]
        covers := fun w => by
          by_contra hno
          push Not at hno
          have h0 : X 0 * X 0 ∈ w.subspace :=
            hno (X 0, X 0) List.mem_cons_self (w.source_mem 0) (w.source_mem 0)
          have h1 : X 1 * X 1 ∈ w.subspace :=
            hno (X 1, X 1) (List.mem_cons_of_mem _ List.mem_cons_self)
              (w.source_mem 1) (w.source_mem 1)
          have hsum : X 0 ^ 2 + X 1 ^ 2 ∈ w.subspace := by
            simpa only [sq] using w.subspace.add_mem h0 h1
          exact w.target_not_mem hsum }
    exact mulPairCoverComplexity_le c
  · refine le_mulPairCoverComplexity_iff.mpr fun c => ?_
    rcases hpairs : c.pairs with _ | ⟨⟨p, q⟩, rest⟩
    · have hmem := mem_fusionClosure_of_mulPairCover c
      rw [hpairs, List.length_nil, fusionClosure_zero] at hmem
      exact absurd hmem (sumSq_notMem_sourceSpan (ZMod 3))
    · rcases rest with _ | ⟨_, _⟩
      · exfalso
        have hmem := mem_fusionClosure_of_mulPairCover c
        rw [hpairs, List.length_singleton, fusionClosure_succ, fusionClosure_zero] at hmem
        rcases Submodule.mem_sup.mp hmem with ⟨r, hr, s, hs, hsum⟩
        by_cases hpq : p ∈ sourceSpan (ZMod 3) X ∧ q ∈ sourceSpan (ZMod 3) X
        · have hs_le : Submodule.span (ZMod 3)
              {x | ∃ pair ∈ [(p, q)], pair.fst ∈ sourceSpan (ZMod 3) X ∧
                pair.snd ∈ sourceSpan (ZMod 3) X ∧ x = pair.fst * pair.snd} ≤
              Submodule.span (ZMod 3) {p * q} := by
            refine Submodule.span_le.mpr ?_
            rintro x ⟨pair, hpair, -, -, rfl⟩
            rw [List.mem_singleton] at hpair
            subst hpair
            exact Submodule.subset_span (Set.mem_singleton _)
          obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp (hs_le hs)
          obtain ⟨a0, a1, a2, rfl⟩ := (mem_sourceSpan_fin2_iff p).mp hpq.left
          obtain ⟨b0, b1, b2, rfl⟩ := (mem_sourceSpan_fin2_iff q).mp hpq.right
          obtain ⟨r0, r1, r2, rfl⟩ := (mem_sourceSpan_fin2_iff r).mp hr
          have heval (x y : ZMod 3) :
              (r0 + r1 * x + r2 * y) + d * ((a0 + a1 * x + a2 * y) * (b0 + b1 * x + b2 * y)) =
                x ^ 2 + y ^ 2 := by
            have h := congrArg (MvPolynomial.eval (![x, y] : Fin 2 → ZMod 3)) hsum
            simpa only [MvPolynomial.smul_eq_C_mul, map_add, map_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_pow] using h
          have h00 := heval 0 0
          have h10 := heval 1 0
          have hm10 := heval (-1) 0
          have h01 := heval 0 1
          have h0m1 := heval 0 (-1)
          have h11 := heval 1 1
          have h1m1 := heval 1 (-1)
          have hm11 := heval (-1) 1
          have hm1m1 := heval (-1) (-1)
          have h22 : (2 : ZMod 3) * 2 = 1 := by decide
          have h4 : (4 : ZMod 3) = 1 := by decide
          have hc20 : d * a1 * b1 = 1 := by
            have hlin : (2 : ZMod 3) * (d * a1 * b1) = 2 := by
              linear_combination h10 + hm10 - 2 * h00
            have hmul := congrArg ((2 : ZMod 3) * ·) hlin
            rw [← mul_assoc, h22, one_mul] at hmul
            exact hmul
          have hc02 : d * a2 * b2 = 1 := by
            have hlin : (2 : ZMod 3) * (d * a2 * b2) = 2 := by
              linear_combination h01 + h0m1 - 2 * h00
            have hmul := congrArg ((2 : ZMod 3) * ·) hlin
            rw [← mul_assoc, h22, one_mul] at hmul
            exact hmul
          have hc11 : d * (a1 * b2 + a2 * b1) = 0 := by
            have hlin : (4 : ZMod 3) * (d * (a1 * b2 + a2 * b1)) = 0 := by
              linear_combination h11 + hm1m1 - h1m1 - hm11
            rwa [h4, one_mul] at hlin
          have hsq : (d * a1 * b2) * (d * a1 * b2) = -1 := by
            calc (d * a1 * b2) * (d * a1 * b2)
                = d * a1 * b2 * (d * (a1 * b2 + a2 * b1)) -
                    (d * a1 * b1) * (d * a2 * b2) := by ring
              _ = d * a1 * b2 * 0 - 1 * 1 := by rw [hc11, hc20, hc02]
              _ = -1 := by ring
          have hno_sq : ∀ t : ZMod 3, t * t ≠ -1 := by decide
          exact hno_sq (d * a1 * b2) hsq
        · have hs0 : s = 0 := by
            have hle : Submodule.span (ZMod 3)
                {x | ∃ pair ∈ [(p, q)], pair.fst ∈ sourceSpan (ZMod 3) X ∧
                  pair.snd ∈ sourceSpan (ZMod 3) X ∧ x = pair.fst * pair.snd} ≤ ⊥ := by
              refine Submodule.span_le.mpr ?_
              rintro x ⟨pair, hpair, h1, h2, -⟩
              rw [List.mem_singleton] at hpair
              subst hpair
              exact absurd ⟨h1, h2⟩ hpq
            exact (Submodule.mem_bot (ZMod 3)).mp (hle hs)
          rw [hs0, add_zero] at hsum
          exact sumSq_notMem_sourceSpan (ZMod 3) (hsum ▸ hr)
      · exact_mod_cast (by simp only [List.length_cons]; omega : 2 ≤ _)

/-- Over `ZMod 3`, the 2-jet Hessian lower bound `⌈rank / 2⌉` on `X 0 ^ 2 + X 1 ^ 2` is at most
`1`, strictly weaker than the exact `mulPairCoverComplexity = 2`. -/
theorem hessian_strictly_lt_mulPairCoverComplexity_sumSq_zmod3 :
    (((MvPolynomial.hessian (0 : Fin 2 → ZMod 3)
      (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 3))).rank ⌈/⌉ 2 : ℕ) : ℕ∞) <
      mulPairCoverComplexity (ZMod 3) (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 3)) X := by
  rw [mulPairCoverComplexity_sumSq_zmod3]
  have hle : (MvPolynomial.hessian (0 : Fin 2 → ZMod 3)
      (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 3))).rank ≤ 2 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_width
      (MvPolynomial.hessian (0 : Fin 2 → ZMod 3)
        (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 3)))
  have hceil : (MvPolynomial.hessian (0 : Fin 2 → ZMod 3)
      (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 3))).rank ⌈/⌉ 2 ≤ 1 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < 2)).mpr (by simpa only [mul_one] using hle)
  exact_mod_cast (by omega : _ < 2)

/-! ### Sharp `k = |K|` hyperplane dichotomy witnesses over `ZMod 2`, `ZMod 3`, `ZMod 5` -/

/-- `ZMod 2` sharp breakdown witness at `k = 2` (`ω² = 1 + ω`). -/
theorem dualQuad_zmod2_witness :
    let E := QuadraticAlgebra (ZMod 2) 1 1
    let target : DualNumber E := DualNumber.eps
    let sources : Fin 1 → DualNumber E := fun _ => TrivSqZeroExt.inl QuadraticAlgebra.omega
    mulPairCoverComplexity (ZMod 2) target sources = ⊤ ∧
      hyperplanePairCoverComplexity (ZMod 2) target sources = 2 := by
  have hirred : ∀ x : ZMod 2, x * x ≠ 1 + 1 * x := by decide
  obtain ⟨h1, h2, -⟩ := exists_hyperplanePairCover_of_uncomputable_dualQuad (K := ZMod 2) hirred
  exact ⟨h1, by simpa only [ZMod.card, Nat.cast_ofNat] using h2⟩

/-- `ZMod 3` sharp breakdown witness at `k = 3` (`ω² = 2`). -/
theorem dualQuad_zmod3_witness :
    let E := QuadraticAlgebra (ZMod 3) 2 0
    let target : DualNumber E := DualNumber.eps
    let sources : Fin 1 → DualNumber E := fun _ => TrivSqZeroExt.inl QuadraticAlgebra.omega
    mulPairCoverComplexity (ZMod 3) target sources = ⊤ ∧
      hyperplanePairCoverComplexity (ZMod 3) target sources = 3 := by
  have hirred : ∀ x : ZMod 3, x * x ≠ 2 + 0 * x := by decide
  obtain ⟨h1, h2, -⟩ := exists_hyperplanePairCover_of_uncomputable_dualQuad (K := ZMod 3) hirred
  exact ⟨h1, by simpa only [ZMod.card, Nat.cast_ofNat] using h2⟩

/-- `ZMod 5` sharp breakdown witness at `k = 5` (`ω² = 2`). -/
theorem dualQuad_zmod5_witness :
    let E := QuadraticAlgebra (ZMod 5) 2 0
    let target : DualNumber E := DualNumber.eps
    let sources : Fin 1 → DualNumber E := fun _ => TrivSqZeroExt.inl QuadraticAlgebra.omega
    mulPairCoverComplexity (ZMod 5) target sources = ⊤ ∧
      hyperplanePairCoverComplexity (ZMod 5) target sources = 5 := by
  have hirred : ∀ x : ZMod 5, x * x ≠ 2 + 0 * x := by decide
  obtain ⟨h1, h2, -⟩ := exists_hyperplanePairCover_of_uncomputable_dualQuad (K := ZMod 5) hirred
  exact ⟨h1, by simpa only [ZMod.card, Nat.cast_ofNat] using h2⟩

/-! ### Infinite-field completeness witness over `ℚ` -/

theorem hyperplanePairCoverComplexity_mul_rat :
    hyperplanePairCoverComplexity ℚ (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) X = 1 := by
  rw [hyperplanePairCoverComplexity_eq_mulPairCoverComplexity_of_infinite]
  refine le_antisymm ?_ ?_
  · let c : MulPairCover ℚ (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) X :=
      { pairs := [(X 0, X 1)]
        covers := fun w => ⟨(X 0, X 1), List.mem_cons_self, w.source_mem 0, w.source_mem 1,
          w.target_not_mem⟩ }
    exact mulPairCoverComplexity_le c
  · refine le_mulPairCoverComplexity_iff.mpr fun c => ?_
    let w : SubspaceWitness ℚ (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) X :=
      { subspace := sourceSpan ℚ X
        one_mem := Submodule.subset_span (Set.mem_insert 1 _)
        source_mem := fun i => Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨i, rfl⟩)
        target_not_mem := fun hmem => by
          obtain ⟨a0, a1, a2, heq⟩ := (mem_sourceSpan_fin2_iff _).mp hmem
          have h00 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ℚ)) heq
          have h10 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) heq
          have h01 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℚ)) heq
          have h11 := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ℚ)) heq
          simp only [map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10 h01 h11
          linarith }
    obtain ⟨p, hp, -⟩ := c.covers w
    exact_mod_cast List.length_pos_of_mem hp

/-! ### Quotient-ideal transport witness -/

theorem quotient_transport_sumSq_zmod3 :
    let f : MvPolynomial (Fin 2) (ZMod 3) := X 0 ^ 2 + X 1 ^ 2
    let I : Ideal (MvPolynomial (Fin 2) (ZMod 3)) := Ideal.span {f}
    mulPairCoverComplexity (ZMod 3) (Ideal.Quotient.mkₐ (ZMod 3) I f)
      (Ideal.Quotient.mkₐ (ZMod 3) I ∘ X) = 0 := by
  intro f I
  refine le_antisymm ?_ bot_le
  let c : MulPairCover (ZMod 3) (Ideal.Quotient.mkₐ (ZMod 3) I f)
      (Ideal.Quotient.mkₐ (ZMod 3) I ∘ X) :=
    { pairs := []
      covers := fun w => by
        exfalso
        have hzero : Ideal.Quotient.mkₐ (ZMod 3) I f = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton f))
        let S := w.subspace
        have hmem : (0 : MvPolynomial (Fin 2) (ZMod 3) ⧸ I) ∈ S := S.zero_mem
        rw [← hzero] at hmem
        exact w.target_not_mem hmem }
  exact mulPairCoverComplexity_le c

/-! ### Barrier 2 non-vacuity witness on `det₂` over `ZMod 5` -/

/-- `det₂ = X 0 * X 3 - X 1 * X 2` over `ZMod 5` has the explicit nonzero root `(1, 1, 1, 1)`
and collapses to `pointEvalAddCoverComplexity = 1`. -/
theorem pointEvalAddCoverComplexity_det2_zmod5 :
    pointEvalAddCoverComplexity
      (X 0 * X 3 - X 1 * X 2 : MvPolynomial (Fin 4) (ZMod 5)) = 1 := by
  refine pointEvalAdditiveCover_eq_one_of_exists_root (K := ZMod 5)
    ⟨fun _ => (1 : ZMod 5), ?_⟩
  simp only [map_sub, map_mul, MvPolynomial.eval_X, mul_one, sub_self]

/-! ### Axiom guards for every public headline theorem -/

/--
info: 'Cslib.Circuits.Fusion.mulPairCoverComplexity_eq_fusionCoverComplexity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mulPairCoverComplexity_eq_fusionCoverComplexity

/--
info: 'Cslib.Circuits.Fusion.fusionClosure_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fusionClosure_stable

/--
info: 'Cslib.Circuits.Fusion.mem_fusionClosure_of_mulPairCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_fusionClosure_of_mulPairCover

/--
info: 'Cslib.Circuits.Fusion.exists_mulPairCover_of_mem_fusionClosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_mulPairCover_of_mem_fusionClosure

/--
info: 'Cslib.Circuits.Fusion.exists_circuit_nonscalarMulCost_le_of_mulPairCover'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_circuit_nonscalarMulCost_le_of_mulPairCover

/--
info: 'Cslib.Circuits.Fusion.exists_mulPairCover_of_circuit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_mulPairCover_of_circuit

/--
info: 'Cslib.Circuits.Fusion.mulPairCoverComplexity_eq_nonscalarMulComplexity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mulPairCoverComplexity_eq_nonscalarMulComplexity

/--
info: 'Cslib.Circuits.Fusion.mulPairCoverComplexity_map_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mulPairCoverComplexity_map_le

/--
info: 'Cslib.Circuits.Fusion.mulPairCoverComplexity_quotient_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mulPairCoverComplexity_quotient_le

/--
info: 'Cslib.Circuits.Fusion.hessian_rank_ceilDiv_two_le_mulPairCoverComplexity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hessian_rank_ceilDiv_two_le_mulPairCoverComplexity

/--
info: 'Cslib.Circuits.Fusion.mem_fusionClosure_of_hyperplanePairCover_of_lt_card'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_fusionClosure_of_hyperplanePairCover_of_lt_card

/--
info: 'Cslib.Circuits.Fusion.min_hyperplanePairCoverComplexity_eq_min' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms min_hyperplanePairCoverComplexity_eq_min

/--
info: 'Cslib.Circuits.Fusion.hyperplanePairCoverComplexity_eq_mulPairCoverComplexity_of_infinite'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hyperplanePairCoverComplexity_eq_mulPairCoverComplexity_of_infinite

/--
info: 'Cslib.Circuits.Fusion.exists_hyperplanePairCover_of_uncomputable_dualQuad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_hyperplanePairCover_of_uncomputable_dualQuad

/-- info: 'Cslib.Circuits.Fusion.ideal_mulAtom_preserves' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ideal_mulAtom_preserves

/--
info: 'Cslib.Circuits.Fusion.pointEvalAdditiveCover_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointEvalAdditiveCover_le_one

/--
info: 'Cslib.Circuits.Fusion.pointEvalAdditiveCover_eq_one_of_exists_root' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointEvalAdditiveCover_eq_one_of_exists_root

end CslibFrontierTests.Computability.Circuit.Fusion.AlgebraicSubspace
