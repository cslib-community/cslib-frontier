/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryIrreducible
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.NormalBasis
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.Ring

/-!
# Self-dual normal bases of binary finite fields and the Lempel-Weinberger theorem

Develops self-dual bases and self-dual normal bases of finite binary extension fields `F / 𝔽₂`
(`Algebra (ZMod 2) F`), proving:

1. **Self-dual basis and self-dual normal basis API**: `Cslib.IsSelfDualBasis`,
   `Cslib.IsSelfDualNormalElem`, coordinate extraction by trace
   (`Cslib.IsSelfDualBasis.repr_eq_trace`), trace inner product as coordinate dot product
   (`Cslib.IsSelfDualBasis.trace_mul_eq_dotProduct`), automatic bridge to
   `Cslib.FieldTheory.OreStickelberger.IsNormalBasisElem`, and explicit Frobenius cyclic shift on
   coordinates (`Cslib.IsSelfDualNormalElem.repr_sq`,
   `Cslib.IsSelfDualNormalElem.repr_pow_two_pow`).
2. **Lempel-Weinberger characterization theorem** ([LempelWeinberger1988]): a finite binary field
   `F` admits a self-dual normal basis over `ZMod 2` if and only if
   `¬ 4 ∣ Module.finrank (ZMod 2) F` (`Cslib.exists_isSelfDualNormalElem_iff`).
   - For odd `k = Module.finrank (ZMod 2) F`, the cyclic-convolution squaring argument constructs a
     symmetric square root of the inverse Gram vector of any normal basis generator.
   - For `k = 2 * m` with `Odd m`, multiplying a self-dual normal generator of `𝔽₄` with one of
     `𝔽_{2^m}` yields a self-dual normal generator of `𝔽_{2^k}` via the Chinese remainder theorem.
   - For `4 ∣ k`, a degree-4 Frobenius sub-sum yields a direct algebraic contradiction.

For explicit closed-form self-dual normal bases on `Cslib.TrinomialField t` (every `t : ℕ`), see
`CslibFrontier.Foundations.FieldTheory.Finite.TrinomialSelfDualBasis`.

## Main definitions

* `Cslib.IsSelfDualBasis`: predicate that a `ZMod 2`-basis satisfies `Tr(b i * b j) = δ_{ij}`.
* `Cslib.IsSelfDualNormalElem`: predicate that the Frobenius orbit `{β ^ (2 ^ i)}` is self-dual.
* `Cslib.IsSelfDualNormalElem.basis`: the `Module.Basis` formed by the Frobenius orbit of `β`.

## Main results

* `Cslib.trace_sq`, `Cslib.trace_pow_two_pow`: Frobenius invariance of `Algebra.trace (ZMod 2) F`.
* `Cslib.IsSelfDualBasis.repr_eq_trace`, `Cslib.IsSelfDualBasis.trace_mul_eq_dotProduct`:
  self-dual coordinate extraction and trace-inner-product identity.
* `Cslib.IsSelfDualNormalElem.isNormalBasisElem`, `Cslib.IsSelfDualNormalElem.isSelfDualBasis`,
  `Cslib.IsSelfDualNormalElem.trace_gen`, `Cslib.IsSelfDualNormalElem.sum_orbit_eq_one`,
  `Cslib.IsSelfDualNormalElem.trace_eq_sum_repr`, `Cslib.IsSelfDualNormalElem.basis_sq`,
  `Cslib.IsSelfDualNormalElem.repr_sq`, `Cslib.IsSelfDualNormalElem.repr_pow_two_pow`:
  structural, trace, and Frobenius-shift laws for self-dual normal bases.
* `Cslib.exists_traceDual_of_isNormalBasisElem`: every normal basis generator admits a trace-dual
  element `y` with `Tr(y * α ^ (2 ^ i)) = δ_{i, 0}`.
* `Cslib.algebraMap_trace_mul_of_coprime_periods`: trace factorization for `ω * γ` with
  `ω ^ 4 = ω` and `γ ^ (2 ^ m) = γ` (`Odd m`).
* `Cslib.isSelfDualNormalElem_mul_of_coprime_periods`: product construction of a self-dual normal
  generator in `𝔽_{2^(2*m)}` from `𝔽₄` and `𝔽_{2^m}` (`Odd m`).
* `Cslib.charTwo_deg4_trace_mul_sq`: characteristic-`2` degree-`4` Frobenius-trace identity.
* `Cslib.exists_isSelfDualNormalElem_of_odd`, `Cslib.exists_isSelfDualNormalElem_of_two_mul_odd`,
  `Cslib.not_exists_isSelfDualNormalElem_of_four_dvd`, `Cslib.exists_isSelfDualNormalElem_iff`:
  full Lempel-Weinberger characterization (`∃ β, IsSelfDualNormalElem F β ↔ ¬ 4 ∣ finrank`).

## References

* [A. Lempel, M. J. Weinberger,
  *Self-Complementary Normal Bases in Finite Fields*][LempelWeinberger1988]
* [R. Lidl, H. Niederreiter, *Finite Fields*, Section 2.3][LidlNiederreiter1997]
* [Z. Ji, A. Natarajan, T. Vidick, J. Wright, H. Yuen, *MIP* = RE*][JNVWY2020]
* The odd-degree cyclic-convolution squaring proof architecture follows the mathematical outline
  in `planning/self-dual-basis.md` by Thomas Vidick in `vidick/MIPRE-formalization`
  (https://github.com/vidick/MIPRE-formalization, Apache-2.0,
  commit `5926bdff5db621f44682a101007ef2fe3ae8d970`; used strictly as a mathematical reference).
* Reuses `Cslib.TrinomialField` authored by Renfei Zhou in
  `CslibFrontier/Foundations/FieldTheory/Finite/Trinomial.lean`
  (https://github.com/cslib-community/cslib-frontier, Apache-2.0,
  commit `5b42e6c0d7f1867f7bfc181de95160298dd7cf8b`).
-/

public section

namespace Cslib

open scoped BigOperators

/-! ### 1. Basic Frobenius and trace helpers over `ZMod 2` -/

section BinaryFieldHelpers

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

private theorem charP_two : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-- In any field of characteristic `2`, iterated Frobenius distributes over finite sums. -/
theorem sum_pow_two_pow {ι : Type*} (s : Finset ι) (f : ι → F) (r : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ r) = ∑ i ∈ s, (f i) ^ (2 ^ r) := by
  classical
  have : CharP F 2 := charP_two
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

private theorem smul_pow_two_pow (c : ZMod 2) (x : F) (r : ℕ) :
    (c • x) ^ (2 ^ r) = c • x ^ (2 ^ r) := by
  rw [Algebra.smul_def, mul_pow, ← map_pow, Algebra.smul_def]
  congr 2
  have hc : ∀ b : ZMod 2, b ^ 2 = b := by decide
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, hc]

/-- Every element of a finite binary field satisfies `x ^ (2 ^ finrank) = x`. -/
theorem pow_two_pow_finrank [Finite F] (x : F) :
    x ^ (2 ^ Module.finrank (ZMod 2) F) = x := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
  rw [← hcard]
  exact FiniteField.pow_card x

/-- Iterated Frobenius exponents in a finite binary field reduce modulo `finrank (ZMod 2) F`. -/
theorem pow_two_pow_mod [Finite F] (x : F) (m : ℕ) :
    x ^ (2 ^ m) = x ^ (2 ^ (m % Module.finrank (ZMod 2) F)) := by
  set k := Module.finrank (ZMod 2) F
  have hmul : ∀ q : ℕ, x ^ (2 ^ (k * q)) = x := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih]
      exact pow_two_pow_finrank x
  conv_lhs => rw [← Nat.div_add_mod m k]
  rw [pow_add, pow_mul, hmul (m / k)]

/-- Frobenius squaring preserves the `ZMod 2`-trace on any finite binary field. -/
theorem trace_sq [Finite F] (x : F) :
    Algebra.trace (ZMod 2) F (x ^ 2) = Algebra.trace (ZMod 2) F x := by
  apply (algebraMap (ZMod 2) F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow,
    Nat.card_zmod]
  set k := Module.finrank (ZMod 2) F
  have hstep : ∀ i : ℕ, (x ^ 2) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) := fun i => by
    rw [← pow_mul, pow_succ']
  simp_rw [hstep]
  have h1 := Finset.sum_range_succ (fun i => x ^ (2 ^ i)) k
  have h2 := Finset.sum_range_succ' (fun i => x ^ (2 ^ i)) k
  rw [pow_two_pow_finrank x] at h1
  rw [pow_zero, pow_one] at h2
  exact add_right_cancel (h2.symm.trans h1)

/-- Iterated Frobenius preserves the `ZMod 2`-trace on any finite binary field. -/
theorem trace_pow_two_pow [Finite F] (x : F) (r : ℕ) :
    Algebra.trace (ZMod 2) F (x ^ (2 ^ r)) = Algebra.trace (ZMod 2) F x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, trace_sq, ih]

end BinaryFieldHelpers

/-! ### 2. Self-dual bases and self-dual normal bases over `ZMod 2` -/

/-- A `ZMod 2`-basis `b` of a binary field `F` is *self-dual* (or *trace-orthogonal*) if
`Tr_{F/𝔽₂}(b i * b j) = δ_{ij}` for all indices `i, j`. -/
@[expose] def IsSelfDualBasis {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ι : Type*} [DecidableEq ι] (b : Module.Basis ι (ZMod 2) F) : Prop :=
  ∀ i j : ι, Algebra.trace (ZMod 2) F (b i * b j) = if i = j then 1 else 0

namespace IsSelfDualBasis

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ι : Type*} [DecidableEq ι]
  {b : Module.Basis ι (ZMod 2) F}

/-- In a self-dual basis, the `i`-th coordinate of `x` is `Tr_{F/𝔽₂}(x * b i)`. -/
theorem repr_eq_trace [Finite ι] (hb : IsSelfDualBasis b) (x : F) (i : ι) :
    b.repr x i = Algebra.trace (ZMod 2) F (x * b i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  conv_rhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single i]
  · simp [hb i i]
  · intro j _ hj
    rw [smul_mul_assoc, map_smul, hb j i, ite_eq_right hj, smul_zero]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- Every element expands in a self-dual basis with trace coefficients `Tr(x * b i)`. -/
theorem eq_sum_trace_smul [Fintype ι] (hb : IsSelfDualBasis b) (x : F) :
    x = ∑ i : ι, Algebra.trace (ZMod 2) F (x * b i) • b i := by
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb.repr_eq_trace]

/-- Trace inner product equals coordinate dot product in any self-dual basis. -/
theorem trace_mul_eq_dotProduct [Fintype ι] (hb : IsSelfDualBasis b) (x y : F) :
    Algebra.trace (ZMod 2) F (x * y) = ∑ i : ι, b.repr x i * b.repr y i := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (b i) y, ← hb.repr_eq_trace y i]

end IsSelfDualBasis

/-- An element `β : F` generates a *self-dual normal basis* of `F / 𝔽₂` if its Frobenius orbit
`{β ^ (2 ^ i) | i < finrank (ZMod 2) F}` satisfies `Tr(β^(2^i) * β^(2^j)) = δ_{ij}`. -/
@[expose] def IsSelfDualNormalElem (F : Type*) [Field F] [Algebra (ZMod 2) F] (β : F) : Prop :=
  ∀ i j : Fin (Module.finrank (ZMod 2) F),
    Algebra.trace (ZMod 2) F (β ^ (2 ^ i.val) * β ^ (2 ^ j.val)) = if i = j then 1 else 0

/-- Because Frobenius preserves `Algebra.trace (ZMod 2) F`, checking self-dual normality reduces to
inner products against the generator `β` itself. -/
theorem isSelfDualNormalElem_iff_zero {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (β : F) :
    IsSelfDualNormalElem F β ↔
      ∀ j : Fin (Module.finrank (ZMod 2) F),
        Algebra.trace (ZMod 2) F (β * β ^ (2 ^ j.val)) = if j.val = 0 then 1 else 0 := by
  set k := Module.finrank (ZMod 2) F
  have hk : 0 < k := Module.finrank_pos
  constructor
  · intro hβ j
    have h := hβ ⟨0, hk⟩ j
    simp only [pow_zero, pow_one, Fin.ext_iff] at h
    rw [h]
    by_cases hj : j.val = 0
    · simp [hj]
    · simp [hj, Ne.symm hj]
  · intro h0 i j
    let d : Fin k := ⟨(j.val + k - i.val) % k, Nat.mod_lt _ hk⟩
    have hshift : β ^ (2 ^ i.val) * β ^ (2 ^ j.val) = (β * β ^ (2 ^ d.val)) ^ (2 ^ i.val) := by
      rw [mul_pow, ← pow_mul β (2 ^ d.val), ← pow_add 2 d.val i.val,
        pow_two_pow_mod (x := β) (d.val + i.val)]
      congr 3
      dsimp only [d]
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega : i.val ≤ j.val + k),
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [hshift, trace_pow_two_pow, h0 d]
    have hd0 : d.val = 0 ↔ i = j := by
      dsimp only [d]
      rw [Fin.ext_iff]
      constructor
      · intro h
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
        have hlt : k * q < k * 2 := by
          have := i.isLt
          have := j.isLt
          omega
        have hq_lt : q < 2 := Nat.lt_of_mul_lt_mul_left hlt
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega
      · intro hij
        rw [hij, Nat.add_sub_cancel_left, Nat.mod_self]
    by_cases hij : i = j
    · simp [hij, hd0.mpr hij]
    · simp [hij, mt hd0.mp hij]

namespace IsSelfDualNormalElem

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {β : F}

/-- The Frobenius orbit of a self-dual normal generator is `ZMod 2`-linearly independent. -/
theorem linearIndependent (hβ : IsSelfDualNormalElem F β) :
    LinearIndependent (ZMod 2) (fun i : Fin (Module.finrank (ZMod 2) F) => β ^ (2 ^ i.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have htr := congrArg (fun x => Algebra.trace (ZMod 2) F (x * β ^ (2 ^ j.val))) hc
  rw [zero_mul, map_zero, Finset.sum_mul, map_sum] at htr
  rw [Finset.sum_eq_single j] at htr
  · simpa [smul_mul_assoc, hβ j j] using htr
  · intro i _ hij
    rw [smul_mul_assoc, map_smul, hβ i j, ite_eq_right hij, smul_zero]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- Every self-dual normal generator is a normal basis generator in the sense of
`Cslib.FieldTheory.OreStickelberger.IsNormalBasisElem`. -/
theorem isNormalBasisElem [Finite F] (hβ : IsSelfDualNormalElem F β) :
    FieldTheory.OreStickelberger.IsNormalBasisElem (ZMod 2) β := by
  rw [FieldTheory.OreStickelberger.isNormalBasisElem_iff_isFrobOrbitLinearIndependent]
  simpa only [FieldTheory.OreStickelberger.IsFrobOrbitLinearIndependent, ZMod.card] using
    hβ.linearIndependent

/-- The `Module.Basis` formed by the Frobenius orbit `{β ^ (2 ^ i)}` of a self-dual normal
generator `β`. -/
@[expose] noncomputable def basis [Finite F] (hβ : IsSelfDualNormalElem F β) :
    Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) F :=
  Module.Basis.mk hβ.linearIndependent
    (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hβ.linearIndependent).trans (Fintype.card_fin _))).ge

/-- The `i`-th element of `hβ.basis` is `β ^ (2 ^ i.val)`. -/
@[simp, scoped grind =]
theorem basis_apply [Finite F] (hβ : IsSelfDualNormalElem F β)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    hβ.basis i = β ^ (2 ^ i.val) := by
  simp [basis]

/-- `hβ.basis` is a self-dual basis of `F / 𝔽₂`. -/
theorem isSelfDualBasis [Finite F] (hβ : IsSelfDualNormalElem F β) : IsSelfDualBasis hβ.basis := by
  intro i j
  rw [hβ.basis_apply, hβ.basis_apply]
  exact hβ i j

/-- A self-dual normal generator has trace `1`. -/
theorem trace_gen [Finite F] (hβ : IsSelfDualNormalElem F β) : Algebra.trace (ZMod 2) F β = 1 := by
  have hk : 0 < Module.finrank (ZMod 2) F := Module.finrank_pos
  have h := hβ ⟨0, hk⟩ ⟨0, hk⟩
  simp only [pow_zero, pow_one, ↓reduceIte, ← sq, trace_sq] at h
  exact h

/-- The Frobenius orbit of a self-dual normal generator sums to `1`. -/
theorem sum_orbit_eq_one [Finite F] (hβ : IsSelfDualNormalElem F β) :
    ∑ i : Fin (Module.finrank (ZMod 2) F), β ^ (2 ^ i.val) = 1 := by
  have h := congrArg (algebraMap (ZMod 2) F) hβ.trace_gen
  rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, map_one,
    ← Fin.sum_univ_eq_sum_range] at h
  exact h

/-- In a self-dual normal basis, `1` has the all-ones coordinate vector. -/
theorem repr_one [Finite F] (hβ : IsSelfDualNormalElem F β)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    hβ.basis.repr 1 i = 1 := by
  rw [hβ.isSelfDualBasis.repr_eq_trace, one_mul, hβ.basis_apply, trace_pow_two_pow, hβ.trace_gen]

/-- In a self-dual normal basis, the trace of `x` is the sum (parity) of its coordinates. -/
theorem trace_eq_sum_repr [Finite F] (hβ : IsSelfDualNormalElem F β) (x : F) :
    Algebra.trace (ZMod 2) F x = ∑ i : Fin (Module.finrank (ZMod 2) F), hβ.basis.repr x i := by
  calc Algebra.trace (ZMod 2) F x
      = Algebra.trace (ZMod 2) F (x * 1) := by rw [mul_one]
    _ = ∑ i, hβ.basis.repr x i * hβ.basis.repr 1 i := hβ.isSelfDualBasis.trace_mul_eq_dotProduct x 1
    _ = ∑ i, hβ.basis.repr x i := Finset.sum_congr rfl fun i _ => by rw [hβ.repr_one, mul_one]

/-- Frobenius squaring cyclically shifts the basis vectors `b_i ↦ b_{(i + 1) mod k}`. -/
theorem basis_sq [Finite F] (hβ : IsSelfDualNormalElem F β)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    (hβ.basis i) ^ 2 =
      hβ.basis ⟨(i.val + 1) % Module.finrank (ZMod 2) F, Nat.mod_lt _ Module.finrank_pos⟩ := by
  rw [hβ.basis_apply, hβ.basis_apply, ← pow_mul, ← pow_succ, pow_two_pow_mod]

/-- Frobenius squaring cyclically shifts self-dual normal coordinates right by one position. -/
theorem repr_sq [Finite F] (hβ : IsSelfDualNormalElem F β) (x : F)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    hβ.basis.repr (x ^ 2)
        ⟨(i.val + 1) % Module.finrank (ZMod 2) F, Nat.mod_lt _ Module.finrank_pos⟩ =
      hβ.basis.repr x i := by
  rw [hβ.isSelfDualBasis.repr_eq_trace, hβ.isSelfDualBasis.repr_eq_trace, ← hβ.basis_sq i,
    ← mul_pow, trace_sq]

/-- Iterated Frobenius `x ↦ x ^ (2 ^ r)` cyclically shifts self-dual normal coordinates by `r`. -/
theorem repr_pow_two_pow [Finite F] (hβ : IsSelfDualNormalElem F β) (x : F) (r : ℕ)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    hβ.basis.repr (x ^ (2 ^ r))
        ⟨(i.val + r) % Module.finrank (ZMod 2) F, Nat.mod_lt _ Module.finrank_pos⟩ =
      hβ.basis.repr x i := by
  induction r with
  | zero =>
    simp only [pow_zero, pow_one, add_zero]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  | succ r ih =>
    rw [pow_succ, pow_mul]
    have hk : 0 < Module.finrank (ZMod 2) F := Module.finrank_pos
    have hfin : (⟨(i.val + (r + 1)) % Module.finrank (ZMod 2) F, Nat.mod_lt _ hk⟩ :
        Fin (Module.finrank (ZMod 2) F)) =
        ⟨((i.val + r) % Module.finrank (ZMod 2) F + 1) % Module.finrank (ZMod 2) F,
          Nat.mod_lt _ hk⟩ := Fin.ext (by
      dsimp only
      rw [← add_assoc, Nat.mod_add_mod])
    rw [hfin, hβ.repr_sq (x ^ (2 ^ r))
      ⟨(i.val + r) % Module.finrank (ZMod 2) F, Nat.mod_lt _ hk⟩, ih]

end IsSelfDualNormalElem

/-! ### 3. Lempel-Weinberger characterization (`∃ β, IsSelfDualNormalElem F β ↔ ¬ 4 ∣ k`) -/

section LempelWeinberger

/-! #### 3a. Cyclic convolution over `ZMod k` and odd-degree existence -/

private def cyclicConv {k : ℕ} [NeZero k] (f g : ZMod k → ZMod 2) : ZMod k → ZMod 2 :=
  fun m => ∑ i : ZMod k, f i * g (m - i)

private def cyclicRev {k : ℕ} (f : ZMod k → ZMod 2) : ZMod k → ZMod 2 :=
  fun i => f (-i)

private def cyclicDelta (k : ℕ) : ZMod k → ZMod 2 :=
  fun i => if i = 0 then 1 else 0

private theorem cyclicConv_comm {k : ℕ} [NeZero k] (f g : ZMod k → ZMod 2) :
    cyclicConv f g = cyclicConv g f := by
  funext m
  refine Fintype.sum_equiv (Equiv.subLeft m) _ _ fun i => ?_
  simp [mul_comm]

private theorem cyclicConv_assoc {k : ℕ} [NeZero k] (f g h : ZMod k → ZMod 2) :
    cyclicConv (cyclicConv f g) h = cyclicConv f (cyclicConv g h) := by
  funext m
  simp only [cyclicConv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft (-i)) _ _ fun j => ?_
  change f i * g (j - i) * h (m - j) = f i * (g (-i + j) * h (m - i - (-i + j)))
  rw [mul_assoc]
  congr 2
  · congr 1
    ring
  · congr 1
    ring

private theorem cyclicConv_delta_left {k : ℕ} [NeZero k] (f : ZMod k → ZMod 2) :
    cyclicConv (cyclicDelta k) f = f := by
  funext m
  unfold cyclicConv cyclicDelta
  rw [Finset.sum_eq_single (0 : ZMod k)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

private theorem cyclicRev_conv {k : ℕ} [NeZero k] (f g : ZMod k → ZMod 2) :
    cyclicRev (cyclicConv f g) = cyclicConv (cyclicRev f) (cyclicRev g) := by
  funext m
  refine Fintype.sum_equiv (Equiv.neg (ZMod k)) _ _ fun i => ?_
  change f i * g (-m - i) = f (-(-i)) * g (-(m - (-i)))
  rw [neg_neg]
  congr 2
  ring

private theorem cyclicRev_delta (k : ℕ) :
    cyclicRev (cyclicDelta k) = cyclicDelta k := by
  funext i
  simp [cyclicRev, cyclicDelta]

private theorem cyclicConv_self_of_odd {k : ℕ} [NeZero k] (hk : Odd k) (g : ZMod k → ZMod 2) :
    cyclicConv (fun i => g (2 * i)) (fun i => g (2 * i)) = g := by
  obtain ⟨u, hu⟩ : IsUnit (2 : ZMod k) := by
    simpa using (ZMod.isUnit_iff_coprime 2 k).mpr (Nat.coprime_two_left.mpr hk)
  have h2u : (2 : ZMod k) * (u⁻¹ : (ZMod k)ˣ) = 1 := hu ▸ Units.mul_inv u
  funext m
  unfold cyclicConv
  set c : ZMod k := (u⁻¹ : (ZMod k)ˣ) * m
  have h2c : 2 * c = m := by linear_combination m * h2u
  rw [← Finset.add_sum_erase Finset.univ (fun i => g (2 * i) * g (2 * (m - i))) (Finset.mem_univ c)]
  have hdiag : g (2 * c) * g (2 * (m - c)) = g m := by
    rw [h2c, show 2 * (m - c) = m by linear_combination -h2c]
    exact (by decide : ∀ b : ZMod 2, b * b = b) (g m)
  have huniq : ∀ i : ZMod k, 2 * i = m → i = c := fun i h2i => by
    calc i = (u⁻¹ : (ZMod k)ˣ) * (2 * i) := by linear_combination -i * h2u
      _ = c := by rw [h2i]
  have hoff : ∑ i ∈ Finset.univ.erase c, g (2 * i) * g (2 * (m - i)) = 0 :=
    Finset.sum_involution (fun i _ => m - i)
      (fun i _ => by
        rw [sub_sub_cancel, mul_comm (g (2 * (m - i)))]
        exact CharTwo.add_self_eq_zero _)
      (fun i hi _ heq => (Finset.mem_erase.mp hi).1 (huniq i (by linear_combination -heq)))
      (fun i hi => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hi).1 (huniq i (by linear_combination -h2c - 2 * h)),
          Finset.mem_univ _⟩)
      (fun i _ => sub_sub_cancel m i)
  rw [hdiag, hoff, add_zero]

private noncomputable def frobActZMod {F : Type*} [Field F] [Algebra (ZMod 2) F]
    [NeZero (Module.finrank (ZMod 2) F)]
    (f : ZMod (Module.finrank (ZMod 2) F) → ZMod 2) (x : F) : F :=
  ∑ i : ZMod (Module.finrank (ZMod 2) F), f i • x ^ (2 ^ i.val)

private noncomputable def gramVec {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) :
    ZMod (Module.finrank (ZMod 2) F) → ZMod 2 :=
  fun m => Algebra.trace (ZMod 2) F (x * x ^ (2 ^ m.val))

private theorem pow_two_pow_zmod_add {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (x : F) (i j : ZMod (Module.finrank (ZMod 2) F)) :
    (x ^ (2 ^ i.val)) ^ (2 ^ j.val) = x ^ (2 ^ (i + j).val) := by
  have : NeZero (Module.finrank (ZMod 2) F) := ⟨Module.finrank_pos.ne'⟩
  rw [← pow_mul, ← pow_add, pow_two_pow_mod, ZMod.val_add]

private theorem trace_mul_frob_zmod {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (x : F) (i j : ZMod (Module.finrank (ZMod 2) F)) :
    Algebra.trace (ZMod 2) F (x ^ (2 ^ i.val) * x ^ (2 ^ j.val)) = gramVec x (j - i) := by
  have : NeZero (Module.finrank (ZMod 2) F) := ⟨Module.finrank_pos.ne'⟩
  have h : x ^ (2 ^ i.val) * x ^ (2 ^ j.val) = (x * x ^ (2 ^ (j - i).val)) ^ (2 ^ i.val) := by
    rw [mul_pow, pow_two_pow_zmod_add, sub_add_cancel]
  rw [h, trace_pow_two_pow]
  rfl

private theorem cyclicRev_gramVec {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] (x : F) :
    cyclicRev (gramVec x) = gramVec x := by
  have : NeZero (Module.finrank (ZMod 2) F) := ⟨Module.finrank_pos.ne'⟩
  funext m
  have h := trace_mul_frob_zmod x m 0
  rw [ZMod.val_zero, pow_zero, pow_one, mul_comm, zero_sub] at h
  exact h.symm

private theorem gramVec_frobActZMod {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [NeZero (Module.finrank (ZMod 2) F)]
    (f : ZMod (Module.finrank (ZMod 2) F) → ZMod 2) (x : F) :
    gramVec (frobActZMod f x) = cyclicConv (cyclicConv f (cyclicRev f)) (gramVec x) := by
  funext m
  dsimp only [gramVec, frobActZMod]
  rw [sum_pow_two_pow]
  simp_rw [smul_pow_two_pow, pow_two_pow_zmod_add]
  rw [Finset.sum_mul_sum, map_sum]
  simp_rw [map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul, trace_mul_frob_zmod]
  simp only [cyclicConv, cyclicRev, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j => ?_
  simp only [Equiv.subLeft_apply]
  have h1 : -(i - j - i) = j := by ring
  have h2 : m - (i - j) = j + m - i := by ring
  rw [h1, h2]

/-- Every normal basis generator `α` of a finite binary field `F / 𝔽₂` admits a trace-dual
element `y : F` satisfying `Tr(y * α ^ (2 ^ i)) = δ_{i, 0}` for all `i < finrank (ZMod 2) F`. -/
theorem exists_traceDual_of_isNormalBasisElem {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {α : F}
    (hα : FieldTheory.OreStickelberger.IsNormalBasisElem (ZMod 2) α) :
    ∃ y : F, ∀ i : Fin (Module.finrank (ZMod 2) F),
      Algebra.trace (ZMod 2) F (y * α ^ (2 ^ i.val)) = if i.val = 0 then 1 else 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set k := Module.finrank (ZMod 2) F
  have hli : LinearIndependent (ZMod 2) (fun i : Fin k => α ^ (2 ^ i.val)) := by
    simpa only [ZMod.card] using hα.1
  have hspan : Submodule.span (ZMod 2) (Set.range fun i : Fin k => α ^ (2 ^ i.val)) = ⊤ := by
    simpa only [ZMod.card] using hα.2
  have hcard : Fintype.card F = Fintype.card (Fin k → ZMod 2) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have htr_bij : Function.Bijective
      (fun y : F => fun i : Fin k => Algebra.trace (ZMod 2) F (y * α ^ (2 ^ i.val))) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun y₁ y₂ h => ?_, hcard⟩
    have hdiff : ∀ i : Fin k, Algebra.trace (ZMod 2) F ((y₁ - y₂) * α ^ (2 ^ i.val)) = 0 := by
      intro i
      rw [sub_mul, map_sub, sub_eq_zero]
      exact congrFun h i
    have hall : ∀ z : F, Algebra.trace (ZMod 2) F ((y₁ - y₂) * z) = 0 := by
      intro z
      have hz : z ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin k => α ^ (2 ^ i.val)) :=
        hspan ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by
        rw [mul_add, map_add, hx, hy, add_zero]) (fun c _ _ hx => by
        rw [mul_smul_comm, map_smul, hx, smul_zero]) hz
      rintro _ ⟨i, rfl⟩
      exact hdiff i
    have hnd := (traceForm_nondegenerate (ZMod 2) F).1 (y₁ - y₂)
    exact sub_eq_zero.mp (hnd fun z => by simpa only [Algebra.traceForm_apply] using hall z)
  obtain ⟨y, hy⟩ := htr_bij.surjective (fun i : Fin k => if i.val = 0 then 1 else 0)
  exact ⟨y, fun i => congrFun hy i⟩

private theorem exists_gramVec_inv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [NeZero (Module.finrank (ZMod 2) F)] {α : F}
    (hα : FieldTheory.OreStickelberger.IsNormalBasisElem (ZMod 2) α) :
    ∃ g : ZMod (Module.finrank (ZMod 2) F) → ZMod 2,
      cyclicConv g (gramVec α) = cyclicDelta (Module.finrank (ZMod 2) F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set k := Module.finrank (ZMod 2) F
  have hli : LinearIndependent (ZMod 2) (fun i : ZMod k => α ^ (2 ^ i.val)) :=
    (show LinearIndependent (ZMod 2) (fun i : Fin k => α ^ (2 ^ i.val)) by
      simpa only [ZMod.card] using hα.1).comp
      (fun i : ZMod k => ⟨i.val, ZMod.val_lt i⟩)
      (fun _ _ h => ZMod.val_injective k (congrArg Fin.val h))
  have hact_bij : Function.Bijective (fun f : ZMod k → ZMod 2 => frobActZMod f α) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun f₁ f₂ h => ?_, by
      rw [Fintype.card_fun, ZMod.card, ZMod.card, Module.card_eq_pow_finrank (K := ZMod 2),
        ZMod.card]⟩
    have hsub : ∑ i : ZMod k, (f₁ i - f₂ i) • α ^ (2 ^ i.val) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (by simpa only [frobActZMod] using h)
    exact funext fun i =>
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun j => f₁ j - f₂ j) hsub i)
  obtain ⟨y, hy⟩ := exists_traceDual_of_isNormalBasisElem hα
  obtain ⟨g, hg⟩ := hact_bij.surjective y
  refine ⟨g, funext fun m => ?_⟩
  have hzero : (m = 0) ↔ m.val = 0 :=
    ⟨fun h => h ▸ ZMod.val_zero, fun h => by rw [← ZMod.natCast_zmod_val m, h, Nat.cast_zero]⟩
  have hdelta : cyclicDelta k m = Algebra.trace (ZMod 2) F (frobActZMod g α * α ^ (2 ^ m.val)) := by
    dsimp only at hg
    rw [hg, hy ⟨m.val, ZMod.val_lt m⟩]
    dsimp only [cyclicDelta]
    by_cases hm0 : m.val = 0
    · simp [hzero.mpr hm0]
    · simp [hm0, mt hzero.mp hm0]
  rw [hdelta, frobActZMod, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_mul_assoc, map_smul, smul_eq_mul, trace_mul_frob_zmod]

/-- **Lempel-Weinberger (odd degree)**: every finite binary field of odd degree over `ZMod 2`
admits a self-dual normal basis. -/
theorem exists_isSelfDualNormalElem_of_odd (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) :
    ∃ β : F, IsSelfDualNormalElem F β := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set k := Module.finrank (ZMod 2) F
  have : NeZero k := ⟨Module.finrank_pos.ne'⟩
  have hnb := FieldTheory.OreStickelberger.card_normalBasisElems_eq_polyEulerTotient (ZMod 2) F
  obtain ⟨α, hα_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hnb.1 ▸ hnb.2))
  obtain ⟨g, hg⟩ := exists_gramVec_inv (Finset.mem_filter.mp hα_mem).2
  have hrev_g : cyclicRev g = g := by
    calc cyclicRev g
        = cyclicConv (cyclicRev g) (cyclicConv (gramVec α) g) := by
          rw [cyclicConv_comm (gramVec α), hg, cyclicConv_comm, cyclicConv_delta_left]
      _ = cyclicConv (cyclicRev (cyclicConv g (gramVec α))) g := by
          rw [← cyclicConv_assoc, cyclicRev_conv, cyclicRev_gramVec]
      _ = g := by rw [hg, cyclicRev_delta, cyclicConv_delta_left]
  let a : ZMod k → ZMod 2 := fun i => g (2 * i)
  have hrev_a : cyclicRev a = a := funext fun i => by
    change g (2 * (-i)) = g (2 * i)
    rw [mul_neg]
    exact congrFun hrev_g (2 * i)
  refine ⟨frobActZMod a α, (isSelfDualNormalElem_iff_zero _).mpr fun j => ?_⟩
  have hgram : gramVec (frobActZMod a α) = cyclicDelta k := by
    rw [gramVec_frobActZMod, hrev_a, cyclicConv_self_of_odd hodd g, hg]
  have hj := congrFun hgram (j.val : ZMod k)
  dsimp only [gramVec, cyclicDelta] at hj
  rw [ZMod.val_natCast_of_lt j.isLt] at hj
  rw [hj]
  have hzero : ((j.val : ZMod k) = 0) ↔ j.val = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨fun hd => Nat.eq_zero_of_dvd_of_lt hd j.isLt, fun h => h ▸ dvd_zero k⟩
  by_cases hj0 : j.val = 0
  · simp [hj0]
  · simp [hj0, mt hzero.mp hj0]

/-! #### 3b. Degree `2 * m` with `Odd m` via `𝔽₄ ⊗ 𝔽_{2^m}` and CRT -/

/-- **Coprime-period trace factorization**: in a binary field of degree `2 * m` (`m` odd), if
`ω ^ 4 = ω` and `γ ^ (2 ^ m) = γ`, then `Tr(ω * γ)` factors as `(ω + ω ^ 2) * ∑ b < m, γ^(2^b)`. -/
theorem algebraMap_trace_mul_of_coprime_periods {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {m : ℕ} (hm : Odd m) (hk : Module.finrank (ZMod 2) F = 2 * m)
    {ω γ : F} (hω : ω ^ 4 = ω) (hγ : γ ^ (2 ^ m) = γ) :
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ω * γ)) =
      (ω + ω ^ 2) * ∑ b : Fin m, γ ^ (2 ^ b.val) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have hω_mod : ∀ n : ℕ, ω ^ (2 ^ n) = ω ^ (2 ^ (n % 2)) := fun n => by
    have h2 : ∀ q : ℕ, ω ^ (2 ^ (2 * q)) = ω := fun q => by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, pow_mul, ih]
        simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hω
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul, h2 (n / 2)]
  have hγ_mod : ∀ n : ℕ, γ ^ (2 ^ n) = γ ^ (2 ^ (n % m)) := fun n => by
    have hm_pow : ∀ q : ℕ, γ ^ (2 ^ (m * q)) = γ := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hγ]
    conv_lhs => rw [← Nat.div_add_mod n m]
    rw [pow_add, pow_mul, hm_pow (n / m)]
  let crt : Fin (2 * m) → Fin 2 × Fin m := fun i =>
    (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨i.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩)
  have hcrt_bij : Function.Bijective crt := by
    refine (Fintype.bijective_iff_injective_and_card crt).mpr ⟨fun i j hij => ?_, by
      simp [Fintype.card_prod]⟩
    have h1 : i.val % 2 = j.val % 2 := congrArg (fun p => p.1.val) hij
    have h2 : i.val % m = j.val % m := congrArg (fun p => p.2.val) hij
    rcases le_total i.val j.val with hle | hle
    · have hd2 : 2 ∣ j.val - i.val := (Nat.modEq_iff_dvd' hle).mp h1
      have hdm : m ∣ j.val - i.val := (Nat.modEq_iff_dvd' hle).mp h2
      have h0 := Nat.eq_zero_of_dvd_of_lt (hcop.mul_dvd_of_dvd_of_dvd hd2 hdm) (by omega)
      exact Fin.ext (by omega)
    · have hd2 : 2 ∣ i.val - j.val := (Nat.modEq_iff_dvd' hle).mp h1.symm
      have hdm : m ∣ i.val - j.val := (Nat.modEq_iff_dvd' hle).mp h2.symm
      have h0 := Nat.eq_zero_of_dvd_of_lt (hcop.mul_dvd_of_dvd_of_dvd hd2 hdm) (by omega)
      exact Fin.ext (by omega)
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hk, Nat.card_zmod, ← Fin.sum_univ_eq_sum_range]
  have hsum : ∑ i : Fin (2 * m), (ω * γ) ^ (2 ^ i.val) =
      ∑ p : Fin 2 × Fin m, ω ^ (2 ^ p.1.val) * γ ^ (2 ^ p.2.val) :=
    Fintype.sum_bijective crt hcrt_bij _ _ fun i => by
      rw [mul_pow, hω_mod i.val, hγ_mod i.val]
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp [Fin.sum_univ_two]

private theorem pow_two_pow_of_cube_one {F : Type*} [Field F] {ω : F} (hω3 : ω ^ 3 = 1) (n : ℕ) :
    ω ^ (2 ^ n) = if Even n then ω else ω ^ 2 := by
  have hω4 : ω ^ 4 = ω := by
    calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih]
    by_cases hn : Even n
    · have hodd : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, hodd]
    · have hev : Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, hev, show (ω ^ 2) ^ 2 = ω ^ 4 by ring, hω4]

/-- **Product construction for degree `2 * m` (`m` odd)**: multiplying a primitive cube root of
unity `ω` (`ω ^ 2 + ω + 1 = 0`) with the image of a self-dual normal generator of a degree-`m`
subfield yields a self-dual normal generator of `F`. -/
theorem isSelfDualNormalElem_mul_of_coprime_periods {F K₂ : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [Field K₂] [Finite K₂] [Algebra (ZMod 2) K₂] {m : ℕ} (hm : Odd m)
    (hk : Module.finrank (ZMod 2) F = 2 * m) (hrank2 : Module.finrank (ZMod 2) K₂ = m)
    (φ₂ : K₂ →ₐ[ZMod 2] F) {ω : F} (hω_rel : ω ^ 2 + ω + 1 = 0) (hω3 : ω ^ 3 = 1)
    {γ₀ : K₂} (hγ₀ : IsSelfDualNormalElem K₂ γ₀) :
    IsSelfDualNormalElem F (ω * φ₂ γ₀) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  let γ : F := φ₂ γ₀
  have hω4 : ω ^ 4 = ω := by
    calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  have hγ_pow : γ ^ (2 ^ m) = γ := by
    have h := pow_two_pow_finrank γ₀
    rw [hrank2] at h
    dsimp only [γ]
    rw [← map_pow, h]
  refine (isSelfDualNormalElem_iff_zero _).mpr fun j => ?_
  apply (algebraMap (ZMod 2) F).injective
  have hmul : (ω * γ) * (ω * γ) ^ (2 ^ j.val) = (ω * ω ^ (2 ^ j.val)) * (γ * γ ^ (2 ^ j.val)) := by
    rw [mul_pow]
    ring
  rw [hmul, algebraMap_trace_mul_of_coprime_periods hm hk
    (by rw [mul_pow, ← pow_mul ω (2 ^ j.val) 4, mul_comm (2 ^ j.val) 4, pow_mul ω 4, hω4])
    (by rw [mul_pow, ← pow_mul γ (2 ^ j.val) (2 ^ m), mul_comm (2 ^ j.val) (2 ^ m),
      pow_mul γ (2 ^ m), hγ_pow])]
  have hfirst : ω * ω ^ (2 ^ j.val) + (ω * ω ^ (2 ^ j.val)) ^ 2 = if Even j.val then 1 else 0 := by
    have : CharP F 2 := charP_two
    rw [pow_two_pow_of_cube_one hω3 j.val]
    split_ifs with hev
    · rw [show (ω * ω) ^ 2 = ω ^ 4 by ring, hω4, ← sq]
      exact CharTwo.add_eq_zero.mp (by linear_combination hω_rel)
    · rw [show ω * ω ^ 2 = ω ^ 3 by ring, hω3, one_pow, CharTwo.add_self_eq_zero]
  have hsecond : ∑ b : Fin m, (γ * γ ^ (2 ^ j.val)) ^ (2 ^ b.val) =
      if m ∣ j.val then 1 else 0 := by
    have hγ₀_mod : γ₀ ^ (2 ^ j.val) = γ₀ ^ (2 ^ (j.val % m)) := by
      have h := pow_two_pow_mod γ₀ j.val
      rwa [hrank2] at h
    have hγ_eq : ∑ b : Fin m, (γ * γ ^ (2 ^ j.val)) ^ (2 ^ b.val) =
        φ₂ (algebraMap (ZMod 2) K₂
          (Algebra.trace (ZMod 2) K₂ (γ₀ * γ₀ ^ (2 ^ (j.val % m))))) := by
      rw [FiniteField.algebraMap_trace_eq_sum_pow, hrank2, Nat.card_zmod,
        ← Fin.sum_univ_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [γ]
      rw [← map_pow, hγ₀_mod, ← map_mul, ← map_pow]
    rw [hγ_eq, (isSelfDualNormalElem_iff_zero γ₀).mp hγ₀
      ⟨j.val % m, by
        rw [hrank2]
        exact Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩]
    by_cases hmd : m ∣ j.val
    · simp [hmd, Nat.mod_eq_zero_of_dvd hmd]
    · simp [hmd, show j.val % m ≠ 0 from fun h => hmd (Nat.dvd_of_mod_eq_zero h)]
  rw [hfirst, hsecond]
  have h0_iff : (Even j.val ∧ m ∣ j.val) ↔ j.val = 0 :=
    ⟨fun ⟨⟨a, ha⟩, hmd⟩ => Nat.eq_zero_of_dvd_of_lt
        ((Nat.coprime_two_left.mpr hm).mul_dvd_of_dvd_of_dvd ⟨a, by omega⟩ hmd) (hk ▸ j.isLt),
      fun hj0 => hj0 ▸ ⟨Even.zero, dvd_zero m⟩⟩
  by_cases hj0 : j.val = 0
  · simp [hj0]
  · simp only [hj0, ↓reduceIte, map_zero]
    by_cases hev : Even j.val
    · simp [hev, show ¬ m ∣ j.val from fun hmd => hj0 (h0_iff.mp ⟨hev, hmd⟩)]
    · simp [hev]

/-- **Lempel-Weinberger (`2 * m` with `Odd m`)**: every finite binary field of degree `2 * m`
(`m` odd) over `ZMod 2` admits a self-dual normal basis. -/
theorem exists_isSelfDualNormalElem_of_two_mul_odd (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod 2) F] {m : ℕ} (hm : Odd m) (hk : Module.finrank (ZMod 2) F = 2 * m) :
    ∃ β : F, IsSelfDualNormalElem F β := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨φ₁⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2)
    (K := TrinomialField 0) (L := F)
    (by
      rw [TrinomialField.finrank, pow_zero, mul_one, hk]
      exact dvd_mul_right 2 m)
  let K₂ := GaloisField 2 m
  have hrank2 : Module.finrank (ZMod 2) K₂ = m := GaloisField.finrank 2 hm0
  obtain ⟨φ₂⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := K₂) (L := F)
    (by
      rw [hrank2, hk]
      exact dvd_mul_left m 2)
  obtain ⟨γ₀, hγ₀⟩ := exists_isSelfDualNormalElem_of_odd K₂ (hrank2.symm ▸ hm)
  have hω_rel : (φ₁ (AdjoinRoot.root (trinomial 0))) ^ 2 +
      φ₁ (AdjoinRoot.root (trinomial 0)) + 1 = 0 := by
    simpa only [pow_zero, mul_one, pow_one, map_add, map_pow, map_one, map_zero] using
      congrArg φ₁ (TrinomialField.root_sq_half_add 0)
  have hω3 : (φ₁ (AdjoinRoot.root (trinomial 0))) ^ 3 = 1 := by
    simpa only [zero_add, pow_one, map_pow, map_one] using
      congrArg φ₁ (TrinomialField.root_pow_three_pow_succ 0)
  exact ⟨_, isSelfDualNormalElem_mul_of_coprime_periods hm hk hrank2 φ₂ hω_rel hω3 hγ₀⟩

/-! #### 3c. Necessity: no self-dual normal basis when `4 ∣ finrank (ZMod 2) F` -/

/-- In characteristic `2`, any element `u` satisfying `u ^ 16 = u` and `∑_{s<4} u^(2^s) = 1`
satisfies `∑_{s<4} (u * u^2)^(2^s) = 1`. -/
theorem charTwo_deg4_trace_mul_sq {F : Type*} [Field F] [CharP F 2] {u : F}
    (hu16 : u ^ 16 = u) (hu_sum : ∑ s : Fin 4, u ^ (2 ^ s.val) = 1) :
    ∑ s : Fin 4, (u * u ^ 2) ^ (2 ^ s.val) = 1 := by
  have hu_exp : u + u ^ 2 + u ^ 4 + u ^ 8 = 1 := by
    rw [Fin.sum_univ_four] at hu_sum
    simpa only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by decide,
      pow_zero, pow_one, show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 3 = 8 by decide,
      add_assoc] using hu_sum
  let w : F := u + u ^ 4
  have hw_sq : w ^ 2 = u ^ 2 + u ^ 8 := by
    dsimp only [w]
    rw [add_pow_char]
    ring
  have hw_sum : w + w ^ 2 = 1 := by
    rw [hw_sq]
    dsimp only [w]
    linear_combination hu_exp
  have hw2 : w ^ 2 = w + 1 :=
    CharTwo.add_eq_zero.mp (by
      rw [show w ^ 2 + (w + 1) = (w + w ^ 2) + 1 by ring, hw_sum, CharTwo.add_self_eq_zero])
  have hw_prod : w * w ^ 2 = 1 := by
    calc w * w ^ 2 = w * (w + 1) := by rw [hw2]
      _ = w + w ^ 2 := by ring
      _ = 1 := hw_sum
  rw [Fin.sum_univ_four]
  have hexp : u * u ^ 2 + (u * u ^ 2) ^ 2 + (u * u ^ 2) ^ 4 + (u * u ^ 2) ^ 8 = w * w ^ 2 := by
    rw [hw_sq]
    dsimp only [w]
    linear_combination u ^ 8 * hu16
  simpa only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by decide,
    pow_zero, pow_one, show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 3 = 8 by decide,
    add_assoc] using hexp.trans hw_prod

/-- When `finrank (ZMod 2) F = 4 * d`, the stride-`4` Frobenius sub-sum
`u = ∑ r : ZMod d, β ^ (2 ^ (4 * r.val))` satisfies `u ^ 16 = u`. -/
theorem frob_subsum_four_pow_sixteen {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {d : ℕ} [NeZero d] (hd : Module.finrank (ZMod 2) F = 4 * d) (β : F) :
    (∑ r : ZMod d, β ^ (2 ^ (4 * r.val))) ^ 16 = ∑ r : ZMod d, β ^ (2 ^ (4 * r.val)) := by
  rw [show (16 : ℕ) = 2 ^ 4 by decide, sum_pow_two_pow]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) _ _ fun r => ?_
  rw [← pow_mul, ← pow_add, pow_two_pow_mod, hd,
    show 4 * r.val + 4 = 4 * (r.val + 1) by ring, Nat.mul_mod_mul_left]
  congr 3
  change (r.val + 1) % d = (r + 1).val
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

private theorem bijective_fin4_zmod {k d : ℕ} [NeZero d] (hd : k = 4 * d) :
    Function.Bijective (fun p : Fin 4 × ZMod d =>
      (⟨4 * p.2.val + p.1.val, by
        have := ZMod.val_lt p.2
        omega⟩ : Fin k)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ h => by
      have hv : 4 * r₁.val + s₁.val = 4 * r₂.val + s₂.val := congrArg Fin.val h
      have hs1 := s₁.isLt
      have hs2 := s₂.isLt
      refine Prod.ext (Fin.ext ?_) (ZMod.val_injective d ?_)
      · dsimp only
        omega
      · dsimp only
        omega,
    by simp [Fintype.card_prod, ZMod.card, hd]⟩

/-- **Lempel-Weinberger (necessity)**: if `4 ∣ Module.finrank (ZMod 2) F`, then `F` has no
self-dual normal basis over `ZMod 2`. -/
theorem not_exists_isSelfDualNormalElem_of_four_dvd (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod 2) F] (h4 : 4 ∣ Module.finrank (ZMod 2) F) :
    ¬ ∃ β : F, IsSelfDualNormalElem F β := by
  rintro ⟨β, hβ⟩
  have : CharP F 2 := charP_two
  set k := Module.finrank (ZMod 2) F
  have hk : 0 < k := Module.finrank_pos
  obtain ⟨d, hd⟩ := h4
  have : NeZero d := ⟨by nlinarith⟩
  let u : F := ∑ r : ZMod d, β ^ (2 ^ (4 * r.val))
  have hu16 : u ^ 16 = u := frob_subsum_four_pow_sixteen hd β
  have hu_pow4 : ∀ r : ℕ, u ^ (2 ^ (4 * r)) = u := fun r => by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, show (2 : ℕ) ^ 4 = 16 by decide, hu16]
  have hbij := bijective_fin4_zmod hd
  have hu_sum : ∑ s : Fin 4, u ^ (2 ^ s.val) = 1 := by
    have h := hβ.sum_orbit_eq_one
    rw [← Fintype.sum_bijective _ hbij
      (fun p : Fin 4 × ZMod d => β ^ (2 ^ (4 * p.2.val + p.1.val)))
      (fun i : Fin k => β ^ (2 ^ i.val)) (fun _ => rfl), Fintype.sum_prod_type] at h
    rw [← h]
    exact Finset.sum_congr rfl fun s _ => by
      dsimp only [u]
      rw [sum_pow_two_pow]
      exact Finset.sum_congr rfl fun r _ => by rw [← pow_mul, ← pow_add]
  have htr_zero : Algebra.trace (ZMod 2) F (u * β ^ 2) = 0 := by
    dsimp only [u]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hrlt : 4 * r.val < k := by
      have := ZMod.val_lt r
      omega
    have hne : (⟨4 * r.val, hrlt⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun heq => by
      have hv : 4 * r.val = 1 := congrArg Fin.val heq
      omega
    simpa only [pow_one, hne, ↓reduceIte] using hβ ⟨4 * r.val, hrlt⟩ ⟨1, by omega⟩
  have htr_one : algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (u * β ^ 2)) = 1 := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, ← Fin.sum_univ_eq_sum_range,
      ← Fintype.sum_bijective _ hbij
        (fun p : Fin 4 × ZMod d => (u * β ^ 2) ^ (2 ^ (4 * p.2.val + p.1.val)))
        (fun i : Fin k => (u * β ^ 2) ^ (2 ^ i.val)) (fun _ => rfl),
      Fintype.sum_prod_type, ← charTwo_deg4_trace_mul_sq hu16 hu_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hterm : ∀ r : ZMod d, (u * β ^ 2) ^ (2 ^ (4 * r.val + s.val)) =
        u ^ (2 ^ s.val) * (β ^ (2 ^ (4 * r.val))) ^ (2 ^ (s.val + 1)) := fun r => by
      rw [mul_pow, pow_add 2 (4 * r.val) s.val, pow_mul u, hu_pow4 r.val, ← pow_mul β,
        ← pow_mul β, ← pow_add,
        show 2 * 2 ^ (4 * r.val + s.val) = 2 ^ (4 * r.val) * 2 ^ (s.val + 1) by
          rw [pow_add, pow_succ]
          ring]
    simp_rw [hterm, ← Finset.mul_sum, ← sum_pow_two_pow]
    rw [mul_pow, ← pow_mul u, ← pow_succ']
  rw [htr_zero, map_zero] at htr_one
  exact zero_ne_one htr_one

/-- **Lempel-Weinberger Theorem (1988, Theorem 1)**: a finite binary field `F` admits a self-dual
normal basis over `ZMod 2` if and only if `4` does not divide `Module.finrank (ZMod 2) F`. -/
theorem exists_isSelfDualNormalElem_iff (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    (∃ β : F, IsSelfDualNormalElem F β) ↔ ¬ 4 ∣ Module.finrank (ZMod 2) F := by
  constructor
  · intro hex h4
    exact not_exists_isSelfDualNormalElem_of_four_dvd F h4 hex
  · intro h4
    by_cases hev : Even (Module.finrank (ZMod 2) F)
    · obtain ⟨m, hm⟩ := hev
      have h2m : Module.finrank (ZMod 2) F = 2 * m := by omega
      have hodd : Odd m := by
        rw [Nat.odd_iff]
        by_contra h0
        have hm2 : m % 2 = 0 := by omega
        exact h4 ⟨m / 2, by omega⟩
      exact exists_isSelfDualNormalElem_of_two_mul_odd F hodd h2m
    · exact exists_isSelfDualNormalElem_of_odd F (Nat.not_even_iff_odd.mp hev)

end LempelWeinberger

end Cslib
