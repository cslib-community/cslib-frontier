/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Polynomial.Basic
import CslibFrontier.Foundations.Data.Code.Linear
import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Reed–Solomon codes

The *Reed–Solomon code* with degree bound `k` and evaluation points `α : ι → F` in a field `F`
consists of the words `i ↦ p (α i)` of values of the polynomials `p` of degree less than `k`
(`Cslib.Code.reedSolomon`) [ReedSolomon1960], [GuruswamiRudraSudan2019],
[MacWilliams and Sloane, Chapter 10][MacWilliamsSloane1977]. It is a linear code of length
`n = |ι|`. When the points are distinct, a nonzero polynomial of degree less than `k` vanishes at
fewer than `k` of them, so a nonzero codeword has weight at least `n - k + 1`
(`Cslib.Code.le_hammingNorm_of_mem_reedSolomon`); the product of `X - α i` over `k - 1` of the
points shows that this is attained, so for `1 ≤ k ≤ n` the minimum distance is exactly
`n - k + 1` (`Cslib.Code.minDist_reedSolomon`). For `k ≤ n` the polynomials of degree less
than `k` are determined by their values, so the code has dimension `k`
(`Cslib.Code.finrank_reedSolomon`), and `Cslib.Code.reedSolomonErasureDecode` recovers the
coefficient vector from any `k` evaluations on distinct points ([Rabin1989], Section 2, pp. 337–339)
of the linear encoder `Cslib.Code.reedSolomonEncode`. Dimension plus minimum distance is `n + 1`:
Reed–Solomon codes meet the Singleton bound `Cslib.Code.finrank_add_le_card_add_one` with equality.

## Main definitions

* `Cslib.Code.reedSolomon`: the Reed–Solomon code.
* `Cslib.Code.reedSolomonEncode`: the linear polynomial-evaluation encoder from `Fin k → F`.
* `Cslib.Code.reedSolomonErasureDecode`: Lagrange erasure decoder from evaluations on `S`.

## Main results

* `Cslib.Code.mem_reedSolomon`: the codewords are the evaluations of polynomials of degree less
  than `k`.
* `Cslib.Code.reedSolomonEncode_eval_eq_sum`, `Cslib.Code.range_reedSolomonEncode`,
  `Cslib.Code.reedSolomonEncode_mem`: Vandermonde expansion and range of `reedSolomonEncode`.
* `Cslib.Code.reedSolomonErasureDecode_reedSolomonEncode_eq`: exact erasure recovery from any `S`
  of size `k ≤ S.card` on which `α` is injective.
* `Cslib.Code.card_filter_eval_eq_zero_le`, `Cslib.Code.card_filter_eval_eq_eval_le`: a nonzero
  polynomial vanishes at no more of the distinct points `α i` than its degree, and two distinct
  polynomials of `natDegree ≤ d` agree at no more than `d` of them.
* `Cslib.Code.le_hammingNorm_of_mem_reedSolomon`, `Cslib.Code.le_minDist_reedSolomon`: nonzero
  codewords have weight at least `n - k + 1`.
* `Cslib.Code.minDist_reedSolomon`: the minimum distance is `n - k + 1`.
* `Cslib.Code.eq_of_hammingDist_le_reedSolomon`: unique decoding within radius `2 * e + k ≤ n`.
* `Cslib.Code.finrank_reedSolomon`: with distinct points and `k ≤ n`, the dimension is `k`.

## References

* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*]
  [GuruswamiRudraSudan2019]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
* [M. O. Rabin, *Efficient Dispersal of Information for Security, Load Balancing, and Fault
  Tolerance*][Rabin1989]
-/

@[expose] public section

namespace Cslib.Code

open Finset Polynomial

variable {F ι : Type*} [Field F]

/-- The *Reed–Solomon code* with degree bound `k` and evaluation points `α`: the words `i ↦ p (α i)`
for the polynomials `p` of degree less than `k`. The points are usually distinct. -/
noncomputable def reedSolomon (α : ι → F) (k : ℕ) : Submodule F (ι → F) :=
  (degreeLT F k).map (LinearMap.pi fun i => leval (α i))

variable {α : ι → F} {k : ℕ}

/-- A word is a codeword of `reedSolomon α k` exactly when it is `i ↦ p (α i)` for a polynomial `p`
of degree less than `k`. -/
theorem mem_reedSolomon {w : ι → F} :
    w ∈ reedSolomon α k ↔ ∃ p : F[X], p.degree < k ∧ (fun i => p.eval (α i)) = w := by
  simp only [reedSolomon, Submodule.mem_map, mem_degreeLT]; rfl

/-- The values `i ↦ p (α i)` of a polynomial `p` of degree less than `k` form a codeword of
`reedSolomon α k`. -/
theorem eval_mem_reedSolomon (α : ι → F) {p : F[X]} (hp : p.degree < k) :
    (fun i => p.eval (α i)) ∈ reedSolomon α k :=
  mem_reedSolomon.2 ⟨p, hp, rfl⟩

/-- The linear **Reed–Solomon evaluation encoder** mapping a coefficient vector `msg : Fin k → F`
to the codeword `i ↦ (∑ j : Fin k, msg j * (α i) ^ (j : ℕ))` in `reedSolomon α k`, formed by
composing `LinearMap.pi fun i => leval (α i)` with `Polynomial.degreeLTEquiv.symm`.
No distinctness hypothesis on `α` is needed for encoding. -/
noncomputable def reedSolomonEncode (α : ι → F) (k : ℕ) : (Fin k → F) →ₗ[F] (ι → F) :=
  (LinearMap.pi fun i => leval (α i)).comp
    ((degreeLT F k).subtype.comp (degreeLTEquiv F k).symm.toLinearMap)

@[simp]
theorem reedSolomonEncode_apply (α : ι → F) (k : ℕ) (msg : Fin k → F) (i : ι) :
    reedSolomonEncode α k msg i = (((degreeLTEquiv F k).symm msg : F[X])).eval (α i) :=
  rfl

/-- Vandermonde expansion ([Rabin1989], Section 2, p. 339): each coordinate of
`reedSolomonEncode α k msg` is the inner product of `msg` with `(1, α i, …, (α i)^(k - 1))`. -/
theorem reedSolomonEncode_eval_eq_sum (α : ι → F) (k : ℕ) (msg : Fin k → F) (i : ι) :
    reedSolomonEncode α k msg i = ∑ j : Fin k, msg j * (α i) ^ (j : ℕ) := by
  rw [reedSolomonEncode_apply,
    eval_eq_sum_degreeLTEquiv ((degreeLTEquiv F k).symm msg).property, Subtype.coe_eta,
    LinearEquiv.apply_symm_apply]

/-- The range of `reedSolomonEncode α k` is `reedSolomon α k`. -/
theorem range_reedSolomonEncode (α : ι → F) (k : ℕ) :
    LinearMap.range (reedSolomonEncode α k) = reedSolomon α k := by
  ext w
  simp only [LinearMap.mem_range, reedSolomon, Submodule.mem_map, LinearMap.comp_apply,
    Submodule.coe_subtype, LinearEquiv.coe_coe, reedSolomonEncode]
  constructor
  · rintro ⟨msg, rfl⟩
    exact ⟨_, ((degreeLTEquiv F k).symm msg).property, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨degreeLTEquiv F k ⟨p, hp⟩, by simp⟩

/-- Every encoded message `reedSolomonEncode α k msg` belongs to `reedSolomon α k`. -/
@[simp]
theorem reedSolomonEncode_mem (α : ι → F) (k : ℕ) (msg : Fin k → F) :
    reedSolomonEncode α k msg ∈ reedSolomon α k :=
  range_reedSolomonEncode α k ▸ LinearMap.mem_range_self _ msg

/-- **Lagrange erasure decoder** for `reedSolomon α k` ([Rabin1989], Section 2, pp. 337–339):
given observations `shares : S → F` on `S : Finset ι`, interpolates the polynomial at
`fun i : S => α i` and extracts coefficients `0, …, k - 1`. -/
noncomputable def reedSolomonErasureDecode (α : ι → F) (k : ℕ) (S : Finset ι)
    (shares : S → F) : Fin k → F :=
  open scoped Classical in
  fun j => (Lagrange.interpolate Finset.univ (fun i : S => α i) shares).coeff j.val

/-- **Exact erasure recovery** ([Rabin1989], Section 2, pp. 337–339): whenever `α` is injective
on `S : Finset ι` and `k ≤ S.card`, `reedSolomonErasureDecode α k S` recovers `msg : Fin k → F`
from its `reedSolomonEncode α k msg` values on `S`. -/
theorem reedSolomonErasureDecode_reedSolomonEncode_eq {α : ι → F} {k : ℕ} {S : Finset ι}
    (hInj : Set.InjOn α S) (hS : k ≤ S.card) (msg : Fin k → F) :
    reedSolomonErasureDecode α k S (fun i => reedSolomonEncode α k msg i) = msg := by
  classical
  set p : F[X] := ((degreeLTEquiv F k).symm msg : F[X])
  have hdeg : p.degree < (Finset.univ : Finset S).card := by
    rw [card_univ, Fintype.card_coe]
    exact lt_of_lt_of_le (mem_degreeLT.1 ((degreeLTEquiv F k).symm msg).property)
      (by exact_mod_cast hS)
  have hInjS : Set.InjOn (fun i : S => α i) (Finset.univ : Finset S) := fun a _ b _ hab =>
    Subtype.ext (hInj a.property b.property hab)
  have hinterp :
      Lagrange.interpolate Finset.univ (fun i : S => α i) (fun i => p.eval (α i)) = p :=
    (Lagrange.eq_interpolate hInjS hdeg).symm
  ext j
  dsimp only [reedSolomonErasureDecode]
  simp_rw [reedSolomonEncode_apply]
  rw [hinterp]
  exact congrFun ((degreeLTEquiv F k).apply_symm_apply msg) j

variable [Fintype ι] [DecidableEq F]

/-- A nonzero polynomial vanishes at no more of the distinct points `α i` than its degree. -/
theorem card_filter_eval_eq_zero_le (hα : Function.Injective α) {p : F[X]} (hp : p ≠ 0) :
    #{i | p.eval (α i) = 0} ≤ p.natDegree := by
  rw [← card_image_of_injective _ hα]
  refine card_le_degree_of_subset_roots fun a ha => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
  exact (mem_roots hp).2 (mem_filter.1 hi).2

/-- Two distinct polynomials of `natDegree` at most `d` agree at no more than `d` of the distinct
points `α i`. -/
theorem card_filter_eval_eq_eval_le (hα : Function.Injective α) {d : ℕ} {P Q : F[X]}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (hne : P ≠ Q) :
    #{i | P.eval (α i) = Q.eval (α i)} ≤ d := by
  have hsub : #{i | P.eval (α i) = Q.eval (α i)} = #{i | (P - Q).eval (α i) = 0} := by
    congr 1
    ext
    simp [sub_eq_zero]
  exact hsub ▸ (card_filter_eval_eq_zero_le hα (sub_ne_zero.2 hne)).trans
    ((natDegree_sub_le P Q).trans (max_le hP hQ))

/-- With distinct points, a nonzero codeword of the Reed–Solomon code with degree bound `k` has
weight at least `n - k + 1`. -/
theorem le_hammingNorm_of_mem_reedSolomon (hα : Function.Injective α) {w : ι → F}
    (hw : w ∈ reedSolomon α k) (hw0 : w ≠ 0) : Fintype.card ι - k + 1 ≤ hammingNorm w := by
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.1 hw
  have hp0 : p ≠ 0 := fun hp0 => hw0 (hp0 ▸ funext fun _ => eval_zero)
  have := (natDegree_lt_iff_degree_lt hp0).2 hp
  have := card_filter_eval_eq_zero_le hα hp0
  have : #{i | p.eval (α i) = 0} + hammingNorm (fun i => p.eval (α i)) = Fintype.card ι := by
    rw [hammingNorm, ← card_univ]
    exact card_filter_add_card_filter_not _
  have := hammingNorm_pos_iff.2 hw0
  omega

/-- With distinct points, the Reed–Solomon code with degree bound `k` has minimum distance at
least `n - k + 1`. -/
theorem le_minDist_reedSolomon (hα : Function.Injective α) (k : ℕ) :
    ((Fintype.card ι - k + 1 : ℕ) : ℕ∞) ≤ minDist (reedSolomon α k : Set (ι → F)) :=
  (le_minDist_iff_hammingNorm _).2 fun _ hw hw0 =>
    Nat.cast_le.2 (le_hammingNorm_of_mem_reedSolomon hα hw hw0)

/-- **The distance of Reed–Solomon codes.** With distinct points, the Reed–Solomon code with
degree bound `1 ≤ k ≤ n` has minimum distance exactly `n - k + 1`. -/
theorem minDist_reedSolomon (hα : Function.Injective α) (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card ι) :
    minDist (reedSolomon α k : Set (ι → F)) = (Fintype.card ι - k + 1 : ℕ) := by
  classical
  refine le_antisymm ?_ (le_minDist_reedSolomon hα k)
  -- the polynomial vanishing exactly at `k - 1` of the points
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := k - 1)
    (by rw [card_univ]; omega)
  have hw : (fun i => (Lagrange.nodal S α).eval (α i)) ∈ reedSolomon α k :=
    eval_mem_reedSolomon α <| (Lagrange.degree_nodal.trans (congrArg Nat.cast hS)).trans_lt
      (by exact_mod_cast (by omega : k - 1 < k))
  have hnorm : hammingNorm (fun i => (Lagrange.nodal S α).eval (α i)) = Fintype.card ι - k + 1 := by
    have hne : ({i | (Lagrange.nodal S α).eval (α i) ≠ 0} : Finset ι) = univ \ S := by
      ext i
      exact ⟨fun h => mem_sdiff.2 ⟨mem_univ _, fun hi => (mem_filter.1 h).2
        (Lagrange.eval_nodal_at_node hi)⟩, fun hi => mem_filter.2 ⟨mem_univ _,
        Lagrange.eval_nodal_not_at_node fun _ hj h => (mem_sdiff.1 hi).2 (hα h ▸ hj)⟩⟩
    rw [hammingNorm, hne, card_univ_sdiff, hS]
    omega
  calc minDist (reedSolomon α k : Set (ι → F))
      ≤ hammingDist (fun i => (Lagrange.nodal S α).eval (α i)) 0 :=
        minDist_le_hammingDist hw (Submodule.zero_mem _) (hammingNorm_pos_iff.1 (by omega))
    _ = (Fintype.card ι - k + 1 : ℕ) := by rw [hammingDist_zero_right, hnorm]

/-- **Unique decoding for Reed–Solomon codes.** With distinct points, inside the unique-decoding
radius `2 * e + k ≤ n`, a word is within Hamming distance `e` of at most one codeword. -/
theorem eq_of_hammingDist_le_reedSolomon (hα : Function.Injective α) {e : ℕ}
    (huniq : 2 * e + k ≤ Fintype.card ι) {f c₁ c₂ : ι → F}
    (hc₁ : c₁ ∈ reedSolomon α k) (hc₂ : c₂ ∈ reedSolomon α k)
    (hd₁ : hammingDist f c₁ ≤ e) (hd₂ : hammingDist f c₂ ≤ e) :
    c₁ = c₂ :=
  eq_of_hammingDist_le_of_two_mul_lt_minDist
    (lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * e < Fintype.card ι - k + 1))
      (le_minDist_reedSolomon hα k))
    hc₁ hc₂ (by rwa [hammingDist_comm]) (by rwa [hammingDist_comm])

omit [DecidableEq F] in
/-- With distinct points, the Reed–Solomon code with degree bound `k ≤ n` has dimension `k`. -/
theorem finrank_reedSolomon (hα : Function.Injective α) (hkn : k ≤ Fintype.card ι) :
    Module.finrank F (reedSolomon α k) = k := by
  classical
  let f : F[X] →ₗ[F] ι → F := LinearMap.pi fun i => leval (α i)
  -- a polynomial of degree less than `k ≤ n` is determined by its values at the points
  have hinj : Function.Injective (f.domRestrict (degreeLT F k)) := fun p q h => Subtype.ext <|
    eq_of_degree_sub_lt_of_eval_finset_eq (univ.image α)
      (by rw [card_image_of_injective _ hα, card_univ]
          exact (mem_degreeLT.1 ((degreeLT F k).sub_mem p.property q.property)).trans_le
            (by exact_mod_cast hkn))
      fun _ hx =>
        let ⟨i, _, hi⟩ := mem_image.1 hx
        hi ▸ congrFun h i
  rw [reedSolomon, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj,
    (degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]

end Cslib.Code
