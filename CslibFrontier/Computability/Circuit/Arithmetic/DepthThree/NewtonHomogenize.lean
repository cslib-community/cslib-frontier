/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthFive.Model
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import CslibFrontier.Computability.Circuit.Arithmetic.DepthFive.OfFintype
import CslibFrontier.Foundations.Combinatorics.PartitionCount.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Newton–Girard homogenization of non-homogeneous depth-three circuits and formulas

Over a field `K` of characteristic zero, Newton's identities express the `k`-th elementary
symmetric polynomial `esymm ι K k` as a `K`-linear combination of products of power sums
`psumPart ι K μ` indexed by integer partitions `μ : Nat.Partition k` (`esymm_eq_sum_partition`).
Evaluating this identity at rescaled linear forms extracts the degree-`d` homogeneous component of
any non-homogeneous depth-three (`ΣΠΣ`) circuit `D : DepthThreeCircuit K σ` (reusing the canonical
normal form from `DepthThreeFiniteField` / `DepthThree.Term`), and in particular of any
non-homogeneous `ΣΠΣ` arithmetic formula `F : SPFormula K N` (`F.productDepth ≤ 1`), as a
syntactically homogeneous depth-five (`ΣΠΣΠΣ`) circuit `c : DepthFive.Circuit K σ` whose gate count
is bounded linearly in `F.nodeCount`:

`c.size ≤ (2 * d + 2 + Fintype.card (Nat.Partition d)) * F.nodeCount`.

Concretely, every `F : SPFormula K N` with `F.productDepth ≤ 1` converts into a
`DepthThreeCircuit K (Fin N)` with `D.topFanIn ≤ F.nodeCount` and total product fan-in
`(D.terms.map DepthThreeTerm.fanIn).sum ≤ F.nodeCount`. For each `DepthThreeTerm` `T`, splitting
its `T.fanIn` affine factors into zero-constant (`Z_T`, of size `r_T`) and nonzero-constant
(`NZ_T`, of size `s_T`):

* if `d < r_T`, the degree-`d` homogeneous component of `T.polynomial` is `0`;
* if `r_T ≤ d`, setting `k_T = d - r_T`, the degree-`d` component equals
  `(∏_{j ∈ NZ_T} a_{T,j}) · (∏_{u ∈ Z_T} L_{T,u}) · e_{k_T}({a_{T,j}⁻¹ L_{T,j}}_{j ∈ NZ_T})`.

Expanding `e_{k_T}` via Newton–Girard places `∏_{u ∈ Z_T} L_{T,u}` and the powers `L_{T,j}^q`
(`1 ≤ q ≤ k_T`) at the lower product layer, the power sums `∑_{j ∈ NZ_T} (a_{T,j}⁻¹ L_{T,j})^q` at
the middle sum layer, and the `p(k_T) ≤ p(d)` partition products at the upper product layer of a
syntactically homogeneous `DepthFive.Circuit` built via `DepthFive.Circuit.ofFintype`.

## Main definitions

* `Cslib.Circuits.DepthThree.newtonCoeff`: universal Newton–Girard coefficients expressing
  `esymm _ K k` in the power-sum partition basis `psumPart`.
* `Cslib.Circuits.DepthThree.homogenizeDepthThreeTerm`,
  `Cslib.Circuits.DepthThree.homogenizeDepthThreeCircuit`,
  `Cslib.Circuits.DepthThree.homogenizeSPFormula`: compilation of `DepthThreeTerm`s,
  `DepthThreeCircuit`s, and `SPFormula`s of product-depth at most `1` into syntactically
  homogeneous `DepthFive.Circuit`s computing their degree-`d` homogeneous components.

## Main results

* `Cslib.Circuits.DepthThree.esymm_eq_sum_partition`: Newton–Girard expansion of `esymm ι K k`
  over any `[Field K] [CharZero K]`.
* `Cslib.Circuits.DepthThree.multiset_esymm_eq_sum_partition`: specialization to any finite family
  of elements in a commutative `K`-algebra.
* `Cslib.Circuits.DepthThree.polynomial_homogenizeDepthThreeCircuit`,
  `Cslib.Circuits.DepthThree.size_homogenizeDepthThreeCircuit_le`: correctness and gate-count bound
  for homogenizing `DepthThreeCircuit K σ`.
* `Cslib.Circuits.DepthThree.polynomial_homogenizeSPFormula`:
  `(homogenizeSPFormula e F hF d).polynomial = homogeneousComponent d (rename e F.polynomial)`.
* `Cslib.Circuits.DepthThree.size_homogenizeSPFormula_le`:
  `(homogenizeSPFormula e F hF d).size ≤ (2 * d + 2 + p(d)) * F.nodeCount`.

## References

* Classical Newton–Girard identities (formalized in Mathlib as `MvPolynomial.mul_esymm_eq_sum`).
* [A. Shpilka, A. Wigderson, *Depth-3 arithmetic circuits over fields of characteristic
  zero*][ShpilkaWigderson2001], Computational Complexity 10 (2001), 1–27 (homogenization via
  Newton identities).
-/

public section

namespace Cslib.Circuits.DepthThree

open MvPolynomial Cslib.Circuits.Arithmetic Cslib.Circuits.DepthFive

/-! ### Partition helpers -/

section Partitions

/-- Prepend a positive part `j` (`0 < j`) to a partition of `m` with `j + m = k` to form a
partition of `k`. -/
private def consPart {k m j : ℕ} (hj1 : 0 < j) (hsum : j + m = k) (ν : Nat.Partition m) :
    Nat.Partition k where
  parts := j ::ₘ ν.parts
  parts_pos {i} hi := by
    rcases Multiset.mem_cons.mp hi with rfl | hi'
    · exact hj1
    · exact ν.parts_pos hi'
  parts_sum := by
    rw [Multiset.sum_cons, ν.parts_sum, hsum]

end Partitions

/-! ### Newton–Girard expansion over characteristic zero -/

section NewtonGirard

/-- Universal Newton–Girard coefficients over a field `K`: recursively defined from Newton's
identity `k · e_k = ∑_{j=1}^k (-1)^{j-1} e_{k-j} · p_j` so that in characteristic zero,
`esymm ι K k = ∑ μ : Nat.Partition k, C (newtonCoeff K μ) * psumPart ι K μ`. -/
noncomputable def newtonCoeff (K : Type*) [Field K] : ∀ {k : ℕ}, Nat.Partition k → K
  | 0, _ => 1
  | k + 1, μ =>
    ((k + 1 : ℕ) : K)⁻¹ *
      ∑ j : Fin (k + 1),
        ∑ ν : Nat.Partition (k - j.val),
          if consPart (Nat.succ_pos j.val)
              (by have := j.isLt; omega : j.val + 1 + (k - j.val) = k + 1) ν = μ then
            (-1 : K) ^ j.val * newtonCoeff K ν
          else 0
termination_by k _ => k

/-- `psumPart` on `consPart` splits off the prepended power sum. -/
private theorem psumPart_consPart (ι : Type*) [Fintype ι] (K : Type*) [CommSemiring K]
    {k m j : ℕ} (hj1 : 0 < j) (hsum : j + m = k) (ν : Nat.Partition m) :
    psumPart ι K (consPart hj1 hsum ν) = psum ι K j * psumPart ι K ν := by
  simp [psumPart, consPart]

/-- Reindexed form of Mathlib's `MvPolynomial.mul_esymm_eq_sum`:
`(k + 1) · e_{k + 1} = ∑ j : Fin (k + 1), (-1)^j · e_{k - j} · p_{j + 1}`. -/
private theorem mul_esymm_eq_sum_fin (ι : Type*) [Fintype ι] (K : Type*) [CommRing K] (k : ℕ) :
    C ((k + 1 : ℕ) : K) * esymm ι K (k + 1) =
      ∑ j : Fin (k + 1),
        C ((-1 : K) ^ j.val) * esymm ι K (k - j.val) * psum ι K (j.val + 1) := by
  have h := MvPolynomial.mul_esymm_eq_sum ι K (k + 1)
  rw [map_natCast, h, Finset.mul_sum]
  refine Finset.sum_nbij'
    (fun a : ℕ × ℕ =>
      if ha : a.1 < k + 1 then (⟨k - a.1, by omega⟩ : Fin (k + 1)) else ⟨0, by omega⟩)
    (fun j : Fin (k + 1) => (k - j.val, j.val + 1)) ?_ ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    have := j.isLt
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    simp only [dite_eq_left ha.2]
    exact Prod.ext (by omega) (by omega)
  · intro j _
    have hj : j.val < k + 1 := j.isLt
    have hlt : k - j.val < k + 1 := by omega
    simp only [dite_eq_left hlt]
    apply Fin.ext
    dsimp only
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    simp only [dite_eq_left ha.2]
    have ha2 : a.2 = k - a.1 + 1 := by omega
    have ha1 : k - (k - a.1) = a.1 := by omega
    rw [ha2, ha1, map_pow, map_neg, map_one]
    have hsign : (-1 : MvPolynomial ι K) ^ (k + 1 + 1) * (-1 : MvPolynomial ι K) ^ a.1 =
        (-1 : MvPolynomial ι K) ^ (k - a.1) := by
      rw [← pow_add]
      have hexp : k + 1 + 1 + a.1 = 2 * (a.1 + 1) + (k - a.1) := by omega
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    calc (-1 : MvPolynomial ι K) ^ (k + 1 + 1) *
          ((-1 : MvPolynomial ι K) ^ a.1 * esymm ι K a.1 * psum ι K (k - a.1 + 1))
        = ((-1 : MvPolynomial ι K) ^ (k + 1 + 1) * (-1 : MvPolynomial ι K) ^ a.1) *
            esymm ι K a.1 * psum ι K (k - a.1 + 1) := by ring
      _ = (-1 : MvPolynomial ι K) ^ (k - a.1) * esymm ι K a.1 * psum ι K (k - a.1 + 1) := by
          rw [hsign]

/-- **Newton–Girard partition expansion** over any field of characteristic zero: the `k`-th
elementary symmetric polynomial is a `K`-linear combination of the `|Nat.Partition k|` power-sum
products `psumPart ι K μ`. -/
theorem esymm_eq_sum_partition (ι : Type*) [Fintype ι] (K : Type*) [Field K] [CharZero K]
    (k : ℕ) :
    esymm ι K k = ∑ μ : Nat.Partition k, C (newtonCoeff K μ) * psumPart ι K μ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [esymm_zero, Finset.sum_eq_single (Nat.Partition.indiscrete 0)]
      · simp [newtonCoeff, psumPart_zero]
      · intro μ _ hne
        exact absurd (Subsingleton.elim μ (Nat.Partition.indiscrete 0)) hne
      · intro h
        exact absurd (Finset.mem_univ _) h
    | succ k =>
      have hk_ne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hmul : C ((k + 1 : ℕ) : K) * esymm ι K (k + 1) =
          ∑ μ : Nat.Partition (k + 1),
            C (∑ j : Fin (k + 1), ∑ ν : Nat.Partition (k - j.val),
              if consPart (Nat.succ_pos j.val) (by have := j.isLt; omega) ν = μ then
                (-1 : K) ^ j.val * newtonCoeff K ν
              else 0) * psumPart ι K μ := by
        rw [mul_esymm_eq_sum_fin]
        have hstep :
            ∑ j : Fin (k + 1),
              C ((-1 : K) ^ j.val) * esymm ι K (k - j.val) * psum ι K (j.val + 1) =
            ∑ j : Fin (k + 1), ∑ ν : Nat.Partition (k - j.val),
              ∑ μ : Nat.Partition (k + 1),
                if consPart (Nat.succ_pos j.val) (by have := j.isLt; omega) ν = μ then
                  C ((-1 : K) ^ j.val * newtonCoeff K ν) * psumPart ι K μ
                else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ih (k - j.val) (by omega), Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), psumPart_consPart, map_mul]
          ring
        rw [hstep]
        have hswap :
            (∑ j : Fin (k + 1), ∑ ν : Nat.Partition (k - j.val), ∑ μ : Nat.Partition (k + 1),
              if consPart (Nat.succ_pos j.val) (by have := j.isLt; omega) ν = μ then
                C ((-1 : K) ^ j.val * newtonCoeff K ν) * psumPart ι K μ
              else 0) =
            ∑ μ : Nat.Partition (k + 1), ∑ j : Fin (k + 1), ∑ ν : Nat.Partition (k - j.val),
              if consPart (Nat.succ_pos j.val) (by have := j.isLt; omega) ν = μ then
                C ((-1 : K) ^ j.val * newtonCoeff K ν) * psumPart ι K μ
              else 0 := by
          calc _ = ∑ j : Fin (k + 1), ∑ μ : Nat.Partition (k + 1),
                  ∑ ν : Nat.Partition (k - j.val),
                  if consPart (Nat.succ_pos j.val) (by have := j.isLt; omega) ν = μ then
                    C ((-1 : K) ^ j.val * newtonCoeff K ν) * psumPart ι K μ
                  else 0 :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ => ?_
        split_ifs <;> simp
      have hres := congrArg (C (((k + 1 : ℕ) : K)⁻¹) * ·) hmul
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hk_ne, map_one, one_mul, Finset.mul_sum] at hres
      rw [hres]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [newtonCoeff, map_mul, mul_assoc]

/-- Specialization of the Newton–Girard partition expansion to any finite family `g : ι → R`
in a commutative `K`-algebra `R` over a field `K` of characteristic zero. -/
theorem multiset_esymm_eq_sum_partition {K R ι : Type*} [Field K] [CharZero K]
    [CommRing R] [Algebra K R] [Fintype ι] (g : ι → R) (k : ℕ) :
    (Finset.univ.val.map g).esymm k =
      ∑ μ : Nat.Partition k,
        algebraMap K R (newtonCoeff K μ) *
          (μ.parts.map (fun q => ∑ j : ι, g j ^ q)).prod := by
  have h := congrArg (aeval g) (esymm_eq_sum_partition ι K k)
  rw [aeval_esymm_eq_multiset_esymm, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun μ _ => ?_)
  rw [map_mul, aeval_C, psumPart, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun q _ => ?_
  simp [psum]

end NewtonGirard

/-! ### Homogeneous components of products of affine forms -/

section HomogeneousHelpers

variable {K σ : Type*} [CommSemiring K]

/-- If `P` is homogeneous of degree `r` and `d < r`, then `homogeneousComponent d (P * Q) = 0`. -/
theorem homogeneousComponent_mul_of_isHomogeneous_lt {P Q : MvPolynomial σ K} {r d : ℕ}
    (hP : P.IsHomogeneous r) (hdr : d < r) :
    homogeneousComponent d (P * Q) = 0 := by
  rw [← sum_homogeneousComponent Q, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [homogeneousComponent_of_mem (hP.mul (homogeneousComponent_isHomogeneous i Q))]
  exact ite_eq_right (by omega)

/-- If `P` is homogeneous of degree `r` and `r ≤ d`, then
`homogeneousComponent d (P * Q) = P * homogeneousComponent (d - r) Q`. -/
theorem homogeneousComponent_mul_of_isHomogeneous_ge {P Q : MvPolynomial σ K} {r d : ℕ}
    (hP : P.IsHomogeneous r) (hrd : r ≤ d) :
    homogeneousComponent d (P * Q) = P * homogeneousComponent (d - r) Q := by
  nth_rw 1 [← sum_homogeneousComponent Q]
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (Q.totalDegree + 1),
      homogeneousComponent d (P * homogeneousComponent i Q) =
        if d - r = i then P * homogeneousComponent i Q else 0 := by
    intro i _
    rw [homogeneousComponent_of_mem (hP.mul (homogeneousComponent_isHomogeneous i Q))]
    have hiff : d = r + i ↔ d - r = i := by omega
    simp only [hiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · rw [Finset.mem_range] at hmem
    rw [homogeneousComponent_eq_zero (d - r) Q (by omega), mul_zero]

/-- The degree-`k` homogeneous component of `∏ j : ι, (1 + g j)`, where each `g j` is
homogeneous of degree `1`, is the `k`-th elementary symmetric polynomial in the `g j`. -/
theorem homogeneousComponent_prod_one_add {ι : Type*} [Fintype ι]
    {g : ι → MvPolynomial σ K} (hg : ∀ j, (g j).IsHomogeneous 1) (k : ℕ) :
    homogeneousComponent k (∏ j : ι, (1 + g j)) = (Finset.univ.val.map g).esymm k := by
  classical
  have hexp : (∏ j : ι, (1 + g j)) = ∑ s ∈ Finset.univ.powerset, ∏ j ∈ s, g j := by
    have h1 : (∏ j : ι, (1 + g j)) = ∏ j : ι, (g j + 1) :=
      Finset.prod_congr rfl fun j _ => add_comm _ _
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hexp, map_sum, Finset.esymm_map_val]
  have hterm : ∀ s ∈ Finset.univ.powerset,
      homogeneousComponent k (∏ j ∈ s, g j) = if s.card = k then ∏ j ∈ s, g j else 0 := by
    intro s _
    have hs : (∏ j ∈ s, g j).IsHomogeneous s.card := by
      simpa using IsHomogeneous.prod s g (fun _ => 1) fun j _ => hg j
    rw [homogeneousComponent_of_mem hs]
    simp only [eq_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.powersetCard_eq_filter]

end HomogeneousHelpers

/-! ### Internal list and depth-five circuit helpers -/

section InternalHelpers

private theorem list_map_prod_eq_fin_prod {α M : Type*} [CommMonoid M] (g : α → M) (l : List α) :
    (l.map g).prod = ∏ i : Fin l.length, g l[i] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ, ih]
    rfl

private theorem list_sum_eq_fin_sum {M : Type*} [AddCommMonoid M] (l : List M) :
    l.sum = ∑ i : Fin l.length, l[i] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

private theorem list_sum_map_flatten {α M : Type*} [AddCommMonoid M] (g : α → M)
    (ls : List (List α)) :
    (ls.flatten.map g).sum = (ls.map fun l => (l.map g).sum).sum := by
  induction ls with
  | nil => simp
  | cons l t ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

private theorem list_sum_ofFn {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → M) :
    (List.ofFn f).sum = ∑ j : Fin m, f j := by
  rw [list_sum_eq_fin_sum]
  refine Finset.sum_bij (fun i _ => i.cast List.length_ofFn) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b _; exact ⟨b.cast List.length_ofFn.symm, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _; simp [Fin.cast]

/-- The zero homogeneous depth-five circuit of formal degree `d`. -/
private noncomputable def depthFiveZero (K σ : Type*) [Zero K] (d : ℕ) : DepthFive.Circuit K σ :=
  DepthFive.Circuit.ofFintype (L := Empty) (M := Empty) (U := Empty) d
    Empty.elim (fun l => Empty.elim l) Empty.elim Empty.elim (fun m => m.elim)
    Empty.elim (fun u => Empty.elim u) Empty.elim (fun u => u.elim)

private theorem degree_depthFiveZero (K σ : Type*) [Zero K] (d : ℕ) :
    (depthFiveZero K σ d).degree = d := rfl

private theorem size_depthFiveZero (K σ : Type*) [CommSemiring K] (d : ℕ) :
    (depthFiveZero K σ d).size = 0 := by
  rw [depthFiveZero, DepthFive.Circuit.size_ofFintype]
  simp

private theorem polynomial_depthFiveZero {K σ : Type*} [CommSemiring K] [Fintype σ] (d : ℕ) :
    (depthFiveZero K σ d).polynomial = 0 := by
  rw [depthFiveZero, DepthFive.Circuit.polynomial_ofFintype]
  simp

/-- Disjoint-union sum of two homogeneous depth-five circuits of the same formal degree,
constructed via `DepthFive.Circuit.ofFintype`. -/
private noncomputable def depthFiveAdd {K σ : Type*} [Zero K] (c₁ c₂ : DepthFive.Circuit K σ)
    (hdeg : c₁.degree = c₂.degree) : DepthFive.Circuit K σ :=
  DepthFive.Circuit.ofFintype
    (L := Fin c₁.lower ⊕ Fin c₂.lower)
    (M := Fin c₁.middle ⊕ Fin c₂.middle)
    (U := Fin c₁.upper ⊕ Fin c₂.upper)
    c₁.degree
    (Sum.elim c₁.lowerDeg c₂.lowerDeg)
    (fun | .inl i₁ => c₁.lowerForms i₁ | .inr i₂ => c₂.lowerForms i₂)
    (Sum.elim c₁.middleDeg c₂.middleDeg)
    (fun | .inl j₁, .inl i₁ => c₁.middleCoeff j₁ i₁
         | .inr j₂, .inr i₂ => c₂.middleCoeff j₂ i₂
         | _, _ => 0)
    (fun m l hne => by
      cases m <;> cases l
      · exact c₁.middle_hom _ _ hne
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact c₂.middle_hom _ _ hne)
    (Sum.elim c₁.upperArity c₂.upperArity)
    (fun | .inl t₁ => fun a => .inl (c₁.upperInputs t₁ a)
         | .inr t₂ => fun a => .inr (c₂.upperInputs t₂ a))
    (Sum.elim c₁.outCoeff c₂.outCoeff)
    (fun u hne => by
      cases u
      · exact c₁.out_hom _ hne
      · rw [hdeg]; exact c₂.out_hom _ hne)

private theorem degree_depthFiveAdd {K σ : Type*} [Zero K] (c₁ c₂ : DepthFive.Circuit K σ)
    (hdeg : c₁.degree = c₂.degree) :
    (depthFiveAdd c₁ c₂ hdeg).degree = c₁.degree := rfl

private theorem size_depthFiveAdd {K σ : Type*} [CommSemiring K]
    (c₁ c₂ : DepthFive.Circuit K σ) (hdeg : c₁.degree = c₂.degree) :
    (depthFiveAdd c₁ c₂ hdeg).size = c₁.size + c₂.size := by
  rw [depthFiveAdd, DepthFive.Circuit.size_ofFintype]
  simp only [Fintype.card_sum, Fintype.card_fin, DepthFive.Circuit.size]
  omega

private theorem polynomial_depthFiveAdd {K σ : Type*} [CommSemiring K] [Fintype σ]
    (c₁ c₂ : DepthFive.Circuit K σ) (hdeg : c₁.degree = c₂.degree) :
    (depthFiveAdd c₁ c₂ hdeg).polynomial = c₁.polynomial + c₂.polynomial := by
  rw [depthFiveAdd, DepthFive.Circuit.polynomial_ofFintype, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun t₁ _ => congrArg (C (c₁.outCoeff t₁) * ·) ?_
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fintype.sum_sum_type]
    simp only [map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  · refine Finset.sum_congr rfl fun t₂ _ => congrArg (C (c₂.outCoeff t₂) * ·) ?_
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fintype.sum_sum_type]
    simp only [map_zero, zero_mul, Finset.sum_const_zero, zero_add]
    rfl

end InternalHelpers

/-! ### Converting `SPFormula` of `productDepth ≤ 1` into `DepthThreeCircuit` -/

section SPFormulaToDepthThree

private theorem nodeCount_pos_of_spFormula {K : Type*} {N : ℕ} (F : SPFormula K N) :
    1 ≤ F.nodeCount := by
  cases F with
  | input i => exact le_rfl
  | gate op args => rw [Formula.nodeCount_gate]; omega

/-- Extract the linear coefficients and constant term of any `SPFormula` of product-depth `0`. -/
private def spFormulaToAffine {K : Type*} [CommRing K] {N : ℕ} :
    (F : SPFormula K N) → F.productDepth = 0 → (Fin N → K) × K
  | .input i, _ => (fun v => if v = i then 1 else 0, 0)
  | .gate (.const a) _, _ => (0, a)
  | .gate (.add _ c) args, hF =>
    have hargs : ∀ j, SPFormula.productDepth (args j) = 0 := fun j =>
      Nat.eq_zero_of_le_zero <|
        (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans
          hF.le
    (fun v => ∑ j, c j * (spFormulaToAffine (args j) (hargs j)).1 v,
     ∑ j, c j * (spFormulaToAffine (args j) (hargs j)).2)
  | .gate (.mul _) _, hF => absurd hF (Nat.succ_ne_zero _)

private theorem polynomial_spFormulaToAffine {K : Type*} [CommRing K] {N : ℕ}
    (F : SPFormula K N) (hF : F.productDepth = 0) :
    (∑ v : Fin N, C ((spFormulaToAffine F hF).1 v) * X v) + C ((spFormulaToAffine F hF).2) =
      F.polynomial := by
  induction F with
  | input i =>
    simp only [spFormulaToAffine, map_zero, add_zero, SPFormula.polynomial_input]
    rw [Finset.sum_eq_single i]
    · simp
    · intro v _ hvi; simp [hvi]
    · intro h; exact absurd (Finset.mem_univ i) h
  | gate op args ih =>
    cases op with
    | const a =>
      obtain rfl : args = Fin.elim0 := Subsingleton.elim _ _
      simp [spFormulaToAffine]
    | mul m => exact absurd hF (Nat.succ_ne_zero _)
    | add m c =>
      have hargs : ∀ j, SPFormula.productDepth (args j) = 0 := fun j =>
        Nat.eq_zero_of_le_zero <|
          (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans
            hF.le
      simp only [spFormulaToAffine, SPFormula.polynomial_add]
      have hlin :
          (∑ v : Fin N,
            C (∑ j : Fin m, c j * (spFormulaToAffine (args j) (hargs j)).1 v) * X v) =
          ∑ j : Fin m,
            C (c j) * ∑ v : Fin N, C ((spFormulaToAffine (args j) (hargs j)).1 v) * X v := by
        calc _ = ∑ v : Fin N, ∑ j : Fin m,
                C (c j) * (C ((spFormulaToAffine (args j) (hargs j)).1 v) * X v) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul, mul_assoc]
          _ = ∑ j : Fin m, ∑ v : Fin N,
                C (c j) * (C ((spFormulaToAffine (args j) (hargs j)).1 v) * X v) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      rw [hlin, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← mul_add, ih j (hargs j)]

/-- Construct a `DepthThreeTerm` of fan-in `1` computing an affine linear polynomial
`c₀ + ∑ i, coeff i * X i`. -/
private def termOfAffine {K σ : Type*} (coeff : σ → K) (c₀ : K) : DepthThreeTerm K σ where
  fanIn := 1
  term :=
    { coefficients := fun _ => coeff
      constants := fun _ => c₀ }

private theorem polynomial_termOfAffine {K σ : Type*} [CommRing K] [Fintype σ]
    (coeff : σ → K) (c₀ : K) :
    (termOfAffine coeff c₀).polynomial = (∑ i : σ, C (coeff i) * X i) + C c₀ := by
  rw [DepthThreeTerm.polynomial, termOfAffine, Cslib.Circuits.DepthThree.Term.polynomial,
    Fin.prod_univ_one]
  simp [smul_eq_C_mul]

/-- Scale a `DepthThreeTerm` by a scalar `a : K`. If `fanIn = 0`, introduce one constant factor `a`;
otherwise scale the `0`-th factor. -/
private def termSmul {K σ : Type*} [CommRing K] (a : K) (T : DepthThreeTerm K σ) :
    DepthThreeTerm K σ :=
  match T with
  | ⟨0, _⟩ => termOfAffine (fun _ => 0) a
  | ⟨d + 1, t⟩ =>
    { fanIn := d + 1
      term :=
        { coefficients :=
            Fin.cases (fun i => a * t.coefficients 0 i) (fun j => t.coefficients j.succ)
          constants := Fin.cases (a * t.constants 0) (fun j => t.constants j.succ) } }

private theorem polynomial_termSmul {K σ : Type*} [CommRing K] [Fintype σ]
    (a : K) (T : DepthThreeTerm K σ) :
    (termSmul a T).polynomial = C a * T.polynomial := by
  rcases T with ⟨_ | d, t⟩
  · rw [termSmul, polynomial_termOfAffine, DepthThreeTerm.polynomial,
      Cslib.Circuits.DepthThree.Term.polynomial]
    simp
  · rw [termSmul, DepthThreeTerm.polynomial, DepthThreeTerm.polynomial,
      Cslib.Circuits.DepthThree.Term.polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
    dsimp only
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    simp only [Fin.cases_zero, Fin.cases_succ, smul_eq_C_mul, map_mul, mul_add, Finset.mul_sum,
      mul_assoc]

/-- Convert any `SPFormula K N` of product-depth at most `1` into the canonical unrestricted
`DepthThreeCircuit K (Fin N)` (reusing `DepthThreeTerm` and `DepthThree.Term`). -/
private def toDepthThreeCircuit {K : Type*} [CommRing K] {N : ℕ} :
    (F : SPFormula K N) → F.productDepth ≤ 1 → DepthThreeCircuit K (Fin N)
  | .input i, _ => ⟨[termOfAffine (fun v => if v = i then 1 else 0) 0]⟩
  | .gate (.const a) _, _ => ⟨[termOfAffine 0 a]⟩
  | .gate (.add _ c) args, hF =>
    have hargs : ∀ j, SPFormula.productDepth (args j) ≤ 1 := fun j =>
      (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans hF
    ⟨(List.ofFn fun j =>
      (toDepthThreeCircuit (args j) (hargs j)).terms.map (termSmul (c j))).flatten⟩
  | .gate (.mul m) args, hF =>
    have hargs : ∀ j, SPFormula.productDepth (args j) = 0 := fun j => by
      have hsup : (Finset.univ.sup fun j => SPFormula.productDepth (args j)) = 0 := by
        change (Finset.univ.sup fun j => SPFormula.productDepth (args j)) + 1 ≤ 1 at hF
        omega
      exact Nat.eq_zero_of_le_zero <|
        (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans
          hsup.le
    ⟨[⟨m, ⟨fun j => (spFormulaToAffine (args j) (hargs j)).1,
           fun j => (spFormulaToAffine (args j) (hargs j)).2⟩⟩]⟩

private theorem max_one_fanIn_smul {K σ : Type*} [CommRing K] (a : K)
    (T : DepthThreeTerm K σ) : max 1 (termSmul a T).fanIn = max 1 T.fanIn := by
  rcases T with ⟨_ | d, t⟩ <;> rfl

private theorem polynomial_toDepthThreeCircuit {K : Type*} [CommRing K] {N : ℕ}
    (F : SPFormula K N) (hF : F.productDepth ≤ 1) :
    (toDepthThreeCircuit F hF).polynomial = F.polynomial := by
  induction F with
  | input i =>
    simp only [toDepthThreeCircuit, DepthThreeCircuit.polynomial, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, polynomial_termOfAffine, map_zero,
      SPFormula.polynomial_input]
    rw [Finset.sum_eq_single i]
    · simp
    · intro v _ hvi; simp [hvi]
    · intro h; exact absurd (Finset.mem_univ i) h
  | gate op args ih =>
    cases op with
    | const a =>
      obtain rfl : args = Fin.elim0 := Subsingleton.elim _ _
      simp [toDepthThreeCircuit, DepthThreeCircuit.polynomial, polynomial_termOfAffine]
    | add m c =>
      have hargs : ∀ j, SPFormula.productDepth (args j) ≤ 1 := fun j =>
        (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans hF
      simp only [toDepthThreeCircuit, DepthThreeCircuit.polynomial, SPFormula.polynomial_add]
      rw [list_sum_map_flatten, List.map_ofFn, list_sum_ofFn]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Function.comp_def]
      rw [List.map_map]
      have hscale :
          ((toDepthThreeCircuit (args j) (hargs j)).terms.map
            (DepthThreeTerm.polynomial ∘ termSmul (c j))).sum =
          C (c j) * (toDepthThreeCircuit (args j) (hargs j)).polynomial := by
        unfold DepthThreeCircuit.polynomial
        induction (toDepthThreeCircuit (args j) (hargs j)).terms with
        | nil => simp
        | cons t ts ih' =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply,
            polynomial_termSmul, ih', mul_add]
      rw [hscale, ih j (hargs j)]
    | mul m =>
      have hargs : ∀ j, SPFormula.productDepth (args j) = 0 := fun j => by
        have hsup : (Finset.univ.sup fun j => SPFormula.productDepth (args j)) = 0 := by
          change (Finset.univ.sup fun j => SPFormula.productDepth (args j)) + 1 ≤ 1 at hF
          omega
        exact Nat.eq_zero_of_le_zero <|
          (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans
            hsup.le
      simp only [toDepthThreeCircuit, DepthThreeCircuit.polynomial, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, DepthThreeTerm.polynomial,
        DepthThree.Term.polynomial, SPFormula.polynomial_mul, smul_eq_C_mul]
      refine Finset.prod_congr rfl fun j _ => polynomial_spFormulaToAffine (args j) (hargs j)

private theorem topFanIn_toDepthThreeCircuit_le {K : Type*} [CommRing K] {N : ℕ}
    (F : SPFormula K N) (hF : F.productDepth ≤ 1) :
    (toDepthThreeCircuit F hF).topFanIn ≤ F.nodeCount := by
  induction F with
  | input i => simp [toDepthThreeCircuit, DepthThreeCircuit.topFanIn]
  | gate op args ih =>
    cases op with
    | const a =>
      obtain rfl : args = Fin.elim0 := Subsingleton.elim _ _
      simp [toDepthThreeCircuit, DepthThreeCircuit.topFanIn]
    | mul m =>
      simp only [toDepthThreeCircuit, DepthThreeCircuit.topFanIn, List.length_cons,
        List.length_nil, zero_add, Formula.nodeCount_gate]
      omega
    | add m c =>
      have hargs : ∀ j, SPFormula.productDepth (args j) ≤ 1 := fun j =>
        (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans hF
      simp only [toDepthThreeCircuit, DepthThreeCircuit.topFanIn, Formula.nodeCount_gate,
        List.length_flatten, List.map_ofFn, Function.comp_def, List.length_map]
      rw [list_sum_ofFn]
      exact (Finset.sum_le_sum fun j _ => ih j (hargs j)).trans (Nat.le_succ _)

private theorem sum_max_one_fanIn_toDepthThreeCircuit_le {K : Type*} [CommRing K] {N : ℕ}
    (F : SPFormula K N) (hF : F.productDepth ≤ 1) :
    ((toDepthThreeCircuit F hF).terms.map fun T => max 1 T.fanIn).sum ≤ F.nodeCount := by
  induction F with
  | input i => simp [toDepthThreeCircuit, termOfAffine, Formula.nodeCount_input]
  | gate op args ih =>
    cases op with
    | const a =>
      obtain rfl : args = Fin.elim0 := Subsingleton.elim _ _
      simp [toDepthThreeCircuit, termOfAffine]
    | mul m =>
      simp only [toDepthThreeCircuit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Formula.nodeCount_gate]
      have hm : m ≤ ∑ j : Fin m, (args j).nodeCount := by
        calc m = ∑ _j : Fin m, 1 := by simp
          _ ≤ ∑ j : Fin m, (args j).nodeCount :=
              Finset.sum_le_sum fun j _ => nodeCount_pos_of_spFormula (args j)
      exact max_le (Nat.le_add_left 1 _) (hm.trans (Nat.le_add_right _ 1))
    | add m c =>
      have hargs : ∀ j, SPFormula.productDepth (args j) ≤ 1 := fun j =>
        (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans hF
      simp only [toDepthThreeCircuit, Formula.nodeCount_gate]
      rw [list_sum_map_flatten, List.map_ofFn, list_sum_ofFn]
      refine (Finset.sum_le_sum fun j _ => ?_).trans (Nat.le_succ _)
      dsimp only [Function.comp_def]
      rw [List.map_map]
      have hcongr :
          ((toDepthThreeCircuit (args j) (hargs j)).terms.map
            ((fun T : DepthThreeTerm K (Fin N) => max 1 T.fanIn) ∘
              termSmul (c j))).sum =
          ((toDepthThreeCircuit (args j) (hargs j)).terms.map fun T => max 1 T.fanIn).sum := by
        congr 1
        refine List.map_congr_left fun T _ => max_one_fanIn_smul (c j) T
      rw [hcongr]
      exact ih j (hargs j)

private theorem sum_fanIn_toDepthThreeCircuit_le {K : Type*} [CommRing K] {N : ℕ}
    (F : SPFormula K N) (hF : F.productDepth ≤ 1) :
    ((toDepthThreeCircuit F hF).terms.map DepthThreeTerm.fanIn).sum ≤ F.nodeCount := by
  have hle : ((toDepthThreeCircuit F hF).terms.map DepthThreeTerm.fanIn).sum ≤
      ((toDepthThreeCircuit F hF).terms.map fun T => max 1 T.fanIn).sum := by
    induction (toDepthThreeCircuit F hF).terms with
    | nil => simp
    | cons T ts ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (le_max_right 1 T.fanIn) ih
  exact hle.trans (sum_max_one_fanIn_toDepthThreeCircuit_le F hF)

/-- Rename variables of a `DepthThreeTerm` along `e : Fin N → σ`, preserving product fan-in. -/
private def termRename {K σ : Type*} [CommRing K] [DecidableEq σ] {N : ℕ}
    (e : Fin N → σ) (T : DepthThreeTerm K (Fin N)) : DepthThreeTerm K σ where
  fanIn := T.fanIn
  term :=
    { coefficients := fun j u => ∑ i : Fin N, if e i = u then T.term.coefficients j i else 0
      constants := T.term.constants }

private theorem polynomial_termRename {K σ : Type*} [CommRing K] [Fintype σ] [DecidableEq σ]
    {N : ℕ} (e : Fin N → σ) (T : DepthThreeTerm K (Fin N)) :
    (termRename e T).polynomial = MvPolynomial.rename e T.polynomial := by
  rw [termRename, DepthThreeTerm.polynomial, DepthThreeTerm.polynomial,
    Cslib.Circuits.DepthThree.Term.polynomial, Cslib.Circuits.DepthThree.Term.polynomial, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [smul_eq_C_mul, map_add, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  congr 1
  calc ∑ u : σ, (∑ i : Fin N, C (if e i = u then T.term.coefficients j i else 0)) * X u
      = ∑ u : σ, ∑ i : Fin N, if e i = u then C (T.term.coefficients j i) * X u else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = ∑ i : Fin N, ∑ u : σ, if e i = u then C (T.term.coefficients j i) * X u else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin N, C (T.term.coefficients j i) * X (e i) := by
        refine Finset.sum_congr rfl fun i _ => by simp

/-- Rename variables of a `DepthThreeCircuit` along `e : Fin N → σ`, preserving `topFanIn` and
every term's `fanIn`. -/
private def circuitRename {K σ : Type*} [CommRing K] [DecidableEq σ] {N : ℕ}
    (e : Fin N → σ) (D : DepthThreeCircuit K (Fin N)) : DepthThreeCircuit K σ where
  terms := D.terms.map (termRename e)

private theorem topFanIn_circuitRename {K σ : Type*} [CommRing K] [DecidableEq σ] {N : ℕ}
    (e : Fin N → σ) (D : DepthThreeCircuit K (Fin N)) :
    (circuitRename e D).topFanIn = D.topFanIn := by
  simp [circuitRename, DepthThreeCircuit.topFanIn]

private theorem polynomial_circuitRename {K σ : Type*} [CommRing K] [Fintype σ]
    [DecidableEq σ] {N : ℕ} (e : Fin N → σ) (D : DepthThreeCircuit K (Fin N)) :
    (circuitRename e D).polynomial = MvPolynomial.rename e D.polynomial := by
  simp [circuitRename, DepthThreeCircuit.polynomial, List.map_map, Function.comp_def,
    map_list_sum, polynomial_termRename]

end SPFormulaToDepthThree

/-! ### Compiling `DepthThreeTerm`, `DepthThreeCircuit`, and `SPFormula` to depth-five circuits -/

section HomogenizeCompiler

/-- Extract a concrete list of parts representing a partition `μ : Nat.Partition k`. -/
private noncomputable def partList {k : ℕ} (μ : Nat.Partition k) : List ℕ :=
  μ.parts.out

private theorem partList_coe {k : ℕ} (μ : Nat.Partition k) :
    (partList μ : Multiset ℕ) = μ.parts :=
  Quot.out_eq μ.parts

private theorem partList_sum {k : ℕ} (μ : Nat.Partition k) :
    (partList μ).sum = k := by
  rw [← Multiset.sum_coe, partList_coe, μ.parts_sum]

private theorem partList_get_pos {k : ℕ} (μ : Nat.Partition k) (a : Fin (partList μ).length) :
    0 < (partList μ)[a] := by
  have hmem : (partList μ)[a] ∈ μ.parts := by
    rw [← partList_coe]
    exact Multiset.mem_coe.mpr (List.getElem_mem a.isLt)
  exact μ.parts_pos hmem

private theorem partList_get_le {k : ℕ} (μ : Nat.Partition k) (a : Fin (partList μ).length) :
    (partList μ)[a] ≤ k := by
  have hmem : (partList μ)[a] ∈ μ.parts := by
    rw [← partList_coe]
    exact Multiset.mem_coe.mpr (List.getElem_mem a.isLt)
  exact μ.le_of_mem_parts hmem

private theorem prod_partList {R : Type*} [CommMonoid R] {k : ℕ} (μ : Nat.Partition k)
    (f : ℕ → R) :
    (∏ a : Fin (partList μ).length, f ((partList μ)[a])) = (μ.parts.map f).prod := by
  rw [← partList_coe, Multiset.map_coe, Multiset.prod_coe, list_map_prod_eq_fin_prod]

private theorem partList_pred_lt {k : ℕ} (μ : Nat.Partition k) (b : Fin (partList μ).length) :
    (partList μ)[b] - 1 < k := by
  have hpos := partList_get_pos μ b
  have hle := partList_get_le μ b
  omega

/-- Build the homogeneous depth-five circuit via `DepthFive.Circuit.ofFintype` for a single
`DepthThreeTerm` whose zero-constant factor set `Z` has cardinality `≤ d`. -/
private noncomputable def homogenizeTermAux {K σ : Type*} [Field K] [DecidableEq K]
    (T : DepthThreeTerm K σ) (d : ℕ)
    (hrd : (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0).card ≤ d) :
    DepthFive.Circuit K σ :=
  let Z : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j = 0
  let NZ : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j ≠ 0
  let k : ℕ := d - Fintype.card Z
  let eZ : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
  DepthFive.Circuit.ofFintype
    (L := Unit ⊕ (NZ × Fin k))
    (M := Unit ⊕ Fin k)
    (U := Nat.Partition k)
    d
    (fun | .inl () => Fintype.card Z | .inr (_, q) => q.val + 1)
    (fun | .inl () => fun a => T.term.coefficients (eZ a).val
         | .inr (j, _) => fun _ => T.term.coefficients j.val)
    (fun | .inl () => Fintype.card Z | .inr q => q.val + 1)
    (fun | .inl (), .inl () => 1
         | .inr q, .inr (j, q') => if q' = q then (T.term.constants j.val)⁻¹ ^ (q.val + 1) else 0
         | _, _ => 0)
    (fun m l hne => by
      cases m with
      | inl u =>
        cases u; cases l with
        | inl u' => cases u'; rfl
        | inr _ => exact absurd rfl hne
      | inr q =>
        cases l with
        | inl u' => cases u'; exact absurd rfl hne
        | inr p =>
          rcases p with ⟨j, q'⟩
          dsimp only at hne ⊢
          split_ifs at hne with hqq
          · rw [hqq]
          · exact absurd rfl hne)
    (fun μ => (partList μ).length + 1)
    (fun μ =>
      Fin.cases (motive := fun _ => Unit ⊕ Fin k) (.inl ())
        (fun b => .inr ⟨(partList μ)[b] - 1, partList_pred_lt μ b⟩))
    (fun μ => (∏ j : NZ, T.term.constants j.val) * newtonCoeff K μ)
    (fun μ _ => by
      rw [Fin.sum_univ_succ, Fin.cases_zero]
      have hrest :
          ∑ b : Fin (partList μ).length,
            ((fun | Sum.inl () => Fintype.card Z | Sum.inr (q : Fin k) => q.val + 1)
              (Fin.cases (motive := fun _ => Unit ⊕ Fin k) (.inl ())
                (fun b => .inr ⟨(partList μ)[b] - 1, partList_pred_lt μ b⟩) b.succ)) =
          ∑ b : Fin (partList μ).length, (partList μ)[b] := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fin.cases_succ]
        have hpos := partList_get_pos μ b
        dsimp only
        omega
      rw [hrest, ← list_sum_eq_fin_sum, partList_sum μ]
      have hcard : Fintype.card Z ≤ d := by
        rw [Fintype.card_coe]
        exact hrd
      dsimp only [k]
      omega)

/-- Factor `T.polynomial` into its zero-constant linear factors `Z` and nonzero-constant affine
factors `NZ`, recording that the zero-constant product is homogeneous of degree `|Z|`. -/
private theorem depthThreeTerm_polynomial_split {K σ : Type*} [CommRing K] [DecidableEq K]
    [Fintype σ] (T : DepthThreeTerm K σ) :
    let Z : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j = 0
    let NZ : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j ≠ 0
    let linPoly : Fin T.fanIn → MvPolynomial σ K := fun j =>
      ∑ v : σ, C (T.term.coefficients j v) * X v
    T.polynomial =
        (∏ j : Z, linPoly j.val) * (∏ j ∈ NZ, (linPoly j + C (T.term.constants j))) ∧
      (∏ j : Z, linPoly j.val).IsHomogeneous (Fintype.card Z) := by
  intro Z NZ linPoly
  refine ⟨?_, ?_⟩
  · rw [DepthThreeTerm.polynomial, DepthThree.Term.polynomial]
    have hsmul : ∀ i : Fin T.fanIn,
        (∑ v : σ, T.term.coefficients i v • X v + C (T.term.constants i)) =
          linPoly i + C (T.term.constants i) := fun i => by simp [linPoly, smul_eq_C_mul]
    simp_rw [hsmul]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin T.fanIn => T.term.constants j = 0)
      (fun i => linPoly i + C (T.term.constants i))]
    congr 1
    rw [← Finset.prod_coe_sort Z]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [(Finset.mem_filter.mp j.property).2]
  · simpa using IsHomogeneous.prod (Finset.univ : Finset Z)
      (fun j => linPoly j.val) (fun _ => 1) fun j _ =>
        IsHomogeneous.sum _ _ _ fun v _ => isHomogeneous_C_mul_X (T.term.coefficients j.val v) v

private theorem polynomial_homogenizeTermAux {K σ : Type*} [Field K] [CharZero K] [DecidableEq K]
    [Fintype σ] (T : DepthThreeTerm K σ) (d : ℕ)
    (hrd : (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0).card ≤ d) :
    (homogenizeTermAux T d hrd).polynomial = homogeneousComponent d T.polynomial := by
  let Z : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j = 0
  let NZ : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j ≠ 0
  let k : ℕ := d - Fintype.card Z
  let linPoly : Fin T.fanIn → MvPolynomial σ K := fun j =>
    ∑ v : σ, C (T.term.coefficients j v) * X v
  let g : NZ → MvPolynomial σ K := fun j => C (T.term.constants j.val)⁻¹ * linPoly j.val
  have hhrd : Fintype.card Z ≤ d := (Fintype.card_coe Z).symm ▸ hrd
  let lDeg : Unit ⊕ (NZ × Fin k) → ℕ :=
    fun | .inl () => Fintype.card Z | .inr (_, q) => q.val + 1
  let lForms : (l : Unit ⊕ (NZ × Fin k)) → Fin (lDeg l) → σ → K :=
    fun | .inl () => fun a => T.term.coefficients ((Fintype.equivFin Z).symm a).val
        | .inr (j, _) => fun _ => T.term.coefficients j.val
  let mCoeff : (Unit ⊕ Fin k) → (Unit ⊕ (NZ × Fin k)) → K :=
    fun | .inl (), .inl () => 1
        | .inr q, .inr (j, q') => if q' = q then (T.term.constants j.val)⁻¹ ^ (q.val + 1) else 0
        | _, _ => 0
  have hlhs : (homogenizeTermAux T d hrd).polynomial =
      C (∏ j : NZ, T.term.constants j.val) * (∏ j : Z, linPoly j.val) *
        (Finset.univ.val.map g).esymm k := by
    rw [homogenizeTermAux, DepthFive.Circuit.polynomial_ofFintype,
      multiset_esymm_eq_sum_partition (K := K) g k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Fin.prod_univ_succ, Fin.cases_zero]
    have h0 :
        (∑ l : Unit ⊕ (NZ × Fin k),
          C (mCoeff (.inl ()) l) * ∏ b : Fin (lDeg l), ∑ v : σ, C (lForms l b v) * X v) =
        ∏ j : Z, linPoly j.val := by
      rw [Fintype.sum_sum_type]
      simp only [mCoeff, lDeg, lForms, Fintype.sum_unique, map_one, one_mul, map_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      exact Fintype.prod_equiv (Fintype.equivFin Z).symm _ (fun j : Z => linPoly j.val) fun _ => rfl
    have hrest :
        (∏ b : Fin (partList μ).length,
          ∑ l : Unit ⊕ (NZ × Fin k),
            C (mCoeff
                (Fin.cases (motive := fun _ => Unit ⊕ Fin k) (.inl ())
                  (fun b => .inr ⟨(partList μ)[b] - 1, partList_pred_lt μ b⟩) b.succ) l) *
              ∏ c : Fin (lDeg l), ∑ v : σ, C (lForms l c v) * X v) =
        (μ.parts.map fun q => ∑ j : NZ, g j ^ q).prod := by
      rw [← prod_partList μ (fun q => ∑ j : NZ, g j ^ q)]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [Fin.cases_succ, Fintype.sum_sum_type]
      simp only [mCoeff, Fintype.sum_unique, map_zero, zero_mul, zero_add]
      rw [Fintype.sum_prod_type]
      have hpos := partList_get_pos μ b
      set q : Fin k := ⟨(partList μ)[b] - 1, partList_pred_lt μ b⟩
      have hq : q.val + 1 = (partList μ)[b] := by simp only [q]; omega
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single q _ (fun h => absurd (Finset.mem_univ q) h)]
      · simp only [lDeg, lForms, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hq, map_pow, ← mul_pow]
      · intro q' _ hne; simp [hne]
    change C ((∏ j : NZ, T.term.constants j.val) * newtonCoeff K μ) * _ = _
    rw [h0, hrest, map_mul, algebraMap_eq]
    ring
  obtain ⟨hsplit, hZ_hom⟩ := depthThreeTerm_polynomial_split T
  have hNZ : (∏ j ∈ NZ, (linPoly j + C (T.term.constants j))) =
      C (∏ j : NZ, T.term.constants j.val) * ∏ j : NZ, (1 + g j) := by
    rw [← Finset.prod_coe_sort NZ, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hne : T.term.constants j.val ≠ 0 := (Finset.mem_filter.mp j.property).2
    simp only [g]
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul, add_comm]
  have hg_hom : ∀ j : NZ, (g j).IsHomogeneous 1 := fun j =>
    (IsHomogeneous.sum _ _ _ fun v _ =>
      isHomogeneous_C_mul_X (T.term.coefficients j.val v) v).C_mul _
  rw [hlhs, hsplit, hNZ, homogeneousComponent_mul_of_isHomogeneous_ge hZ_hom hhrd,
    homogeneousComponent_C_mul, homogeneousComponent_prod_one_add hg_hom k]
  ring

open scoped Classical in
/-- Compile a single `DepthThreeTerm` into a syntactically homogeneous `DepthFive.Circuit`
computing its degree-`d` homogeneous component. -/
noncomputable def homogenizeDepthThreeTerm {K σ : Type*} [Field K] (T : DepthThreeTerm K σ)
    (d : ℕ) : DepthFive.Circuit K σ :=
  if h : (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0).card ≤ d then
    homogenizeTermAux T d h
  else depthFiveZero K σ d

@[simp] theorem degree_homogenizeDepthThreeTerm {K σ : Type*} [Field K] (T : DepthThreeTerm K σ)
    (d : ℕ) : (homogenizeDepthThreeTerm T d).degree = d := by
  classical
  unfold homogenizeDepthThreeTerm
  split_ifs <;> rfl

theorem polynomial_homogenizeDepthThreeTerm {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    (T : DepthThreeTerm K σ) (d : ℕ) :
    (homogenizeDepthThreeTerm T d).polynomial = homogeneousComponent d T.polynomial := by
  classical
  unfold homogenizeDepthThreeTerm
  split_ifs with h
  · exact polynomial_homogenizeTermAux T d h
  · rw [polynomial_depthFiveZero]
    obtain ⟨hsplit, hZ_hom⟩ := depthThreeTerm_polynomial_split T
    have hlt : d < Fintype.card
        (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0) := by
      rw [Fintype.card_coe]; omega
    rw [hsplit, homogeneousComponent_mul_of_isHomogeneous_lt hZ_hom hlt]

theorem size_homogenizeDepthThreeTerm_le {K σ : Type*} [Field K] (T : DepthThreeTerm K σ)
    (d : ℕ) :
    (homogenizeDepthThreeTerm T d).size ≤
      2 + d + T.fanIn * d + Fintype.card (Nat.Partition d) := by
  classical
  unfold homogenizeDepthThreeTerm
  split_ifs with h
  · rw [homogenizeTermAux, DepthFive.Circuit.size_ofFintype]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe]
    have hNZ_le : (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j ≠ 0).card ≤
        T.fanIn := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin T.fanIn))
        (fun j => T.term.constants j ≠ 0)
    have hk_le : d - (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0).card ≤ d :=
      Nat.sub_le d _
    have hmul :
        (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j ≠ 0).card *
          (d - (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0).card) ≤
        T.fanIn * d :=
      Nat.mul_le_mul hNZ_le hk_le
    have hpart :
        Fintype.card (Nat.Partition
          (d - (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0).card)) ≤
          Fintype.card (Nat.Partition d) :=
      Cslib.card_partition_mono hk_le
    omega
  · rw [size_depthFiveZero]
    exact Nat.zero_le _

/-- Auxiliary recursive compiler returning both the circuit and its degree proof. -/
private noncomputable def homogenizeTermListAux {K σ : Type*} [Field K] :
    List (DepthThreeTerm K σ) → (d : ℕ) → { c : DepthFive.Circuit K σ // c.degree = d }
  | [], d => ⟨depthFiveZero K σ d, degree_depthFiveZero K σ d⟩
  | T :: rest, d =>
    let restC := homogenizeTermListAux rest d
    ⟨depthFiveAdd (homogenizeDepthThreeTerm T d) restC.val
      ((degree_homogenizeDepthThreeTerm T d).trans restC.property.symm),
      (degree_depthFiveAdd _ _ _).trans (degree_homogenizeDepthThreeTerm T d)⟩

/-- Compile an unrestricted `DepthThreeCircuit K σ` into a syntactically homogeneous
`DepthFive.Circuit K σ` computing the degree-`d` homogeneous component of `D.polynomial`. -/
noncomputable def homogenizeDepthThreeCircuit {K σ : Type*} [Field K]
    (D : DepthThreeCircuit K σ) (d : ℕ) : DepthFive.Circuit K σ :=
  (homogenizeTermListAux D.terms d).val

@[simp] theorem degree_homogenizeDepthThreeCircuit {K σ : Type*} [Field K]
    (D : DepthThreeCircuit K σ) (d : ℕ) :
    (homogenizeDepthThreeCircuit D d).degree = d :=
  (homogenizeTermListAux D.terms d).property

theorem polynomial_homogenizeDepthThreeCircuit {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    (D : DepthThreeCircuit K σ) (d : ℕ) :
    (homogenizeDepthThreeCircuit D d).polynomial = homogeneousComponent d D.polynomial := by
  rcases D with ⟨terms⟩
  unfold homogenizeDepthThreeCircuit DepthThreeCircuit.polynomial
  induction terms with
  | nil => simp [homogenizeTermListAux, polynomial_depthFiveZero]
  | cons T rest ih =>
    simp only [homogenizeTermListAux, polynomial_depthFiveAdd, List.map_cons, List.sum_cons,
      map_add, polynomial_homogenizeDepthThreeTerm]
    exact congrArg (homogeneousComponent d T.polynomial + ·) ih

theorem size_homogenizeDepthThreeCircuit_le {K σ : Type*} [Field K]
    (D : DepthThreeCircuit K σ) (d : ℕ) :
    (homogenizeDepthThreeCircuit D d).size ≤
      D.topFanIn * (2 + d + Fintype.card (Nat.Partition d)) +
        (D.terms.map DepthThreeTerm.fanIn).sum * d := by
  rcases D with ⟨terms⟩
  unfold homogenizeDepthThreeCircuit DepthThreeCircuit.topFanIn
  induction terms with
  | nil => simp [homogenizeTermListAux, size_depthFiveZero]
  | cons T rest ih =>
    simp only [homogenizeTermListAux, size_depthFiveAdd, List.length_cons, List.map_cons,
      List.sum_cons]
    dsimp only at ih
    have hT := size_homogenizeDepthThreeTerm_le T d
    have h1 : (rest.length + 1) * (2 + d + Fintype.card (Nat.Partition d)) =
        rest.length * (2 + d + Fintype.card (Nat.Partition d)) +
          (2 + d + Fintype.card (Nat.Partition d)) := by ring
    have h2 : (T.fanIn + (rest.map DepthThreeTerm.fanIn).sum) * d =
        T.fanIn * d + (rest.map DepthThreeTerm.fanIn).sum * d := by ring
    omega

/-- **Newton–Girard homogenization of non-homogeneous `ΣΠΣ` formulas:** compile any
`F : SPFormula K N` of product-depth at most `1`, with variables renamed along `e : Fin N → σ`,
into a syntactically homogeneous depth-five circuit of formal degree `d` computing
`homogeneousComponent d (rename e F.polynomial)`. -/
noncomputable def homogenizeSPFormula {K σ : Type*} [Field K] [DecidableEq σ] {N : ℕ}
    (e : Fin N → σ) (F : SPFormula K N) (hF : F.productDepth ≤ 1) (d : ℕ) :
    DepthFive.Circuit K σ :=
  homogenizeDepthThreeCircuit (circuitRename e (toDepthThreeCircuit F hF)) d

@[simp] theorem degree_homogenizeSPFormula {K σ : Type*} [Field K] [DecidableEq σ] {N : ℕ}
    (e : Fin N → σ) (F : SPFormula K N) (hF : F.productDepth ≤ 1) (d : ℕ) :
    (homogenizeSPFormula e F hF d).degree = d :=
  degree_homogenizeDepthThreeCircuit _ d

/-- The homogenized depth-five circuit computes the degree-`d` homogeneous component of
`rename e F.polynomial`. -/
theorem polynomial_homogenizeSPFormula {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    [DecidableEq σ] {N : ℕ} (e : Fin N → σ) (F : SPFormula K N) (hF : F.productDepth ≤ 1)
    (d : ℕ) :
    (homogenizeSPFormula e F hF d).polynomial =
      homogeneousComponent d (MvPolynomial.rename e F.polynomial) := by
  rw [homogenizeSPFormula, polynomial_homogenizeDepthThreeCircuit, polynomial_circuitRename,
    polynomial_toDepthThreeCircuit F hF]

/-- When `rename e F.polynomial` is already homogeneous of degree `d`, the homogenized depth-five
circuit computes `rename e F.polynomial` exactly. -/
theorem polynomial_homogenizeSPFormula_of_isHomogeneous {K σ : Type*} [Field K] [CharZero K]
    [Fintype σ] [DecidableEq σ] {N : ℕ} (e : Fin N → σ) (F : SPFormula K N)
    (hF : F.productDepth ≤ 1) {d : ℕ}
    (hhom : (MvPolynomial.rename e F.polynomial).IsHomogeneous d) :
    (homogenizeSPFormula e F hF d).polynomial = MvPolynomial.rename e F.polynomial := by
  rw [polynomial_homogenizeSPFormula, homogeneousComponent_eq_self hhom]

/-- **Linear-in-`nodeCount` gate-count bound for Newton–Girard homogenization:**
`(homogenizeSPFormula e F hF d).size ≤ (2 * d + 2 + p(d)) * F.nodeCount`. -/
theorem size_homogenizeSPFormula_le {K σ : Type*} [Field K] [DecidableEq σ] {N : ℕ}
    (e : Fin N → σ) (F : SPFormula K N) (hF : F.productDepth ≤ 1) (d : ℕ) :
    (homogenizeSPFormula e F hF d).size ≤
      (2 * d + 2 + Fintype.card (Nat.Partition d)) * F.nodeCount := by
  rw [homogenizeSPFormula]
  have h1 := size_homogenizeDepthThreeCircuit_le
    (circuitRename e (toDepthThreeCircuit F hF)) d
  rw [topFanIn_circuitRename] at h1
  have hfan :
      ((circuitRename e (toDepthThreeCircuit F hF)).terms.map DepthThreeTerm.fanIn).sum =
      ((toDepthThreeCircuit F hF).terms.map DepthThreeTerm.fanIn).sum := by
    simp [circuitRename, List.map_map, Function.comp_def, termRename]
  rw [hfan] at h1
  have hlen := topFanIn_toDepthThreeCircuit_le F hF
  have hfac := sum_fanIn_toDepthThreeCircuit_le F hF
  have h2 : (toDepthThreeCircuit F hF).topFanIn * (2 + d + Fintype.card (Nat.Partition d)) ≤
      F.nodeCount * (2 + d + Fintype.card (Nat.Partition d)) :=
    Nat.mul_le_mul_right _ hlen
  have h3 : ((toDepthThreeCircuit F hF).terms.map DepthThreeTerm.fanIn).sum * d ≤
      F.nodeCount * d :=
    Nat.mul_le_mul_right _ hfac
  have h4 : F.nodeCount * (2 + d + Fintype.card (Nat.Partition d)) + F.nodeCount * d =
      (2 * d + 2 + Fintype.card (Nat.Partition d)) * F.nodeCount := by ring
  omega

end HomogenizeCompiler

end Cslib.Circuits.DepthThree
