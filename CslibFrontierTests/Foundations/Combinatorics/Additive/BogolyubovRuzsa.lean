/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa
public import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa.AlmostPeriodicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# External Subsystem Witnesses for `BogolyubovRuzsa`

Strict external `module` tests (zero `import all`) exercising the public API, scoped `simp`/`grind`
rewrites and explicit constants, and boundary / non-vacuity regimes across all five merged modules
(`AlmostPeriodicity`, `LargeSpectrum`, `Sifting`, `Modeling`, and `BogolyubovRuzsa`):

1. Scoped `grind`/`simp` witnesses for all five explicit power-of-2 constants and core normal-form
   lemmas (`convProb`, `empConv`, `zmod2Char`, `subspaceFinset`, `largeSpecZMod2`, `siftedSet`),
   `n = 0` and `α = 1` boundaries (`sanders_bogolyubov_ruzsa_dense`,
   `sanders_approximate_bogolyubov_f2`, `sanders_bogolyubov_ruzsa_bool`), plus a concrete
   non-subspace 4-element subset `A ⊆ Fin 3 → ZMod 2` witnessing `V ⊆ 4 • A` with explicit
   representation counts (`subspace_subset_four_nsmul_of_coset_density_gt_half`), dense/doubling
   Bogolyubov-Ruzsa, and QPFR coset cover.
2. Sharpness of Chang's lemma on every codimension-`k` coordinate subspace of `Fin 3 → ZMod 2`
   (`k ≤ 3`): all `2 ^ k` dual frequencies attain `|𝔼 x ∈ W, zmod2Char r x| = 1`, equal
   `largeSpecZMod2 (subspaceFinset W) 1`, and span a subspace of dimension `k`.
3. Strict linear Freiman 8-modeling compression (`M.dim = 2 < 4`) and order-8 local-to-global
   subspace pullback on a proper 2-dimensional subspace of `Fin 4 → ZMod 2`.
4. Concrete small-group non-vacuity witnesses for Croot-Sisask `L^2`, global `L^(2q)`, and `L^1`
   telescoped almost-periodicity on `ZMod 4`, Sanders Proposition 4.1 and Lovett near-invariant
   sets on `ZMod 5`, and Kelley-Meka counting sifting on `A = {0, 1, 2} ⊆ ZMod 5` (forcing
   `19 / 18 ≤ |A'|`, hence `2 ≤ |A'|`, with nontrivial difference penalty `f`).

## References

* Directly tests `CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa` and its
  submodules `AlmostPeriodicity`, `LargeSpectrum`, `Sifting`, and `Modeling` (authored by Samuel
  Schlesinger), with transitive reuse of `ZModSpace` / `DotProductOrthogonal` (Christian
  Reitwiessner and Samuel Schlesinger), `DiffRep` (Edward Lockhart and Samuel Schlesinger),
  `BalogSzemerediGowers` (Edward Lockhart), `PiFinset` (Anthropic, PBC, Aviv Bar Natan, and Samuel
  Schlesinger), and `Subspace` / `LevelWeight` / `LpNorm` / `Expect` (Vincent Liew and Samuel
  Schlesinger).
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.Additive.BogolyubovRuzsa

open Cslib.Combinatorics.Additive Cslib.Combinatorics.Additive.BogolyubovRuzsa Finset Module
open scoped BigOperators Pointwise Cslib.Combinatorics.Additive.BogolyubovRuzsa

/-! ### 1. Scoped `simp`/`grind` API, `n = 0`/`α = 1` boundaries, and `𝔽₂³` `V ⊆ 4A` witnesses -/

/-- Scoped `grind` resolves all five explicit Bogolyubov-Ruzsa power-of-2 constants from an
external `module` without `import all`. -/
theorem explicit_constants_grind_witness :
    sandersApproxBogolyubovConst = 2 ^ 18 ∧
      sandersBogolyubovDenseConst = 2 ^ 22 ∧
      sandersBogolyubovDoublingConst = 2 ^ 38 ∧
      sandersQPFRConst = 2 ^ 39 ∧
      sandersBSGConst = 2 ^ 54 := by
  grind

/-- Scoped `simp` and `grind` normal-form witness exercising core `@[simp, scoped grind =]` API
equations across `AlmostPeriodicity`, `LargeSpectrum`, `Sifting`, and `Modeling` from an external
`module` (both `simp` and scoped `grind` are exercised). -/
theorem scoped_api_simp_grind_witness (f : ZMod 4 → ℝ) (a x : ZMod 4)
    (r y : Fin 3 → ZMod 2) (V : Submodule (ZMod 2) (Fin 3 → ZMod 2))
    (A : Finset (ZMod 5)) (s : Fin 1 → ZMod 5) (z : ZMod 5) :
    (convProb (∅ : Finset (ZMod 4)) f x = 0 ∧
      empConv (Fin.elim0 : Fin 0 → ZMod 4) f x = 0) ∧
      (convProb ({a} : Finset (ZMod 4)) f x = f (x - a) ∧
        zmod2Char 0 y = 1 ∧
        zmod2Char r y * zmod2Char r y = 1 ∧
        largeSpecZMod2 (∅ : Finset (Fin 3 → ZMod 2)) 1 = ∅ ∧
        subspaceFinset V - subspaceFinset V = subspaceFinset V ∧
        (z ∈ siftedSet A s ↔ z ∈ A ∧ ∀ i : Fin 1, z - s i ∈ A)) :=
  ⟨by simp, by grind⟩

/-- `n = 0` boundary witness: on `Fin 0 → ZMod 2` (`α = 1`), `sanders_bogolyubov_ruzsa_dense`
returns `V` with `subspaceFinset V = Finset.univ ⊆ 4 • univ` and `finrank = 0`. -/
theorem bogolyubov_n_zero_boundary :
    ∃ V : Submodule (ZMod 2) (Fin 0 → ZMod 2),
      subspaceFinset V = Finset.univ ∧
      subspaceFinset V ⊆ 4 • (Finset.univ : Finset (Fin 0 → ZMod 2)) ∧
      Module.finrank (ZMod 2) V = 0 := by
  obtain ⟨V, hsub, _⟩ :=
    sanders_bogolyubov_ruzsa_dense (A := (Finset.univ : Finset (Fin 0 → ZMod 2))) (α := 1)
      one_pos (by simp)
  have hfin : Module.finrank (ZMod 2) V = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using Submodule.finrank_le V)
  have huniv : subspaceFinset V = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [card_subspaceFinset, hfin])
  exact ⟨V, huniv, hsub, hfin⟩

/-- `α = 1` boundary witness on `Fin 3 → ZMod 2` and `Fin 3 → Bool` for dense Bogolyubov-Ruzsa and
approximate Bogolyubov invariance. -/
theorem bogolyubov_alpha_one_boundary :
    (∃ V : Submodule (ZMod 2) (Fin 3 → ZMod 2),
      subspaceFinset V ⊆ 4 • (Finset.univ : Finset (Fin 3 → ZMod 2)) ∧
      ((3 - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤
        sandersBogolyubovDenseConst * (Real.logb 2 (2 / (1 : ℝ))) ^ 4) ∧
    (∃ (V : Submodule (ZMod 2) (Fin 3 → ZMod 2)) (b : Fin 3 → ZMod 2),
      ((3 - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤
        sandersApproxBogolyubovConst * (1 / 2 : ℝ)⁻¹ ^ 2 * (Real.logb 2 (2 / (1 : ℝ))) ^ 4 ∧
      (1 - (1 / 2 : ℝ)) * ((subspaceFinset V).card : ℝ) ≤
        (((b +ᵥ subspaceFinset V) ∩
          ((Finset.univ : Finset (Fin 3 → ZMod 2)) + Finset.univ)).card : ℝ)) ∧
    (∃ V : Submodule Bool (Fin 3 → Bool),
      (∀ v ∈ V, v ∈ (4 : ℕ) • (Finset.univ : Finset (Fin 3 → Bool))) ∧
      ((3 - Module.finrank Bool V : ℕ) : ℝ) ≤
        sandersBogolyubovDenseConst * (Real.logb 2 (2 / (1 : ℝ))) ^ 4) := by
  have h1 : (1 : ℝ) * (2 : ℝ) ^ Fintype.card (Fin 3) ≤
      ((Finset.univ : Finset (Fin 3 → ZMod 2)).card : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
      Nat.cast_ofNat, one_mul, le_rfl]
  have h1B : (1 : ℝ) * (2 : ℝ) ^ Fintype.card (Fin 3) ≤
      ((Finset.univ : Finset (Fin 3 → Bool)).card : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat, one_mul, le_rfl]
  exact ⟨sanders_bogolyubov_ruzsa_dense one_pos h1,
    sanders_approximate_bogolyubov_f2 one_pos h1 (τ := 1 / 2) (by norm_num),
    sanders_bogolyubov_ruzsa_bool one_pos h1B⟩

/-- Concrete 4-element non-subspace subset `{0, e₀, e₁, e₂} ⊆ Fin 3 → ZMod 2`. -/
def f23BasisPlusZero : Finset (Fin 3 → ZMod 2) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}

/-- Concrete 2-dimensional coordinate subspace `{x : Fin 3 → ZMod 2 | x 2 = 0}`. -/
def f23Plane : Submodule (ZMod 2) (Fin 3 → ZMod 2) where
  carrier := {x | x 2 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a 2 + b 2 = 0
    rw [show a 2 = 0 from ha, show b 2 = 0 from hb, add_zero]
  smul_mem' c {a} ha := by
    change c * a 2 = 0
    rw [show a 2 = 0 from ha, mul_zero]

/-- Concrete `𝔽₂³` witness: `A = f23BasisPlusZero` is not closed under addition (`|A| = 4`,
`|A + A| = 7`), coset `![0, 0, 1] + f23Plane` meets `2 • A` in density `3 / 4 > 1 / 2`, so
`subspace_subset_four_nsmul_of_coset_density_gt_half` certifies `f23Plane ⊆ 4 • A` with at least
`2` representations per element, alongside dense/doubling Bogolyubov-Ruzsa and QPFR witnesses. -/
theorem f23_non_subspace_four_sum_witness :
    let A := f23BasisPlusZero
    (![1, 1, 0] : Fin 3 → ZMod 2) ∉ A ∧
    subspaceFinset f23Plane ⊆ 4 • A ∧
    (∀ v ∈ f23Plane,
      (2 : ℝ) ≤ ((((2 • A) ×ˢ (2 • A)).filter fun p => p.1 + p.2 = v).card : ℝ)) ∧
    (∃ V : Submodule (ZMod 2) (Fin 3 → ZMod 2),
      subspaceFinset V ⊆ 4 • A ∧
      ((3 - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤
        sandersBogolyubovDenseConst * (Real.logb 2 (2 / (1 / 2 : ℝ))) ^ 4) ∧
    (∃ V : Submodule (ZMod 2) (Fin 3 → ZMod 2),
      subspaceFinset V ⊆ 4 • A ∧
      (2 : ℝ) ^ (-(sandersBogolyubovDoublingConst * (Real.logb 2 (2 * (7 / 4 : ℝ))) ^ 4)) *
        (A.card : ℝ) ≤ ((subspaceFinset V).card : ℝ)) ∧
    (∃ (V : Submodule (ZMod 2) (Fin 3 → ZMod 2)) (T : Finset (Fin 3 → ZMod 2)),
      (subspaceFinset V).card ≤ A.card ∧ A ⊆ T + subspaceFinset V ∧
      (T.card : ℝ) ≤ (2 : ℝ) ^ (sandersQPFRConst * (Real.logb 2 (2 * (7 / 4 : ℝ))) ^ 4)) := by
  intro A
  have hplane :
      subspaceFinset f23Plane = Finset.univ.filter (fun x : Fin 3 → ZMod 2 => x 2 = 0) := by
    ext x
    simp [mem_subspaceFinset, f23Plane]
  have hcardA : A.card = 4 := by decide
  have hcard2A : (A + A).card = 7 := by decide
  have hcardV : (subspaceFinset f23Plane).card = 4 := by
    rw [hplane]
    decide
  have hcardInter :
      (subspaceFinset f23Plane ∩ ((![0, 0, 1] : Fin 3 → ZMod 2) +ᵥ (2 • A))).card = 3 := by
    rw [hplane, two_nsmul]
    decide
  have hdens34 : (3 / 4 : ℝ) * ((subspaceFinset f23Plane).card : ℝ) ≤
      ((subspaceFinset f23Plane ∩ ((![0, 0, 1] : Fin 3 → ZMod 2) +ᵥ (2 • A))).card : ℝ) := by
    rw [hcardV, hcardInter]
    norm_num
  have h4 := subspace_subset_four_nsmul_of_coset_density_gt_half f23Plane A ![0, 0, 1]
    (ρ := 3 / 4) (by norm_num) hdens34
  have hA_ne : A.Nonempty := ⟨![0, 0, 0], by decide⟩
  have hα : (1 / 2 : ℝ) * (2 : ℝ) ^ Fintype.card (Fin 3) ≤ (A.card : ℝ) := by
    rw [hcardA, Fintype.card_fin]
    norm_num
  have hK : ((A + A).card : ℝ) ≤ (7 / 4 : ℝ) * (A.card : ℝ) := by
    rw [hcardA, hcard2A]
    norm_num
  refine ⟨by decide, h4.1, fun v hv => ?_, sanders_bogolyubov_ruzsa_dense (by norm_num) hα,
    sanders_bogolyubov_ruzsa_doubling hA_ne hK, sanders_qpfr_coset_cover hA_ne hK⟩
  have hrep := h4.2 v hv
  rw [hcardV] at hrep
  linarith

/-- Nonzero singleton obstruction witness for Lovett (2015) Theorem 1.3: for
`A = {![1, 0, 0]} ⊆ Fin 3 → ZMod 2`, the unshifted span has cardinality `2 > 1 = |A|`, whereas
`sanders_qpfr_subset_span` produces `A₀ ⊆ A` and a shift `s` with `|Span(s +ᵥ A₀)| ≤ |A| = 1`. -/
theorem qpfr_singleton_shift_obstruction_witness :
    let e₀ : Fin 3 → ZMod 2 := ![1, 0, 0]
    let A : Finset (Fin 3 → ZMod 2) := {e₀}
    A.card < (subspaceFinset (Submodule.span (ZMod 2) (A : Set (Fin 3 → ZMod 2)))).card ∧
    ∃ (A₀ : Finset (Fin 3 → ZMod 2)) (s : Fin 3 → ZMod 2),
      A₀ ⊆ A ∧
      (2 : ℝ) ^ (-(sandersQPFRConst * (Real.logb 2 (2 * (1 : ℝ))) ^ 4)) * (A.card : ℝ) ≤
        (A₀.card : ℝ) ∧
      (subspaceFinset
        (Submodule.span (ZMod 2) ((s +ᵥ A₀ : Finset (Fin 3 → ZMod 2)) : Set (Fin 3 → ZMod 2)))).card
          ≤ A.card := by
  intro e₀ A
  have he₀_ne : e₀ ≠ 0 := by decide
  have h0_mem : (0 : Fin 3 → ZMod 2) ∈
      subspaceFinset (Submodule.span (ZMod 2) (A : Set (Fin 3 → ZMod 2))) :=
    mem_subspaceFinset.mpr (Submodule.zero_mem _)
  have he₀_mem : e₀ ∈ subspaceFinset (Submodule.span (ZMod 2) (A : Set (Fin 3 → ZMod 2))) :=
    mem_subspaceFinset.mpr
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
  have hpair : ({0, e₀} : Finset (Fin 3 → ZMod 2)) ⊆
      subspaceFinset (Submodule.span (ZMod 2) (A : Set (Fin 3 → ZMod 2))) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0_mem
    · exact he₀_mem
  have hlt : A.card <
      (subspaceFinset (Submodule.span (ZMod 2) (A : Set (Fin 3 → ZMod 2)))).card := by
    have hcard2 : ({0, e₀} : Finset (Fin 3 → ZMod 2)).card = 2 := Finset.card_pair he₀_ne.symm
    have hle := Finset.card_le_card hpair
    rw [hcard2] at hle
    have hA1 : A.card = 1 := Finset.card_singleton e₀
    omega
  exact ⟨hlt, sanders_qpfr_subset_span (A := A) (Finset.singleton_nonempty e₀) (K := 1)
    (by simp [A])⟩

/-! ### 2. Chang sharpness witness on codimension-`k` subspaces of `𝔽₂³` -/

/-- Coordinate subspace `{x : Fin 3 → ZMod 2 | ∀ i, i.val < k → x i = 0}` of codimension `k ≤ 3`. -/
def coordSubspace3 (k : ℕ) : Submodule (ZMod 2) (Fin 3 → ZMod 2) where
  carrier := {x | ∀ i : Fin 3, i.val < k → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' {a b} ha hb i hi := by
    change a i + b i = 0
    rw [ha i hi, hb i hi, add_zero]
  smul_mem' c {a} ha i hi := by
    change c * a i = 0
    rw [ha i hi, mul_zero]

private theorem finrank_coordSubspace3 {k : ℕ} (hk : k ≤ 3) :
    Module.finrank (ZMod 2) (coordSubspace3 k) = 3 - k := by
  have hcard : (subspaceFinset (coordSubspace3 k)).card = 2 ^ (3 - k) := by
    have hfilt : subspaceFinset (coordSubspace3 k) =
        Finset.univ.filter (fun x : Fin 3 → ZMod 2 => ∀ i : Fin 3, i.val < k → x i = 0) := by
      ext x
      simp [mem_subspaceFinset, coordSubspace3]
    rw [hfilt]
    interval_cases k <;> decide
  rw [card_subspaceFinset] at hcard
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard

/-- **Chang sharpness witness on `𝔽₂³`**: for every `k ≤ 3`, the codimension-`k` coordinate
subspace `W = coordSubspace3 k` satisfies `largeSpecZMod2 (subspaceFinset W) 1 = Wᗮ`, so all
`2 ^ k` dual frequencies attain `|𝔼 x ∈ W, zmod2Char r x| = 1`, their span has dimension `k`, and
Chang's bound `k ≤ 2 * ln(2 ^ k)` holds with optimal linear scaling in `k`. -/
theorem chang_sharpness_codim_k_f23 {k : ℕ} (hk : k ≤ 3) :
    let W := coordSubspace3 k
    let S := largeSpecZMod2 (subspaceFinset W) 1
    S = subspaceFinset (Cslib.BitString.orthogonal W) ∧
    S.card = 2 ^ k ∧
    (∀ r ∈ S, |𝔼 x ∈ subspaceFinset W, zmod2Char r x| = 1) ∧
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set (Fin 3 → ZMod 2))) = k ∧
    (k : ℝ) ≤ 2 * Real.log (((subspaceFinset W).card : ℝ) / (2 : ℝ) ^ 3)⁻¹ / (1 : ℝ) ^ 2 := by
  classical
  intro W S
  have hS_eq : S = subspaceFinset (Cslib.BitString.orthogonal W) := by
    ext r
    rw [mem_largeSpecZMod2_iff_abs_expect (subspaceFinset_nonempty W),
      expect_zmod2Char_subspace W r, mem_subspaceFinset]
    split_ifs with hr
    · simp [hr]
    · simp [hr]
  have horth_fin : Module.finrank (ZMod 2) (Cslib.BitString.orthogonal W) = k := by
    have hsum := Cslib.BitString.finrank_orthogonal_add_finrank W
    rw [Fintype.card_fin, finrank_coordSubspace3 hk] at hsum
    omega
  have hspan : Submodule.span (ZMod 2) (S : Set (Fin 3 → ZMod 2)) =
      Cslib.BitString.orthogonal W := by
    have hcoe :
        (S : Set (Fin 3 → ZMod 2)) = (Cslib.BitString.orthogonal W : Set (Fin 3 → ZMod 2)) := by
      ext r
      simp [hS_eq]
    rw [hcoe, Submodule.span_eq]
  have hchang := chang_finrank_span_largeSpec_le (subspaceFinset_nonempty W) one_pos
  rw [hspan, horth_fin, Fintype.card_fin] at hchang
  refine ⟨hS_eq, by rw [hS_eq, card_subspaceFinset, horth_fin], fun r hr => ?_,
    by rw [hspan, horth_fin], hchang⟩
  rw [expect_zmod2Char_subspace W r, ite_eq_left (mem_subspaceFinset.mp (hS_eq ▸ hr)), abs_one]

/-! ### 3. Freiman 8-modeling strict compression and pullback on a proper subspace of `𝔽₂⁴` -/

/-- Proper 2-dimensional coordinate subspace `{x : Fin 4 → ZMod 2 | x 2 = 0 ∧ x 3 = 0}` of `𝔽₂⁴`. -/
def properSubspace4 : Submodule (ZMod 2) (Fin 4 → ZMod 2) where
  carrier := {x | x 2 = 0 ∧ x 3 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · change a 2 + b 2 = 0
      rw [ha.1, hb.1, add_zero]
    · change a 3 + b 3 = 0
      rw [ha.2, hb.2, add_zero]
  smul_mem' c {a} ha := by
    refine ⟨?_, ?_⟩
    · change c * a 2 = 0
      rw [ha.1, mul_zero]
    · change c * a 3 = 0
      rw [ha.2, mul_zero]

private theorem nsmul_subspaceFinset_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule (ZMod 2) (ι → ZMod 2)) (m : ℕ) :
    m • subspaceFinset U ⊆ subspaceFinset U := by
  induction m with
  | zero =>
    intro x hx
    rw [zero_nsmul, Finset.mem_zero] at hx
    exact hx ▸ mem_subspaceFinset.mpr U.zero_mem
  | succ m ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    exact mem_subspaceFinset.mpr
      (U.add_mem (mem_subspaceFinset.mp (ih ha)) (mem_subspaceFinset.mp hb))

/-- **Freiman 8-modeling compression witness on `𝔽₂⁴`**: for `A = subspaceFinset properSubspace4`,
every minimal linear Freiman 8-model achieves strict compression `M.dim = 2 < 4`, maps `A` onto
`Finset.univ`, and pulls `⊤ ≤ Fin 2 → ZMod 2` back to a 2-dimensional subspace inside `4 • A`. -/
theorem freiman_8_modeling_compression_f24 :
    let A := subspaceFinset properSubspace4
    ∃ M : LinearFreimanModel A 8,
      M.dim = 2 ∧ M.dim < Fintype.card (Fin 4) ∧
      ∃ V : Submodule (ZMod 2) (Fin 4 → ZMod 2),
        subspaceFinset V ⊆ 4 • A ∧ Module.finrank (ZMod 2) V = 2 := by
  intro A
  obtain ⟨M⟩ := exists_minimal_linear_freiman_model (subspaceFinset_nonempty properSubspace4) 8
  have hfilt : A = Finset.univ.filter (fun x : Fin 4 → ZMod 2 => x 2 = 0 ∧ x 3 = 0) := by
    ext x
    simp [A, mem_subspaceFinset, properSubspace4]
  have hcardA : A.card = 4 := by
    rw [hfilt]
    decide
  have hpow_le : 2 ^ M.dim ≤ 2 ^ 2 := by
    calc 2 ^ M.dim ≤ ((16 : ℕ) • A).card := M.card_pow_le
      _ ≤ A.card := Finset.card_le_card (nsmul_subspaceFinset_subset properSubspace4 16)
      _ = 2 ^ 2 := hcardA
  have himg_card : (A.image M.hom).card = 4 := by
    rw [M.card_image (by omega : 1 ≤ 8), hcardA]
  have hpow_ge : 2 ^ 2 ≤ 2 ^ M.dim := by
    have hle : (A.image M.hom).card ≤ (Finset.univ : Finset (Fin M.dim → ZMod 2)).card :=
      Finset.card_le_univ _
    rw [himg_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
    exact hle
  have hdim : M.dim = 2 := le_antisymm
    ((Nat.pow_le_pow_iff_right one_lt_two).mp hpow_le)
    ((Nat.pow_le_pow_iff_right one_lt_two).mp hpow_ge)
  have himg_univ : A.image M.hom = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [himg_card, Fintype.card_fun, Fintype.card_fin, ZMod.card, hdim]
    rfl
  have hW_sub : subspaceFinset (⊤ : Submodule (ZMod 2) (Fin M.dim → ZMod 2)) ⊆
      4 • (A.image M.hom) := by
    intro w _
    have h4 : (4 : ℕ) • (Finset.univ : Finset (Fin M.dim → ZMod 2)) =
        (3 : ℕ) • Finset.univ + Finset.univ := by
      have h31 : (3 + 1 : ℕ) • (Finset.univ : Finset (Fin M.dim → ZMod 2)) =
          (3 : ℕ) • Finset.univ + Finset.univ := by
        rw [add_nsmul, one_nsmul]
      exact h31
    rw [himg_univ, h4]
    exact Finset.mem_add.mpr ⟨0, by
      simpa only [smul_zero] using
        Finset.nsmul_mem_nsmul (n := 3) (Finset.mem_univ (0 : Fin M.dim → ZMod 2)),
      w, Finset.mem_univ w, zero_add w⟩
  obtain ⟨V, hV_sub, -, hV_fin⟩ :=
    subspace_pullback_of_linear_freiman_8_model M.hom M.injOn_nsmul ⊤ hW_sub
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim] at hV_fin
  have hlt : M.dim < Fintype.card (Fin 4) := by
    rw [hdim, Fintype.card_fin]
    omega
  exact ⟨M, hdim, hlt, V, hV_sub, hV_fin⟩

/-! ### 4. Small-group Croot-Sisask almost-periodicity and Kelley-Meka counting sifting witnesses -/

/-- Concrete `ZMod 4` Croot-Sisask witness: with `S = {0, 1}`, `T = {0, 2}` (`|S + T| = 4 = 2|S|`),
and `f = 1_{0}` (`lpNorm 2 f = 1 / 2`), local `L^2`, global `L^2`, and 2-fold `L^1`-telescoped
almost-periodicity produce nonempty symmetric sets with explicit cardinality and norm bounds. -/
theorem croot_sisask_zmod4_witness :
    let S : Finset (ZMod 4) := {0, 1}
    let T : Finset (ZMod 4) := {0, 2}
    let f : ZMod 4 → ℝ := fun y => if y = 0 then 1 else 0
    Cslib.lpNorm 2 f = 1 / 2 ∧
    (∃ X : Finset (ZMod 4),
      IsAlmostPeriodSet S T X f 2 (1 / 2 : ℝ)
        ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(⌈64 / (1 / 2 : ℝ) ^ 2⌉₊ : ℤ))) ∧
      X.Nonempty ∧ X ⊆ {0, 2} ∧
      ∀ ⦃z : ZMod 4⦄, z ∈ (2 : ℕ) • X →
        𝔼 y : ZMod 4, |convProb S f (y + z) - convProb S f y| ≤ 2 * (1 / 2 : ℝ) * (1 / 2 : ℝ)) ∧
    (∃ Xg : Finset (ZMod 4),
      IsAlmostPeriodSet S Finset.univ Xg f (2 * (1 : ℕ)) (1 / 2 : ℝ)
        ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ⌈64 * ((1 : ℕ) : ℝ) / (1 / 2 : ℝ) ^ 2⌉₊) ∧
      Xg.Nonempty) := by
  intro S T f
  have hlp : Cslib.lpNorm 2 f = 1 / 2 := by
    rw [Cslib.lpNorm_two, Fintype.expect_eq_sum_div_card, ZMod.card]
    have hsum : ∑ x : ZMod 4, f x ^ 2 = 1 := by simp [f]
    rw [hsum, Nat.cast_ofNat, Real.sqrt_div zero_le_one, Real.sqrt_one,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
  have hS : S.Nonempty := ⟨0, by decide⟩
  have hT : T.Nonempty := ⟨0, by decide⟩
  have hK : ((S + T).card : ℝ) ≤ (2 : ℝ) * (S.card : ℝ) := by
    have h1 : (S + T).card = 4 := by decide
    have h2 : S.card = 2 := by decide
    rw [h1, h2]
    norm_num
  have hα : (1 / 2 : ℝ) * (Fintype.card (ZMod 4) : ℝ) ≤ (S.card : ℝ) := by
    have h2 : S.card = 2 := by decide
    rw [h2, ZMod.card]
    norm_num
  have hTT : T - T = ({0, 2} : Finset (ZMod 4)) := by decide
  obtain ⟨X, hX⟩ := croot_sisask_l2_almost_periodicity hS hT hK f (ε := 1 / 2) (by norm_num)
  obtain ⟨Xg, hXg⟩ := croot_sisask_lp_almost_periodicity_global (α := 1 / 2) (by norm_num) hα f
    (q := 1) le_rfl (ε := 1 / 2) (by norm_num)
  refine ⟨hlp, ⟨X, hX, hX.nonempty, hTT ▸ hX.subset_sub, fun z hz => ?_⟩, ⟨Xg, hXg, hXg.nonempty⟩⟩
  simpa only [hlp, Nat.cast_ofNat] using hX.expect_abs_nsmul_sub_le (by norm_num) hz

/-- Concrete `ZMod 5` Sanders Proposition 4.1 and Lovett near-invariant set witness: on
`A = S = {0, 1}` (`|A + S| = 3 = 3/2 * |A|`, ambient density `2 / 5`), iterated almost-periodicity
yields a symmetric set `0 ∈ X ⊆ (-A) + A` with `1 • X ⊆ (-A) + A + A + (-A)` and explicit
cardinality lower bound, alongside a dense near-invariant set from `lovett_near_invariant_set`. -/
theorem sanders_prop_4_1_zmod5_witness :
    let A : Finset (ZMod 5) := {0, 1}
    (∃ X : Finset (ZMod 5),
      (0 : ZMod 5) ∈ X ∧ (∀ ⦃x : ZMod 5⦄, x ∈ X → -x ∈ X) ∧
      X ⊆ (-A) + A ∧ (1 : ℕ) • X ⊆ (-A) + A + A + (-A) ∧
      (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (-((1024 * max 1 ⌈Real.log (3 / 2 : ℝ)⌉₊ * 1 ^ 2 + 1 : ℕ) : ℤ)) *
        ((A + A).card : ℝ) ≤ (X.card : ℝ)) ∧
    (∃ Y : Finset (ZMod 5),
      (0 : ZMod 5) ∈ Y ∧ (∀ ⦃x : ZMod 5⦄, x ∈ Y → -x ∈ Y) ∧
      ∀ ⦃x : ZMod 5⦄, x ∈ (1 : ℕ) • Y →
        1 - (1 / 2 : ℝ) ≤
          𝔼 a₁ ∈ A, 𝔼 a₂ ∈ A, (if a₁ + a₂ + x ∈ A + A then (1 : ℝ) else 0)) := by
  intro A
  have hA : A.Nonempty := ⟨0, by decide⟩
  have hK : ((A + A).card : ℝ) ≤ (3 / 2 : ℝ) * (A.card : ℝ) := by
    have h1 : (A + A).card = 3 := by decide
    have h2 : A.card = 2 := by decide
    rw [h1, h2]
    norm_num
  have hα : (2 / 5 : ℝ) * (Fintype.card (ZMod 5) : ℝ) ≤ (A.card : ℝ) := by
    have h2 : A.card = 2 := by decide
    rw [h2, ZMod.card]
    norm_num
  obtain ⟨Y, h0Y, hnegY, -, hinvY⟩ := lovett_near_invariant_set (α := 2 / 5) (by norm_num) hα 1
    (η := 1 / 2) (by norm_num)
  exact ⟨sanders_prop_4_1 hA hA hK hK 1, ⟨Y, h0Y, hnegY, hinvY⟩⟩

/-- Concrete `ZMod 5` Kelley-Meka counting sifting witness: on `A = {0, 1, 2}` with `m = 1`
(`k = 2`) and nonzero-difference penalty `f x = if x = 0 then 0 else 1`, the exact moments
`∑ R_A^-(x)^2 = 19` and `∑ R_A^-(x)^2 * f x = 10` force a sifted subset `A' = siftedSet A s` with
`2 ≤ |A'|` (`19 / 18 ≤ |A'|`) and difference average at most `20 / 19`. -/
theorem kelley_meka_sifting_zmod5_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    let f : ZMod 5 → ℝ := fun x => if x = 0 then 0 else 1
    (∑ x ∈ A - A, diffRep A x ^ 2 = 19) ∧
    ∃ s : Fin 1 → ZMod 5, (∀ i, s i ∈ A - A) ∧
      2 ≤ (siftedSet A s).card ∧
      (𝔼 a ∈ siftedSet A s, 𝔼 b ∈ siftedSet A s, f (a - b)) ≤ (20 : ℝ) / 19 := by
  intro A f
  have hdiff : ∀ x : ZMod 5, diffRep A x = ((A ×ˢ A).filter fun p => p.1 - p.2 = x).card :=
    fun x => diffRep_eq_card A x
  have hsum_nat : ∑ x ∈ A - A, diffRep A x ^ 2 = 19 := by
    simp_rw [hdiff]
    decide
  have hsum_real : ∑ x ∈ A - A, (diffRep A x : ℝ) ^ (1 + 1) = 19 := by
    exact_mod_cast hsum_nat
  have hsum_f_nat : ∑ x ∈ A - A, (if x = 0 then 0 else diffRep A x ^ 2) = 10 := by
    simp_rw [hdiff]
    decide
  have hsum_f : ∑ x ∈ A - A, (diffRep A x : ℝ) ^ (1 + 1) * f x = 10 := by
    have hrew : ∀ x ∈ A - A,
        (diffRep A x : ℝ) ^ (1 + 1) * f x =
          ((if x = 0 then 0 else diffRep A x ^ 2 : ℕ) : ℝ) := fun x _ => by
      dsimp only [f]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew, ← Nat.cast_sum, hsum_f_nat]
    norm_num
  have hA_ne : A.Nonempty := ⟨0, by decide⟩
  have hcardA : A.card = 3 := by decide
  have hf_nn : ∀ x ∈ A - A, 0 ≤ f x := by
    intro x _
    dsimp only [f]
    split_ifs <;> norm_num
  obtain ⟨s, hs, _, hcard, havg⟩ := kelley_meka_sifting_counting hA_ne 1 hf_nn
  rw [hsum_real, hcardA] at hcard
  rw [hsum_real, hsum_f] at havg
  have hcard_ge2 : 2 ≤ (siftedSet A s).card := by
    by_contra hlt
    have hle1 : ((siftedSet A s).card : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : (siftedSet A s).card ≤ 1)
    linarith
  refine ⟨hsum_nat, s, hs, hcard_ge2, ?_⟩
  linarith

end CslibFrontierTests.Foundations.Combinatorics.Additive.BogolyubovRuzsa
