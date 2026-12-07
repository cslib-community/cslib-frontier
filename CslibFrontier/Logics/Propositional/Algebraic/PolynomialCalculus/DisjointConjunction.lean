/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.ENat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# Disjoint-Conjunction Degree Preservation for `PC` and `PCR`

Over any field `K`, given polynomial systems on disjoint variable sets `V₁` and `V₂` (or a finite
indexed family `F j` over `j : Fin k` on disjoint sets `V j`), the union `⋃ j, F j` has a
degree-`≤ d` Polynomial Calculus (`PC` or twin-variable `PCR`) refutation if and only if *some*
individual component `F j` has a degree-`≤ d` refutation:
`deg_{PC, K}(⋃ j, F j) = min_j deg_{PC, K}(F j)` (in `ℕ∞`)
[AlekhnovichBenSassonRazborovWigderson2002, §4.1], [DeRezendeEtAl2021].

The proof uses the bilinear dual-functional pairing on `MvPolynomial (V₁ ⊕ V₂) K`: two
non-refutable components admit linear functionals annihilating their degree-`≤ d` derivable
subspaces (`Cslib.Logic.PL.PC.derivable`) and evaluating to `1` at `1`, and their bilinear pairing
annihilates every degree-`≤ d` derivable polynomial in the disjoint union while sending `1` to
`1 ≠ 0`.

## Main definitions

* `Cslib.Logic.PL.PC.minRefutationDegree`: exact minimal `PC` refutation degree in `ℕ∞`.
* `Cslib.Logic.PL.PC.disjointUnionSigma`: disjoint union of `k` polynomial systems over `Σ j, V j`.
* `Cslib.Logic.PL.PC.pcrLiftLeft`, `Cslib.Logic.PL.PC.pcrLiftRight`: twin-variable embeddings for
  `PCR`.

## Main results

* `Cslib.Logic.PL.PC.one_mem_derivable_iff`: exact equivalence between `1 ∈ PC.derivable F d` and
  `RefutableInDegree F d` over any nontrivial commutative ring.
* `Cslib.Logic.PL.PC.refutableInDegree_disjoint_iff`,
  `Cslib.Logic.PL.PC.minRefutationDegree_disjoint`: binary disjoint-conjunction degree preservation
  for `PC`.
* `Cslib.Logic.PL.PC.refutableInDegree_disjointUnionSigma_iff`,
  `Cslib.Logic.PL.PC.minRefutationDegree_disjointUnionSigma`: `k`-fold
  `deg(⋃ F j) = ⨅ j, deg(F j)` for `PC`.
* `Cslib.Logic.PL.PC.refutableInDegree_pcr_disjoint_iff`,
  `Cslib.Logic.PL.PC.minRefutationDegree_pcr_disjoint`: disjoint-conjunction degree preservation
  for `PCR` over `Literal (V₁ ⊕ V₂)`.

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space Complexity in Propositional
  Calculus*, §4.1][AlekhnovichBenSassonRazborovWigderson2002]
* [S. F. de Rezende, M. Göös, J. Nordström, T. Pitassi, R. Robere, D. Sokolov,
  *Automating Algebraic Proof Systems Is NP-Hard*, STOC 2021][DeRezendeEtAl2021]
-/

public section

namespace Cslib.Logic.PL.PC

open MvPolynomial Finset

/-! ### Vector-space dual separation over a field -/

private theorem exists_linearMap_apply_eq_one_of_not_mem {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] (S : Submodule K M) {x : M} (hx : x ∉ S) :
    ∃ ℓ : M →ₗ[K] K, (∀ s ∈ S, ℓ s = 0) ∧ ℓ x = 1 := by
  classical
  let q : M ⧸ S := Submodule.Quotient.mk x
  have hq : q ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero S).mp h)
  let L : Submodule K (M ⧸ S) := K ∙ q
  obtain ⟨W, hLW⟩ := exists_isCompl L
  let proj : M ⧸ S →ₗ[K] L := Submodule.projectionOnto L W hLW
  let equiv : K ≃ₗ[K] L :=
    LinearEquiv.ofBijective
      ((LinearMap.toSpanSingleton K (M ⧸ S) q).codRestrict L fun c =>
        Submodule.smul_mem L c (Submodule.subset_span (Set.mem_singleton q)))
      ⟨fun _ _ h => smul_left_injective K hq (congrArg Subtype.val h),
       fun ⟨_, hy⟩ => let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy; ⟨c, Subtype.ext hc⟩⟩
  let ℓ : M →ₗ[K] K := (equiv.symm.toLinearMap.comp proj).comp S.mkQ
  refine ⟨ℓ, fun s hs => by simp [ℓ, (Submodule.Quotient.mk_eq_zero S).mpr hs], ?_⟩
  change equiv.symm (proj q) = 1
  apply equiv.injective
  have hqL : q ∈ L := Submodule.subset_span (Set.mem_singleton q)
  rw [equiv.apply_symm_apply]
  ext
  change ((proj (⟨q, hqL⟩ : L) : L) : M ⧸ S) = (1 : K) • q
  simp [proj, Submodule.projectionOnto_apply_left hLW ⟨q, hqL⟩]

private theorem mem_submodule_iff_forall_linearMap_eq_zero {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] (S : Submodule K M) (x : M) :
    x ∈ S ↔ ∀ ℓ : M →ₗ[K] K, (∀ s ∈ S, ℓ s = 0) → ℓ x = 0 := by
  refine ⟨fun hx ℓ hℓ => hℓ x hx, fun h => by_contra fun hx => ?_⟩
  obtain ⟨ℓ, hS, hx1⟩ := exists_linearMap_apply_eq_one_of_not_mem S hx
  exact one_ne_zero (hx1.symm.trans (h ℓ hS))

/-! ### Minimal refutation degree and renaming -/

private theorem enatIInf_le_iff {P : ℕ → Prop} (hmono : ∀ {a b}, a ≤ b → P a → P b) {d : ℕ} :
    (⨅ e : ℕ, ⨅ (_ : P e), (e : ℕ∞)) ≤ d ↔ P d := by
  constructor
  · intro h
    by_contra hnot
    have hgt : ∀ e : ℕ, P e → d < e := fun e he => by
      by_contra hle; exact hnot (hmono (Nat.le_of_not_lt hle) he)
    have hle : ((d + 1 : ℕ) : ℕ∞) ≤ ⨅ e : ℕ, ⨅ (_ : P e), (e : ℕ∞) :=
      le_iInf fun e => le_iInf fun he => by exact_mod_cast hgt e he
    have : d + 1 ≤ d := by exact_mod_cast hle.trans h
    omega
  · exact fun hd => iInf_le_of_le d (iInf_le_of_le hd le_rfl)

private theorem enatIInf_eq_min_of_iff {P Q R : ℕ → Prop}
    (hmonoP : ∀ {a b}, a ≤ b → P a → P b)
    (hmonoQ : ∀ {a b}, a ≤ b → Q a → Q b)
    (hmonoR : ∀ {a b}, a ≤ b → R a → R b)
    (hiff : ∀ d, P d ↔ Q d ∨ R d) :
    (⨅ d : ℕ, ⨅ (_ : P d), (d : ℕ∞)) =
      min (⨅ d : ℕ, ⨅ (_ : Q d), (d : ℕ∞)) (⨅ d : ℕ, ⨅ (_ : R d), (d : ℕ∞)) := by
  refine le_antisymm (le_min ?_ ?_) (le_iInf fun d => le_iInf fun hd => ?_)
  · exact le_iInf fun d => le_iInf fun hd =>
      (enatIInf_le_iff hmonoP).mpr ((hiff d).mpr (Or.inl hd))
  · exact le_iInf fun d => le_iInf fun hd =>
      (enatIInf_le_iff hmonoP).mpr ((hiff d).mpr (Or.inr hd))
  · rcases (hiff d).mp hd with h₁ | h₂
    · exact (min_le_left _ _).trans ((enatIInf_le_iff hmonoQ).mpr h₁)
    · exact (min_le_right _ _).trans ((enatIInf_le_iff hmonoR).mpr h₂)

private theorem enatIInf_eq_iInf_of_iff {ι : Type*} {P : ℕ → Prop} {Q : ι → ℕ → Prop}
    (hmonoP : ∀ {a b}, a ≤ b → P a → P b)
    (hmonoQ : ∀ i {a b}, a ≤ b → Q i a → Q i b)
    (hiff : ∀ d, P d ↔ ∃ i : ι, Q i d) :
    (⨅ d : ℕ, ⨅ (_ : P d), (d : ℕ∞)) = ⨅ i : ι, (⨅ d : ℕ, ⨅ (_ : Q i d), (d : ℕ∞)) := by
  refine le_antisymm (le_iInf fun i => le_iInf fun d => le_iInf fun hd => ?_)
    (le_iInf fun d => le_iInf fun hd => ?_)
  · exact (enatIInf_le_iff hmonoP).mpr ((hiff d).mpr ⟨i, hd⟩)
  · obtain ⟨i, hi⟩ := (hiff d).mp hd
    exact iInf_le_of_le i ((enatIInf_le_iff (hmonoQ i)).mpr hi)

/-- The minimum `PC` refutation degree of `F`, taking value `⊤` when `F` is unrefutable. -/
@[expose] noncomputable def minRefutationDegree {V R : Type*} [CommSemiring R]
    (F : List (MvPolynomial V R)) : ℕ∞ :=
  ⨅ d : ℕ, ⨅ (_ : RefutableInDegree F d), (d : ℕ∞)

/-- `minRefutationDegree F ≤ d` if and only if `F` is `PC`-refutable in degree at most `d`. -/
theorem minRefutationDegree_le_iff {V R : Type*} [CommSemiring R]
    {F : List (MvPolynomial V R)} {d : ℕ} :
    minRefutationDegree F ≤ d ↔ RefutableInDegree F d :=
  enatIInf_le_iff fun hle h => h.mono (List.Subset.refl _) hle

/-- Over any nontrivial commutative ring, `1 ∈ derivable F d` iff `F` is `PC`-refutable in degree
at most `d`. -/
theorem one_mem_derivable_iff {V R : Type*} [CommRing R] [Nontrivial R]
    {F : List (MvPolynomial V R)} {d : ℕ} :
    (1 : MvPolynomial V R) ∈ derivable F d ↔ RefutableInDegree F d := by
  rw [mem_derivable]
  exact ⟨fun h => h.resolve_left one_ne_zero, Or.inr⟩

/-- Lifting an `IsProof` along a variable renaming preserves proof validity. -/
theorem IsProof.map_rename {V W R : Type*} [CommSemiring R] (f : V → W)
    {F ls : List (MvPolynomial V R)} (h : IsProof F ls) :
    IsProof (F.map (MvPolynomial.rename f)) (ls.map (MvPolynomial.rename f)) := by
  induction h with
  | nil => exact .nil
  | mem _ hp ih => exact ih.mem (List.mem_map_of_mem hp)
  | linear a b _ hp hq ih =>
    simpa [map_add, map_mul, rename_C] using
      ih.linear a b (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
  | mulVar v _ hp ih =>
    simpa [map_mul, rename_X] using ih.mulVar (f v) (List.mem_map_of_mem hp)

private theorem totalDegree_rename_eq {V W R : Type*} [CommSemiring R] {f : V → W}
    (hf : Function.Injective f) (p : MvPolynomial V R) :
    (MvPolynomial.rename f p).totalDegree = p.totalDegree := by
  classical
  refine le_antisymm (totalDegree_rename_le f p) ?_
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hmem : Finsupp.mapDomain f m ∈ (MvPolynomial.rename f p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain f hf]
    exact mem_support_iff.mp hm
  have hle : (Finsupp.mapDomain f m).sum (fun _ e => e) ≤ (MvPolynomial.rename f p).totalDegree :=
    MvPolynomial.le_totalDegree hmem
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at hle

/-- Renaming variables preserves `PC`-refutability within a given degree bound. -/
theorem RefutableInDegree.map_rename {V W R : Type*} [CommSemiring R] (f : V → W)
    {F : List (MvPolynomial V R)} {d : ℕ} (h : RefutableInDegree F d) :
    RefutableInDegree (F.map (MvPolynomial.rename f)) d := by
  obtain ⟨ls, hls, h1, hd⟩ := h
  refine ⟨ls.map (MvPolynomial.rename f), hls.map_rename f, ?_, ?_⟩
  · simpa only [map_one] using List.mem_map_of_mem (f := MvPolynomial.rename f) h1
  · rw [degree_le_iff]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (totalDegree_rename_le f p).trans (degree_le_iff.mp hd p hp)

/-! ### Splitting monomials over `V₁ ⊕ V₂` -/

section SumMono

variable {V₁ V₂ : Type*}

private noncomputable def splitLeft (m : (V₁ ⊕ V₂) →₀ ℕ) : V₁ →₀ ℕ :=
  m.comapDomain Sum.inl Sum.inl_injective.injOn

private noncomputable def splitRight (m : (V₁ ⊕ V₂) →₀ ℕ) : V₂ →₀ ℕ :=
  m.comapDomain Sum.inr Sum.inr_injective.injOn

private noncomputable def joinMono (m₁ : V₁ →₀ ℕ) (m₂ : V₂ →₀ ℕ) : (V₁ ⊕ V₂) →₀ ℕ :=
  m₁.mapDomain Sum.inl + m₂.mapDomain Sum.inr

@[simp] private theorem splitLeft_apply (m : (V₁ ⊕ V₂) →₀ ℕ) (v : V₁) :
    splitLeft m v = m (Sum.inl v) := rfl

@[simp] private theorem splitRight_apply (m : (V₁ ⊕ V₂) →₀ ℕ) (w : V₂) :
    splitRight m w = m (Sum.inr w) := rfl

@[simp] private theorem joinMono_apply_inl (m₁ : V₁ →₀ ℕ) (m₂ : V₂ →₀ ℕ) (v : V₁) :
    joinMono m₁ m₂ (Sum.inl v) = m₁ v := by
  classical
  change m₁.mapDomain Sum.inl (Sum.inl v) + m₂.mapDomain Sum.inr (Sum.inl v) = m₁ v
  rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapDomain_apply, Finsupp.sum]
  simp

@[simp] private theorem joinMono_apply_inr (m₁ : V₁ →₀ ℕ) (m₂ : V₂ →₀ ℕ) (w : V₂) :
    joinMono m₁ m₂ (Sum.inr w) = m₂ w := by
  classical
  change m₁.mapDomain Sum.inl (Sum.inr w) + m₂.mapDomain Sum.inr (Sum.inr w) = m₂ w
  rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_apply, Finsupp.sum]
  simp

@[simp] private theorem splitLeft_joinMono (m₁ : V₁ →₀ ℕ) (m₂ : V₂ →₀ ℕ) :
    splitLeft (joinMono m₁ m₂) = m₁ := by ext v; simp

@[simp] private theorem splitRight_joinMono (m₁ : V₁ →₀ ℕ) (m₂ : V₂ →₀ ℕ) :
    splitRight (joinMono m₁ m₂) = m₂ := by ext w; simp

@[simp] private theorem joinMono_split (m : (V₁ ⊕ V₂) →₀ ℕ) :
    joinMono (splitLeft m) (splitRight m) = m := by ext x; cases x <;> simp

@[simp] private theorem splitLeft_zero : splitLeft (0 : (V₁ ⊕ V₂) →₀ ℕ) = 0 := by ext v; simp
@[simp] private theorem splitRight_zero : splitRight (0 : (V₁ ⊕ V₂) →₀ ℕ) = 0 := by ext w; simp
@[simp] private theorem splitLeft_add (a b : (V₁ ⊕ V₂) →₀ ℕ) :
    splitLeft (a + b) = splitLeft a + splitLeft b := by ext v; simp
@[simp] private theorem splitRight_add (a b : (V₁ ⊕ V₂) →₀ ℕ) :
    splitRight (a + b) = splitRight a + splitRight b := by ext w; simp

@[simp] private theorem splitLeft_single_inl (v : V₁) (n : ℕ) :
    splitLeft (Finsupp.single (Sum.inl v : V₁ ⊕ V₂) n) = Finsupp.single v n := by
  classical ext v'; by_cases h : v' = v <;> simp [h]

@[simp] private theorem splitRight_single_inl (v : V₁) (n : ℕ) :
    splitRight (Finsupp.single (Sum.inl v : V₁ ⊕ V₂) n) = 0 := by
  classical ext w; simp

@[simp] private theorem splitLeft_single_inr (w : V₂) (n : ℕ) :
    splitLeft (Finsupp.single (Sum.inr w : V₁ ⊕ V₂) n) = 0 := by
  classical ext v; simp

@[simp] private theorem splitRight_single_inr (w : V₂) (n : ℕ) :
    splitRight (Finsupp.single (Sum.inr w : V₁ ⊕ V₂) n) = Finsupp.single w n := by
  classical ext w'; by_cases h : w' = w <;> simp [h]

private theorem degree_eq_splitLeft_add_splitRight (m : (V₁ ⊕ V₂) →₀ ℕ) :
    m.degree = (splitLeft m).degree + (splitRight m).degree := by
  conv_lhs => rw [← joinMono_split m]
  simp [joinMono, map_add, Finsupp.degree_mapDomain]

@[simp] private theorem splitLeft_mapDomain_inl (m : V₁ →₀ ℕ) :
    splitLeft (Finsupp.mapDomain Sum.inl m : (V₁ ⊕ V₂) →₀ ℕ) = m := by
  simpa [joinMono] using splitLeft_joinMono (V₂ := V₂) m 0

@[simp] private theorem splitRight_mapDomain_inl (m : V₁ →₀ ℕ) :
    splitRight (Finsupp.mapDomain Sum.inl m : (V₁ ⊕ V₂) →₀ ℕ) = 0 := by
  simpa [joinMono] using splitRight_joinMono (V₂ := V₂) m 0

@[simp] private theorem splitLeft_mapDomain_inr (m : V₂ →₀ ℕ) :
    splitLeft (Finsupp.mapDomain Sum.inr m : (V₁ ⊕ V₂) →₀ ℕ) = 0 := by
  simpa [joinMono] using splitLeft_joinMono (V₁ := V₁) 0 m

@[simp] private theorem splitRight_mapDomain_inr (m : V₂ →₀ ℕ) :
    splitRight (Finsupp.mapDomain Sum.inr m : (V₁ ⊕ V₂) →₀ ℕ) = m := by
  simpa [joinMono] using splitRight_joinMono (V₁ := V₁) 0 m

end SumMono

/-! ### Bilinear pairing & disjoint-conjunction degree preservation for `PC` -/

section DisjointPC

variable {V₁ V₂ K : Type*} [Field K]

private noncomputable def bilinEval (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K)
    (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) : MvPolynomial (V₁ ⊕ V₂) K →ₗ[K] K :=
  (basisMonomials (V₁ ⊕ V₂) K).constr K fun m =>
    ℓ₁ (monomial (splitLeft m) 1) * ℓ₂ (monomial (splitRight m) 1)

private theorem bilinEval_monomial (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K)
    (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) (m : (V₁ ⊕ V₂) →₀ ℕ) (c : K) :
    bilinEval ℓ₁ ℓ₂ (monomial m c) =
      c * (ℓ₁ (monomial (splitLeft m) 1) * ℓ₂ (monomial (splitRight m) 1)) := by
  rw [show monomial m c = c • basisMonomials (V₁ ⊕ V₂) K m by simp [smul_monomial],
    map_smul, bilinEval, Module.Basis.constr_basis, smul_eq_mul]

private theorem bilinEval_one (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K)
    (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) :
    bilinEval ℓ₁ ℓ₂ 1 = ℓ₁ 1 * ℓ₂ 1 := by
  change bilinEval ℓ₁ ℓ₂ (monomial 0 1) = _
  rw [bilinEval_monomial, one_mul, splitLeft_zero, splitRight_zero]; rfl

private theorem bilinEval_rename_inl (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K)
    (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) (f : MvPolynomial V₁ K) :
    bilinEval ℓ₁ ℓ₂ (MvPolynomial.rename Sum.inl f) = ℓ₁ f * ℓ₂ 1 := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [rename_monomial, bilinEval_monomial, splitLeft_mapDomain_inl, splitRight_mapDomain_inl,
      show monomial (0 : V₂ →₀ ℕ) (1 : K) = 1 from rfl,
      show monomial m c = c • monomial m (1 : K) by simp [smul_monomial],
      map_smul, smul_eq_mul, mul_assoc]
  | add p q ihp ihq => simp [map_add, ihp, ihq, add_mul]

private theorem bilinEval_rename_inr (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K)
    (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) (g : MvPolynomial V₂ K) :
    bilinEval ℓ₁ ℓ₂ (MvPolynomial.rename Sum.inr g) = ℓ₁ 1 * ℓ₂ g := by
  induction g using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [rename_monomial, bilinEval_monomial, splitLeft_mapDomain_inr, splitRight_mapDomain_inr,
      show monomial (0 : V₁ →₀ ℕ) (1 : K) = 1 from rfl,
      show monomial m c = c • monomial m (1 : K) by simp [smul_monomial],
      map_smul, smul_eq_mul]
    ring
  | add p q ihp ihq => simp [map_add, ihp, ihq, mul_add]

private noncomputable def sliceLeft (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) :
    MvPolynomial (V₁ ⊕ V₂) K →ₗ[K] MvPolynomial V₁ K :=
  (basisMonomials (V₁ ⊕ V₂) K).constr K fun m =>
    monomial (splitLeft m) (ℓ₂ (monomial (splitRight m) 1))

private noncomputable def sliceRight (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K) :
    MvPolynomial (V₁ ⊕ V₂) K →ₗ[K] MvPolynomial V₂ K :=
  (basisMonomials (V₁ ⊕ V₂) K).constr K fun m =>
    monomial (splitRight m) (ℓ₁ (monomial (splitLeft m) 1))

private theorem sliceLeft_monomial (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K)
    (m : (V₁ ⊕ V₂) →₀ ℕ) (c : K) :
    sliceLeft ℓ₂ (monomial m c) =
      monomial (splitLeft m) (c * ℓ₂ (monomial (splitRight m) 1)) := by
  rw [show monomial m c = c • basisMonomials (V₁ ⊕ V₂) K m by simp [smul_monomial],
    map_smul, sliceLeft, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

private theorem sliceRight_monomial (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K)
    (m : (V₁ ⊕ V₂) →₀ ℕ) (c : K) :
    sliceRight ℓ₁ (monomial m c) =
      monomial (splitRight m) (c * ℓ₁ (monomial (splitLeft m) 1)) := by
  rw [show monomial m c = c • basisMonomials (V₁ ⊕ V₂) K m by simp [smul_monomial],
    map_smul, sliceRight, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

private theorem apply_sliceLeft (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K)
    (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) (P : MvPolynomial (V₁ ⊕ V₂) K) :
    ℓ₁ (sliceLeft ℓ₂ P) = bilinEval ℓ₁ ℓ₂ P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [sliceLeft_monomial, bilinEval_monomial,
      show monomial (splitLeft m) (c * ℓ₂ (monomial (splitRight m) 1)) =
        (c * ℓ₂ (monomial (splitRight m) 1)) • monomial (splitLeft m) (1 : K) by
        simp [smul_monomial],
      map_smul, smul_eq_mul]
    ring
  | add p q ihp ihq => simp [map_add, ihp, ihq]

private theorem apply_sliceRight (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K)
    (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) (P : MvPolynomial (V₁ ⊕ V₂) K) :
    ℓ₂ (sliceRight ℓ₁ P) = bilinEval ℓ₁ ℓ₂ P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [sliceRight_monomial, bilinEval_monomial,
      show monomial (splitRight m) (c * ℓ₁ (monomial (splitLeft m) 1)) =
        (c * ℓ₁ (monomial (splitLeft m) 1)) • monomial (splitRight m) (1 : K) by
        simp [smul_monomial],
      map_smul, smul_eq_mul]
    ring
  | add p q ihp ihq => simp [map_add, ihp, ihq]

private theorem sliceLeft_mul_X_inl (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K) (v : V₁)
    (P : MvPolynomial (V₁ ⊕ V₂) K) :
    sliceLeft ℓ₂ (X (Sum.inl v) * P) = X v * sliceLeft ℓ₂ P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [X, monomial_mul_monomial, one_mul, sliceLeft_monomial, sliceLeft_monomial, splitLeft_add,
      splitRight_add, splitLeft_single_inl, splitRight_single_inl, zero_add, X,
      monomial_mul_monomial, one_mul]
  | add p q ihp ihq => simp [mul_add, map_add, ihp, ihq]

private theorem sliceRight_mul_X_inr (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K) (w : V₂)
    (P : MvPolynomial (V₁ ⊕ V₂) K) :
    sliceRight ℓ₁ (X (Sum.inr w) * P) = X w * sliceRight ℓ₁ P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [X, monomial_mul_monomial, one_mul, sliceRight_monomial, sliceRight_monomial,
      splitLeft_add, splitRight_add, splitLeft_single_inr, splitRight_single_inr, zero_add, X,
      monomial_mul_monomial, one_mul]
  | add p q ihp ihq => simp [mul_add, map_add, ihp, ihq]

private theorem totalDegree_sliceLeft_le (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K)
    (P : MvPolynomial (V₁ ⊕ V₂) K) :
    (sliceLeft ℓ₂ P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [sliceLeft_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  have hsplit := degree_eq_splitLeft_add_splitRight m
  have hdeg : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  change (splitLeft m).degree ≤ P.totalDegree
  omega

private theorem totalDegree_sliceRight_le (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K)
    (P : MvPolynomial (V₁ ⊕ V₂) K) :
    (sliceRight ℓ₁ P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [sliceRight_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  have hsplit := degree_eq_splitLeft_add_splitRight m
  have hdeg : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  change (splitRight m).degree ≤ P.totalDegree
  omega

private def bilinKernel (F₁ : List (MvPolynomial V₁ K)) (F₂ : List (MvPolynomial V₂ K))
    (d : ℕ) : Submodule K (MvPolynomial (V₁ ⊕ V₂) K) where
  carrier := {P | ∀ (ℓ₁ : MvPolynomial V₁ K →ₗ[K] K) (ℓ₂ : MvPolynomial V₂ K →ₗ[K] K),
    (∀ p ∈ derivable F₁ d, ℓ₁ p = 0) → (∀ q ∈ derivable F₂ d, ℓ₂ q = 0) →
    bilinEval ℓ₁ ℓ₂ P = 0}
  zero_mem' _ _ _ _ := map_zero _
  add_mem' hP hQ ℓ₁ ℓ₂ h₁ h₂ := by rw [map_add, hP ℓ₁ ℓ₂ h₁ h₂, hQ ℓ₁ ℓ₂ h₁ h₂, add_zero]
  smul_mem' c _ hP ℓ₁ ℓ₂ h₁ h₂ := by rw [map_smul, hP ℓ₁ ℓ₂ h₁ h₂, smul_zero]

/-- **Disjoint-conjunction degree preservation for `PC` (binary):** over any field `K`,
the union of two polynomial systems on disjoint variable sets `V₁` and `V₂` admits a
`PC` refutation of degree at most `d` if and only if at least one of the two systems does. -/
theorem refutableInDegree_disjoint_iff {F₁ : List (MvPolynomial V₁ K)}
    {F₂ : List (MvPolynomial V₂ K)} {d : ℕ} :
    RefutableInDegree
        (F₁.map (MvPolynomial.rename Sum.inl) ++ F₂.map (MvPolynomial.rename Sum.inr)) d ↔
      RefutableInDegree F₁ d ∨ RefutableInDegree F₂ d := by
  constructor
  · rintro ⟨ls, hls, h1, hdeg⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨ℓ₁, hℓ₁, hℓ₁_one⟩ :=
      exists_linearMap_apply_eq_one_of_not_mem (derivable F₁ d)
        (fun hm => hnot.1 (one_mem_derivable_iff.mp hm))
    obtain ⟨ℓ₂, hℓ₂, hℓ₂_one⟩ :=
      exists_linearMap_apply_eq_one_of_not_mem (derivable F₂ d)
        (fun hm => hnot.2 (one_mem_derivable_iff.mp hm))
    have hmem : (1 : MvPolynomial (V₁ ⊕ V₂) K) ∈ bilinKernel F₁ F₂ d :=
      hls.mem_of_degree_le hdeg (bilinKernel F₁ F₂ d)
        (fun f hf hfd ℓ₁' ℓ₂' h₁' h₂' => by
          rcases List.mem_append.mp hf with hf₁ | hf₂
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf₁
            rw [bilinEval_rename_inl,
              h₁' p (mem_derivable_of_mem hp (by simpa [totalDegree_rename_eq Sum.inl_injective p]
                using hfd)), zero_mul]
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf₂
            rw [bilinEval_rename_inr,
              h₂' q (mem_derivable_of_mem hq (by simpa [totalDegree_rename_eq Sum.inr_injective q]
                using hfd)), mul_zero])
        (fun x P hP hxd ℓ₁' ℓ₂' h₁' h₂' => by
          cases x with
          | inl v =>
            have hsL : sliceLeft ℓ₂' P ∈ derivable F₁ d :=
              (mem_submodule_iff_forall_linearMap_eq_zero (derivable F₁ d) _).mpr
                fun ℓ₁'' h₁'' => by rw [apply_sliceLeft]; exact hP ℓ₁'' ℓ₂' h₁'' h₂'
            rw [← apply_sliceLeft, sliceLeft_mul_X_inl]
            exact h₁' _ (X_mul_mem_derivable hsL
              (by rw [← sliceLeft_mul_X_inl]; exact (totalDegree_sliceLeft_le ℓ₂' _).trans hxd))
          | inr w =>
            have hsR : sliceRight ℓ₁' P ∈ derivable F₂ d :=
              (mem_submodule_iff_forall_linearMap_eq_zero (derivable F₂ d) _).mpr
                fun ℓ₂'' h₂'' => by rw [apply_sliceRight]; exact hP ℓ₁' ℓ₂'' h₁' h₂''
            rw [← apply_sliceRight, sliceRight_mul_X_inr]
            exact h₂' _ (X_mul_mem_derivable hsR
              (by rw [← sliceRight_mul_X_inr]; exact (totalDegree_sliceRight_le ℓ₁' _).trans hxd)))
        1 h1
    have h0 := hmem ℓ₁ ℓ₂ hℓ₁ hℓ₂
    rw [bilinEval_one, hℓ₁_one, hℓ₂_one, one_mul] at h0
    exact one_ne_zero h0
  · rintro (h₁ | h₂)
    · exact (h₁.map_rename Sum.inl).mono (List.subset_append_left _ _) le_rfl
    · exact (h₂.map_rename Sum.inr).mono (List.subset_append_right _ _) le_rfl

/-- Exact minimum degree equation for a binary disjoint conjunction in `PC`. -/
theorem minRefutationDegree_disjoint {F₁ : List (MvPolynomial V₁ K)}
    {F₂ : List (MvPolynomial V₂ K)} :
    minRefutationDegree
        (F₁.map (MvPolynomial.rename Sum.inl) ++ F₂.map (MvPolynomial.rename Sum.inr)) =
      min (minRefutationDegree F₁) (minRefutationDegree F₂) :=
  enatIInf_eq_min_of_iff
    (fun hle h => h.mono (List.Subset.refl _) hle)
    (fun hle h => h.mono (List.Subset.refl _) hle)
    (fun hle h => h.mono (List.Subset.refl _) hle)
    fun _ => refutableInDegree_disjoint_iff

/-- Disjoint union of a finite `k`-tuple of polynomial systems embedded into `Σ j : Fin k, V j`. -/
@[expose] noncomputable def disjointUnionSigma {k : ℕ} {V : Fin k → Type*} {R : Type*}
    [CommSemiring R] (F : ∀ j : Fin k, List (MvPolynomial (V j) R)) :
    List (MvPolynomial (Σ j : Fin k, V j) R) :=
  (List.finRange k).flatMap fun j => (F j).map (MvPolynomial.rename (Sigma.mk j))

private def sigmaSuccEquiv {k : ℕ} (V : Fin (k + 1) → Type*) :
    V 0 ⊕ (Σ j : Fin k, V j.succ) ≃ Σ j : Fin (k + 1), V j where
  toFun := Sum.elim (Sigma.mk 0) (fun p => ⟨p.1.succ, p.2⟩)
  invFun := fun ⟨i, v⟩ =>
    Fin.cases (motive := fun j => V j → V 0 ⊕ (Σ j : Fin k, V j.succ))
      Sum.inl (fun j v => Sum.inr ⟨j, v⟩) i v
  left_inv := by rintro (v | ⟨j, v⟩) <;> rfl
  right_inv := by rintro ⟨i, v⟩; cases i using Fin.cases with | zero => rfl | succ j => rfl

private theorem rename_equiv_refutable_iff {V W R : Type*} [CommSemiring R] (e : V ≃ W)
    {F : List (MvPolynomial V R)} {d : ℕ} :
    RefutableInDegree (F.map (MvPolynomial.rename e)) d ↔ RefutableInDegree F d := by
  refine ⟨fun h => ?_, fun h => h.map_rename e⟩
  have heq : (F.map (MvPolynomial.rename e)).map (MvPolynomial.rename e.symm) = F := by
    rw [List.map_map]
    refine List.map_id'' (fun p => ?_) F
    change MvPolynomial.rename e.symm (MvPolynomial.rename e p) = p
    rw [MvPolynomial.rename_rename, show (e.symm ∘ e : V → V) = id from funext e.symm_apply_apply,
      MvPolynomial.rename_id]
    rfl
  exact heq ▸ h.map_rename e.symm

/-- **Disjoint-conjunction degree preservation for `PC` (`k`-fold):** for any `k : ℕ` and
polynomial systems `F j` on disjoint variable types `V j`, `⋃ j, F j` is `PC`-refutable in degree
`≤ d` iff some `F j` is `PC`-refutable in degree `≤ d`. -/
theorem refutableInDegree_disjointUnionSigma_iff {k : ℕ} {V : Fin k → Type*}
    {F : ∀ j : Fin k, List (MvPolynomial (V j) K)} {d : ℕ} :
    RefutableInDegree (disjointUnionSigma F) d ↔ ∃ j : Fin k, RefutableInDegree (F j) d := by
  induction k with
  | zero =>
    refine ⟨fun ⟨ls, hls, h1, _⟩ => ?_, fun ⟨j, _⟩ => Fin.elim0 j⟩
    obtain ⟨f, hf, _⟩ := hls.exists_eval_ne_zero h1 (fun _ => 0)
    simp [disjointUnionSigma] at hf
  | succ k ih =>
    let e := sigmaSuccEquiv V
    let tailF : ∀ j : Fin k, List (MvPolynomial (V j.succ) K) := fun j => F j.succ
    let L := (F 0).map (MvPolynomial.rename Sum.inl) ++
      (disjointUnionSigma tailF).map (MvPolynomial.rename Sum.inr)
    have hLsub : L.map (MvPolynomial.rename e) ⊆ disjointUnionSigma F := by
      rintro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hq with h0 | ht
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h0
        refine List.mem_flatMap.mpr ⟨0, List.mem_finRange 0, List.mem_map.mpr ⟨f, hf, ?_⟩⟩
        rw [MvPolynomial.rename_rename]; rfl
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
        obtain ⟨j, _, hg'⟩ := List.mem_flatMap.mp hg
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg'
        refine List.mem_flatMap.mpr ⟨j.succ, List.mem_finRange j.succ,
          List.mem_map.mpr ⟨f, hf, ?_⟩⟩
        rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl
    have hRsub : disjointUnionSigma F ⊆ L.map (MvPolynomial.rename e) := by
      rintro p hp
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hp
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hj
      refine Fin.cases ?_ ?_ j f hf
      · intro f hf
        refine List.mem_map.mpr ⟨MvPolynomial.rename Sum.inl f,
          List.mem_append_left _ (List.mem_map_of_mem hf), ?_⟩
        rw [MvPolynomial.rename_rename]; rfl
      · intro j f hf
        refine List.mem_map.mpr ⟨MvPolynomial.rename Sum.inr (MvPolynomial.rename (Sigma.mk j) f),
          List.mem_append_right _ (List.mem_map_of_mem
            (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map_of_mem hf⟩)), ?_⟩
        rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl
    have hequiv : RefutableInDegree (disjointUnionSigma F) d ↔
        RefutableInDegree (F 0) d ∨ RefutableInDegree (disjointUnionSigma tailF) d :=
      ⟨fun h => refutableInDegree_disjoint_iff.mp ((rename_equiv_refutable_iff e).mp
        (h.mono hRsub le_rfl)),
       fun h => ((rename_equiv_refutable_iff e).mpr
        (refutableInDegree_disjoint_iff.mpr h)).mono hLsub le_rfl⟩
    rw [hequiv, ih]
    exact (Fin.exists_fin_succ (P := fun j => RefutableInDegree (F j) d)).symm

/-- Exact `k`-fold minimum `PC` refutation degree identity over `ENat`:
`minRefutationDegree (⋃ j, F j) = ⨅ j, minRefutationDegree (F j)`. -/
theorem minRefutationDegree_disjointUnionSigma {k : ℕ} {V : Fin k → Type*}
    (F : ∀ j : Fin k, List (MvPolynomial (V j) K)) :
    minRefutationDegree (disjointUnionSigma F) = ⨅ j : Fin k, minRefutationDegree (F j) :=
  enatIInf_eq_iInf_of_iff
    (fun hle h => h.mono (List.Subset.refl _) hle)
    (fun _ _ _ hle h => h.mono (List.Subset.refl _) hle)
    fun _ => refutableInDegree_disjointUnionSigma_iff

private def literalSumEquiv (V₁ V₂ : Type*) : Literal (V₁ ⊕ V₂) ≃ Literal V₁ ⊕ Literal V₂ where
  toFun | (Sum.inl v, b) => Sum.inl (v, b) | (Sum.inr w, b) => Sum.inr (w, b)
  invFun | Sum.inl (v, b) => (Sum.inl v, b) | Sum.inr (w, b) => (Sum.inr w, b)
  left_inv | (Sum.inl _, _) => rfl | (Sum.inr _, _) => rfl
  right_inv | Sum.inl (_, _) => rfl | Sum.inr (_, _) => rfl

/-- Embed `MvPolynomial (Literal V₁) R` into `MvPolynomial (Literal (V₁ ⊕ V₂)) R`. -/
@[expose] noncomputable def pcrLiftLeft {V₁ V₂ R : Type*} [CommSemiring R] :
    MvPolynomial (Literal V₁) R →ₐ[R] MvPolynomial (Literal (V₁ ⊕ V₂)) R :=
  MvPolynomial.rename fun l => (Sum.inl l.1, l.2)

/-- Embed `MvPolynomial (Literal V₂) R` into `MvPolynomial (Literal (V₁ ⊕ V₂)) R`. -/
@[expose] noncomputable def pcrLiftRight {V₁ V₂ R : Type*} [CommSemiring R] :
    MvPolynomial (Literal V₂) R →ₐ[R] MvPolynomial (Literal (V₁ ⊕ V₂)) R :=
  MvPolynomial.rename fun l => (Sum.inr l.1, l.2)

/-- **Disjoint-conjunction degree preservation for `PCR`:** twin-variable polynomial systems
over `Literal V₁` and `Literal V₂` preserve exact refutation degree under disjoint conjunction
in `MvPolynomial (Literal (V₁ ⊕ V₂)) K`. -/
theorem refutableInDegree_pcr_disjoint_iff {F₁ : List (MvPolynomial (Literal V₁) K)}
    {F₂ : List (MvPolynomial (Literal V₂) K)} {d : ℕ} :
    RefutableInDegree (F₁.map pcrLiftLeft ++ F₂.map pcrLiftRight) d ↔
      RefutableInDegree F₁ d ∨ RefutableInDegree F₂ d := by
  let e := literalSumEquiv V₁ V₂
  have hmap : (F₁.map pcrLiftLeft ++ F₂.map pcrLiftRight).map (MvPolynomial.rename e) =
      F₁.map (MvPolynomial.rename Sum.inl) ++ F₂.map (MvPolynomial.rename Sum.inr) := by
    simp only [List.map_append, List.map_map, pcrLiftLeft, pcrLiftRight]
    congr 1 <;> apply List.map_congr_left <;> intro p _ <;>
      exact MvPolynomial.rename_rename _ _ p
  rw [← rename_equiv_refutable_iff e, hmap]
  exact refutableInDegree_disjoint_iff

/-- Exact `PCR` minimum refutation degree of a binary disjoint conjunction. -/
theorem minRefutationDegree_pcr_disjoint {F₁ : List (MvPolynomial (Literal V₁) K)}
    {F₂ : List (MvPolynomial (Literal V₂) K)} :
    minRefutationDegree (F₁.map pcrLiftLeft ++ F₂.map pcrLiftRight) =
      min (minRefutationDegree F₁) (minRefutationDegree F₂) :=
  enatIInf_eq_min_of_iff
    (fun hle h => h.mono (List.Subset.refl _) hle)
    (fun hle h => h.mono (List.Subset.refl _) hle)
    (fun hle h => h.mono (List.Subset.refl _) hle)
    fun _ => refutableInDegree_pcr_disjoint_iff

end DisjointPC

end Cslib.Logic.PL.PC
