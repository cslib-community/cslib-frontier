/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.ValMinAbs
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth

/-!
# Structured-seed PRGs (`sPRG`) and perturbation-resilient generators (`DeltaRG`)

Freezes Day-1 interfaces for `sPRG` (`SPRGScheme`, JLS21 Definitions 3.1-3.3, p. 7) and `DeltaRG`
(`DeltaRGScheme`, JLS21 Definitions 5.1-5.3, pp. 23-24) over prime fields `ZMod (prime κ)`. Both
interfaces separate the reusable function index `I` from the jointly sampled short public/private
seed pair `(P, S)`, parameterize dimensions by runtime `(κ, n)` (and `(κ, n, B)` for `DeltaRG`),
bound combined seed length `|P| + |S|`, enforce genuine polynomial output stretch in `n`, and
bundle a polynomial-time sparse polynomial generator `genPoly` realizing `(arith-NC^0, deg 2)`.

## Main definitions

* `Cslib.Crypto.Obfuscation.SPRG.HasPolyStretch`, `HasLinearSeedLen`, `HasDeltaLinearSeedLen`:
  genuine uniform polynomial output stretch `τ > 1` in `n` and combined seed-length bounds.
* `Cslib.Crypto.Obfuscation.SPRG.publicDegree`, `privateDegree`, `HasBidegree`, `SparseTerm`,
  `sparsePolyToMvPoly`, `HasArithNC0Deg2`: bidegree bounds and efficiently generated
  `(arith-NC^0, deg 2)` sparse polynomial representations over `ZMod p`.
* `Cslib.Crypto.Obfuscation.SPRG.SPRGParam`, `DeltaRGParam`, `SeedPair`, `ParamIndex`,
  `SparsePolyList`, `ParamSeedPair`, `EvalInput`, `ParamOutput`, `IndexSeedOutput`, `boolToZMod`:
  structured runtime parameter, seed, polynomial, and `(I, P, y)` view records with framed binary
  encodings.
* `Cslib.Crypto.Obfuscation.SPRG.SPRGScheme`, `Cslib.Crypto.Obfuscation.SPRG.DeltaRGScheme`:
  `sPRG` and `DeltaRG` syntax, `IsPPT`, bounded outputs, distributions, concrete and sub-exponential
  pseudorandomness and perturbation resilience.

## Main results

* `Cslib.Crypto.Obfuscation.SPRG.HasPolyStretch.mono`, `HasBidegree.mono`, `.add`, `.smul`,
  `.mul`, `.sum`, `.totalDegree_le`, `hasBidegree_sparsePolyToMvPoly`,
  `card_support_sparsePolyToMvPoly_le`, `HasArithNC0Deg2.bidegree`,
  `HasArithNC0Deg2.support_card_le`: stretch, bidegree, and sparse-polynomial closure lemmas.
* `Cslib.Crypto.Obfuscation.SPRG.SPRGScheme.IsPseudorandom.mono`,
  `SPRGScheme.IsSubExpPseudorandomWithError.mono`,
  `SPRGScheme.IsSubExpPseudorandom.toSubExpWithError_const`: `sPRG` monotonicity and specialization.
* `Cslib.Crypto.Obfuscation.SPRG.DeltaRGScheme.HasBoundedOutputs.mono`,
  `DeltaRGScheme.perturbedDist_zero`, `DeltaRGScheme.IsPerturbationResilient.mono`,
  `DeltaRGScheme.IsPerturbationResilient.two_perturbations`,
  `DeltaRGScheme.IsSubExpPerturbationResilient.mono`: monotonicity and two-perturbation security.

## References

* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Definitions 3.1-3.3 (p. 7) and 5.1-5.3 (pp. 23-24).
-/

public section

namespace Cslib.Crypto.Obfuscation.SPRG

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped NNReal BigOperators Pointwise

/-! ### Polynomial stretch and combined seed-length bounds -/

/-- Genuine uniform polynomial output stretch `τ = num / den > 1` in the runtime seed-length
parameter `n`: there exist `0 < den < num` and `N₀` such that `n ^ num ≤ outLen i n ^ den` for
every auxiliary index `i` and every `n ≥ N₀` (ruling out constant `1 → 1` schedules). -/
@[expose] def HasPolyStretch {ι : Type*} (outLen : ι → ℕ → ℕ) : Prop :=
  ∃ num den N₀ : ℕ, 0 < den ∧ den < num ∧ ∀ i n, N₀ ≤ n → n ^ num ≤ outLen i n ^ den

/-- Enlarging `outLen` preserves genuine polynomial stretch. -/
theorem HasPolyStretch.mono {ι : Type*} {out₁ out₂ : ι → ℕ → ℕ} (h : HasPolyStretch out₁)
    (hOut : ∀ i n, out₁ i n ≤ out₂ i n) : HasPolyStretch out₂ := by
  obtain ⟨num, den, N₀, hden, hlt, hbound⟩ := h
  exact ⟨num, den, N₀, hden, hlt, fun i n hn =>
    (hbound i n hn).trans (Nat.pow_le_pow_left (hOut i n) den)⟩

/-- Combined seed-length bound for `sPRG` (JLS21, Definition 3.1, p. 7):
`|P| + |S| ≤ p κ * (n + 1)` for a polynomially bounded `p`. -/
@[expose] def HasLinearSeedLen (pubLen privLen : ℕ → ℕ → ℕ) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ κ n, pubLen κ n + privLen κ n ≤ p κ * (n + 1)

/-- Combined seed-length bound for `DeltaRG` (JLS21, Definition 5.1, p. 23: `n · poly(λ, log B)`):
`|P| + |S| ≤ p (κ + Nat.log 2 (B + 1)) * (n + 1)` for a polynomially bounded `p`. -/
@[expose] def HasDeltaLinearSeedLen (pubLen privLen : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ κ n B, pubLen κ n B + privLen κ n B ≤ p (κ + Nat.log 2 (B + 1)) * (n + 1)

/-! ### `(arith-NC^0, deg 2)` bidegree polynomials and sparse descriptors -/

/-- Total degree of a monomial `μ` in the public (`Sum.inl`) variables. -/
@[expose] def publicDegree {nPub nPriv : ℕ} (μ : (Fin nPub ⊕ Fin nPriv) →₀ ℕ) : ℕ :=
  μ.sum fun v k => match v with | .inl _ => k | .inr _ => 0

/-- Total degree of a monomial `μ` in the private (`Sum.inr`) variables. -/
@[expose] def privateDegree {nPub nPriv : ℕ} (μ : (Fin nPub ⊕ Fin nPriv) →₀ ℕ) : ℕ :=
  μ.sum fun v k => match v with | .inl _ => 0 | .inr _ => k

/-- Public degree of the zero monomial is `0`. -/
@[simp, scoped grind =] theorem publicDegree_zero {nPub nPriv : ℕ} :
    publicDegree (0 : (Fin nPub ⊕ Fin nPriv) →₀ ℕ) = 0 := by simp [publicDegree]

/-- Private degree of the zero monomial is `0`. -/
@[simp, scoped grind =] theorem privateDegree_zero {nPub nPriv : ℕ} :
    privateDegree (0 : (Fin nPub ⊕ Fin nPriv) →₀ ℕ) = 0 := by simp [privateDegree]

/-- Public degree is additive on monomials. -/
@[simp, scoped grind =] theorem publicDegree_add {nPub nPriv : ℕ}
    (μ ν : (Fin nPub ⊕ Fin nPriv) →₀ ℕ) :
    publicDegree (μ + ν) = publicDegree μ + publicDegree ν :=
  Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl)

/-- Private degree is additive on monomials. -/
@[simp, scoped grind =] theorem privateDegree_add {nPub nPriv : ℕ}
    (μ ν : (Fin nPub ⊕ Fin nPriv) →₀ ℕ) :
    privateDegree (μ + ν) = privateDegree μ + privateDegree ν :=
  Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl)

/-- Public degree plus private degree equals total monomial degree. -/
theorem publicDegree_add_privateDegree {nPub nPriv : ℕ} (μ : (Fin nPub ⊕ Fin nPriv) →₀ ℕ) :
    publicDegree μ + privateDegree μ = μ.sum fun _ k => k := by
  simp only [publicDegree, privateDegree, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => by cases v <;> simp

/-- `P` has bidegree `(dPub, dPriv)` when every supported monomial has public/private degrees
at most `dPub` and `dPriv`. -/
@[expose] def HasBidegree {R : Type*} [CommSemiring R] {nPub nPriv : ℕ}
    (P : MvPolynomial (Fin nPub ⊕ Fin nPriv) R) (dPub dPriv : ℕ) : Prop :=
  ∀ μ ∈ P.support, publicDegree μ ≤ dPub ∧ privateDegree μ ≤ dPriv

namespace HasBidegree
variable {R : Type*} [CommSemiring R] {nPub nPriv : ℕ}

/-- Monotonicity of `HasBidegree` in both degree bounds. -/
theorem mono {P : MvPolynomial (Fin nPub ⊕ Fin nPriv) R} {d₁ d₂ e₁ e₂ : ℕ}
    (h : HasBidegree P d₁ e₁) (hd : d₁ ≤ d₂) (he : e₁ ≤ e₂) :
    HasBidegree P d₂ e₂ := fun μ hμ => ⟨(h μ hμ).1.trans hd, (h μ hμ).2.trans he⟩

/-- Constant polynomials have bidegree `(0, 0)`. -/
theorem C (r : R) :
    HasBidegree (MvPolynomial.C r : MvPolynomial (Fin nPub ⊕ Fin nPriv) R) 0 0 := fun μ hμ => by
  simp [Finset.mem_singleton.mp (Finsupp.support_single_subset hμ)]

/-- A public variable `Sum.inl i` has bidegree `(1, 0)`. -/
theorem X_inl (i : Fin nPub) :
    HasBidegree (MvPolynomial.X (.inl i) : MvPolynomial (Fin nPub ⊕ Fin nPriv) R) 1 0 :=
  fun μ hμ => by
    simp [Finset.mem_singleton.mp (Finsupp.support_single_subset hμ), publicDegree, privateDegree]

/-- A private variable `Sum.inr j` has bidegree `(0, 1)`. -/
theorem X_inr (j : Fin nPriv) :
    HasBidegree (MvPolynomial.X (.inr j) : MvPolynomial (Fin nPub ⊕ Fin nPriv) R) 0 1 :=
  fun μ hμ => by
    simp [Finset.mem_singleton.mp (Finsupp.support_single_subset hμ), publicDegree, privateDegree]

/-- Bidegree bounds are closed under polynomial addition. -/
theorem add {P Q : MvPolynomial (Fin nPub ⊕ Fin nPriv) R} {dPub dPriv : ℕ}
    (hP : HasBidegree P dPub dPriv) (hQ : HasBidegree Q dPub dPriv) :
    HasBidegree (P + Q) dPub dPriv := fun μ hμ =>
  (Finset.mem_union.mp (MvPolynomial.support_add hμ)).elim (hP μ) (hQ μ)

/-- Bidegree bounds are preserved by scalar multiplication. -/
theorem smul {P : MvPolynomial (Fin nPub ⊕ Fin nPriv) R} {dPub dPriv : ℕ}
    (r : R) (hP : HasBidegree P dPub dPriv) :
    HasBidegree (r • P) dPub dPriv := fun μ hμ => hP μ (Finsupp.support_smul hμ)

/-- Bidegree bounds add under polynomial multiplication. -/
theorem mul {P Q : MvPolynomial (Fin nPub ⊕ Fin nPriv) R} {d₁ d₂ e₁ e₂ : ℕ}
    (hP : HasBidegree P d₁ e₁) (hQ : HasBidegree Q d₂ e₂) :
    HasBidegree (P * Q) (d₁ + d₂) (e₁ + e₂) := by
  intro μ hμ
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hμ)
  simp only [publicDegree_add, privateDegree_add]
  exact ⟨Nat.add_le_add (hP μ₁ hμ₁).1 (hQ μ₂ hμ₂).1,
    Nat.add_le_add (hP μ₁ hμ₁).2 (hQ μ₂ hμ₂).2⟩

/-- Bidegree bounds are closed under finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial (Fin nPub ⊕ Fin nPriv) R}
    {dPub dPriv : ℕ} (hf : ∀ i ∈ s, HasBidegree (f i) dPub dPriv) :
    HasBidegree (∑ i ∈ s, f i) dPub dPriv := by
  classical
  induction s using Finset.induction with
  | empty => simp [HasBidegree]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Every polynomial of bidegree `(dPub, dPriv)` has total degree at most `dPub + dPriv`. -/
theorem totalDegree_le {P : MvPolynomial (Fin nPub ⊕ Fin nPriv) R} {dPub dPriv : ℕ}
    (h : HasBidegree P dPub dPriv) : P.totalDegree ≤ dPub + dPriv := by
  refine Finset.sup_le fun μ hμ => ?_
  rw [← publicDegree_add_privateDegree μ]
  exact Nat.add_le_add (h μ hμ).1 (h μ hμ).2
end HasBidegree

/-- One explicit sparse monomial term `coeff * ∏ i ∈ pubVars, X_i * ∏ j ∈ privVars, Y_j` over
`ZMod p`. -/
structure SparseTerm (p : ℕ) where
  /-- Field coefficient in `ZMod p`. -/
  coeff : ZMod p
  /-- Public variable indices (with multiplicity). -/
  pubVars : List ℕ
  /-- Private variable indices (with multiplicity). -/
  privVars : List ℕ

/-- Framed binary encoding of `SparseTerm p`. -/
enc_structure encSparseTerm (p : ℕ) : SparseTerm p where
  coeff : (PrimeLWE.encZMod p), pubVars : (encList encNat), privVars : (encList encNat)

/-- Interpret a `SparseTerm p` as an `MvPolynomial (Fin nPub ⊕ Fin nPriv) (ZMod p)`. -/
@[expose] noncomputable def SparseTerm.toMvPoly {p : ℕ} (nPub nPriv : ℕ) (t : SparseTerm p) :
    MvPolynomial (Fin nPub ⊕ Fin nPriv) (ZMod p) :=
  MvPolynomial.C t.coeff *
    (t.pubVars.map fun i => if h : i < nPub then MvPolynomial.X (.inl ⟨i, h⟩) else 1).prod *
    (t.privVars.map fun j => if h : j < nPriv then MvPolynomial.X (.inr ⟨j, h⟩) else 1).prod

/-- Interpret a list of sparse terms as an `MvPolynomial` by summing terms. -/
@[expose] noncomputable def sparsePolyToMvPoly {p : ℕ} (nPub nPriv : ℕ)
    (terms : List (SparseTerm p)) : MvPolynomial (Fin nPub ⊕ Fin nPriv) (ZMod p) :=
  (terms.map (SparseTerm.toMvPoly nPub nPriv)).sum

/-- `sparsePolyToMvPoly` of the empty term list is `0`. -/
@[simp, scoped grind =] theorem sparsePolyToMvPoly_nil {p : ℕ} (nPub nPriv : ℕ) :
    sparsePolyToMvPoly (p := p) nPub nPriv [] = 0 := rfl

private theorem hasBidegree_list_prod_pub {p nPub nPriv : ℕ} (vs : List ℕ) :
    HasBidegree (nPub := nPub) (nPriv := nPriv)
      (vs.map fun i => if h : i < nPub then MvPolynomial.X (.inl ⟨i, h⟩) else (1 : MvPolynomial _
        (ZMod p))).prod vs.length 0 := by
  induction vs with
  | nil => simpa using HasBidegree.C (R := ZMod p) (1 : ZMod p)
  | cons i vs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hhead : HasBidegree (nPub := nPub) (nPriv := nPriv)
        (if h : i < nPub then MvPolynomial.X (.inl ⟨i, h⟩) else (1 : MvPolynomial _ (ZMod p)))
        1 0 := by
      split_ifs with h
      · exact HasBidegree.X_inl ⟨i, h⟩
      · exact (HasBidegree.C (1 : ZMod p)).mono (Nat.zero_le 1) le_rfl
    simpa [Nat.add_comm] using hhead.mul ih

private theorem hasBidegree_list_prod_priv {p nPub nPriv : ℕ} (vs : List ℕ) :
    HasBidegree (nPub := nPub) (nPriv := nPriv)
      (vs.map fun j => if h : j < nPriv then MvPolynomial.X (.inr ⟨j, h⟩) else (1 : MvPolynomial _
        (ZMod p))).prod 0 vs.length := by
  induction vs with
  | nil => simpa using HasBidegree.C (R := ZMod p) (1 : ZMod p)
  | cons j vs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hhead : HasBidegree (nPub := nPub) (nPriv := nPriv)
        (if h : j < nPriv then MvPolynomial.X (.inr ⟨j, h⟩) else (1 : MvPolynomial _ (ZMod p)))
        0 1 := by
      split_ifs with h
      · exact HasBidegree.X_inr ⟨j, h⟩
      · exact (HasBidegree.C (1 : ZMod p)).mono le_rfl (Nat.zero_le 1)
    simpa [Nat.add_comm] using hhead.mul ih

/-- A sparse polynomial whose terms have at most `dPub` public and `dPriv` private variable factors
has bidegree `(dPub, dPriv)`. -/
theorem hasBidegree_sparsePolyToMvPoly {p nPub nPriv dPub dPriv : ℕ}
    {terms : List (SparseTerm p)}
    (h : ∀ t ∈ terms, t.pubVars.length ≤ dPub ∧ t.privVars.length ≤ dPriv) :
    HasBidegree (sparsePolyToMvPoly nPub nPriv terms) dPub dPriv := by
  induction terms with
  | nil => simp [sparsePolyToMvPoly, HasBidegree]
  | cons t ts ih =>
    simp only [sparsePolyToMvPoly, List.map_cons, List.sum_cons]
    have ht := h t List.mem_cons_self
    have hterm : HasBidegree (t.toMvPoly nPub nPriv) dPub dPriv := by
      have h1 := ((HasBidegree.C (nPub := nPub) (nPriv := nPriv) t.coeff).mul
        (hasBidegree_list_prod_pub (p := p) (nPub := nPub) (nPriv := nPriv) t.pubVars)).mul
        (hasBidegree_list_prod_priv (p := p) (nPub := nPub) (nPriv := nPriv) t.privVars)
      simpa [SparseTerm.toMvPoly] using h1.mono (by omega) (by omega)
    exact hterm.add (ih fun s hs => h s (List.mem_cons_of_mem t hs))

private theorem card_support_mul_le_one {R : Type*} [CommSemiring R] {σ : Type*}
    {P Q : MvPolynomial σ R} (hP : P.support.card ≤ 1) (hQ : Q.support.card ≤ 1) :
    (P * Q).support.card ≤ 1 := by
  classical
  refine (Finset.card_le_card (MvPolynomial.support_mul P Q)).trans ?_
  calc (P.support + Q.support).card
      ≤ (P.support ×ˢ Q.support).card := Finset.card_image_le
    _ = P.support.card * Q.support.card := Finset.card_product _ _
    _ ≤ 1 * 1 := Nat.mul_le_mul hP hQ
    _ = 1 := one_mul 1

private theorem card_support_list_prod_le_one {R : Type*} [CommSemiring R] {σ : Type*}
    (ps : List (MvPolynomial σ R)) (h : ∀ P ∈ ps, P.support.card ≤ 1) :
    ps.prod.support.card ≤ 1 := by
  induction ps with
  | nil =>
    exact (Finset.card_le_card (Finsupp.support_single_subset)).trans (by simp)
  | cons P ps ih =>
    rw [List.prod_cons]
    exact card_support_mul_le_one (h P List.mem_cons_self)
      (ih fun Q hQ => h Q (List.mem_cons_of_mem P hQ))

/-- The support cardinality of `sparsePolyToMvPoly nPub nPriv terms` is at most `terms.length`. -/
theorem card_support_sparsePolyToMvPoly_le {p nPub nPriv : ℕ} (terms : List (SparseTerm p)) :
    (sparsePolyToMvPoly nPub nPriv terms).support.card ≤ terms.length := by
  classical
  induction terms with
  | nil => simp [sparsePolyToMvPoly]
  | cons t ts ih =>
    simp only [sparsePolyToMvPoly, List.map_cons, List.sum_cons, List.length_cons]
    have hsingle (x : MvPolynomial (Fin nPub ⊕ Fin nPriv) (ZMod p))
        (hx : (∃ v, x = MvPolynomial.X v) ∨ x = 1) : x.support.card ≤ 1 := by
      rcases hx with ⟨v, rfl⟩ | rfl <;>
        exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
    have ht1 : (t.toMvPoly nPub nPriv).support.card ≤ 1 := by
      refine card_support_mul_le_one (card_support_mul_le_one ?_ ?_) ?_
      · exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
      · refine card_support_list_prod_le_one _ fun Q hQ => ?_
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hQ
        split_ifs with hi
        · exact hsingle _ (Or.inl ⟨.inl ⟨i, hi⟩, rfl⟩)
        · exact hsingle _ (Or.inr rfl)
      · refine card_support_list_prod_le_one _ fun Q hQ => ?_
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hQ
        split_ifs with hj
        · exact hsingle _ (Or.inl ⟨.inr ⟨j, hj⟩, rfl⟩)
        · exact hsingle _ (Or.inr rfl)
    calc (t.toMvPoly nPub nPriv + sparsePolyToMvPoly nPub nPriv ts).support.card
        ≤ ((t.toMvPoly nPub nPriv).support ∪ (sparsePolyToMvPoly nPub nPriv ts).support).card :=
          Finset.card_le_card MvPolynomial.support_add
      _ ≤ (t.toMvPoly nPub nPriv).support.card +
          (sparsePolyToMvPoly nPub nPriv ts).support.card := Finset.card_union_le _ _
      _ ≤ 1 + ts.length := Nat.add_le_add ht1 ih
      _ = ts.length + 1 := Nat.add_comm _ _

/-! ### Structured runtime parameter, index, seed, and `(I, P, y)` view records -/

/-- Runtime parameter record `(κ, n)` for `SPRGScheme` (`IdSamp(1^κ, 1^n)`). -/
structure SPRGParam where
  /-- Security parameter `κ` (unary). -/
  secParam : ℕ
  /-- Seed-length parameter `n` (unary). -/
  seedParam : ℕ

/-- Framed binary encoding of `SPRGParam`. -/
enc_structure encSPRGParam : SPRGParam where
  secParam : encUnary, seedParam : encUnary

/-- Runtime parameter record `(κ, n, B)` for `DeltaRGScheme` (`SetupPoly(1^κ, 1^n, 1^B)`). -/
structure DeltaRGParam where
  /-- Security parameter `κ` (unary). -/
  secParam : ℕ
  /-- Seed-length parameter `n` (unary). -/
  seedParam : ℕ
  /-- Perturbation magnitude bound `B` (unary). -/
  pertBound : ℕ

/-- Framed binary encoding of `DeltaRGParam`. -/
enc_structure encDeltaRGParam : DeltaRGParam where
  secParam : encUnary, seedParam : encUnary, pertBound : encUnary

/-- Joint public/private seed pair `(P, S)` output by `SdSamp(I)` or `SetupSeed(I)`. -/
structure SeedPair (nPub nPriv p : ℕ) where
  /-- Short public seed vector `P ∈ (ZMod p)^{nPub}`. -/
  pubSeed : Fin nPub → ZMod p
  /-- Short private seed vector `S ∈ (ZMod p)^{nPriv}`. -/
  privSeed : Fin nPriv → ZMod p

/-- Framed binary encoding of `SeedPair`. -/
enc_structure encSeedPair (nPub : ℕ) (nPriv : ℕ) (p : ℕ) : SeedPair nPub nPriv p where
  pubSeed : (PrimeLWE.encZModVec nPub p), privSeed : (PrimeLWE.encZModVec nPriv p)

/-- Parameter-indexed function index record `(param, I)`. -/
structure ParamIndex (Param : Type) (Index : Param → Type) where
  /-- Runtime parameters. -/
  param : Param
  /-- Function index `I` sampled by `IdSamp` or `SetupPoly`. -/
  index : Index param

/-- Framed binary encoding of `ParamIndex`. -/
enc_structure encParamIndex (Param : Type) (encParam : Param ↪ List Bool)
    (Index : Param → Type) (encIndex : ∀ p, Index p ↪ List Bool) :
    ParamIndex Param Index where
  param : encParam,
  index : (encIndex param) using (encIndex param).injective

/-- Parameter-indexed sparse polynomial list `(param, Q_I)` emitted by `genPoly`. -/
structure SparsePolyList (Param : Type) (prime : Param → ℕ) where
  /-- Runtime parameters fixing `prime param`. -/
  param : Param
  /-- One list of sparse terms per output coordinate. -/
  polys : List (List (SparseTerm (prime param)))

/-- Framed binary encoding of `SparsePolyList`. -/
enc_structure encSparsePolyList (Param : Type) (encParam : Param ↪ List Bool)
    (prime : Param → ℕ) : SparsePolyList Param prime where
  param : encParam,
  polys : (encList (encList (encSparseTerm (prime param))))
    using (encList (encList (encSparseTerm (prime param)))).injective

/-- Parameter-indexed joint seed pair `(param, (P, S))`. -/
structure ParamSeedPair (Param : Type) (pubLen privLen prime : Param → ℕ) where
  /-- Runtime parameters. -/
  param : Param
  /-- Joint public/private seed pair `(P, S)`. -/
  seeds : SeedPair (pubLen param) (privLen param) (prime param)

/-- Framed binary encoding of `ParamSeedPair`. -/
enc_structure encParamSeedPair (Param : Type) (encParam : Param ↪ List Bool)
    (pubLen : Param → ℕ) (privLen : Param → ℕ) (prime : Param → ℕ) :
    ParamSeedPair Param pubLen privLen prime where
  param : encParam,
  seeds : (encSeedPair (pubLen param) (privLen param) (prime param))
    using (encSeedPair (pubLen param) (privLen param) (prime param)).injective

/-- Structured input to `Eval(param, I, (P, S))`. -/
structure EvalInput (Param : Type) (pubLen privLen prime : Param → ℕ) (Index : Param → Type) where
  /-- Runtime parameters. -/
  param : Param
  /-- Function index `I`. -/
  index : Index param
  /-- Joint public/private seed pair `(P, S)`. -/
  seeds : SeedPair (pubLen param) (privLen param) (prime param)

/-- Framed binary encoding of `EvalInput`. -/
enc_structure encEvalInput (Param : Type) (encParam : Param ↪ List Bool)
    (pubLen : Param → ℕ) (privLen : Param → ℕ) (prime : Param → ℕ)
    (Index : Param → Type) (encIndex : ∀ p, Index p ↪ List Bool) :
    EvalInput Param pubLen privLen prime Index where
  param : encParam,
  index : (encIndex param) using (encIndex param).injective,
  seeds : (encSeedPair (pubLen param) (privLen param) (prime param))
    using (encSeedPair (pubLen param) (privLen param) (prime param)).injective

/-- Parameter-indexed output vector `(param, y)` over `ZMod (prime param)`. -/
structure ParamOutput (Param : Type) (outLen prime : Param → ℕ) where
  /-- Runtime parameters. -/
  param : Param
  /-- Output vector `y ∈ (ZMod (prime param))^{outLen param}`. -/
  output : Fin (outLen param) → ZMod (prime param)

/-- Framed binary encoding of `ParamOutput`. -/
enc_structure encParamOutput (Param : Type) (encParam : Param ↪ List Bool)
    (outLen : Param → ℕ) (prime : Param → ℕ) : ParamOutput Param outLen prime where
  param : encParam,
  output : (PrimeLWE.encZModVec (outLen param) (prime param))
    using (PrimeLWE.encZModVec (outLen param) (prime param)).injective

/-- Distinguisher view `(I, P, y)` exposing function index `I`, public seed `P`, and output `y`
(JLS21, Definitions 3.2 and 5.2, pp. 7, 23). -/
structure IndexSeedOutput (Index : Type) (nPub m p : ℕ) where
  /-- Function index `I`. -/
  index : Index
  /-- Public seed vector `P ∈ (ZMod p)^{nPub}`. -/
  pubSeed : Fin nPub → ZMod p
  /-- Output vector `y ∈ (ZMod p)^m`. -/
  output : Fin m → ZMod p

/-- Framed binary encoding of `IndexSeedOutput`. -/
enc_structure encIndexSeedOutput (Index : Type) (encIndex : Index ↪ List Bool)
    (nPub : ℕ) (m : ℕ) (p : ℕ) : IndexSeedOutput Index nPub m p where
  index : encIndex,
  pubSeed : (PrimeLWE.encZModVec nPub p),
  output : (PrimeLWE.encZModVec m p)

/-- Embed a Boolean value into `ZMod p` as `0` (`false`) or `1` (`true`). -/
@[expose] def boolToZMod (p : ℕ) (b : Bool) : ZMod p := if b then 1 else 0

/-- `boolToZMod p false = 0`. -/
@[simp, scoped grind =] theorem boolToZMod_false (p : ℕ) : boolToZMod p false = 0 := rfl

/-- `boolToZMod p true = 1`. -/
@[simp, scoped grind =] theorem boolToZMod_true (p : ℕ) : boolToZMod p true = 1 := rfl

/-- `(arith-NC^0, deg 2)` certificate for an index-parameterized evaluator `eval` over
`ZMod (prime p)` (JLS21, Definition 3.3, p. 7): constant public degree `pubDeg`, private degree
at most `2`, and a deterministic polynomial-time compiler `genPoly` generating the explicit sparse
polynomial tuple `Q_I` from `(p, I)`. -/
structure HasArithNC0Deg2 {Param : Type} (encParam : Param ↪ List Bool)
    (prime pubLen privLen outLen : Param → ℕ)
    (Index : Param → Type) (encIndex : ∀ p, Index p ↪ List Bool)
    (eval : (p : Param) → Index p → (Fin (pubLen p) → ZMod (prime p)) →
      (Fin (privLen p) → ZMod (prime p)) → (Fin (outLen p) → ZMod (prime p))) where
  /-- Constant degree bound in the public seed `P`. -/
  pubDeg : ℕ
  /-- Deterministic polynomial-time generator emitting `Q_I` as sparse term lists. -/
  genPoly : (p : Param) → Index p → List (List (SparseTerm (prime p)))
  /-- `genPoly` is computable in deterministic polynomial time from `(p, I)`. -/
  genPoly_poly : ComputableInPolyTime
    (fun x : ParamIndex Param Index =>
      (⟨x.param, genPoly x.param x.index⟩ : SparsePolyList Param prime))
    (encParamIndex Param encParam Index encIndex)
    (encSparsePolyList Param encParam prime)
  /-- `genPoly p I` emits exactly `outLen p` coordinate polynomials. -/
  genPoly_length : ∀ p I, (genPoly p I).length = outLen p
  /-- Every emitted term uses in-range variable indices and bidegree at most `(pubDeg, 2)`. -/
  terms_valid : ∀ p I, ∀ q ∈ genPoly p I, ∀ t ∈ q,
    (∀ i ∈ t.pubVars, i < pubLen p) ∧ (∀ j ∈ t.privVars, j < privLen p) ∧
    t.pubVars.length ≤ pubDeg ∧ t.privVars.length ≤ 2
  /-- Evaluating the emitted sparse polynomials matches `eval` on every `(I, P, S)`. -/
  eval_eq_poly : ∀ p I pub priv (j : Fin (outLen p)),
    eval p I pub priv j =
      MvPolynomial.eval (Sum.elim pub priv)
        (sparsePolyToMvPoly (pubLen p) (privLen p) ((genPoly p I).getD j.val []))

namespace HasArithNC0Deg2
variable {Param : Type} {encParam : Param ↪ List Bool} {prime pubLen privLen outLen : Param → ℕ}
variable {Index : Param → Type} {encIndex : ∀ p, Index p ↪ List Bool}
variable {eval : (p : Param) → Index p → (Fin (pubLen p) → ZMod (prime p)) →
  (Fin (privLen p) → ZMod (prime p)) → (Fin (outLen p) → ZMod (prime p))}

/-- The multivariate polynomial `Q_{I, j}` generated for output coordinate `j`. -/
@[expose] noncomputable def poly (h : HasArithNC0Deg2 encParam prime pubLen privLen outLen
    Index encIndex eval) (p : Param) (I : Index p) (j : Fin (outLen p)) :
    MvPolynomial (Fin (pubLen p) ⊕ Fin (privLen p)) (ZMod (prime p)) :=
  sparsePolyToMvPoly (pubLen p) (privLen p) ((h.genPoly p I).getD j.val [])

/-- Every coordinate polynomial `h.poly p I j` has bidegree at most `(h.pubDeg, 2)`. -/
theorem bidegree (h : HasArithNC0Deg2 encParam prime pubLen privLen outLen Index encIndex eval)
    (p : Param) (I : Index p) (j : Fin (outLen p)) :
    HasBidegree (h.poly p I j) h.pubDeg 2 := by
  have hj : j.val < (h.genPoly p I).length := (h.genPoly_length p I).symm ▸ j.isLt
  refine hasBidegree_sparsePolyToMvPoly fun t ht => ?_
  have hmem : (h.genPoly p I).getD j.val [] ∈ h.genPoly p I := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  have hv := h.terms_valid p I _ hmem t ht
  exact ⟨hv.2.2.1, hv.2.2.2⟩

/-- Support cardinality of `h.poly p I j` is bounded by the emitted sparse term list length. -/
theorem support_card_le (h : HasArithNC0Deg2 encParam prime pubLen privLen outLen
    Index encIndex eval) (p : Param) (I : Index p) (j : Fin (outLen p)) :
    (h.poly p I j).support.card ≤ ((h.genPoly p I).getD j.val []).length :=
  card_support_sparsePolyToMvPoly_le _
end HasArithNC0Deg2

private theorem pow_le_of_le_exp {d₁ d₂ m κ : ℕ} (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) (hm : m ^ d₂ ≤ κ) :
    m ^ d₁ ≤ κ := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact (Nat.zero_pow hd₁).symm ▸ Nat.zero_le κ
  · exact (Nat.pow_le_pow_right hpos hd).trans hm

/-! ### Structured-seed pseudorandom generator (`SPRGScheme`, JLS21 Defs 3.1-3.3, p. 7) -/

/-- **Structured-seed PRG (`sPRG`)** over `ZMod (prime κ)` (JLS21, Definitions 3.1-3.3, p. 7). -/
structure SPRGScheme where
  /-- Prime modulus schedule `p(κ)`. -/
  prime : ℕ → ℕ
  /-- Primality of `prime κ` for every `κ`. -/
  [prime_fact : ∀ κ, Fact (Nat.Prime (prime κ))]
  /-- Type of function indices `I` sampled by `IdSamp(1^κ, 1^n)`. -/
  Index : ℕ → ℕ → Type
  /-- Injective bit-string encoding of function indices at `(κ, n)`. -/
  encIndex : (κ n : ℕ) → Index κ n ↪ List Bool
  /-- Public seed length `|P|` at `(κ, n)`. -/
  pubLen : ℕ → ℕ → ℕ
  /-- Private seed length `|S|` at `(κ, n)`. -/
  privLen : ℕ → ℕ → ℕ
  /-- Output length `m` at `(κ, n)`. -/
  outLen : ℕ → ℕ → ℕ
  /-- Function-index sampler `IdSamp(1^κ, 1^n)`. -/
  idSamp : (κ n : ℕ) → ProbComp (Index κ n)
  /-- Joint public/private seed sampler `SdSamp(1^κ, 1^n, I) → (P, S)`. -/
  sdSamp : (κ n : ℕ) → Index κ n → ProbComp (SeedPair (pubLen κ n) (privLen κ n) (prime κ))
  /-- Deterministic polynomial evaluator `Eval(1^κ, 1^n, I, P, S)`. -/
  eval : (κ n : ℕ) → Index κ n → (Fin (pubLen κ n) → ZMod (prime κ)) →
    (Fin (privLen κ n) → ZMod (prime κ)) → (Fin (outLen κ n) → ZMod (prime κ))
  /-- `(arith-NC^0, deg 2)` sparse polynomial representation efficiently generated from `I`. -/
  arithPoly : HasArithNC0Deg2 encSPRGParam
    (fun p => prime p.secParam) (fun p => pubLen p.secParam p.seedParam)
    (fun p => privLen p.secParam p.seedParam) (fun p => outLen p.secParam p.seedParam)
    (fun p => Index p.secParam p.seedParam) (fun p => encIndex p.secParam p.seedParam)
    (fun p => eval p.secParam p.seedParam)
  /-- Combined seed-length bound `|P| + |S| ≤ poly(κ) * (n + 1)`. -/
  seedLen_bound : HasLinearSeedLen pubLen privLen
  /-- Genuine uniform polynomial output stretch `τ > 1` in `n`. -/
  stretch : HasPolyStretch outLen

attribute [instance] SPRGScheme.prime_fact

namespace SPRGScheme
variable (S : SPRGScheme)

/-- Uniform strict-PPT efficiency of an `SPRGScheme`. -/
structure IsPPT : Prop where
  /-- `idSamp` is uniform strict PPT on `(1^κ, 1^n)`. -/
  idSamp_ppt : IsPPTOn encSPRGParam
    (encParamIndex SPRGParam encSPRGParam
      (fun p => S.Index p.secParam p.seedParam) (fun p => S.encIndex p.secParam p.seedParam))
    (fun p => (fun idx => (⟨p, idx⟩ : ParamIndex SPRGParam
      (fun q => S.Index q.secParam q.seedParam))) <$> S.idSamp p.secParam p.seedParam)
  /-- `sdSamp` is uniform strict PPT on `(1^κ, 1^n, I)`. -/
  sdSamp_ppt : IsPPTOn
    (encParamIndex SPRGParam encSPRGParam
      (fun p => S.Index p.secParam p.seedParam) (fun p => S.encIndex p.secParam p.seedParam))
    (encParamSeedPair SPRGParam encSPRGParam
      (fun p => S.pubLen p.secParam p.seedParam) (fun p => S.privLen p.secParam p.seedParam)
      (fun p => S.prime p.secParam))
    (fun x => (fun sd => (⟨x.param, sd⟩ : ParamSeedPair SPRGParam
      (fun q => S.pubLen q.secParam q.seedParam) (fun q => S.privLen q.secParam q.seedParam)
      (fun q => S.prime q.secParam))) <$> S.sdSamp x.param.secParam x.param.seedParam x.index)
  /-- `eval` is deterministic polynomial time on `(1^κ, 1^n, I, (P, S))`. -/
  eval_poly : ComputableInPolyTime
    (fun x : EvalInput SPRGParam
        (fun p => S.pubLen p.secParam p.seedParam) (fun p => S.privLen p.secParam p.seedParam)
        (fun p => S.prime p.secParam) (fun p => S.Index p.secParam p.seedParam) =>
      (⟨x.param, S.eval x.param.secParam x.param.seedParam x.index
        x.seeds.pubSeed x.seeds.privSeed⟩ :
        ParamOutput SPRGParam (fun p => S.outLen p.secParam p.seedParam)
          (fun p => S.prime p.secParam)))
    (encEvalInput SPRGParam encSPRGParam
      (fun p => S.pubLen p.secParam p.seedParam) (fun p => S.privLen p.secParam p.seedParam)
      (fun p => S.prime p.secParam) (fun p => S.Index p.secParam p.seedParam)
      (fun p => S.encIndex p.secParam p.seedParam))
    (encParamOutput SPRGParam encSPRGParam
      (fun p => S.outLen p.secParam p.seedParam) (fun p => S.prime p.secParam))

/-- Real `sPRG` word distribution at `(κ, n)`: encoded `(I, P, eval κ n I P S)`. -/
@[expose] noncomputable def realDist (κ n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval do
    let idx ← S.idSamp κ n
    let sd ← S.sdSamp κ n idx
    return (⟨idx, sd.pubSeed, S.eval κ n idx sd.pubSeed sd.privSeed⟩ :
      IndexSeedOutput (S.Index κ n) (S.pubLen κ n) (S.outLen κ n) (S.prime κ))).map
    (encIndexSeedOutput _ (S.encIndex κ n) (S.pubLen κ n) (S.outLen κ n) (S.prime κ))

/-- Ideal `sPRG` word distribution at `(κ, n)`: encoded `(I, P, r)` for marginal `(I, P)` and
uniform bits `r ∈ {0, 1}^m` embedded in `ZMod (prime κ)`. -/
@[expose] noncomputable def idealDist (κ n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval do
    let idx ← S.idSamp κ n
    let sd ← S.sdSamp κ n idx
    return (idx, sd.pubSeed)).bind fun p =>
    (PMF.uniformOfFintype (Cslib.BitString (S.outLen κ n))).map fun bits =>
      encIndexSeedOutput _ (S.encIndex κ n) (S.pubLen κ n) (S.outLen κ n) (S.prime κ)
        ⟨p.1, p.2, fun j => boolToZMod (S.prime κ) (bits j)⟩

/-- Concrete `(sizeBound, err)`-pseudorandomness of `S` at `(κ, n)` and width `w`. -/
@[expose] def IsPseudorandom (κ n w sizeBound : ℕ) (err : ℝ≥0) : Prop :=
  CircuitIndistinguishableAt w sizeBound err (S.realDist κ n) (S.idealDist κ n)

/-- Monotonicity of concrete `sPRG` pseudorandomness in `(sizeBound, err)`. -/
theorem IsPseudorandom.mono {S : SPRGScheme} {κ n w sizeBound₁ sizeBound₂ : ℕ} {err₁ err₂ : ℝ≥0}
    (h : S.IsPseudorandom κ n w sizeBound₂ err₁) (hsize : sizeBound₁ ≤ sizeBound₂)
    (herr : err₁ ≤ err₂) : S.IsPseudorandom κ n w sizeBound₁ err₂ :=
  CircuitIndistinguishableAt.mono h hsize herr

/-- Sub-exponential-size `(2 ^ m, err κ)`-pseudorandomness across all polynomially bounded
seed-length schedules `n` at reciprocal exponent `d > 0`. -/
@[expose] def IsSubExpPseudorandomWithError (d : ℕ) (err : ℕ → ℝ≥0) : Prop :=
  0 < d ∧ ∀ n : ℕ → ℕ, PolynomiallyBounded n →
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
      ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ → S.IsPseudorandom κ (n κ) (width κ) (2 ^ m) (err κ)

/-- Enlarging `d` or `err` preserves `IsSubExpPseudorandomWithError`. -/
theorem IsSubExpPseudorandomWithError.mono {S : SPRGScheme} {d₁ d₂ : ℕ} {err₁ err₂ : ℕ → ℝ≥0}
    (h : S.IsSubExpPseudorandomWithError d₁ err₁) (hd : d₁ ≤ d₂)
    (herr : ∀ᶠ κ in atTop, err₁ κ ≤ err₂ κ) : S.IsSubExpPseudorandomWithError d₂ err₂ := by
  obtain ⟨hd₁, hsec⟩ := h
  refine ⟨lt_of_lt_of_le hd₁ hd, fun n hn => ?_⟩
  obtain ⟨w, hw, hS⟩ := hsec n hn
  refine ⟨w, hw, ?_⟩
  filter_upwards [hS, herr] with κ hκ hle m hm
  exact (hκ m (pow_le_of_le_exp hd₁ hd hm)).mono le_rfl hle

/-- Full sub-exponential pseudorandomness of `S` across all polynomially bounded `n`. -/
@[expose] def IsSubExpPseudorandom (d : ℕ) : Prop :=
  0 < d ∧ ∀ n : ℕ → ℕ, PolynomiallyBounded n →
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
      SubExpCircuitIndistinguishableWithExp d width
        (fun κ => S.realDist κ (n κ)) (fun κ => S.idealDist κ (n κ))

/-- Full sub-exponential pseudorandomness implies `IsSubExpPseudorandomWithError` for `γ > 0`. -/
theorem IsSubExpPseudorandom.toSubExpWithError_const {S : SPRGScheme} {d : ℕ}
    (h : S.IsSubExpPseudorandom d) {γ : ℝ≥0} (hγ : 0 < γ) :
    S.IsSubExpPseudorandomWithError d (fun _ => γ) := by
  obtain ⟨hd, hsec⟩ := h
  have hrootLow : PolynomiallyLowerBounded (Nat.nthRoot d) :=
    ⟨1, d, fun κ => by simpa only [one_mul] using (Nat.lt_pow_nthRoot_add_one hd.ne' κ).le⟩
  have hev : ∀ᶠ κ in atTop, ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹ ≤ γ := by
    have h0 := negligible_inv_two_pow_of_polynomiallyLowerBounded hrootLow 0
    simp only [pow_zero, one_mul] at h0
    exact (h0.eventually (Iio_mem_nhds hγ)).mono fun _ hlt => hlt.le
  refine ⟨hd, fun n hn => ?_⟩
  obtain ⟨w, hw, -, -, -, hS⟩ := hsec n hn
  refine ⟨w, hw, ?_⟩
  filter_upwards [hS, hev] with κ hκ hle m hm
  exact (hκ (Nat.nthRoot d κ) (Nat.pow_nthRoot_le (Or.inl hd.ne'))).mono
    (Nat.pow_le_pow_right (by omega) ((Nat.le_nthRoot_iff hd.ne').2 hm)) hle
end SPRGScheme

/-! ### Perturbation-resilient generator (`DeltaRGScheme`, JLS21 Defs 5.1-5.3, pp. 23-24) -/

/-- **Perturbation-resilient generator (`DeltaRG`)** over `ZMod (prime κ)` (JLS21, Definitions
5.1-5.3, pp. 23-24), parameterized by runtime `(κ, n, B)`. -/
structure DeltaRGScheme where
  /-- Prime modulus schedule `p(κ)`. -/
  prime : ℕ → ℕ
  /-- Primality of `prime κ` for every `κ`. -/
  [prime_fact : ∀ κ, Fact (Nat.Prime (prime κ))]
  /-- Type of function indices `I` sampled by `SetupPoly(1^κ, 1^n, 1^B)`. -/
  Index : ℕ → ℕ → ℕ → Type
  /-- Injective bit-string encoding of function indices at `(κ, n, B)`. -/
  encIndex : (κ n B : ℕ) → Index κ n B ↪ List Bool
  /-- Public seed length `|P|` at `(κ, n, B)`. -/
  pubLen : ℕ → ℕ → ℕ → ℕ
  /-- Private seed length `|S|` at `(κ, n, B)`. -/
  privLen : ℕ → ℕ → ℕ → ℕ
  /-- Output length `m` at `(κ, n, B)`. -/
  outLen : ℕ → ℕ → ℕ → ℕ
  /-- Function-index sampler `SetupPoly(1^κ, 1^n, 1^B)`. -/
  setupPoly : (κ n B : ℕ) → ProbComp (Index κ n B)
  /-- Joint public/private seed sampler `SetupSeed(1^κ, 1^n, 1^B, I) → (P, S)`. -/
  setupSeed : (κ n B : ℕ) → Index κ n B →
    ProbComp (SeedPair (pubLen κ n B) (privLen κ n B) (prime κ))
  /-- Deterministic polynomial evaluator `Eval(1^κ, 1^n, 1^B, I, P, S)`. -/
  eval : (κ n B : ℕ) → Index κ n B → (Fin (pubLen κ n B) → ZMod (prime κ)) →
    (Fin (privLen κ n B) → ZMod (prime κ)) → (Fin (outLen κ n B) → ZMod (prime κ))
  /-- `(arith-NC^0, deg 2)` sparse polynomial representation efficiently generated from `I`. -/
  arithPoly : HasArithNC0Deg2 encDeltaRGParam
    (fun p => prime p.secParam) (fun p => pubLen p.secParam p.seedParam p.pertBound)
    (fun p => privLen p.secParam p.seedParam p.pertBound)
    (fun p => outLen p.secParam p.seedParam p.pertBound)
    (fun p => Index p.secParam p.seedParam p.pertBound)
    (fun p => encIndex p.secParam p.seedParam p.pertBound)
    (fun p => eval p.secParam p.seedParam p.pertBound)
  /-- Combined seed-length bound `|P| + |S| ≤ poly(κ, log B) * (n + 1)`. -/
  seedLen_bound : HasDeltaLinearSeedLen pubLen privLen
  /-- Genuine uniform polynomial output stretch `τ > 1` in `n`. -/
  stretch : HasPolyStretch (fun p : ℕ × ℕ => fun n => outLen p.1 n p.2)

attribute [instance] DeltaRGScheme.prime_fact

namespace DeltaRGScheme
variable (D : DeltaRGScheme)

/-- Uniform strict-PPT efficiency of a `DeltaRGScheme`. -/
structure IsPPT : Prop where
  /-- `setupPoly` is uniform strict PPT on `(1^κ, 1^n, 1^B)`. -/
  setupPoly_ppt : IsPPTOn encDeltaRGParam
    (encParamIndex DeltaRGParam encDeltaRGParam
      (fun p => D.Index p.secParam p.seedParam p.pertBound)
      (fun p => D.encIndex p.secParam p.seedParam p.pertBound))
    (fun p => (fun idx => (⟨p, idx⟩ : ParamIndex DeltaRGParam
      (fun q => D.Index q.secParam q.seedParam q.pertBound))) <$>
        D.setupPoly p.secParam p.seedParam p.pertBound)
  /-- `setupSeed` is uniform strict PPT on `(1^κ, 1^n, 1^B, I)`. -/
  setupSeed_ppt : IsPPTOn
    (encParamIndex DeltaRGParam encDeltaRGParam
      (fun p => D.Index p.secParam p.seedParam p.pertBound)
      (fun p => D.encIndex p.secParam p.seedParam p.pertBound))
    (encParamSeedPair DeltaRGParam encDeltaRGParam
      (fun p => D.pubLen p.secParam p.seedParam p.pertBound)
      (fun p => D.privLen p.secParam p.seedParam p.pertBound)
      (fun p => D.prime p.secParam))
    (fun x => (fun sd => (⟨x.param, sd⟩ : ParamSeedPair DeltaRGParam
      (fun q => D.pubLen q.secParam q.seedParam q.pertBound)
      (fun q => D.privLen q.secParam q.seedParam q.pertBound)
      (fun q => D.prime q.secParam))) <$>
        D.setupSeed x.param.secParam x.param.seedParam x.param.pertBound x.index)
  /-- `eval` is deterministic polynomial time on `(1^κ, 1^n, 1^B, I, (P, S))`. -/
  eval_poly : ComputableInPolyTime
    (fun x : EvalInput DeltaRGParam
        (fun p => D.pubLen p.secParam p.seedParam p.pertBound)
        (fun p => D.privLen p.secParam p.seedParam p.pertBound)
        (fun p => D.prime p.secParam)
        (fun p => D.Index p.secParam p.seedParam p.pertBound) =>
      (⟨x.param, D.eval x.param.secParam x.param.seedParam x.param.pertBound x.index
        x.seeds.pubSeed x.seeds.privSeed⟩ :
        ParamOutput DeltaRGParam (fun p => D.outLen p.secParam p.seedParam p.pertBound)
          (fun p => D.prime p.secParam)))
    (encEvalInput DeltaRGParam encDeltaRGParam
      (fun p => D.pubLen p.secParam p.seedParam p.pertBound)
      (fun p => D.privLen p.secParam p.seedParam p.pertBound)
      (fun p => D.prime p.secParam)
      (fun p => D.Index p.secParam p.seedParam p.pertBound)
      (fun p => D.encIndex p.secParam p.seedParam p.pertBound))
    (encParamOutput DeltaRGParam encDeltaRGParam
      (fun p => D.outLen p.secParam p.seedParam p.pertBound)
      (fun p => D.prime p.secParam))

/-- Every supported output coordinate of `D` has centered magnitude at most `outBound κ n B`. -/
@[expose] def HasBoundedOutputs (outBound : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ κ n B, ∀ idx ∈ (ProbComp.eval (D.setupPoly κ n B)).support,
    ∀ sd ∈ (ProbComp.eval (D.setupSeed κ n B idx)).support,
      ∀ j, (ZMod.valMinAbs (D.eval κ n B idx sd.pubSeed sd.privSeed j)).natAbs ≤
        outBound κ n B

/-- Enlarging `outBound` preserves `HasBoundedOutputs`. -/
theorem HasBoundedOutputs.mono {D : DeltaRGScheme} {b₁ b₂ : ℕ → ℕ → ℕ → ℕ}
    (h : D.HasBoundedOutputs b₁) (hle : ∀ κ n B, b₁ κ n B ≤ b₂ κ n B) :
    D.HasBoundedOutputs b₂ :=
  fun κ n B idx hidx sd hsd j => (h κ n B idx hidx sd hsd j).trans (hle κ n B)

/-- Real `DeltaRG` word distribution at `(κ, n, B)`: encoded `(I, P, eval κ n B I P S)`. -/
@[expose] noncomputable def realDist (κ n B : ℕ) : PMF (List Bool) :=
  (ProbComp.eval do
    let idx ← D.setupPoly κ n B
    let sd ← D.setupSeed κ n B idx
    return (⟨idx, sd.pubSeed, D.eval κ n B idx sd.pubSeed sd.privSeed⟩ :
      IndexSeedOutput (D.Index κ n B) (D.pubLen κ n B) (D.outLen κ n B) (D.prime κ))).map
    (encIndexSeedOutput _ (D.encIndex κ n B) (D.pubLen κ n B) (D.outLen κ n B) (D.prime κ))

/-- Perturbed `DeltaRG` distribution at `(κ, n, B)` for shift `δ`: encoded
`(I, P, eval κ n B I P S + δ)`. -/
@[expose] noncomputable def perturbedDist (κ n B : ℕ) (δ : Fin (D.outLen κ n B) → ℤ) :
    PMF (List Bool) :=
  (ProbComp.eval do
    let idx ← D.setupPoly κ n B
    let sd ← D.setupSeed κ n B idx
    return (⟨idx, sd.pubSeed,
      fun j => D.eval κ n B idx sd.pubSeed sd.privSeed j + (δ j : ZMod (D.prime κ))⟩ :
      IndexSeedOutput (D.Index κ n B) (D.pubLen κ n B) (D.outLen κ n B) (D.prime κ))).map
    (encIndexSeedOutput _ (D.encIndex κ n B) (D.pubLen κ n B) (D.outLen κ n B) (D.prime κ))

/-- Zero perturbation recovers `realDist`. -/
@[simp, scoped grind =]
theorem perturbedDist_zero (κ n B : ℕ) : D.perturbedDist κ n B 0 = D.realDist κ n B := by
  simp [perturbedDist, realDist]

/-- Concrete `(sizeBound, err)`-perturbation resilience over `δ ∈ [-B, B]` (JLS21 Defs 5.2-5.3,
pp. 23-24). -/
@[expose] def IsPerturbationResilient (κ n B w sizeBound : ℕ) (err : ℝ≥0) : Prop :=
  ∀ δ : Fin (D.outLen κ n B) → ℤ, (∀ j, (δ j).natAbs ≤ B) →
    CircuitIndistinguishableAt w sizeBound err (D.realDist κ n B) (D.perturbedDist κ n B δ)

/-- Monotonicity of perturbation resilience in `sizeBound` (antitone) and `err` (monotone). -/
theorem IsPerturbationResilient.mono {D : DeltaRGScheme} {κ n B w sizeBound₁ sizeBound₂ : ℕ}
    {err₁ err₂ : ℝ≥0} (h : D.IsPerturbationResilient κ n B w sizeBound₂ err₁)
    (hsize : sizeBound₁ ≤ sizeBound₂) (herr : err₁ ≤ err₂) :
    D.IsPerturbationResilient κ n B w sizeBound₁ err₂ := fun δ hδ =>
  (h δ hδ).mono hsize herr

/-- Two perturbations `δ₀, δ₁ ∈ [-B, B]` yield `(sizeBound, 2 * err)`-indistinguishable views. -/
theorem IsPerturbationResilient.two_perturbations {D : DeltaRGScheme} {κ n B w sizeBound : ℕ}
    {err : ℝ≥0} (h : D.IsPerturbationResilient κ n B w sizeBound err)
    {δ₀ δ₁ : Fin (D.outLen κ n B) → ℤ}
    (hδ₀ : ∀ j, (δ₀ j).natAbs ≤ B) (hδ₁ : ∀ j, (δ₁ j).natAbs ≤ B) :
    CircuitIndistinguishableAt w sizeBound (2 * err)
      (D.perturbedDist κ n B δ₀) (D.perturbedDist κ n B δ₁) := by
  simpa only [two_mul] using (h δ₀ hδ₀).symm.trans (h δ₁ hδ₁)

/-- Asymptotic sub-exponential-size perturbation resilience across all polynomially bounded
`(n, B)` schedules. -/
@[expose] def IsSubExpPerturbationResilient (d : ℕ) (err : ℕ → ℝ≥0) : Prop :=
  0 < d ∧ ∀ (n B : ℕ → ℕ), PolynomiallyBounded n → PolynomiallyBounded B →
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
      ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ →
        D.IsPerturbationResilient κ (n κ) (B κ) (width κ) (2 ^ m) (err κ)

/-- Enlarging `d` or `err` preserves `IsSubExpPerturbationResilient`. -/
theorem IsSubExpPerturbationResilient.mono {D : DeltaRGScheme} {d₁ d₂ : ℕ} {err₁ err₂ : ℕ → ℝ≥0}
    (h : D.IsSubExpPerturbationResilient d₁ err₁) (hd : d₁ ≤ d₂)
    (herr : ∀ᶠ κ in atTop, err₁ κ ≤ err₂ κ) :
    D.IsSubExpPerturbationResilient d₂ err₂ := by
  obtain ⟨hd₁, hsec⟩ := h
  refine ⟨lt_of_lt_of_le hd₁ hd, fun n B hn hB => ?_⟩
  obtain ⟨w, hw, hS⟩ := hsec n B hn hB
  refine ⟨w, hw, ?_⟩
  filter_upwards [hS, herr] with κ hκ herrκ m hm
  exact (hκ m (pow_le_of_le_exp hd₁ hd hm)).mono le_rfl herrκ
end DeltaRGScheme

end Cslib.Crypto.Obfuscation.SPRG
