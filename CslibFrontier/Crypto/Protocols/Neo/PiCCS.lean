/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Crypto.Protocols.Neo.Folding

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.TotalDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# SuperNeo CCS Sumcheck Reduction `Π_CCS`

Formalizes the CCS-to-evaluation-claim sumcheck interactive reduction `Π_CCS` of Nguyen & Setty
(CRYPTO 2026), *Neo and SuperNeo: Post-Quantum Folding with Pay-per-Bit Costs over Small Fields*
([NguyenSetty2026], IACR ePrint 2026/242, Section 7.3 and Appendix B.2, pp. 30–31, 42–48).

## Scope

1. **Input/output types and witness slicing**:
   `PiCCSInput`, `PiCCSWit`, `piCCSInputRel` (`CCS(b, L)^K × CE(b, L)^k`), `extractSuffixWit`,
   `piCCSExtractFromOutput`, and Eq. (13) prefix reconstruction
   (`assembleWitness_extractSuffixWit_of_pubIn_eq`).
2. **Exact `Π_CCS` polynomials, degree bounds, and Lemma 9**:
   `idxK`, `idxA`, `piCCSNormFactor` (`piCCSNormFactor_eval_eq_zero_iff`), `piCCSConstraintPoly`,
   `piCCSNormPoly`, `piCCSEvalKPoly`, `piCCSEvalAPoly`, `piCCSSumcheckPoly`, `piCCSTarget`,
   `piCCSSymbolicResidual`, exact degree bounds (`degreeOf_piCCSSumcheckPoly_le`,
   `totalDegree_piCCSSymbolicResidual_le`), and **Lemma 9** (`piCCSSymbolicResidual_eq_zero_iff`).
3. **Interactive reduction `piCCSReduction` and Lemma 10 completeness**:
   builds `piCCSVerifier` and `piCCSReduction` on `Cslib.Interactive.Reduction` composing
   challenge sampling, `Sumcheck.bundleRounds`, and step-3/4 evaluation verification; proves
   **Lemma 10** (`piCCS_complete`) perfect completeness (`0` error).
4. **Appendix B.2 soundness and Lemma 7 strong reduction**:
   proves witness-independent round-by-round soundness (`piCCSVerifier_rbrSound`,
   `piCCSVerifier_sound`), Appendix B.2 Eq. (14) agreeing-witness bound (`piCCS_agree_succ_le`),
   and **Lemma 7** (`piCCS_strongReduction`, `StrongReductionRel` with commitment projection
   `piRLCCommProj` and exact error `ε_SZ + ε_SC`).

## References

* [W. Nguyen and S. Setty, *Neo and SuperNeo: Post-Quantum Folding with Pay-per-Bit Costs over
  Small Fields*][NguyenSetty2026], IACR ePrint 2026/242 (CRYPTO 2026), Section 7.3 and
  Appendix B.2.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Neo

open MvPolynomial Cslib Cslib.BitString Cslib.Crypto Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Probability
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Section 1: Input/Output Types, Witness Slicing, and Helper Identities -/

section InputAndHelpers

/-- Input instance bundle for `Π_CCS` ([NguyenSetty2026], Section 7.3, p. 30): `K_inst` fresh
`CCSInstance`s and `k_inst` accumulated `CEInstance`s sharing evaluation point `cePoint`. -/
structure PiCCSInput (q : ℕ) (C K : Type*) [CommRing K] (s nR_in d t K_inst k_inst : ℕ) where
  /-- Fresh CCS instances `u_1, …, u_K`. -/
  ccsInsts : Fin K_inst → CCSInstance q C nR_in d
  /-- Shared multilinear evaluation point `r ∈ K^s` of the `k_inst` CE instances. -/
  cePoint : Fin s → K
  /-- Existing CE instances `u_{K+1}, …, u_{K+k}`. -/
  ceInsts : Fin k_inst → CEInstance q C K s nR_in d t

/-- Input witness bundle for `Π_CCS`: `K_inst` CCS witness suffixes and `k_inst` full CE witness
vectors. -/
structure PiCCSWit (q nR_in nR_wit d K_inst k_inst : ℕ) where
  /-- Witness suffixes `w_1, …, w_K` for the fresh CCS instances. -/
  ccsWits : Fin K_inst → Fin (nR_wit * d) → ZMod q
  /-- Full witness vectors `z_{K+1}, …, z_{K+k}` for the existing CE instances. -/
  ceWits : Fin k_inst → Fin ((nR_in + nR_wit) * d) → ZMod q

/-- Input relation `CCS(b, L)^K × CE(b, L)^k` for `Π_CCS` ([NguyenSetty2026], Section 7.3,
p. 30). -/
def piCCSInputRel {q s nR_in nR_wit d t K_inst k_inst : ℕ} {C K : Type*} [AddCommGroup C]
    [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (w : PiCCSWit q nR_in nR_wit d K_inst k_inst) : Prop :=
  (∀ i : Fin k_inst, (u.ceInsts i).point = u.cePoint) ∧
    (∀ i : Fin K_inst, CCSRel S b L (u.ccsInsts i) (w.ccsWits i)) ∧
    (∀ i : Fin k_inst, CERel S hnF b L (u.ceInsts i) (w.ceWits i))

/-- Concatenate commitments of all `K_inst + k_inst` input instances. -/
def piCCSComms {q s nR_in d t K_inst k_inst : ℕ} {C K : Type*} [CommRing K]
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst) : Fin (K_inst + k_inst) → C :=
  Fin.addCases (fun i => (u.ccsInsts i).comm) (fun i => (u.ceInsts i).comm)

/-- Concatenate public inputs of all `K_inst + k_inst` input instances. -/
def piCCSPubIns {q s nR_in d t K_inst k_inst : ℕ} {C K : Type*} [CommRing K]
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst) :
    Fin (K_inst + k_inst) → Fin (nR_in * d) → ZMod q :=
  Fin.addCases (fun i => (u.ccsInsts i).pubIn) (fun i => (u.ceInsts i).pubIn)

/-- Concatenate full witness vectors `z_1, …, z_{K+k}` from a `PiCCSWit`. -/
def piCCSFullWits {q s nR_in nR_wit d t K_inst k_inst : ℕ} {C K : Type*} [CommRing K]
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (w : PiCCSWit q nR_in nR_wit d K_inst k_inst) :
    Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q :=
  Fin.addCases (fun i => assembleWitness (u.ccsInsts i).pubIn (w.ccsWits i)) w.ceWits

/-- Extract the witness suffix `z[nR_in * d : ]` from a full witness vector
([NguyenSetty2026], Appendix B.2 step 5, p. 45). -/
def extractSuffixWit {R : Type*} {nR_in nR_wit d : ℕ}
    (z : Fin ((nR_in + nR_wit) * d) → R) : Fin (nR_wit * d) → R :=
  fun p => z (finCongr (Nat.add_mul nR_in nR_wit d).symm (Fin.natAdd (nR_in * d) p))

/-- Reconstruct a `PiCCSWit` from an output witness tuple `zs : Fin (K_inst + k_inst) → …` of
`Π_CCS` ([NguyenSetty2026], Appendix B.2 step 5, p. 45). -/
def piCCSExtractFromOutput {q nR_in nR_wit d K_inst k_inst : ℕ}
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) :
    PiCCSWit q nR_in nR_wit d K_inst k_inst where
  ccsWits i := extractSuffixWit (zs (Fin.castAdd k_inst i))
  ceWits i := zs (Fin.natAdd K_inst i)

/-- **Eq. (13) prefix reconstruction** ([NguyenSetty2026], Appendix B.2, p. 46): whenever
`packNegacyclic x = projInLin (packNegacyclic z)`, reassembling `x` with `extractSuffixWit z`
recovers `z` identically. -/
theorem assembleWitness_extractSuffixWit_of_pubIn_eq {R : Type*} [CommRing R] {nR_in nR_wit d : ℕ}
    {x : Fin (nR_in * d) → R} {z : Fin ((nR_in + nR_wit) * d) → R}
    (hpub : packNegacyclic x = projInLin (Negacyclic R d) nR_in nR_wit (packNegacyclic z)) :
    assembleWitness x (extractSuffixWit z) = z := by
  funext p
  unfold assembleWitness
  by_cases hlt : p.val < nR_in * d
  · let q : Fin (nR_in * d) := ⟨p.val, hlt⟩
    have hp : finCongr (Nat.add_mul nR_in nR_wit d) p = Fin.castAdd (nR_wit * d) q :=
      Fin.ext rfl
    rw [hp, Fin.append_left]
    let jℓ := finProdFinEquiv.symm q
    have hq : finProdFinEquiv jℓ = q := finProdFinEquiv.apply_symm_apply q
    have hval : (finProdFinEquiv (Fin.castAdd nR_wit jℓ.1, jℓ.2)).val = p.val := by
      have := congrArg Fin.val hq
      simpa [finProdFinEquiv, q] using this
    have hj := congrArg (fun f => (f jℓ.1).coeffs jℓ.2) hpub
    simp only [packNegacyclic, projInLin, LinearMap.coe_mk, AddHom.coe_mk,
      Negacyclic.coeffs_ofCoeffs, unflattenPolyVec] at hj
    rw [show finProdFinEquiv (jℓ.1, jℓ.2) = q from hq] at hj
    exact hj.trans (congrArg z (Fin.ext hval))
  · let q : Fin (nR_wit * d) := ⟨p.val - nR_in * d, by
      have hlt' : p.val < nR_in * d + nR_wit * d := by simpa [Nat.add_mul] using p.isLt
      omega⟩
    have hp : finCongr (Nat.add_mul nR_in nR_wit d) p = Fin.natAdd (nR_in * d) q :=
      Fin.ext (by simp [q]; omega)
    rw [hp, Fin.append_right]
    exact congrArg z (Fin.ext (by simp [q]; omega))

/-- Coordinate formula for `negacyclicEvalMLE` (Theorem 10, coefficient form for `Negacyclic`). -/
@[simp, scoped grind =]
theorem negacyclicEvalMLE_coeffs {q s d : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (h : (Fin s → Bool) → Negacyclic (ZMod q) d) (r : Fin s → K) (ℓ : Fin d) :
    (negacyclicEvalMLE h r).coeffs ℓ =
      MvPolynomial.eval r
        (multilinearExtension fun x => algebraMap (ZMod q) K ((h x).coeffs ℓ)) := by
  simp only [negacyclicEvalMLE, ringEvalMLEWith, eval_multilinearExtension_eq_sum,
    Negacyclic.coeffs_sum, Finset.sum_apply, algebraMap_mul_negacyclic_coeffs,
    indicatorWeight_eq_eval_indicatorPoly, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [liftNegacyclicHom, liftNegacyclic, mul_comm]

/-- A `Negacyclic K d` element equals `negacyclicEvalMLE h r` iff every coefficient agrees with
the corresponding multilinear evaluation. -/
theorem negacyclicEvalMLE_eq_iff {q s d : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (y : Negacyclic K d) (h : (Fin s → Bool) → Negacyclic (ZMod q) d) (r : Fin s → K) :
    y = negacyclicEvalMLE h r ↔
      ∀ ℓ : Fin d, y.coeffs ℓ =
        MvPolynomial.eval r
          (multilinearExtension fun x => algebraMap (ZMod q) K ((h x).coeffs ℓ)) := by
  constructor
  · intro hy ℓ; rw [hy, negacyclicEvalMLE_coeffs]
  · intro hℓ; ext ℓ; rw [hℓ ℓ, negacyclicEvalMLE_coeffs]

/-- A multilinear extension vanishes identically iff its cube values vanish everywhere. -/
theorem multilinearExtension_eq_zero_iff' {R : Type*} [CommRing R] {s : ℕ}
    (g : (Fin s → Bool) → R) :
    multilinearExtension g = 0 ↔ ∀ x : Fin s → Bool, g x = 0 := by
  constructor
  · intro h x
    have := congrArg (MvPolynomial.eval (bitPoint (R := R) x)) h
    simpa only [eval_multilinearExtension, map_zero] using this
  · intro h
    simp only [multilinearExtension, h, map_zero, zero_mul, Finset.sum_const_zero]

/-- Symmetry of `eqPoly` on Boolean points: `∑ x, g x * eval (bitPoint x) (eqPoly r)` equals
`eval r (multilinearExtension g)`. -/
theorem sum_mul_eval_bitPoint_eqPoly {R : Type*} [CommRing R] {s : ℕ}
    (g : (Fin s → Bool) → R) (r : Fin s → R) :
    ∑ x : Fin s → Bool, g x * MvPolynomial.eval (bitPoint (R := R) x) (eqPoly r) =
      MvPolynomial.eval r (multilinearExtension g) := by
  rw [eval_multilinearExtension_eq_sum]
  refine Finset.sum_congr rfl fun x _ => congrArg (g x * ·) (eval_eqPoly_bitPoint r x)

end InputAndHelpers

/-! ### Section 2: `Π_CCS` Polynomials, Degree Bounds, and Lemma 9 -/

section PiCCSPolynomials

/-- Challenge exponent index `I_K(i, ℓ) = i + k * ℓ` ([NguyenSetty2026], Section 7.3, p. 30,
0-indexed). -/
def idxK (k_inst : ℕ) {d : ℕ} (i : Fin k_inst) (ℓ : Fin d) : ℕ :=
  i.val + k_inst * ℓ.val

/-- Challenge exponent index `I_A(i, j, ℓ) = i + k * j + k * t * ℓ` ([NguyenSetty2026], Section 7.3,
p. 30, 0-indexed). -/
def idxA (k_inst t : ℕ) {d : ℕ} (i : Fin k_inst) (j : Fin t) (ℓ : Fin d) : ℕ :=
  i.val + k_inst * j.val + k_inst * t * ℓ.val

/-- Strict upper bound `idxK k_inst i ℓ < k_inst * d`. -/
theorem idxK_lt {k_inst d : ℕ} (i : Fin k_inst) (ℓ : Fin d) :
    idxK k_inst i ℓ < k_inst * d := by
  unfold idxK
  have h1 : i.val + k_inst * ℓ.val < k_inst * (ℓ.val + 1) := by
    have := i.isLt; nlinarith
  have h2 : k_inst * (ℓ.val + 1) ≤ k_inst * d := Nat.mul_le_mul_left k_inst ℓ.isLt
  omega

/-- Strict upper bound `idxA k_inst t i j ℓ < k_inst * d * t`. -/
theorem idxA_lt {k_inst t d : ℕ} (i : Fin k_inst) (j : Fin t) (ℓ : Fin d) :
    idxA k_inst t i j ℓ < k_inst * d * t := by
  unfold idxA
  have hi := i.isLt
  have hj := j.isLt
  have hℓ := ℓ.isLt
  have h1 : i.val + k_inst * j.val < k_inst * (j.val + 1) := by nlinarith
  have h2 : k_inst * (j.val + 1) ≤ k_inst * t := Nat.mul_le_mul_left k_inst hj
  have h3 : i.val + k_inst * j.val + k_inst * t * ℓ.val < k_inst * t * (ℓ.val + 1) := by nlinarith
  have h4 : k_inst * t * (ℓ.val + 1) ≤ k_inst * t * d := Nat.mul_le_mul_left _ hℓ
  have h5 : k_inst * t * d = k_inst * d * t := by ring
  omega

/-- Injectivity of `idxK` on `(i, ℓ) : Fin k_inst × Fin d`. -/
theorem idxK_injective {k_inst d : ℕ} {i₁ i₂ : Fin k_inst} {ℓ₁ ℓ₂ : Fin d}
    (h : idxK k_inst i₁ ℓ₁ = idxK k_inst i₂ ℓ₂) : i₁ = i₂ ∧ ℓ₁ = ℓ₂ := by
  unfold idxK at h
  have hk : 0 < k_inst := Nat.pos_of_ne_zero (fun h0 => by have := i₁.isLt; omega)
  have hmod : i₁.val = i₂.val := by
    have := congrArg (· % k_inst) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt]
      using this
  have hdiv : ℓ₁.val = ℓ₂.val := by
    have := congrArg (· / k_inst) h
    simpa [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt i₁.isLt, Nat.div_eq_of_lt i₂.isLt]
      using this
  exact ⟨Fin.ext hmod, Fin.ext hdiv⟩

/-- Injectivity of `idxA` on `(i, j, ℓ) : Fin k_inst × Fin t × Fin d`. -/
theorem idxA_injective {k_inst t d : ℕ} {i₁ i₂ : Fin k_inst} {j₁ j₂ : Fin t} {ℓ₁ ℓ₂ : Fin d}
    (h : idxA k_inst t i₁ j₁ ℓ₁ = idxA k_inst t i₂ j₂ ℓ₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ ℓ₁ = ℓ₂ := by
  unfold idxA at h
  have hk : 0 < k_inst := Nat.pos_of_ne_zero (fun h0 => by have := i₁.isLt; omega)
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h0 => by have := j₁.isLt; omega)
  have hkt : 0 < k_inst * t := Nat.mul_pos hk ht
  have hlt₁ : i₁.val + k_inst * j₁.val < k_inst * t := idxK_lt i₁ j₁
  have hlt₂ : i₂.val + k_inst * j₂.val < k_inst * t := idxK_lt i₂ j₂
  have hℓ : ℓ₁.val = ℓ₂.val := by
    have := congrArg (· / (k_inst * t)) h
    simpa [Nat.add_mul_div_left _ _ hkt, Nat.div_eq_of_lt hlt₁, Nat.div_eq_of_lt hlt₂] using this
  have hij : idxK k_inst i₁ j₁ = idxK k_inst i₂ j₂ := by
    unfold idxK; rw [hℓ] at h; omega
  obtain ⟨rfl, rfl⟩ := idxK_injective hij
  exact ⟨rfl, rfl, Fin.ext hℓ⟩

/-- Range-check polynomial factor `∏_{a ∈ (-b, b)} (p - a)` enforcing centered norm `< b`
([NguyenSetty2026], Section 7.3, p. 30). -/
noncomputable def piCCSNormFactor {K : Type*} [CommRing K] {s : ℕ} (b : ℕ)
    (p : MvPolynomial (Fin s) K) : MvPolynomial (Fin s) K :=
  ∏ a ∈ Finset.Ioo (-(b : ℤ)) (b : ℤ), (p - MvPolynomial.C (a : K))

/-- **Exact norm-check equivalence**: for prime `q` and extension field `K`, the product
`∏_{a ∈ (-b, b)} (ι(v) - a)` vanishes in `K` iff `|v.valMinAbs| < b`. -/
theorem piCCSNormFactor_eval_eq_zero_iff {q b : ℕ} [Fact (Nat.Prime q)] {K : Type*} [Field K]
    [Algebra (ZMod q) K] (v : ZMod q) :
    (∏ a ∈ Finset.Ioo (-(b : ℤ)) (b : ℤ), (algebraMap (ZMod q) K v - (a : K))) = 0 ↔
      |v.valMinAbs| < (b : ℤ) := by
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, h0⟩
    rw [Finset.mem_Ioo] at ha
    have hEq : algebraMap (ZMod q) K v = algebraMap (ZMod q) K (a : ZMod q) := by
      rw [map_intCast]; exact sub_eq_zero.mp h0
    have hv : v = (a : ZMod q) := RingHom.injective (algebraMap (ZMod q) K) hEq
    rw [hv]
    have hle := abs_valMinAbs_intCast_le (q := q) a
    have habs : |a| < (b : ℤ) := abs_lt.mpr ha
    omega
  · intro hlt
    refine ⟨v.valMinAbs, Finset.mem_Ioo.mpr (abs_lt.mp hlt), ?_⟩
    rw [← map_intCast (algebraMap (ZMod q) K), ZMod.coe_valMinAbs, sub_self]

/-- CCS constraint polynomial `F(X; γ)` ([NguyenSetty2026], Section 7.3, p. 30). -/
noncomputable def piCCSConstraintPoly {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) (γ : K) :
    MvPolynomial (Fin s) K :=
  ∑ i : Fin K_inst, MvPolynomial.C (γ ^ i.val) *
    MvPolynomial.aeval
      (fun j : Fin t => multilinearExtension fun x =>
        algebraMap (ZMod q) K (ccsMatVec (S.M j) (zs (Fin.castAdd k_inst i)) x))
      (MvPolynomial.map (algebraMap (ZMod q) K) S.f)

/-- Norm-check polynomial `NC(X; γ)` ([NguyenSetty2026], Section 7.3, p. 30). -/
noncomputable def piCCSNormPoly {q s nR_in nR_wit d K_inst k_inst : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) (γ : K) :
    MvPolynomial (Fin s) K :=
  ∑ i : Fin (K_inst + k_inst), MvPolynomial.C (γ ^ i.val) *
    piCCSNormFactor b
      (multilinearExtension fun x => algebraMap (ZMod q) K (padToCube hnF (zs i) x))

/-- Flattened-witness evaluation polynomial `Eval_K(X; γ)` ([NguyenSetty2026], Section 7.3,
p. 31). -/
noncomputable def piCCSEvalKPoly {q s nR_in nR_wit d K_inst k_inst : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (r : Fin s → K)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) (γ : K) :
    MvPolynomial (Fin s) K :=
  eqPoly r * ∑ i : Fin k_inst, ∑ ℓ : Fin d,
    MvPolynomial.C (γ ^ idxK k_inst i ℓ) *
      multilinearExtension fun x => algebraMap (ZMod q) K
        ((negacyclicMatEval (padMatrix hnF) (packNegacyclic (zs (Fin.natAdd K_inst i))) x).coeffs ℓ)

/-- Matrix-vector evaluation polynomial `Eval_A(X; γ)` ([NguyenSetty2026], Section 7.3, p. 31). -/
noncomputable def piCCSEvalAPoly {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (r : Fin s → K)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) (γ : K) :
    MvPolynomial (Fin s) K :=
  eqPoly r * ∑ i : Fin k_inst, ∑ j : Fin t, ∑ ℓ : Fin d,
    MvPolynomial.C (γ ^ idxA k_inst t i j ℓ) *
      multilinearExtension fun x => algebraMap (ZMod q) K
        ((negacyclicMatEval (S.M j) (packNegacyclic (zs (Fin.natAdd K_inst i))) x).coeffs ℓ)

/-- Full `Π_CCS` sumcheck polynomial `Q(X; α, γ)` ([NguyenSetty2026], Section 7.3, p. 31). -/
noncomputable def piCCSSumcheckPoly {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ) (r : Fin s → K)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (α : Fin s → K) (γ : K) : MvPolynomial (Fin s) K :=
  piCCSEvalKPoly hnF r zs γ +
    MvPolynomial.C (γ ^ (k_inst * d)) * piCCSEvalAPoly S r zs γ +
    MvPolynomial.C (γ ^ (k_inst * d * (t + 1))) * eqPoly α *
      (piCCSConstraintPoly S zs γ + MvPolynomial.C (γ ^ K_inst) * piCCSNormPoly hnF b zs γ)

/-- Claimed sumcheck target `T(γ)` for `Π_CCS` ([NguyenSetty2026], Section 7.3, p. 31). -/
def piCCSTarget {q s nR_in d t K_inst k_inst : ℕ} {C K : Type*} [CommRing K]
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst) (γ : K) : K :=
  (∑ i : Fin k_inst, ∑ ℓ : Fin d, γ ^ idxK k_inst i ℓ * (u.ceInsts i).evalFlat.coeffs ℓ) +
    γ ^ (k_inst * d) *
      (∑ i : Fin k_inst, ∑ j : Fin t, ∑ ℓ : Fin d,
        γ ^ idxA k_inst t i j ℓ * ((u.ceInsts i).evalMat j).coeffs ℓ)

/-- Individual variable degree bound `max (S.f.totalDegree + 1) (max (2 * b) 2)` for
`piCCSSumcheckPoly` ([NguyenSetty2026], Appendix B.2, p. 47). -/
def piCCSSumcheckDeg {q s nF t : ℕ} (S : CCSStructure (ZMod q) s nF t) (b : ℕ) : ℕ :=
  max (S.f.totalDegree + 1) (max (2 * b) 2)

/-- Schwartz–Zippel total degree bound `k * d * (t + 1) + 2 * K + k + s` for
`piCCSSymbolicResidual` ([NguyenSetty2026], Appendix B.2, p. 47). -/
def piCCSSZDegree (s d t K_inst k_inst : ℕ) : ℕ :=
  k_inst * d * (t + 1) + 2 * K_inst + k_inst + s

private theorem degreeOf_aeval_le_totalDegree {σ τ K : Type*} [CommRing K]
    (v : σ) (g : τ → MvPolynomial σ K) (hg : ∀ j, (g j).degreeOf v ≤ 1)
    (P : MvPolynomial τ K) :
    (MvPolynomial.aeval g P).degreeOf v ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_prod_le v _ _).trans ?_
  calc ∑ j ∈ m.support, ((g j) ^ (m j)).degreeOf v
      ≤ ∑ j ∈ m.support, m j * (g j).degreeOf v :=
        Finset.sum_le_sum fun j _ => MvPolynomial.degreeOf_pow_le v (g j) (m j)
    _ ≤ ∑ j ∈ m.support, m j :=
        Finset.sum_le_sum fun j _ => by have := hg j; nlinarith
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm

private theorem degreeOf_C_mul_le {σ K : Type*} [CommRing K] (v : σ) (c : K)
    (p : MvPolynomial σ K) : (MvPolynomial.C c * p).degreeOf v ≤ p.degreeOf v :=
  (MvPolynomial.degreeOf_mul_le v _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add])

/-- **Individual degree bound for `piCCSSumcheckPoly`** ([NguyenSetty2026], Appendix B.2, p. 47):
every variable `v : Fin s` has degree at most `piCCSSumcheckDeg S b`. -/
theorem degreeOf_piCCSSumcheckPoly_le {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ) (r : Fin s → K)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (α : Fin s → K) (γ : K) (v : Fin s) :
    (piCCSSumcheckPoly S hnF b r zs α γ).degreeOf v ≤ piCCSSumcheckDeg S b := by
  have hEK : (piCCSEvalKPoly hnF r zs γ).degreeOf v ≤ 2 := by
    refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
    have h1 := degreeOf_eqPoly_le_one r v
    have h2 : (∑ i : Fin k_inst, ∑ ℓ : Fin d, MvPolynomial.C (γ ^ idxK k_inst i ℓ) *
        multilinearExtension fun x => algebraMap (ZMod q) K
          ((negacyclicMatEval (padMatrix hnF)
            (packNegacyclic (zs (Fin.natAdd K_inst i))) x).coeffs ℓ)).degreeOf v ≤ 1 :=
      (MvPolynomial.degreeOf_sum_le v _ _).trans <| Finset.sup_le fun i _ =>
        (MvPolynomial.degreeOf_sum_le v _ _).trans <| Finset.sup_le fun ℓ _ =>
          (degreeOf_C_mul_le v _ _).trans (degreeOf_multilinearExtension_le_one _ v)
    omega
  have hEA : (piCCSEvalAPoly S r zs γ).degreeOf v ≤ 2 := by
    refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
    have h1 := degreeOf_eqPoly_le_one r v
    have h2 : (∑ i : Fin k_inst, ∑ j : Fin t, ∑ ℓ : Fin d,
        MvPolynomial.C (γ ^ idxA k_inst t i j ℓ) *
        multilinearExtension fun x => algebraMap (ZMod q) K
          ((negacyclicMatEval (S.M j)
            (packNegacyclic (zs (Fin.natAdd K_inst i))) x).coeffs ℓ)).degreeOf v ≤ 1 :=
      (MvPolynomial.degreeOf_sum_le v _ _).trans <| Finset.sup_le fun i _ =>
        (MvPolynomial.degreeOf_sum_le v _ _).trans <| Finset.sup_le fun j _ =>
          (MvPolynomial.degreeOf_sum_le v _ _).trans <| Finset.sup_le fun ℓ _ =>
            (degreeOf_C_mul_le v _ _).trans (degreeOf_multilinearExtension_le_one _ v)
    omega
  have hF : (piCCSConstraintPoly S zs γ).degreeOf v ≤ S.f.totalDegree := by
    refine (MvPolynomial.degreeOf_sum_le v _ _).trans <| Finset.sup_le fun i _ =>
      (degreeOf_C_mul_le v _ _).trans ?_
    exact (degreeOf_aeval_le_totalDegree v _
      (fun j => degreeOf_multilinearExtension_le_one _ v) _).trans
      (MvPolynomial.totalDegree_map_le _ _)
  have hNC : (piCCSNormPoly hnF b zs γ).degreeOf v ≤ 2 * b - 1 := by
    refine (MvPolynomial.degreeOf_sum_le v _ _).trans <| Finset.sup_le fun i _ =>
      (degreeOf_C_mul_le v _ _).trans ?_
    unfold piCCSNormFactor
    refine (MvPolynomial.degreeOf_prod_le v _ _).trans ?_
    have hterm : ∀ a : ℤ,
        (multilinearExtension (fun x => algebraMap (ZMod q) K (padToCube hnF (zs i) x)) -
          MvPolynomial.C (a : K)).degreeOf v ≤ 1 := fun a =>
      (MvPolynomial.degreeOf_sub_le v _ _).trans
        (max_le (degreeOf_multilinearExtension_le_one _ v)
          (by rw [MvPolynomial.degreeOf_C]; exact Nat.zero_le 1))
    calc ∑ a ∈ Finset.Ioo (-(b : ℤ)) (b : ℤ),
            (multilinearExtension (fun x => algebraMap (ZMod q) K (padToCube hnF (zs i) x)) -
              MvPolynomial.C (a : K)).degreeOf v
        ≤ ∑ _a ∈ Finset.Ioo (-(b : ℤ)) (b : ℤ), 1 := by
          refine Finset.sum_le_sum fun a _ => hterm a
      _ = (Finset.Ioo (-(b : ℤ)) (b : ℤ)).card := by simp
      _ ≤ 2 * b - 1 := by rw [Int.card_Ioo]; omega
  have hInner : (piCCSConstraintPoly S zs γ +
      MvPolynomial.C (γ ^ K_inst) * piCCSNormPoly hnF b zs γ).degreeOf v ≤
      max S.f.totalDegree (2 * b - 1) :=
    (MvPolynomial.degreeOf_add_le v _ _).trans
      (max_le_max hF ((degreeOf_C_mul_le v _ _).trans hNC))
  have hTail : (MvPolynomial.C (γ ^ (k_inst * d * (t + 1))) * eqPoly α *
      (piCCSConstraintPoly S zs γ +
        MvPolynomial.C (γ ^ K_inst) * piCCSNormPoly hnF b zs γ)).degreeOf v ≤
      1 + max S.f.totalDegree (2 * b - 1) := by
    refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
    have h1 := (degreeOf_C_mul_le v (γ ^ (k_inst * d * (t + 1))) (eqPoly α)).trans
      (degreeOf_eqPoly_le_one α v)
    omega
  refine (MvPolynomial.degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le v _ _).trans
      (max_le (hEK.trans ?_) (((degreeOf_C_mul_le v _ _).trans hEA).trans ?_)) <;>
      · unfold piCCSSumcheckDeg; omega
  · refine hTail.trans ?_
    unfold piCCSSumcheckDeg; omega

/-- Symbolic residual polynomial `P(C, A) = T(C) - ∑_{x ∈ {0,1}^s} Q(x, A, C) ∈ K[C, A_1, …, A_s]`
([NguyenSetty2026], Lemma 9 & Appendix B.2, pp. 42–43, 47), where variable `0` is `C` (`γ`) and
variables `Fin.succ` are `A` (`α`). -/
noncomputable def piCCSSymbolicResidual {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) :
    MvPolynomial (Fin (s + 1)) K :=
  (∑ i : Fin k_inst, ∑ ℓ : Fin d,
    MvPolynomial.X 0 ^ idxK k_inst i ℓ *
      MvPolynomial.C ((u.ceInsts i).evalFlat.coeffs ℓ -
        (negacyclicEvalMLE (negacyclicMatEval (padMatrix hnF)
          (packNegacyclic (zs (Fin.natAdd K_inst i)))) u.cePoint).coeffs ℓ)) +
  (∑ i : Fin k_inst, ∑ j : Fin t, ∑ ℓ : Fin d,
    MvPolynomial.X 0 ^ (k_inst * d + idxA k_inst t i j ℓ) *
      MvPolynomial.C (((u.ceInsts i).evalMat j).coeffs ℓ -
        (negacyclicEvalMLE (negacyclicMatEval (S.M j)
          (packNegacyclic (zs (Fin.natAdd K_inst i)))) u.cePoint).coeffs ℓ)) -
  (∑ i : Fin K_inst,
    MvPolynomial.X 0 ^ (k_inst * d * (t + 1) + i.val) *
      MvPolynomial.rename Fin.succ (multilinearExtension fun x =>
        algebraMap (ZMod q) K
          (MvPolynomial.eval (fun j => ccsMatVec (S.M j) (zs (Fin.castAdd k_inst i)) x) S.f))) -
  (∑ i : Fin (K_inst + k_inst),
    MvPolynomial.X 0 ^ (k_inst * d * (t + 1) + K_inst + i.val) *
      MvPolynomial.rename Fin.succ (multilinearExtension fun x =>
        ∏ a ∈ Finset.Ioo (-(b : ℤ)) (b : ℤ),
          (algebraMap (ZMod q) K (padToCube hnF (zs i) x) - (a : K))))

/-- Hypercube sum of `piCCSEvalKPoly` evaluates to the batched flattened-witness MLE evaluations. -/
theorem sum_bitPoint_piCCSEvalKPoly {q s nR_in nR_wit d K_inst k_inst : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (r : Fin s → K)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) (γ : K) :
    ∑ x : Fin s → Bool,
        MvPolynomial.eval (bitPoint (R := K) x) (piCCSEvalKPoly hnF r zs γ) =
      ∑ i : Fin k_inst, ∑ ℓ : Fin d, γ ^ idxK k_inst i ℓ *
        (negacyclicEvalMLE (negacyclicMatEval (padMatrix hnF)
          (packNegacyclic (zs (Fin.natAdd K_inst i)))) r).coeffs ℓ := by
  simp only [piCCSEvalKPoly, map_mul, map_sum, MvPolynomial.eval_C, eval_multilinearExtension,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [negacyclicEvalMLE_coeffs, ← sum_mul_eval_bitPoint_eqPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Hypercube sum of `piCCSEvalAPoly` evaluates to the batched matrix-vector MLE evaluations. -/
theorem sum_bitPoint_piCCSEvalAPoly {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (r : Fin s → K)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) (γ : K) :
    ∑ x : Fin s → Bool,
        MvPolynomial.eval (bitPoint (R := K) x) (piCCSEvalAPoly S r zs γ) =
      ∑ i : Fin k_inst, ∑ j : Fin t, ∑ ℓ : Fin d, γ ^ idxA k_inst t i j ℓ *
        (negacyclicEvalMLE (negacyclicMatEval (S.M j)
          (packNegacyclic (zs (Fin.natAdd K_inst i)))) r).coeffs ℓ := by
  simp only [piCCSEvalAPoly, map_mul, map_sum, MvPolynomial.eval_C, eval_multilinearExtension,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [negacyclicEvalMLE_coeffs, ← sum_mul_eval_bitPoint_eqPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Hypercube sum of `eqPoly α * piCCSConstraintPoly` evaluates to the batched CCS constraint
multilinear extensions at `α`. -/
theorem sum_bitPoint_eqPoly_piCCSConstraintPoly {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (α : Fin s → K) (γ : K) :
    ∑ x : Fin s → Bool,
        MvPolynomial.eval (bitPoint (R := K) x) (eqPoly α) *
          MvPolynomial.eval (bitPoint (R := K) x) (piCCSConstraintPoly S zs γ) =
      ∑ i : Fin K_inst, γ ^ i.val *
        MvPolynomial.eval α (multilinearExtension fun x =>
          algebraMap (ZMod q) K
            (MvPolynomial.eval
              (fun j => ccsMatVec (S.M j) (zs (Fin.castAdd k_inst i)) x) S.f)) := by
  have haeval : ∀ (i : Fin K_inst) (x : Fin s → Bool),
      MvPolynomial.eval (bitPoint (R := K) x) (MvPolynomial.aeval
        (fun j : Fin t => multilinearExtension fun y =>
          algebraMap (ZMod q) K (ccsMatVec (S.M j) (zs (Fin.castAdd k_inst i)) y))
        (MvPolynomial.map (algebraMap (ZMod q) K) S.f)) =
      algebraMap (ZMod q) K
        (MvPolynomial.eval (fun j => ccsMatVec (S.M j) (zs (Fin.castAdd k_inst i)) x) S.f) := by
    intro i x
    induction S.f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp [map_mul, hp, eval_multilinearExtension]
  simp only [piCCSConstraintPoly, map_sum, map_mul, MvPolynomial.eval_C, haeval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_mul_eval_bitPoint_eqPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Hypercube sum of `eqPoly α * piCCSNormPoly` evaluates to the batched norm-check multilinear
extensions at `α`. -/
theorem sum_bitPoint_eqPoly_piCCSNormPoly {q s nR_in nR_wit d K_inst k_inst : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (α : Fin s → K) (γ : K) :
    ∑ x : Fin s → Bool,
        MvPolynomial.eval (bitPoint (R := K) x) (eqPoly α) *
          MvPolynomial.eval (bitPoint (R := K) x) (piCCSNormPoly hnF b zs γ) =
      ∑ i : Fin (K_inst + k_inst), γ ^ i.val *
        MvPolynomial.eval α (multilinearExtension fun x =>
          ∏ a ∈ Finset.Ioo (-(b : ℤ)) (b : ℤ),
            (algebraMap (ZMod q) K (padToCube hnF (zs i) x) - (a : K))) := by
  simp only [piCCSNormPoly, piCCSNormFactor, map_sum, map_mul, map_prod, map_sub,
    MvPolynomial.eval_C, eval_multilinearExtension, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_mul_eval_bitPoint_eqPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Evaluating `piCCSSymbolicResidual` at `c : Fin (s + 1) → K` (`γ = c 0`, `α = Fin.tail c`)
equals `piCCSTarget u γ - ∑_{x ∈ {0,1}^s} Q(x; α, γ)`. -/
theorem eval_piCCSSymbolicResidual {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (c : Fin (s + 1) → K) :
    MvPolynomial.eval c (piCCSSymbolicResidual S hnF b u zs) =
      piCCSTarget u (c 0) -
        ∑ x : Fin s → Bool,
          MvPolynomial.eval (bitPoint (R := K) x)
            (piCCSSumcheckPoly S hnF b u.cePoint zs (Fin.tail c) (c 0)) := by
  have hren : ∀ (p : MvPolynomial (Fin s) K),
      MvPolynomial.eval c (MvPolynomial.rename Fin.succ p) = MvPolynomial.eval (Fin.tail c) p :=
    fun p => MvPolynomial.eval_rename Fin.succ c p
  have hSumQ : ∑ x : Fin s → Bool,
      MvPolynomial.eval (bitPoint (R := K) x)
        (piCCSSumcheckPoly S hnF b u.cePoint zs (Fin.tail c) (c 0)) =
      (∑ x : Fin s → Bool,
        MvPolynomial.eval (bitPoint (R := K) x) (piCCSEvalKPoly hnF u.cePoint zs (c 0))) +
      (c 0) ^ (k_inst * d) * (∑ x : Fin s → Bool,
        MvPolynomial.eval (bitPoint (R := K) x) (piCCSEvalAPoly S u.cePoint zs (c 0))) +
      (c 0) ^ (k_inst * d * (t + 1)) * (∑ x : Fin s → Bool,
        MvPolynomial.eval (bitPoint (R := K) x) (eqPoly (Fin.tail c)) *
          MvPolynomial.eval (bitPoint (R := K) x) (piCCSConstraintPoly S zs (c 0))) +
      (c 0) ^ (k_inst * d * (t + 1) + K_inst) * (∑ x : Fin s → Bool,
        MvPolynomial.eval (bitPoint (R := K) x) (eqPoly (Fin.tail c)) *
          MvPolynomial.eval (bitPoint (R := K) x) (piCCSNormPoly hnF b zs (c 0))) := by
    simp only [piCCSSumcheckPoly, map_add, map_mul, MvPolynomial.eval_C, Finset.sum_add_distrib,
      Finset.mul_sum, pow_add]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hSumQ, sum_bitPoint_piCCSEvalKPoly, sum_bitPoint_piCCSEvalAPoly,
    sum_bitPoint_eqPoly_piCCSConstraintPoly, sum_bitPoint_eqPoly_piCCSNormPoly]
  simp only [piCCSSymbolicResidual, piCCSTarget, map_sub, map_add, map_sum, map_mul, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, hren, pow_add, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]
  ring

/-- **Total degree bound for `piCCSSymbolicResidual`** ([NguyenSetty2026], Appendix B.2, p. 47):
`totalDegree ≤ k * d * (t + 1) + 2 * K + k + s`. -/
theorem totalDegree_piCCSSymbolicResidual_le {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) :
    (piCCSSymbolicResidual S hnF b u zs).totalDegree ≤ piCCSSZDegree s d t K_inst k_inst := by
  have htd : ∀ (g : (Fin s → Bool) → K),
      (MvPolynomial.rename Fin.succ (multilinearExtension g)).totalDegree ≤ s := fun g =>
    (MvPolynomial.totalDegree_rename_le Fin.succ _).trans
      ((totalDegree_multilinearExtension_le g).trans_eq (Fintype.card_fin s))
  unfold piCCSSymbolicResidual piCCSSZDegree
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
          MvPolynomial.totalDegree_finsetSum_le fun ℓ _ => ?_
        have hlt := idxK_lt i ℓ
        have hmul : k_inst * d ≤ k_inst * d * (t + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
        total_degree
      · refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
          MvPolynomial.totalDegree_finsetSum_le fun j _ =>
            MvPolynomial.totalDegree_finsetSum_le fun ℓ _ => ?_
        have hlt := idxA_lt i j ℓ
        have hmul : k_inst * d + k_inst * d * t = k_inst * d * (t + 1) := by ring
        total_degree
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      have h1 := htd (fun x => algebraMap (ZMod q) K
        (MvPolynomial.eval (fun j => ccsMatVec (S.M j) (zs (Fin.castAdd k_inst i)) x) S.f))
      have hi := i.isLt
      total_degree
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    have h1 := htd (fun x => ∏ a ∈ Finset.Ioo (-(b : ℤ)) (b : ℤ),
      (algebraMap (ZMod q) K (padToCube hnF (zs i) x) - (a : K)))
    have hi := i.isLt
    total_degree

private theorem finSuccEquiv_rename_succ {K : Type*} [CommRing K] {s : ℕ}
    (p : MvPolynomial (Fin s) K) :
    MvPolynomial.finSuccEquiv K s (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.rename_X, hp, MvPolynomial.finSuccEquiv_X_succ]

/-- Coefficient formula for `piCCSSymbolicResidual` viewed as a univariate polynomial in `γ`
over `MvPolynomial (Fin s) K`. -/
theorem finSuccEquiv_piCCSSymbolicResidual_coeff {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) (e : ℕ) :
    (MvPolynomial.finSuccEquiv K s (piCCSSymbolicResidual S hnF b u zs)).coeff e =
      (∑ i : Fin k_inst, ∑ ℓ : Fin d,
        if idxK k_inst i ℓ = e then MvPolynomial.C ((u.ceInsts i).evalFlat.coeffs ℓ -
          (negacyclicEvalMLE (negacyclicMatEval (padMatrix hnF)
            (packNegacyclic (zs (Fin.natAdd K_inst i)))) u.cePoint).coeffs ℓ) else 0) +
      (∑ i : Fin k_inst, ∑ j : Fin t, ∑ ℓ : Fin d,
        if k_inst * d + idxA k_inst t i j ℓ = e then
          MvPolynomial.C (((u.ceInsts i).evalMat j).coeffs ℓ -
            (negacyclicEvalMLE (negacyclicMatEval (S.M j)
              (packNegacyclic (zs (Fin.natAdd K_inst i)))) u.cePoint).coeffs ℓ) else 0) -
      (∑ i : Fin K_inst,
        if k_inst * d * (t + 1) + i.val = e then multilinearExtension fun x =>
          algebraMap (ZMod q) K
            (MvPolynomial.eval (fun j => ccsMatVec (S.M j) (zs (Fin.castAdd k_inst i)) x) S.f)
        else 0) -
      (∑ i : Fin (K_inst + k_inst),
        if k_inst * d * (t + 1) + K_inst + i.val = e then multilinearExtension fun x =>
          ∏ a ∈ Finset.Ioo (-(b : ℤ)) (b : ℤ),
            (algebraMap (ZMod q) K (padToCube hnF (zs i) x) - (a : K)) else 0) := by
  have hC : ∀ (a : K), MvPolynomial.finSuccEquiv K s (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a) := fun a => by simp [MvPolynomial.finSuccEquiv_apply]
  have hcoeffSum : ∀ {n : ℕ} (f : Fin n → Polynomial (MvPolynomial (Fin s) K)),
      (∑ x : Fin n, f x).coeff e = ∑ x : Fin n, (f x).coeff e := fun f =>
    map_sum (Polynomial.lcoeff (MvPolynomial (Fin s) K) e) f Finset.univ
  have hcoeffX : ∀ (m : ℕ) (p : MvPolynomial (Fin s) K),
      (Polynomial.X ^ m * Polynomial.C p).coeff e = if m = e then p else 0 := fun m p => by
    rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
    by_cases h : e = m <;> simp [h, eq_comm]
  simp only [piCCSSymbolicResidual, map_sub, map_add, map_sum, map_mul, map_pow,
    MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_rename_succ, hC, Polynomial.coeff_sub,
    Polynomial.coeff_add, hcoeffSum]
  simp only [← map_sub Polynomial.C, ← map_sub MvPolynomial.C, hcoeffX]

/-- Coefficient of `γ^{idxK i ℓ}` in `piCCSSymbolicResidual`: isolates the `(i, ℓ)`
flattened-witness evaluation discrepancy. -/
theorem coeff_finSuccEquiv_piCCSSymbolicResidual_evalK {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (i : Fin k_inst) (ℓ : Fin d) :
    (MvPolynomial.finSuccEquiv K s (piCCSSymbolicResidual S hnF b u zs)).coeff
        (idxK k_inst i ℓ) =
      MvPolynomial.C ((u.ceInsts i).evalFlat.coeffs ℓ -
        (negacyclicEvalMLE (negacyclicMatEval (padMatrix hnF)
          (packNegacyclic (zs (Fin.natAdd K_inst i)))) u.cePoint).coeffs ℓ) := by
  rw [finSuccEquiv_piCCSSymbolicResidual_coeff]
  have h2 : ∀ a : Fin k_inst, ∀ j : Fin t, ∀ ℓ' : Fin d,
      k_inst * d + idxA k_inst t a j ℓ' ≠ idxK k_inst i ℓ :=
    fun a j ℓ' => by have := idxK_lt i ℓ; omega
  have h3 : ∀ a : Fin K_inst, k_inst * d * (t + 1) + a.val ≠ idxK k_inst i ℓ :=
    fun a => by have := idxK_lt i ℓ; nlinarith
  have h4 : ∀ a : Fin (K_inst + k_inst),
      k_inst * d * (t + 1) + K_inst + a.val ≠ idxK k_inst i ℓ :=
    fun a => by have := idxK_lt i ℓ; nlinarith
  simp only [h2, h3, h4, ↓reduceIte, Finset.sum_const_zero, add_zero, sub_zero]
  rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun ℓ' _ =>
      ite_eq_right fun h => ha (idxK_injective h).1) (fun hm => absurd (Finset.mem_univ _) hm),
    Finset.sum_eq_single ℓ (fun ℓ' _ hℓ' =>
      ite_eq_right fun h => hℓ' (idxK_injective h).2) (fun hm => absurd (Finset.mem_univ _) hm),
    ite_eq_left rfl]

/-- Coefficient of `γ^{k*d + idxA i j ℓ}` in `piCCSSymbolicResidual`: isolates the `(i, j, ℓ)`
matrix-vector evaluation discrepancy. -/
theorem coeff_finSuccEquiv_piCCSSymbolicResidual_evalA {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (i : Fin k_inst) (j : Fin t) (ℓ : Fin d) :
    (MvPolynomial.finSuccEquiv K s (piCCSSymbolicResidual S hnF b u zs)).coeff
        (k_inst * d + idxA k_inst t i j ℓ) =
      MvPolynomial.C (((u.ceInsts i).evalMat j).coeffs ℓ -
        (negacyclicEvalMLE (negacyclicMatEval (S.M j)
          (packNegacyclic (zs (Fin.natAdd K_inst i)))) u.cePoint).coeffs ℓ) := by
  have hmul : k_inst * d + k_inst * d * t = k_inst * d * (t + 1) := by ring
  rw [finSuccEquiv_piCCSSymbolicResidual_coeff]
  have h1 : ∀ a : Fin k_inst, ∀ ℓ' : Fin d,
      idxK k_inst a ℓ' ≠ k_inst * d + idxA k_inst t i j ℓ :=
    fun a ℓ' => by have := idxK_lt a ℓ'; omega
  have h3 : ∀ a : Fin K_inst,
      k_inst * d * (t + 1) + a.val ≠ k_inst * d + idxA k_inst t i j ℓ :=
    fun a => by have := idxA_lt i j ℓ; omega
  have h4 : ∀ a : Fin (K_inst + k_inst),
      k_inst * d * (t + 1) + K_inst + a.val ≠ k_inst * d + idxA k_inst t i j ℓ :=
    fun a => by have := idxA_lt i j ℓ; omega
  simp only [h1, h3, h4, ↓reduceIte, Finset.sum_const_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun j' _ =>
      Finset.sum_eq_zero fun ℓ' _ =>
        ite_eq_right fun h => ha (idxA_injective (Nat.add_left_cancel h)).1)
      (fun hm => absurd (Finset.mem_univ _) hm),
    Finset.sum_eq_single j (fun j' _ hj' => Finset.sum_eq_zero fun ℓ' _ =>
      ite_eq_right fun h => hj' (idxA_injective (Nat.add_left_cancel h)).2.1)
      (fun hm => absurd (Finset.mem_univ _) hm),
    Finset.sum_eq_single ℓ (fun ℓ' _ hℓ' =>
      ite_eq_right fun h => hℓ' (idxA_injective (Nat.add_left_cancel h)).2.2)
      (fun hm => absurd (Finset.mem_univ _) hm),
    ite_eq_left rfl]

/-- Coefficient of `γ^{k*d*(t+1) + i}` in `piCCSSymbolicResidual`: isolates the `i`-th CCS
constraint multilinear extension (negated). -/
theorem coeff_finSuccEquiv_piCCSSymbolicResidual_constraint
    {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (i : Fin K_inst) :
    (MvPolynomial.finSuccEquiv K s (piCCSSymbolicResidual S hnF b u zs)).coeff
        (k_inst * d * (t + 1) + i.val) =
      -(multilinearExtension fun x => algebraMap (ZMod q) K
        (MvPolynomial.eval
          (fun j => ccsMatVec (S.M j) (zs (Fin.castAdd k_inst i)) x) S.f)) := by
  have hmul : k_inst * d + k_inst * d * t = k_inst * d * (t + 1) := by ring
  rw [finSuccEquiv_piCCSSymbolicResidual_coeff]
  have h1 : ∀ a : Fin k_inst, ∀ ℓ : Fin d, idxK k_inst a ℓ ≠ k_inst * d * (t + 1) + i.val :=
    fun a ℓ => by have := idxK_lt a ℓ; nlinarith
  have h2 : ∀ a : Fin k_inst, ∀ j : Fin t, ∀ ℓ : Fin d,
      k_inst * d + idxA k_inst t a j ℓ ≠ k_inst * d * (t + 1) + i.val :=
    fun a j ℓ => by have := idxA_lt a j ℓ; omega
  have h4 : ∀ a : Fin (K_inst + k_inst),
      k_inst * d * (t + 1) + K_inst + a.val ≠ k_inst * d * (t + 1) + i.val :=
    fun a => by have := i.isLt; omega
  simp only [h1, h2, h4, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_sub, sub_zero]
  rw [Finset.sum_eq_single i (fun a _ ha => ite_eq_right fun h =>
      absurd (Fin.ext (by omega)) ha) (fun hm => absurd (Finset.mem_univ _) hm),
    ite_eq_left rfl]

/-- Coefficient of `γ^{k*d*(t+1) + K + i}` in `piCCSSymbolicResidual`: isolates the `i`-th norm
check multilinear extension (negated). -/
theorem coeff_finSuccEquiv_piCCSSymbolicResidual_norm {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (i : Fin (K_inst + k_inst)) :
    (MvPolynomial.finSuccEquiv K s (piCCSSymbolicResidual S hnF b u zs)).coeff
        (k_inst * d * (t + 1) + K_inst + i.val) =
      -(multilinearExtension fun x => ∏ a ∈ Finset.Ioo (-(b : ℤ)) (b : ℤ),
        (algebraMap (ZMod q) K (padToCube hnF (zs i) x) - (a : K))) := by
  have hmul : k_inst * d + k_inst * d * t = k_inst * d * (t + 1) := by ring
  rw [finSuccEquiv_piCCSSymbolicResidual_coeff]
  have h1 : ∀ a : Fin k_inst, ∀ ℓ : Fin d,
      idxK k_inst a ℓ ≠ k_inst * d * (t + 1) + K_inst + i.val :=
    fun a ℓ => by have := idxK_lt a ℓ; nlinarith
  have h2 : ∀ a : Fin k_inst, ∀ j : Fin t, ∀ ℓ : Fin d,
      k_inst * d + idxA k_inst t a j ℓ ≠ k_inst * d * (t + 1) + K_inst + i.val :=
    fun a j ℓ => by have := idxA_lt a j ℓ; omega
  have h3 : ∀ a : Fin K_inst,
      k_inst * d * (t + 1) + a.val ≠ k_inst * d * (t + 1) + K_inst + i.val :=
    fun a => by have := a.isLt; omega
  simp only [h1, h2, h3, ↓reduceIte, Finset.sum_const_zero, add_zero, sub_zero, zero_sub]
  rw [Finset.sum_eq_single i (fun a _ ha => ite_eq_right fun h =>
      absurd (Fin.ext (by omega)) ha) (fun hm => absurd (Finset.mem_univ _) hm),
    ite_eq_left rfl]

/-- **Lemma 9 (`Π_CCS` symbolic identity equivalence)** ([NguyenSetty2026], Appendix B.2,
pp. 42–44): for prime `q`, extension field `K`, and `b > 0`,
`piCCSSymbolicResidual S hnF b u zs = 0` holds if and only if all four conditions of Lemma 9 hold:
(1) CCS satisfaction on all `K` fresh witnesses, (2) strict `ℓ_∞` norm `< b` on all `K + k`
witnesses, (3) flattened-witness evaluations `y_i = h_i~(r)`, and (4) matrix-vector evaluations
`y_{i,j} = h_{i,j}~(r)`. -/
theorem piCCSSymbolicResidual_eq_zero_iff {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    [Fact (Nat.Prime q)] {C K : Type*} [Field K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) {b : ℕ} (hb : 0 < b)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) :
    piCCSSymbolicResidual S hnF b u zs = 0 ↔
      (∀ i : Fin K_inst, S.Sat (zs (Fin.castAdd k_inst i))) ∧
      (∀ i : Fin (K_inst + k_inst), ∀ p, |(zs i p).valMinAbs| < b) ∧
      (∀ i : Fin k_inst, (u.ceInsts i).evalFlat =
        negacyclicEvalMLE (negacyclicMatEval (padMatrix hnF)
          (packNegacyclic (zs (Fin.natAdd K_inst i)))) u.cePoint) ∧
      (∀ i : Fin k_inst, ∀ j : Fin t, (u.ceInsts i).evalMat j =
        negacyclicEvalMLE (negacyclicMatEval (S.M j)
          (packNegacyclic (zs (Fin.natAdd K_inst i)))) u.cePoint) := by
  have hiff : piCCSSymbolicResidual S hnF b u zs = 0 ↔
      ∀ e : ℕ, (MvPolynomial.finSuccEquiv K s
        (piCCSSymbolicResidual S hnF b u zs)).coeff e = 0 := by
    constructor
    · intro h e; rw [h, map_zero, Polynomial.coeff_zero]
    · intro h
      refine (MvPolynomial.finSuccEquiv K s).injective ?_
      rw [map_zero]
      ext e m
      simp only [h e, Polynomial.coeff_zero]
  rw [hiff]
  constructor
  · intro hall
    refine ⟨fun i => ?_, fun i p => ?_, fun i => ?_, fun i j => ?_⟩
    · have hc := hall (k_inst * d * (t + 1) + i.val)
      rw [coeff_finSuccEquiv_piCCSSymbolicResidual_constraint, neg_eq_zero] at hc
      intro x
      exact RingHom.injective (algebraMap (ZMod q) K) (by
        rw [map_zero]; exact (multilinearExtension_eq_zero_iff' _).mp hc x)
    · have hc := hall (k_inst * d * (t + 1) + K_inst + i.val)
      rw [coeff_finSuccEquiv_piCCSSymbolicResidual_norm, neg_eq_zero] at hc
      have hx := (multilinearExtension_eq_zero_iff' _).mp hc
        ((cubeEquivFin s).symm ⟨p.val, lt_of_lt_of_le p.isLt hnF⟩)
      have hpad : padToCube hnF (zs i)
          ((cubeEquivFin s).symm ⟨p.val, lt_of_lt_of_le p.isLt hnF⟩) = zs i p := by
        simp [padToCube, p.isLt]
      rw [hpad] at hx
      exact (piCCSNormFactor_eval_eq_zero_iff (zs i p)).mp hx
    · ext ℓ
      have hc := hall (idxK k_inst i ℓ)
      rw [coeff_finSuccEquiv_piCCSSymbolicResidual_evalK] at hc
      exact sub_eq_zero.mp (MvPolynomial.C_injective _ _ (by simpa using hc))
    · ext ℓ
      have hc := hall (k_inst * d + idxA k_inst t i j ℓ)
      rw [coeff_finSuccEquiv_piCCSSymbolicResidual_evalA] at hc
      exact sub_eq_zero.mp (MvPolynomial.C_injective _ _ (by simpa using hc))
  · rintro ⟨hSat, hNorm, hFlat, hMat⟩ e
    rw [finSuccEquiv_piCCSSymbolicResidual_coeff]
    have hZ1 : ∀ i : Fin k_inst, ∀ ℓ : Fin d,
        (u.ceInsts i).evalFlat.coeffs ℓ -
          (negacyclicEvalMLE (negacyclicMatEval (padMatrix hnF)
            (packNegacyclic (zs (Fin.natAdd K_inst i)))) u.cePoint).coeffs ℓ = 0 :=
      fun i ℓ => sub_eq_zero.mpr (congrArg (fun p => p.coeffs ℓ) (hFlat i))
    have hZ2 : ∀ i : Fin k_inst, ∀ j : Fin t, ∀ ℓ : Fin d,
        ((u.ceInsts i).evalMat j).coeffs ℓ -
          (negacyclicEvalMLE (negacyclicMatEval (S.M j)
            (packNegacyclic (zs (Fin.natAdd K_inst i)))) u.cePoint).coeffs ℓ = 0 :=
      fun i j ℓ => sub_eq_zero.mpr (congrArg (fun p => p.coeffs ℓ) (hMat i j))
    have hZ3 : ∀ i : Fin K_inst,
        (multilinearExtension fun x => algebraMap (ZMod q) K
          (MvPolynomial.eval (fun j => ccsMatVec (S.M j) (zs (Fin.castAdd k_inst i)) x) S.f)) =
        0 := fun i => (multilinearExtension_eq_zero_iff' _).mpr fun x => by rw [hSat i x, map_zero]
    have hZ4 : ∀ i : Fin (K_inst + k_inst),
        (multilinearExtension fun x => ∏ a ∈ Finset.Ioo (-(b : ℤ)) (b : ℤ),
          (algebraMap (ZMod q) K (padToCube hnF (zs i) x) - (a : K))) = 0 := fun i =>
      (multilinearExtension_eq_zero_iff' _).mpr fun x =>
        (piCCSNormFactor_eval_eq_zero_iff _).mpr (by
          simp only [padToCube]
          split_ifs with hx
          · exact hNorm i ⟨(cubeEquivFin s x).val, hx⟩
          · simp only [ZMod.valMinAbs_zero, abs_zero]; exact_mod_cast hb)
    simp only [hZ1, hZ2, hZ3, hZ4, map_zero, ite_self, Finset.sum_const_zero, add_zero, sub_zero]

end PiCCSPolynomials

/-! ### Section 3: Interactive Reduction `Π_CCS`, Completeness (Lemma 10), and Soundness -/

section PiCCSProtocol

/-- Prover message in step 3 of `Π_CCS` ([NguyenSetty2026], Section 7.3, p. 31): claimed ring
evaluations `y_i' ∈ R_K` and `y_{i,j}' ∈ R_K` at the sumcheck point `r'`. -/
structure PiCCSEvalMsg (K : Type) [CommRing K] (d t ℓ : ℕ) where
  /-- Claimed evaluations `y_i' = h_i~(r')` for `i ∈ Fin ℓ`. -/
  evalFlat : Fin ℓ → Negacyclic K d
  /-- Claimed evaluations `y_{i,j}' = h_{i,j}~(r')` for `i ∈ Fin ℓ, j ∈ Fin t`. -/
  evalMat : Fin ℓ → Fin t → Negacyclic K d

/-- Verifier's derived evaluation check RHS in step 4 of `Π_CCS` ([NguyenSetty2026], Section 7.3,
p. 31): computes `E_K + γ^{kd} E_A + γ^{kd(t+1)} eq(r', α) (F + γ^K N)` from `msg`. -/
noncomputable def piCCSVerifierEval {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (α : Fin s → K) (γ : K) (r' : Fin s → K)
    (msg : PiCCSEvalMsg K d t (K_inst + k_inst)) : K :=
  let Fval : K := ∑ i : Fin K_inst, γ ^ i.val *
    MvPolynomial.eval (fun j : Fin t => negacyclicCt hd (msg.evalMat (Fin.castAdd k_inst i) j))
      (MvPolynomial.map (algebraMap (ZMod q) K) S.f)
  let Nval : K := ∑ i : Fin (K_inst + k_inst), γ ^ i.val *
    ∏ a ∈ Finset.Ioo (-(b : ℤ)) (b : ℤ), (negacyclicCt hd (msg.evalFlat i) - (a : K))
  let EKval : K := MvPolynomial.eval r' (eqPoly u.cePoint) *
    ∑ i : Fin k_inst, ∑ ℓ : Fin d,
      γ ^ idxK k_inst i ℓ * (msg.evalFlat (Fin.natAdd K_inst i)).coeffs ℓ
  let EAval : K := MvPolynomial.eval r' (eqPoly u.cePoint) *
    ∑ i : Fin k_inst, ∑ j : Fin t, ∑ ℓ : Fin d,
      γ ^ idxA k_inst t i j ℓ * (msg.evalMat (Fin.natAdd K_inst i) j).coeffs ℓ
  EKval + γ ^ (k_inst * d) * EAval +
    γ ^ (k_inst * d * (t + 1)) * MvPolynomial.eval r' (eqPoly α) * (Fval + γ ^ K_inst * Nval)

/-- Output `PiRLCInput` produced by the `Π_CCS` verifier upon acceptance
([NguyenSetty2026], Section 7.3 step 5, p. 31). -/
def piCCSOutputInst {q s nR_in d t K_inst k_inst : ℕ} {C K : Type} [CommRing K]
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst) (r' : Fin s → K)
    (msg : PiCCSEvalMsg K d t (K_inst + k_inst)) :
    PiRLCInput q C K s nR_in d t (K_inst + k_inst) where
  point := r'
  insts i :=
    { comm := piCCSComms u i
      pubIn := piCCSPubIns u i
      point := r'
      evalFlat := msg.evalFlat i
      evalMat := msg.evalMat i }

/-- Honest step-3 evaluation message computed from `zs` at point `r'`. -/
noncomputable def piCCSHonestEvalMsg {q s nR_in nR_wit d t ℓ : ℕ} {K : Type} [CommRing K]
    [Algebra (ZMod q) K] (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (zs : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (r' : Fin s → K) : PiCCSEvalMsg K d t ℓ where
  evalFlat i := negacyclicEvalMLE (negacyclicMatEval (padMatrix hnF) (packNegacyclic (zs i))) r'
  evalMat i j := negacyclicEvalMLE (negacyclicMatEval (S.M j) (packNegacyclic (zs i))) r'

/-- **Step-4 consistency (Theorem 10)**: on `piCCSHonestEvalMsg S hnF zs r'`, `piCCSVerifierEval`
equals `MvPolynomial.eval r' (piCCSSumcheckPoly S hnF b u.cePoint zs α γ)`. -/
theorem piCCSVerifierEval_honest {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ) (hd : 0 < d)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (α : Fin s → K) (γ : K) (r' : Fin s → K) :
    piCCSVerifierEval S b hd u α γ r' (piCCSHonestEvalMsg S hnF zs r') =
      MvPolynomial.eval r' (piCCSSumcheckPoly S hnF b u.cePoint zs α γ) := by
  have hctPad : ∀ i, negacyclicCt hd ((piCCSHonestEvalMsg S hnF zs r').evalFlat i) =
      MvPolynomial.eval r'
        (multilinearExtension fun x => algebraMap (ZMod q) K (padToCube hnF (zs i) x)) := by
    intro i
    simp only [piCCSHonestEvalMsg, negacyclicCt_evalMLE_matEval hd, ccsMatVec_padMatrix]
  have hctMat : ∀ i j, negacyclicCt hd ((piCCSHonestEvalMsg S hnF zs r').evalMat i j) =
      MvPolynomial.eval r'
        (multilinearExtension fun x => algebraMap (ZMod q) K (ccsMatVec (S.M j) (zs i) x)) :=
    fun i j => negacyclicCt_evalMLE_matEval hd (S.M j) (zs i) r'
  have haeval : ∀ i : Fin K_inst,
      MvPolynomial.eval r' (MvPolynomial.aeval
        (fun j : Fin t => multilinearExtension fun x =>
          algebraMap (ZMod q) K (ccsMatVec (S.M j) (zs (Fin.castAdd k_inst i)) x))
        (MvPolynomial.map (algebraMap (ZMod q) K) S.f)) =
      MvPolynomial.eval (fun j : Fin t =>
        negacyclicCt hd ((piCCSHonestEvalMsg S hnF zs r').evalMat (Fin.castAdd k_inst i) j))
        (MvPolynomial.map (algebraMap (ZMod q) K) S.f) := fun i => by
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    refine congrArg (fun pts => MvPolynomial.eval pts _) (funext fun j => ?_)
    simp [MvPolynomial.aeval_eq_eval, hctMat]
  simp only [piCCSVerifierEval, piCCSSumcheckPoly, piCCSEvalKPoly, piCCSEvalAPoly,
    piCCSConstraintPoly, piCCSNormPoly, piCCSNormFactor, map_add, map_mul, map_sum, map_prod,
    map_sub, MvPolynomial.eval_C, hctPad, haeval]
  simp only [piCCSHonestEvalMsg, negacyclicEvalMLE_coeffs]

/-- Challenge stage specification for `Π_CCS`: uniform `(γ, α) : Fin (s + 1) → K`. -/
abbrev piCCSChalSpec (K : Type) (s : ℕ) : Spec := [.verifier (Fin (s + 1) → K)]

/-- Sumcheck stage specification for `Π_CCS`: `s` rounds of `Sumcheck.roundSpec K`. -/
abbrev piCCSSumcheckSpec (K : Type) [Semiring K] (s : ℕ) : Spec :=
  iterSpec (fun _ => Sumcheck.roundSpec K) s

/-- Step-3 evaluation message specification for `Π_CCS`. -/
abbrev piCCSEvalSpec (K : Type) [CommRing K] (d t ℓ : ℕ) : Spec :=
  [.prover (PiCCSEvalMsg K d t ℓ) (OracleInterface.full _)]

/-- Full protocol specification of `Π_CCS` ([NguyenSetty2026], Section 7.3, pp. 30–31). -/
abbrev piCCSSpec (K : Type) [CommRing K] (s d t K_inst k_inst : ℕ) : Spec :=
  piCCSChalSpec K s ++ (piCCSSumcheckSpec K s ++ piCCSEvalSpec K d t (K_inst + k_inst))

/-- Parameter index carried across `Π_CCS` sumcheck rounds: `(u, (γ, α))`. -/
abbrev PiCCSTheta (q : ℕ) (C K : Type) [CommRing K] (s nR_in d t K_inst k_inst : ℕ) : Type :=
  PiCCSInput q C K s nR_in d t K_inst k_inst × (Fin (s + 1) → K)

/-- Challenge-sampling verifier stage for `Π_CCS`: draws uniform `(γ, α) : Fin (s + 1) → K`. -/
noncomputable def piCCSChalVerifier (q s nR_in d t K_inst k_inst : ℕ)
    (C K : Type) [Field K] [Fintype K] :
    Verifier OracleSpec.empty (piCCSChalSpec K s)
      (PiCCSInput q C K s nR_in d t K_inst k_inst)
      (Σ _ : PiCCSTheta q C K s nR_in d t K_inst k_inst, Sumcheck.Claim K 0) where
  samplers := (ProbComp.uniform (Fin (s + 1) → K), ())
  decide u c := pure (some ⟨(u, c.1), ⟨Fin.elim0, piCCSTarget u (c.1 0)⟩⟩)

/-- Challenge-sampling reduction stage for `Π_CCS`. -/
noncomputable def piCCSChalStep (q s nR_in d t K_inst k_inst : ℕ)
    (C K : Type) [Field K] [Fintype K] :
    Reduction OracleSpec.empty OracleSpec.empty (piCCSChalSpec K s)
      (PiCCSInput q C K s nR_in d t K_inst k_inst) Unit
      (Σ _ : PiCCSTheta q C K s nR_in d t K_inst k_inst, Sumcheck.Claim K 0) Unit where
  prover u _ := pure (fun c => pure (⟨(u, c), ⟨Fin.elim0, piCCSTarget u (c 0)⟩⟩, ()))
  verifier := piCCSChalVerifier q s nR_in d t K_inst k_inst C K

/-- Final evaluation-check verifier stage (steps 3–4) for `Π_CCS`. -/
noncomputable def piCCSEvalVerifier {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [Field K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d) :
    Verifier OracleSpec.empty (piCCSEvalSpec K d t (K_inst + k_inst))
      (Σ _ : PiCCSTheta q C K s nR_in d t K_inst k_inst, Sumcheck.Claim K s)
      (PiRLCInput q C K s nR_in d t (K_inst + k_inst)) where
  samplers := ()
  decide
    | ⟨⟨u, chal⟩, cl⟩, _ => do
      let msg ← OracleComp.query
        (spec := OracleSpec.empty ⊕ₒ msgSpec (piCCSEvalSpec K d t (K_inst + k_inst)))
        (.inr (.inl ()))
      return if cl.value =
          piCCSVerifierEval S b hd u (Fin.tail chal) (chal 0) cl.challenges msg then
        some (piCCSOutputInst u cl.challenges msg)
      else none

/-- Witness-fixed step-3/4 evaluation reduction stage for `Π_CCS`. -/
noncomputable def piCCSEvalStepFor {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [Field K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ) (hd : 0 < d)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) :
    Reduction OracleSpec.empty OracleSpec.empty (piCCSEvalSpec K d t (K_inst + k_inst))
      (Σ _ : PiCCSTheta q C K s nR_in d t K_inst k_inst, Sumcheck.Claim K s) Unit
      (PiRLCInput q C K s nR_in d t (K_inst + k_inst)) Unit where
  prover
    | ⟨⟨u, _⟩, cl⟩, _ =>
      let msg := piCCSHonestEvalMsg S hnF zs cl.challenges
      pure (show ProbOracleComp OracleSpec.empty
          (PiCCSEvalMsg K d t (K_inst + k_inst) × _) from
        pure (msg, (piCCSOutputInst u cl.challenges msg, ())))
  verifier := piCCSEvalVerifier S b hd

/-- Witness-independent verifier for `Π_CCS` ([NguyenSetty2026], Section 7.3, pp. 30–31). -/
noncomputable def piCCSVerifier {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d) :
    Verifier OracleSpec.empty (piCCSSpec K s d t K_inst k_inst)
      (PiCCSInput q C K s nR_in d t K_inst k_inst)
      (PiRLCInput q C K s nR_in d t (K_inst + k_inst)) :=
  (piCCSChalVerifier q s nR_in d t K_inst k_inst C K).append
    ((Sumcheck.bundleVerifier K (PiCCSTheta q C K s nR_in d t K_inst k_inst)
        (piCCSSumcheckDeg S b) s).append
      (piCCSEvalVerifier S b hd))

/-- Witness-fixed `Π_CCS` reduction (for composing completeness and per-witness RBR soundness). -/
noncomputable def piCCSForWit {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ) (hd : 0 < d)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) :
    Reduction OracleSpec.empty OracleSpec.empty (piCCSSpec K s d t K_inst k_inst)
      (PiCCSInput q C K s nR_in d t K_inst k_inst) Unit
      (PiRLCInput q C K s nR_in d t (K_inst + k_inst)) Unit :=
  (piCCSChalStep q s nR_in d t K_inst k_inst C K).append
    ((Sumcheck.bundleRounds (piCCSSumcheckDeg S b)
        (fun θ : PiCCSTheta q C K s nR_in d t K_inst k_inst =>
          piCCSSumcheckPoly S hnF b θ.1.cePoint zs (Fin.tail θ.2) (θ.2 0)) s).append
      (piCCSEvalStepFor S hnF b hd zs))

private theorem piCCSForWit_verifier_eq {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ) (hd : 0 < d)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) :
    (piCCSForWit (C := C) (K := K) S hnF b hd zs).verifier = piCCSVerifier S b hd := by
  simp only [piCCSForWit, piCCSVerifier, Reduction.append, piCCSChalStep, piCCSEvalStepFor,
    Sumcheck.bundleRounds_verifier]

/-- **CCS sumcheck interactive reduction `Π_CCS`** ([NguyenSetty2026], Section 7.3, pp. 30–31)
on `Cslib.Interactive.Reduction`, reducing `CCS(b, L)^K × CE(b, L)^k` to `CE(b, L)^{K+k}` via
random challenge batching, `s`-round `Sumcheck.bundleRounds`, and step-3/4 evaluation checks. -/
noncomputable def piCCSReduction {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ) (hd : 0 < d) :
    Reduction OracleSpec.empty OracleSpec.empty (piCCSSpec K s d t K_inst k_inst)
      (PiCCSInput q C K s nR_in d t K_inst k_inst) (PiCCSWit q nR_in nR_wit d K_inst k_inst)
      (PiRLCInput q C K s nR_in d t (K_inst + k_inst))
      (Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) where
  prover u w := do
    let zs := piCCSFullWits u w
    let st ← (piCCSForWit (C := C) (K := K) S hnF b hd zs).prover u ()
    ProverStrategy.bindLeaf (piCCSSpec K s d t K_inst k_inst) st fun _ p => pure (p.1, zs)
  verifier := piCCSVerifier S b hd

/-- Every output `u₂` accepted by `piCCSVerifier` preserves commitments `piCCSComms`, public inputs
`piCCSPubIns`, and the shared evaluation point `u₂.point`. -/
theorem piCCSVerifier_outputOn_props {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d)
    {u : PiCCSInput q C K s nR_in d t K_inst k_inst}
    {τ : Transcript (piCCSSpec K s d t K_inst k_inst)}
    {u₂ : PiRLCInput q C K s nR_in d t (K_inst + k_inst)}
    (hout : (piCCSVerifier S b hd).outputOn u τ = some u₂) :
    piRLCCommProj u₂ = piCCSComms u ∧
    (∀ i, (u₂.insts i).pubIn = piCCSPubIns u i) ∧
    (∀ i, (u₂.insts i).point = u₂.point) := by
  rw [piCCSVerifier, outputOn_append] at hout
  cases h1 : (piCCSChalVerifier q s nR_in d t K_inst k_inst C K).outputOn u
      (Transcript.split _ _ τ).1 with
  | none => simp [h1] at hout
  | some x₁ =>
    rw [h1, Option.bind_some, outputOn_append] at hout
    cases h2 : (Sumcheck.bundleVerifier K (PiCCSTheta q C K s nR_in d t K_inst k_inst)
        (piCCSSumcheckDeg S b) s).outputOn x₁
        (Transcript.split _ _ (Transcript.split _ _ τ).2).1 with
    | none => simp [h2] at hout
    | some x₂ =>
      rw [h2, Option.bind_some] at hout
      have hx₁ : x₁.1.1 = u := by
        change some ⟨(u, _), _⟩ = some x₁ at h1
        obtain rfl := Option.some.inj h1; rfl
      have hx₂ : x₂.1.1 = u := by
        rw [Sumcheck.bundleVerifier, Verifier.outputOn_bundle] at h2
        rcases Option.map_eq_some_iff.mp h2 with ⟨cl, _, rfl⟩
        exact hx₁
      change (if _ then some (piCCSOutputInst x₂.1.1 _ _) else none) = some u₂ at hout
      split_ifs at hout with hacc
      obtain rfl := Option.some.inj hout
      exact ⟨by funext i; simp [piRLCCommProj, piCCSOutputInst, hx₂],
        fun i => by simp [piCCSOutputInst, hx₂],
        fun i => by simp [piCCSOutputInst]⟩

/-- Honest `Π_CCS` output instances satisfy `piRLCInputRel` at any evaluation point `r'`. -/
theorem piCCSOutputInst_rel_of_inputRel {q s nR_in nR_wit d t K_inst k_inst b : ℕ}
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    {hnF : (nR_in + nR_wit) * d ≤ 2 ^ s}
    {L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C}
    {u : PiCCSInput q C K s nR_in d t K_inst k_inst}
    {w : PiCCSWit q nR_in nR_wit d K_inst k_inst}
    (hrel : piCCSInputRel S hnF b L u w) (r' : Fin s → K) :
    piRLCInputRel S hnF b L
      (piCCSOutputInst u r' (piCCSHonestEvalMsg S hnF (piCCSFullWits u w) r'))
      (piCCSFullWits u w) := by
  rcases hrel with ⟨_, hccs, hce⟩
  refine ⟨fun _ => rfl, fun i => Fin.addCases (fun a => ?_) (fun a => ?_) i⟩
  · exact
      { comm_eq := by
          simpa [piCCSOutputInst, piCCSComms, piCCSFullWits] using (hccs a).comm_eq
        pubIn_eq := by simp [piCCSOutputInst, piCCSPubIns, piCCSFullWits]
        norm_lt := by simpa [piCCSFullWits] using (hccs a).norm_lt
        evalFlat_eq := by simp [piCCSOutputInst, piCCSHonestEvalMsg]
        evalMat_eq := fun _ => by simp [piCCSOutputInst, piCCSHonestEvalMsg] }
  · exact
      { comm_eq := by
          simpa [piCCSOutputInst, piCCSComms, piCCSFullWits] using (hce a).comm_eq
        pubIn_eq := by
          simpa [piCCSOutputInst, piCCSPubIns, piCCSFullWits] using (hce a).pubIn_eq
        norm_lt := by simpa [piCCSFullWits] using (hce a).norm_lt
        evalFlat_eq := by simp [piCCSOutputInst, piCCSHonestEvalMsg]
        evalMat_eq := fun _ => by simp [piCCSOutputInst, piCCSHonestEvalMsg] }

/-- Bundled `s`-round sumcheck completeness preserving the `Π_CCS` input statement `u`. -/
theorem piCCSBundledSumcheck_complete {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ)
    (u : PiCCSInput q C K s nR_in d t K_inst k_inst)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) :
    let P := fun θ : PiCCSTheta q C K s nR_in d t K_inst k_inst =>
      piCCSSumcheckPoly S hnF b θ.1.cePoint zs (Fin.tail θ.2) (θ.2 0)
    (Sumcheck.bundleRounds (piCCSSumcheckDeg S b) P s).Complete World.plain
      (fun ⟨⟨u', chal⟩, cl⟩ _ => u' = u ∧ cl ∈ language (Sumcheck.rel (P (u', chal)) 0))
      (fun ⟨⟨u', chal⟩, cl⟩ _ => u' = u ∧ cl ∈ language (Sumcheck.rel (P (u', chal)) s)) 0 := by
  intro P
  refine Reduction.Complete.bundle
    (smp := Sumcheck.samplers K s)
    (R := fun θ => Reduction.iterate (s := fun _ => Sumcheck.roundSpec K)
      (S := Sumcheck.Claim K) (W := fun _ => Unit)
      (Sumcheck.round (piCCSSumcheckDeg S b) (P θ)) s)
    (fun θ => Sumcheck.samplers_iterate_round (piCCSSumcheckDeg S b) (P θ) s)
    (rel₁ := fun θ cl _ => θ.1 = u ∧ cl ∈ language (Sumcheck.rel (P θ) 0))
    (rel₂ := fun θ cl _ => θ.1 = u ∧ cl ∈ language (Sumcheck.rel (P θ) s))
    fun θ => ?_
  intro cl _ ⟨hθ, hcl⟩
  have hiter : (Reduction.iterate (s := fun _ => Sumcheck.roundSpec K)
      (S := Sumcheck.Claim K) (W := fun _ => Unit)
      (Sumcheck.round (piCCSSumcheckDeg S b) (P θ)) s).Complete World.plain
      (Sumcheck.rel (P θ) 0) (Sumcheck.rel (P θ) s) 0 := by
    have h0 := Reduction.Complete.iterate
      (R := Sumcheck.round (piCCSSumcheckDeg S b) (P θ))
      (rel := Sumcheck.rel (P θ))
      (ε := fun _ => 0) s fun j hj =>
        Sumcheck.round_complete (piCCSSumcheckDeg S b) (P θ)
          (degreeOf_piCCSSumcheckPoly_le S hnF b θ.1.cePoint zs (Fin.tail θ.2) (θ.2 0)) hj
    simpa using h0
  rcases hcl with ⟨⟨⟩, hcl'⟩
  refine le_trans (MeasureTheory.measure_mono ?_) (hiter cl () hcl')
  intro r hr hok
  exact hr ⟨hok.1, hθ, (), hok.2⟩

/-- **Lemma 10 (Completeness of `Π_CCS`)** ([NguyenSetty2026], Section 7.3 & Appendix B.2,
pp. 31, 44–45): for prime `q`, finite extension `K`, and `b > 0`, `piCCSReduction` is perfectly
complete (`0` error) from `CCS(b, L)^K × CE(b, L)^k` to `CE(b, L)^{K+k}`. -/
theorem piCCS_complete {q s nR_in nR_wit d t K_inst k_inst : ℕ} [Fact (Nat.Prime q)]
    {C K : Type} [AddCommGroup C] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) {b : ℕ} (hb : 0 < b) (hd : 0 < d)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C) :
    (piCCSReduction (C := C) (K := K) (K_inst := K_inst) (k_inst := k_inst) S hnF b hd).Complete
      World.plain (piCCSInputRel S hnF b L) (piRLCInputRel S hnF b L) 0 := by
  intro u w hrelIn
  rcases hrelIn with ⟨hpt, hccs, hce⟩
  let zs := piCCSFullWits u w
  have hL9 : piCCSSymbolicResidual S hnF b u zs = 0 :=
    (piCCSSymbolicResidual_eq_zero_iff S hnF hb u zs).mpr
      ⟨fun i => by simpa [zs, piCCSFullWits] using (hccs i).ccs_sat,
       fun i => Fin.addCases (fun a => by simpa [zs, piCCSFullWits] using (hccs a).norm_lt)
         (fun a => by simpa [zs, piCCSFullWits] using (hce a).norm_lt) i,
       fun i => by simpa [zs, piCCSFullWits, hpt i] using (hce i).evalFlat_eq,
       fun i j => by simpa [zs, piCCSFullWits, hpt i] using (hce i).evalMat_eq j⟩
  let P := fun θ : PiCCSTheta q C K s nR_in d t K_inst k_inst =>
    piCCSSumcheckPoly S hnF b θ.1.cePoint zs (Fin.tail θ.2) (θ.2 0)
  have h1 : (piCCSChalStep q s nR_in d t K_inst k_inst C K).Complete World.plain
      (fun u' _ => u' = u) (fun x _ => x.1.1 = u ∧ x.2 ∈ language (Sumcheck.rel (P x.1) 0)) 0 := by
    intro u' _ hu'
    subst hu'
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [piCCSChalStep, piCCSChalVerifier, runStrategy, plainLaw_bind, plainLaw_pure,
      plainLaw_sample, PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
    refine Probability.PMF.tsum_mul_le_of_forall_le _ fun c => le_of_eq <|
      (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ⟨rfl, rfl, (), ?_⟩
    change Sumcheck.partialSum (P (u', c)) Fin.elim0 = piCCSTarget u' (c 0)
    rw [Sumcheck.partialSum_zero_eq_sum]
    have hev := eval_piCCSSymbolicResidual S hnF b u' zs c
    rw [hL9, map_zero] at hev
    exact (sub_eq_zero.mp hev.symm).symm
  have h2 := piCCSBundledSumcheck_complete S hnF b u zs
  have h3 : (piCCSEvalStepFor S hnF b hd zs).Complete World.plain
      (fun ⟨⟨u', chal⟩, cl⟩ _ => u' = u ∧ cl ∈ language (Sumcheck.rel (P (u', chal)) s))
      (fun u₂ _ => piRLCInputRel S hnF b L u₂ zs) 0 := by
    rintro ⟨⟨u', chal⟩, cl⟩ _ ⟨hyU, _, hyRel⟩
    rw [Sumcheck.rel, Sumcheck.partialSum_self] at hyRel
    have hacc : cl.value = piCCSVerifierEval S b hd u' (Fin.tail chal) (chal 0)
        cl.challenges (piCCSHonestEvalMsg S hnF zs cl.challenges) := by
      rw [piCCSVerifierEval_honest]; exact hyRel.symm
    have hrelOut : piRLCInputRel S hnF b L
        (piCCSOutputInst u' cl.challenges (piCCSHonestEvalMsg S hnF zs cl.challenges)) zs := by
      rw [hyU]; exact piCCSOutputInst_rel_of_inputRel ⟨hpt, hccs, hce⟩ cl.challenges
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [piCCSEvalStepFor, piCCSEvalVerifier, runStrategy, plainLaw_bind, plainLaw_pure,
      PMF.pure_bind]
    exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun h => h ⟨ite_eq_left hacc, hrelOut⟩
  have hcomp : (piCCSForWit (C := C) (K := K) S hnF b hd zs).Complete World.plain
      (fun u' _ => u' = u) (fun u₂ _ => piRLCInputRel S hnF b L u₂ zs) 0 := by
    have h := h1.append (h2.append h3)
    simpa only [add_zero] using (show (piCCSForWit (C := C) (K := K) S hnF b hd zs).Complete
      World.plain (fun u' _ => u' = u) (fun u₂ _ => piRLCInputRel S hnF b L u₂ zs) (0 + (0 + 0))
      from h)
  have h0 := hcomp u () rfl
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at h0 ⊢
  change (plainLaw ((piCCSForWit (C := C) (K := K) S hnF b hd zs).prover u () >>= fun st =>
      ProverStrategy.bindLeaf (piCCSSpec K s d t K_inst k_inst) st
        (fun _ p => pure (p.1, zs)) >>=
      runStrategy _ (piCCSVerifier (C := C) (K := K) S b hd).samplers)).toOuterMeasure _ ≤ 0
  rw [plainLaw_bind]
  have heq : (plainLaw ((piCCSForWit (C := C) (K := K) S hnF b hd zs).prover u ())).bind
      (fun st => plainLaw (ProverStrategy.bindLeaf (piCCSSpec K s d t K_inst k_inst) st
        (fun _ p => pure (p.1, zs)) >>=
        runStrategy _ (piCCSVerifier (C := C) (K := K) S b hd).samplers)) =
      (plainLaw ((piCCSForWit (C := C) (K := K) S hnF b hd zs).prover u () >>=
        runStrategy _ (piCCSForWit (C := C) (K := K) S hnF b hd zs).verifier.samplers)).map
        fun r => (r.1, (r.2.1, zs)) := by
    rw [plainLaw_bind, PMF.map_bind]
    congr 1; funext st
    rw [piCCSForWit_verifier_eq]
    exact plainLaw_bindLeaf_pure_run _ _ st (fun _ p => (p.1, zs))
  rw [heq, PMF.toOuterMeasure_map_apply]
  rw [piCCSForWit_verifier_eq] at h0 ⊢
  simpa only [piCCSReduction, Set.preimage_ofPred_eq] using h0

/-! ### Section 4: Appendix B.2 Soundness and Strong Interactive Reduction (Lemma 7) -/

/-- Total soundness error `ε_SZ + ε_SC` of `Π_CCS` ([NguyenSetty2026], Appendix B.2, p. 47). -/
noncomputable def piCCSError {q s nF t : ℕ} (K : Type) [Fintype K]
    (S : CCSStructure (ZMod q) s nF t) (d K_inst k_inst b : ℕ) : ℝ≥0∞ :=
  (piCCSSZDegree s d t K_inst k_inst : ℝ≥0∞) / Fintype.card K +
    s * ((piCCSSumcheckDeg S b : ℝ≥0∞) / Fintype.card K)

/-- Per-challenge round-by-round soundness error profile of `Π_CCS`. -/
noncomputable def piCCSRbrError {q s nF t : ℕ} (K : Type) [Fintype K] [CommRing K]
    (S : CCSStructure (ZMod q) s nF t) (d K_inst k_inst b : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (piCCSSpec K s d t K_inst k_inst) :=
  PerChallenge.append _ _
    ((piCCSSZDegree s d t K_inst k_inst : ℝ≥0∞) / Fintype.card K, ())
    (PerChallenge.append _ _
      (PerChallenge.iterate (fun _ => ((piCCSSumcheckDeg S b : ℝ≥0∞) / Fintype.card K, ())) s)
      ())

/-- `PerChallenge.sum` of `piCCSRbrError` equals `piCCSError`. -/
theorem sum_piCCSRbrError {q s nF t : ℕ} (K : Type) [Fintype K] [CommRing K]
    (S : CCSStructure (ZMod q) s nF t) (d K_inst k_inst b : ℕ) :
    PerChallenge.sum (piCCSSpec K s d t K_inst k_inst) (piCCSRbrError K S d K_inst k_inst b) =
      piCCSError K S d K_inst k_inst b := by
  simp only [piCCSRbrError, piCCSError, PerChallenge.sum_append, PerChallenge.sum_iterate,
    PerChallenge.sum, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Per-witness round-by-round soundness of `piCCSVerifier`** ([NguyenSetty2026], Appendix B.2,
Eq. (14), p. 47): for any fixed witness tuple `zs`, `piCCSVerifier` is round-by-round sound from
`{u | piCCSSymbolicResidual S hnF b u zs = 0}` to `{u₂ | piRLCInputRel S hnF B' L u₂ zs}` with
error profile `piCCSRbrError`. -/
theorem piCCSVerifier_rbrSound {q s nR_in nR_wit d t K_inst k_inst B' : ℕ}
    {C K : Type} [AddCommGroup C] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ) (hd : 0 < d)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) :
    (piCCSVerifier (C := C) (K := K) (K_inst := K_inst) (k_inst := k_inst) S b hd).RbrSound
      {u | piCCSSymbolicResidual S hnF b u zs = 0}
      {u₂ | piRLCInputRel S hnF B' L u₂ zs}
      (piCCSRbrError K S d K_inst k_inst b) := by
  let P := fun θ : PiCCSTheta q C K s nR_in d t K_inst k_inst =>
    piCCSSumcheckPoly S hnF b θ.1.cePoint zs (Fin.tail θ.2) (θ.2 0)
  have h1 : (piCCSChalVerifier q s nR_in d t K_inst k_inst C K).RbrSound
      {u | piCCSSymbolicResidual S hnF b u zs = 0}
      {x | x.2 ∈ language (Sumcheck.rel (P x.1) 0)}
      ((piCCSSZDegree s d t K_inst k_inst : ℝ≥0∞) / Fintype.card K, ()) := by
    refine ⟨fun u p => match p with
      | none => piCCSSymbolicResidual S hnF b u zs = 0
      | some (c, _) => Sumcheck.partialSum (P (u, c)) Fin.elim0 = piCCSTarget u (c 0),
      fun _ hu h => hu h, fun u => ⟨fun hne => ?_, fun c hS ⟨y, ⟨_, hy⟩, hout⟩ => ?_⟩⟩
    · have hset : {c : Fin (s + 1) → K |
          Sumcheck.partialSum (P (u, c)) Fin.elim0 = piCCSTarget u (c 0)} =
          {c : Fin (s + 1) → K | MvPolynomial.eval c (piCCSSymbolicResidual S hnF b u zs) = 0} := by
        ext c
        simp only [Set.mem_ofPred_eq, eval_piCCSSymbolicResidual, Sumcheck.partialSum_zero_eq_sum,
          P]
        rw [sub_eq_zero, eq_comm]
      change (ProbComp.eval (ProbComp.uniform (Fin (s + 1) → K))).toOuterMeasure _ ≤ _
      rw [hset]
      exact Sumcheck.toOuterMeasure_eval_eq_zero_le hne
        (totalDegree_piCCSSymbolicResidual_le S hnF b u zs)
    · obtain rfl := Option.some.inj hout
      exact hS hy
  have h2 : (Sumcheck.bundleVerifier K (PiCCSTheta q C K s nR_in d t K_inst k_inst)
      (piCCSSumcheckDeg S b) s).RbrSound
      {x | x.2 ∈ language (Sumcheck.rel (P x.1) 0)}
      {y | y.2 ∈ language (Sumcheck.rel (P y.1) s)}
      (PerChallenge.iterate (fun _ => ((piCCSSumcheckDeg S b : ℝ≥0∞) / Fintype.card K, ())) s) := by
    rw [← Sumcheck.bundleRounds_verifier (piCCSSumcheckDeg S b) P s]
    exact Sumcheck.bundleRounds_rbrSound (piCCSSumcheckDeg S b) (le_rfl (a := s)) P
      (fun θ => degreeOf_piCCSSumcheckPoly_le S hnF b θ.1.cePoint zs (Fin.tail θ.2) (θ.2 0))
  have h3 : (piCCSEvalVerifier (C := C) (K := K) (K_inst := K_inst) (k_inst := k_inst)
      S b hd).RbrSound
      {y | y.2 ∈ language (Sumcheck.rel (P y.1) s)}
      {u₂ | piRLCInputRel S hnF B' L u₂ zs} () := by
    refine ⟨fun y _ => y.2 ∈ language (Sumcheck.rel (P y.1) s), fun _ hy h => hy h,
      fun ⟨⟨u, chal⟩, cl⟩ => ⟨fun hS _ h => hS h, fun msg hS ⟨u₂, hu₂, hout⟩ => ?_⟩⟩
    change (if cl.value =
        piCCSVerifierEval S b hd u (Fin.tail chal) (chal 0) cl.challenges msg then
      some (piCCSOutputInst u cl.challenges msg) else none) = some u₂ at hout
    split_ifs at hout with hacc
    obtain rfl := Option.some.inj hout
    have hmsgEq : msg = piCCSHonestEvalMsg S hnF zs cl.challenges := by
      cases msg with
      | mk ef em =>
        simp only [piCCSHonestEvalMsg]
        congr 1
        · funext i; exact (hu₂.2 i).evalFlat_eq
        · funext i j; exact (hu₂.2 i).evalMat_eq j
    rw [hmsgEq, piCCSVerifierEval_honest] at hacc
    exact hS ⟨(), by rw [Sumcheck.rel, Sumcheck.partialSum_self]; exact hacc.symm⟩
  unfold piCCSVerifier piCCSRbrError
  exact h1.append (h2.append h3)

/-- **Per-witness soundness of `piCCSVerifier`**: if `piCCSSymbolicResidual S hnF b u zs ≠ 0`,
no prover strategy can make `piCCSVerifier` output an instance `u₂` satisfied by `zs` with
probability exceeding `piCCSError K S d K_inst k_inst b`. -/
theorem piCCSVerifier_sound {q s nR_in nR_wit d t K_inst k_inst B' : ℕ}
    {C K : Type} [AddCommGroup C] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ) (hd : 0 < d)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (zs : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) :
    (piCCSVerifier (C := C) (K := K) (K_inst := K_inst) (k_inst := k_inst) S b hd).Sound
      (oP := OracleSpec.empty) World.plain
      {u | piCCSSymbolicResidual S hnF b u zs = 0}
      {u₂ | piRLCInputRel S hnF B' L u₂ zs}
      (piCCSError K S d K_inst k_inst b) := by
  have h := (piCCSVerifier_rbrSound (C := C) (K := K) (B' := B') S hnF b hd L zs).sound
  rwa [sum_piCCSRbrError] at h

/-- Stage-1 execution `B'` of a prover strategy `P₁` interacting with `piCCSVerifier`, returning
`(verifier output, prover stage-2 state)`. -/
noncomputable def piCCSStageRun {In St₂ : Type} {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d)
    (u : In → PiCCSInput q C K s nR_in d t K_inst k_inst)
    (P₁ : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst) St₂)) :
    In → PMF (Option (PiRLCInput q C K s nR_in d t (K_inst + k_inst)) × St₂) :=
  fun x =>
    (World.plain.eval ((piCCSVerifier S b hd).execute (u x) (P₁ x))).map fun r =>
      (r.output, r.result)

/-- Every accepted output `(some u₂, st)` of `piCCSStageRun` satisfies commitment preservation,
public-input preservation, and point consistency. -/
theorem piCCSStageRun_mem_support_props {In St₂ : Type} {q s nR_in nR_wit d t K_inst k_inst : ℕ}
    {C K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d)
    (u : In → PiCCSInput q C K s nR_in d t K_inst k_inst)
    (P₁ : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst) St₂))
    {x : In} {u₂ : PiRLCInput q C K s nR_in d t (K_inst + k_inst)} {st : St₂}
    (hm : (some u₂, st) ∈ (piCCSStageRun S b hd u P₁ x).support) :
    piRLCCommProj u₂ = piCCSComms (u x) ∧
    (∀ i, (u₂.insts i).pubIn = piCCSPubIns (u x) i) ∧
    (∀ i, (u₂.insts i).point = u₂.point) := by
  simp only [piCCSStageRun, World.plain_eval_execute, PMF.map_comp, PMF.mem_support_map_iff] at hm
  rcases hm with ⟨r, _, hEq⟩
  simp only [Function.comp_def, Prod.mk.injEq] at hEq
  exact piCCSVerifier_outputOn_props S b hd hEq.1

/-- **Appendix B.2 Eq. (14) agreeing-witness bound** ([NguyenSetty2026], p. 47): if an oracle
`Ostr x` has the same instance marginal as `piCCSStageRun S b hd u P₁ x`, and a fixed first
response `(some u₂, some w₂) ∈ (Ostr x).support` satisfies relaxed `CE(B', L)` yet fails
`piCCSInputRel S hnF b L (u x) (piCCSExtractFromOutput w₂)`, then a fresh draw from `Ostr x`
succeeds with the same witness `w₂` with probability at most `piCCSError K S d K_inst k_inst b`. -/
theorem piCCS_agree_succ_le {In St₂ : Type} {q s nR_in nR_wit d t K_inst k_inst B' : ℕ}
    [Fact (Nat.Prime q)] {C K : Type} [AddCommGroup C] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) {b : ℕ} (hb : 0 < b) (hd : 0 < d)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (u : In → PiCCSInput q C K s nR_in d t K_inst k_inst)
    (P₁ : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst) St₂))
    {x : In} (hpt : ∀ i : Fin k_inst, ((u x).ceInsts i).point = (u x).cePoint)
    (Ostr : PMF (Option (PiRLCInput q C K s nR_in d t (K_inst + k_inst)) ×
      Option (Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)))
    (hmarg : Ostr.map Prod.fst = (piCCSStageRun S b hd u P₁ x).map Prod.fst)
    {u₂ : PiRLCInput q C K s nR_in d t (K_inst + k_inst)}
    {w₂ : Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q}
    (hsup : (some u₂, some w₂) ∈ Ostr.support)
    (hsucc : piRLCInputRel S hnF B' L u₂ w₂)
    (hfail : ¬ piCCSInputRel S hnF b L (u x) (piCCSExtractFromOutput w₂)) :
    Ostr.toOuterMeasure
        {a₂ | (∃ u₂' w₂', a₂ = (some u₂', some w₂') ∧ piRLCInputRel S hnF B' L u₂' w₂') ∧
          a₂.2 = some w₂} ≤
      piCCSError K S d K_inst k_inst b := by
  have hu₂Mem : some u₂ ∈ ((piCCSStageRun S b hd u P₁ x).map Prod.fst).support := by
    rw [← hmarg, PMF.mem_support_map_iff]
    exact ⟨(some u₂, some w₂), hsup, rfl⟩
  rw [PMF.mem_support_map_iff] at hu₂Mem
  rcases hu₂Mem with ⟨⟨ou', st⟩, hBmem, rfl⟩
  obtain ⟨hcommEq, hpubEq, _⟩ := piCCSStageRun_mem_support_props S b hd u P₁ hBmem
  have hresNe : piCCSSymbolicResidual S hnF b (u x) w₂ ≠ 0 := by
    intro h0
    obtain ⟨hSat, hNorm, hFlat, hMat⟩ :=
      (piCCSSymbolicResidual_eq_zero_iff S hnF hb (u x) w₂).mp h0
    apply hfail
    refine ⟨hpt, fun i => ?_, fun i => ?_⟩
    · have hpubI : packNegacyclic ((u x).ccsInsts i).pubIn =
          projInLin (Negacyclic (ZMod q) d) nR_in nR_wit
            (packNegacyclic (w₂ (Fin.castAdd k_inst i))) := by
        have hp := (hsucc.2 (Fin.castAdd k_inst i)).pubIn_eq
        simpa only [hpubEq (Fin.castAdd k_inst i), piCCSPubIns, Fin.addCases_left] using hp
      have hass : assembleWitness ((u x).ccsInsts i).pubIn
          ((piCCSExtractFromOutput w₂).ccsWits i) = w₂ (Fin.castAdd k_inst i) :=
        assembleWitness_extractSuffixWit_of_pubIn_eq hpubI
      exact
        { comm_eq := by
            rw [hass]
            have hc := (hsucc.2 (Fin.castAdd k_inst i)).comm_eq
            have hce : (u₂.insts (Fin.castAdd k_inst i)).comm = ((u x).ccsInsts i).comm := by
              have := congrFun hcommEq (Fin.castAdd k_inst i)
              simpa only [piRLCCommProj, piCCSComms, Fin.addCases_left] using this
            rwa [hce] at hc
          norm_lt := by rw [hass]; exact hNorm (Fin.castAdd k_inst i)
          ccs_sat := by rw [hass]; exact hSat i }
    · exact
        { comm_eq := by
            have hc := (hsucc.2 (Fin.natAdd K_inst i)).comm_eq
            have hce : (u₂.insts (Fin.natAdd K_inst i)).comm = ((u x).ceInsts i).comm := by
              have := congrFun hcommEq (Fin.natAdd K_inst i)
              simpa only [piRLCCommProj, piCCSComms, Fin.addCases_right] using this
            rwa [hce] at hc
          pubIn_eq := by
            have hp := (hsucc.2 (Fin.natAdd K_inst i)).pubIn_eq
            simpa only [piCCSExtractFromOutput, hpubEq (Fin.natAdd K_inst i), piCCSPubIns,
              Fin.addCases_right] using hp
          norm_lt := hNorm (Fin.natAdd K_inst i)
          evalFlat_eq := by rw [hpt i]; exact hFlat i
          evalMat_eq := fun j => by rw [hpt i]; exact hMat i j }
  have hsub : {a₂ : Option (PiRLCInput q C K s nR_in d t (K_inst + k_inst)) ×
        Option (Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q) |
        (∃ u₂' w₂', a₂ = (some u₂', some w₂') ∧ piRLCInputRel S hnF B' L u₂' w₂') ∧
        a₂.2 = some w₂} ⊆
      Prod.fst ⁻¹' {ou | ∃ u₂', piRLCInputRel S hnF B' L u₂' w₂ ∧ ou = some u₂'} := by
    rintro ⟨ou, ow⟩ ⟨⟨u₂', w₂', hEq, hrel⟩, h2⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h2
    subst h2
    exact ⟨u₂', hrel, rfl⟩
  calc Ostr.toOuterMeasure _
      ≤ Ostr.toOuterMeasure
          (Prod.fst ⁻¹' {ou | ∃ u₂', piRLCInputRel S hnF B' L u₂' w₂ ∧ ou = some u₂'}) :=
        MeasureTheory.measure_mono hsub
    _ = (Ostr.map Prod.fst).toOuterMeasure
          {ou | ∃ u₂', piRLCInputRel S hnF B' L u₂' w₂ ∧ ou = some u₂'} :=
        (PMF.toOuterMeasure_map_apply _ _ _).symm
    _ = (World.plain.eval ((piCCSVerifier S b hd).execute (u x) (P₁ x))).toOuterMeasure
          {r | ∃ u₂' ∈ {u₂' | piRLCInputRel S hnF B' L u₂' w₂}, r.output = some u₂'} := by
        rw [hmarg, piCCSStageRun, PMF.map_comp, PMF.toOuterMeasure_map_apply]; rfl
    _ ≤ piCCSError K S d K_inst k_inst b :=
        piCCSVerifier_sound (B' := B') S hnF b hd L w₂ (u x) hresNe St₂ (P₁ x)

/-- **Lemma 7 (`Π_CCS` is a strong interactive reduction)** ([NguyenSetty2026], Section 7.3 &
Appendix B.2, pp. 31, 45–48): for any prime `q`, finite extension `K`, `b > 0`, `d > 0`, and any
stage-1 prover `P₁`, `Π_CCS` satisfies `StrongReductionRel` from `CCS(b, L)^K × CE(b, L)^k` to
relaxed `CE(B', L)^{K+k}` with commitment projection `piRLCCommProj` and exact strong error
`piCCSError K S d K_inst k_inst b = ε_SZ + ε_SC`. -/
theorem piCCS_strongReduction {In St₂ : Type} {q s nR_in nR_wit d t K_inst k_inst B' : ℕ}
    [Fact (Nat.Prime q)] {C K : Type} [AddCommGroup C] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) {b : ℕ} (hb : 0 < b) (hd : 0 < d)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (inDist : PMF In)
    (u : In → PiCCSInput q C K s nR_in d t K_inst k_inst)
    (hpt : ∀ x ∈ inDist.support, ∀ i : Fin k_inst, ((u x).ceInsts i).point = (u x).cePoint)
    (P₁ : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst) St₂)) :
    StrongReductionRel inDist
      (fun x w => piCCSInputRel S hnF b L (u x) w)
      (fun _ u₂ w₂ => piRLCInputRel S hnF B' L u₂ w₂)
      piRLCCommProj (piCCSStageRun S b hd u P₁)
      (piCCSError K S d K_inst k_inst b) where
  proj_invariant := fun x _ u₁ st₁ u₂ st₂ h1 h2 =>
    (piCCSStageRun_mem_support_props S b hd u P₁ h1).1.trans
      (piCCSStageRun_mem_support_props S b hd u P₁ h2).1.symm
  extract_of_uniqueness := fun Ostr ε_uniq hmarg hUniq => by
    classical
    let E : In → PMF (Option (PiCCSWit q nR_in nR_wit d K_inst k_inst)) := fun x =>
      (Ostr x).map fun a =>
        match a with
        | (some u₂, some w₂) =>
          if piRLCInputRel S hnF B' L u₂ w₂ then some (piCCSExtractFromOutput w₂) else none
        | _ => none
    refine ⟨E, ?_⟩
    let Succ : In → (Option (PiRLCInput q C K s nR_in d t (K_inst + k_inst)) ×
        Option (Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)) → Prop :=
      fun _ a => ∃ u₂ w₂, a = (some u₂, some w₂) ∧ piRLCInputRel S hnF B' L u₂ w₂
    let Err : In → (Option (PiRLCInput q C K s nR_in d t (K_inst + k_inst)) ×
        Option (Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)) → Prop :=
      fun x a => ∃ u₂ w₂, a = (some u₂, some w₂) ∧ piRLCInputRel S hnF B' L u₂ w₂ ∧
        ¬ piCCSInputRel S hnF b L (u x) (piCCSExtractFromOutput w₂)
    have hErrLe : (inDist.bind fun x => (Ostr x).map fun a => (x, a)).toOuterMeasure
        {p | Err p.1 p.2} ≤ piCCSError K S d K_inst k_inst b + ε_uniq :=
      retryUniqueness_bound inDist Ostr Succ Err (piCCSError K S d K_inst k_inst b) ε_uniq
        (fun _ _ ⟨u₂, w₂, hEq, hrel, _⟩ => ⟨u₂, w₂, hEq, hrel⟩)
        (fun _ _ ⟨_, w₂, hEq, _⟩ => by rw [hEq]; rfl)
        (fun x hx a₁ hsup ⟨u₂, w₂, hEq, hrel, hfail⟩ => by
          subst hEq
          exact piCCS_agree_succ_le S hnF hb hd L u P₁ (hpt x hx) (Ostr x) (hmarg x hx)
            hsup hrel hfail)
        hUniq
    have hcover : {p : In × (Option (PiRLCInput q C K s nR_in d t (K_inst + k_inst)) ×
          Option (Fin (K_inst + k_inst) → Fin ((nR_in + nR_wit) * d) → ZMod q)) |
          Succ p.1 p.2} ⊆
        {p | ∃ u₂ w₂, p.2 = (some u₂, some w₂) ∧ piRLCInputRel S hnF B' L u₂ w₂ ∧
          piCCSInputRel S hnF b L (u p.1) (piCCSExtractFromOutput w₂)} ∪
        {p | Err p.1 p.2} := by
      rintro ⟨x, a⟩ ⟨u₂, w₂, hEq, hrel⟩
      by_cases hgood : piCCSInputRel S hnF b L (u x) (piCCSExtractFromOutput w₂)
      · exact Or.inl ⟨u₂, w₂, hEq, hrel, hgood⟩
      · exact Or.inr ⟨u₂, w₂, hEq, hrel, hgood⟩
    have hgoodLe : (inDist.bind fun x => (Ostr x).map fun a => (x, a)).toOuterMeasure
        {p | ∃ u₂ w₂, p.2 = (some u₂, some w₂) ∧ piRLCInputRel S hnF B' L u₂ w₂ ∧
          piCCSInputRel S hnF b L (u p.1) (piCCSExtractFromOutput w₂)} ≤
        extractProb inDist E (fun x w => piCCSInputRel S hnF b L (u x) w) := by
      simp only [extractProb, E, PMF.toOuterMeasure_bind_apply]
      refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
      rw [PMF.map_comp, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      refine MeasureTheory.measure_mono ?_
      rintro a ⟨u₂, w₂, rfl, hrel, hgood⟩
      exact ⟨piCCSExtractFromOutput w₂, by simp [hrel], hgood⟩
    exact ((MeasureTheory.measure_mono hcover).trans (MeasureTheory.measure_union_le _ _)).trans
      (add_le_add hgoodLe hErrLe)

end PiCCSProtocol

end Cslib.Crypto.Protocols.Neo
