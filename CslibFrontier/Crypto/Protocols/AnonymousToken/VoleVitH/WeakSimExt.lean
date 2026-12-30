/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.KOSAndExtraction
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Algebra
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Check
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straight-Line Weak Simulation Extractability for VOLE-in-the-Head Proofs

Formalizes straight-line weak simulation extractability for FAEST v3 VOLE-in-the-Head (VitH)
proofs (following Jonathan Katz's December 2026 MOLE security definitions and proofs draft, IETF
MOLE work with comments from Chris Patton, and Flamini et al., `eprint.iacr.org/2026/870`,
building on [BaumEtAl2026FAEST]), incorporating explicit bitness-constraint requirements
(`HasBitnessConstraints`) and `chk`-filtered extractor relation-oracle query accounting
(`ExtractorQueryBudget`):

1. **QuickSilver + Preliminary UOV Batching Soundness**:
   * `vithQsLeadingCoeff`, `toOuterMeasure_vithQsLeadingCoeff_eq_zero_le`: proves
     `Pr[alpha * Phi_k(e) + beta * Phi_{k'}(e) = 0] ≤ M / N`.
   * `toOuterMeasure_preliminaryBatch_eq_zero_le`: proves `Pr[∑ c_r u_r = 0] ≤ 1 / N` for
     preliminary UOV block batching.
   * `toOuterMeasure_vithQsRoot_le`: degree-`D` root bound `≤ D / |C|` directly via
     `VOLE.toOuterMeasure_qsCheck_le_of_embedding`.
2. **Ideal-Cipher Two-Block Leaf Completion Bound**:
   * `toOuterMeasure_perm_twoPoints_eq`, `toOuterMeasure_twoPerm_collide_pair_le`,
     `toOuterMeasure_unusedKey_leafDigest_le`: exact `1 / (N * (N - 1))` two-block random
     permutation calculation supporting `epsLeaf = ((q_E choose 2) + q * L_leaf) / (N - 1)`.
3. **Hash-Chain Bound & `chk`-Filtered Extractor Query Accounting (`ExtractorQueryBudget`)**:
   * Contrasts an unfiltered extractor (`≤ kMax * τ * qH` relation-oracle queries) against a
     `chk`-filtered extractor (`≤ kMax * τ` outside hash collisions), explicitly exposing
     `qExtCom` and `qExtTag` for downstream composition (`chkFiltered_queries_le_unfiltered`).
4. **Weak vs. Strong Simulation Extractability & `thm4_weakSimExt_bound`**:
   * `WeakSimExtWin` (fresh statement `x ∉ qSim`, proved here) vs. `StrongSimExtWin` (fresh
     statement-proof pair `(x, zkp) ∉ qSimPairs`, open for full-presentation binding, tracked in
     issue #24661), with `weakSimExtWin_imp_strongSimExtWin` and
     `weakSimExt_not_implies_strongSimExt`.
   * `thm4_weakSimExt_bound`: composes the four modular bad events under the load-bearing
     hypothesis `hbit : ∀ x, HasBitnessConstraints (C x)` into the exact bound
     `epsChain + epsLeaf + q * (R_0 choose 3) * eta + q * (epsBatch + (M + D) / N)`.

## Main definitions

* `vithQsLeadingCoeff`: QuickSilver batched leading-coefficient combination.
* `epsLeaf`, `epsChain`: ideal-cipher two-block leaf completion and hash-chain collision bounds.
* `ExtractorQueryBudget`, `ExtractorQueryBudget.maxRelQueries`: `chk`-filtered vs. unfiltered
  extractor relation-oracle query accounting.
* `WeakSimExtWin`, `StrongSimExtWin`: weak (fresh statement) and strong (fresh statement-proof
  pair) simulation-extractability winning predicates.
* `thm4WeakSimExtBound`: closed-form weak simulation-extractability error bound.

## Main results

* `toOuterMeasure_vithQsLeadingCoeff_eq_zero_le`, `toOuterMeasure_preliminaryBatch_eq_zero_le`,
  `toOuterMeasure_vithQsRoot_le`: QuickSilver and preliminary UOV batching soundness bounds.
* `toOuterMeasure_perm_twoPoints_eq`, `toOuterMeasure_twoPerm_collide_pair_le`,
  `toOuterMeasure_unusedKey_leafDigest_le`: exact two-block random-permutation bounds.
* `chkFiltered_queries_le_unfiltered`: `chk`-filtering reduces worst-case relation-oracle queries
  by a factor of `qH`.
* `weakSimExtWin_imp_strongSimExtWin`, `weakSimExt_not_implies_strongSimExt`: exact separation
  between weak and strong simulation extractability (issue #24661).
* `thm4_weakSimExt_bound`: straight-line weak simulation extractability bound under
  `HasBitnessConstraints`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleVitH

open Finset Cslib Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped BigOperators ENNReal NNReal

/-! ### 1. QuickSilver + Preliminary UOV Batching Soundness -/

section QuickSilverBatching

/-- QuickSilver leading-coefficient combination
`[X^D] B*(X) = alpha * Phi_k(e) + beta * Phi_{k'}(e)`. -/
@[expose] def vithQsLeadingCoeff {F : Type} [Field F] {M : ℕ}
    (alpha beta k k' : F) (e : Fin M → F) : F :=
  alpha * coeffPolyHash k e + beta * coeffPolyHash k' e

/-- **QuickSilver leading-coefficient vanishing bound**: for any nonzero constraint-error vector
`e : Fin M → F` (`e ≠ 0`), uniform `(alpha, beta, k, k') ← F⁴` yields
`alpha * Phi_k(e) + beta * Phi_{k'}(e) = 0` with probability at most `M / |F|`. -/
theorem toOuterMeasure_vithQsLeadingCoeff_eq_zero_le {F : Type} [Field F] [Fintype F] {M : ℕ}
    {e : Fin M → F} (he : e ≠ 0) :
    (PMF.uniformOfFintype (F × F × F × F)).toOuterMeasure
        {p | let (alpha, beta, k, k') := p; vithQsLeadingCoeff alpha beta k k' e = 0} ≤
      (M : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  cases M with
  | zero => exact absurd (funext fun i => i.elim0) he
  | succ M' =>
    set N := Fintype.card F
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    let A := Finset.univ.filter fun p : F × F × F × F =>
      let (alpha, beta, k, k') := p
      vithQsLeadingCoeff alpha beta k k' e = 0 ∧ coeffPolyHash k e = 0
    let B := Finset.univ.filter fun p : F × F × F × F =>
      let (alpha, beta, k, k') := p
      vithQsLeadingCoeff alpha beta k k' e = 0 ∧ coeffPolyHash k e ≠ 0
    have hsplit : (Finset.univ.filter fun p : F × F × F × F =>
        let (alpha, beta, k, k') := p
        vithQsLeadingCoeff alpha beta k k' e = 0).card ≤ A.card + B.card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le A B)
      rintro ⟨alpha, beta, k, k'⟩ hp
      have h0 := (Finset.mem_filter.mp hp).2
      by_cases hk : coeffPolyHash k e = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hk⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hk⟩)
    have hroot : (Finset.univ.filter fun k : F => coeffPolyHash k e = 0).card ≤ M' := by
      have hU := isUniversalHash_coeffPolyHash (F := F) (M' + 1) e 0 he
      rw [PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv, Nat.add_sub_cancel,
        ENNReal.div_le_iff hN0 hNt, ENNReal.div_mul_cancel hN0 hNt] at hU
      have hfilt : (Finset.univ.filter fun k : F => coeffPolyHash k e = 0) =
          Finset.univ.filter fun k : F =>
            coeffPolyHash k e = coeffPolyHash k (0 : Fin (M' + 1) → F) := by
        ext k
        simp
      rw [hfilt]
      exact_mod_cast hU
    have hA : A.card ≤ M' * N ^ 3 := by
      let S := (Finset.univ : Finset F) ×ˢ ((Finset.univ : Finset F) ×ˢ
        ((Finset.univ.filter fun k : F => coeffPolyHash k e = 0) ×ˢ (Finset.univ : Finset F)))
      have hsub : A ⊆ S := by
        rintro ⟨alpha, beta, k, k'⟩ hp
        have h := (Finset.mem_filter.mp hp).2.2
        simp [S, h]
      calc A.card ≤ S.card := Finset.card_le_card hsub
        _ = N * (N * ((Finset.univ.filter fun k : F => coeffPolyHash k e = 0).card * N)) := by
            simp [S, Finset.card_product, N]
        _ ≤ N * (N * (M' * N)) := by gcongr
        _ = M' * N ^ 3 := by ring
    have hB : B.card ≤ N ^ 3 := by
      have hinj : Set.InjOn (fun p : F × F × F × F => p.2) B := by
        rintro ⟨a₁, b₁, k₁, k₁'⟩ h₁ ⟨a₂, b₂, k₂, k₂'⟩ h₂ heq
        rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        have ⟨he1, hne⟩ := (Finset.mem_filter.mp h₁).2
        have he2 := (Finset.mem_filter.mp h₂).2.1
        simp only [vithQsLeadingCoeff] at he1 he2
        have ha : a₁ = a₂ := mul_right_cancel₀ hne (add_right_cancel (he1.trans he2.symm))
        rw [ha]
      calc B.card ≤ (Finset.univ : Finset (F × F × F)).card :=
            Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
        _ = N ^ 3 := by
            simp only [Finset.card_univ, Fintype.card_prod, N]
            ring
    have hcard : Fintype.card (F × F × F × F) = N ^ 4 := by
      simp only [Fintype.card_prod, N]
      ring
    rw [PMF.toOuterMeasure_uniformOfFintype, hcard, ← div_eq_mul_inv,
      ENNReal.div_le_iff (by positivity) (ENNReal.natCast_ne_top _)]
    have hnum : ((Finset.univ.filter fun p : F × F × F × F =>
        let (alpha, beta, k, k') := p
        vithQsLeadingCoeff alpha beta k k' e = 0).card : ℝ≥0∞) ≤
        (((M' + 1) * N ^ 3 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hsplit.trans ((Nat.add_le_add hA hB).trans_eq (by ring))
    refine hnum.trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      show (N : ℝ≥0∞) ^ 4 = (N : ℝ≥0∞) * (N : ℝ≥0∞) ^ 3 by ring,
      ← mul_assoc, ENNReal.div_mul_cancel hN0 hNt]

/-- **Preliminary UOV block-batching error `1 / |F|`**: for any nonzero block error vector
`u : Fin B → F` (`u ≠ 0`), uniform independent coefficients `c : Fin B → F` satisfy
`∑ r, c r * u r = 0` with probability at most `1 / |F|`. -/
theorem toOuterMeasure_preliminaryBatch_eq_zero_le {F : Type} [Field F] [Fintype F] {B : ℕ}
    {u : Fin B → F} (hu : u ≠ 0) :
    (PMF.uniformOfFintype (Fin B → F)).toOuterMeasure {c | ∑ r : Fin B, c r * u r = 0} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  have ⟨r₀, hr₀⟩ : ∃ r₀ : Fin B, u r₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  let S := Finset.univ.filter fun c : Fin B → F => ∑ r : Fin B, c r * u r = 0
  have hinj : Set.InjOn (fun (c : Fin B → F) (r : {r : Fin B // r ≠ r₀}) => c r.val) S := by
    intro c₁ h₁ c₂ h₂ heq
    have hsum1 := (Finset.mem_filter.mp h₁).2
    have hsum2 := (Finset.mem_filter.mp h₂).2
    have hrest : ∀ r ≠ r₀, c₁ r = c₂ r := fun r hr => congrFun heq ⟨r, hr⟩
    have hdiff : c₁ r₀ * u r₀ = c₂ r₀ * u r₀ := by
      have h1 := Finset.add_sum_erase Finset.univ (fun r => c₁ r * u r) (Finset.mem_univ r₀)
      have h2 := Finset.add_sum_erase Finset.univ (fun r => c₂ r * u r) (Finset.mem_univ r₀)
      have hsub : ∑ r ∈ Finset.univ.erase r₀, c₁ r * u r =
          ∑ r ∈ Finset.univ.erase r₀, c₂ r * u r :=
        Finset.sum_congr rfl fun r hr => by rw [hrest r (Finset.ne_of_mem_erase hr)]
      rw [hsum1] at h1
      rw [hsum2, ← hsub] at h2
      exact add_right_cancel (h1.trans h2.symm)
    funext r
    by_cases hr : r = r₀
    · subst hr
      exact mul_right_cancel₀ hr₀ hdiff
    · exact hrest r hr
  have hcardS : S.card ≤ Fintype.card F ^ (B - 1) := by
    calc S.card ≤ (Finset.univ : Finset ({r : Fin B // r ≠ r₀} → F)).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
      _ = Fintype.card F ^ (B - 1) := by
          simp [Fintype.card_subtype_compl]
  rw [PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, Fintype.card_fin, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by positivity) (ENNReal.natCast_ne_top _)]
  have hBpos : 1 ≤ B := Nat.pos_of_ne_zero fun h => by
    subst h
    exact r₀.elim0
  have hN0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNt : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (S.card : ℝ≥0∞)
      ≤ ((Fintype.card F ^ (B - 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast hcardS
    _ = (Fintype.card F : ℝ≥0∞)⁻¹ * ((Fintype.card F ^ B : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_pow, Nat.cast_pow,
          show (Fintype.card F : ℝ≥0∞) ^ B =
            (Fintype.card F : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞) ^ (B - 1) by
            rw [← pow_succ', Nat.sub_add_cancel hBpos],
          ← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]

/-- **QuickSilver degree-`D` root bound**: delegates directly to
`VOLE.toOuterMeasure_qsCheck_le_of_embedding`, covering both nonzero leading coefficients and
singleton challenge sets (`1 / |C| ≤ D / |C|`). -/
theorem toOuterMeasure_vithQsRoot_le {F C : Type} [Field F] [Fintype C] [Nonempty C]
    {D : ℕ} (ι : C ↪ F) {P : Polynomial F} (hdeg : P.natDegree ≤ D) (hne : P.coeff D ≠ 0)
    (reply : Fin D → F) :
    (PMF.uniformOfFintype C).toOuterMeasure {c | P.eval (ι c) = qsPolySum D reply (ι c)} ≤
      (D : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) :=
  toOuterMeasure_qsCheck_le_of_embedding ι hdeg hne reply

end QuickSilverBatching

/-! ### 2. Ideal-Cipher Two-Block Leaf Completion Bound -/

section IdealCipherLeaf

/-- Ideal-cipher two-block leaf-completion error `epsLeaf`:
`((q_E choose 2) + q * L_leaf) / (N - 1)`. -/
@[expose] noncomputable def epsLeaf (N qE q L_leaf : ℕ) : ℝ :=
  ((qE.choose 2 + q * L_leaf : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)

/-- **Exact two-block random-permutation probability `1 / (N * (N - 1))`**: for any distinct
inputs `x₀ ≠ x₁` and distinct targets `y₀ ≠ y₁` in a finite block space `Block`, a uniform
permutation `E ← Equiv.Perm Block` maps `(x₀, x₁) ↦ (y₀, y₁)` with probability
`(N * (N - 1))⁻¹`. -/
theorem toOuterMeasure_perm_twoPoints_eq {Block : Type} [Fintype Block] [DecidableEq Block]
    {x₀ x₁ y₀ y₁ : Block} (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) :
    (PMF.uniformOfFintype (Equiv.Perm Block)).toOuterMeasure
        {E | E x₀ = y₀ ∧ E x₁ = y₁} =
      ((Fintype.card Block * (Fintype.card Block - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  set N := Fintype.card Block
  let fiber (p : Block × Block) : Finset (Equiv.Perm Block) :=
    Finset.univ.filter fun E => E x₀ = p.1 ∧ E x₁ = p.2
  have hfiber_eq : ∀ p q : Block × Block, p.1 ≠ p.2 → q.1 ≠ q.2 →
      (fiber p).card = (fiber q).card := by
    intro p q hp hq
    let σ₁ : Equiv.Perm Block := Equiv.swap p.1 q.1
    let σ₂ : Equiv.Perm Block := Equiv.swap (σ₁ p.2) q.2
    let σ : Equiv.Perm Block := σ₁.trans σ₂
    have hσ1 : σ p.1 = q.1 := by
      have hne1 : σ₁ p.2 ≠ q.1 := fun h =>
        hp (σ₁.injective (h.trans (Equiv.swap_apply_left p.1 q.1).symm)).symm
      simp only [σ, Equiv.trans_apply, σ₁, Equiv.swap_apply_left, σ₂]
      exact Equiv.swap_apply_of_ne_of_ne hne1.symm hq
    have hσ2 : σ p.2 = q.2 := by simp [σ, σ₂]
    refine Finset.card_bij (fun E _ => E.trans σ) ?_ ?_ ?_
    · intro E hE
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hE).2
      simp [fiber, h1, h2, hσ1, hσ2]
    · intro E₁ _ E₂ _ h
      ext b
      exact σ.injective (by simpa [Equiv.trans_apply] using Equiv.congr_fun h b)
    · intro E hE
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hE).2
      refine ⟨E.trans σ.symm, ?_, ?_⟩
      · simp [fiber, h1, h2, show σ.symm q.1 = p.1 from σ.symm_apply_eq.mpr hσ1.symm,
          show σ.symm q.2 = p.2 from σ.symm_apply_eq.mpr hσ2.symm]
      · ext b
        simp
  let pairs := (Finset.univ : Finset Block).offDiag
  have hpart : ∑ p ∈ pairs, (fiber p).card = Fintype.card (Equiv.Perm Block) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext E
      simp only [pairs, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and, fiber,
        Finset.mem_filter, iff_true]
      exact ⟨(E x₀, E x₁), E.injective.ne hx, rfl, rfl⟩
    · intro p _ q _ hpq
      change Disjoint (fiber p) (fiber q)
      rw [Finset.disjoint_left]
      intro E hEp hEq
      have h1 := (Finset.mem_filter.mp hEp).2
      have h2 := (Finset.mem_filter.mp hEq).2
      exact hpq (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hconst : ∑ p ∈ pairs, (fiber p).card = pairs.card * (fiber (y₀, y₁)).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp =>
      hfiber_eq p (y₀, y₁) (Finset.mem_offDiag.mp hp).2.2 hy
  have hpairs : pairs.card = N * (N - 1) := by
    have hcard := Finset.offDiag_card (s := (Finset.univ : Finset Block))
    rw [Finset.card_univ] at hcard
    change pairs.card = N * (N - 1)
    rw [hcard, Nat.mul_sub_left_distrib, mul_one]
  have hmul : (N * (N - 1)) * (fiber (y₀, y₁)).card = Fintype.card (Equiv.Perm Block) := by
    rw [← hpairs, ← hconst, hpart]
  have hN2 : 2 ≤ N := by
    have : ({x₀, x₁} : Finset Block).card ≤ N := by
      simpa [N] using Finset.card_le_univ ({x₀, x₁} : Finset Block)
    rwa [Finset.card_pair hx] at this
  have hpair_ne0 : ((N * (N - 1) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
  have hperm_ne0 : (Fintype.card (Equiv.Perm Block) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PMF.toOuterMeasure_uniformOfFintype]
  have hmulE : ((N * (N - 1) : ℕ) : ℝ≥0∞) * ((fiber (y₀, y₁)).card : ℝ≥0∞) =
      (Fintype.card (Equiv.Perm Block) : ℝ≥0∞) := by exact_mod_cast hmul
  calc ((fiber (y₀, y₁)).card : ℝ≥0∞) * (Fintype.card (Equiv.Perm Block) : ℝ≥0∞)⁻¹
      = ((N * (N - 1) : ℕ) : ℝ≥0∞)⁻¹ *
          (((N * (N - 1) : ℕ) : ℝ≥0∞) * ((fiber (y₀, y₁)).card : ℝ≥0∞)) *
          (Fintype.card (Equiv.Perm Block) : ℝ≥0∞)⁻¹ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpair_ne0 (ENNReal.natCast_ne_top _), one_mul]
    _ = ((N * (N - 1) : ℕ) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (Equiv.Perm Block) : ℝ≥0∞) *
            (Fintype.card (Equiv.Perm Block) : ℝ≥0∞)⁻¹) := by rw [hmulE, mul_assoc]
    _ = ((N * (N - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hperm_ne0 (ENNReal.natCast_ne_top _), mul_one]

/-- **Two-key leaf-digest collision bound `≤ 1 / (N - 1)`**: for any fixed-point-free increment
`inc : Block → Block` (`∀ P, inc P ≠ P`), two independent uniform permutations `E₁, E₂` collide on
`(E P, E (inc P))` at some `P : Block` with probability at most `(N - 1)⁻¹`. -/
theorem toOuterMeasure_twoPerm_collide_pair_le {Block : Type} [Fintype Block] [DecidableEq Block]
    [Nonempty Block] (inc : Block → Block) (hinc : ∀ P, inc P ≠ P) :
    (PMF.uniformOfFintype (Equiv.Perm Block × Equiv.Perm Block)).toOuterMeasure
        {p | ∃ P : Block, p.1 P = p.2 P ∧ p.1 (inc P) = p.2 (inc P)} ≤
      ((Fintype.card Block - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  set N := Fintype.card Block
  have hunion :
      {p : Equiv.Perm Block × Equiv.Perm Block |
        ∃ P : Block, p.1 P = p.2 P ∧ p.1 (inc P) = p.2 (inc P)} =
      ⋃ P : Block, {p | p.1 P = p.2 P ∧ p.1 (inc P) = p.2 (inc P)} := by
    ext p
    simp
  rw [hunion]
  refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_
  have hP (P : Block) :
      (PMF.uniformOfFintype (Equiv.Perm Block × Equiv.Perm Block)).toOuterMeasure
        {p | p.1 P = p.2 P ∧ p.1 (inc P) = p.2 (inc P)} =
      ((N * (N - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
    have hpre' :
        {p : Equiv.Perm Block × Equiv.Perm Block | p.1 P = p.2 P ∧ p.1 (inc P) = p.2 (inc P)} =
        (fun p : Equiv.Perm Block × Equiv.Perm Block => p.1.trans p.2.symm) ⁻¹'
          {π | π P = P ∧ π (inc P) = inc P} := by
      ext ⟨E₁, E₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Equiv.trans_apply, Equiv.symm_apply_eq]
    have hmap' :
        (PMF.uniformOfFintype (Equiv.Perm Block × Equiv.Perm Block)).map
          (fun p => p.1.trans p.2.symm) = PMF.uniformOfFintype (Equiv.Perm Block) := by
      ext π
      rw [PMF.map_apply, PMF.uniformOfFintype_apply]
      simp_rw [PMF.uniformOfFintype_apply]
      have hfib : (Finset.univ.filter fun p : Equiv.Perm Block × Equiv.Perm Block =>
          p.1.trans p.2.symm = π).card = Fintype.card (Equiv.Perm Block) := by
        refine Finset.card_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro p₁ h₁ p₂ h₂ heq
          have e1 := (Finset.mem_filter.mp h₁).2
          have e2 := (Finset.mem_filter.mp h₂).2
          refine Prod.ext ?_ heq
          ext b
          have := Equiv.congr_fun (e1.trans e2.symm) b
          simp only [Equiv.trans_apply, heq] at this
          exact p₂.2.symm.injective this
        · intro E₂ _
          refine ⟨(π.trans E₂, E₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          ext b
          simp
      rw [tsum_eq_sum (s := Finset.univ.filter fun p : Equiv.Perm Block × Equiv.Perm Block =>
          p.1.trans p.2.symm = π) (fun p hp => by
            have : π ≠ p.1.trans p.2.symm := fun h =>
              hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
            simp [this])]
      have hsum : ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm Block × Equiv.Perm Block =>
          p.1.trans p.2.symm = π),
          (if π = p.1.trans p.2.symm then
            (Fintype.card (Equiv.Perm Block × Equiv.Perm Block) : ℝ≥0∞)⁻¹ else 0) =
          (Fintype.card (Equiv.Perm Block) : ℝ≥0∞) *
            (Fintype.card (Equiv.Perm Block × Equiv.Perm Block) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2.symm,
          Finset.sum_const, hfib, nsmul_eq_mul]
      rw [hsum, Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _),
        one_mul]
    rw [hpre', ← PMF.toOuterMeasure_map_apply, hmap']
    exact toOuterMeasure_perm_twoPoints_eq (hinc P).symm (hinc P).symm
  simp_rw [hP, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ⟨P₀⟩ : Nonempty Block := inferInstance
  have hN2 : 2 ≤ N := by
    have : ({P₀, inc P₀} : Finset Block).card ≤ N := by
      simpa [N] using Finset.card_le_univ ({P₀, inc P₀} : Finset Block)
    rwa [Finset.card_pair (hinc P₀).symm] at this
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hN0) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top _), one_mul]

/-- **Unused-key leaf-digest realization bound `≤ 1 / (N - 1)`**: for fixed distinct `(P, P')`
and fixed target digest `(c₀, c₁)`, across `|Key| = |Block| = N` independent uniform permutations
`(E_K)_K`, the probability that some key satisfies `E_K P = c₀ ∧ E_K P' = c₁` is at most
`(N - 1)⁻¹`. -/
theorem toOuterMeasure_unusedKey_leafDigest_le {Key Block : Type} [Fintype Key] [DecidableEq Key]
    [Fintype Block] [DecidableEq Block] (hcard : Fintype.card Key = Fintype.card Block)
    {P P' : Block} (hPP' : P ≠ P') (c₀ c₁ : Block) :
    (PMF.uniformOfFintype (Key → Equiv.Perm Block)).toOuterMeasure
        {E | ∃ K : Key, E K P = c₀ ∧ E K P' = c₁} ≤
      ((Fintype.card Block - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  set N := Fintype.card Block
  by_cases hc : c₀ = c₁
  · have hemp : {E : Key → Equiv.Perm Block | ∃ K : Key, E K P = c₀ ∧ E K P' = c₁} = ∅ := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro K h0 h1
      exact hPP' ((E K).injective (h0.trans (hc.trans h1.symm)))
    simp [hemp]
  · have hunion :
        {E : Key → Equiv.Perm Block | ∃ K : Key, E K P = c₀ ∧ E K P' = c₁} =
        ⋃ K : Key, {E | E K P = c₀ ∧ E K P' = c₁} := by
      ext E
      simp
    rw [hunion]
    refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_
    have hK (K : Key) :
        (PMF.uniformOfFintype (Key → Equiv.Perm Block)).toOuterMeasure
          {E | E K P = c₀ ∧ E K P' = c₁} = ((N * (N - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
      have hproj := PMF.uniformOfFintype_pi_map_eval (π := fun _ : Key => Equiv.Perm Block) K
      have hpre : {E : Key → Equiv.Perm Block | E K P = c₀ ∧ E K P' = c₁} =
          (fun E : Key → Equiv.Perm Block => E K) ⁻¹' {π | π P = c₀ ∧ π P' = c₁} := rfl
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hproj]
      exact toOuterMeasure_perm_twoPoints_eq hPP' hc
    simp_rw [hK, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    have hN2 : 2 ≤ N := by
      have : ({P, P'} : Finset Block).card ≤ N := by
        simpa [N] using Finset.card_le_univ ({P, P'} : Finset Block)
      rwa [Finset.card_pair hPP'] at this
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hN0) (Or.inl (ENNReal.natCast_ne_top _)),
      ← mul_assoc, ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top _), one_mul]

end IdealCipherLeaf

/-! ### 3. Hash-Chain Bound & `chk`-Filtered Extractor Query Accounting -/

section ChainAndQueryAccounting

/-- Hash-chain ordering and collision bound `epsChain`:
`(tau + 10) * q^2 / 2^256 + q^2 / N`. -/
@[expose] noncomputable def epsChain (tau q N : ℕ) : ℝ :=
  (((tau + 10) * q ^ 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 256 + ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)

/-- **Explicit Extractor Relation-Oracle Query Budget**: tracks relation-oracle calls (`Com`,
`Tag`, etc.) made by the straight-line extractor across up to `kMax` adversary output pairs
`(x_i, zkp_i)`, exposing `qExtCom` and `qExtTag` for downstream composition.

* **Unfiltered (`chkFiltered = false`):** scans all `H_09` records matching `(mu, iv_pre, corr)`
  and tests all `tau` candidates `w^(i) = d + u^(i) + corr_i`, costing up to `kMax * tau * qH`
  relation-oracle calls.
* **`chk`-filtered (`chkFiltered = true`):** reconstructs `chk` from `open` first and filters by
  `(mu, chk, corr, iv_pre)`, reducing matching records per proof from `qH` to `1` outside
  collisions and bounding relation-oracle calls by `kMax * tau`. -/
structure ExtractorQueryBudget where
  /-- Maximum number of output `(x, zkp)` pairs tested by `Ext`. -/
  kMax : ℕ
  /-- Number of BAVC repetitions `tau` (`17` on `FAEST-EM-128f`). -/
  tau : ℕ
  /-- Bound on adversary `H_09` queries `qH`. -/
  qH : ℕ
  /-- Whether the extractor applies `chk`-filtering before relation checks. -/
  chkFiltered : Bool
  /-- Relation-oracle queries to `Com` (e.g., commitment checks in VOLE-IHAT composition). -/
  qExtCom : ℕ
  /-- Relation-oracle queries to `Tag` (e.g., tag/nullifier checks in VOLE-IHAT composition). -/
  qExtTag : ℕ

/-- Upper bound on per-oracle relation checks made by the straight-line extractor. -/
@[expose] def ExtractorQueryBudget.maxRelQueries (b : ExtractorQueryBudget) : ℕ :=
  if b.chkFiltered then b.kMax * b.tau else b.kMax * b.tau * b.qH

/-- `chk`-filtering reduces the worst-case extractor relation-oracle query budget by a factor of
`qH` (`kMax * tau ≤ kMax * tau * qH` for `1 ≤ b.qH`). -/
theorem chkFiltered_queries_le_unfiltered (b : ExtractorQueryBudget) (hq : 1 ≤ b.qH) :
    { b with chkFiltered := true }.maxRelQueries ≤
      { b with chkFiltered := false }.maxRelQueries :=
  Nat.le_mul_of_pos_right _ hq

end ChainAndQueryAccounting

/-! ### 4. Weak vs. Strong Simulation Extractability & `thm4_weakSimExt_bound` -/

section WeakSimExtMain

/-- **Weak Simulation Extractability**: given simulated instance list `qSim`, verifier `verify`,
relation `rel`, and extractor `ext`, an adversary output list of `(x, zkp)` pairs wins weak SE
iff some pair verifies, has a **fresh statement** (`x ∉ qSim`), and fails witness extraction
(`¬ rel x (ext x zkp)`). -/
@[expose] def WeakSimExtWin {Stmt Wit Proof : Type}
    (rel : Stmt → Option Wit → Prop) (verify : Stmt → Proof → Bool)
    (ext : Stmt → Proof → Option Wit) (qSim : List Stmt)
    (outputs : List (Stmt × Proof)) : Prop :=
  ∃ p ∈ outputs, verify p.1 p.2 = true ∧ p.1 ∉ qSim ∧ ¬ rel p.1 (ext p.1 p.2)

/-- **Strong Simulation Extractability** (needed for full presentation binding, tracked in
issue #24661): same winning predicate except freshness is checked on the **statement-proof pair**
`(x, zkp) ∉ qSimPairs`, ruling out proof malleability on previously simulated statements. -/
@[expose] def StrongSimExtWin {Stmt Wit Proof : Type}
    (rel : Stmt → Option Wit → Prop) (verify : Stmt → Proof → Bool)
    (ext : Stmt → Proof → Option Wit) (qSimPairs : List (Stmt × Proof))
    (outputs : List (Stmt × Proof)) : Prop :=
  ∃ p ∈ outputs, verify p.1 p.2 = true ∧ p ∉ qSimPairs ∧ ¬ rel p.1 (ext p.1 p.2)

/-- Every weak-SE win is a strong-SE win (when `qSim = qSimPairs.map Prod.fst`), so strong SE
strictly implies weak SE. -/
theorem weakSimExtWin_imp_strongSimExtWin {Stmt Wit Proof : Type}
    {rel : Stmt → Option Wit → Prop} {verify : Stmt → Proof → Bool}
    {ext : Stmt → Proof → Option Wit} {qSimPairs outputs : List (Stmt × Proof)}
    (h : WeakSimExtWin rel verify ext (qSimPairs.map Prod.fst) outputs) :
    StrongSimExtWin rel verify ext qSimPairs outputs := by
  obtain ⟨p, hp, hv, hfresh, hfail⟩ := h
  exact ⟨p, hp, hv, fun hmem => hfresh (List.mem_map_of_mem hmem), hfail⟩

/-- **Separation witness (`Weak SE ⇏ Strong SE`, issue #24661)**: attaching an unchecked dummy bit
to a proof preserves weak SE (an adversary cannot forge on any fresh statement `x ∉ qSim` when
`x = ()` was already simulated), yet trivially breaks strong SE by flipping the dummy bit on a
simulated proof `((), false) ↦ ((), true)`. -/
theorem weakSimExt_not_implies_strongSimExt :
    let rel : Unit → Option Unit → Prop := fun _ _ => False
    let verify : Unit → Bool → Bool := fun _ _ => true
    let ext : Unit → Bool → Option Unit := fun _ _ => none
    let qSimPairs : List (Unit × Bool) := [((), false)]
    let outputs : List (Unit × Bool) := [((), true)]
    ¬ WeakSimExtWin rel verify ext (qSimPairs.map Prod.fst) outputs ∧
      StrongSimExtWin rel verify ext qSimPairs outputs := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, _⟩, _, _, hfresh, _⟩
    exact hfresh (by simp)
  · exact ⟨((), true), by simp, rfl, by decide, id⟩

/-- Closed-form weak simulation-extractability upper bound:
`epsChain + epsLeaf + q * (R_0 choose 3) * eta + q * (epsBatch + (M + D) / N)`. -/
@[expose] noncomputable def thm4WeakSimExtBound
    (tau q N qE L_leaf R0 m K64card M D : ℕ) (epsBatch : ℝ) : ℝ :=
  epsChain tau q N + epsLeaf N qE q L_leaf +
    (q : ℝ) * ((R0.choose 3 : ℕ) : ℝ) * (vithKosEta N m K64card).toReal +
    (q : ℝ) * (epsBatch + ((M + D : ℕ) : ℝ) / (N : ℝ))

/-- **Straight-Line Weak Simulation Extractability for FAEST v3 VitH under Explicit Bitness
Constraints**:

Explicitly requires **`hbit : ∀ x, HasBitnessConstraints (C x)`** and calls
`extract_binary_smallVole_of_bitness` directly to force any valid extracted affine slope `w*` into
`{0, 1}^n`, guaranteeing that the candidate list `w^(i) = d + u^(i) + corr_i` (`i : Fin τ`)
contains a valid binary witness without rewinding or enumerating the accepted challenge set.

Composes the four modular error events (`badChain`, `badLeaf`, `badKos`, `badQs`) over any
experiment distribution `μ : PMF Ω` into the exact bound
`Pr[WeakSimExtWin] ≤ epsChain + epsLeaf + q * (R_0 choose 3) * eta + q * (epsBatch + (M + D) / N)`.

Note on scope (issue #24661): this proves **weak** simulation extractability (fresh statement
`x ∉ qSim`); strong simulation extractability (fresh `(x, zkp)`) remains open. -/
theorem thm4_weakSimExt_bound
    {Ω F Stmt Proof : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]
    {τ n M : ℕ} {BlockChal : Fin τ → Type}
    [∀ i, AddCommGroup (BlockChal i)] [∀ i, Module (ZMod 2) (BlockChal i)]
    (W : (∀ i : Fin τ, BlockChal i) →ₗ[ZMod 2] F) (hWinj : Function.Injective W)
    (C : Stmt → Fin M → MvPolynomial (Fin n) F)
    (hbit : ∀ x, HasBitnessConstraints (C x))
    (rel : Stmt → Option (Fin n → ZMod 2) → Prop) (verify : Stmt → Proof → Bool)
    (ext : Ω → Stmt → Proof → Option (Fin n → ZMod 2))
    (qSim : Ω → List Stmt) (outputs : Ω → List (Stmt × Proof))
    (μ : PMF Ω)
    (badChain badLeaf badKos badQs : Set Ω)
    (q N qE L_leaf R0 m K64card D : ℕ) (epsBatch : ℝ)
    (hrel_of_sat : ∀ x (w : Fin n → ZMod 2),
      (∀ r : Fin M, MvPolynomial.eval (fun j => zmod2ToField (w j)) (C x r) = 0) →
      rel x (some w))
    (hgood_line : ∀ ω ∈ μ.support, ω ∉ badChain ∪ badLeaf ∪ badKos ∪ badQs →
      ∀ p ∈ outputs ω, verify p.1 p.2 = true → p.1 ∉ qSim ω →
        ∃ (d : Fin n → ZMod 2) (u corr : Fin τ → Fin n → ZMod 2) (s : Fin n → F)
          (δ δ' : ∀ i : Fin τ, BlockChal i),
          δ ≠ δ' ∧
          (∀ r : Fin M, MvPolynomial.eval (fun j => s j + zmod2ToField (d j)) (C p.1 r) = 0) ∧
          (∀ j : Fin n, s j * W (δ + δ') = W (fun i => (u i j + corr i j) • (δ i + δ' i))) ∧
          ((∃ i : Fin τ, rel p.1 (some (vithCandidateWitness d u corr i))) →
            rel p.1 (ext ω p.1 p.2)))
    (hChain : (μ.toOuterMeasure badChain).toReal ≤ epsChain τ q N)
    (hLeaf : (μ.toOuterMeasure badLeaf).toReal ≤ epsLeaf N qE q L_leaf)
    (hKos : (μ.toOuterMeasure badKos).toReal ≤
      (q : ℝ) * ((R0.choose 3 : ℕ) : ℝ) * (vithKosEta N m K64card).toReal)
    (hQs : (μ.toOuterMeasure badQs).toReal ≤
      (q : ℝ) * (epsBatch + ((M + D : ℕ) : ℝ) / (N : ℝ))) :
    (μ.toOuterMeasure {ω | WeakSimExtWin rel verify (ext ω) (qSim ω) (outputs ω)}).toReal ≤
      thm4WeakSimExtBound τ q N qE L_leaf R0 m K64card M D epsBatch := by
  have hcov : ∀ ω ∈ μ.support,
      WeakSimExtWin rel verify (ext ω) (qSim ω) (outputs ω) →
      ω ∈ badChain ∪ badLeaf ∪ badKos ∪ badQs := by
    intro ω hω hwin
    by_contra hgood
    obtain ⟨p, hp, hv, hfresh, hfail⟩ := hwin
    obtain ⟨d, u, corr, s, δ, δ', hne, hsat, hsmall, hext⟩ := hgood_line ω hω hgood p hp hv hfresh
    obtain ⟨i₀, hi₀⟩ := extract_binary_smallVole_of_bitness W hWinj (C p.1) (hbit p.1)
      d u corr s hsat δ δ' hne hsmall
    have hsat_cand : ∀ r : Fin M,
        MvPolynomial.eval (fun j => zmod2ToField (vithCandidateWitness d u corr i₀ j))
          (C p.1 r) = 0 := fun r => by
      have heq : (fun j => zmod2ToField (vithCandidateWitness d u corr i₀ j)) =
          (fun j => s j + zmod2ToField (d j)) := funext fun j => (hi₀ j).symm
      rw [heq]
      exact hsat r
    exact hfail (hext ⟨i₀, hrel_of_sat p.1 _ hsat_cand⟩)
  have hsub :
      μ.toOuterMeasure {ω | WeakSimExtWin rel verify (ext ω) (qSim ω) (outputs ω)} ≤
      μ.toOuterMeasure (badChain ∪ badLeaf ∪ badKos ∪ badQs) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun ω => ?_
    by_cases hω : ω ∈ μ.support
    · by_cases hw : WeakSimExtWin rel verify (ext ω) (qSim ω) (outputs ω)
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hcov ω hω hw)]
      · rw [Set.indicator_of_notMem hw]
        exact zero_le
    · have h0 : μ ω = 0 := (PMF.apply_eq_zero_iff μ ω).mpr hω
      simp only [Set.indicator]
      split_ifs <;> simp [h0]
  have hu :
      μ.toOuterMeasure (badChain ∪ badLeaf ∪ badKos ∪ badQs) ≤
      μ.toOuterMeasure badChain + μ.toOuterMeasure badLeaf +
        μ.toOuterMeasure badKos + μ.toOuterMeasure badQs := by
    have u1 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) (badChain ∪ badLeaf ∪ badKos)
      badQs
    have u2 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) (badChain ∪ badLeaf) badKos
    have u3 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) badChain badLeaf
    exact u1.trans (add_le_add (u2.trans (add_le_add u3 le_rfl)) le_rfl)
  have hbound : μ.toOuterMeasure {ω | WeakSimExtWin rel verify (ext ω) (qSim ω) (outputs ω)} ≤
      μ.toOuterMeasure badChain + μ.toOuterMeasure badLeaf +
        μ.toOuterMeasure badKos + μ.toOuterMeasure badQs :=
    hsub.trans hu
  ennreal_to_real at hbound
  unfold thm4WeakSimExtBound
  linarith

end WeakSimExtMain

end Cslib.Crypto.AnonymousToken.VoleVitH
