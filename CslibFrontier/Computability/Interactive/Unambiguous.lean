/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unambiguous Interactive Proofs, Reductions, and Sequential Composition

Formalizes public-coin unambiguous interactive proofs (UIP), unambiguous interactive proofs of
proximity (UIPP), and unambiguous public-coin interactive reductions, together with exact
soundness-from-unambiguity and additive-error sequential and finite-chain composition.

## Main definitions

* `Cslib.Interactive.prodPMF`: finite product of independent per-round coin distributions.
* `Cslib.Interactive.PublicCoinProtocol`, `PublicCoinReduction`, `ProverStrat`:
  exact `ℓ`-round public-coin protocols, reductions, and deterministic prover strategies.
* `Cslib.Interactive.IsUIP`, `IsUnambiguousReduction`, `IsUIPP`:
  prescribed completeness and first-deviation unambiguity predicates for interactive proofs,
  reductions, and proximity proofs.
* `Cslib.Interactive.PublicCoinReduction.append`, `appendProtocol`, `chain`:
  sequential composition of public-coin interactive reductions and protocols.

## Main results

* `Cslib.Interactive.uip_soundness_of_unambiguous`: prescribed completeness and
  `ε`-unambiguity imply exact `ε`-soundness with no round-count overhead.
* `Cslib.Interactive.unambiguousReduction_sound`: soundness of an unambiguous reduction.
* `Cslib.Interactive.PublicCoinReduction.append_isUnambiguous`,
  `appendProtocol_isUIP`, `chain_isUnambiguous`: additive unambiguity error under sequential
  and finite-chain composition.
-/

public section

namespace Cslib.Interactive

open Finset Fintype Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Finite Product Distributions and Coin Splitting -/

section ProdPMF

theorem pmf_toOuterMeasure_univ {α : Type*} (p : PMF α) :
    p.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]
  simp

theorem pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≤ 1 := by
  rw [← pmf_toOuterMeasure_univ p]
  exact MeasureTheory.measure_mono (Set.subset_univ S)

/-- Finite product of independent `PMF`s over a finite index type `ι`. -/
noncomputable def prodPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*}
    [∀ i, Fintype (Q i)] (s : ∀ i, PMF (Q i)) : PMF (∀ i, Q i) :=
  PMF.ofFintype (fun q ↦ ∏ i, s i (q i)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ ↦ by
      have h := (s i).tsum_coe
      rwa [tsum_fintype] at h)

@[simp]
theorem prodPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*}
    [∀ i, Fintype (Q i)] (s : ∀ i, PMF (Q i)) (q : ∀ i, Q i) :
    prodPMF s q = ∏ i, s i (q i) := by
  simp [prodPMF]

/-- Combine coins for rounds `≤ j*` and rounds `> j*` into a full coin tuple. -/
@[expose]
def combineCoins {ℓ : ℕ} {Q : Fin ℓ → Type*} (jstar : Fin ℓ)
    (q₁ : ∀ i : {i : Fin ℓ // i.val ≤ jstar.val}, Q i.val)
    (q₂ : ∀ i : {i : Fin ℓ // ¬(i.val ≤ jstar.val)}, Q i.val) : ∀ i : Fin ℓ, Q i :=
  fun i ↦ if h : i.val ≤ jstar.val then q₁ ⟨i, h⟩ else q₂ ⟨i, h⟩

theorem combineCoins_apply {ℓ : ℕ} {Q : Fin ℓ → Type*} (jstar : Fin ℓ)
    (q₁ : ∀ i : {i : Fin ℓ // i.val ≤ jstar.val}, Q i.val)
    (q₂ : ∀ i : {i : Fin ℓ // ¬(i.val ≤ jstar.val)}, Q i.val) (i : Fin ℓ) :
    combineCoins jstar q₁ q₂ i =
      if h : i.val ≤ jstar.val then q₁ ⟨i, h⟩ else q₂ ⟨i, h⟩ := by
  rfl

theorem combineCoins_of_le {ℓ : ℕ} {Q : Fin ℓ → Type*} (jstar : Fin ℓ)
    (q₁ : ∀ i : {i : Fin ℓ // i.val ≤ jstar.val}, Q i.val)
    (q₂ : ∀ i : {i : Fin ℓ // ¬(i.val ≤ jstar.val)}, Q i.val)
    {i : Fin ℓ} (h : i.val ≤ jstar.val) :
    combineCoins jstar q₁ q₂ i = q₁ ⟨i, h⟩ := by
  simp [combineCoins, h]

theorem combineCoins_of_gt {ℓ : ℕ} {Q : Fin ℓ → Type*} (jstar : Fin ℓ)
    (q₁ : ∀ i : {i : Fin ℓ // i.val ≤ jstar.val}, Q i.val)
    (q₂ : ∀ i : {i : Fin ℓ // ¬(i.val ≤ jstar.val)}, Q i.val)
    {i : Fin ℓ} (h : ¬(i.val ≤ jstar.val)) :
    combineCoins jstar q₁ q₂ i = q₂ ⟨i, h⟩ := by
  simp [combineCoins, h]

/-- Restrict a full coin tuple to rounds `≤ j*`. -/
@[expose]
def splitLe {ℓ : ℕ} {Q : Fin ℓ → Type*} (jstar : Fin ℓ) (q : ∀ i : Fin ℓ, Q i) :
    ∀ i : {i : Fin ℓ // i.val ≤ jstar.val}, Q i.val :=
  fun i ↦ q i.val

theorem splitLe_apply {ℓ : ℕ} {Q : Fin ℓ → Type*} (jstar : Fin ℓ) (q : ∀ i : Fin ℓ, Q i)
    (i : {i : Fin ℓ // i.val ≤ jstar.val}) :
    splitLe jstar q i = q i.val := by
  rfl

/-- Restrict a full coin tuple to rounds `> j*`. -/
@[expose]
def splitGt {ℓ : ℕ} {Q : Fin ℓ → Type*} (jstar : Fin ℓ) (q : ∀ i : Fin ℓ, Q i) :
    ∀ i : {i : Fin ℓ // ¬(i.val ≤ jstar.val)}, Q i.val :=
  fun i ↦ q i.val

/-- Equivalence splitting `∀ i : Fin ℓ, Q i` into prefix `≤ j*` and suffix `> j*`. -/
def splitCoinsEquiv {ℓ : ℕ} {Q : Fin ℓ → Type*} (jstar : Fin ℓ) :
    (∀ i : Fin ℓ, Q i) ≃
      (∀ i : {i : Fin ℓ // i.val ≤ jstar.val}, Q i.val) ×
        (∀ i : {i : Fin ℓ // ¬(i.val ≤ jstar.val)}, Q i.val) where
  toFun q := (splitLe jstar q, splitGt jstar q)
  invFun p := combineCoins jstar p.1 p.2
  left_inv q := by
    funext i
    by_cases h : i.val ≤ jstar.val <;> simp [combineCoins, splitLe, splitGt, h]
  right_inv p := by
    ext i
    · simp [splitLe, combineCoins, i.property]
    · simp [splitGt, combineCoins, i.property]

theorem prodPMF_combineCoins {ℓ : ℕ} {Q : Fin ℓ → Type*} [∀ i, Fintype (Q i)]
    (s : ∀ i, PMF (Q i)) (jstar : Fin ℓ)
    (q₁ : ∀ i : {i : Fin ℓ // i.val ≤ jstar.val}, Q i.val)
    (q₂ : ∀ i : {i : Fin ℓ // ¬(i.val ≤ jstar.val)}, Q i.val) :
    prodPMF s (combineCoins jstar q₁ q₂) =
      prodPMF (fun i : {i : Fin ℓ // i.val ≤ jstar.val} ↦ s i.val) q₁ *
        prodPMF (fun i : {i : Fin ℓ // ¬(i.val ≤ jstar.val)} ↦ s i.val) q₂ := by
  simp only [prodPMF_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin ℓ ↦ i.val ≤ jstar.val)
    (fun i ↦ s i (combineCoins jstar q₁ q₂ i))]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [combineCoins, i.property]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [combineCoins, i.property]

/-- Conditioning an event probability under `prodPMF` on the prefix `q₁` up to round `j*`. -/
theorem toOuterMeasure_prodPMF_split {ℓ : ℕ} {Q : Fin ℓ → Type*} [∀ i, Fintype (Q i)]
    (s : ∀ i, PMF (Q i)) (jstar : Fin ℓ) (E : Set (∀ i, Q i)) :
    ((prodPMF s).toOuterMeasure E).toReal =
      ∑ q₁ : ∀ i : {i : Fin ℓ // i.val ≤ jstar.val}, Q i.val,
        (prodPMF (fun i : {i : Fin ℓ // i.val ≤ jstar.val} ↦ s i.val) q₁).toReal *
          ((prodPMF (fun i : {i : Fin ℓ // ¬(i.val ≤ jstar.val)} ↦ s i.val)).toOuterMeasure
            {q₂ | combineCoins jstar q₁ q₂ ∈ E}).toReal := by
  classical
  rw [PMF.toOuterMeasure_apply_toReal]
  rw [← (splitCoinsEquiv (Q := Q) jstar).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  change (if combineCoins jstar q₁ q₂ ∈ E
      then (prodPMF s (combineCoins jstar q₁ q₂)).toReal else 0) = _
  rw [prodPMF_combineCoins, ENNReal.toReal_mul]
  by_cases h : combineCoins jstar q₁ q₂ ∈ E <;> simp [h]

end ProdPMF

/-! ### Unambiguous Interactive Proofs, Reductions, and Composition -/

section UIPDefs

/-- A deterministic prover strategy for an `ℓ`-round public-coin protocol with per-round verifier
query types `Query` and prover answer types `Ans`. -/
abbrev ProverStrat {ℓ : ℕ} (Query Ans : Fin ℓ → Type*) :=
  (j : Fin ℓ) → ((i : {i : Fin ℓ // i.val ≤ j.val}) → Query i.val) → Ans j

/-- Execute a deterministic prover strategy on a full verifier coin sequence `q`. -/
@[expose]
def runProver {ℓ : ℕ} {Query Ans : Fin ℓ → Type*} (P : ProverStrat Query Ans)
    (q : ∀ j : Fin ℓ, Query j) : ∀ j : Fin ℓ, Ans j :=
  fun j ↦ P j (splitLe j q)

theorem runProver_apply {ℓ : ℕ} {Query Ans : Fin ℓ → Type*} (P : ProverStrat Query Ans)
    (q : ∀ j : Fin ℓ, Query j) (j : Fin ℓ) :
    runProver P q j = P j (splitLe j q) := by
  rfl

/-- A prover strategy `Pstar` deviates from `P` for the first time at round `jstar` on coin prefix
`q₁`. -/
@[expose]
def FirstDeviatesAt {ℓ : ℕ} {Query Ans : Fin ℓ → Type*} (P Pstar : ProverStrat Query Ans)
    (jstar : Fin ℓ) (q₁ : ∀ i : {i : Fin ℓ // i.val ≤ jstar.val}, Query i.val) : Prop :=
  Pstar jstar q₁ ≠ P jstar q₁ ∧
    ∀ (j : Fin ℓ) (hj : j.val < jstar.val),
      Pstar j (fun i ↦ q₁ ⟨i.val, le_trans i.property (Nat.le_of_lt hj)⟩) =
        P j (fun i ↦ q₁ ⟨i.val, le_trans i.property (Nat.le_of_lt hj)⟩)

/-- An `ℓ`-round public-coin interactive protocol. -/
structure PublicCoinProtocol (X : Type*) where
  /-- Number of interactive rounds `ℓ`. -/
  rounds : ℕ
  /-- Verifier query space in round `j`. -/
  Query : Fin rounds → Type
  /-- Prover answer space in round `j`. -/
  Ans : Fin rounds → Type
  /-- Finite query space in every round. -/
  fintypeQuery : ∀ j, Fintype (Query j)
  /-- Independent verifier coin distribution in round `j`. -/
  sampler : (j : Fin rounds) → PMF (Query j)
  /-- Prescribed honest prover strategy `P(x, ·)`. -/
  prescribed : X → ProverStrat Query Ans
  /-- Deterministic verifier verdict on `(x, q, a)`. -/
  verdict : X → (∀ j, Query j) → (∀ j, Ans j) → Bool

attribute [instance] PublicCoinProtocol.fintypeQuery

/-- A public-coin protocol `π` is an
`ε`-unambiguous interactive proof (UIP) for a language `L ⊆ X`. -/
structure IsUIP {X : Type*} (π : PublicCoinProtocol X) (L : Set X) (ε : ℝ) : Prop where
  /-- Prescribed completeness: `V(x, q, P(x, q)) = true ↔ x ∈ L` for all `x` and coins `q`. -/
  prescribed_complete :
    ∀ (x : X) (q : ∀ j, π.Query j),
      π.verdict x q (runProver (π.prescribed x) q) = true ↔ x ∈ L
  /-- `ε`-Unambiguity: if `P*` first deviates from `P(x)` in round `j*` on prefix `q₁`, then
  over remaining coins `q₂`, `V` accepts with probability at most `ε`. -/
  unambiguous :
    ∀ (x : X) (jstar : Fin π.rounds)
      (q₁ : ∀ i : {i : Fin π.rounds // i.val ≤ jstar.val}, π.Query i.val)
      (Pstar : ProverStrat π.Query π.Ans),
      FirstDeviatesAt (π.prescribed x) Pstar jstar q₁ →
      ((prodPMF (fun i : {i : Fin π.rounds // ¬(i.val ≤ jstar.val)} ↦
        π.sampler i.val)).toOuterMeasure
        {q₂ | π.verdict x (combineCoins jstar q₁ q₂)
          (runProver Pstar (combineCoins jstar q₁ q₂)) = true}).toReal ≤ ε

/-- Unambiguity implies standard soundness with exact error `ε` (zero
factor-of-`ℓ` loss): for any `x ∉ L` and any deterministic cheating prover `P*`, `V` accepts with
probability at most `ε`. -/
theorem uip_soundness_of_unambiguous {X : Type*} {π : PublicCoinProtocol X} {L : Set X} {ε : ℝ}
    (hUIP : IsUIP π L ε) (hε : 0 ≤ ε) {x : X} (hx : x ∉ L)
    (Pstar : ProverStrat π.Query π.Ans) :
    ((prodPMF π.sampler).toOuterMeasure
      {q | π.verdict x q (runProver Pstar q) = true}).toReal ≤ ε := by
  classical
  let E : Set (∀ j, π.Query j) := {q | π.verdict x q (runProver Pstar q) = true}
  let D (jstar : Fin π.rounds) : Set (∀ j, π.Query j) :=
    {q | FirstDeviatesAt (π.prescribed x) Pstar jstar (splitLe jstar q)}
  have hcover : E ⊆ ⋃ jstar : Fin π.rounds, (D jstar ∩ E) := by
    intro q hq
    have hneq : ∃ j : Fin π.rounds, Pstar j (splitLe j q) ≠ π.prescribed x j (splitLe j q) := by
      by_contra hall
      push Not at hall
      have hrun : runProver Pstar q = runProver (π.prescribed x) q := funext hall
      rw [Set.mem_ofPred_eq, hrun] at hq
      exact hx ((hUIP.prescribed_complete x q).mp hq)
    let S : Finset (Fin π.rounds) :=
      Finset.univ.filter fun j ↦ Pstar j (splitLe j q) ≠ π.prescribed x j (splitLe j q)
    have hSne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hneq
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let jstar := S.min' hSne
    have hjstar_mem : jstar ∈ S := Finset.min'_mem S hSne
    refine Set.mem_iUnion.mpr ⟨jstar, ⟨⟨(Finset.mem_filter.mp hjstar_mem).2, fun j hj ↦ ?_⟩, hq⟩⟩
    by_contra hdev
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdev⟩
    have hle : jstar ≤ j := Finset.min'_le S j hjS
    exact not_lt.mpr hle hj
  have hdisj : Pairwise fun j₁ j₂ : Fin π.rounds ↦ Disjoint (D j₁) (D j₂) := by
    intro j₁ j₂ hne
    refine Set.disjoint_left.mpr fun q h₁ h₂ ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact h₁.1 (h₂.2 j₁ hlt)
    · exact h₂.1 (h₁.2 j₂ hgt)
  have hbound_j : ∀ jstar : Fin π.rounds,
      ((prodPMF π.sampler).toOuterMeasure (D jstar ∩ E)).toReal ≤
        ε * ((prodPMF π.sampler).toOuterMeasure (D jstar)).toReal := by
    intro jstar
    rw [toOuterMeasure_prodPMF_split π.sampler jstar (D jstar ∩ E),
      toOuterMeasure_prodPMF_split π.sampler jstar (D jstar), Finset.mul_sum]
    refine Finset.sum_le_sum fun q₁ _ ↦ ?_
    have hD_indep : ∀ q₂, combineCoins jstar q₁ q₂ ∈ D jstar ↔
        FirstDeviatesAt (π.prescribed x) Pstar jstar q₁ := by
      intro q₂
      have hsp : splitLe jstar (combineCoins jstar q₁ q₂) = q₁ := by
        funext i; simp [splitLe, combineCoins, i.property]
      simp [D, hsp]
    by_cases hdev : FirstDeviatesAt (π.prescribed x) Pstar jstar q₁
    · have hD_univ : {q₂ | combineCoins jstar q₁ q₂ ∈ D jstar} = Set.univ := by
        ext q₂; simp [hD_indep q₂, hdev]
      have hDE_eq : {q₂ | combineCoins jstar q₁ q₂ ∈ D jstar ∩ E} =
          {q₂ | combineCoins jstar q₁ q₂ ∈ E} := by
        ext q₂; simp [hD_indep q₂, hdev]
      rw [hD_univ, hDE_eq, pmf_toOuterMeasure_univ, ENNReal.toReal_one, mul_one]
      have hunamb := hUIP.unambiguous x jstar q₁ Pstar hdev
      calc (prodPMF (fun i : {i : Fin π.rounds // i.val ≤ jstar.val} ↦ π.sampler i.val) q₁).toReal *
            ((prodPMF (fun i : {i : Fin π.rounds // ¬(i.val ≤ jstar.val)} ↦
              π.sampler i.val)).toOuterMeasure {q₂ | combineCoins jstar q₁ q₂ ∈ E}).toReal
          ≤ (prodPMF (fun i : {i : Fin π.rounds // i.val ≤ jstar.val} ↦
              π.sampler i.val) q₁).toReal * ε :=
            mul_le_mul_of_nonneg_left hunamb ENNReal.toReal_nonneg
        _ = ε * (prodPMF (fun i : {i : Fin π.rounds // i.val ≤ jstar.val} ↦
              π.sampler i.val) q₁).toReal :=
            mul_comm _ _
    · have hD_empty : {q₂ | combineCoins jstar q₁ q₂ ∈ D jstar} = ∅ := by
        ext q₂; simp [hD_indep q₂, hdev]
      have hDE_empty : {q₂ | combineCoins jstar q₁ q₂ ∈ D jstar ∩ E} = ∅ := by
        ext q₂; simp [hD_indep q₂, hdev]
      rw [hD_empty, hDE_empty]
      simp
  have hsum_D :
      ∑ jstar : Fin π.rounds, ((prodPMF π.sampler).toOuterMeasure (D jstar)).toReal ≤ 1 := by
    have hsum_eq : ∑ jstar : Fin π.rounds, ((prodPMF π.sampler).toOuterMeasure (D jstar)).toReal =
        ((prodPMF π.sampler).toOuterMeasure (⋃ jstar : Fin π.rounds, D jstar)).toReal := by
      simp only [PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hmem : ∃ j : Fin π.rounds, q ∈ D j
      · obtain ⟨j₀, hj₀⟩ := hmem
        have huniq : ∀ j : Fin π.rounds, q ∈ D j ↔ j = j₀ := fun j ↦
          ⟨fun hj ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) hj hj₀,
            fun h ↦ h ▸ hj₀⟩
        simp only [Set.mem_iUnion, huniq, exists_eq, ↓reduceIte]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · push Not at hmem
        simp [Set.mem_iUnion, hmem]
    rw [hsum_eq]
    have hle1 : (prodPMF π.sampler).toOuterMeasure (⋃ jstar, D jstar) ≤ 1 :=
      PMF.toOuterMeasure_le_one _ _
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans_eq ENNReal.toReal_one
  have hE_le_sum : ((prodPMF π.sampler).toOuterMeasure E).toReal ≤
      ∑ jstar : Fin π.rounds, ((prodPMF π.sampler).toOuterMeasure (D jstar ∩ E)).toReal := by
    have hmono := (prodPMF π.sampler).toOuterMeasure.mono hcover
    have hsubadd : (prodPMF π.sampler).toOuterMeasure (⋃ jstar : Fin π.rounds, (D jstar ∩ E)) ≤
        ∑ jstar : Fin π.rounds, (prodPMF π.sampler).toOuterMeasure (D jstar ∩ E) := by
      have h1 := MeasureTheory.measure_iUnion_fintype_le (prodPMF π.sampler).toOuterMeasure
        (fun jstar : Fin π.rounds ↦ D jstar ∩ E)
      simpa using h1
    have hle := hmono.trans hsubadd
    have htop : (∑ jstar : Fin π.rounds, (prodPMF π.sampler).toOuterMeasure (D jstar ∩ E)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun j _ ↦ PMF.toOuterMeasure_ne_top _ _
    have hreal := ENNReal.toReal_mono htop hle
    rwa [ENNReal.toReal_sum fun j _ ↦ PMF.toOuterMeasure_ne_top _ _] at hreal
  calc ((prodPMF π.sampler).toOuterMeasure E).toReal
      ≤ ∑ jstar : Fin π.rounds, ((prodPMF π.sampler).toOuterMeasure (D jstar ∩ E)).toReal :=
        hE_le_sum
    _ ≤ ∑ jstar : Fin π.rounds, ε * ((prodPMF π.sampler).toOuterMeasure (D jstar)).toReal :=
        Finset.sum_le_sum fun jstar _ ↦ hbound_j jstar
    _ = ε * ∑ jstar : Fin π.rounds, ((prodPMF π.sampler).toOuterMeasure (D jstar)).toReal :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hsum_D hε
    _ = ε := mul_one ε

/-- An `ℓ`-round public-coin interactive reduction outputting `Option Y` (`none` = reject). -/
structure PublicCoinReduction (X Y : Type*) where
  /-- Number of interactive rounds `ℓ`. -/
  rounds : ℕ
  /-- Verifier query space in round `j`. -/
  Query : Fin rounds → Type
  /-- Prover answer space in round `j`. -/
  Ans : Fin rounds → Type
  /-- Finite query space in every round. -/
  fintypeQuery : ∀ j, Fintype (Query j)
  /-- Independent verifier coin distribution in round `j`. -/
  sampler : (j : Fin rounds) → PMF (Query j)
  /-- Prescribed honest prover strategy `P(x, ·)`. -/
  prescribed : X → ProverStrat Query Ans
  /-- Deterministic verifier output (`none` on reject, `some y` on accept). -/
  output : X → (∀ j, Query j) → (∀ j, Ans j) → Option Y

attribute [instance] PublicCoinReduction.fintypeQuery

/-- An `ε`-unambiguous interactive reduction from `L₁ ⊆ X` to `L₂ ⊆ Y`. -/
structure IsUnambiguousReduction {X Y : Type*} (R : PublicCoinReduction X Y)
    (L₁ : Set X) (L₂ : Set Y) (ε : ℝ) : Prop where
  /-- Prescribed completeness: the honest run outputs an element of `L₂` iff `x ∈ L₁`. -/
  prescribed_complete :
    ∀ (x : X) (q : ∀ j, R.Query j),
      (∃ y ∈ L₂, R.output x q (runProver (R.prescribed x) q) = some y) ↔ x ∈ L₁
  /-- `ε`-Unambiguity: if `P*` first deviates in round `j*` on prefix `q₁`, then over remaining
  coins `q₂`, `R` outputs an element of `L₂` with probability at most `ε`. -/
  unambiguous :
    ∀ (x : X) (jstar : Fin R.rounds)
      (q₁ : ∀ i : {i : Fin R.rounds // i.val ≤ jstar.val}, R.Query i.val)
      (Pstar : ProverStrat R.Query R.Ans),
      FirstDeviatesAt (R.prescribed x) Pstar jstar q₁ →
      ((prodPMF (fun i : {i : Fin R.rounds // ¬(i.val ≤ jstar.val)} ↦
        R.sampler i.val)).toOuterMeasure
        {q₂ | ∃ y ∈ L₂, R.output x (combineCoins jstar q₁ q₂)
          (runProver Pstar (combineCoins jstar q₁ q₂)) = some y}).toReal ≤ ε

/-- Soundness of an unambiguous reduction for `x ∉ L₁`: immediate specialization of
`uip_soundness_of_unambiguous`. -/
theorem unambiguousReduction_sound {X Y : Type*} {R : PublicCoinReduction X Y}
    {L₁ : Set X} {L₂ : Set Y} {ε : ℝ}
    (hR : IsUnambiguousReduction R L₁ L₂ ε) (hε : 0 ≤ ε) {x : X} (hx : x ∉ L₁)
    (Pstar : ProverStrat R.Query R.Ans) :
    ((prodPMF R.sampler).toOuterMeasure
      {q | ∃ y ∈ L₂, R.output x q (runProver Pstar q) = some y}).toReal ≤ ε := by
  classical
  let π : PublicCoinProtocol X :=
    { rounds := R.rounds
      Query := R.Query
      Ans := R.Ans
      fintypeQuery := R.fintypeQuery
      sampler := R.sampler
      prescribed := R.prescribed
      verdict := fun x q a ↦ decide (∃ y ∈ L₂, R.output x q a = some y) }
  have hUIP : IsUIP π L₁ ε :=
    { prescribed_complete := fun x q ↦ by
        simp only [π, decide_eq_true_eq]
        exact hR.prescribed_complete x q
      unambiguous := fun x jstar q₁ Pstar hdev ↦ by
        simp only [π, decide_eq_true_eq]
        exact hR.unambiguous x jstar q₁ Pstar hdev }
  simpa only [π, decide_eq_true_eq] using uip_soundness_of_unambiguous hUIP hε hx Pstar

/-- An unambiguous interactive proof
of proximity (UIPP) with respect to an arbitrary distance `distFn : X → Set X → ℕ∞` (instantiated
with `colDistSet` for column distance $\Delta_c$). -/
structure IsUIPP {X : Type*} (π : PublicCoinProtocol X) (L : Set X)
    (distFn : X → Set X → ℕ∞) (d : ℕ) (ε : ℝ) : Prop where
  /-- Perfect completeness on `x ∈ L`. -/
  complete : ∀ x ∈ L, ∀ q : ∀ j, π.Query j,
    π.verdict x q (runProver (π.prescribed x) q) = true
  /-- Proximity soundness on inputs `d`-far from `L`. -/
  proximity_sound : ∀ x, (d : ℕ∞) < distFn x L → ∀ Pstar : ProverStrat π.Query π.Ans,
    ((prodPMF π.sampler).toOuterMeasure
      {q | π.verdict x q (runProver Pstar q) = true}).toReal ≤ ε
  /-- Unambiguity on all inputs `x ∈ L` (and any deviating prover). -/
  unambiguous :
    ∀ x ∈ L, ∀ (jstar : Fin π.rounds)
      (q₁ : ∀ i : {i : Fin π.rounds // i.val ≤ jstar.val}, π.Query i.val)
      (Pstar : ProverStrat π.Query π.Ans),
      FirstDeviatesAt (π.prescribed x) Pstar jstar q₁ →
      ((prodPMF (fun i : {i : Fin π.rounds // ¬(i.val ≤ jstar.val)} ↦
        π.sampler i.val)).toOuterMeasure
        {q₂ | π.verdict x (combineCoins jstar q₁ q₂)
          (runProver Pstar (combineCoins jstar q₁ q₂)) = true}).toReal ≤ ε

/-! #### Sequential Composition of `PublicCoinReduction` and `PublicCoinProtocol` -/

/-- Type-level concatenation of two `Fin`-indexed families via `finSumFinEquiv.symm`. -/
@[expose] def appendFam {m n : ℕ} (A : Fin m → Type) (B : Fin n → Type) : Fin (m + n) → Type :=
  fun j ↦ Sum.elim A B (finSumFinEquiv.symm j)

@[instance_reducible]
private def fintypeAppendFam {m n : ℕ} (A : Fin m → Type) (B : Fin n → Type)
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] (j : Fin (m + n)) : Fintype (appendFam A B j) :=
  Sum.casesOn (motive := fun s ↦ Fintype (Sum.elim A B s)) (finSumFinEquiv.symm j)
    (fun i ↦ inferInstanceAs (Fintype (A i))) (fun i ↦ inferInstanceAs (Fintype (B i)))

attribute [local instance] fintypeAppendFam

private def castLeft {m n : ℕ} {A : Fin m → Type} {B : Fin n → Type} (i : Fin m) :
    appendFam A B (finSumFinEquiv (Sum.inl i)) ≃ A i :=
  Equiv.cast (congrArg (Sum.elim A B) (finSumFinEquiv.symm_apply_apply (Sum.inl i)))

private def castRight {m n : ℕ} {A : Fin m → Type} {B : Fin n → Type} (i : Fin n) :
    appendFam A B (finSumFinEquiv (Sum.inr i)) ≃ B i :=
  Equiv.cast (congrArg (Sum.elim A B) (finSumFinEquiv.symm_apply_apply (Sum.inr i)))

private def splitLeft {m n : ℕ} {A : Fin m → Type} {B : Fin n → Type}
    (q : ∀ j : Fin (m + n), appendFam A B j) : ∀ i : Fin m, A i :=
  fun i ↦ castLeft i (q (finSumFinEquiv (Sum.inl i)))

private def splitRight {m n : ℕ} {A : Fin m → Type} {B : Fin n → Type}
    (q : ∀ j : Fin (m + n), appendFam A B j) : ∀ i : Fin n, B i :=
  fun i ↦ castRight i (q (finSumFinEquiv (Sum.inr i)))

private def joinFam {m n : ℕ} {A : Fin m → Type} {B : Fin n → Type}
    (q₁ : ∀ i : Fin m, A i) (q₂ : ∀ i : Fin n, B i) : ∀ j : Fin (m + n), appendFam A B j :=
  fun j ↦ Sum.casesOn (motive := fun s ↦ Sum.elim A B s) (finSumFinEquiv.symm j) q₁ q₂

private theorem cast_sumCasesOn_inl {α β : Type*} {P : α ⊕ β → Type*}
    (f : ∀ a, P (Sum.inl a)) (g : ∀ b, P (Sum.inr b))
    {s : α ⊕ β} {a : α} (h : s = Sum.inl a) :
    cast (congrArg P h) (Sum.casesOn (motive := P) s f g) = f a := by
  subst h; rfl

private theorem cast_sumCasesOn_inr {α β : Type*} {P : α ⊕ β → Type*}
    (f : ∀ a, P (Sum.inl a)) (g : ∀ b, P (Sum.inr b))
    {s : α ⊕ β} {b : β} (h : s = Sum.inr b) :
    cast (congrArg P h) (Sum.casesOn (motive := P) s f g) = g b := by
  subst h; rfl

private theorem pmf_sumCasesOn_inl {α β : Type*} {P : α ⊕ β → Type*}
    (f : ∀ a, PMF (P (Sum.inl a))) (g : ∀ b, PMF (P (Sum.inr b)))
    {s : α ⊕ β} {a : α} (h : s = Sum.inl a) (x : P s) :
    (Sum.casesOn (motive := fun s ↦ PMF (P s)) s f g) x = f a (cast (congrArg P h) x) := by
  subst h; rfl

private theorem pmf_sumCasesOn_inr {α β : Type*} {P : α ⊕ β → Type*}
    (f : ∀ a, PMF (P (Sum.inl a))) (g : ∀ b, PMF (P (Sum.inr b)))
    {s : α ⊕ β} {b : β} (h : s = Sum.inr b) (x : P s) :
    (Sum.casesOn (motive := fun s ↦ PMF (P s)) s f g) x = g b (cast (congrArg P h) x) := by
  subst h; rfl

private def appendSampler {m n : ℕ} {A : Fin m → Type} {B : Fin n → Type}
    (s₁ : ∀ i, PMF (A i)) (s₂ : ∀ i, PMF (B i)) (j : Fin (m + n)) : PMF (appendFam A B j) :=
  Sum.casesOn (motive := fun s ↦ PMF (Sum.elim A B s)) (finSumFinEquiv.symm j) s₁ s₂

private theorem appendSampler_inl {m n : ℕ} {A : Fin m → Type} {B : Fin n → Type}
    (s₁ : ∀ i, PMF (A i)) (s₂ : ∀ i, PMF (B i)) (i : Fin m)
    (x : appendFam A B (finSumFinEquiv (Sum.inl i))) :
    appendSampler s₁ s₂ (finSumFinEquiv (Sum.inl i)) x = s₁ i (castLeft i x) :=
  pmf_sumCasesOn_inl (P := Sum.elim A B) s₁ s₂ (finSumFinEquiv.symm_apply_apply (Sum.inl i)) x

private theorem appendSampler_inr {m n : ℕ} {A : Fin m → Type} {B : Fin n → Type}
    (s₁ : ∀ i, PMF (A i)) (s₂ : ∀ i, PMF (B i)) (i : Fin n)
    (x : appendFam A B (finSumFinEquiv (Sum.inr i))) :
    appendSampler s₁ s₂ (finSumFinEquiv (Sum.inr i)) x = s₂ i (castRight i x) :=
  pmf_sumCasesOn_inr (P := Sum.elim A B) s₁ s₂ (finSumFinEquiv.symm_apply_apply (Sum.inr i)) x

/-- Convert a `PublicCoinProtocol X` into a `PublicCoinReduction X Unit` outputting `some ()`
iff the verifier accepts. -/
def PublicCoinProtocol.toReduction {X : Type*} (π : PublicCoinProtocol X) :
    PublicCoinReduction X Unit where
  rounds := π.rounds
  Query := π.Query
  Ans := π.Ans
  fintypeQuery := π.fintypeQuery
  sampler := π.sampler
  prescribed := π.prescribed
  output x q a := if π.verdict x q a = true then some () else none

theorem isUnambiguousReduction_toReduction_iff {X : Type*} (π : PublicCoinProtocol X)
    (L : Set X) (ε : ℝ) :
    IsUnambiguousReduction π.toReduction L Set.univ ε ↔ IsUIP π L ε := by
  constructor
  · intro h
    refine ⟨fun x q ↦ ?_, fun x jstar q₁ Pstar hdev ↦ ?_⟩
    · have h1 := h.prescribed_complete x q
      simp only [PublicCoinProtocol.toReduction, Set.mem_univ, true_and,
        ite_eq_left_iff, reduceCtorEq, imp_false, not_not, exists_const] at h1
      exact h1
    · have h1 := h.unambiguous x jstar q₁ Pstar hdev
      simp only [PublicCoinProtocol.toReduction, Set.mem_univ, true_and,
        ite_eq_left_iff, reduceCtorEq, imp_false, not_not, exists_const] at h1
      exact h1
  · intro h
    refine ⟨fun x q ↦ ?_, fun x jstar q₁ Pstar hdev ↦ ?_⟩
    · simp only [PublicCoinProtocol.toReduction, Set.mem_univ, true_and,
        ite_eq_left_iff, reduceCtorEq, imp_false, not_not, exists_const]
      exact h.prescribed_complete x q
    · simp only [PublicCoinProtocol.toReduction, Set.mem_univ, true_and,
        ite_eq_left_iff, reduceCtorEq, imp_false, not_not, exists_const]
      exact h.unambiguous x jstar q₁ Pstar hdev

/-- Identity `0`-round public-coin reduction. -/
def PublicCoinReduction.id (X : Type*) : PublicCoinReduction X X where
  rounds := 0
  Query := Fin.elim0
  Ans := Fin.elim0
  fintypeQuery j := Fin.elim0 j
  sampler j := Fin.elim0 j
  prescribed _ j := Fin.elim0 j
  output x _ _ := some x

theorem PublicCoinReduction.id_isUnambiguous {X : Type*} (L : Set X) :
    IsUnambiguousReduction (PublicCoinReduction.id X) L L 0 :=
  ⟨fun _ _ ↦ by simp [PublicCoinReduction.id], fun _ jstar ↦ Fin.elim0 jstar⟩

private noncomputable def appendPrescribedAux {X Y Z : Type*} [Nonempty Y]
    (R₁ : PublicCoinReduction X Y) (R₂ : PublicCoinReduction Y Z) (x : X)
    (s : Fin R₁.rounds ⊕ Fin R₂.rounds)
    (qPre : ∀ i : {i : Fin (R₁.rounds + R₂.rounds) // i.val ≤ (finSumFinEquiv s).val},
      appendFam R₁.Query R₂.Query i.val) : Sum.elim R₁.Ans R₂.Ans s :=
  match s with
  | Sum.inl j₁ =>
    R₁.prescribed x j₁ fun i ↦
      castLeft i.val (qPre ⟨finSumFinEquiv (Sum.inl i.val), by
        change i.val.val ≤ j₁.val; exact i.property⟩)
  | Sum.inr j₂ =>
    let q₁ : ∀ i : Fin R₁.rounds, R₁.Query i :=
      fun i ↦ castLeft i (qPre ⟨finSumFinEquiv (Sum.inl i), by
        change i.val ≤ R₁.rounds + j₂.val; omega⟩)
    let y : Y := (R₁.output x q₁ (runProver (R₁.prescribed x) q₁)).getD (Classical.arbitrary Y)
    R₂.prescribed y j₂ fun i ↦
      castRight i.val (qPre ⟨finSumFinEquiv (Sum.inr i.val), by
        change R₁.rounds + i.val.val ≤ R₁.rounds + j₂.val; have := i.property; omega⟩)

private theorem cast_appendPrescribedAux_inl {X Y Z : Type*} [Nonempty Y]
    (R₁ : PublicCoinReduction X Y) (R₂ : PublicCoinReduction Y Z) (x : X)
    {s : Fin R₁.rounds ⊕ Fin R₂.rounds} {j₁ : Fin R₁.rounds} (h : s = Sum.inl j₁)
    (qPre : ∀ i : {i : Fin (R₁.rounds + R₂.rounds) // i.val ≤ (finSumFinEquiv s).val},
      appendFam R₁.Query R₂.Query i.val) :
    cast (congrArg (Sum.elim R₁.Ans R₂.Ans) h) (appendPrescribedAux R₁ R₂ x s qPre) =
      R₁.prescribed x j₁ fun i ↦
        castLeft i.val (qPre ⟨finSumFinEquiv (Sum.inl i.val), by
          rw [h]; change i.val.val ≤ j₁.val; exact i.property⟩) := by
  subst h; rfl

private theorem cast_appendPrescribedAux_inr {X Y Z : Type*} [Nonempty Y]
    (R₁ : PublicCoinReduction X Y) (R₂ : PublicCoinReduction Y Z) (x : X)
    {s : Fin R₁.rounds ⊕ Fin R₂.rounds} {j₂ : Fin R₂.rounds} (h : s = Sum.inr j₂)
    (qPre : ∀ i : {i : Fin (R₁.rounds + R₂.rounds) // i.val ≤ (finSumFinEquiv s).val},
      appendFam R₁.Query R₂.Query i.val) :
    cast (congrArg (Sum.elim R₁.Ans R₂.Ans) h) (appendPrescribedAux R₁ R₂ x s qPre) =
      let q₁ : ∀ i : Fin R₁.rounds, R₁.Query i :=
        fun i ↦ castLeft i (qPre ⟨finSumFinEquiv (Sum.inl i), by
          rw [h]; change i.val ≤ R₁.rounds + j₂.val; omega⟩)
      let y : Y := (R₁.output x q₁ (runProver (R₁.prescribed x) q₁)).getD (Classical.arbitrary Y)
      R₂.prescribed y j₂ fun i ↦
        castRight i.val (qPre ⟨finSumFinEquiv (Sum.inr i.val), by
          rw [h]; change R₁.rounds + i.val.val ≤ R₁.rounds + j₂.val; have :=
            i.property; omega⟩) := by
  subst h; rfl

private theorem cast_sumCasesOn_imp_inl {α β : Type*} {P : α ⊕ β → Type*} {Prop' : α ⊕ β → Prop}
    (f : ∀ a, Prop' (Sum.inl a) → P (Sum.inl a)) (g : ∀ b, Prop' (Sum.inr b) → P (Sum.inr b))
    {s : α ⊕ β} {a : α} (h : s = Sum.inl a) (hp : Prop' s) :
    cast (congrArg P h) (Sum.casesOn (motive := fun s ↦ Prop' s → P s) s f g hp) =
      f a (h ▸ hp) := by
  subst h; rfl

private theorem cast_sumCasesOn_imp_inr {α β : Type*} {P : α ⊕ β → Type*} {Prop' : α ⊕ β → Prop}
    (f : ∀ a, Prop' (Sum.inl a) → P (Sum.inl a)) (g : ∀ b, Prop' (Sum.inr b) → P (Sum.inr b))
    {s : α ⊕ β} {b : β} (h : s = Sum.inr b) (hp : Prop' s) :
    cast (congrArg P h) (Sum.casesOn (motive := fun s ↦ Prop' s → P s) s f g hp) =
      g b (h ▸ hp) := by
  subst h; rfl

/-- Sequential composition of two public-coin reductions `R₁ : X → Option Y` and
`R₂ : Y → Option Z`. -/
@[reducible]
noncomputable def PublicCoinReduction.append {X Y Z : Type*} [Nonempty Y]
    (R₁ : PublicCoinReduction X Y) (R₂ : PublicCoinReduction Y Z) :
    PublicCoinReduction X Z where
  rounds := R₁.rounds + R₂.rounds
  Query := appendFam R₁.Query R₂.Query
  Ans := appendFam R₁.Ans R₂.Ans
  fintypeQuery := fintypeAppendFam R₁.Query R₂.Query
  sampler := appendSampler R₁.sampler R₂.sampler
  prescribed x j qPre :=
    appendPrescribedAux R₁ R₂ x (finSumFinEquiv.symm j)
      (fun i ↦ qPre ⟨i.val, by simpa using i.property⟩)
  output x q a :=
    match R₁.output x (splitLeft q) (splitLeft a) with
    | none => none
    | some y => R₂.output y (splitRight q) (splitRight a)

/-- Sequential composition of a reduction `R` with a protocol `π`. -/
noncomputable def PublicCoinReduction.appendProtocol {X Y : Type*} [Nonempty Y]
    (R : PublicCoinReduction X Y) (π : PublicCoinProtocol Y) : PublicCoinProtocol X where
  rounds := (R.append π.toReduction).rounds
  Query := (R.append π.toReduction).Query
  Ans := (R.append π.toReduction).Ans
  fintypeQuery := (R.append π.toReduction).fintypeQuery
  sampler := (R.append π.toReduction).sampler
  prescribed := (R.append π.toReduction).prescribed
  verdict x q a := ((R.append π.toReduction).output x q a).isSome

private theorem castLeft_append_prescribed {X Y Z : Type*} [Nonempty Y]
    (R₁ : PublicCoinReduction X Y) (R₂ : PublicCoinReduction Y Z) (x : X) (j₁ : Fin R₁.rounds)
    (qPre : ∀ i : {i : Fin (R₁.rounds + R₂.rounds) // i.val ≤ (finSumFinEquiv (Sum.inl j₁)).val},
      appendFam R₁.Query R₂.Query i.val) :
    castLeft j₁ ((R₁.append R₂).prescribed x (finSumFinEquiv (Sum.inl j₁)) qPre) =
      R₁.prescribed x j₁ fun i ↦
        castLeft i.val (qPre ⟨finSumFinEquiv (Sum.inl i.val),
          by change i.val.val ≤ j₁.val; exact i.property⟩) :=
  cast_appendPrescribedAux_inl R₁ R₂ x (finSumFinEquiv.symm_apply_apply (Sum.inl j₁)) _

private theorem castRight_append_prescribed {X Y Z : Type*} [Nonempty Y]
    (R₁ : PublicCoinReduction X Y) (R₂ : PublicCoinReduction Y Z) (x : X) (j₂ : Fin R₂.rounds)
    (qPre : ∀ i : {i : Fin (R₁.rounds + R₂.rounds) // i.val ≤ (finSumFinEquiv (Sum.inr j₂)).val},
      appendFam R₁.Query R₂.Query i.val) :
    castRight j₂ ((R₁.append R₂).prescribed x (finSumFinEquiv (Sum.inr j₂)) qPre) =
      let q₁ : ∀ i : Fin R₁.rounds, R₁.Query i :=
        fun i ↦ castLeft i (qPre ⟨finSumFinEquiv (Sum.inl i), by
          change i.val ≤ R₁.rounds + j₂.val; omega⟩)
      let y : Y := (R₁.output x q₁ (runProver (R₁.prescribed x) q₁)).getD (Classical.arbitrary Y)
      R₂.prescribed y j₂ fun i ↦
        castRight i.val (qPre ⟨finSumFinEquiv (Sum.inr i.val), by
          change R₁.rounds + i.val.val ≤ R₁.rounds + j₂.val; have := i.property; omega⟩) :=
  cast_appendPrescribedAux_inr R₁ R₂ x (finSumFinEquiv.symm_apply_apply (Sum.inr j₂)) _

/-- **Sequential composition of unambiguous reductions adds errors** (`ε₁ + ε₂`). -/
theorem PublicCoinReduction.append_isUnambiguous {X Y Z : Type*} [Nonempty Y]
    {R₁ : PublicCoinReduction X Y} {R₂ : PublicCoinReduction Y Z}
    {L₁ : Set X} {L₂ : Set Y} {L₃ : Set Z} {ε₁ ε₂ : ℝ}
    (hR₁ : IsUnambiguousReduction R₁ L₁ L₂ ε₁) (hR₂ : IsUnambiguousReduction R₂ L₂ L₃ ε₂)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    IsUnambiguousReduction (R₁.append R₂) L₁ L₃ (ε₁ + ε₂) := by
  classical
  refine ⟨fun x q ↦ ?_, fun x jstar q₁ Pstar hdev ↦ ?_⟩
  · have hrunL : splitLeft (runProver ((R₁.append R₂).prescribed x) q) =
        runProver (R₁.prescribed x) (splitLeft q) := by
      funext i
      exact castLeft_append_prescribed R₁ R₂ x i (splitLe (finSumFinEquiv (Sum.inl i)) q)
    have hrunR : splitRight (runProver ((R₁.append R₂).prescribed x) q) =
        runProver (R₂.prescribed ((R₁.output x (splitLeft q)
          (runProver (R₁.prescribed x) (splitLeft q))).getD (Classical.arbitrary Y)))
          (splitRight q) := by
      funext i
      exact castRight_append_prescribed R₁ R₂ x i (splitLe (finSumFinEquiv (Sum.inr i)) q)
    change (∃ z ∈ L₃, (match R₁.output x (splitLeft q)
        (splitLeft (runProver ((R₁.append R₂).prescribed x) q)) with
      | none => none
      | some y => R₂.output y (splitRight q)
        (splitRight (runProver ((R₁.append R₂).prescribed x) q))) = some z) ↔ x ∈ L₁
    rw [hrunL]
    cases hout₁ : R₁.output x (splitLeft q) (runProver (R₁.prescribed x) (splitLeft q)) with
    | none =>
      constructor
      · rintro ⟨_, _, h⟩; simp at h
      · intro hx
        obtain ⟨y, _, hy⟩ := (hR₁.prescribed_complete x (splitLeft q)).mpr hx
        rw [hout₁] at hy; simp at hy
    | some y =>
      have hrunR' : splitRight (runProver ((R₁.append R₂).prescribed x) q) =
          runProver (R₂.prescribed y) (splitRight q) := by
        rw [hrunR, hout₁]; rfl
      rw [hrunR', hR₂.prescribed_complete y (splitRight q),
        ← hR₁.prescribed_complete x (splitLeft q)]
      constructor
      · intro hy; exact ⟨y, hy, hout₁⟩
      · rintro ⟨y', hy', heq⟩
        rw [hout₁] at heq
        exact Option.some.inj heq ▸ hy'
  · -- Unambiguity of `R₁.append R₂` by cases on `finSumFinEquiv.symm jstar`
    cases hs : finSumFinEquiv.symm jstar with
    | inl j₁ =>
      have hjstar : jstar = finSumFinEquiv (Sum.inl j₁) := finSumFinEquiv.symm_apply_eq.mp hs
      subst hjstar
      let q₁L : ∀ i : {i : Fin R₁.rounds // i.val ≤ j₁.val}, R₁.Query i.val :=
        fun i ↦ castLeft i.val (q₁ ⟨finSumFinEquiv (Sum.inl i.val), by
          change i.val.val ≤ j₁.val; exact i.property⟩)
      let P₁star : ProverStrat R₁.Query R₁.Ans := fun j qP ↦
        castLeft j (Pstar (finSumFinEquiv (Sum.inl j)) fun i ↦
          have hlt : i.val.val < R₁.rounds := lt_of_le_of_lt i.property j.isLt
          have heq : finSumFinEquiv (Sum.inl (⟨i.val.val, hlt⟩ : Fin R₁.rounds)) = i.val := by
            ext; rfl
          cast (congrArg (appendFam R₁.Query R₂.Query) heq)
            ((castLeft ⟨i.val.val, hlt⟩).symm (qP ⟨⟨i.val.val, hlt⟩, i.property⟩)))
      have hdev₁ : FirstDeviatesAt (R₁.prescribed x) P₁star j₁ q₁L := by
        refine ⟨fun heq ↦ hdev.1 ?_, fun j hlt ↦ ?_⟩
        · apply (castLeft j₁).injective
          rw [castLeft_append_prescribed, ← heq]
          simp only [P₁star]
          congr 2; funext ⟨i, hi_le⟩
          have hi : i.val < R₁.rounds := lt_of_le_of_lt hi_le j₁.isLt
          have heq' : finSumFinEquiv (Sum.inl (⟨i.val, hi⟩ : Fin R₁.rounds)) = i := by
            ext; rfl
          simp only [q₁L]
          cases heq'
          simp only [Equiv.symm_apply_apply]
          rfl
        · have hprev := hdev.2 (finSumFinEquiv (Sum.inl j)) hlt
          have hL := congrArg (castLeft j) hprev
          rw [castLeft_append_prescribed] at hL
          rw [← hL]
          simp only [P₁star]
          congr 2; funext ⟨i, hi_le⟩
          have hi : i.val < R₁.rounds := lt_of_le_of_lt hi_le j.isLt
          have heq' : finSumFinEquiv (Sum.inl (⟨i.val, hi⟩ : Fin R₁.rounds)) = i := by
            ext; rfl
          simp only [q₁L]
          cases heq'
          simp only [Equiv.symm_apply_apply]
          rfl
      -- Equivalence splitting remaining coins `> j₁` into remaining `R₁` coins and all `R₂` coins
      let eRem : (∀ i : {i : Fin (R₁.rounds + R₂.rounds) //
              ¬(i.val ≤ (finSumFinEquiv (Sum.inl j₁ : Fin R₁.rounds ⊕ Fin R₂.rounds)).val)},
            appendFam R₁.Query R₂.Query i.val) ≃
          (∀ i : {i : Fin R₁.rounds // ¬(i.val ≤ j₁.val)}, R₁.Query i.val) ×
            (∀ i : Fin R₂.rounds, R₂.Query i) :=
        { toFun := fun q₂ ↦
            (fun i ↦ castLeft i.val (q₂ ⟨finSumFinEquiv (Sum.inl i.val), i.property⟩),
             fun i ↦ castRight i (q₂ ⟨finSumFinEquiv (Sum.inr i), by
               change ¬(R₁.rounds + i.val ≤ j₁.val); omega⟩))
          invFun := fun ⟨r₁, r₂⟩ i ↦
            Sum.casesOn (motive := fun s ↦ ¬((finSumFinEquiv s).val ≤ j₁.val) →
                Sum.elim R₁.Query R₂.Query s) (finSumFinEquiv.symm i.val)
              (fun i₁ hi₁ ↦ r₁ ⟨i₁, hi₁⟩)
              (fun i₂ _ ↦ r₂ i₂)
              (by rw [finSumFinEquiv.apply_symm_apply]; exact i.property)
          left_inv := fun q₂ ↦ by
            funext k
            rcases k with ⟨k, hk⟩
            obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
            cases s with
            | inl i₁ =>
              exact (castLeft i₁).injective (cast_sumCasesOn_imp_inl
                (P := Sum.elim R₁.Query R₂.Query)
                (Prop' := fun s ↦ ¬((finSumFinEquiv s).val ≤ j₁.val)) _ _
                (finSumFinEquiv.symm_apply_apply (Sum.inl i₁)) _)
            | inr i₂ =>
              exact (castRight i₂).injective (cast_sumCasesOn_imp_inr
                (P := Sum.elim R₁.Query R₂.Query)
                (Prop' := fun s ↦ ¬((finSumFinEquiv s).val ≤ j₁.val)) _ _
                (finSumFinEquiv.symm_apply_apply (Sum.inr i₂)) _)
          right_inv := fun ⟨r₁, r₂⟩ ↦ by
            ext i
            · exact cast_sumCasesOn_imp_inl (P := Sum.elim R₁.Query R₂.Query)
                (Prop' := fun s ↦ ¬((finSumFinEquiv s).val ≤ j₁.val)) _ _
                (finSumFinEquiv.symm_apply_apply (Sum.inl i.val)) _
            · exact cast_sumCasesOn_imp_inr (P := Sum.elim R₁.Query R₂.Query)
                (Prop' := fun s ↦ ¬((finSumFinEquiv s).val ≤ j₁.val)) _ _
                (finSumFinEquiv.symm_apply_apply (Sum.inr i)) _ }
      let μRem := prodPMF (fun i : {i : Fin (R₁.rounds + R₂.rounds) //
          ¬(i.val ≤ (finSumFinEquiv (Sum.inl j₁ : Fin R₁.rounds ⊕ Fin R₂.rounds)).val)} ↦
        appendSampler R₁.sampler R₂.sampler i.val)
      let μ₁ := prodPMF (fun i : {i : Fin R₁.rounds // ¬(i.val ≤ j₁.val)} ↦ R₁.sampler i.val)
      let μ₂ := prodPMF R₂.sampler
      have hμ_eq : ∀ q₂, μRem q₂ = μ₁ (eRem q₂).1 * μ₂ (eRem q₂).2 := by
        intro q₂
        simp only [μRem, μ₁, μ₂, prodPMF_apply]
        let eIdx : {i : Fin (R₁.rounds + R₂.rounds) //
              ¬(i.val ≤ (finSumFinEquiv (Sum.inl j₁ : Fin R₁.rounds ⊕ Fin R₂.rounds)).val)} ≃
            {i : Fin R₁.rounds // ¬(i.val ≤ j₁.val)} ⊕ Fin R₂.rounds :=
          { toFun := fun i ↦ if h : i.val.val < R₁.rounds then
                Sum.inl ⟨⟨i.val.val, h⟩, i.property⟩
              else
                Sum.inr ⟨i.val.val - R₁.rounds, by have := i.val.isLt; omega⟩
            invFun := fun s ↦ match s with
              | Sum.inl i₁ => ⟨finSumFinEquiv (Sum.inl i₁.val), i₁.property⟩
              | Sum.inr i₂ => ⟨finSumFinEquiv (Sum.inr i₂), by
                  change ¬(R₁.rounds + i₂.val ≤ j₁.val); omega⟩
            left_inv := fun i ↦ by
              dsimp only
              split_ifs with h
              · ext; rfl
              · ext; change R₁.rounds + (i.val.val - R₁.rounds) = i.val.val; omega
            right_inv := fun s ↦ by
              cases s with
              | inl i₁ =>
                simp
              | inr i₂ =>
                have h : ¬((finSumFinEquiv (Sum.inr i₂ : Fin R₁.rounds ⊕ Fin R₂.rounds)).val <
                    R₁.rounds) := by
                  change ¬(R₁.rounds + i₂.val < R₁.rounds); omega
                simp only [h, ↓reduceDIte]
                congr 1; ext; change R₁.rounds + i₂.val - R₁.rounds = i₂.val; omega }
        rw [← eIdx.symm.prod_comp, Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact appendSampler_inl R₁.sampler R₂.sampler i.val _
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact appendSampler_inr R₁.sampler R₂.sampler i _
      rw [PMF.toOuterMeasure_apply_toReal, ← eRem.symm.sum_comp, Fintype.sum_prod_type]
      have hsum_r₁ :
          ∀ r₁ : ∀ i : {i : Fin R₁.rounds // ¬(i.val ≤ j₁.val)}, R₁.Query i.val,
            (∑ r₂ : ∀ i : Fin R₂.rounds, R₂.Query i,
              if eRem.symm (r₁, r₂) ∈ {q₂ | ∃ z ∈ L₃,
                  (R₁.append R₂).output x (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁ q₂)
                    (runProver Pstar (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁ q₂)) = some z}
              then (μRem (eRem.symm (r₁, r₂))).toReal else 0) ≤
            (if ∃ y ∈ L₂, R₁.output x (combineCoins j₁ q₁L r₁)
                (runProver P₁star (combineCoins j₁ q₁L r₁)) = some y
              then (μ₁ r₁).toReal else (μ₁ r₁).toReal * ε₂) := by
        intro r₁
        have hL_run : ∀ r₂,
            splitLeft (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁ (eRem.symm (r₁, r₂))) =
              combineCoins j₁ q₁L r₁ ∧
            splitLeft (runProver Pstar
                (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁ (eRem.symm (r₁, r₂)))) =
              runProver P₁star (combineCoins j₁ q₁L r₁) := by
          intro r₂
          have hqL : splitLeft (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁
              (eRem.symm (r₁, r₂))) = combineCoins j₁ q₁L r₁ := by
            funext i
            by_cases hle : i.val ≤ j₁.val
            · simp [splitLeft, combineCoins, hle, q₁L]
            · have hle' : ¬((finSumFinEquiv (Sum.inl i : Fin R₁.rounds ⊕ Fin R₂.rounds)).val ≤
                  (finSumFinEquiv (Sum.inl j₁ : Fin R₁.rounds ⊕ Fin R₂.rounds)).val) := hle
              simp only [splitLeft, combineCoins, hle, hle', ↓reduceDIte, eRem]
              exact cast_sumCasesOn_imp_inl (P := Sum.elim R₁.Query R₂.Query)
                (Prop' := fun s ↦ ¬((finSumFinEquiv s).val ≤ j₁.val)) _ _
                (finSumFinEquiv.symm_apply_apply (Sum.inl i)) _
          refine ⟨hqL, ?_⟩
          funext i
          simp only [splitLeft, runProver, P₁star]
          congr 2; funext ⟨k, hk_le⟩
          have hk : k.val < R₁.rounds := lt_of_le_of_lt hk_le i.isLt
          have heq' : finSumFinEquiv (Sum.inl (⟨k.val, hk⟩ : Fin R₁.rounds)) = k := by
            ext; rfl
          have hval := congrFun hqL ⟨k.val, hk⟩
          simp only [splitLe, splitLeft] at hval ⊢
          rw [← hval, Equiv.symm_apply_apply]
          cases heq'
          rfl
        by_cases hhit : ∃ y ∈ L₂, R₁.output x (combineCoins j₁ q₁L r₁)
            (runProver P₁star (combineCoins j₁ q₁L r₁)) = some y
        · simp only [hhit, ↓reduceIte]
          calc ∑ r₂ : ∀ i : Fin R₂.rounds, R₂.Query i,
                (if eRem.symm (r₁, r₂) ∈ _ then (μRem (eRem.symm (r₁, r₂))).toReal else 0)
              ≤ ∑ r₂ : ∀ i : Fin R₂.rounds, R₂.Query i, (μ₁ r₁).toReal * (μ₂ r₂).toReal := by
                refine Finset.sum_le_sum fun r₂ _ ↦ ?_
                rw [hμ_eq, Equiv.apply_symm_apply, ENNReal.toReal_mul]
                split_ifs
                · exact le_rfl
                · positivity
            _ = (μ₁ r₁).toReal * ∑ r₂, (μ₂ r₂).toReal := (Finset.mul_sum _ _ _).symm
            _ = (μ₁ r₁).toReal := by
                have h1 : ∑ r₂, (μ₂ r₂).toReal = (μ₂.toOuterMeasure Set.univ).toReal := by
                  rw [PMF.toOuterMeasure_apply_toReal]
                  simp
                rw [h1, pmf_toOuterMeasure_univ, ENNReal.toReal_one, mul_one]
        · simp only [hhit, ↓reduceIte]
          cases hout₁ : R₁.output x (combineCoins j₁ q₁L r₁)
              (runProver P₁star (combineCoins j₁ q₁L r₁)) with
          | none =>
            have hzero : ∀ r₂,
                ¬(eRem.symm (r₁, r₂) ∈ {q₂ | ∃ z ∈ L₃,
                    (R₁.append R₂).output x (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁ q₂)
                      (runProver Pstar (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁ q₂)) =
                        some z}) := by
              intro r₂ ⟨z, _, hz⟩
              change (match R₁.output x (splitLeft _) (splitLeft _) with
                | none => none | some y => _) = some z at hz
              rw [(hL_run r₂).1, (hL_run r₂).2, hout₁] at hz
              simp at hz
            simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
            exact mul_nonneg ENNReal.toReal_nonneg hε₂
          | some y =>
            have hy_not : y ∉ L₂ := fun hy ↦ hhit ⟨y, hy, hout₁⟩
            let P₂star : ProverStrat R₂.Query R₂.Ans := fun j₂ q₂P ↦
              castRight j₂ (Pstar (finSumFinEquiv (Sum.inr j₂)) fun k ↦
                Sum.casesOn (motive := fun s ↦ (finSumFinEquiv s).val ≤ R₁.rounds + j₂.val →
                    Sum.elim R₁.Query R₂.Query s) (finSumFinEquiv.symm k.val)
                  (fun i₁ _ ↦ combineCoins j₁ q₁L r₁ i₁)
                  (fun i₂ hi₂ ↦ q₂P ⟨i₂, by change R₁.rounds + i₂.val ≤
                    R₁.rounds + j₂.val at hi₂; omega⟩)
                  (by rw [finSumFinEquiv.apply_symm_apply]; exact k.property))
            have hR_run : ∀ r₂,
                splitRight (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁ (eRem.symm (r₁, r₂))) =
                  r₂ ∧
                splitRight (runProver Pstar
                    (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁ (eRem.symm (r₁, r₂)))) =
                  runProver P₂star r₂ := by
              intro r₂
              have hqR : splitRight (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁
                  (eRem.symm (r₁, r₂))) = r₂ := by
                funext i
                have hnot : ¬((finSumFinEquiv (Sum.inr i : Fin R₁.rounds ⊕ Fin R₂.rounds)).val ≤
                    (finSumFinEquiv (Sum.inl j₁ : Fin R₁.rounds ⊕ Fin R₂.rounds)).val) := by
                  change ¬(R₁.rounds + i.val ≤ j₁.val); omega
                simp only [splitRight, combineCoins, hnot, ↓reduceDIte, eRem]
                exact cast_sumCasesOn_imp_inr (P := Sum.elim R₁.Query R₂.Query)
                  (Prop' := fun s ↦ ¬((finSumFinEquiv s).val ≤ j₁.val)) _ _
                  (finSumFinEquiv.symm_apply_apply (Sum.inr i)) _
              refine ⟨hqR, ?_⟩
              funext j₂
              simp only [splitRight, runProver, P₂star]
              congr 2; funext ⟨k, hk⟩
              obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
              symm
              cases s with
              | inl i₁ =>
                have hval := congrFun (hL_run r₂).1 i₁
                simp only [splitLeft] at hval
                exact (castLeft i₁).injective ((cast_sumCasesOn_imp_inl
                  (P := Sum.elim R₁.Query R₂.Query)
                  (Prop' := fun s ↦ (finSumFinEquiv s).val ≤ R₁.rounds + j₂.val) _ _
                  (finSumFinEquiv.symm_apply_apply (Sum.inl i₁)) _).trans hval.symm)
              | inr i₂ =>
                have hval := congrFun hqR i₂
                simp only [splitRight] at hval
                exact (castRight i₂).injective ((cast_sumCasesOn_imp_inr
                  (P := Sum.elim R₁.Query R₂.Query)
                  (Prop' := fun s ↦ (finSumFinEquiv s).val ≤ R₁.rounds + j₂.val) _ _
                  (finSumFinEquiv.symm_apply_apply (Sum.inr i₂)) _).trans hval.symm)
            have hsound₂ := unambiguousReduction_sound hR₂ hε₂ hy_not P₂star
            rw [PMF.toOuterMeasure_apply_toReal] at hsound₂
            calc ∑ r₂ : ∀ i : Fin R₂.rounds, R₂.Query i,
                  (if eRem.symm (r₁, r₂) ∈ _ then (μRem (eRem.symm (r₁, r₂))).toReal else 0)
                = (μ₁ r₁).toReal * ∑ r₂ : ∀ i : Fin R₂.rounds, R₂.Query i,
                    if ∃ z ∈ L₃, R₂.output y r₂ (runProver P₂star r₂) = some z
                    then (μ₂ r₂).toReal else 0 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
                  rw [hμ_eq, Equiv.apply_symm_apply, ENNReal.toReal_mul]
                  have hev : (eRem.symm (r₁, r₂) ∈ {q₂ | ∃ z ∈ L₃,
                        (R₁.append R₂).output x (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁ q₂)
                          (runProver Pstar
                            (combineCoins (finSumFinEquiv (Sum.inl j₁)) q₁ q₂)) = some z}) ↔
                      ∃ z ∈ L₃, R₂.output y r₂ (runProver P₂star r₂) = some z := by
                    change (∃ z ∈ L₃, (match R₁.output x (splitLeft _) (splitLeft _) with
                      | none => none | some y' => R₂.output y' (splitRight _) (splitRight _)) =
                        some z) ↔ _
                    rw [(hL_run r₂).1, (hL_run r₂).2, hout₁, (hR_run r₂).1, (hR_run r₂).2]
                  rw [mul_ite, mul_zero]
                  exact if_congr hev rfl rfl
              _ ≤ (μ₁ r₁).toReal * ε₂ :=
                  mul_le_mul_of_nonneg_left hsound₂ ENNReal.toReal_nonneg
      have hunamb₁ := hR₁.unambiguous x j₁ q₁L P₁star hdev₁
      rw [PMF.toOuterMeasure_apply_toReal] at hunamb₁
      calc ∑ r₁, ∑ r₂,
              (if eRem.symm (r₁, r₂) ∈ _ then (μRem (eRem.symm (r₁, r₂))).toReal else 0)
          ≤ ∑ r₁, (if ∃ y ∈ L₂, R₁.output x (combineCoins j₁ q₁L r₁)
                (runProver P₁star (combineCoins j₁ q₁L r₁)) = some y
              then (μ₁ r₁).toReal else (μ₁ r₁).toReal * ε₂) :=
            Finset.sum_le_sum fun r₁ _ ↦ hsum_r₁ r₁
        _ ≤ ∑ r₁, ((if ∃ y ∈ L₂, R₁.output x (combineCoins j₁ q₁L r₁)
                (runProver P₁star (combineCoins j₁ q₁L r₁)) = some y
              then (μ₁ r₁).toReal else 0) + (μ₁ r₁).toReal * ε₂) := by
            refine Finset.sum_le_sum fun r₁ _ ↦ ?_
            split_ifs
            · exact le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg hε₂)
            · simp
        _ = (∑ r₁, if ∃ y ∈ L₂, R₁.output x (combineCoins j₁ q₁L r₁)
                (runProver P₁star (combineCoins j₁ q₁L r₁)) = some y
              then (μ₁ r₁).toReal else 0) + (∑ r₁, (μ₁ r₁).toReal) * ε₂ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ ε₁ + 1 * ε₂ := by
            have hsum1 : ∑ r₁, (μ₁ r₁).toReal = 1 := by
              have h1 : ∑ r₁, (μ₁ r₁).toReal = (μ₁.toOuterMeasure Set.univ).toReal := by
                rw [PMF.toOuterMeasure_apply_toReal]
                simp
              rw [h1, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
            rw [hsum1]
            exact add_le_add hunamb₁ le_rfl
        _ = ε₁ + ε₂ := by ring
    | inr j₂ =>
      have hjstar : jstar = finSumFinEquiv (Sum.inr j₂) := finSumFinEquiv.symm_apply_eq.mp hs
      subst hjstar
      let q₁Full : ∀ i : Fin R₁.rounds, R₁.Query i :=
        fun i ↦ castLeft i (q₁ ⟨finSumFinEquiv (Sum.inl i), by
          change i.val ≤ R₁.rounds + j₂.val; omega⟩)
      let a₁Honest := runProver (R₁.prescribed x) q₁Full
      have hL_match : ∀ q₂,
          splitLeft (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂) = q₁Full ∧
          splitLeft (runProver Pstar (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂)) =
            a₁Honest := by
        intro q₂
        have hqL : splitLeft (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂) = q₁Full := by
          funext i
          have hle : i.val ≤ R₁.rounds + j₂.val := by omega
          simp [splitLeft, combineCoins, hle, q₁Full]
        refine ⟨hqL, ?_⟩
        funext i
        have hlt : (finSumFinEquiv (Sum.inl i : Fin R₁.rounds ⊕ Fin R₂.rounds)).val <
            (finSumFinEquiv (Sum.inr j₂ : Fin R₁.rounds ⊕ Fin R₂.rounds)).val := by
          change i.val < R₁.rounds + j₂.val; omega
        have hprev := hdev.2 (finSumFinEquiv (Sum.inl i)) hlt
        simp only [splitLeft, runProver, a₁Honest]
        have hsp : splitLe (finSumFinEquiv (Sum.inl i))
              (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂) =
            fun k : {k : Fin (R₁.rounds + R₂.rounds) //
                k.val ≤ (finSumFinEquiv (Sum.inl i : Fin R₁.rounds ⊕ Fin R₂.rounds)).val} ↦
              q₁ ⟨k.val, le_trans k.property (Nat.le_of_lt hlt)⟩ := by
          funext ⟨k, hk⟩
          have hle : k.val ≤ R₁.rounds + j₂.val := by
            have := le_trans hk (Nat.le_of_lt hlt)
            simpa using this
          simp [splitLe, combineCoins, hle]
        rw [hsp, hprev, castLeft_append_prescribed]
        rfl
      cases hout₁ : R₁.output x q₁Full a₁Honest with
      | none =>
        have hempty : {q₂ : ∀ i : {i : Fin (R₁.rounds + R₂.rounds) //
                ¬(i.val ≤ (finSumFinEquiv (Sum.inr j₂)).val)},
              appendFam R₁.Query R₂.Query i.val |
            ∃ z ∈ L₃, (match R₁.output x
                (splitLeft (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂))
                (splitLeft (runProver Pstar
                  (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂))) with
              | none => none
              | some y => R₂.output y
                (splitRight (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂))
                (splitRight (runProver Pstar
                  (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂)))) = some z} = ∅ := by
          ext q₂
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨z, _, hz⟩
          rw [(hL_match q₂).1, (hL_match q₂).2, hout₁] at hz
          simp at hz
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        exact add_nonneg hε₁ hε₂
      | some y =>
        let q₂Pre : ∀ i : {i : Fin R₂.rounds // i.val ≤ j₂.val}, R₂.Query i.val :=
          fun i ↦ castRight i.val (q₁ ⟨finSumFinEquiv (Sum.inr i.val), by
            change R₁.rounds + i.val.val ≤ R₁.rounds + j₂.val; have := i.property; omega⟩)
        let P₂star : ProverStrat R₂.Query R₂.Ans := fun j qP ↦
          castRight j (Pstar (finSumFinEquiv (Sum.inr j)) fun k ↦
            Sum.casesOn (motive := fun s ↦ (finSumFinEquiv s).val ≤ R₁.rounds + j.val →
                Sum.elim R₁.Query R₂.Query s) (finSumFinEquiv.symm k.val)
              (fun i₁ _ ↦ q₁Full i₁)
              (fun i₂ hi₂ ↦ qP ⟨i₂, by change R₁.rounds + i₂.val ≤ R₁.rounds + j.val at hi₂; omega⟩)
              (by rw [finSumFinEquiv.apply_symm_apply]; exact k.property))
        have hdev₂ : FirstDeviatesAt (R₂.prescribed y) P₂star j₂ q₂Pre := by
          refine ⟨fun heq ↦ hdev.1 ?_, fun j hlt ↦ ?_⟩
          · apply (castRight j₂).injective
            rw [castRight_append_prescribed]
            have hy_eq : (R₁.output x q₁Full a₁Honest).getD (Classical.arbitrary Y) = y := by
              rw [hout₁]; rfl
            change castRight j₂ (Pstar (finSumFinEquiv (Sum.inr j₂)) q₁) =
              R₂.prescribed ((R₁.output x q₁Full a₁Honest).getD (Classical.arbitrary Y)) j₂ q₂Pre
            rw [hy_eq, ← heq]
            simp only [P₂star]
            congr 2; funext ⟨k, hk⟩
            obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
            symm
            cases s with
            | inl i₁ =>
              exact (castLeft i₁).injective (cast_sumCasesOn_imp_inl
                (P := Sum.elim R₁.Query R₂.Query)
                (Prop' := fun s ↦ (finSumFinEquiv s).val ≤ R₁.rounds + j₂.val) _ _
                (finSumFinEquiv.symm_apply_apply (Sum.inl i₁)) _)
            | inr i₂ =>
              exact (castRight i₂).injective (cast_sumCasesOn_imp_inr
                (P := Sum.elim R₁.Query R₂.Query)
                (Prop' := fun s ↦ (finSumFinEquiv s).val ≤ R₁.rounds + j₂.val) _ _
                (finSumFinEquiv.symm_apply_apply (Sum.inr i₂)) _)
          · have hlt' : (finSumFinEquiv (Sum.inr j : Fin R₁.rounds ⊕ Fin R₂.rounds)).val <
                (finSumFinEquiv (Sum.inr j₂ : Fin R₁.rounds ⊕ Fin R₂.rounds)).val := by
              change R₁.rounds + j.val < R₁.rounds + j₂.val; omega
            have hprev := hdev.2 (finSumFinEquiv (Sum.inr j)) hlt'
            have hR := congrArg (castRight j) hprev
            rw [castRight_append_prescribed] at hR
            have hy_eq : (R₁.output x q₁Full a₁Honest).getD (Classical.arbitrary Y) = y := by
              rw [hout₁]; rfl
            change castRight j (Pstar (finSumFinEquiv (Sum.inr j)) _) =
              R₂.prescribed ((R₁.output x q₁Full a₁Honest).getD (Classical.arbitrary Y)) j _ at hR
            rw [hy_eq] at hR
            rw [← hR]
            simp only [P₂star]
            congr 2; funext ⟨k, hk⟩
            obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
            cases s with
            | inl i₁ =>
              exact (castLeft i₁).injective (cast_sumCasesOn_imp_inl
                (P := Sum.elim R₁.Query R₂.Query)
                (Prop' := fun s ↦ (finSumFinEquiv s).val ≤ R₁.rounds + j.val) _ _
                (finSumFinEquiv.symm_apply_apply (Sum.inl i₁)) _)
            | inr i₂ =>
              exact (castRight i₂).injective (cast_sumCasesOn_imp_inr
                (P := Sum.elim R₁.Query R₂.Query)
                (Prop' := fun s ↦ (finSumFinEquiv s).val ≤ R₁.rounds + j.val) _ _
                (finSumFinEquiv.symm_apply_apply (Sum.inr i₂)) _)
        let eRem₂ : (∀ i : {i : Fin (R₁.rounds + R₂.rounds) //
                ¬(i.val ≤ (finSumFinEquiv (Sum.inr j₂)).val)},
              appendFam R₁.Query R₂.Query i.val) ≃
            (∀ i : {i : Fin R₂.rounds // ¬(i.val ≤ j₂.val)}, R₂.Query i.val) :=
          { toFun := fun q₂ i ↦ castRight i.val (q₂ ⟨finSumFinEquiv (Sum.inr i.val), by
              change ¬(R₁.rounds + i.val.val ≤ R₁.rounds + j₂.val); have := i.property; omega⟩)
            invFun := fun r₂ i ↦
              Sum.casesOn (motive := fun s ↦ ¬((finSumFinEquiv s).val ≤ R₁.rounds + j₂.val) →
                  Sum.elim R₁.Query R₂.Query s) (finSumFinEquiv.symm i.val)
                (fun i₁ hi₁ ↦ False.elim (hi₁ (by change i₁.val ≤ R₁.rounds + j₂.val; omega)))
                (fun i₂ hi₂ ↦ r₂ ⟨i₂, by change ¬(R₁.rounds + i₂.val ≤
                  R₁.rounds + j₂.val) at hi₂; omega⟩)
                (by rw [finSumFinEquiv.apply_symm_apply]; exact i.property)
            left_inv := fun q₂ ↦ by
              funext ⟨k, hk⟩
              obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
              cases s with
              | inl i₁ =>
                exfalso; apply hk; change i₁.val ≤ R₁.rounds + j₂.val; omega
              | inr i₂ =>
                exact (castRight i₂).injective (cast_sumCasesOn_imp_inr
                  (P := Sum.elim R₁.Query R₂.Query)
                  (Prop' := fun s ↦ ¬((finSumFinEquiv s).val ≤ R₁.rounds + j₂.val)) _ _
                  (finSumFinEquiv.symm_apply_apply (Sum.inr i₂)) _)
            right_inv := fun r₂ ↦ by
              funext i
              exact cast_sumCasesOn_imp_inr (P := Sum.elim R₁.Query R₂.Query)
                (Prop' := fun s ↦ ¬((finSumFinEquiv s).val ≤ R₁.rounds + j₂.val)) _ _
                (finSumFinEquiv.symm_apply_apply (Sum.inr i.val)) _ }
        have hunamb₂ := hR₂.unambiguous y j₂ q₂Pre P₂star hdev₂
        refine le_trans ?_ (hunamb₂.trans (le_add_of_nonneg_left hε₁))
        rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal, ← eRem₂.sum_comp]
        refine le_of_eq (Finset.sum_congr rfl fun q₂ _ ↦ ?_)
        have hqR : splitRight (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂) =
            combineCoins j₂ q₂Pre (eRem₂ q₂) := by
          funext i
          by_cases hle : i.val ≤ j₂.val
          · have hle' : R₁.rounds + i.val ≤ R₁.rounds + j₂.val := by omega
            simp [splitRight, combineCoins, hle, hle', q₂Pre]
          · have hle' : ¬(R₁.rounds + i.val ≤ R₁.rounds + j₂.val) := by omega
            simp [splitRight, combineCoins, hle, hle', eRem₂]; rfl
        have haR : splitRight (runProver Pstar (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂)) =
            runProver P₂star (combineCoins j₂ q₂Pre (eRem₂ q₂)) := by
          funext j
          simp only [splitRight, runProver, P₂star]
          congr 2; funext ⟨k, hk⟩
          obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
          symm
          cases s with
          | inl i₁ =>
            have hval := congrFun (hL_match q₂).1 i₁
            simp only [splitLeft] at hval
            exact (castLeft i₁).injective ((cast_sumCasesOn_imp_inl
              (P := Sum.elim R₁.Query R₂.Query)
              (Prop' := fun s ↦ (finSumFinEquiv s).val ≤ R₁.rounds + j.val) _ _
              (finSumFinEquiv.symm_apply_apply (Sum.inl i₁)) _).trans hval.symm)
          | inr i₂ =>
            have hval := congrFun hqR i₂
            simp only [splitRight] at hval
            exact (castRight i₂).injective ((cast_sumCasesOn_imp_inr
              (P := Sum.elim R₁.Query R₂.Query)
              (Prop' := fun s ↦ (finSumFinEquiv s).val ≤ R₁.rounds + j.val) _ _
              (finSumFinEquiv.symm_apply_apply (Sum.inr i₂)) _).trans hval.symm)
        have hprob : prodPMF (fun i : {i : Fin (R₁.rounds + R₂.rounds) //
                ¬(i.val ≤ (finSumFinEquiv (Sum.inr j₂)).val)} ↦
              appendSampler R₁.sampler R₂.sampler i.val) q₂ =
            prodPMF (fun i : {i : Fin R₂.rounds // ¬(i.val ≤ j₂.val)} ↦ R₂.sampler i.val)
              (eRem₂ q₂) := by
          simp only [prodPMF_apply]
          let eIdx : {i : Fin (R₁.rounds + R₂.rounds) //
                ¬(i.val ≤ (finSumFinEquiv (Sum.inr j₂)).val)} ≃
              {i : Fin R₂.rounds // ¬(i.val ≤ j₂.val)} :=
            { toFun := fun i ↦ ⟨⟨i.val.val - R₁.rounds, by
                  have := i.val.isLt; have h2 := i.property
                  change ¬(i.val.val ≤ R₁.rounds + j₂.val) at h2; omega⟩, by
                have h2 := i.property; change ¬(i.val.val ≤ R₁.rounds + j₂.val) at h2
                change ¬(i.val.val - R₁.rounds ≤ j₂.val); omega⟩
              invFun := fun i ↦ ⟨finSumFinEquiv (Sum.inr i.val), by
                change ¬(R₁.rounds + i.val.val ≤ R₁.rounds + j₂.val); have := i.property; omega⟩
              left_inv := fun i ↦ by
                ext; change R₁.rounds + (i.val.val - R₁.rounds) = i.val.val
                have h2 := i.property; change ¬(i.val.val ≤ R₁.rounds + j₂.val) at h2; omega
              right_inv := fun i ↦ by
                ext; change R₁.rounds + i.val.val - R₁.rounds = i.val.val; omega }
          rw [← eIdx.symm.prod_comp]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact appendSampler_inr R₁.sampler R₂.sampler i.val _
        rw [hprob]
        have hev : (q₂ ∈ {q₂ | ∃ z ∈ L₃, (R₁.append R₂).output x
              (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂)
              (runProver Pstar (combineCoins (finSumFinEquiv (Sum.inr j₂)) q₁ q₂)) = some z}) ↔
            (eRem₂ q₂ ∈ {q₂ | ∃ z ∈ L₃, R₂.output y (combineCoins j₂ q₂Pre q₂)
              (runProver P₂star (combineCoins j₂ q₂Pre q₂)) = some z}) := by
          simp only [PublicCoinReduction.append, Set.mem_ofPred_eq,
            (hL_match q₂).1, (hL_match q₂).2, hout₁, hqR, haR]
        exact if_congr hev rfl rfl

/-- Sequential composition of an `ε₁`-unambiguous reduction with an `ε₂`-UIP yields an
`(ε₁ + ε₂)`-UIP. -/
theorem PublicCoinReduction.appendProtocol_isUIP {X Y : Type*} [Nonempty Y]
    {R : PublicCoinReduction X Y} {π : PublicCoinProtocol Y}
    {L₁ : Set X} {L₂ : Set Y} {ε₁ ε₂ : ℝ}
    (hR : IsUnambiguousReduction R L₁ L₂ ε₁) (hπ : IsUIP π L₂ ε₂)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    IsUIP (R.appendProtocol π) L₁ (ε₁ + ε₂) := by
  have hred := R.append_isUnambiguous hR
    ((isUnambiguousReduction_toReduction_iff π L₂ ε₂).mpr hπ) hε₁ hε₂
  refine ⟨fun x q ↦ ?_, fun x jstar q₁ Pstar hdev ↦ ?_⟩
  · have h1 := hred.prescribed_complete x q
    simp only [Set.mem_univ, true_and] at h1
    simpa only [PublicCoinReduction.appendProtocol, Option.isSome_iff_exists] using h1
  · have h1 := hred.unambiguous x jstar q₁ Pstar hdev
    simp only [Set.mem_univ, true_and] at h1
    have hset : {q₂ | (R.appendProtocol π).verdict x (combineCoins jstar q₁ q₂)
          (runProver Pstar (combineCoins jstar q₁ q₂)) = true} =
        {q₂ | ∃ y, (R.append π.toReduction).output x (combineCoins jstar q₁ q₂)
          (runProver Pstar (combineCoins jstar q₁ q₂)) = some y} := by
      ext q₂
      simp only [PublicCoinReduction.appendProtocol, Option.isSome_iff_exists]
    rw [hset]
    exact h1

/-- Iterated sequential composition of a chain of `ρ` public-coin reductions
`R 0, R 1, ..., R (ρ - 1)`. -/
noncomputable def PublicCoinReduction.chain :
    ∀ {ρ : ℕ} (X : Fin (ρ + 1) → Type) [∀ i, Nonempty (X i)],
      (∀ i : Fin ρ, PublicCoinReduction (X i.castSucc) (X i.succ)) →
      PublicCoinReduction (X 0) (X (Fin.last ρ))
  | 0, X, _, _ => PublicCoinReduction.id (X 0)
  | ρ + 1, X, inst, R =>
    have : Nonempty (X (Fin.succ 0)) := inst (Fin.succ 0)
    have : ∀ i : Fin (ρ + 1), Nonempty (X i.succ) := fun i ↦ inst i.succ
    (R 0).append (PublicCoinReduction.chain (fun i ↦ X i.succ) (fun i ↦ R i.succ))

/-- Unambiguity error of a chain of `ρ` unambiguous reductions is at most `∑ i, ε i`. -/
theorem PublicCoinReduction.chain_isUnambiguous :
    ∀ {ρ : ℕ} (X : Fin (ρ + 1) → Type) [∀ i, Nonempty (X i)]
      (R : ∀ i : Fin ρ, PublicCoinReduction (X i.castSucc) (X i.succ))
      (L : ∀ i : Fin (ρ + 1), Set (X i)) (ε : Fin ρ → ℝ),
      (∀ i, IsUnambiguousReduction (R i) (L i.castSucc) (L i.succ) (ε i)) →
      (∀ i, 0 ≤ ε i) →
      IsUnambiguousReduction (PublicCoinReduction.chain X R) (L 0) (L (Fin.last ρ))
        (∑ i : Fin ρ, ε i)
  | 0, X, _, _, L, _, _, _ => by
    simpa [PublicCoinReduction.chain] using PublicCoinReduction.id_isUnambiguous (L 0)
  | ρ + 1, X, inst, R, L, ε, hR, hε => by
    have : Nonempty (X (Fin.succ 0)) := inst (Fin.succ 0)
    have : ∀ i : Fin (ρ + 1), Nonempty (X i.succ) := fun i ↦ inst i.succ
    rw [Fin.sum_univ_succ]
    exact (R 0).append_isUnambiguous (hR 0)
      (PublicCoinReduction.chain_isUnambiguous (fun i ↦ X i.succ) (fun i ↦ R i.succ)
        (fun i ↦ L i.succ) (fun i ↦ ε i.succ) (fun i ↦ hR i.succ) (fun i ↦ hε i.succ))
      (hε 0) (Finset.sum_nonneg fun i _ ↦ hε i.succ)

end UIPDefs

end Cslib.Interactive
