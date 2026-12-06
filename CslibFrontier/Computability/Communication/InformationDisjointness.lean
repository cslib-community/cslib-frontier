/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Information
public import CslibFrontier.Probability.Hellinger
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.JensenShannon
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information complexity lower bound for disjointness (Bar-Yossef–Jayram–Kumar–Sivakumar)

This file proves the exact **Bar-Yossef–Jayram–Kumar–Sivakumar (2004)** information-complexity
lower bound for `n`-bit set disjointness `Cslib.Communication.disjointness`
[BarYossefJayramKumarSivakumar2004], bridging
`CslibFrontier.Computability.Communication.Information`, `CslibFrontier.Probability.Hellinger`,
and `CslibFrontier.Probability.JensenShannon`:

1. **Hellinger Cut-and-Paste (`Protocol.bhattacharyya_leafLaw_cutAndPaste`,
   `Protocol.hellingerSq_leafLaw_cutAndPaste`, `Protocol.hellingerSq_leafLaw_le_two_mul_add`):**
   For every deterministic protocol `p` and product input distributions `α₀, α₁ : PMF X`,
   `β₀, β₁ : PMF Y`, the leaf-transcript laws satisfy
   `h²(p.leafLaw α₀ β₀, p.leafLaw α₁ β₁) = h²(p.leafLaw α₀ β₁, p.leafLaw α₁ β₀)`
   [BarYossefJayramKumarSivakumar2004, Lemma 6.3] and the diagonal-to-axis bound
   `h²(α₀β₀, α₁β₁) ≤ 2 (h²(α₀β₀, α₀β₁) + h²(α₀β₀, α₁β₀))`
   [BarYossefJayramKumarSivakumar2004, Lemma 6.4], combined with the error-to-Hellinger bound
   [BarYossefJayramKumarSivakumar2004, Lemma 6.5] and
   `Cslib.Probability.PMF.hellingerSq_le_jensenShannon`
   [BarYossefJayramKumarSivakumar2004, Lemma 6.2].
2. **Collapsing distribution & direct sum (`collapsingBitDist`, `collapsingSlice`,
   `collapsingInputDist`, `PublicCoin.condExternalInfoCost`):** Conditioning a deterministic
   protocol's internal information cost on a mixture index `Z` cannot increase it
   (`Protocol.sum_mul_internalInfoCost_le_bind`), and for independent coordinates mutual information
   is super-additive
   [BarYossefJayramKumarSivakumar2004, Section 5, Theorem 5.6, and Corollary 5.7].
3. **Exact linear lower bounds (`and2_condExternalInfoCost_ge`,
   `disjointness_condExternalInfoCost_ge`, `disjointness_infoComplexity_ge`,
   `disjointness_ecomplexityFun_ge`):** For every `n : ℕ` and every `ε ≤ 1 / 2`
   [BarYossefJayramKumarSivakumar2004, Theorem 5.6, Corollary 5.7, and Theorem 6.6]:
   - Every public-coin protocol solving `disjointness` on `BitString n` with error `≤ ε` has
     conditional external information cost at least `n * (√(1 - ε) - √ε)² / 4`.
   - The canonical `PublicCoin.infoComplexity` under `collapsingInputDist n` and the public-coin
     communication complexity `PublicCoin.ecomplexityFun ε (disjointness (ι := Fin n))` are both at
     least `n * (√(1 - ε) - √ε)² / 4` (with zero additive constant, for all `n : ℕ`).

## Scope

* This module proves the exact `BJKS` lower bound for worst-case bounded-error public-coin
  protocols (`PublicCoin.Solves`, `PublicCoin.infoComplexity`, `PublicCoin.ecomplexityFun`),
  matching the definitions in `CslibFrontier.Computability.Communication.Information` and
  `CslibFrontier.Computability.Communication.Randomized`.
* At `ε = 1 / 3`, `(√(2 / 3) - √(1 / 3))² / 4 = (3 - 2√2) / 12 ≈ 0.0143`, improving the
  corruption bound of `CslibFrontier.Computability.Communication.Disjointness`
  (`n ≤ 2 ^ 16 R + 2 ^ 12`) to an exact zero-additive-constant linear lower bound on both
  information complexity and communication complexity for all `n : ℕ`.
* Tight asymptotic constants for distributional error (`(1 / ln 2) · ...` via internal information
  on `(2/3, 1/3)` mixtures, as in Braverman–Garg–Pankratov–Weinstein 2013) are outside the scope
  of this file.

## Main definitions

* `Cslib.Communication.Protocol.leafLaw`: leaf-transcript distribution under independent inputs.
* `Cslib.Communication.collapsingBitDist`, `Cslib.Communication.collapsingSlice`,
  `Cslib.Communication.collapsingInputDist`: the `BJKS` collapsing distribution `D₁` and `D₁^⊗n`.
* `Cslib.Communication.PublicCoin.condExternalInfoCost`: conditional external information cost of a
  public-coin protocol over a mixture of input slices.

## Main results

* `Cslib.Communication.Protocol.bhattacharyya_leafLaw_cutAndPaste`,
  `Cslib.Communication.Protocol.hellingerSq_leafLaw_cutAndPaste`,
  `Cslib.Communication.Protocol.hellingerSq_leafLaw_le_two_mul_add`: Hellinger Cut-and-Paste and
  diagonal-to-axis bound [BarYossefJayramKumarSivakumar2004, Lemmas 6.3 and 6.4].
* `Cslib.Communication.Protocol.sum_mul_internalInfoCost_le_bind`,
  `Cslib.Communication.PublicCoin.condExternalInfoCost_collapsing_le_internalInfoCost`:
  conditioning monotonicity into canonical `PublicCoin.internalInfoCost`.
* `Cslib.Communication.and2_condExternalInfoCost_ge`: `(√(1 - ε) - √ε)² / 4 ≤ IC(AND₂)`.
* `Cslib.Communication.disjointness_condExternalInfoCost_ge`:
  `n * (√(1 - ε) - √ε)² / 4 ≤ IC(DISJ_n)`.
* `Cslib.Communication.disjointness_infoComplexity_ge`: exact lower bound on canonical
  `PublicCoin.infoComplexity` of `disjointness` under `collapsingInputDist n`.
* `Cslib.Communication.disjointness_ecomplexityFun_ge`: exact linear lower bound on
  `PublicCoin.ecomplexityFun ε (disjointness (ι := Fin n))`.

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach
  to data stream and communication complexity*][BarYossefJayramKumarSivakumar2004], Section 5
  (Theorem 5.6, Corollary 5.7), Lemmas 6.2–6.5, and Theorem 6.6.
* [M. Braverman and A. Rao, *Information equals amortized communication*][BravermanRao2011],
  Section 1 and Lemma 3.13.
* [B. Kalyanasundaram and G. Schnitger, *The probabilistic communication complexity of set
  intersection*][KalyanasundaramSchnitger1992].
* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992].
-/

public section

namespace Cslib.Communication

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

variable {α β X Y Z ι : Type*}

/-! ### Section 1: Protocol leaf laws and Hellinger Cut-and-Paste -/

/-- The leaf-transcript distribution reached by deterministic protocol `p` when Alice's input is
drawn from `α` and Bob's input is independently drawn from `β`. -/
noncomputable def Protocol.leafLaw (p : Protocol X Y Z) (α : PMF X) (β : PMF Y) :
    PMF (Fin p.leafCount) :=
  α.bind fun x => β.map fun y => p.leaf x y

private lemma leafLaw_apply_eq_mul [Finite X] [Finite Y] (p : Protocol X Y Z)
    (α : PMF X) (β : PMF Y) (i : Fin p.leafCount) :
    (p.leafLaw α β i).toReal =
      (α.toOuterMeasure (p.leafAlice i)).toReal * (β.toOuterMeasure (p.leafBob i)).toReal := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [Protocol.leafLaw, bind_apply_toReal, toOuterMeasure_apply_toReal,
    toOuterMeasure_apply_toReal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_apply_toReal, Finset.mul_sum]
  by_cases hx : x ∈ p.leafAlice i
  · rw [ite_eq_left hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ p.leafBob i
    · have heq : i = p.leaf x y := (Protocol.leaf_eq_iff.mpr ⟨hx, hy⟩).symm
      rw [ite_eq_left heq, ite_eq_left hy]
    · have hne : i ≠ p.leaf x y := fun h => hy (Protocol.leaf_eq_iff.mp h.symm).2
      rw [ite_eq_right hne, ite_eq_right hy, mul_zero]
  · rw [ite_eq_right hx, zero_mul]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hne : i ≠ p.leaf x y := fun h => hx (Protocol.leaf_eq_iff.mp h.symm).1
    rw [ite_eq_right hne, mul_zero]

/-- **Hellinger Cut-and-Paste (Bhattacharyya form):** for every deterministic protocol `p` and
independent input distributions `α₀, α₁ : PMF X` and `β₀, β₁ : PMF Y`, the leaf-transcript
Bhattacharyya coefficient is invariant under swapping Bob's distributions
[BarYossefJayramKumarSivakumar2004, Lemma 6.3]. -/
theorem Protocol.bhattacharyya_leafLaw_cutAndPaste [Finite X] [Finite Y] (p : Protocol X Y Z)
    (α₀ α₁ : PMF X) (β₀ β₁ : PMF Y) :
    bhattacharyya (p.leafLaw α₀ β₀) (p.leafLaw α₁ β₁) =
      bhattacharyya (p.leafLaw α₀ β₁) (p.leafLaw α₁ β₀) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bhattacharyya_eq_sum, bhattacharyya_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leafLaw_apply_eq_mul, leafLaw_apply_eq_mul, leafLaw_apply_eq_mul, leafLaw_apply_eq_mul]
  congr 1
  ring

/-- **Hellinger Cut-and-Paste:** `h²(p.leafLaw α₀ β₀, p.leafLaw α₁ β₁) =
h²(p.leafLaw α₀ β₁, p.leafLaw α₁ β₀)` [BarYossefJayramKumarSivakumar2004, Lemma 6.3]. -/
theorem Protocol.hellingerSq_leafLaw_cutAndPaste [Finite X] [Finite Y] (p : Protocol X Y Z)
    (α₀ α₁ : PMF X) (β₀ β₁ : PMF Y) :
    hellingerSq (p.leafLaw α₀ β₀) (p.leafLaw α₁ β₁) =
      hellingerSq (p.leafLaw α₀ β₁) (p.leafLaw α₁ β₀) := by
  simp only [hellingerSq_eq_one_sub_bhattacharyya, p.bhattacharyya_leafLaw_cutAndPaste]

/-- Diagonal-to-axis Hellinger bound via Cut-and-Paste and the Hellinger triangle inequality:
`h²(p.leafLaw α₀ β₀, p.leafLaw α₁ β₁) ≤ 2 * (h²(α₀β₀, α₀β₁) + h²(α₀β₀, α₁β₀))`
[BarYossefJayramKumarSivakumar2004, Lemma 6.4]. -/
theorem Protocol.hellingerSq_leafLaw_le_two_mul_add [Finite X] [Finite Y] (p : Protocol X Y Z)
    (α₀ α₁ : PMF X) (β₀ β₁ : PMF Y) :
    hellingerSq (p.leafLaw α₀ β₀) (p.leafLaw α₁ β₁) ≤
      2 * (hellingerSq (p.leafLaw α₀ β₀) (p.leafLaw α₀ β₁) +
        hellingerSq (p.leafLaw α₀ β₀) (p.leafLaw α₁ β₀)) := by
  rw [p.hellingerSq_leafLaw_cutAndPaste]
  have htri : hellingerDist (p.leafLaw α₀ β₁) (p.leafLaw α₁ β₀) ≤
      hellingerDist (p.leafLaw α₀ β₁) (p.leafLaw α₀ β₀) +
        hellingerDist (p.leafLaw α₀ β₀) (p.leafLaw α₁ β₀) :=
    hellingerDist_triangle _ _ _
  rw [hellingerDist_comm (p.leafLaw α₀ β₁) (p.leafLaw α₀ β₀)] at htri
  have hsq : hellingerDist (p.leafLaw α₀ β₁) (p.leafLaw α₁ β₀) ^ 2 ≤
      (hellingerDist (p.leafLaw α₀ β₀) (p.leafLaw α₀ β₁) +
        hellingerDist (p.leafLaw α₀ β₀) (p.leafLaw α₁ β₀)) ^ 2 :=
    pow_le_pow_left₀ (hellingerDist_nonneg _ _) htri 2
  rw [hellingerDist_sq] at hsq
  have hab : (hellingerDist (p.leafLaw α₀ β₀) (p.leafLaw α₀ β₁) +
        hellingerDist (p.leafLaw α₀ β₀) (p.leafLaw α₁ β₀)) ^ 2 ≤
      2 * (hellingerDist (p.leafLaw α₀ β₀) (p.leafLaw α₀ β₁) ^ 2 +
        hellingerDist (p.leafLaw α₀ β₀) (p.leafLaw α₁ β₀) ^ 2) := by
    nlinarith [sq_nonneg (hellingerDist (p.leafLaw α₀ β₀) (p.leafLaw α₀ β₁) -
      hellingerDist (p.leafLaw α₀ β₀) (p.leafLaw α₁ β₀))]
  rw [hellingerDist_sq, hellingerDist_sq] at hab
  exact hsq.trans hab

/-! ### Section 2: Collapsing distribution, conditioning monotonicity, and super-additivity -/

/-- Single-coordinate `BJKS` collapsing distribution `D₁(z)`: when `z = false`, Alice gets `false`
and Bob gets a uniform bit; when `z = true`, Bob gets `false` and Alice gets a uniform bit
[BarYossefJayramKumarSivakumar2004, Section 6]. -/
noncomputable def collapsingBitDist (z : Bool) : PMF (Bool × Bool) :=
  if z then (PMF.uniformOfFintype Bool).map (·, false)
  else (PMF.uniformOfFintype Bool).map (false, ·)

/-- `n`-coordinate `BJKS` collapsing slice `D₁^⊗n(z)` for a fixed vector `z : BitString n`.
Given `z`, Alice's and Bob's strings are mutually independent. -/
noncomputable def collapsingSlice (n : ℕ) (z : BitString n) :
    PMF (BitString n × BitString n) :=
  (PMF.pi fun i => collapsingBitDist (z i)).map fun w => (fun i => (w i).1, fun i => (w i).2)

/-- Marginal input distribution `E_z [collapsingSlice n z]` over `BitString n × BitString n`,
supported strictly on disjoint pairs (`disjointness x y = true`). -/
noncomputable def collapsingInputDist (n : ℕ) : PMF (BitString n × BitString n) :=
  (PMF.uniformOfFintype (BitString n)).bind (collapsingSlice n)

/-- Conditional external information cost of a public-coin protocol `π` over a mixture of input
slices `slice : ι → PMF (X × Y)` weighted by `ζ : PMF ι`: `∑ i, ζ i * π.externalInfoCost (slice i)`.
-/
noncomputable def PublicCoin.condExternalInfoCost [Finite X] [Finite Y] [Fintype ι]
    (π : PublicCoin X Y Z) (ζ : PMF ι) (slice : ι → PMF (X × Y)) : ℝ≥0∞ :=
  ∑ i, ζ i * π.externalInfoCost (slice i)

private lemma entropy_bind_pair_map [Fintype ι] [Finite β]
    (ζ : PMF ι) (slice : ι → PMF α) (f : α → β) :
    entropy ((ζ.bind fun i => (slice i).map (i, ·)).map fun q => (q.1, f q.2)) =
      entropy ζ + ∑ i, (ζ i).toReal * entropy ((slice i).map f) := by
  have hlaw : ((ζ.bind fun i => (slice i).map (i, ·)).map fun q => (q.1, f q.2)) =
      ζ.bind fun i => ((slice i).map f).map (i, ·) := by
    simp only [PMF.map_bind, PMF.map_comp]; rfl
  rw [hlaw, entropy_bind_pair]

private lemma entropy_bind_pair_swap [Fintype ι] [Finite β]
    (ζ : PMF ι) (slice : ι → PMF α) (f : α → β) :
    entropy ((ζ.bind fun i => (slice i).map (i, ·)).map fun q => (f q.2, q.1)) =
      entropy ζ + ∑ i, (ζ i).toReal * entropy ((slice i).map f) := by
  let joint : PMF (ι × α) := ζ.bind fun i => (slice i).map (i, ·)
  rw [← entropy_bind_pair_map ζ slice f]
  exact entropy_map_eq_of_comp joint (F := fun q => (q.1, f q.2)) (e := Prod.swap)
    Prod.swap_injective (fun _ _ => rfl)

private lemma entropy_bind_pair_swap_tri [Fintype ι] [Finite β] {γ : Type*} [Finite γ]
    (ζ : PMF ι) (slice : ι → PMF α) (f : α → β) (g : α → γ) :
    entropy ((ζ.bind fun i => (slice i).map (i, ·)).map fun q => (f q.2, q.1, g q.2)) =
      entropy ζ + ∑ i, (ζ i).toReal * entropy ((slice i).map fun a => (f a, g a)) := by
  let joint : PMF (ι × α) := ζ.bind fun i => (slice i).map (i, ·)
  rw [← entropy_bind_pair_map ζ slice (fun a => (f a, g a))]
  exact entropy_map_eq_of_comp joint (F := fun q => (q.1, f q.2, g q.2))
    (e := fun t => (t.2.1, t.1, t.2.2))
    (fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2))
    (fun _ _ => rfl)

/-- **Conditioning monotonicity of internal information cost:** for every deterministic protocol `p`
and every finite mixture `ζ.bind slice` of input distributions, averaging `p`'s internal
information cost over `slice i` is at most its internal information cost on `ζ.bind slice`.
Proof: because `p.leaf X Y` is determined by `(X, Y)`, the gap equals
`I(I; T | X) + I(I; T | Y) ≥ 0`. -/
theorem Protocol.sum_mul_internalInfoCost_le_bind [Finite X] [Finite Y] [Fintype ι]
    (p : Protocol X Y Z) (ζ : PMF ι) (slice : ι → PMF (X × Y)) :
    ∑ i, (ζ i).toReal * internalInfoCost (p.transcriptLaw (slice i)) ≤
      internalInfoCost (p.transcriptLaw (ζ.bind slice)) := by
  let joint : PMF (ι × X × Y) := ζ.bind fun i => (slice i).map (i, ·)
  have hmix : joint.map Prod.snd = ζ.bind slice := by
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg _ (funext fun i => PMF.map_id _)
  have hterm_eq (μ : PMF (X × Y)) :
      internalInfoCost (p.transcriptLaw μ) =
        (entropy (μ.map fun ab => (ab.1, p.leaf ab.1 ab.2)) - entropy (μ.map Prod.fst)) +
        (entropy (μ.map fun ab => (ab.2, p.leaf ab.1 ab.2)) - entropy (μ.map Prod.snd)) := by
    rw [Protocol.transcriptLaw_eq, internalInfoCost_map, condMutualInfo_map, condMutualInfo_map]
    have e1 : entropy (μ.map fun ab => (ab.2, ab.1)) = entropy μ := by
      simpa only [PMF.map_id] using entropy_map_eq_of_comp μ (F := id)
        (G := fun ab : X × Y => (ab.2, ab.1)) (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)
    have e3 : entropy (μ.map fun ab => (ab.1, ab.2, p.leaf ab.1 ab.2)) = entropy μ :=
      entropy_map_of_injective μ (f := fun ab : X × Y => (ab.1, ab.2, p.leaf ab.1 ab.2))
        (fun _ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
    have e2 : entropy (μ.map fun ab => (ab.2, ab.1, p.leaf ab.1 ab.2)) = entropy μ := by
      rw [← e3]
      exact entropy_map_eq_of_comp μ (F := fun ab : X × Y => (ab.1, ab.2, p.leaf ab.1 ab.2))
        (e := fun t => (t.2.1, t.1, t.2.2))
        (fun _ _ h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2))
        (fun _ _ => rfl)
    have e4 : entropy (μ.map fun ab => (ab.1, ab.2)) = entropy μ := by
      change entropy (μ.map id) = entropy μ; rw [PMF.map_id]
    linarith
  have hgapX : 0 ≤ condMutualInfo (joint.map fun q => (q.2.1, q.1, p.leaf q.2.1 q.2.2)) :=
    condMutualInfo_nonneg _
  have hgapY : 0 ≤ condMutualInfo (joint.map fun q => (q.2.2, q.1, p.leaf q.2.1 q.2.2)) :=
    condMutualInfo_nonneg _
  rw [condMutualInfo_map] at hgapX hgapY
  have heX : entropy (joint.map fun q => q.2.1) = entropy ((ζ.bind slice).map Prod.fst) := by
    rw [← hmix, PMF.map_comp]; rfl
  have heY : entropy (joint.map fun q => q.2.2) = entropy ((ζ.bind slice).map Prod.snd) := by
    rw [← hmix, PMF.map_comp]; rfl
  have heXT : entropy (joint.map fun q => (q.2.1, p.leaf q.2.1 q.2.2)) =
      entropy ((ζ.bind slice).map fun ab => (ab.1, p.leaf ab.1 ab.2)) := by
    rw [← hmix, PMF.map_comp]; rfl
  have heYT : entropy (joint.map fun q => (q.2.2, p.leaf q.2.1 q.2.2)) =
      entropy ((ζ.bind slice).map fun ab => (ab.2, p.leaf ab.1 ab.2)) := by
    rw [← hmix, PMF.map_comp]; rfl
  have hIX := entropy_bind_pair_swap ζ slice Prod.fst
  have hIY := entropy_bind_pair_swap ζ slice Prod.snd
  have hIXT := entropy_bind_pair_swap_tri ζ slice Prod.fst (fun ab => p.leaf ab.1 ab.2)
  have hIYT := entropy_bind_pair_swap_tri ζ slice Prod.snd (fun ab => p.leaf ab.1 ab.2)
  simp_rw [hterm_eq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

private lemma collapsingBitDist_eq_prod (z : Bool) :
    collapsingBitDist z =
      ((if z then PMF.uniformOfFintype Bool else PMF.pure false).bind fun a =>
        (if z then PMF.pure false else PMF.uniformOfFintype Bool).map (a, ·)) := by
  ext ⟨a, b⟩
  cases z <;> cases a <;> cases b <;>
    simp [collapsingBitDist, PMF.map_apply, PMF.pure_apply]

private lemma collapsingSlice_eq_prod (n : ℕ) (z : BitString n) :
    collapsingSlice n z =
      ((PMF.pi fun i => if z i then PMF.uniformOfFintype Bool else PMF.pure false).bind fun x =>
        (PMF.pi fun i => if z i then PMF.pure false else PMF.uniformOfFintype Bool).map
          (x, ·)) := by
  ext ⟨x, y⟩
  have h1 : (collapsingSlice n z) (x, y) = ∏ i, collapsingBitDist (z i) (x i, y i) := by
    rw [collapsingSlice]
    let e : (∀ _ : Fin n, Bool × Bool) ≃ BitString n × BitString n :=
      { toFun := fun w => (fun i => (w i).1, fun i => (w i).2)
        invFun := fun xy i => (xy.1 i, xy.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    change (PMF.pi fun i => collapsingBitDist (z i)).map e (x, y) = _
    rw [map_equiv_apply, pi_apply]
    rfl
  rw [h1, bind_map_prodMk_apply, pi_apply, pi_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [collapsingBitDist_eq_prod, bind_map_prodMk_apply]

private lemma mutualInfo_collapsingSlice (n : ℕ) (z : BitString n) :
    mutualInfo (collapsingSlice n z) = 0 := by
  rw [collapsingSlice_eq_prod]
  exact mutualInfo_bind_map_prodMk _ _

private lemma condExternalInfoCost_eq_tsum [Finite X] [Finite Y] [Fintype ι]
    (π : PublicCoin X Y Z) (ζ : PMF ι) (slice : ι → PMF (X × Y)) :
    π.condExternalInfoCost ζ slice =
      ∑' p, π p * ∑ i, ζ i *
        ENNReal.ofReal (Communication.externalInfoCost (p.transcriptLaw (slice i))) := by
  rw [PublicCoin.condExternalInfoCost]
  simp only [PublicCoin.externalInfoCost_eq, ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun p => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- For every public-coin protocol `π` on `BitString n × BitString n`, the conditional external
information cost under `collapsingSlice n` is at most its canonical internal information cost under
`collapsingInputDist n`. -/
theorem PublicCoin.condExternalInfoCost_collapsing_le_internalInfoCost {n : ℕ}
    (π : PublicCoin (BitString n) (BitString n) Z) :
    π.condExternalInfoCost (PMF.uniformOfFintype (BitString n)) (collapsingSlice n) ≤
      π.internalInfoCost (collapsingInputDist n) := by
  rw [condExternalInfoCost_eq_tsum, PublicCoin.internalInfoCost_eq]
  refine tsum_le_tsum fun p => mul_le_mul_of_nonneg_left ?_ zero_le
  have hfin (z : BitString n) :
      PMF.uniformOfFintype (BitString n) z *
        ENNReal.ofReal
          (Communication.externalInfoCost (p.transcriptLaw (collapsingSlice n z))) =
      ENNReal.ofReal ((PMF.uniformOfFintype (BitString n) z).toReal *
        Communication.internalInfoCost (p.transcriptLaw (collapsingSlice n z))) := by
    rw [p.internalInfoCost_eq_externalInfoCost
        (collapsingSlice n z) (mutualInfo_collapsingSlice n z),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp_rw [hfin]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ =>
    mul_nonneg ENNReal.toReal_nonneg (internalInfoCost_nonneg _))]
  exact ENNReal.ofReal_le_ofReal
    (p.sum_mul_internalInfoCost_le_bind (PMF.uniformOfFintype (BitString n)) (collapsingSlice n))

/-! ### Section 3: Exact coordinate embedding and `BJKS` lower bounds -/

private lemma mutualInfo_pairBool_le_two [Finite β] (ν : PMF ((Bool × Bool) × β)) :
    mutualInfo ν ≤ 2 := by
  refine (mutualInfo_le_entropy_map_fst ν).trans ((entropy_le_log_card _).trans ?_)
  have hcard : (Fintype.card (Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

private lemma summable_coordMI_avg {n : ℕ} (j : Fin n)
    (π : PublicCoin (BitString n) (BitString n) Bool) (z : BitString n) :
    Summable fun p =>
      (π p).toReal * ((mutualInfo ((collapsingSlice n (Function.update z j false)).map
          fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2)) +
        mutualInfo ((collapsingSlice n (Function.update z j true)).map
          fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2))) / 2) :=
  Summable.of_nonneg_of_le
    (fun _ => mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg (add_nonneg (mutualInfo_nonneg _) (mutualInfo_nonneg _)) (by norm_num)))
    (fun p => mul_le_mul_of_nonneg_left
      (by linarith [mutualInfo_pairBool_le_two
            ((collapsingSlice n (Function.update z j false)).map
              fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2)),
          mutualInfo_pairBool_le_two
            ((collapsingSlice n (Function.update z j true)).map
              fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2))])
      ENNReal.toReal_nonneg)
    ((summable_toReal π).mul_right 2)

private lemma mutualInfo_map_fst_inj {α' β : Type*} [Finite α] [Finite α'] [Finite β]
    (ν : PMF (α × β)) {e : α → α'} (he : Function.Injective e) :
    mutualInfo (ν.map fun ab => (e ab.1, ab.2)) = mutualInfo ν := by
  rw [← mutualInfo_map_swap, PMF.map_comp]
  exact (mutualInfo_map_congr ν Prod.snd he fun _ _ => rfl).trans (mutualInfo_map_swap ν)

private noncomputable def coordAliceDist {n : ℕ} (j : Fin n) (zRest : BitString n) (a : Bool) :
    PMF (BitString n) :=
  PMF.pi fun i => if i = j then PMF.pure a
    else if zRest i then PMF.uniformOfFintype Bool else PMF.pure false

private noncomputable def coordBobDist {n : ℕ} (j : Fin n) (zRest : BitString n) (b : Bool) :
    PMF (BitString n) :=
  PMF.pi fun i => if i = j then PMF.pure b
    else if zRest i then PMF.pure false else PMF.uniformOfFintype Bool

private lemma mem_support_coordAliceDist {n : ℕ} (j : Fin n) (zRest : BitString n) (a : Bool)
    {x : BitString n} (hx : x ∈ (coordAliceDist j zRest a).support) :
    x j = a ∧ ∀ i ≠ j, zRest i = false → x i = false := by
  rw [coordAliceDist, mem_support_pi_iff] at hx
  refine ⟨?_, fun i hij hz => ?_⟩
  · have h0 := hx j; simp only [↓reduceIte, PMF.mem_support_pure_iff] at h0; exact h0
  · have hi := hx i; simp only [hij, ↓reduceIte, hz, Bool.false_eq_true,
      PMF.mem_support_pure_iff] at hi; exact hi

private lemma mem_support_coordBobDist {n : ℕ} (j : Fin n) (zRest : BitString n) (b : Bool)
    {y : BitString n} (hy : y ∈ (coordBobDist j zRest b).support) :
    y j = b ∧ ∀ i ≠ j, zRest i = true → y i = false := by
  rw [coordBobDist, mem_support_pi_iff] at hy
  refine ⟨?_, fun i hij hz => ?_⟩
  · have h0 := hy j; simp only [↓reduceIte, PMF.mem_support_pure_iff] at h0; exact h0
  · have hi := hy i; simp only [hij, ↓reduceIte, hz, ↓reduceIte,
      PMF.mem_support_pure_iff] at hi; exact hi

private lemma coord_bit_err_le {n : ℕ} (j : Fin n) (zRest : BitString n)
    (π : PublicCoin (BitString n) (BitString n) Bool) {ε : ℝ}
    (hsolves : π.Solves ε (fun x y b => disjointness x y = b) Set.univ Set.univ)
    (a b target : Bool)
    (htarg : ∀ x ∈ (coordAliceDist j zRest a).support, ∀ y ∈ (coordBobDist j zRest b).support,
      disjointness x y = target) :
    ((π.bind fun p => (p.leafLaw (coordAliceDist j zRest a) (coordBobDist j zRest b)).map
      p.leafOutput) (!target)).toReal ≤ ε := by
  let αBit := coordAliceDist j zRest a
  let βBit := coordBobDist j zRest b
  let outOf (p : Protocol (BitString n) (BitString n) Bool) : PMF Bool :=
    (p.leafLaw αBit βBit).map p.leafOutput
  have hout_eq (p : Protocol (BitString n) (BitString n) Bool) :
      outOf p = αBit.bind fun x => βBit.map fun y => p.run x y := by
    simp only [outOf, Protocol.leafLaw, PMF.map_bind, PMF.map_comp, Function.comp_def,
      Protocol.run_eq_leafOutput_leaf]
  have hswap : (π.bind outOf) (!target) =
      ∑ x : BitString n, ∑ y : BitString n,
        (αBit x) * (βBit y) * π.toOuterMeasure {p | p.run x y ≠ target} := by
    rw [PMF.bind_apply]
    have h1 (p : Protocol (BitString n) (BitString n) Bool) :
        outOf p (!target) =
          ∑ x : BitString n, ∑ y : BitString n,
            αBit x * βBit y * if p.run x y = !target then 1 else 0 := by
      rw [hout_eq, PMF.bind_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hr : p.run x y = !target
      · rw [ite_eq_left hr, ite_eq_left hr.symm, mul_one]
      · rw [ite_eq_right hr, ite_eq_right (Ne.symm hr), mul_zero, mul_zero]
    simp_rw [h1, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    have hne_iff : p.run x y ≠ target ↔ p.run x y = !target := by
      cases p.run x y <;> cases target <;> decide
    by_cases hr : p.run x y = !target
    · have hmem : p ∈ {q : Protocol (BitString n) (BitString n) Bool | q.run x y ≠ target} :=
        hne_iff.mpr hr
      rw [ite_eq_left hr, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, mul_one]
      ring
    · have hnot : p ∉ {q : Protocol (BitString n) (BitString n) Bool | q.run x y ≠ target} :=
        fun h => hr (hne_iff.mp h)
      rw [ite_eq_right hr, Set.indicator_of_notMem hnot, mul_zero, mul_zero, mul_zero]
  change ((π.bind outOf) (!target)).toReal ≤ ε
  rw [hswap, ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (toOuterMeasure_ne_top _ _))]
  calc ∑ x, (∑ y, αBit x * βBit y * π.toOuterMeasure {p | p.run x y ≠ target}).toReal
      = ∑ x, ∑ y, (αBit x).toReal * (βBit y).toReal *
          (π.toOuterMeasure {p | p.run x y ≠ target}).toReal := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ENNReal.toReal_sum (fun _ _ =>
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
            (toOuterMeasure_ne_top _ _))]
        exact Finset.sum_congr rfl fun y _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    _ ≤ ∑ x, ∑ y, (αBit x).toReal * (βBit y).toReal * ε := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        by_cases hx : x ∈ αBit.support
        · by_cases hy : y ∈ βBit.support
          · refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            have hs := hsolves x trivial y trivial
            have hset : {p : Protocol (BitString n) (BitString n) Bool | p.run x y ≠ target} =
                {p | ¬target = p.run x y} := by ext p; simp [eq_comm]
            rw [hset]
            simpa only [PublicCoin.errorProb, PMF.errorProb, htarg x hx y hy] using hs
          · simp [(PMF.apply_eq_zero_iff _ _).mpr hy]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
    _ = ε := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_toReal, mul_one]
        rw [sum_toReal, one_mul]

private lemma coord_bit_jensenShannon_false {n : ℕ} (j : Fin n) (zRest : BitString n)
    (p : Protocol (BitString n) (BitString n) Bool) :
    jensenShannon (p.leafLaw (coordAliceDist j zRest false) (coordBobDist j zRest false))
        (p.leafLaw (coordAliceDist j zRest false) (coordBobDist j zRest true)) =
      mutualInfo ((collapsingSlice n (Function.update zRest j false)).map
        fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2)) := by
  let law0 := (PMF.uniformOfFintype Bool).bind fun b =>
    (p.leafLaw (coordAliceDist j zRest false) (coordBobDist j zRest b)).map (b, ·)
  have hlaw_eq :
      ((collapsingSlice n (Function.update zRest j false)).map
        fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2)) =
      law0.map fun bt => ((false, bt.1), bt.2) := by
    have hslice_eq : collapsingSlice n (Function.update zRest j false) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          (coordAliceDist j zRest false).bind fun x => (coordBobDist j zRest b).map (x, ·) := by
      ext ⟨x, y⟩
      rw [collapsingSlice_eq_prod, bind_map_prodMk_apply, pi_apply, pi_apply, PMF.bind_apply,
        tsum_fintype, Fintype.sum_bool]
      have hαx : (∏ i, (if Function.update zRest j false i then PMF.uniformOfFintype Bool
            else PMF.pure false) (x i)) = coordAliceDist j zRest false x := by
        rw [coordAliceDist, pi_apply]; refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have hβy : (∏ i, (if Function.update zRest j false i then PMF.pure false
            else PMF.uniformOfFintype Bool) (y i)) =
          (PMF.uniformOfFintype Bool) (y j) *
            ∏ i ∈ Finset.univ.erase j,
              (if zRest i then PMF.pure false else PMF.uniformOfFintype Bool) (y i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
        congr 1; refine Finset.prod_congr rfl fun i hi => ?_
        simp [Finset.ne_of_mem_erase hi]
      have hβb (b : Bool) : coordBobDist j zRest b y =
          (PMF.pure b) (y j) *
            ∏ i ∈ Finset.univ.erase j,
              (if zRest i then PMF.pure false else PMF.uniformOfFintype Bool) (y i) := by
        rw [coordBobDist, pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1; refine Finset.prod_congr rfl fun i hi => ?_
        simp [Finset.ne_of_mem_erase hi]
      rw [hαx, hβy]
      simp_rw [bind_map_prodMk_apply, hβb]
      cases hyj : y j <;> simp [PMF.pure_apply, PMF.uniformOfFintype_apply] <;> ring
    rw [hslice_eq]
    simp only [law0, Protocol.leafLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun b _ =>
      PMF.bind_congr_on_support _ _ _ fun x hx =>
      PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    dsimp only [Function.comp_apply]
    rw [(mem_support_coordAliceDist j zRest false hx).1,
      (mem_support_coordBobDist j zRest b hy).1]
  have hlaw0_eq :
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (cond b (p.leafLaw (coordAliceDist j zRest false) (coordBobDist j zRest true))
          (p.leafLaw (coordAliceDist j zRest false) (coordBobDist j zRest false))).map (b, ·)) =
      law0 :=
    PMF.bind_congr_on_support _ _ _ fun b _ => by cases b <;> rfl
  rw [jensenShannon_eq_mutualInfo, hlaw0_eq, hlaw_eq,
    mutualInfo_map_fst_inj law0 (e := fun b => (false, b)) (fun _ _ h => congrArg Prod.snd h)]

private lemma coord_bit_jensenShannon_true {n : ℕ} (j : Fin n) (zRest : BitString n)
    (p : Protocol (BitString n) (BitString n) Bool) :
    jensenShannon (p.leafLaw (coordAliceDist j zRest false) (coordBobDist j zRest false))
        (p.leafLaw (coordAliceDist j zRest true) (coordBobDist j zRest false)) =
      mutualInfo ((collapsingSlice n (Function.update zRest j true)).map
        fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2)) := by
  let law1 := (PMF.uniformOfFintype Bool).bind fun a =>
    (p.leafLaw (coordAliceDist j zRest a) (coordBobDist j zRest false)).map (a, ·)
  have hlaw_eq :
      ((collapsingSlice n (Function.update zRest j true)).map
        fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2)) =
      law1.map fun at' => ((at'.1, false), at'.2) := by
    have hslice_eq : collapsingSlice n (Function.update zRest j true) =
        (PMF.uniformOfFintype Bool).bind fun a =>
          (coordAliceDist j zRest a).bind fun x => (coordBobDist j zRest false).map (x, ·) := by
      ext ⟨x, y⟩
      rw [collapsingSlice_eq_prod, bind_map_prodMk_apply, pi_apply, pi_apply, PMF.bind_apply,
        tsum_fintype, Fintype.sum_bool]
      have hβy : (∏ i, (if Function.update zRest j true i then PMF.pure false
            else PMF.uniformOfFintype Bool) (y i)) = coordBobDist j zRest false y := by
        rw [coordBobDist, pi_apply]; refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have hαx : (∏ i, (if Function.update zRest j true i then PMF.uniformOfFintype Bool
            else PMF.pure false) (x i)) =
          (PMF.uniformOfFintype Bool) (x j) *
            ∏ i ∈ Finset.univ.erase j,
              (if zRest i then PMF.uniformOfFintype Bool else PMF.pure false) (x i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self, ↓reduceIte]
        congr 1; refine Finset.prod_congr rfl fun i hi => ?_
        simp [Finset.ne_of_mem_erase hi]
      have hαa (a : Bool) : coordAliceDist j zRest a x =
          (PMF.pure a) (x j) *
            ∏ i ∈ Finset.univ.erase j,
              (if zRest i then PMF.uniformOfFintype Bool else PMF.pure false) (x i) := by
        rw [coordAliceDist, pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1; refine Finset.prod_congr rfl fun i hi => ?_
        simp [Finset.ne_of_mem_erase hi]
      rw [hβy, hαx]
      simp_rw [bind_map_prodMk_apply, hαa]
      cases hxj : x j <;> simp [PMF.pure_apply, PMF.uniformOfFintype_apply] <;> ring
    rw [hslice_eq]
    simp only [law1, Protocol.leafLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun a _ =>
      PMF.bind_congr_on_support _ _ _ fun x hx =>
      PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    dsimp only [Function.comp_apply]
    rw [(mem_support_coordAliceDist j zRest a hx).1,
      (mem_support_coordBobDist j zRest false hy).1]
  have hlaw1_eq :
      ((PMF.uniformOfFintype Bool).bind fun a =>
        (cond a (p.leafLaw (coordAliceDist j zRest true) (coordBobDist j zRest false))
          (p.leafLaw (coordAliceDist j zRest false) (coordBobDist j zRest false))).map (a, ·)) =
      law1 :=
    PMF.bind_congr_on_support _ _ _ fun a _ => by cases a <;> rfl
  rw [jensenShannon_eq_mutualInfo, hlaw1_eq, hlaw_eq,
    mutualInfo_map_fst_inj law1 (e := fun a => (a, false)) (fun _ _ h => congrArg Prod.fst h)]

private lemma coord_bit_info_ge {n : ℕ} (j : Fin n)
    (π : PublicCoin (BitString n) (BitString n) Bool) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves ε (fun x y b => disjointness x y = b) Set.univ Set.univ)
    (zRest : BitString n) :
    (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4 ≤
      ∑' p, (π p).toReal *
        ((mutualInfo ((collapsingSlice n (Function.update zRest j false)).map
            fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2)) +
          mutualInfo ((collapsingSlice n (Function.update zRest j true)).map
            fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2))) / 2) := by
  let αBit := coordAliceDist j zRest
  let βBit := coordBobDist j zRest
  have hdisj_00 (x : BitString n) (hx : x ∈ (αBit false).support) (y : BitString n)
      (hy : y ∈ (βBit false).support) : disjointness x y = true := by
    simp only [disjointness, decide_eq_true_eq]
    intro i
    by_cases hij : i = j
    · rw [hij, (mem_support_coordAliceDist j zRest false hx).1]; rfl
    · cases hz : zRest i
      · rw [(mem_support_coordAliceDist j zRest false hx).2 i hij hz]; rfl
      · rw [(mem_support_coordBobDist j zRest false hy).2 i hij hz, Bool.and_false]
  have hdisj_11 (x : BitString n) (hx : x ∈ (αBit true).support) (y : BitString n)
      (hy : y ∈ (βBit true).support) : disjointness x y = false := by
    simp only [disjointness, decide_eq_false_iff_not, not_forall]
    exact ⟨j, by
      rw [(mem_support_coordAliceDist j zRest true hx).1,
        (mem_support_coordBobDist j zRest true hy).1]; decide⟩
  let outOf (a b : Bool) (p : Protocol (BitString n) (BitString n) Bool) : PMF Bool :=
    (p.leafLaw (αBit a) (βBit b)).map p.leafOutput
  have herr_00 : ((π.bind (outOf false false)) false).toReal ≤ ε :=
    coord_bit_err_le j zRest π hsolves false false true hdisj_00
  have herr_11 : ((π.bind (outOf true true)) true).toReal ≤ ε :=
    coord_bit_err_le j zRest π hsolves true true false hdisj_11
  have h1 : (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 ≤
      hellingerSq (π.bind (outOf false false)) (π.bind (outOf true true)) :=
    sq_sqrt_sub_le_hellingerSq_bool hε0 hε herr_00 herr_11
  have h2 : hellingerSq (π.bind (outOf false false)) (π.bind (outOf true true)) ≤
      ∑' p, (π p).toReal * hellingerSq (outOf false false p) (outOf true true p) :=
    hellingerSq_bind_le_sum π (outOf false false) (outOf true true)
  have hpt (p : Protocol (BitString n) (BitString n) Bool) :
      hellingerSq (outOf false false p) (outOf true true p) ≤
        4 * ((mutualInfo ((collapsingSlice n (Function.update zRest j false)).map
              fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2)) +
            mutualInfo ((collapsingSlice n (Function.update zRest j true)).map
              fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2))) / 2) := by
    have hdp : hellingerSq (outOf false false p) (outOf true true p) ≤
        hellingerSq (p.leafLaw (αBit false) (βBit false)) (p.leafLaw (αBit true) (βBit true)) :=
      hellingerSq_map_le _ _ p.leafOutput
    have hcp := p.hellingerSq_leafLaw_le_two_mul_add (αBit false) (αBit true)
      (βBit false) (βBit true)
    have hj0 := hellingerSq_le_jensenShannon (p.leafLaw (αBit false) (βBit false))
      (p.leafLaw (αBit false) (βBit true))
    have hj1 := hellingerSq_le_jensenShannon (p.leafLaw (αBit false) (βBit false))
      (p.leafLaw (αBit true) (βBit false))
    rw [coord_bit_jensenShannon_false j zRest p] at hj0
    rw [coord_bit_jensenShannon_true j zRest p] at hj1
    linarith
  have hs_lhs : Summable fun p =>
      (π p).toReal * hellingerSq (outOf false false p) (outOf true true p) :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (hellingerSq_nonneg _ _))
      (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hellingerSq_le_one _ _))
      (summable_toReal π)
  have h3 : ∑' p, (π p).toReal * hellingerSq (outOf false false p) (outOf true true p) ≤
      4 * ∑' p, (π p).toReal *
        ((mutualInfo ((collapsingSlice n (Function.update zRest j false)).map
            fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2)) +
          mutualInfo ((collapsingSlice n (Function.update zRest j true)).map
            fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2))) / 2) := by
    rw [← tsum_mul_left]
    refine hs_lhs.tsum_le_tsum (fun p => ?_) ((summable_coordMI_avg j π zRest).mul_left 4)
    have hmul := mul_le_mul_of_nonneg_left (hpt p) (ENNReal.toReal_nonneg (a := π p))
    linarith
  linarith

private lemma sum_update_bitString_avg {n : ℕ} (j : Fin n) (g : BitString n → ℝ) :
    ∑ z : BitString n, (PMF.uniformOfFintype (BitString n) z).toReal *
        ((g (Function.update z j false) + g (Function.update z j true)) / 2) =
      ∑ z : BitString n, (PMF.uniformOfFintype (BitString n) z).toReal * g z := by
  let ζ := PMF.uniformOfFintype (BitString n)
  have hupd (b : Bool) :
      ∑ z : BitString n, (ζ z).toReal * g (Function.update z j b) =
      ∑ z : BitString n, if z j = b then 2 * ((ζ z).toReal * g z) else 0 := by
    have hconst (z : BitString n) : (ζ z).toReal = (2 ^ n : ℝ)⁻¹ := by
      simp [ζ, PMF.uniformOfFintype_apply]
    simp_rw [hconst]
    let f : BitString n → ℝ := fun z => if z j = b then (2 ^ n : ℝ)⁻¹ * g z else 0
    have hsum_upd : ∑ z : BitString n, (2 ^ n : ℝ)⁻¹ * g (Function.update z j b) =
        ∑ z : BitString n, (f z + f (Function.update z j (!z j))) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z j = b
      · have hup : Function.update z j b = z := by rw [← hz, Function.update_eq_self]
        simp [f, hz, hup]
      · have heq : (!z j) = b := by cases hzj : z j <;> cases b <;> simp_all
        simp [f, hz, heq]
    rw [hsum_upd, Finset.sum_add_distrib]
    have hflip : ∑ z : BitString n, f (Function.update z j (!z j)) = ∑ z : BitString n, f z := by
      let flip : BitString n ≃ BitString n :=
        { toFun := fun z => Function.update z j (!z j)
          invFun := fun z => Function.update z j (!z j)
          left_inv := fun z => by ext i; by_cases hi : i = j <;> simp [hi]
          right_inv := fun z => by ext i; by_cases hi : i = j <;> simp [hi] }
      exact Fintype.sum_equiv flip _ _ fun _ => rfl
    rw [hflip, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z j = b
    · simp only [f, hz, ↓reduceIte]; ring
    · simp only [f, hz, ↓reduceIte, add_zero]
  have h1 : ∑ z : BitString n, (ζ z).toReal *
        ((g (Function.update z j false) + g (Function.update z j true)) / 2) =
      ((∑ z : BitString n, (ζ z).toReal * g (Function.update z j false)) +
        (∑ z : BitString n, (ζ z).toReal * g (Function.update z j true))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h1, hupd false, hupd true, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => by
    cases z j
    · simp only [↓reduceIte, Bool.false_eq_true, add_zero, ζ]; ring
    · simp only [↓reduceIte, Bool.true_eq_false, zero_add, ζ]; ring

/-- **BJKS direct-sum conditional information lower bound for `DISJ_n`:** for every
`n : ℕ`, every `ε ≤ 1 / 2`, and every public-coin protocol `π` solving `n`-bit `disjointness` with
worst-case error at most `ε`, the conditional external information cost under the `BJKS` collapsing
distribution satisfies
`n * (√(1 - ε) - √ε)² / 4 ≤ π.condExternalInfoCost (PMF.uniformOfFintype (BitString n))
(collapsingSlice n)`
[BarYossefJayramKumarSivakumar2004, Theorem 5.6, Corollary 5.7, and Theorem 6.6]. -/
theorem disjointness_condExternalInfoCost_ge (n : ℕ)
    (π : PublicCoin (BitString n) (BitString n) Bool) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves ε (fun x y b => disjointness x y = b) Set.univ Set.univ) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4)) ≤
      π.condExternalInfoCost (PMF.uniformOfFintype (BitString n)) (collapsingSlice n) := by
  have hε0 : 0 ≤ ε :=
    PublicCoin.errorProb_nonneg.trans (hsolves (fun _ => false) trivial (fun _ => false) trivial)
  let ζ := PMF.uniformOfFintype (BitString n)
  rw [condExternalInfoCost_eq_tsum]
  let coordMI (j : Fin n) (z : BitString n) (p : Protocol (BitString n) (BitString n) Bool) : ℝ :=
    mutualInfo ((collapsingSlice n z).map fun xy => ((xy.1 j, xy.2 j), p.leaf xy.1 xy.2))
  have hsup (p : Protocol (BitString n) (BitString n) Bool) (z : BitString n) :
      ∑ j : Fin n, coordMI j z p ≤
        Communication.externalInfoCost (p.transcriptLaw (collapsingSlice n z)) := by
    let e : (∀ _ : Fin n, Bool × Bool) ≃ BitString n × BitString n :=
      { toFun := fun w => (fun i => (w i).1, fun i => (w i).2)
        invFun := fun xy i => (xy.1 i, xy.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let ν : PMF ((∀ _ : Fin n, Bool × Bool) × Fin p.leafCount) :=
      (PMF.pi fun i => collapsingBitDist (z i)).map fun w =>
        (w, p.leaf (fun i => (w i).1) (fun i => (w i).2))
    have hfst : ν.map Prod.fst = PMF.pi fun i => collapsingBitDist (z i) := by
      simp only [ν, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _
    have hle : ∑ j : Fin n, mutualInfo (ν.map fun q => (q.1 j, q.2)) ≤ mutualInfo ν := by
      have hid : (ν.map fun ω => (ω.1, ω.2)) = ν := PMF.map_id ν
      simpa only [hid] using MutualInformation.mutualInfo_pi_ge_sum ν Prod.fst Prod.snd
        (fun i => collapsingBitDist (z i)) hfst
    have hcoord (j : Fin n) :
        mutualInfo (ν.map fun q => (q.1 j, q.2)) = coordMI j z p := by
      simp only [coordMI, collapsingSlice, ν, PMF.map_comp]; rfl
    have htot : mutualInfo ν =
        Communication.externalInfoCost (p.transcriptLaw (collapsingSlice n z)) := by
      rw [Protocol.transcriptLaw_eq, externalInfoCost_map, collapsingSlice, PMF.map_comp]
      have hmap_eq : ((PMF.pi fun i => collapsingBitDist (z i)).map
          ((fun q => ((q.1, q.2), p.leaf q.1 q.2)) ∘
            fun w => (fun i => (w i).1, fun i => (w i).2))) = ν.map fun ab => (e ab.1, ab.2) := by
        simp only [ν, PMF.map_comp]; rfl
      rw [hmap_eq, mutualInfo_map_fst_inj ν e.injective]
    simp_rw [hcoord] at hle
    exact hle.trans_eq htot
  have hlow_real (j : Fin n) :
      (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4 ≤
        ∑' p, (π p).toReal * ∑ z : BitString n, (ζ z).toReal * coordMI j z p := by
    have havg : (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4 =
        ∑ z : BitString n, (ζ z).toReal * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4) := by
      rw [← Finset.sum_mul, sum_toReal, one_mul]
    rw [havg]
    calc ∑ z : BitString n, (ζ z).toReal * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4)
        ≤ ∑ z : BitString n, (ζ z).toReal * ∑' p, (π p).toReal *
            ((coordMI j (Function.update z j false) p +
              coordMI j (Function.update z j true) p) / 2) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (coord_bit_info_ge j π hε0 hε hsolves z) ENNReal.toReal_nonneg
      _ = ∑' p, ∑ z : BitString n, (ζ z).toReal * ((π p).toReal *
            ((coordMI j (Function.update z j false) p +
              coordMI j (Function.update z j true) p) / 2)) := by
          simp_rw [← tsum_mul_left]
          exact (Summable.tsum_finsetSum fun z _ => (summable_coordMI_avg j π z).mul_left _).symm
      _ = ∑' p, (π p).toReal * ∑ z : BitString n, (ζ z).toReal * coordMI j z p := by
          refine tsum_congr fun p => ?_
          calc ∑ z : BitString n, (ζ z).toReal * ((π p).toReal *
                ((coordMI j (Function.update z j false) p +
                  coordMI j (Function.update z j true) p) / 2))
              = (π p).toReal * ∑ z : BitString n, (ζ z).toReal *
                  ((coordMI j (Function.update z j false) p +
                    coordMI j (Function.update z j true) p) / 2) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
            _ = (π p).toReal * ∑ z : BitString n, (ζ z).toReal * coordMI j z p := by
                rw [sum_update_bitString_avg j (fun z => coordMI j z p)]
  have hs_j (j : Fin n) : Summable fun p =>
      (π p).toReal * ∑ z : BitString n, (ζ z).toReal * coordMI j z p :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (mutualInfo_nonneg _)))
      (fun p => by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h1 : ∑ z : BitString n, (ζ z).toReal * coordMI j z p ≤
            ∑ z : BitString n, (ζ z).toReal * 2 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (mutualInfo_pairBool_le_two _) ENNReal.toReal_nonneg
        rw [← Finset.sum_mul, sum_toReal, one_mul] at h1
        exact h1)
      ((summable_toReal π).mul_right 2)
  have hsum_real :
      (n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4) ≤
        ∑' p, (π p).toReal * ∑ z : BitString n, (ζ z).toReal * ∑ j : Fin n, coordMI j z p := by
    calc (n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4)
        = ∑ _j : Fin n, ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4) := by simp
      _ ≤ ∑ j : Fin n, ∑' p, (π p).toReal * ∑ z : BitString n, (ζ z).toReal * coordMI j z p :=
          Finset.sum_le_sum fun j _ => hlow_real j
      _ = ∑' p, ∑ j : Fin n, (π p).toReal * ∑ z : BitString n, (ζ z).toReal * coordMI j z p :=
          (Summable.tsum_finsetSum fun j _ => hs_j j).symm
      _ = ∑' p, (π p).toReal * ∑ z : BitString n, (ζ z).toReal * ∑ j : Fin n, coordMI j z p := by
          refine tsum_congr fun p => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
  have hs_tot : Summable fun p =>
      (π p).toReal * ∑ z : BitString n, (ζ z).toReal * ∑ j : Fin n, coordMI j z p := by
    have heq : (fun p =>
          (π p).toReal * ∑ z : BitString n, (ζ z).toReal * ∑ j : Fin n, coordMI j z p) =
        fun p => ∑ j : Fin n, (π p).toReal * ∑ z : BitString n, (ζ z).toReal * coordMI j z p := by
      funext p; rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun z _ => Finset.mul_sum _ _ _
    rw [heq]
    exact summable_sum fun j _ => hs_j j
  calc ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4))
      ≤ ENNReal.ofReal (∑' p, (π p).toReal *
          ∑ z : BitString n, (ζ z).toReal * ∑ j : Fin n, coordMI j z p) :=
        ENNReal.ofReal_le_ofReal hsum_real
    _ = ∑' p, ENNReal.ofReal ((π p).toReal *
          ∑ z : BitString n, (ζ z).toReal * ∑ j : Fin n, coordMI j z p) :=
        ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun j _ => mutualInfo_nonneg _))) hs_tot
    _ ≤ ∑' p, π p * ∑ z : BitString n, ζ z *
          ENNReal.ofReal
            (Communication.externalInfoCost (p.transcriptLaw (collapsingSlice n z))) := by
        refine tsum_le_tsum fun p => ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun j _ => mutualInfo_nonneg _))]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hsup p z)) zero_le

private lemma leaf_map_val {Z' : Type*} (g : Z → Z') (p : Protocol X Y Z) (x : X) (y : Y) :
    ((p.map g).leaf x y).val = (p.leaf x y).val := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    cases h : s x <;> simp [Protocol.map, h, ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    cases h : s y <;> simp [Protocol.map, h, ih₀, ih₁]

/-- **BJKS single-bit `AND₂` conditional information lower bound:** every public-coin protocol `π`
computing `Bool.and` with worst-case error `ε ≤ 1 / 2` has conditional external information cost at
least `(√(1 - ε) - √ε)² / 4` under `collapsingBitDist`
[BarYossefJayramKumarSivakumar2004, Theorem 6.6]. -/
theorem and2_condExternalInfoCost_ge (π : PublicCoin Bool Bool Bool) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves ε (fun x y b => (x && y) = b) Set.univ Set.univ) :
    ENNReal.ofReal ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4) ≤
      π.condExternalInfoCost (PMF.uniformOfFintype Bool) collapsingBitDist := by
  let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  let liftP : Protocol Bool Bool Bool → Protocol (BitString 1) (BitString 1) Bool :=
    fun p => (Protocol.comap e1 e1 p).map Bool.not
  have hcomap_leaf (p : Protocol Bool Bool Bool) (x y : BitString 1) :
      ((Protocol.comap e1 e1 p).leaf x y).val = (p.leaf (e1 x) (e1 y)).val := by
    induction p with
    | output _ => rfl
    | alice s p₀ p₁ ih₀ ih₁ =>
      cases h : s (e1 x) <;> simp [Protocol.comap, h, ih₀, ih₁]
    | bob s p₀ p₁ ih₀ ih₁ =>
      cases h : s (e1 y) <;> simp [Protocol.comap, h, ih₀, ih₁]
  let π₁ : PublicCoin (BitString 1) (BitString 1) Bool := π.map liftP
  have hsolves₁ : π₁.Solves ε (fun x y b => disjointness x y = b) Set.univ Set.univ := by
    intro x _ y _
    have hdisj : disjointness x y = !(e1 x && e1 y) := by
      simp only [disjointness, e1, Equiv.funUnique_apply]
      cases hx : x 0 <;> cases hy : y 0 <;> simp [Fin.forall_fin_one, hx, hy]
    have herr : π₁.errorProb (fun x y b => disjointness x y = b) x y =
        π.errorProb (fun a b c => (a && b) = c) (e1 x) (e1 y) := by
      simp only [PublicCoin.errorProb, π₁, PMF.errorProb, PMF.toOuterMeasure_map_apply]
      congr 2
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, liftP, Protocol.run_map, Protocol.run_comap,
        hdisj]
      cases (e1 x && e1 y) <;> cases p.run (e1 x) (e1 y) <;> decide
    rw [herr]
    exact hsolves (e1 x) trivial (e1 y) trivial
  have hmain := disjointness_condExternalInfoCost_ge 1 π₁ hε hsolves₁
  simp only [Nat.cast_one, one_mul] at hmain
  refine hmain.trans_eq ?_
  rw [PublicCoin.condExternalInfoCost, PublicCoin.condExternalInfoCost]
  have hcard : ∀ z : BitString 1,
      PMF.uniformOfFintype (BitString 1) z = PMF.uniformOfFintype Bool (e1 z) := by
    intro z; simp [PMF.uniformOfFintype_apply]
  have hslice_eq (z : BitString 1) :
      collapsingSlice 1 z = (collapsingBitDist (e1 z)).map (Prod.map e1.symm e1.symm) := by
    ext ⟨x, y⟩
    rw [collapsingSlice_eq_prod, bind_map_prodMk_apply, pi_apply, pi_apply, Fin.prod_univ_one,
      Fin.prod_univ_one]
    change _ = ((collapsingBitDist (e1 z)).map (e1.symm.prodCongr e1.symm)) (x, y)
    rw [map_equiv_apply, collapsingBitDist_eq_prod, bind_map_prodMk_apply]
    simp [e1]
  have hext (z : BitString 1) :
      π₁.externalInfoCost (collapsingSlice 1 z) =
        π.externalInfoCost (collapsingBitDist (e1 z)) := by
    rw [PublicCoin.externalInfoCost_eq, PublicCoin.externalInfoCost_eq]
    have htsum : ∑' q, π₁ q *
          ENNReal.ofReal (Communication.externalInfoCost (q.transcriptLaw (collapsingSlice 1 z))) =
        ∑' p, π p *
          ENNReal.ofReal (Communication.externalInfoCost
            ((liftP p).transcriptLaw (collapsingSlice 1 z))) := by
      classical
      simp only [π₁, PMF.map_apply]
      simp_rw [← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_congr fun p => ?_
      rw [tsum_eq_single (liftP p) (fun q hq => by simp [hq])]
      simp
    rw [htsum]
    refine tsum_congr fun p => congrArg (π p * ENNReal.ofReal ·) ?_
    rw [hslice_eq z, Protocol.transcriptLaw_eq, Protocol.transcriptLaw_eq, PMF.map_comp]
    let leafEquiv : Fin (liftP p).leafCount ≃ Fin p.leafCount :=
      finCongr ((Protocol.leafCount_map Bool.not _).trans (Protocol.leafCount_comap e1 e1 p))
    have hleaf_eq (ab : Bool × Bool) :
        (liftP p).leaf (e1.symm ab.1) (e1.symm ab.2) = leafEquiv.symm (p.leaf ab.1 ab.2) := by
      apply Fin.ext
      simpa [leafEquiv, liftP] using
        (leaf_map_val Bool.not (Protocol.comap e1 e1 p) (e1.symm ab.1) (e1.symm ab.2)).trans
          (by simpa using hcomap_leaf p (e1.symm ab.1) (e1.symm ab.2))
    have hstep1 : Communication.externalInfoCost ((collapsingBitDist (e1 z)).map fun ab =>
          (e1.symm ab.1, e1.symm ab.2, (liftP p).leaf (e1.symm ab.1) (e1.symm ab.2))) =
        Communication.externalInfoCost ((collapsingBitDist (e1 z)).map fun ab =>
          (e1.symm ab.1, e1.symm ab.2, p.leaf ab.1 ab.2)) :=
      externalInfoCost_map_congr (collapsingBitDist (e1 z)) (fun ab => e1.symm ab.1)
        (fun ab => e1.symm ab.2) leafEquiv.symm.injective (fun ab _ => hleaf_eq ab)
    refine hstep1.trans ?_
    rw [externalInfoCost_map, externalInfoCost_map, mutualInfo_map, mutualInfo_map]
    have hinj : Function.Injective (fun ab : Bool × Bool => (e1.symm ab.1, e1.symm ab.2)) :=
      e1.symm.injective.prodMap e1.symm.injective
    have eA : entropy ((collapsingBitDist (e1 z)).map
          fun ab => (e1.symm ab.1, e1.symm ab.2)) = entropy (collapsingBitDist (e1 z)) :=
      entropy_map_of_injective _ hinj
    have eAT : entropy ((collapsingBitDist (e1 z)).map
          fun ab => ((e1.symm ab.1, e1.symm ab.2), p.leaf ab.1 ab.2)) =
        entropy ((collapsingBitDist (e1 z)).map fun ab => (ab, p.leaf ab.1 ab.2)) := by
      have h1 := entropy_map_of_injective
        ((collapsingBitDist (e1 z)).map fun ab => ((e1.symm ab.1, e1.symm ab.2), p.leaf ab.1 ab.2))
        ((e1.prodCongr e1).injective.prodMap Function.injective_id)
      rw [← h1, PMF.map_comp]
      congr 2
    have hmap_id : (collapsingBitDist (e1 z)).map (fun q : Bool × Bool => (q.1, q.2)) =
        collapsingBitDist (e1 z) := PMF.map_id _
    have hmap_pair : (collapsingBitDist (e1 z)).map
          (fun q : Bool × Bool => ((q.1, q.2), p.leaf q.1 q.2)) =
        (collapsingBitDist (e1 z)).map fun ab => (ab, p.leaf ab.1 ab.2) := rfl
    rw [eA, eAT, hmap_id, hmap_pair]
  simp_rw [hcard, hext]
  exact Fintype.sum_equiv e1 _ _ fun _ => rfl

/-- **Exact `BJKS` information-complexity lower bound for `disjointness`:** for every `n : ℕ` and
every `ε ≤ 1 / 2`, the canonical public-coin information complexity of `n`-bit `disjointness`
under `collapsingInputDist n` is at least `n * (√(1 - ε) - √ε)² / 4`
[BarYossefJayramKumarSivakumar2004, Theorem 5.6, Corollary 5.7, and Theorem 6.6]. -/
theorem disjointness_infoComplexity_ge (n : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4)) ≤
      PublicCoin.infoComplexity ε (fun (x y : BitString n) b => disjointness x y = b)
        Set.univ Set.univ (collapsingInputDist n) :=
  PublicCoin.le_infoComplexity_iff.mpr fun π hsolves =>
    (disjointness_condExternalInfoCost_ge n π hε hsolves).trans
      π.condExternalInfoCost_collapsing_le_internalInfoCost

/-- **Exact linear `BJKS` randomized communication-complexity lower bound for `disjointness`:**
for every `n : ℕ` and every `ε ≤ 1 / 2`,
`n * (√(1 - ε) - √ε)² / 4 ≤ PublicCoin.ecomplexityFun ε (disjointness (ι := Fin n))`
(zero additive constant, all `n : ℕ`)
[BarYossefJayramKumarSivakumar2004, Theorem 5.6, Corollary 5.7, and Theorem 6.6]. -/
theorem disjointness_ecomplexityFun_ge (n : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4)) ≤
      PublicCoin.ecomplexityFun ε (disjointness (ι := Fin n)) :=
  (disjointness_infoComplexity_ge n hε).trans
    (PublicCoin.infoComplexity_le_ecomplexity ε _ Set.univ Set.univ (collapsingInputDist n))

end Cslib.Communication
