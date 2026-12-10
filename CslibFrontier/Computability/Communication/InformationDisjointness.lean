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
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.Communication.NIH.Disjointness
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Information complexity lower bound for disjointness (Bar-Yossef–Jayram–Kumar–Sivakumar)

This file proves the exact **Bar-Yossef–Jayram–Kumar–Sivakumar (2004)** information-complexity
lower bound for `n`-bit set disjointness `Cslib.Communication.disjointness`
[BarYossefJayramKumarSivakumar2004], bridging
`CslibFrontier.Computability.Communication.Information` with the parameterized multiparty
number-in-hand direct sum in `CslibFrontier.Computability.Communication.NIH.Disjointness`:

1. **Collapsing distribution & conditioning monotonicity (`collapsingBitDist`, `collapsingSlice`,
   `collapsingInputDist`, `PublicCoin.condExternalInfoCost`):** Conditioning a deterministic
   protocol's internal information cost on a mixture index `Z` cannot increase it
   (`Protocol.sum_mul_internalInfoCost_le_bind`), relating conditional external information cost
   on the collapsing slices to canonical `PublicCoin.internalInfoCost`
   [BarYossefJayramKumarSivakumar2004, Section 5, Theorem 5.6, and Corollary 5.7].
2. **Exact linear lower bounds (`and2_condExternalInfoCost_ge`,
   `disjointness_condExternalInfoCost_ge`, `disjointness_infoComplexity_ge`,
   `disjointness_ecomplexityFun_ge`):** Transporting a two-party public-coin protocol to a
   `2`-player NIH protocol and instantiating
   `NIH.uniqueDisjoint_condExternalInfoCost_ge_of_hellingerSq_le` with the sharp `t = 2` constant
   `C = 2` (`NIH.hellingerSq_leafDist_le_two_mul_sum`,
   [BarYossefJayramKumarSivakumar2004, Lemma 6.4]) gives, for every `n : ℕ` and every
   `0 ≤ ε ≤ 1 / 2`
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

* `Cslib.Communication.collapsingBitDist`, `Cslib.Communication.collapsingSlice`,
  `Cslib.Communication.collapsingInputDist`: the `BJKS` collapsing distribution `D₁` and `D₁^⊗n`.
* `Cslib.Communication.PublicCoin.condExternalInfoCost`: conditional external information cost of a
  public-coin protocol over a mixture of input slices.

## Main results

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

/-! ### Section 1: Collapsing distribution and conditioning monotonicity -/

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

/-! ### Section 2: `BJKS` lower bounds via two-party NIH transport -/

/-- Embed a symmetric two-party protocol as a `2`-player NIH protocol with Alice as player `0`
and Bob as player `1`. -/
private def toNIH2 : Protocol X X Z → ViewProtocol (fun _ : Fin 2 => X) Z
  | .output z => .output z
  | .alice s p₀ p₁ => .speak 0 s (toNIH2 p₀) (toNIH2 p₁)
  | .bob s p₀ p₁ => .speak 1 s (toNIH2 p₀) (toNIH2 p₁)

private lemma run_toNIH2 (p : Protocol X X Z) (x : Fin 2 → X) :
    (toNIH2 p).run NIH.view x = p.run (x 0) (x 1) := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [toNIH2, ih₀, ih₁]

private lemma leafCount_toNIH2 (p : Protocol X X Z) :
    (toNIH2 p).leafCount = p.leafCount := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [toNIH2, ih₀, ih₁]

private lemma leaf_toNIH2_val (p : Protocol X X Z) (x : Fin 2 → X) :
    ((toNIH2 p).leaf NIH.view x).val = (p.leaf (x 0) (x 1)).val := by
  induction p with
  | output _ => rfl
  | alice s _ _ ih₀ ih₁ =>
    cases h : s (x 0) <;> simp [toNIH2, h, ih₀, ih₁, leafCount_toNIH2]
  | bob s _ _ ih₀ ih₁ =>
    cases h : s (x 1) <;> simp [toNIH2, h, ih₀, ih₁, leafCount_toNIH2]

/-- Active-player bijection matching `collapsingBitDist`'s polarity: `true` assigns the uniform bit
to Alice (`0`) and `false` assigns it to Bob (`1`). -/
private def collapsingPlayerEquiv : Bool ≃ Fin 2 where
  toFun b := if b then 0 else 1
  invFun j := j == 0
  left_inv b := by cases b <;> rfl
  right_inv j := by
    rcases j with ⟨_ | _ | _, hj⟩
    · rfl
    · rfl
    · omega

private lemma nih_collapsingSlice_two_eq (n : ℕ) (z : BitString n) :
    NIH.collapsingSlice 2 n (collapsingPlayerEquiv ∘ z) =
      (collapsingSlice n z).map (finTwoArrowEquiv (BitString n)).symm := by
  ext x
  rw [NIH.collapsingSlice_eq_pi, map_equiv_apply, Equiv.symm_symm, finTwoArrowEquiv_apply,
    collapsingSlice_eq_prod, bind_map_prodMk_apply, pi_apply, Fin.prod_univ_two]
  congr 1
  · congr 2
    funext i
    cases hz : z i <;> simp [collapsingPlayerEquiv, hz]
  · congr 2
    funext i
    cases hz : z i <;> simp [collapsingPlayerEquiv, hz]

private lemma mutualInfo_toNIH2_eq [Finite X] (p : Protocol X X Z) (μ : PMF (X × X)) :
    mutualInfo ((μ.map (finTwoArrowEquiv X).symm).map fun x => (x, (toNIH2 p).leaf NIH.view x)) =
      Communication.externalInfoCost (p.transcriptLaw μ) := by
  let eIn := (finTwoArrowEquiv X).symm
  let eLeaf : Fin p.leafCount ≃ Fin (toNIH2 p).leafCount := (finCongr (leafCount_toNIH2 p)).symm
  have hleaf (xy : X × X) : (toNIH2 p).leaf NIH.view (eIn xy) = eLeaf (p.leaf xy.1 xy.2) := by
    apply Fin.ext
    simpa [eLeaf, eIn] using leaf_toNIH2_val p (eIn xy)
  rw [Protocol.transcriptLaw_eq, externalInfoCost_map, PMF.map_comp]
  change mutualInfo (μ.map fun xy => (eIn xy, (toNIH2 p).leaf NIH.view (eIn xy))) =
    mutualInfo (μ.map fun xy => (xy, p.leaf xy.1 xy.2))
  rw [mutualInfo_map, mutualInfo_map]
  have h1 : entropy (μ.map eIn) = entropy (μ.map fun xy => xy) :=
    entropy_map_eq_of_comp μ eIn.injective fun _ _ => rfl
  have h2 : entropy (μ.map fun xy => (toNIH2 p).leaf NIH.view (eIn xy)) =
      entropy (μ.map fun xy => p.leaf xy.1 xy.2) :=
    entropy_map_eq_of_comp μ eLeaf.injective fun xy _ => hleaf xy
  have h3 : entropy (μ.map fun xy => (eIn xy, (toNIH2 p).leaf NIH.view (eIn xy))) =
      entropy (μ.map fun xy => (xy, p.leaf xy.1 xy.2)) :=
    entropy_map_eq_of_comp μ (eIn.injective.prodMap eLeaf.injective) fun xy _ =>
      Prod.ext rfl (hleaf xy)
  rw [h1, h2, h3]

/-- **BJKS direct-sum conditional information lower bound for `DISJ_n`:** for every
`n : ℕ`, every `0 ≤ ε ≤ 1 / 2`, and every public-coin protocol `π` solving `n`-bit `disjointness`
with worst-case error at most `ε`, the conditional external information cost under the `BJKS`
collapsing distribution satisfies
`n * (√(1 - ε) - √ε)² / 4 ≤ π.condExternalInfoCost (PMF.uniformOfFintype (BitString n))
(collapsingSlice n)`
[BarYossefJayramKumarSivakumar2004, Theorem 5.6, Corollary 5.7, and Theorem 6.6]. -/
theorem disjointness_condExternalInfoCost_ge (n : ℕ)
    (π : PublicCoin (BitString n) (BitString n) Bool) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves ε (fun x y b => disjointness x y = b) Set.univ Set.univ) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4)) ≤
      π.condExternalInfoCost (PMF.uniformOfFintype (BitString n)) (collapsingSlice n) := by
  let π' : ViewProtocol.PublicCoin (fun _ : Fin 2 => BitString n) Bool := π.map toNIH2
  have hsolves' : π'.Solves NIH.view ε (fun x b => NIH.disjointness 2 n x = b)
      (NIH.UniqueDisjointDomain 2 n) :=
    ViewProtocol.PublicCoin.solves_iff.mpr fun x _ => by
      have hdisj : NIH.disjointness 2 n x = disjointness (x 0) (x 1) := by
        simp only [NIH.disjointness, disjointness, Fin.exists_fin_two, Bool.and_eq_false_iff]
      rw [ViewProtocol.PublicCoin.errorProb_eq, PMF.errorProb, PMF.toOuterMeasure_map_apply]
      have hset : toNIH2 ⁻¹' {q | ¬NIH.disjointness 2 n x = q.run NIH.view x} =
          {p | ¬disjointness (x 0) (x 1) = p.run (x 0) (x 1)} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hdisj, run_toNIH2]
      rw [hset]
      exact hsolves (x 0) trivial (x 1) trivial
  have hnih := NIH.uniqueDisjoint_condExternalInfoCost_ge_of_hellingerSq_le (le_refl 2) n
    (by norm_num : (0 : ℝ) < 2) NIH.hellingerSq_leafDist_le_two_mul_sum π' hε₀ hε hsolves'
  rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num] at hnih
  refine hnih.trans_eq ?_
  let eIdx : BitString n ≃ (Fin n → Fin 2) :=
    Equiv.arrowCongr (Equiv.refl (Fin n)) collapsingPlayerEquiv
  rw [NIH.condExternalInfoCost_eq, PublicCoin.condExternalInfoCost]
  refine (Fintype.sum_equiv eIdx _ _ fun z => ?_).symm
  have hwt : PMF.uniformOfFintype (BitString n) z =
      NIH.collapsingIndexDist (by omega : 0 < 2) n (eIdx z) := by
    rw [PMF.uniformOfFintype_apply, NIH.collapsingIndexDist_apply, Fintype.card_congr eIdx]
  rw [hwt, PublicCoin.externalInfoCost_eq]
  congr 1
  change _ = ∑' q, (π.map toNIH2) q * _
  rw [tsum_map_mul]
  refine tsum_congr fun p => congrArg (π p * ENNReal.ofReal ·) ?_
  have heIdx : eIdx z = collapsingPlayerEquiv ∘ z := rfl
  rw [heIdx, nih_collapsingSlice_two_eq, mutualInfo_toNIH2_eq]

private lemma leaf_map_val {Z' : Type*} (g : Z → Z') (p : Protocol X Y Z) (x : X) (y : Y) :
    ((p.map g).leaf x y).val = (p.leaf x y).val := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    cases h : s x <;> simp [Protocol.map, h, ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    cases h : s y <;> simp [Protocol.map, h, ih₀, ih₁]

/-- **BJKS single-bit `AND₂` conditional information lower bound:** every public-coin protocol `π`
computing `Bool.and` with worst-case error `0 ≤ ε ≤ 1 / 2` has conditional external information
cost at least `(√(1 - ε) - √ε)² / 4` under `collapsingBitDist`
[BarYossefJayramKumarSivakumar2004, Theorem 6.6]. -/
theorem and2_condExternalInfoCost_ge (π : PublicCoin Bool Bool Bool) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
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
  have hmain := disjointness_condExternalInfoCost_ge 1 π₁ hε₀ hε hsolves₁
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
every `0 ≤ ε ≤ 1 / 2`, the canonical public-coin information complexity of `n`-bit `disjointness`
under `collapsingInputDist n` is at least `n * (√(1 - ε) - √ε)² / 4`
[BarYossefJayramKumarSivakumar2004, Theorem 5.6, Corollary 5.7, and Theorem 6.6]. -/
theorem disjointness_infoComplexity_ge (n : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4)) ≤
      PublicCoin.infoComplexity ε (fun (x y : BitString n) b => disjointness x y = b)
        Set.univ Set.univ (collapsingInputDist n) :=
  PublicCoin.le_infoComplexity_iff.mpr fun π hsolves =>
    (disjointness_condExternalInfoCost_ge n π hε₀ hε hsolves).trans
      π.condExternalInfoCost_collapsing_le_internalInfoCost

/-- **Exact linear `BJKS` randomized communication-complexity lower bound for `disjointness`:**
for every `n : ℕ` and every `0 ≤ ε ≤ 1 / 2`,
`n * (√(1 - ε) - √ε)² / 4 ≤ PublicCoin.ecomplexityFun ε (disjointness (ι := Fin n))`
(zero additive constant, all `n : ℕ`)
[BarYossefJayramKumarSivakumar2004, Theorem 5.6, Corollary 5.7, and Theorem 6.6]. -/
theorem disjointness_ecomplexityFun_ge (n : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4)) ≤
      PublicCoin.ecomplexityFun ε (disjointness (ι := Fin n)) :=
  (disjointness_infoComplexity_ge n hε₀ hε).trans
    (PublicCoin.infoComplexity_le_ecomplexity ε _ Set.univ Set.univ (collapsingInputDist n))

end Cslib.Communication
