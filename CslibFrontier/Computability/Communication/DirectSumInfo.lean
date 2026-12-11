/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Information
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Information-Cost Direct Sum Theorems (Barak–Braverman–Chen–Rao & Braverman–Rao)

This file develops the mixed public+private-coin information-complexity framework and proves the
Barak–Braverman–Chen–Rao / Braverman–Rao information-cost direct sum theorems for `k` independent
(possibly per-coordinate correlated) instances of a communication search relation `R`
[BravermanRao2011, KarchmerRazWigderson1995].

## Main definitions

* `Cslib.Communication.piProd`: independent `k`-tuple joint distribution `⨂_{i : Fin k} μ i` over
  `(Fin k → X) × (Fin k → Y)`, allowing arbitrary correlation between `X_i` and `Y_i` within each
  coordinate `i`.
* `Cslib.Communication.SimulRel`: `k`-fold simultaneous relation
  `fun x y z => ∀ i, R (x i) (y i) (z i)`.
* `Cslib.Communication.FinitePrivateProtocol`, `Cslib.Communication.MixedProtocol`: mixed public
  plus arbitrary finite private-coin communication protocols (without dyadic rounding loss), with
  `MixedProtocol.errorProb`, `MixedProtocol.Solves`, `MixedProtocol.internalInfoCost`,
  `MixedProtocol.externalInfoCost`, `MixedProtocol.infoComplexity`, and
  `MixedProtocol.externalInfoComplexity`.
* `Cslib.Communication.coordMarginalLaw`, `Cslib.Communication.condInternalInfoCostPrefixSuffix`:
  per-coordinate marginal transcript law and prefix/suffix-conditioned internal information cost
  `I(T; X_i | X_{<i}, Y_{>i}, Y_i) + I(T; Y_i | X_{<i}, Y_{>i}, X_i)`.
* `Cslib.Communication.ProductRel`, `Cslib.Communication.pairProd`: heterogeneous 2-relation direct
  product `R₁ × R₂` and independent pair distribution `μ₁ ⊗ μ₂`.

## Main results

* `Cslib.Communication.MixedProtocol.infoComplexity_le_publicCoin`,
  `Cslib.Communication.MixedProtocol.infoComplexity_le_ecomplexity`: mixed information complexity
  is at most `PublicCoin.infoComplexity` and `PublicCoin.ecomplexity`.
* `Cslib.Communication.sum_externalInfoCost_coordMarginal_le`: external information cost
  superadditivity `∑ i, I(T; X_i Y_i) ≤ I(T; X Y)` on independent input pairs `piProd μ`.
* `Cslib.Communication.sum_condInternalInfoCostPrefixSuffix_le`: Barak–Braverman–Chen–Rao /
  Braverman–Rao internal information cost superadditivity
  `∑ i, (I(T; X_i | X_{<i}, Y_{>i}, Y_i) + I(T; Y_i | X_{<i}, Y_{>i}, X_i))`
  `≤ I(T; X | Y) + I(T; Y | X)` on arbitrary independent-coordinate distributions `piProd μ`.
* `Cslib.Communication.sum_mixedInfoComplexity_le_piProd`,
  `Cslib.Communication.directSum_mixedInfoComplexity`: indexed and homogeneous Braverman–Rao
  internal information-cost direct sum theorems.
* `Cslib.Communication.add_mixedInfoComplexity_le_productRel`,
  `Cslib.Communication.add_mixedInfoComplexity_le_ecomplexity_productRel`: heterogeneous 2-relation
  BBCR direct sum `IC^{mix}_{μ₁, ε}(R₁) + IC^{mix}_{μ₂, ε}(R₂) ≤ CC^{pub}_ε(R₁ × R₂)`.
* `Cslib.Communication.mul_mixedInfoComplexity_le_ecomplexity_simul`: communication corollary
  `k * IC^{mix}_{μ, ε}(R) ≤ CC^{pub}_ε(R^k)`.
* `Cslib.Communication.MixedProtocol.externalInfoComplexity_eq_infoComplexity_of_prod` and
  `Cslib.Communication.MixedProtocol.directSum_externalInfoComplexity_prod`: exact equality of
  internal and external mixed information complexity on product distributions `μX ×ˢ μY` and the
  resulting external direct-sum communication bound.

## References

* [M. Braverman and A. Rao, *Information equals amortized communication*][BravermanRao2011]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

public section

namespace Cslib.Communication

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

variable {X Y Z Z' X' Y' : Type*}

/-! ### Section 1: Independent `k`-tuple joint distributions and simultaneous relations -/

section PiProdAndSimul

/-- Independent `k`-tuple joint distribution `⨂_{i : Fin k} μ i` over
`(Fin k → X) × (Fin k → Y)`. Within each coordinate `i`, `X_i` and `Y_i` may be arbitrarily
correlated. -/
noncomputable def piProd [Finite X] [Finite Y] {k : ℕ} (μ : Fin k → PMF (X × Y)) :
    PMF ((Fin k → X) × (Fin k → Y)) :=
  (PMF.pi μ).map fun w => (fun i => (w i).1, fun i => (w i).2)

private def arrowProdEquiv {k : ℕ} (X Y : Type*) :
    (Fin k → X × Y) ≃ (Fin k → X) × (Fin k → Y) where
  toFun w := (fun i => (w i).1, fun i => (w i).2)
  invFun xy i := (xy.1 i, xy.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem piProd_apply [Finite X] [Finite Y] {k : ℕ} (μ : Fin k → PMF (X × Y))
    (x : Fin k → X) (y : Fin k → Y) :
    piProd μ (x, y) = ∏ i : Fin k, μ i (x i, y i) := by
  change (PMF.pi μ).map (arrowProdEquiv X Y) (x, y) = _
  rw [map_equiv_apply, pi_apply]
  rfl

theorem mem_support_piProd_iff [Finite X] [Finite Y] {k : ℕ} (μ : Fin k → PMF (X × Y))
    (x : Fin k → X) (y : Fin k → Y) :
    (x, y) ∈ (piProd μ).support ↔ ∀ i : Fin k, (x i, y i) ∈ (μ i).support := by
  simp only [PMF.mem_support_iff, piProd_apply, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_const]

theorem piProd_map_coord [Finite X] [Finite Y] {k : ℕ} (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    (piProd μ).map (fun xy => (xy.1 i, xy.2 i)) = μ i := by
  rw [piProd, PMF.map_comp]
  exact pi_map_eval μ i

/-- The `k`-fold simultaneous search relation `R^k`: Alice holds `x : Fin k → X`, Bob holds
`y : Fin k → Y`, and an output tuple `z : Fin k → Z` must satisfy `R (x i) (y i) (z i)` at every
coordinate `i : Fin k`. -/
def SimulRel {X Y Z : Type*} (R : X → Y → Z → Prop) (k : ℕ) :
    (Fin k → X) → (Fin k → Y) → (Fin k → Z) → Prop :=
  fun x y z => ∀ i, R (x i) (y i) (z i)

@[simp] theorem simulRel_iff {R : X → Y → Z → Prop} {k : ℕ}
    {x : Fin k → X} {y : Fin k → Y} {z : Fin k → Z} :
    SimulRel R k x y z ↔ ∀ i, R (x i) (y i) (z i) :=
  Iff.rfl

end PiProdAndSimul

/-! ### Section 2: Mixed public + finite private-coin protocols -/

section MixedProtocols

/-- A **finite-private-coin protocol**: Alice draws private randomness from an arbitrary finite
distribution `rhoA : PMF (Fin aliceCoins)`, Bob independently draws from
`rhoB : PMF (Fin bobCoins)`, and they execute deterministic `proto` on their input-coin pairs.
Allowing arbitrary finite distributions avoids dyadic rounding loss in conditional sampling. -/
structure FinitePrivateProtocol (X Y Z : Type*) where
  /-- Cardinality of Alice's finite private random space. -/
  aliceCoins : ℕ
  /-- Cardinality of Bob's finite private random space. -/
  bobCoins : ℕ
  /-- Alice's private randomness distribution. -/
  rhoA : PMF (Fin aliceCoins)
  /-- Bob's private randomness distribution. -/
  rhoB : PMF (Fin bobCoins)
  /-- Deterministic protocol run on `(x, rA)` and `(y, rB)`. -/
  proto : Protocol (X × Fin aliceCoins) (Y × Fin bobCoins) Z

/-- A **mixed public+private-coin protocol** [BravermanRao2011]: public randomness draws a
`FinitePrivateProtocol`, which is then executed with independent private coins for Alice and Bob. -/
abbrev MixedProtocol (X Y Z : Type*) : Type _ :=
  PMF (FinitePrivateProtocol X Y Z)

namespace FinitePrivateProtocol

/-- Package a deterministic protocol `p : Protocol (X × ΩA) (Y × ΩB) Z` over arbitrary finite
private-coin spaces `ΩA, ΩB` with distributions `ρA, ρB` into a `FinitePrivateProtocol`. -/
noncomputable def ofFinite {ΩA ΩB : Type*} [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z) :
    FinitePrivateProtocol X Y Z :=
  letI := Fintype.ofFinite ΩA
  letI := Fintype.ofFinite ΩB
  let eA := Fintype.equivFin ΩA
  let eB := Fintype.equivFin ΩB
  { aliceCoins := Fintype.card ΩA
    bobCoins := Fintype.card ΩB
    rhoA := ρA.map eA
    rhoB := ρB.map eB
    proto := p.comap (Prod.map id eA.symm) (Prod.map id eB.symm) }

/-- Embed a deterministic protocol `p : Protocol X Y Z` as a trivial `FinitePrivateProtocol` with
constant private coins. -/
@[expose] noncomputable def ofProtocol (p : Protocol X Y Z) : FinitePrivateProtocol X Y Z where
  aliceCoins := 1
  bobCoins := 1
  rhoA := PMF.pure 0
  rhoB := PMF.pure 0
  proto := p.comap Prod.fst Prod.fst

/-- Joint law of inputs `(x, y) ~ μ` together with independent private coins `(rA, rB)`. -/
noncomputable def inputLaw (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    PMF ((X × Fin P.aliceCoins) × (Y × Fin P.bobCoins)) :=
  μ.bind fun xy => P.rhoA.bind fun rA => P.rhoB.map fun rB => ((xy.1, rA), (xy.2, rB))

theorem inputLaw_apply (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y))
    (x : X) (rA : Fin P.aliceCoins) (y : Y) (rB : Fin P.bobCoins) :
    P.inputLaw μ ((x, rA), (y, rB)) = μ (x, y) * P.rhoA rA * P.rhoB rB := by
  classical
  rw [inputLaw, PMF.bind_apply, tsum_eq_single (x, y)]
  · rw [PMF.bind_apply, tsum_eq_single rA]
    · rw [PMF.map_apply, tsum_eq_single rB]
      · simp [mul_assoc]
      · intro rB' hrB'
        simp [Ne.symm hrB']
    · intro rA' hrA'
      have hz : (P.rhoB.map fun rB' => ((x, rA'), (y, rB'))) ((x, rA), (y, rB)) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
        intro rB'
        simp [Ne.symm hrA']
      rw [hz, mul_zero]
  · intro xy' hxy'
    have hz : (P.rhoA.bind fun rA' => P.rhoB.map fun rB' => ((xy'.1, rA'), (xy'.2, rB')))
        ((x, rA), (y, rB)) = 0 := by
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr]
      intro rA'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro rB'
      rw [ite_eq_right]
      intro heq
      exact hxy' (Prod.ext (congrArg (fun t => t.1.1) heq).symm
        (congrArg (fun t => t.2.1) heq).symm)
    rw [hz, mul_zero]

/-- Joint law of Alice's input, Bob's input, and the leaf reached by `P`. -/
noncomputable def transcriptLaw (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    PMF (X × Y × Fin P.proto.leafCount) :=
  (P.inputLaw μ).map fun (u, v) => (u.1, v.1, P.proto.leaf u v)

theorem transcriptLaw_eq (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    P.transcriptLaw μ = (P.inputLaw μ).map fun (u, v) => (u.1, v.1, P.proto.leaf u v) := by
  rw [transcriptLaw]

theorem map_transcriptLaw (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    (P.transcriptLaw μ).map (fun (x, y, _) => (x, y)) = μ := by
  simp only [transcriptLaw, inputLaw, PMF.map_comp, PMF.map_bind, Function.comp_def]
  have h1 (xy : X × Y) : (P.rhoA.bind fun _ => P.rhoB.map fun _ => xy) = PMF.pure xy := by
    have h2 : (fun _ : Fin P.aliceCoins => P.rhoB.map fun _ => xy) = fun _ => PMF.pure xy :=
      funext fun _ => PMF.map_const P.rhoB xy
    rw [h2, PMF.bind_const]
  simp_rw [h1]
  exact PMF.bind_pure μ

/-- Error mass (in `ℝ≥0∞`) of `P` on inputs `(x, y)` relative to relation `R`. -/
noncomputable def errorMass (P : FinitePrivateProtocol X Y Z) (R : X → Y → Z → Prop)
    (x : X) (y : Y) : ℝ≥0∞ :=
  (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
    {r | ¬ R x y (P.proto.run (x, r.1) (y, r.2))}

theorem errorMass_eq (P : FinitePrivateProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) :
    P.errorMass R x y =
      (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
        {r | ¬ R x y (P.proto.run (x, r.1) (y, r.2))} := by
  rw [errorMass]

theorem errorMass_le_one (P : FinitePrivateProtocol X Y Z) (R : X → Y → Z → Prop)
    (x : X) (y : Y) : P.errorMass R x y ≤ 1 := by
  rw [errorMass]
  have hle : (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
        {r | ¬ R x y (P.proto.run (x, r.1) (y, r.2))} ≤
      (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure Set.univ :=
    MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
  refine hle.trans_eq ?_
  rw [PMF.toOuterMeasure_apply]
  simpa only [Set.indicator_univ] using (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).tsum_coe

open Classical in
theorem errorMass_eq_tsum (P : FinitePrivateProtocol X Y Z) (R : X → Y → Z → Prop)
    (x : X) (y : Y) :
    P.errorMass R x y =
      ∑ rA : Fin P.aliceCoins, ∑ rB : Fin P.bobCoins,
        if ¬ R x y (P.proto.run (x, rA) (y, rB)) then P.rhoA rA * P.rhoB rB else 0 := by
  rw [errorMass, toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun rB _ => ?_
  rw [bind_map_prodMk_apply]
  by_cases h : ¬ R x y (P.proto.run (x, rA) (y, rB))
  · have hmem : (rA, rB) ∈ {r : Fin P.aliceCoins × Fin P.bobCoins |
        ¬ R x y (P.proto.run (x, r.1) (y, r.2))} := h
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ite_eq_left h]
  · have hnot : (rA, rB) ∉ {r : Fin P.aliceCoins × Fin P.bobCoins |
        ¬ R x y (P.proto.run (x, r.1) (y, r.2))} := h
    rw [Set.indicator_of_notMem hnot, mul_zero, ite_eq_right h]

open Classical in
theorem errorMass_ofProtocol (p : Protocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) :
    (ofProtocol p).errorMass R x y = if R x y (p.run x y) then 0 else 1 := by
  rw [errorMass_eq_tsum]
  change ∑ rA : Fin 1, ∑ rB : Fin 1,
      (if ¬ R x y ((p.comap Prod.fst Prod.fst).run (x, rA) (y, rB))
        then PMF.pure (0 : Fin 1) rA * PMF.pure (0 : Fin 1) rB else 0) = _
  simp only [Fin.sum_univ_one, PMF.pure_apply_self, one_mul, Protocol.run_comap]
  by_cases h : R x y (p.run x y) <;> simp [h]

private theorem leaf_comap_val {U V U' V' : Type*} (f : U' → U) (g : V' → V)
    (p : Protocol U V Z) (u : U') (v : V') :
    ((p.comap f g).leaf u v).val = (p.leaf (f u) (g v)).val := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.comap, Protocol.leaf_alice]
    cases send (f u) <;> simp [ih₀, ih₁, Protocol.leafCount_comap]
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.comap, Protocol.leaf_bob]
    cases send (g v) <;> simp [ih₀, ih₁, Protocol.leafCount_comap]

private theorem leaf_map_val (g : Z → Z') (p : Protocol X Y Z) (x : X) (y : Y) :
    ((p.map g).leaf x y).val = (p.leaf x y).val := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.map, Protocol.leaf_alice]
    cases send x <;> simp [ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.map, Protocol.leaf_bob]
    cases send y <;> simp [ih₀, ih₁]

theorem transcriptLaw_ofProtocol (p : Protocol X Y Z) (μ : PMF (X × Y)) :
    (ofProtocol p).transcriptLaw μ =
      (p.transcriptLaw μ).map fun (x, y, t) =>
        (x, y, Fin.cast (Protocol.leafCount_comap Prod.fst Prod.fst p).symm t) := by
  dsimp only [transcriptLaw, inputLaw, ofProtocol]
  rw [Protocol.transcriptLaw_eq]
  simp only [PMF.map_bind, PMF.map_comp, PMF.pure_bind, Function.comp_def]
  have hmap_pure (xy : X × Y) :
      ((PMF.pure (0 : Fin 1)).map fun rB =>
        (xy.1, xy.2, (p.comap Prod.fst Prod.fst).leaf (xy.1, (0 : Fin 1)) (xy.2, rB))) =
      PMF.pure (xy.1, xy.2,
        Fin.cast (Protocol.leafCount_comap Prod.fst Prod.fst p).symm (p.leaf xy.1 xy.2)) := by
    have hleaf : (p.comap Prod.fst Prod.fst).leaf (xy.1, (0 : Fin 1)) (xy.2, (0 : Fin 1)) =
        Fin.cast (Protocol.leafCount_comap Prod.fst Prod.fst p).symm (p.leaf xy.1 xy.2) := by
      ext
      exact leaf_comap_val Prod.fst Prod.fst p (xy.1, (0 : Fin 1)) (xy.2, (0 : Fin 1))
    rw [PMF.map, PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl hleaf))
  exact congrArg μ.bind (funext hmap_pure)

theorem internalInfoCost_ofProtocol [Finite X] [Finite Y] (p : Protocol X Y Z)
    (μ : PMF (X × Y)) :
    Communication.internalInfoCost ((ofProtocol p).transcriptLaw μ) =
      Communication.internalInfoCost (p.transcriptLaw μ) := by
  rw [transcriptLaw_ofProtocol]
  have hid : p.transcriptLaw μ = (p.transcriptLaw μ).map fun q => (q.1, q.2.1, q.2.2) :=
    (PMF.map_id _).symm
  conv_rhs => rw [hid]
  exact internalInfoCost_map_congr (p.transcriptLaw μ) (fun q => q.1) (fun q => q.2.1)
    (Fin.cast_injective _) (fun _ _ => rfl)

theorem externalInfoCost_ofProtocol [Finite X] [Finite Y] (p : Protocol X Y Z)
    (μ : PMF (X × Y)) :
    Communication.externalInfoCost ((ofProtocol p).transcriptLaw μ) =
      Communication.externalInfoCost (p.transcriptLaw μ) := by
  rw [transcriptLaw_ofProtocol]
  have hid : p.transcriptLaw μ = (p.transcriptLaw μ).map fun q => (q.1, q.2.1, q.2.2) :=
    (PMF.map_id _).symm
  conv_rhs => rw [hid]
  exact externalInfoCost_map_congr (p.transcriptLaw μ) (fun q => q.1) (fun q => q.2.1)
    (Fin.cast_injective _) (fun _ _ => rfl)

theorem errorMass_ofFinite {ΩA ΩB : Type*} [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    (ofFinite ρA ρB p).errorMass R x y =
      (ρA.bind fun rA => ρB.map (rA, ·)).toOuterMeasure
        {r | ¬ R x y (p.run (x, r.1) (y, r.2))} := by
  classical
  let := Fintype.ofFinite ΩA
  let := Fintype.ofFinite ΩB
  let eA := Fintype.equivFin ΩA
  let eB := Fintype.equivFin ΩB
  rw [errorMass_eq_tsum, toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype, Fintype.sum_prod_type]
  change ∑ rA : Fin (Fintype.card ΩA), ∑ rB : Fin (Fintype.card ΩB),
      (if ¬ R x y ((p.comap (Prod.map id eA.symm) (Prod.map id eB.symm)).run (x, rA) (y, rB))
        then (ρA.map eA) rA * (ρB.map eB) rB else 0) = _
  rw [← Equiv.sum_comp eA]
  refine Finset.sum_congr rfl fun rA _ => ?_
  rw [← Equiv.sum_comp eB]
  refine Finset.sum_congr rfl fun rB _ => ?_
  simp only [Protocol.run_comap, Prod.map_apply, id_eq, Equiv.symm_apply_apply,
    map_apply_of_injective _ eA.injective, map_apply_of_injective _ eB.injective,
    bind_map_prodMk_apply]
  by_cases h : ¬ R x y (p.run (x, rA) (y, rB))
  · have hmem : (rA, rB) ∈ {r : ΩA × ΩB | ¬ R x y (p.run (x, r.1) (y, r.2))} := h
    rw [ite_eq_left h, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  · have hnot : (rA, rB) ∉ {r : ΩA × ΩB | ¬ R x y (p.run (x, r.1) (y, r.2))} := h
    rw [ite_eq_right h, Set.indicator_of_notMem hnot, mul_zero]

private theorem transcriptLaw_ofFinite_eq {ΩA ΩB : Type*} [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z) (μ : PMF (X × Y)) :
    let := Fintype.ofFinite ΩA
    let := Fintype.ofFinite ΩB
    let eA := Fintype.equivFin ΩA
    let eB := Fintype.equivFin ΩB
    (ofFinite ρA ρB p).transcriptLaw μ =
      ((μ.bind fun xy => ρA.bind fun rA => ρB.map fun rB =>
        (xy.1, xy.2, p.leaf (xy.1, rA) (xy.2, rB))).map fun (x, y, t) =>
          (x, y, Fin.cast
            (Protocol.leafCount_comap (Prod.map id eA.symm) (Prod.map id eB.symm) p).symm t)) := by
  let := Fintype.ofFinite ΩA
  let := Fintype.ofFinite ΩB
  let eA := Fintype.equivFin ΩA
  let eB := Fintype.equivFin ΩB
  dsimp only
  change ((μ.bind fun xy => (ρA.map eA).bind fun rA =>
      (ρB.map eB).map fun rB => ((xy.1, rA), (xy.2, rB))).map
    fun uv => (uv.1.1, uv.2.1,
      (p.comap (Prod.map id eA.symm) (Prod.map id eB.symm)).leaf uv.1 uv.2)) = _
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg μ.bind (funext fun xy => congrArg ρA.bind (funext fun rA =>
    congrArg (fun f => ρB.map f) (funext fun rB => ?_)))
  refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
  exact (leaf_comap_val (Prod.map id eA.symm) (Prod.map id eB.symm) p
    (xy.1, eA rA) (xy.2, eB rB)).trans
    (by simp only [Prod.map_apply, id_eq, Equiv.symm_apply_apply]; rfl)

theorem internalInfoCost_ofFinite [Finite X] [Finite Y] {ΩA ΩB : Type*}
    [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z) (μ : PMF (X × Y)) :
    Communication.internalInfoCost ((ofFinite ρA ρB p).transcriptLaw μ) =
      Communication.internalInfoCost
        ((μ.bind fun xy => ρA.bind fun rA => ρB.map fun rB =>
          (xy.1, xy.2, p.leaf (xy.1, rA) (xy.2, rB)))) := by
  let := Fintype.ofFinite ΩA
  let := Fintype.ofFinite ΩB
  let eA := Fintype.equivFin ΩA
  let eB := Fintype.equivFin ΩB
  set law := μ.bind fun xy => ρA.bind fun rA => ρB.map fun rB =>
    (xy.1, xy.2, p.leaf (xy.1, rA) (xy.2, rB))
  have htr := transcriptLaw_ofFinite_eq ρA ρB p μ
  dsimp only at htr
  rw [htr]
  have hid : law = law.map fun q => (q.1, q.2.1, q.2.2) := (PMF.map_id _).symm
  conv_rhs => rw [hid]
  exact internalInfoCost_map_congr law (fun q => q.1) (fun q => q.2.1)
    (e := Fin.cast (Protocol.leafCount_comap (Prod.map id eA.symm) (Prod.map id eB.symm) p).symm)
    (Fin.cast_injective _) (fun _ _ => rfl)

theorem externalInfoCost_ofFinite [Finite X] [Finite Y] {ΩA ΩB : Type*}
    [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z) (μ : PMF (X × Y)) :
    Communication.externalInfoCost ((ofFinite ρA ρB p).transcriptLaw μ) =
      Communication.externalInfoCost
        ((μ.bind fun xy => ρA.bind fun rA => ρB.map fun rB =>
          (xy.1, xy.2, p.leaf (xy.1, rA) (xy.2, rB)))) := by
  let := Fintype.ofFinite ΩA
  let := Fintype.ofFinite ΩB
  let eA := Fintype.equivFin ΩA
  let eB := Fintype.equivFin ΩB
  set law := μ.bind fun xy => ρA.bind fun rA => ρB.map fun rB =>
    (xy.1, xy.2, p.leaf (xy.1, rA) (xy.2, rB))
  have htr := transcriptLaw_ofFinite_eq ρA ρB p μ
  dsimp only at htr
  rw [htr]
  have hid : law = law.map fun q => (q.1, q.2.1, q.2.2) := (PMF.map_id _).symm
  conv_rhs => rw [hid]
  exact externalInfoCost_map_congr law (fun q => q.1) (fun q => q.2.1)
    (e := Fin.cast (Protocol.leafCount_comap (Prod.map id eA.symm) (Prod.map id eB.symm) p).symm)
    (Fin.cast_injective _) (fun _ _ => rfl)

/-- On any product input distribution `μX ×ˢ μY`, every `FinitePrivateProtocol` has equal internal
and external information costs (since leaf rectangles preserve conditional independence of `X` and
`Y` given the leaf `T`, so `I(X; Y | T) = 0`). -/
theorem internalInfoCost_eq_externalInfoCost_of_prod [Finite X] [Finite Y]
    (P : FinitePrivateProtocol X Y Z) (μX : PMF X) (μY : PMF Y) :
    Communication.internalInfoCost (P.transcriptLaw (μX.bind fun x => μY.map (x, ·))) =
      Communication.externalInfoCost (P.transcriptLaw (μX.bind fun x => μY.map (x, ·))) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let μ := μX.bind fun x => μY.map (x, ·)
  have hsub := externalInfoCost_sub_internalInfoCost (P.transcriptLaw μ)
  have hXY : mutualInfo ((P.transcriptLaw μ).map fun (x, y, _) => (x, y)) = 0 := by
    rw [map_transcriptLaw]
    exact mutualInfo_bind_map_prodMk μX μY
  have hXYT : condMutualInfo ((P.transcriptLaw μ).map fun (x, y, t) => (t, x, y)) = 0 := by
    refine condMutualInfo_eq_zero_of_apply_eq_mul _
      (fun t x => μX x * ∑ rA : Fin P.aliceCoins,
        if (x, rA) ∈ P.proto.leafAlice t then P.rhoA rA else 0)
      (fun t y => μY y * ∑ rB : Fin P.bobCoins,
        if (y, rB) ∈ P.proto.leafBob t then P.rhoB rB else 0)
      fun t x y => ?_
    rw [transcriptLaw, PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [Function.comp_def]
    have hsum : ∑ u : X × Fin P.aliceCoins, ∑ v : Y × Fin P.bobCoins,
        (if (t, x, y) = (P.proto.leaf u v, u.1, v.1) then P.inputLaw μ (u, v) else 0) =
        ∑ rA : Fin P.aliceCoins, ∑ rB : Fin P.bobCoins,
          (if (x, rA) ∈ P.proto.leafAlice t then μX x * P.rhoA rA else 0) *
          (if (y, rB) ∈ P.proto.leafBob t then μY y * P.rhoB rB else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun rA _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
        · refine Finset.sum_congr rfl fun rB _ => ?_
          rw [P.inputLaw_apply, bind_map_prodMk_apply]
          by_cases hA : (x, rA) ∈ P.proto.leafAlice t
          · by_cases hB : (y, rB) ∈ P.proto.leafBob t
            · have hl : P.proto.leaf (x, rA) (y, rB) = t := Protocol.leaf_eq_iff.mpr ⟨hA, hB⟩
              simp only [hl, ↓reduceIte, hA, hB]
              ring
            · have hl : P.proto.leaf (x, rA) (y, rB) ≠ t :=
                fun h => hB (Protocol.leaf_eq_iff.mp h).2
              simp only [Prod.mk.injEq, and_true, hA, hB, ↓reduceIte, mul_zero]
              rw [ite_eq_right (fun h => hl h.symm)]
          · have hl : P.proto.leaf (x, rA) (y, rB) ≠ t := fun h => hA (Protocol.leaf_eq_iff.mp h).1
            simp only [Prod.mk.injEq, and_true, hA, ↓reduceIte, zero_mul]
            rw [ite_eq_right (fun h => hl h.symm)]
        · intro y' _ hy'
          refine Finset.sum_eq_zero fun rB _ => ?_
          rw [ite_eq_right]
          intro h
          exact hy' (congrArg (fun q => q.2.2) h).symm
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun rA _ => Finset.sum_eq_zero fun v _ => ?_
        rw [ite_eq_right]
        intro h
        exact hx' (congrArg (fun q => q.2.1) h).symm
      · intro hx; exact absurd (Finset.mem_univ x) hx
    trans (∑ rA : Fin P.aliceCoins, ∑ rB : Fin P.bobCoins,
        (if (x, rA) ∈ P.proto.leafAlice t then μX x * P.rhoA rA else 0) *
        (if (y, rB) ∈ P.proto.leafBob t then μY y * P.rhoB rB else 0))
    · convert hsum
    rw [← Finset.sum_mul_sum]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rA _ => by split_ifs <;> simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rB _ => by split_ifs <;> simp
  linarith

end FinitePrivateProtocol

namespace MixedProtocol

/-- Probability that mixed protocol `π` outputs an answer not related to `(x, y)` by `R`. -/
noncomputable def errorProb (π : MixedProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) : ℝ :=
  (∑' P, π P * P.errorMass R x y).toReal

theorem errorProb_eq (π : MixedProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) :
    π.errorProb R x y = (∑' P, π P * P.errorMass R x y).toReal := by
  rw [errorProb]

/-- Mixed protocol `π` solves `R` on `A × B` with worst-case error at most `ε`. -/
@[expose] def Solves (π : MixedProtocol X Y Z) (ε : ℝ) (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, π.errorProb R x y ≤ ε

@[simp] theorem solves_iff {π : MixedProtocol X Y Z} {ε : ℝ} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} :
    π.Solves ε R A B ↔ ∀ x ∈ A, ∀ y ∈ B, π.errorProb R x y ≤ ε :=
  Iff.rfl

/-- Internal information cost of a mixed protocol `π` on input distribution `μ`. -/
noncomputable def internalInfoCost [Finite X] [Finite Y] (π : MixedProtocol X Y Z)
    (μ : PMF (X × Y)) : ℝ≥0∞ :=
  ∑' P, π P * ENNReal.ofReal (Communication.internalInfoCost (P.transcriptLaw μ))

theorem internalInfoCost_eq [Finite X] [Finite Y] (π : MixedProtocol X Y Z) (μ : PMF (X × Y)) :
    π.internalInfoCost μ =
      ∑' P, π P * ENNReal.ofReal (Communication.internalInfoCost (P.transcriptLaw μ)) := by
  rw [internalInfoCost]

/-- External information cost of a mixed protocol `π` on input distribution `μ`. -/
noncomputable def externalInfoCost [Finite X] [Finite Y] (π : MixedProtocol X Y Z)
    (μ : PMF (X × Y)) : ℝ≥0∞ :=
  ∑' P, π P * ENNReal.ofReal (Communication.externalInfoCost (P.transcriptLaw μ))

theorem externalInfoCost_eq [Finite X] [Finite Y] (π : MixedProtocol X Y Z) (μ : PMF (X × Y)) :
    π.externalInfoCost μ =
      ∑' P, π P * ENNReal.ofReal (Communication.externalInfoCost (P.transcriptLaw μ)) := by
  rw [externalInfoCost]

/-- **Mixed internal information complexity** `IC^{mix}_{μ, ε}(R)` [BravermanRao2011]: the least
internal information cost of a mixed public+private-coin protocol solving `R` on `A × B` with
worst-case error `≤ ε`, or `⊤` if none exists. -/
noncomputable def infoComplexity [Finite X] [Finite Y]
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y)) : ℝ≥0∞ :=
  ⨅ π : {π : MixedProtocol X Y Z // π.Solves ε R A B}, π.val.internalInfoCost μ

/-- **Mixed external information complexity** `IC^{mix, ext}_{μ, ε}(R)`. -/
noncomputable def externalInfoComplexity [Finite X] [Finite Y]
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y)) : ℝ≥0∞ :=
  ⨅ π : {π : MixedProtocol X Y Z // π.Solves ε R A B}, π.val.externalInfoCost μ

theorem infoComplexity_le_internalInfoCost [Finite X] [Finite Y] {π : MixedProtocol X Y Z}
    {ε : ℝ} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} (h : π.Solves ε R A B)
    (μ : PMF (X × Y)) : infoComplexity ε R A B μ ≤ π.internalInfoCost μ :=
  iInf_le (fun π : {π : MixedProtocol X Y Z // π.Solves ε R A B} => π.val.internalInfoCost μ) ⟨π, h⟩

theorem le_infoComplexity_iff [Finite X] [Finite Y] {c : ℝ≥0∞} {ε : ℝ}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} {μ : PMF (X × Y)} :
    c ≤ infoComplexity ε R A B μ ↔
      ∀ π : MixedProtocol X Y Z, π.Solves ε R A B → c ≤ π.internalInfoCost μ := by
  simp only [infoComplexity, le_iInf_iff, Subtype.forall]

theorem externalInfoComplexity_le_externalInfoCost [Finite X] [Finite Y] {π : MixedProtocol X Y Z}
    {ε : ℝ} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} (h : π.Solves ε R A B)
    (μ : PMF (X × Y)) : externalInfoComplexity ε R A B μ ≤ π.externalInfoCost μ :=
  iInf_le (fun π : {π : MixedProtocol X Y Z // π.Solves ε R A B} => π.val.externalInfoCost μ) ⟨π, h⟩

theorem le_externalInfoComplexity_iff [Finite X] [Finite Y] {c : ℝ≥0∞} {ε : ℝ}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} {μ : PMF (X × Y)} :
    c ≤ externalInfoComplexity ε R A B μ ↔
      ∀ π : MixedProtocol X Y Z, π.Solves ε R A B → c ≤ π.externalInfoCost μ := by
  simp only [externalInfoComplexity, le_iInf_iff, Subtype.forall]

/-- Embed a `PublicCoin` protocol into `MixedProtocol` by giving each player trivial private coins.
-/
@[expose] noncomputable def ofPublicCoin (π : PublicCoin X Y Z) : MixedProtocol X Y Z :=
  π.map FinitePrivateProtocol.ofProtocol

theorem errorProb_ofPublicCoin (π : PublicCoin X Y Z) (R : X → Y → Z → Prop)
    (x : X) (y : Y) :
    (ofPublicCoin π).errorProb R x y = π.errorProb R x y := by
  classical
  rw [errorProb, ofPublicCoin, tsum_map_mul]
  simp_rw [FinitePrivateProtocol.errorMass_ofProtocol]
  rw [PublicCoin.errorProb, PMF.errorProb, toOuterMeasure_eq_tsum_mul_indicator]
  congr 1
  refine tsum_congr fun p => ?_
  by_cases h : R x y (p.run x y)
  · have hnot : p ∉ {q : Protocol X Y Z | ¬ R x y (q.run x y)} := by simp [h]
    rw [ite_eq_left h, mul_zero, Set.indicator_of_notMem hnot, mul_zero]
  · have hmem : p ∈ {q : Protocol X Y Z | ¬ R x y (q.run x y)} := h
    rw [ite_eq_right h, mul_one, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]

theorem solves_ofPublicCoin {π : PublicCoin X Y Z} {ε : ℝ} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} (h : π.Solves ε R A B) : (ofPublicCoin π).Solves ε R A B :=
  fun x hx y hy => (errorProb_ofPublicCoin π R x y).trans_le (h x hx y hy)

theorem internalInfoCost_ofPublicCoin [Finite X] [Finite Y] (π : PublicCoin X Y Z)
    (μ : PMF (X × Y)) : (ofPublicCoin π).internalInfoCost μ = π.internalInfoCost μ := by
  rw [internalInfoCost, ofPublicCoin, tsum_map_mul, PublicCoin.internalInfoCost_eq]
  exact tsum_congr fun p => by rw [FinitePrivateProtocol.internalInfoCost_ofProtocol]

theorem externalInfoCost_ofPublicCoin [Finite X] [Finite Y] (π : PublicCoin X Y Z)
    (μ : PMF (X × Y)) : (ofPublicCoin π).externalInfoCost μ = π.externalInfoCost μ := by
  rw [externalInfoCost, ofPublicCoin, tsum_map_mul, PublicCoin.externalInfoCost_eq]
  exact tsum_congr fun p => by rw [FinitePrivateProtocol.externalInfoCost_ofProtocol]

/-- Mixed information complexity is at most `PublicCoin.infoComplexity`. -/
theorem infoComplexity_le_publicCoin [Finite X] [Finite Y]
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y)) :
    infoComplexity ε R A B μ ≤ PublicCoin.infoComplexity ε R A B μ :=
  PublicCoin.le_infoComplexity_iff.mpr fun π hπ =>
    (infoComplexity_le_internalInfoCost (solves_ofPublicCoin hπ) μ).trans_eq
      (internalInfoCost_ofPublicCoin π μ)

/-- Mixed information complexity is at most `PublicCoin.ecomplexity`. -/
theorem infoComplexity_le_ecomplexity [Finite X] [Finite Y]
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y)) :
    infoComplexity ε R A B μ ≤ PublicCoin.ecomplexity ε R A B :=
  (infoComplexity_le_publicCoin ε R A B μ).trans
    (PublicCoin.infoComplexity_le_ecomplexity ε R A B μ)

/-- On any product input distribution `μX ×ˢ μY`, mixed external information complexity equals
mixed internal information complexity. -/
theorem externalInfoComplexity_eq_infoComplexity_of_prod [Finite X] [Finite Y]
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μX : PMF X) (μY : PMF Y) :
    externalInfoComplexity ε R A B (μX.bind fun x => μY.map (x, ·)) =
      infoComplexity ε R A B (μX.bind fun x => μY.map (x, ·)) := by
  refine iInf_congr fun ⟨π, _⟩ => ?_
  rw [externalInfoCost, internalInfoCost]
  exact tsum_congr fun P => by rw [P.internalInfoCost_eq_externalInfoCost_of_prod μX μY]

/-- Zero-error mixed soundness holds iff every supported private-coin execution succeeds on
`A × B`. -/
theorem solves_zero_iff {π : MixedProtocol X Y Z} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} :
    π.Solves 0 R A B ↔
      ∀ x ∈ A, ∀ y ∈ B, ∀ P ∈ π.support, ∀ rA ∈ P.rhoA.support, ∀ rB ∈ P.rhoB.support,
        R x y (P.proto.run (x, rA) (y, rB)) := by
  have hle_top (x : X) (y : Y) : (∑' P, π P * P.errorMass R x y) ≠ ⊤ := by
    have h1 : ∑' P, π P * P.errorMass R x y ≤ ∑' P, π P * 1 :=
      tsum_le_tsum fun P => mul_le_mul_of_nonneg_left (P.errorMass_le_one R x y) zero_le
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at h1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
  constructor
  · intro h x hx y hy P hP rA hrA rB hrB
    have h0 : (∑' Q, π Q * Q.errorMass R x y).toReal = 0 :=
      le_antisymm (h x hx y hy) ENNReal.toReal_nonneg
    have hsum0 : ∑' Q, π Q * Q.errorMass R x y = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (hle_top x y)
    have hP0 : π P * P.errorMass R x y = 0 := (tsum_eq_zero_iff.mp hsum0) P
    have hem0 : P.errorMass R x y = 0 := (mul_eq_zero.mp hP0).resolve_left hP
    rw [P.errorMass_eq_tsum, Finset.sum_eq_zero_iff] at hem0
    have hrA0 := Finset.sum_eq_zero_iff.mp (hem0 rA (Finset.mem_univ _)) rB (Finset.mem_univ _)
    by_contra hnot
    rw [ite_eq_left hnot] at hrA0
    exact (mul_ne_zero hrA hrB) hrA0
  · intro h x hx y hy
    rw [errorProb]
    have hsum0 : ∑' P, π P * P.errorMass R x y = 0 := by
      refine tsum_eq_zero_iff.mpr fun P => ?_
      by_cases hP : P ∈ π.support
      · suffices P.errorMass R x y = 0 by rw [this, mul_zero]
        rw [P.errorMass_eq_tsum]
        refine Finset.sum_eq_zero fun rA _ => Finset.sum_eq_zero fun rB _ => ?_
        by_cases hrA : rA ∈ P.rhoA.support
        · by_cases hrB : rB ∈ P.rhoB.support
          · rw [ite_eq_right (not_not.mpr (h x hx y hy P hP rA hrA rB hrB))]
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hrB, mul_zero, ite_self]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hrA, zero_mul, ite_self]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hP, zero_mul]
    rw [hsum0, ENNReal.toReal_zero]

end MixedProtocol

end MixedProtocols

/-! ### Section 3: External and internal information-cost superadditivity on `piProd μ` -/

section Superadditivity

/-- Prefix coordinates `< i` of a `k`-tuple. -/
private def prefixAt {k : ℕ} {α : Type*} (i : Fin k) (x : Fin k → α) : {j : Fin k // j < i} → α :=
  fun j => x j.val

/-- Suffix coordinates `> i` of a `k`-tuple. -/
private def suffixAt {k : ℕ} {α : Type*} (i : Fin k) (x : Fin k → α) : {j : Fin k // i < j} → α :=
  fun j => x j.val

/-- Splice prefix `< i`, coordinate `i`, and suffix `> i` back into a `k`-tuple. -/
private def spliceCoord {k : ℕ} {α : Type*} (i : Fin k)
    (pre : {j : Fin k // j < i} → α) (mid : α) (suf : {j : Fin k // i < j} → α) :
    Fin k → α := fun j =>
  if hlt : j < i then pre ⟨j, hlt⟩
  else if hgt : i < j then suf ⟨j, hgt⟩
  else mid

private theorem spliceCoord_self {k : ℕ} {α : Type*} (i : Fin k)
    (pre : {j : Fin k // j < i} → α) (mid : α) (suf : {j : Fin k // i < j} → α) :
    spliceCoord i pre mid suf i = mid := by
  simp [spliceCoord]

private theorem spliceCoord_lt {k : ℕ} {α : Type*} {i j : Fin k} (h : j < i)
    (pre : {j : Fin k // j < i} → α) (mid : α) (suf : {j : Fin k // i < j} → α) :
    spliceCoord i pre mid suf j = pre ⟨j, h⟩ := by
  simp [spliceCoord, h]

private theorem spliceCoord_gt {k : ℕ} {α : Type*} {i j : Fin k} (h : i < j)
    (pre : {j : Fin k // j < i} → α) (mid : α) (suf : {j : Fin k // i < j} → α) :
    spliceCoord i pre mid suf j = suf ⟨j, h⟩ := by
  have hnot : ¬ j < i := not_lt_of_gt h
  simp [spliceCoord, hnot, h]

private theorem spliceCoord_prefix_suffix {k : ℕ} {α : Type*} (i : Fin k) (x : Fin k → α) :
    spliceCoord i (prefixAt i x) (x i) (suffixAt i x) = x := by
  funext j
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · exact spliceCoord_lt hlt _ _ _
  · exact spliceCoord_self j _ _ _
  · exact spliceCoord_gt hgt _ _ _

private def splitCoordEquiv {k : ℕ} (α : Type*) (i : Fin k) :
    (Fin k → α) ≃ ({j : Fin k // j < i} → α) × α × ({j : Fin k // i < j} → α) where
  toFun x := (prefixAt i x, x i, suffixAt i x)
  invFun t := spliceCoord i t.1 t.2.1 t.2.2
  left_inv x := spliceCoord_prefix_suffix i x
  right_inv t := by
    refine Prod.ext (funext fun j => spliceCoord_lt j.property _ _ _)
      (Prod.ext (spliceCoord_self i _ _ _) (funext fun j => spliceCoord_gt j.property _ _ _))

/-- Split a product over `Fin k` at coordinate `i` into `< i`, `= i`, and `> i` factors. -/
private theorem prod_split_coord {k : ℕ} {M : Type*} [CommMonoid M]
    (i : Fin k) (f : Fin k → M) :
    ∏ j : Fin k, f j =
      (∏ j : {j : Fin k // j < i}, f j.val) * f i * (∏ j : {j : Fin k // i < j}, f j.val) := by
  have hpart : (Finset.univ : Finset (Fin k)) =
      (Finset.univ.filter (· < i)) ∪ ({i} ∪ Finset.univ.filter (i < ·)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, true_iff]
    exact lt_trichotomy j i
  have hd1 : Disjoint (Finset.univ.filter (· < i)) ({i} ∪ Finset.univ.filter (i < ·)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton] at hj1 hj2
    rcases hj2 with rfl | hj2
    · exact lt_irrefl _ hj1
    · exact lt_asymm hj1 hj2
  have hd2 : Disjoint ({i} : Finset (Fin k)) (Finset.univ.filter (i < ·)) := by
    rw [Finset.disjoint_singleton_left]
    simp
  rw [hpart, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton, ← mul_assoc]
  congr 1
  · congr 1
    exact Finset.prod_subtype (Finset.univ.filter (· < i)) (fun _ => by simp) f
  · exact Finset.prod_subtype (Finset.univ.filter (i < ·)) (fun _ => by simp) f

/-- Coordinate-`i` marginal transcript law of a deterministic protocol `p` on `piProd μ`. -/
noncomputable def coordMarginalLaw [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    PMF (X × Y × Fin p.leafCount) :=
  (p.transcriptLaw (piProd μ)).map fun (x, y, t) => (x i, y i, t)

theorem coordMarginalLaw_eq [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    coordMarginalLaw p μ i = (p.transcriptLaw (piProd μ)).map fun (x, y, t) => (x i, y i, t) := by
  rw [coordMarginalLaw]

/-- Prefix/suffix-conditioned internal information cost of `p` at coordinate `i`:
`I(T; X_i | W_i, Y_i) + I(T; Y_i | W_i, X_i)` where `W_i = (X_{<i}, Y_{>i})`. -/
noncomputable def condInternalInfoCostPrefixSuffix [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) (i : Fin k) : ℝ :=
  let law := p.transcriptLaw (piProd μ)
  condMutualInfo (law.map fun (x, y, t) => (((prefixAt i x, suffixAt i y), y i), x i, t)) +
  condMutualInfo (law.map fun (x, y, t) => (((prefixAt i x, suffixAt i y), x i), y i, t))

theorem condInternalInfoCostPrefixSuffix_eq [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    condInternalInfoCostPrefixSuffix p μ i =
      condMutualInfo ((p.transcriptLaw (piProd μ)).map fun (x, y, t) =>
        ((((fun j : {j : Fin k // j < i} => x j.val),
          (fun j : {j : Fin k // i < j} => y j.val)), y i), x i, t)) +
      condMutualInfo ((p.transcriptLaw (piProd μ)).map fun (x, y, t) =>
        ((((fun j : {j : Fin k // j < i} => x j.val),
          (fun j : {j : Fin k // i < j} => y j.val)), x i), y i, t)) := by
  rw [condInternalInfoCostPrefixSuffix]
  rfl

/-- Conditioning a conditional mutual information on an additional variable `W` equals the
`W`-average of the conditional mutual informations given `W = w`. -/
private theorem condMutualInfo_map_pair_cond_eq_sum {Ω δ γ α β : Type*}
    [Fintype δ] [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (W : Ω → δ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => ((W ω, C ω), A ω, B ω)) =
      ∑ w : δ, ((ν.map W) w).toReal *
        condMutualInfo ((conditionalSnd (ν.map fun ω => (W ω, ω)) w).map
          fun ω => (C ω, A ω, B ω)) := by
  simp only [condMutualInfo_map, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have eCA : entropy (ν.map fun ω => ((W ω, C ω), A ω)) =
      entropy (ν.map fun ω => (W ω, (C ω, A ω))) :=
    entropy_map_eq_of_comp ν (F := fun ω => (W ω, (C ω, A ω)))
      (e := (Equiv.prodAssoc δ γ α).symm) (Equiv.prodAssoc δ γ α).symm.injective (fun _ _ => rfl)
  have eCB : entropy (ν.map fun ω => ((W ω, C ω), B ω)) =
      entropy (ν.map fun ω => (W ω, (C ω, B ω))) :=
    entropy_map_eq_of_comp ν (F := fun ω => (W ω, (C ω, B ω)))
      (e := (Equiv.prodAssoc δ γ β).symm) (Equiv.prodAssoc δ γ β).symm.injective (fun _ _ => rfl)
  have eCAB : entropy (ν.map fun ω => ((W ω, C ω), A ω, B ω)) =
      entropy (ν.map fun ω => (W ω, (C ω, A ω, B ω))) :=
    entropy_map_eq_of_comp ν (F := fun ω => (W ω, (C ω, A ω, B ω)))
      (e := (Equiv.prodAssoc δ γ (α × β)).symm)
      (Equiv.prodAssoc δ γ (α × β)).symm.injective (fun _ _ => rfl)
  rw [eCA, eCB, eCAB,
    entropy_map_prodMk_eq_add_sum ν W (fun ω => (C ω, A ω)),
    entropy_map_prodMk_eq_add_sum ν W (fun ω => (C ω, B ω)),
    entropy_map_prodMk_eq_add_sum ν W (fun ω => (C ω, A ω, B ω)),
    entropy_map_prodMk_eq_add_sum ν W C]
  ring

/-- Dropping a conditioning variable `M` that is conditionally independent of `A` given `C` cannot
increase `I(A; B | C)`: if `I(A; M | C) = 0`, then `I(A; B | C) ≤ I(A; B | (C, M))`. -/
private theorem condMutualInfo_le_cond_pair_of_indep {Ω γ δ α β : Type*}
    [Finite γ] [Finite δ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (M : Ω → δ) (A : Ω → α) (B : Ω → β)
    (hind : condMutualInfo (ν.map fun ω => (C ω, A ω, M ω)) = 0) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω => ((C ω, M ω), A ω, B ω)) := by
  have h1 := condMutualInfo_map_prodMk_right_eq_add ν C A M B
  have h2 := condMutualInfo_map_prodMk_right_eq_add ν C A B M
  have hswap : condMutualInfo (ν.map fun ω => (C ω, A ω, (M ω, B ω))) =
      condMutualInfo (ν.map fun ω => (C ω, A ω, (B ω, M ω))) :=
    condMutualInfo_map_congr ν C A (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)
  have hnn := condMutualInfo_nonneg (ν.map fun ω => ((C ω, B ω), A ω, M ω))
  linarith

/-- Prefix projection of a `k`-tuple onto indices `< m`. -/
private def prefixUpTo {k : ℕ} {α : Type*} (m : ℕ) (x : Fin k → α) :
    {j : Fin k // j.val < m} → α := fun j => x j.val

/-- Chain rule for `I(X; T | C)` across the coordinates `0, 1, ..., k - 1`. -/
private theorem condMutualInfo_pi_eq_sum {Ω γ α β : Type*} {k : ℕ}
    [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (Xfn : Ω → Fin k → α) (T : Ω → β) :
    condMutualInfo (ν.map fun ω => (C ω, Xfn ω, T ω)) =
      ∑ i : Fin k, condMutualInfo (ν.map fun ω => ((C ω, prefixAt i (Xfn ω)), Xfn ω i, T ω)) := by
  have hstep : ∀ (m : ℕ) (hm : m ≤ k),
      condMutualInfo (ν.map fun ω => (C ω, prefixUpTo m (Xfn ω), T ω)) =
        ∑ j : Fin m, condMutualInfo
          (ν.map fun ω => ((C ω, prefixAt ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ (Xfn ω)),
            Xfn ω ⟨j.val, lt_of_lt_of_le j.isLt hm⟩, T ω)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hdet : ∀ ω ∈ ν.support,
          prefixUpTo 0 (Xfn ω) = fun j => absurd j.property (Nat.not_lt_zero _) :=
        fun ω _ => funext fun j => absurd j.property (Nat.not_lt_zero _)
      rw [condMutualInfo_map_swap]
      exact condMutualInfo_map_eq_zero_of_determined ν C T (fun ω => prefixUpTo 0 (Xfn ω))
        (fun _ j => absurd j.property (Nat.not_lt_zero _)) hdet
    | succ m ih =>
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      let i : Fin k := ⟨m, hm⟩
      let eSplit : ({j : Fin k // j.val < m + 1} → α) ≃
          ({j : Fin k // j.val < m} → α) × α :=
        { toFun := fun f => (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.property⟩, f ⟨i,
            Nat.lt_succ_self m⟩)
          invFun := fun p j =>
            if hlt : j.val.val < m then p.1 ⟨j.val, hlt⟩ else p.2
          left_inv := fun f => funext fun j => by
            by_cases hlt : j.val.val < m
            · simp [hlt]
            · have hlt2 : j.val.val < m + 1 := j.property
              have heq : j.val = i := Fin.ext (by change j.val.val = m; omega)
              have hj : j = ⟨i, Nat.lt_succ_self m⟩ := Subtype.ext heq
              subst hj
              simp [i]
          right_inv := fun p => Prod.ext
            (funext fun j => by simp [j.property])
            (by simp [i]) }
      have hcong : condMutualInfo (ν.map fun ω => (C ω, prefixUpTo (m + 1) (Xfn ω), T ω)) =
          condMutualInfo (ν.map fun ω => (C ω, (prefixUpTo m (Xfn ω), Xfn ω i), T ω)) := by
        rw [condMutualInfo_map_swap,
          condMutualInfo_map_swap (A := fun ω => (prefixUpTo m (Xfn ω), Xfn ω i))]
        exact (condMutualInfo_map_congr ν C T (e := eSplit) eSplit.injective
          (fun _ _ => rfl)).symm
      rw [hcong, condMutualInfo_map_prodMk_left_eq_add, ih hm', Fin.sum_univ_castSucc]
      rfl
  let eAll : ({j : Fin k // j.val < k} → α) ≃ (Fin k → α) :=
    { toFun := fun f j => f ⟨j, j.isLt⟩
      invFun := fun f j => f j.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htop := hstep k le_rfl
  rw [condMutualInfo_map_swap,
    ← condMutualInfo_map_congr ν C T (T := fun ω => prefixUpTo k (Xfn ω)) (e := eAll)
      eAll.injective (fun _ _ => rfl),
    condMutualInfo_map_swap] at htop
  exact htop

/-- **External information cost superadditivity (`k` independent input pairs):**
`∑ i, I(T; X_i Y_i) ≤ I(T; X Y)` for every deterministic protocol `p` on `piProd μ`. -/
theorem sum_externalInfoCost_coordMarginal_le [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) :
    ∑ i : Fin k, Communication.externalInfoCost (coordMarginalLaw p μ i) ≤
      Communication.externalInfoCost (p.transcriptLaw (piProd μ)) := by
  let law := p.transcriptLaw (piProd μ)
  let W : (Fin k → X) × (Fin k → Y) × Fin p.leafCount → (Fin k → X × Y) :=
    fun q i => (q.1 i, q.2.1 i)
  have hW : law.map W = PMF.pi μ := by
    have hfst : law.map (fun q => (q.1, q.2.1)) = piProd μ := p.map_transcriptLaw (piProd μ)
    have hcomp : law.map W = (law.map fun q => (q.1, q.2.1)).map (arrowProdEquiv X Y).symm := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, hfst, piProd, PMF.map_comp]
    exact PMF.map_id _
  have h := MutualInformation.mutualInfo_pi_ge_sum law W (fun q => q.2.2) μ hW
  have hlhs : ∑ i : Fin k, Communication.externalInfoCost (coordMarginalLaw p μ i) =
      ∑ i : Fin k, mutualInfo (law.map fun q => (W q i, q.2.2)) :=
    Finset.sum_congr rfl fun i _ => by rw [coordMarginalLaw, externalInfoCost_map]
  have hrhs : Communication.externalInfoCost law = mutualInfo (law.map fun q => (W q, q.2.2)) := by
    have hid : law = law.map fun q => (q.1, q.2.1, q.2.2) := (PMF.map_id _).symm
    conv_lhs => rw [hid]
    rw [externalInfoCost_map, mutualInfo_map, mutualInfo_map,
      entropy_map_eq_of_comp law (F := fun q => (q.1, q.2.1)) (G := W)
        (e := (arrowProdEquiv X Y).symm) (arrowProdEquiv X Y).symm.injective (fun _ _ => rfl),
      entropy_map_eq_of_comp law (F := fun q => ((q.1, q.2.1), q.2.2))
        (G := fun q => (W q, q.2.2)) (e := Prod.map (arrowProdEquiv X Y).symm id)
        ((arrowProdEquiv X Y).symm.injective.prodMap Function.injective_id) (fun _ _ => rfl)]
  rw [hlhs, hrhs]
  exact h

/-- Marginalize out suffix `X`-coordinates from a product of joint PMFs. -/
private theorem sum_prod_snd_eq_prod_map_snd [Fintype X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) (ysuf : {j : Fin k // i < j} → Y) :
    (∑ xsuf : {j : Fin k // i < j} → X, ∏ j : {j : Fin k // i < j}, μ j.val (xsuf j, ysuf j)) =
      ∏ j : {j : Fin k // i < j}, ((μ j.val).map Prod.snd) (ysuf j) := by
  classical
  let := Fintype.ofFinite Y
  rw [← Fintype.prod_sum (fun (j : {j : Fin k // i < j}) (x' : X) => μ j.val (x', ysuf j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single (ysuf j)]
  · simp
  · intro y' _ hy'; rw [ite_eq_right (Ne.symm hy')]
  · intro hy; exact absurd (Finset.mem_univ _) hy

/-- First half of internal information superadditivity on an arbitrary joint law `ν` whose `(X, Y)`
marginal is `piProd μ`: `∑ i, I(X_i; T | (X_{<i}, Y_{>i}), Y_i) ≤ I(X; T | Y)`. -/
private theorem sum_condMutualInfo_alice_le {k : ℕ} {τ : Type*} [Finite X] [Finite Y] [Finite τ]
    (μ : Fin k → PMF (X × Y)) (ν : PMF (((Fin k → X) × (Fin k → Y)) × τ))
    (hfst : ν.map Prod.fst = piProd μ) :
    ∑ i : Fin k, condMutualInfo
        (ν.map fun q => (((prefixAt i q.1.1, suffixAt i q.1.2), q.1.2 i), q.1.1 i, q.2)) ≤
      condMutualInfo (ν.map fun q => (q.1.2, q.1.1, q.2)) := by
  rw [condMutualInfo_pi_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let eCond : (Fin k → Y) × ({j : Fin k // j < i} → X) ≃
      ((({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) × Y) ×
        ({j : Fin k // j < i} → Y) :=
    { toFun := fun p => (((p.2, suffixAt i p.1), p.1 i), prefixAt i p.1)
      invFun := fun q => (spliceCoord i q.2 q.1.2 q.1.1.2, q.1.1.1)
      left_inv := fun p => Prod.ext (spliceCoord_prefix_suffix i p.1) rfl
      right_inv := fun q => Prod.ext (Prod.ext (Prod.ext rfl
        (funext fun j => spliceCoord_gt j.property _ _ _)) (spliceCoord_self i _ _ _))
        (funext fun j => spliceCoord_lt j.property _ _ _) }
  rw [← condMutualInfo_map_congr_cond ν (fun q => q.1.1 i) Prod.snd
    (e := eCond) eCond.injective (fun _ _ => rfl)]
  refine condMutualInfo_le_cond_pair_of_indep ν
    (fun q => ((prefixAt i q.1.1, suffixAt i q.1.2), q.1.2 i))
    (fun q => prefixAt i q.1.2) (fun q => q.1.1 i) Prod.snd ?_
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hlaw : (ν.map fun q =>
      (((prefixAt i q.1.1, suffixAt i q.1.2), q.1.2 i), q.1.1 i, prefixAt i q.1.2)) =
      (piProd μ).map fun xy =>
        (((prefixAt i xy.1, suffixAt i xy.2), xy.2 i), xy.1 i, prefixAt i xy.2) := by
    rw [← hfst, PMF.map_comp]; rfl
  rw [hlaw]
  refine condMutualInfo_eq_zero_of_apply_eq_mul _
    (fun c xi => μ i (xi, c.2))
    (fun c ypre =>
      (∏ j : {j : Fin k // j < i}, μ j.val (c.1.1 j, ypre j)) *
        ∏ j : {j : Fin k // i < j}, ((μ j.val).map Prod.snd) (c.1.2 j))
    fun ⟨⟨xpre, ysuf⟩, yi⟩ xi ypre => ?_
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
    ← Equiv.sum_comp (splitCoordEquiv X i).symm]
  have hterm (tx : ({j : Fin k // j < i} → X) × X × ({j : Fin k // i < j} → X)) :
      (∑ y : Fin k → Y,
        if (((xpre, ysuf), yi), xi, ypre) =
            (((prefixAt i ((splitCoordEquiv X i).symm tx), suffixAt i y), y i),
              (splitCoordEquiv X i).symm tx i, prefixAt i y)
          then piProd μ ((splitCoordEquiv X i).symm tx, y) else 0) =
      if tx.1 = xpre ∧ tx.2.1 = xi then
        (∏ j : {j : Fin k // j < i}, μ j.val (xpre j, ypre j)) * μ i (xi, yi) *
          ∏ j : {j : Fin k // i < j}, μ j.val (tx.2.2 j, ysuf j)
      else 0 := by
    dsimp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
    rw [← Equiv.sum_comp (splitCoordEquiv Y i).symm]
    have hpx : prefixAt i (spliceCoord i tx.1 tx.2.1 tx.2.2) = tx.1 :=
      funext fun j => spliceCoord_lt j.property _ _ _
    simp only [hpx, spliceCoord_self]
    by_cases hx : tx.1 = xpre ∧ tx.2.1 = xi
    · obtain ⟨rfl, rfl⟩ := hx
      rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single (ypre, yi, ysuf)]
      · dsimp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
        have hpy : prefixAt i (spliceCoord i ypre yi ysuf) = ypre :=
          funext fun j => spliceCoord_lt j.property _ _ _
        have hsy : suffixAt i (spliceCoord i ypre yi ysuf) = ysuf :=
          funext fun j => spliceCoord_gt j.property _ _ _
        simp only [hpy, hsy, spliceCoord_self, ↓reduceIte]
        rw [piProd_apply, prod_split_coord i, spliceCoord_self, spliceCoord_self]
        congr 1
        · congr 1
          exact Finset.prod_congr rfl fun j _ => by rw [spliceCoord_lt j.property,
              spliceCoord_lt j.property]
        · exact Finset.prod_congr rfl fun j _ => by rw [spliceCoord_gt j.property,
            spliceCoord_gt j.property]
      · intro ty _ hty
        dsimp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
        have hpy : prefixAt i (spliceCoord i ty.1 ty.2.1 ty.2.2) = ty.1 :=
          funext fun j => spliceCoord_lt j.property _ _ _
        have hsy : suffixAt i (spliceCoord i ty.1 ty.2.1 ty.2.2) = ty.2.2 :=
          funext fun j => spliceCoord_gt j.property _ _ _
        simp only [hpy, hsy, spliceCoord_self]
        rw [ite_eq_right]
        intro heq
        simp only [Prod.mk.injEq] at heq
        exact hty (Prod.ext heq.2.2.symm (Prod.ext heq.1.2.symm heq.1.1.2.symm))
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun ty _ => ?_
      rw [ite_eq_right]
      intro heq
      simp only [Prod.mk.injEq] at heq
      exact hx ⟨heq.1.1.1.symm, heq.2.1.symm⟩
  trans (∑ tx : ({j : Fin k // j < i} → X) × X × ({j : Fin k // i < j} → X),
      if tx.1 = xpre ∧ tx.2.1 = xi then
        (∏ j : {j : Fin k // j < i}, μ j.val (xpre j, ypre j)) * μ i (xi, yi) *
          ∏ j : {j : Fin k // i < j}, μ j.val (tx.2.2 j, ysuf j)
      else 0)
  · exact Finset.sum_congr rfl fun tx _ => by convert hterm tx
  rw [Fintype.sum_prod_type, Finset.sum_eq_single xpre]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single xi]
    · simp only [and_self, ↓reduceIte, ← Finset.mul_sum]
      rw [sum_prod_snd_eq_prod_map_snd]
      ring
    · intro xi' _ hxi'
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [ite_eq_right (fun h => hxi' h.2)]
    · intro hxi; exact absurd (Finset.mem_univ _) hxi
  · intro xpre' _ hxpre'
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [ite_eq_right (fun h => hxpre' h.1)]
  · intro hxpre; exact absurd (Finset.mem_univ _) hxpre

/-- General BBCR / Braverman–Rao internal information superadditivity on any joint law `ν` over
`((Fin k → X) × (Fin k → Y)) × τ` whose `(X, Y)` marginal is `piProd μ`:
`∑ i, (I(X_i; T | W_i, Y_i) + I(Y_i; T | W_i, X_i)) ≤ I(X; T | Y) + I(Y; T | X)`. -/
private theorem sum_internalInfoCost_prefixSuffix_le_of_law {k : ℕ} {τ : Type*}
    [Finite X] [Finite Y] [Finite τ]
    (μ : Fin k → PMF (X × Y)) (ν : PMF (((Fin k → X) × (Fin k → Y)) × τ))
    (hfst : ν.map Prod.fst = piProd μ) :
    ∑ i : Fin k,
      (condMutualInfo
          (ν.map fun q => (((prefixAt i q.1.1, suffixAt i q.1.2), q.1.2 i), q.1.1 i, q.2)) +
        condMutualInfo
          (ν.map fun q => (((prefixAt i q.1.1, suffixAt i q.1.2), q.1.1 i), q.1.2 i, q.2))) ≤
      Communication.internalInfoCost (ν.map fun q => (q.1.1, q.1.2, q.2)) := by
  rw [Finset.sum_add_distrib, internalInfoCost_map]
  refine add_le_add (sum_condMutualInfo_alice_le μ ν hfst) ?_
  let revSwap : ((Fin k → X) × (Fin k → Y)) × τ → ((Fin k → Y) × (Fin k → X)) × τ :=
    fun q => ((q.1.2 ∘ Fin.rev, q.1.1 ∘ Fin.rev), q.2)
  let μ' : Fin k → PMF (Y × X) := fun j => (μ j.rev).map Prod.swap
  have hfst' : (ν.map revSwap).map Prod.fst = piProd μ' := by
    have h1 : (ν.map revSwap).map Prod.fst =
        (piProd μ).map fun xy => (xy.2 ∘ Fin.rev, xy.1 ∘ Fin.rev) := by
      rw [← hfst, PMF.map_comp, PMF.map_comp]; rfl
    rw [h1]
    let e : (Fin k → X) × (Fin k → Y) ≃ (Fin k → Y) × (Fin k → X) :=
      { toFun := fun xy => (xy.2 ∘ Fin.rev, xy.1 ∘ Fin.rev)
        invFun := fun yx => (yx.2 ∘ Fin.rev, yx.1 ∘ Fin.rev)
        left_inv := fun xy => Prod.ext (funext fun j => by simp) (funext fun j => by simp)
        right_inv := fun yx => Prod.ext (funext fun j => by simp) (funext fun j => by simp) }
    ext ⟨y, x⟩
    change ((piProd μ).map e) (y, x) = _
    rw [map_equiv_apply, piProd_apply, piProd_apply, ← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun j _ => ?_
    change μ j.rev (x j.rev.rev, y j.rev.rev) = ((μ j.rev).map Prod.swap) (y j, x j)
    rw [Fin.rev_rev, show (y j, x j) = Prod.swap (x j, y j) from rfl,
      map_apply_of_injective _ Prod.swap_injective]
  have hbob := sum_condMutualInfo_alice_le μ' (ν.map revSwap) hfst'
  have hrhs : condMutualInfo ((ν.map revSwap).map fun q => (q.1.2, q.1.1, q.2)) =
      condMutualInfo (ν.map fun q => (q.1.1, q.1.2, q.2)) := by
    rw [PMF.map_comp]
    let eX : (Fin k → X) ≃ (Fin k → X) := Equiv.arrowCongr Fin.revPerm (Equiv.refl X)
    let eY : (Fin k → Y) ≃ (Fin k → Y) := Equiv.arrowCongr Fin.revPerm (Equiv.refl Y)
    calc condMutualInfo (ν.map fun q => (eX q.1.1, eY q.1.2, q.2))
        = condMutualInfo (ν.map fun q => (q.1.1, eY q.1.2, q.2)) :=
          condMutualInfo_map_congr_cond ν (fun q => eY q.1.2) Prod.snd eX.injective (fun _ _ => rfl)
      _ = condMutualInfo (ν.map fun q => (q.1.1, q.2, eY q.1.2)) :=
          condMutualInfo_map_swap _ _ _ _
      _ = condMutualInfo (ν.map fun q => (q.1.1, q.2, q.1.2)) :=
          condMutualInfo_map_congr ν (fun q => q.1.1) Prod.snd eY.injective (fun _ _ => rfl)
      _ = condMutualInfo (ν.map fun q => (q.1.1, q.1.2, q.2)) :=
          condMutualInfo_map_swap _ _ _ _
  rw [hrhs] at hbob
  refine (le_of_eq ?_).trans hbob
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PMF.map_comp]
  let ePre : ({j : Fin k // j < i} → X) ≃ ({j : Fin k // i.rev < j} → X) :=
    { toFun := fun f j => f ⟨j.val.rev, by
        have h1 : i.rev < j.val := j.property
        exact (Fin.rev_lt_rev).mp (by simpa only [Fin.rev_rev] using h1)⟩
      invFun := fun g j => g ⟨j.val.rev, Fin.rev_lt_rev.mpr j.property⟩
      left_inv := fun f => funext fun j => by simp
      right_inv := fun g => funext fun j => by simp }
  let eSuf : ({j : Fin k // i < j} → Y) ≃ ({j : Fin k // j < i.rev} → Y) :=
    { toFun := fun f j => f ⟨j.val.rev, by
        have h1 : j.val < i.rev := j.property
        exact (Fin.rev_lt_rev).mp (by simpa only [Fin.rev_rev] using h1)⟩
      invFun := fun g j => g ⟨j.val.rev, Fin.rev_lt_rev.mpr j.property⟩
      left_inv := fun f => funext fun j => by simp
      right_inv := fun g => funext fun j => by simp }
  let eW : (({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) × X ≃
      (({j : Fin k // j < i.rev} → Y) × ({j : Fin k // i.rev < j} → X)) × X :=
    ((ePre.prodCongr eSuf).trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl X)
  have hcongr := condMutualInfo_map_congr_cond ν
    (C := fun q => ((prefixAt i q.1.1, suffixAt i q.1.2), q.1.1 i))
    (C' := fun q => ((prefixAt i.rev (q.1.2 ∘ Fin.rev), suffixAt i.rev (q.1.1 ∘ Fin.rev)),
      (q.1.1 ∘ Fin.rev) i.rev))
    (fun q => q.1.2 i) Prod.snd (e := eW) eW.injective fun q _ => by
    refine Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) ?_
    · change q.1.2 j.val.rev = q.1.2 j.val.rev; rfl
    · change q.1.1 j.val.rev = q.1.1 j.val.rev; rfl
    · change q.1.1 i.rev.rev = q.1.1 i; rw [Fin.rev_rev]
  convert hcongr.symm using 1
  refine congrArg condMutualInfo (congrArg (fun f => ν.map f) (funext fun q => ?_))
  simp only [revSwap, Function.comp_apply, Fin.rev_rev, Fin.revPerm_apply]
  rfl

/-- **Barak–Braverman–Chen–Rao / Braverman–Rao internal information cost superadditivity:**
for any independent-coordinate distribution `piProd μ` (with arbitrary per-coordinate correlation),
summing `condInternalInfoCostPrefixSuffix p μ i` over `i : Fin k` is at most
`internalInfoCost (p.transcriptLaw (piProd μ))` [BravermanRao2011]. -/
theorem sum_condInternalInfoCostPrefixSuffix_le [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) :
    ∑ i : Fin k, condInternalInfoCostPrefixSuffix p μ i ≤
      Communication.internalInfoCost (p.transcriptLaw (piProd μ)) := by
  let ν : PMF (((Fin k → X) × (Fin k → Y)) × Fin p.leafCount) :=
    (p.transcriptLaw (piProd μ)).map fun q => ((q.1, q.2.1), q.2.2)
  have hfst : ν.map Prod.fst = piProd μ := by
    rw [PMF.map_comp]
    exact p.map_transcriptLaw (piProd μ)
  have h := sum_internalInfoCost_prefixSuffix_le_of_law μ ν hfst
  have hmap_id : ν.map (fun q => (q.1.1, q.1.2, q.2)) = p.transcriptLaw (piProd μ) := by
    rw [PMF.map_comp]
    exact PMF.map_id _
  rw [hmap_id] at h
  simpa only [ν, condInternalInfoCostPrefixSuffix, PMF.map_comp, Function.comp_def] using h

end Superadditivity

/-! ### Section 4: Braverman–Rao coordinate embedding and direct-sum theorems -/

section DirectSum

/-- Public-coin distribution of `W_i = (X_{<i}, Y_{>i})` under `piProd μ`. -/
private noncomputable def publicPrefixSuffixLaw [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    PMF (({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :=
  (PMF.pi fun j : {j : Fin k // j < i} => (μ j.val).map Prod.fst).bind fun xpre =>
    (PMF.pi fun j : {j : Fin k // i < j} => (μ j.val).map Prod.snd).map (xpre, ·)

private theorem publicPrefixSuffixLaw_eq_map [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    publicPrefixSuffixLaw μ i = (piProd μ).map fun xy => (prefixAt i xy.1, suffixAt i xy.2) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨xpre, ysuf⟩
  rw [publicPrefixSuffixLaw, bind_map_prodMk_apply, pi_apply, pi_apply, PMF.map_apply,
    tsum_fintype, Fintype.sum_prod_type, ← Equiv.sum_comp (splitCoordEquiv X i).symm]
  have hinner (tx : ({j : Fin k // j < i} → X) × X × ({j : Fin k // i < j} → X)) :
      (∑ y : Fin k → Y,
        if (xpre, ysuf) = (prefixAt i ((splitCoordEquiv X i).symm tx), suffixAt i y)
          then piProd μ ((splitCoordEquiv X i).symm tx, y) else 0) =
      if tx.1 = xpre then
        (∏ j : {j : Fin k // j < i}, ((μ j.val).map Prod.fst) (xpre j)) *
          ((μ i).map Prod.fst) tx.2.1 *
            ∏ j : {j : Fin k // i < j}, μ j.val (tx.2.2 j, ysuf j)
      else 0 := by
    dsimp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
    have hpx : prefixAt i (spliceCoord i tx.1 tx.2.1 tx.2.2) = tx.1 :=
      funext fun j => spliceCoord_lt j.property _ _ _
    simp only [hpx]
    by_cases htx : tx.1 = xpre
    · subst htx
      rw [ite_eq_left rfl, ← Equiv.sum_comp (splitCoordEquiv Y i).symm, Fintype.sum_prod_type]
      have hty (ypre : {j : Fin k // j < i} → Y) :
          (∑ t : Y × ({j : Fin k // i < j} → Y),
            if (tx.1, ysuf) = (tx.1, suffixAt i ((splitCoordEquiv Y i).symm (ypre, t.1, t.2)))
              then piProd μ (spliceCoord i tx.1 tx.2.1 tx.2.2,
                (splitCoordEquiv Y i).symm (ypre, t.1, t.2))
              else 0) =
          (∏ j : {j : Fin k // j < i}, μ j.val (tx.1 j, ypre j)) *
            ((μ i).map Prod.fst) tx.2.1 *
              ∏ j : {j : Fin k // i < j}, μ j.val (tx.2.2 j, ysuf j) := by
        rw [Fintype.sum_prod_type]
        have hmid (yi : Y) :
            (∑ ysuf' : {j : Fin k // i < j} → Y,
              if (tx.1, ysuf) = (tx.1, suffixAt i ((splitCoordEquiv Y i).symm (ypre, yi, ysuf')))
                then piProd μ (spliceCoord i tx.1 tx.2.1 tx.2.2,
                  (splitCoordEquiv Y i).symm (ypre, yi, ysuf'))
                else 0) =
            (∏ j : {j : Fin k // j < i}, μ j.val (tx.1 j, ypre j)) * μ i (tx.2.1, yi) *
              ∏ j : {j : Fin k // i < j}, μ j.val (tx.2.2 j, ysuf j) := by
          rw [Finset.sum_eq_single ysuf]
          · dsimp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
            have hsy : suffixAt i (spliceCoord i ypre yi ysuf) = ysuf :=
              funext fun j => spliceCoord_gt j.property _ _ _
            simp only [hsy, ↓reduceIte]
            rw [piProd_apply, prod_split_coord i, spliceCoord_self, spliceCoord_self]
            congr 1
            · congr 1
              exact Finset.prod_congr rfl fun j _ => by rw [spliceCoord_lt j.property,
                  spliceCoord_lt j.property]
            · exact Finset.prod_congr rfl fun j _ => by rw [spliceCoord_gt j.property,
                spliceCoord_gt j.property]
          · intro ysuf' _ hne
            dsimp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
            have hsy : suffixAt i (spliceCoord i ypre yi ysuf') = ysuf' :=
              funext fun j => spliceCoord_gt j.property _ _ _
            simp only [hsy]
            rw [ite_eq_right]
            intro heq
            exact hne (congrArg Prod.snd heq).symm
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hmid, ← Finset.sum_mul, ← Finset.mul_sum]
        congr 2
        rw [map_fst_apply, tsum_fintype]
      simp_rw [hty, ← Finset.sum_mul]
      congr 2
      rw [← Fintype.prod_sum (fun (j : {j : Fin k // j < i}) (y : Y) => μ j.val (tx.1 j, y))]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_fst_apply, tsum_fintype]
    · rw [ite_eq_right htx]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ite_eq_right]
      intro heq
      exact htx (congrArg Prod.fst heq).symm
  symm
  trans (∑ tx : ({j : Fin k // j < i} → X) × X × ({j : Fin k // i < j} → X),
      if tx.1 = xpre then
        (∏ j : {j : Fin k // j < i}, ((μ j.val).map Prod.fst) (xpre j)) *
          ((μ i).map Prod.fst) tx.2.1 *
            ∏ j : {j : Fin k // i < j}, μ j.val (tx.2.2 j, ysuf j)
      else 0)
  · exact Finset.sum_congr rfl fun tx _ => by convert hinner tx
  rw [Fintype.sum_prod_type, Finset.sum_eq_single xpre]
  · simp only [↓reduceIte]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [sum_prod_snd_eq_prod_map_snd, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsum1 : ∑ xi : X, ((μ i).map Prod.fst) xi = 1 := by
      simpa only [tsum_fintype] using ((μ i).map Prod.fst).tsum_coe
    rw [hsum1, mul_one]
  · intro xpre' _ hxpre'
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [ite_eq_right hxpre']
  · intro hxpre; exact absurd (Finset.mem_univ _) hxpre

/-- Alice's conditional private distribution on suffix coordinates `X_{>i}` given `y_{>i}`. -/
private noncomputable def aliceSuffixDist [Finite X] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) (ysuf : {j : Fin k // i < j} → Y) :
    PMF ({j : Fin k // i < j} → X) :=
  PMF.pi fun j : {j : Fin k // i < j} => conditionalSnd ((μ j.val).map Prod.swap) (ysuf j)

/-- Bob's conditional private distribution on prefix coordinates `Y_{<i}` given `x_{<i}`. -/
private noncomputable def bobPrefixDist [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) (xpre : {j : Fin k // j < i} → X) :
    PMF ({j : Fin k // j < i} → Y) :=
  PMF.pi fun j : {j : Fin k // j < i} => conditionalSnd (μ j.val) (xpre j)

/-- Embedded single-coordinate `FinitePrivateProtocol` obtained from `P` on `k` coordinates by
fixing public prefix/suffix `w = (x_{<i}, y_{>i})`, privately sampling `(X_{>i} | y_{>i})` on
Alice's side and `(Y_{<i} | x_{<i})` on Bob's side, running `P`, and outputting coordinate `i`. -/
private noncomputable def embedFinite [Finite X] [Finite Y] {k : ℕ}
    (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k)
    (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :
    FinitePrivateProtocol X Y Z :=
  FinitePrivateProtocol.ofFinite
    ((aliceSuffixDist μ i w.2).bind fun xsuf => P.rhoA.map (xsuf, ·))
    ((bobPrefixDist μ i w.1).bind fun ypre => P.rhoB.map (ypre, ·))
    ((P.proto.comap
      (fun u : X × (({j : Fin k // i < j} → X) × Fin P.aliceCoins) =>
        (spliceCoord i w.1 u.1 u.2.1, u.2.2))
      (fun v : Y × (({j : Fin k // j < i} → Y) × Fin P.bobCoins) =>
        (spliceCoord i v.2.1 v.1 w.2, v.2.2))).map fun z => z i)

/-- Embedded single-coordinate `MixedProtocol` for coordinate `i`. -/
private noncomputable def embedMixed [Finite X] [Finite Y] {k : ℕ}
    (π : MixedProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k) : MixedProtocol X Y Z :=
  π.bind fun P => (publicPrefixSuffixLaw μ i).map (embedFinite P μ i)

private theorem transcriptLaw_map_prefixSuffix [Finite X] [Finite Y] {k : ℕ}
    (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    (P.transcriptLaw (piProd μ)).map (fun q => (prefixAt i q.1, suffixAt i q.2.1)) =
      publicPrefixSuffixLaw μ i := by
  rw [publicPrefixSuffixLaw_eq_map]
  conv_rhs => rw [← P.map_transcriptLaw (piProd μ)]
  rw [PMF.map_comp]
  rfl

private theorem embedFinite_transcriptLaw_internalInfoCost [Finite X] [Finite Y] {k : ℕ}
    (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k)
    (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y))
    (hw : w ∈ (publicPrefixSuffixLaw μ i).support) :
    Communication.internalInfoCost ((embedFinite P μ i w).transcriptLaw (μ i)) =
      Communication.internalInfoCost
        ((conditionalSnd ((P.transcriptLaw (piProd μ)).map
            fun q => ((prefixAt i q.1, suffixAt i q.2.1), q)) w).map
          fun q => (q.1 i, q.2.1 i, q.2.2)) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [embedFinite, FinitePrivateProtocol.internalInfoCost_ofFinite]
  let νW := (μ i).bind fun xy =>
    ((aliceSuffixDist μ i w.2).bind fun xsuf => P.rhoA.map (xsuf, ·)).bind fun rA' =>
      ((bobPrefixDist μ i w.1).bind fun ypre => P.rhoB.map (ypre, ·)).map fun rB' =>
        (xy, rA', rB')
  have hsrc :
      ((μ i).bind fun xy =>
        ((aliceSuffixDist μ i w.2).bind fun xsuf => P.rhoA.map (xsuf, ·)).bind fun rA' =>
          ((bobPrefixDist μ i w.1).bind fun ypre => P.rhoB.map (ypre, ·)).map fun rB' =>
            (xy.1, xy.2,
              ((P.proto.comap
                (fun u : X × (({j : Fin k // i < j} → X) × Fin P.aliceCoins) =>
                  (spliceCoord i w.1 u.1 u.2.1, u.2.2))
                (fun v : Y × (({j : Fin k // j < i} → Y) × Fin P.bobCoins) =>
                  (spliceCoord i v.2.1 v.1 w.2, v.2.2))).map fun z => z i).leaf
                (xy.1, rA') (xy.2, rB'))) =
      νW.map fun t => (t.1.1, t.1.2,
        ((P.proto.comap
          (fun u : X × (({j : Fin k // i < j} → X) × Fin P.aliceCoins) =>
            (spliceCoord i w.1 u.1 u.2.1, u.2.2))
          (fun v : Y × (({j : Fin k // j < i} → Y) × Fin P.bobCoins) =>
            (spliceCoord i v.2.1 v.1 w.2, v.2.2))).map fun z => z i).leaf
          (t.1.1, t.2.1) (t.1.2, t.2.2)) := by
    simp only [νW, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hsrc]
  have hleafCount :
      ((P.proto.comap
        (fun u : X × (({j : Fin k // i < j} → X) × Fin P.aliceCoins) =>
          (spliceCoord i w.1 u.1 u.2.1, u.2.2))
        (fun v : Y × (({j : Fin k // j < i} → Y) × Fin P.bobCoins) =>
          (spliceCoord i v.2.1 v.1 w.2, v.2.2))).map fun z => z i).leafCount =
        P.proto.leafCount := by
    rw [Protocol.leafCount_map, Protocol.leafCount_comap]
  rw [internalInfoCost_map_congr νW (fun t => t.1.1) (fun t => t.1.2)
    (T := fun t => P.proto.leaf (spliceCoord i w.1 t.1.1 t.2.1.1, t.2.1.2)
      (spliceCoord i t.2.2.1 t.1.2 w.2, t.2.2.2))
    (e := Fin.cast hleafCount.symm) (Fin.cast_injective _) (fun t _ => by
      ext
      simp only [Fin.val_cast]
      rw [FinitePrivateProtocol.leaf_map_val, FinitePrivateProtocol.leaf_comap_val])]
  congr 1
  have hw_marg := congrFun (congrArg DFunLike.coe (transcriptLaw_map_prefixSuffix P μ i)) w
  have hw_ne : ((P.transcriptLaw (piProd μ)).map
      fun q => (prefixAt i q.1, suffixAt i q.2.1)) w ≠ 0 := by
    rw [hw_marg]
    exact hw
  ext ⟨xi, yi, leaf⟩
  rw [PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
  have hcond_eq (q : (Fin k → X) × (Fin k → Y) × Fin P.proto.leafCount) :
      conditionalSnd ((P.transcriptLaw (piProd μ)).map
        fun q => ((prefixAt i q.1, suffixAt i q.2.1), q)) w q =
        (if (prefixAt i q.1, suffixAt i q.2.1) = w then P.transcriptLaw (piProd μ) q else 0) /
          publicPrefixSuffixLaw μ i w := by
    rw [conditionalSnd_map_prodMk_apply _ _ hw_ne, hw_marg]
  simp_rw [hcond_eq]
  have hmul_rhs :
      publicPrefixSuffixLaw μ i w *
        (∑ q : (Fin k → X) × (Fin k → Y) × Fin P.proto.leafCount,
          if (xi, yi, leaf) = (q.1 i, q.2.1 i, q.2.2) then
            (if (prefixAt i q.1, suffixAt i q.2.1) = w then P.transcriptLaw (piProd μ) q else 0) /
              publicPrefixSuffixLaw μ i w
          else 0) =
      ∑ q : (Fin k → X) × (Fin k → Y) × Fin P.proto.leafCount,
        if (xi, yi, leaf) = (q.1 i, q.2.1 i, q.2.2) ∧ (prefixAt i q.1, suffixAt i q.2.1) = w
          then P.transcriptLaw (piProd μ) q else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : (xi, yi, leaf) = (q.1 i, q.2.1 i, q.2.2)
    · by_cases h2 : (prefixAt i q.1, suffixAt i q.2.1) = w
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩,
          ENNReal.mul_div_cancel hw (PMF.apply_ne_top _ _)]
      · rw [ite_eq_left h1, ite_eq_right h2, ENNReal.zero_div, mul_zero,
          ite_eq_right (fun h => h2 h.2)]
    · rw [ite_eq_right h1, mul_zero, ite_eq_right (fun h => h1 h.1)]
  apply (ENNReal.mul_right_inj hw (PMF.apply_ne_top _ _)).mp
  rw [hmul_rhs]
  have hνW (xy : X × Y) (xsuf : {j : Fin k // i < j} → X) (rA : Fin P.aliceCoins)
      (ypre : {j : Fin k // j < i} → Y) (rB : Fin P.bobCoins) :
      νW (xy, (xsuf, rA), (ypre, rB)) =
        μ i xy * aliceSuffixDist μ i w.2 xsuf * P.rhoA rA *
          bobPrefixDist μ i w.1 ypre * P.rhoB rB := by
    have h1 : νW = (μ i).bind fun xy' =>
        (aliceSuffixDist μ i w.2).bind fun xsuf' =>
          P.rhoA.bind fun rA' =>
            (bobPrefixDist μ i w.1).bind fun ypre' =>
              P.rhoB.map fun rB' => (xy', (xsuf', rA'), (ypre', rB')) := by
      dsimp only [νW]
      refine congrArg (μ i).bind (funext fun xy' => ?_)
      rw [PMF.bind_bind]
      refine congrArg (aliceSuffixDist μ i w.2).bind (funext fun xsuf' => ?_)
      rw [PMF.bind_map]
      refine congrArg P.rhoA.bind (funext fun rA' => ?_)
      simp only [Function.comp_apply, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [h1, PMF.bind_apply, tsum_eq_single xy]
    · rw [PMF.bind_apply, tsum_eq_single xsuf]
      · rw [PMF.bind_apply, tsum_eq_single rA]
        · rw [PMF.bind_apply, tsum_eq_single ypre]
          · rw [PMF.map_apply, tsum_eq_single rB]
            · simp [mul_assoc]
            · intro rB' hrB'; simp [Ne.symm hrB']
          · intro ypre' hypre'
            rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
            intro rB'
            rw [ite_eq_right]
            intro h
            exact hypre' (congrArg (fun t => t.2.2.1) h).symm
        · intro rA' hrA'
          rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
          intro ypre'
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
          intro rB'
          rw [ite_eq_right]
          intro h
          exact hrA' (congrArg (fun t => t.2.1.2) h).symm
      · intro xsuf' hxsuf'
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
        intro rA'
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
        intro ypre'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
        intro rB'
        rw [ite_eq_right]
        intro h
        exact hxsuf' (congrArg (fun t => t.2.1.1) h).symm
    · intro xy' hxy'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro xsuf'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro rA'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro ypre'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro rB'
      rw [ite_eq_right]
      intro h
      exact hxy' (congrArg Prod.fst h).symm
  have hmass_eq (xsuf : {j : Fin k // i < j} → X) (ypre : {j : Fin k // j < i} → Y)
      (rA : Fin P.aliceCoins) (rB : Fin P.bobCoins) :
      publicPrefixSuffixLaw μ i w *
        (μ i (xi, yi) * aliceSuffixDist μ i w.2 xsuf * P.rhoA rA *
          bobPrefixDist μ i w.1 ypre * P.rhoB rB) =
      piProd μ (spliceCoord i w.1 xi xsuf, spliceCoord i ypre yi w.2) *
        P.rhoA rA * P.rhoB rB := by
    rw [publicPrefixSuffixLaw, bind_map_prodMk_apply, pi_apply, pi_apply,
      aliceSuffixDist, pi_apply, bobPrefixDist, pi_apply, piProd_apply, prod_split_coord i,
      spliceCoord_self, spliceCoord_self]
    have hpre_prod :
        (∏ j : {j : Fin k // j < i}, ((μ j.val).map Prod.fst) (w.1 j)) *
          (∏ j : {j : Fin k // j < i}, conditionalSnd (μ j.val) (w.1 j) (ypre j)) =
        ∏ j : {j : Fin k // j < i},
          μ j.val (spliceCoord i w.1 xi xsuf j.val, spliceCoord i ypre yi w.2 j.val) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [spliceCoord_lt j.property, spliceCoord_lt j.property, marginal_mul_conditionalSnd]
    have hsuf_prod :
        (∏ j : {j : Fin k // i < j}, ((μ j.val).map Prod.snd) (w.2 j)) *
          (∏ j : {j : Fin k // i < j},
            conditionalSnd ((μ j.val).map Prod.swap) (w.2 j) (xsuf j)) =
        ∏ j : {j : Fin k // i < j},
          μ j.val (spliceCoord i w.1 xi xsuf j.val, spliceCoord i ypre yi w.2 j.val) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hfst_swap : ((μ j.val).map Prod.swap).map Prod.fst = (μ j.val).map Prod.snd := by
        rw [PMF.map_comp]; rfl
      rw [spliceCoord_gt j.property, spliceCoord_gt j.property, ← hfst_swap,
          marginal_mul_conditionalSnd,
        show (w.2 j, xsuf j) = Prod.swap (xsuf j, w.2 j) from rfl,
        map_apply_of_injective _ Prod.swap_injective]
    rw [← hpre_prod, ← hsuf_prod]
    ring
  have hlhs_expand :
      publicPrefixSuffixLaw μ i w *
        (∑ t : (X × Y) × (({j : Fin k // i < j} → X) × Fin P.aliceCoins) ×
            (({j : Fin k // j < i} → Y) × Fin P.bobCoins),
          if (xi, yi, leaf) = (t.1.1, t.1.2,
              P.proto.leaf (spliceCoord i w.1 t.1.1 t.2.1.1, t.2.1.2)
                (spliceCoord i t.2.2.1 t.1.2 w.2, t.2.2.2))
            then νW t else 0) =
      ∑ xsuf : {j : Fin k // i < j} → X, ∑ ypre : {j : Fin k // j < i} → Y,
        ∑ rA : Fin P.aliceCoins, ∑ rB : Fin P.bobCoins,
          if leaf = P.proto.leaf (spliceCoord i w.1 xi xsuf, rA)
              (spliceCoord i ypre yi w.2, rB)
            then piProd μ (spliceCoord i w.1 xi xsuf, spliceCoord i ypre yi w.2) *
              P.rhoA rA * P.rhoB rB
            else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (xi, yi)]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xsuf _ => ?_
      rw [Finset.mul_sum]
      have hswap_r :
          (∑ rA : Fin P.aliceCoins,
            publicPrefixSuffixLaw μ i w *
              ∑ ypre : {j : Fin k // j < i} → Y, ∑ rB : Fin P.bobCoins,
                if (xi, yi, leaf) =
                    (xi, yi, P.proto.leaf (spliceCoord i w.1 xi xsuf, rA)
                      (spliceCoord i ypre yi w.2, rB))
                  then νW ((xi, yi), (xsuf, rA), (ypre, rB)) else 0) =
          ∑ ypre : {j : Fin k // j < i} → Y, ∑ rA : Fin P.aliceCoins, ∑ rB : Fin P.bobCoins,
            if leaf = P.proto.leaf (spliceCoord i w.1 xi xsuf, rA)
                (spliceCoord i ypre yi w.2, rB)
              then piProd μ (spliceCoord i w.1 xi xsuf, spliceCoord i ypre yi w.2) *
                P.rhoA rA * P.rhoB rB
              else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ypre _ => Finset.sum_congr rfl fun rA _ =>
          Finset.sum_congr rfl fun rB _ => ?_
        rw [hνW]
        by_cases hl : leaf = P.proto.leaf (spliceCoord i w.1 xi xsuf, rA)
            (spliceCoord i ypre yi w.2, rB)
        · simp only [hl, ↓reduceIte]
          exact hmass_eq xsuf ypre rA rB
        · simp only [Prod.mk.injEq, true_and, hl, ↓reduceIte, mul_zero]
      simpa only [Fintype.sum_prod_type] using hswap_r
    · intro xy' _ hxy'
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [ite_eq_right]
      intro h
      simp only [Prod.mk.injEq] at h
      exact hxy' (Prod.ext h.1.symm h.2.1.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  trans (∑ xsuf : {j : Fin k // i < j} → X, ∑ ypre : {j : Fin k // j < i} → Y,
      ∑ rA : Fin P.aliceCoins, ∑ rB : Fin P.bobCoins,
        if leaf = P.proto.leaf (spliceCoord i w.1 xi xsuf, rA)
            (spliceCoord i ypre yi w.2, rB)
          then piProd μ (spliceCoord i w.1 xi xsuf, spliceCoord i ypre yi w.2) *
            P.rhoA rA * P.rhoB rB
          else 0)
  · convert hlhs_expand
  symm
  rw [Fintype.sum_prod_type, ← Equiv.sum_comp (splitCoordEquiv X i).symm, Fintype.sum_prod_type,
    Finset.sum_eq_single w.1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single xi]
    · refine Finset.sum_congr rfl fun xsuf _ => ?_
      rw [Fintype.sum_prod_type, ← Equiv.sum_comp (splitCoordEquiv Y i).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ypre _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single yi]
      · rw [Finset.sum_eq_single w.2]
        · rw [Finset.sum_eq_single leaf]
          · dsimp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
            have hpx : prefixAt i (spliceCoord i w.1 xi xsuf) = w.1 :=
              funext fun j => spliceCoord_lt j.property _ _ _
            have hsy : suffixAt i (spliceCoord i ypre yi w.2) = w.2 :=
              funext fun j => spliceCoord_gt j.property _ _ _
            simp only [hpx, hsy, spliceCoord_self, and_self, ↓reduceIte]
            rw [FinitePrivateProtocol.transcriptLaw, PMF.map_apply, tsum_fintype,
              Fintype.sum_prod_type, Fintype.sum_prod_type,
              Finset.sum_eq_single (spliceCoord i w.1 xi xsuf)]
            · refine Finset.sum_congr rfl fun rA _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_eq_single (spliceCoord i ypre yi w.2)]
              · refine Finset.sum_congr rfl fun rB _ => ?_
                rw [P.inputLaw_apply]
                by_cases hl : leaf = P.proto.leaf (spliceCoord i w.1 xi xsuf, rA)
                    (spliceCoord i ypre yi w.2, rB)
                · simp [hl]
                · simp [hl]
              · intro y' _ hy'
                refine Finset.sum_eq_zero fun rB _ => ?_
                simp [Ne.symm hy']
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hx'
              refine Finset.sum_eq_zero fun rA _ => Finset.sum_eq_zero fun v _ => ?_
              simp [Ne.symm hx']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro l' _ hl'
            rw [ite_eq_right]
            intro h
            exact hl' (congrArg (fun q => q.2.2) h.1).symm
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro ysuf' _ hne
          refine Finset.sum_eq_zero fun l' _ => ?_
          dsimp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
          have hsy : suffixAt i (spliceCoord i ypre yi ysuf') = ysuf' :=
            funext fun j => spliceCoord_gt j.property _ _ _
          simp only [hsy]
          rw [ite_eq_right]
          intro h
          exact hne (congrArg Prod.snd h.2)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro yi' _ hne
        refine Finset.sum_eq_zero fun ysuf' _ => Finset.sum_eq_zero fun l' _ => ?_
        dsimp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
        simp only [spliceCoord_self]
        rw [ite_eq_right]
        intro h
        exact hne (congrArg (fun q => q.2.1) h.1).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro xi' _ hne
      refine Finset.sum_eq_zero fun xsuf _ => Finset.sum_eq_zero fun y _ => ?_
      dsimp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
      simp only [spliceCoord_self]
      rw [ite_eq_right]
      intro h
      exact hne (congrArg Prod.fst h.1).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro xpre' _ hne
    refine Finset.sum_eq_zero fun tx _ => Finset.sum_eq_zero fun y _ => ?_
    dsimp only [splitCoordEquiv, Equiv.coe_fn_symm_mk]
    have hpx : prefixAt i (spliceCoord i xpre' tx.1 tx.2) = xpre' :=
      funext fun j => spliceCoord_lt j.property _ _ _
    simp only [hpx]
    rw [ite_eq_right]
    intro h
    exact hne (congrArg Prod.fst h.2)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Soundness of the coordinate-embedded protocol `embedMixed π μ i`: if `π` solves the indexed
product relation `fun x y z => ∀ j, R j (x j) (y j) (z j)` on `{x | ∀ j, x j ∈ A j} ×
{y | ∀ j, y j ∈ B j}` with error `≤ ε`, and every `μ j` is supported on `A j × B j`, then
`embedMixed π μ i` solves `R i` on `A i × B i` with error `≤ ε`. -/
private theorem solves_embedMixed [Finite X] [Finite Y] {k : ℕ}
    {π : MixedProtocol (Fin k → X) (Fin k → Y) (Fin k → Z)}
    {ε : ℝ} {R : Fin k → X → Y → Z → Prop} {A : Fin k → Set X} {B : Fin k → Set Y}
    (hπ : π.Solves ε (fun x y z => ∀ j, R j (x j) (y j) (z j))
      {x | ∀ j, x j ∈ A j} {y | ∀ j, y j ∈ B j})
    (μ : Fin k → PMF (X × Y)) (hμ : ∀ j, ∀ q ∈ (μ j).support, q.1 ∈ A j ∧ q.2 ∈ B j)
    (i : Fin k) : (embedMixed π μ i).Solves ε (R i) (A i) (B i) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  intro a ha b hb
  rw [MixedProtocol.errorProb, embedMixed]
  have hsum_eq :
      ∑' Q, (π.bind fun P => (publicPrefixSuffixLaw μ i).map (embedFinite P μ i)) Q *
          Q.errorMass (R i) a b =
      ∑ w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y),
        publicPrefixSuffixLaw μ i w *
          ∑ xsuf : {j : Fin k // i < j} → X, aliceSuffixDist μ i w.2 xsuf *
            ∑ ypre : {j : Fin k // j < i} → Y, bobPrefixDist μ i w.1 ypre *
              ∑' P, π P *
                (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
                  {r | ¬ R i a b ((P.proto.run
                    (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)} := by
    have h1 : ∀ Q, (π.bind fun P => (publicPrefixSuffixLaw μ i).map (embedFinite P μ i)) Q *
        Q.errorMass (R i) a b =
        ∑' P, π P * ((publicPrefixSuffixLaw μ i).map (embedFinite P μ i)) Q *
          Q.errorMass (R i) a b :=
      fun Q => by
        rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    simp_rw [h1]
    rw [tsum_comm]
    have h2 (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z)) :
        ∑' Q, π P * ((publicPrefixSuffixLaw μ i).map (embedFinite P μ i)) Q *
          Q.errorMass (R i) a b =
        π P * ∑ w, publicPrefixSuffixLaw μ i w * (embedFinite P μ i w).errorMass (R i) a b := by
      simp_rw [mul_assoc]
      rw [ENNReal.tsum_mul_left, tsum_map_mul, tsum_fintype]
    simp_rw [h2]
    have h3 (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
        (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :
        (embedFinite P μ i w).errorMass (R i) a b =
        ∑ xsuf, aliceSuffixDist μ i w.2 xsuf *
          ∑ ypre, bobPrefixDist μ i w.1 ypre *
            (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
              {r | ¬ R i a b ((P.proto.run
                (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)} := by
      rw [embedFinite, FinitePrivateProtocol.errorMass_ofFinite,
        toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, bind_map_prodMk_apply]
      refine Finset.sum_congr rfl fun xsuf _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ypre _ => ?_
      rw [toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype, Fintype.sum_prod_type,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rA _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rB _ => ?_
      simp only [Protocol.run_map, Protocol.run_comap, bind_map_prodMk_apply]
      by_cases hr : ¬ R i a b ((P.proto.run
          (spliceCoord i w.1 a xsuf, rA) (spliceCoord i ypre b w.2, rB)) i)
      · have hm1 : ((xsuf, rA), (ypre, rB)) ∈
            {r : (({j : Fin k // i < j} → X) × Fin P.aliceCoins) ×
                (({j : Fin k // j < i} → Y) × Fin P.bobCoins) |
              ¬ R i a b ((P.proto.run
                (spliceCoord i w.1 a r.1.1, r.1.2) (spliceCoord i r.2.1 b w.2, r.2.2)) i)} := hr
        have hm2 : (rA, rB) ∈ {r : Fin P.aliceCoins × Fin P.bobCoins |
            ¬ R i a b ((P.proto.run
              (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)} := hr
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Pi.one_apply, Pi.one_apply,
          mul_one, mul_one]
        ring
      · have hn1 : ((xsuf, rA), (ypre, rB)) ∉
            {r : (({j : Fin k // i < j} → X) × Fin P.aliceCoins) ×
                (({j : Fin k // j < i} → Y) × Fin P.bobCoins) |
              ¬ R i a b ((P.proto.run
                (spliceCoord i w.1 a r.1.1, r.1.2) (spliceCoord i r.2.1 b w.2, r.2.2)) i)} := hr
        have hn2 : (rA, rB) ∉ {r : Fin P.aliceCoins × Fin P.bobCoins |
            ¬ R i a b ((P.proto.run
              (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)} := hr
        rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2, mul_zero, mul_zero,
          mul_zero, mul_zero]
    simp_rw [h3, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun xsuf _ => ?_
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun ypre _ => ?_
    have hrearr (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z)) :
        π P * (publicPrefixSuffixLaw μ i w * (aliceSuffixDist μ i w.2 xsuf *
          (bobPrefixDist μ i w.1 ypre *
            (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
              {r | ¬ R i a b ((P.proto.run
                (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)}))) =
        (publicPrefixSuffixLaw μ i w * (aliceSuffixDist μ i w.2 xsuf *
          bobPrefixDist μ i w.1 ypre)) *
          (π P * (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
            {r | ¬ R i a b ((P.proto.run
              (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)}) := by
      ring
    simp_rw [hrearr]
    rw [ENNReal.tsum_mul_left]
    ring
  rw [hsum_eq]
  have hε0 : 0 ≤ ε := by
    have hsup (j : Fin k) : ∃ q, q ∈ (μ j).support := (μ j).support_nonempty
    choose q₀ hq₀ using hsup
    exact ENNReal.toReal_nonneg.trans
      (hπ (fun j => (q₀ j).1) (fun j => (hμ j _ (hq₀ j)).1)
        (fun j => (q₀ j).2) (fun j => (hμ j _ (hq₀ j)).2))
  have hpt_le : ∀ w ∈ (publicPrefixSuffixLaw μ i).support,
      ∀ xsuf ∈ (aliceSuffixDist μ i w.2).support,
      ∀ ypre ∈ (bobPrefixDist μ i w.1).support,
      ∑' P, π P *
        (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
          {r | ¬ R i a b ((P.proto.run
            (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)} ≤
        ENNReal.ofReal ε := by
    intro w hw xsuf hxsuf ypre hypre
    rw [publicPrefixSuffixLaw, PMF.mem_support_bind_iff] at hw
    obtain ⟨xpre, hxpre, hw'⟩ := hw
    rw [PMF.mem_support_map_iff] at hw'
    obtain ⟨ysuf, hysuf, rfl⟩ := hw'
    rw [mem_support_pi_iff] at hxpre hysuf
    rw [aliceSuffixDist, mem_support_pi_iff] at hxsuf
    rw [bobPrefixDist, mem_support_pi_iff] at hypre
    have hxA : ∀ j : Fin k, spliceCoord i xpre a xsuf j ∈ A j := by
      intro j
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · rw [spliceCoord_lt hlt]
        have hmem := hxpre ⟨j, hlt⟩
        rw [PMF.mem_support_map_iff] at hmem
        obtain ⟨q, hq, hq1⟩ := hmem
        exact hq1 ▸ (hμ j q hq).1
      · rw [spliceCoord_self]; exact ha
      · rw [spliceCoord_gt hgt]
        have hmem := hxsuf ⟨j, hgt⟩
        have hy_fst : ysuf ⟨j, hgt⟩ ∈ (((μ j).map Prod.swap).map Prod.fst).support := by
          simpa only [PMF.map_comp, Function.comp_def, Prod.fst_swap] using hysuf ⟨j, hgt⟩
        rw [mem_support_conditionalSnd_iff _ _ hy_fst, PMF.mem_support_map_iff] at hmem
        obtain ⟨q, hq, hq_eq⟩ := hmem
        have hq1 : q.1 = xsuf ⟨j, hgt⟩ := congrArg Prod.snd hq_eq
        exact hq1 ▸ (hμ j q hq).1
    have hyB : ∀ j : Fin k, spliceCoord i ypre b ysuf j ∈ B j := by
      intro j
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · rw [spliceCoord_lt hlt]
        have hmem := hypre ⟨j, hlt⟩
        rw [mem_support_conditionalSnd_iff _ _ (hxpre ⟨j, hlt⟩)] at hmem
        exact (hμ j (xpre ⟨j, hlt⟩, ypre ⟨j, hlt⟩) hmem).2
      · rw [spliceCoord_self]; exact hb
      · rw [spliceCoord_gt hgt]
        have hmem := hysuf ⟨j, hgt⟩
        rw [PMF.mem_support_map_iff] at hmem
        obtain ⟨q, hq, hq2⟩ := hmem
        exact hq2 ▸ (hμ j q hq).2
    have hsol := hπ (spliceCoord i xpre a xsuf) hxA (spliceCoord i ypre b ysuf) hyB
    have hmono :
        ∑' P, π P *
          (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
            {r | ¬ R i a b ((P.proto.run
              (spliceCoord i xpre a xsuf, r.1) (spliceCoord i ypre b ysuf, r.2)) i)} ≤
        ∑' P, π P * P.errorMass (fun x y z => ∀ j, R j (x j) (y j) (z j))
          (spliceCoord i xpre a xsuf) (spliceCoord i ypre b ysuf) := by
      refine tsum_le_tsum fun P => mul_le_mul_of_nonneg_left ?_ zero_le
      refine MeasureTheory.OuterMeasure.mono _ fun r hr => ?_
      intro hall
      exact hr (by simpa only [spliceCoord_self] using hall i)
    have hfin : (∑' P, π P * P.errorMass (fun x y z => ∀ j, R j (x j) (y j) (z j))
        (spliceCoord i xpre a xsuf) (spliceCoord i ypre b ysuf)) ≠ ⊤ := by
      have h1 : (∑' P, π P * P.errorMass (fun x y z => ∀ j, R j (x j) (y j) (z j))
          (spliceCoord i xpre a xsuf) (spliceCoord i ypre b ysuf)) ≤ ∑' P, π P * 1 :=
        tsum_le_tsum fun P => mul_le_mul_of_nonneg_left (P.errorMass_le_one _ _ _) zero_le
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at h1
      exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
    exact hmono.trans ((ENNReal.le_ofReal_iff_toReal_le hfin hε0).mpr hsol)
  have hbound :
      (∑ w, publicPrefixSuffixLaw μ i w *
        ∑ xsuf, aliceSuffixDist μ i w.2 xsuf *
          ∑ ypre, bobPrefixDist μ i w.1 ypre *
            ∑' P, π P *
              (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
                {r | ¬ R i a b ((P.proto.run
                  (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)}) ≤
        ENNReal.ofReal ε := by
    calc _ ≤ ∑ w, publicPrefixSuffixLaw μ i w *
              ∑ xsuf, aliceSuffixDist μ i w.2 xsuf *
                ∑ ypre, bobPrefixDist μ i w.1 ypre * ENNReal.ofReal ε := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hw : w ∈ (publicPrefixSuffixLaw μ i).support
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xsuf _ => ?_) zero_le
            by_cases hxsuf : xsuf ∈ (aliceSuffixDist μ i w.2).support
            · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ypre _ => ?_) zero_le
              by_cases hypre : ypre ∈ (bobPrefixDist μ i w.1).support
              · exact mul_le_mul_of_nonneg_left (hpt_le w hw xsuf hxsuf ypre hypre) zero_le
              · simp [(PMF.apply_eq_zero_iff _ _).mpr hypre]
            · simp [(PMF.apply_eq_zero_iff _ _).mpr hxsuf]
          · simp [(PMF.apply_eq_zero_iff _ _).mpr hw]
      _ = ENNReal.ofReal ε := by
          have hsum_y (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :
              ∑ ypre, bobPrefixDist μ i w.1 ypre * ENNReal.ofReal ε = ENNReal.ofReal ε := by
            rw [← Finset.sum_mul]
            simpa only [tsum_fintype, one_mul] using
              congrArg (· * ENNReal.ofReal ε) (bobPrefixDist μ i w.1).tsum_coe
          have hsum_x (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :
              ∑ xsuf, aliceSuffixDist μ i w.2 xsuf * ENNReal.ofReal ε = ENNReal.ofReal ε := by
            rw [← Finset.sum_mul]
            simpa only [tsum_fintype, one_mul] using
              congrArg (· * ENNReal.ofReal ε) (aliceSuffixDist μ i w.2).tsum_coe
          simp_rw [hsum_y, hsum_x, ← Finset.sum_mul]
          simpa only [tsum_fintype, one_mul] using
            congrArg (· * ENNReal.ofReal ε) (publicPrefixSuffixLaw μ i).tsum_coe
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hε0)

/-- Sum of embedded single-coordinate internal information costs is at most the total internal
information cost of `π` on `piProd μ`. -/
private theorem sum_internalInfoCost_embedMixed_le [Finite X] [Finite Y] {k : ℕ}
    (π : MixedProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) :
    ∑ i : Fin k, (embedMixed π μ i).internalInfoCost (μ i) ≤
      π.internalInfoCost (piProd μ) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hcoord (i : Fin k) :
      (embedMixed π μ i).internalInfoCost (μ i) =
        ∑' P, π P * ENNReal.ofReal
          (condMutualInfo ((P.transcriptLaw (piProd μ)).map
              fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.2.1 i), q.1 i, q.2.2)) +
            condMutualInfo ((P.transcriptLaw (piProd μ)).map
              fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.1 i), q.2.1 i, q.2.2))) := by
    rw [MixedProtocol.internalInfoCost, embedMixed]
    have h1 : ∀ Q, (π.bind fun P => (publicPrefixSuffixLaw μ i).map (embedFinite P μ i)) Q *
        ENNReal.ofReal (Communication.internalInfoCost (Q.transcriptLaw (μ i))) =
        ∑' P, π P * ((publicPrefixSuffixLaw μ i).map (embedFinite P μ i)) Q *
          ENNReal.ofReal (Communication.internalInfoCost (Q.transcriptLaw (μ i))) := fun Q => by
      rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    simp_rw [h1]
    rw [tsum_comm]
    refine tsum_congr fun P => ?_
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left, tsum_map_mul, tsum_fintype]
    congr 1
    have hW_marg := transcriptLaw_map_prefixSuffix P μ i
    have hterm (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :
        publicPrefixSuffixLaw μ i w *
          ENNReal.ofReal
            (Communication.internalInfoCost ((embedFinite P μ i w).transcriptLaw (μ i))) =
        ENNReal.ofReal ((publicPrefixSuffixLaw μ i w).toReal *
          Communication.internalInfoCost
            ((conditionalSnd ((P.transcriptLaw (piProd μ)).map
                fun q => ((prefixAt i q.1, suffixAt i q.2.1), q)) w).map
              fun q => (q.1 i, q.2.1 i, q.2.2))) := by
      by_cases hw : w ∈ (publicPrefixSuffixLaw μ i).support
      · rw [embedFinite_transcriptLaw_internalInfoCost P μ i w hw,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hw]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ =>
      mul_nonneg ENNReal.toReal_nonneg (internalInfoCost_nonneg _))]
    congr 1
    simp_rw [internalInfoCost_map, mul_add, Finset.sum_add_distrib]
    have hA := condMutualInfo_map_pair_cond_eq_sum (P.transcriptLaw (piProd μ))
      (fun q => (prefixAt i q.1, suffixAt i q.2.1)) (fun q => q.2.1 i) (fun q => q.1 i)
      (fun q => q.2.2)
    have hB := condMutualInfo_map_pair_cond_eq_sum (P.transcriptLaw (piProd μ))
      (fun q => (prefixAt i q.1, suffixAt i q.2.1)) (fun q => q.1 i) (fun q => q.2.1 i)
      (fun q => q.2.2)
    rw [hW_marg] at hA hB
    rw [← hA, ← hB]
  simp_rw [hcoord]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    MixedProtocol.internalInfoCost]
  refine tsum_le_tsum fun P => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  let ν : PMF (((Fin k → X) × (Fin k → Y)) × Fin P.proto.leafCount) :=
    (P.transcriptLaw (piProd μ)).map fun q => ((q.1, q.2.1), q.2.2)
  have hfst : ν.map Prod.fst = piProd μ := by
    rw [PMF.map_comp]
    exact P.map_transcriptLaw (piProd μ)
  have hsup := sum_internalInfoCost_prefixSuffix_le_of_law μ ν hfst
  have hmap_id : ν.map (fun q => (q.1.1, q.1.2, q.2)) = P.transcriptLaw (piProd μ) := by
    rw [PMF.map_comp]
    exact PMF.map_id _
  rw [hmap_id] at hsup
  simpa only [ν, PMF.map_comp, Function.comp_def] using hsup

/-- **Indexed Braverman–Rao Internal Information-Cost Direct Sum Theorem** [BravermanRao2011]:
for any `k`-tuple of relations `R i`, input domains `A i × B i`, and independent per-coordinate
(possibly internally correlated) distributions `μ i` supported on `A i × B i`, the sum of single-
coordinate mixed internal information complexities is bounded above by the mixed internal
information complexity of solving all `k` relations simultaneously on `piProd μ`. -/
theorem sum_mixedInfoComplexity_le_piProd [Finite X] [Finite Y] {k : ℕ}
    (ε : ℝ) (R : Fin k → X → Y → Z → Prop) (A : Fin k → Set X) (B : Fin k → Set Y)
    (μ : Fin k → PMF (X × Y))
    (hμ : ∀ j, ∀ q ∈ (μ j).support, q.1 ∈ A j ∧ q.2 ∈ B j) :
    ∑ i : Fin k, MixedProtocol.infoComplexity ε (R i) (A i) (B i) (μ i) ≤
      MixedProtocol.infoComplexity ε
        (fun (x : Fin k → X) (y : Fin k → Y) (z : Fin k → Z) => ∀ i, R i (x i) (y i) (z i))
        {x | ∀ i, x i ∈ A i} {y | ∀ i, y i ∈ B i} (piProd μ) := by
  refine MixedProtocol.le_infoComplexity_iff.mpr fun π hπ => ?_
  calc ∑ i : Fin k, MixedProtocol.infoComplexity ε (R i) (A i) (B i) (μ i)
      ≤ ∑ i : Fin k, (embedMixed π μ i).internalInfoCost (μ i) :=
        Finset.sum_le_sum fun i _ =>
          MixedProtocol.infoComplexity_le_internalInfoCost (solves_embedMixed hπ μ hμ i) (μ i)
    _ ≤ π.internalInfoCost (piProd μ) :=
        sum_internalInfoCost_embedMixed_le π μ

/-- **Braverman–Rao Internal Information-Cost Direct Sum Theorem** [BravermanRao2011]:
for any joint input distribution `μ : PMF (X × Y)` supported on `A × B` (with arbitrary correlation
between `X` and `Y`), solving `k` independent simultaneous instances `SimulRel R k` has mixed
internal information complexity at least `k` times that of a single instance of `R`. -/
theorem directSum_mixedInfoComplexity [Finite X] [Finite Y] {k : ℕ}
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y))
    (hμ : ∀ q ∈ μ.support, q.1 ∈ A ∧ q.2 ∈ B) :
    (k : ℝ≥0∞) * MixedProtocol.infoComplexity ε R A B μ ≤
      MixedProtocol.infoComplexity ε (SimulRel R k)
        {x | ∀ i, x i ∈ A} {y | ∀ i, y i ∈ B} (piProd fun _ => μ) := by
  have h := sum_mixedInfoComplexity_le_piProd ε (fun _ : Fin k => R) (fun _ => A) (fun _ => B)
    (fun _ => μ) (fun _ => hμ)
  unfold SimulRel
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- **Communication Direct-Sum Corollary (`k * IC^{mix}_{μ, ε}(R) ≤ CC^{pub}_ε(R^k)`):**
solving `k` simultaneous instances of `R` with error `≤ ε` requires public-coin communication at
least `k` times the mixed internal information complexity of `R` under any `μ` supported on `A × B`.
-/
theorem mul_mixedInfoComplexity_le_ecomplexity_simul [Finite X] [Finite Y] {k : ℕ}
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y))
    (hμ : ∀ q ∈ μ.support, q.1 ∈ A ∧ q.2 ∈ B) :
    (k : ℝ≥0∞) * MixedProtocol.infoComplexity ε R A B μ ≤
      PublicCoin.ecomplexity ε (SimulRel R k) {x | ∀ i, x i ∈ A} {y | ∀ i, y i ∈ B} :=
  (directSum_mixedInfoComplexity ε R A B μ hμ).trans
    (MixedProtocol.infoComplexity_le_ecomplexity ε (SimulRel R k)
      {x | ∀ i, x i ∈ A} {y | ∀ i, y i ∈ B} (piProd fun _ => μ))

/-- **External Information-Cost Direct Sum on Product Distributions (`μ = μX ×ˢ μY`):**
on any product distribution supported on `A × B`, external and internal mixed information
complexities agree, so `k * IC^{mix, ext}_{μX ×ˢ μY, ε}(R) ≤ CC^{pub}_ε(R^k)`. -/
theorem MixedProtocol.directSum_externalInfoComplexity_prod [Finite X] [Finite Y] {k : ℕ}
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y)
    (μX : PMF X) (μY : PMF Y)
    (hμX : ∀ x ∈ μX.support, x ∈ A) (hμY : ∀ y ∈ μY.support, y ∈ B) :
    (k : ℝ≥0∞) * MixedProtocol.externalInfoComplexity ε R A B (μX.bind fun x => μY.map (x, ·)) ≤
      PublicCoin.ecomplexity ε (SimulRel R k) {x | ∀ i, x i ∈ A} {y | ∀ i, y i ∈ B} := by
  rw [MixedProtocol.externalInfoComplexity_eq_infoComplexity_of_prod]
  refine mul_mixedInfoComplexity_le_ecomplexity_simul ε R A B (μX.bind fun x => μY.map (x, ·)) ?_
  rintro ⟨x, y⟩ hxy
  rw [PMF.mem_support_iff, bind_map_prodMk_apply, mul_ne_zero_iff] at hxy
  exact ⟨hμX x hxy.1, hμY y hxy.2⟩

end DirectSum

/-! ### Section 5: Heterogeneous 2-relation direct product `ProductRel` and BBCR additivity -/

section HeterogeneousDirectSum

variable {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}

/-- Direct product `R₁ × R₂` of two (possibly heterogeneous) communication search relations:
Alice holds `(x₁, x₂)`, Bob holds `(y₁, y₂)`, and an output pair `(z₁, z₂)` must simultaneously
satisfy `R₁ x₁ y₁ z₁` and `R₂ x₂ y₂ z₂`. -/
@[expose] def ProductRel (R₁ : X₁ → Y₁ → Z₁ → Prop) (R₂ : X₂ → Y₂ → Z₂ → Prop) :
    (X₁ × X₂) → (Y₁ × Y₂) → (Z₁ × Z₂) → Prop :=
  fun p q z => R₁ p.1 q.1 z.1 ∧ R₂ p.2 q.2 z.2

@[simp] theorem productRel_iff {R₁ : X₁ → Y₁ → Z₁ → Prop} {R₂ : X₂ → Y₂ → Z₂ → Prop}
    {p : X₁ × X₂} {q : Y₁ × Y₂} {z : Z₁ × Z₂} :
    ProductRel R₁ R₂ p q z ↔ R₁ p.1 q.1 z.1 ∧ R₂ p.2 q.2 z.2 :=
  Iff.rfl

/-- Independent pair distribution `μ₁ ⊗ μ₂` over `(X₁ × X₂) × (Y₁ × Y₂)`: draws `(x₁, y₁) ~ μ₁`
and `(x₂, y₂) ~ μ₂` independently, allowing arbitrary correlation within each coordinate. -/
noncomputable def pairProd (μ₁ : PMF (X₁ × Y₁)) (μ₂ : PMF (X₂ × Y₂)) :
    PMF ((X₁ × X₂) × (Y₁ × Y₂)) :=
  μ₁.bind fun q₁ => μ₂.map fun q₂ => ((q₁.1, q₂.1), (q₁.2, q₂.2))

@[simp] theorem pairProd_apply (μ₁ : PMF (X₁ × Y₁)) (μ₂ : PMF (X₂ × Y₂))
    (p : X₁ × X₂) (q : Y₁ × Y₂) :
    pairProd μ₁ μ₂ (p, q) = μ₁ (p.1, q.1) * μ₂ (p.2, q.2) := by
  classical
  rw [pairProd, PMF.bind_apply, tsum_eq_single (p.1, q.1)]
  · rw [PMF.map_apply, tsum_eq_single (p.2, q.2)]
    · simp
    · intro q₂ hq₂
      rw [ite_eq_right]
      intro heq
      exact hq₂ (Prod.ext (congrArg (fun t => t.1.2) heq).symm
        (congrArg (fun t => t.2.2) heq).symm)
  · intro q₁ hq₁
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro q₂
    rw [ite_eq_right]
    intro heq
    exact hq₁ (Prod.ext (congrArg (fun t => t.1.1) heq).symm
      (congrArg (fun t => t.2.1) heq).symm)

private theorem internalInfoCost_map_injective {A B T A' B' T' : Type*}
    [Finite A] [Finite B] [Finite T] [Finite A'] [Finite B'] [Finite T']
    (ν : PMF (A × B × T)) {fA : A → A'} {fB : B → B'} {fT : T → T'}
    (hfA : Function.Injective fA) (hfB : Function.Injective fB) (hfT : Function.Injective fT) :
    Communication.internalInfoCost (ν.map fun q => (fA q.1, fB q.2.1, fT q.2.2)) =
      Communication.internalInfoCost ν := by
  have hid : ν = ν.map fun q => (q.1, q.2.1, q.2.2) := (PMF.map_id ν).symm
  conv_rhs => rw [hid]
  rw [internalInfoCost_map, internalInfoCost_map]
  congr 1
  · calc condMutualInfo (ν.map fun q => (fB q.2.1, fA q.1, fT q.2.2))
        = condMutualInfo (ν.map fun q => (q.2.1, fA q.1, fT q.2.2)) :=
          condMutualInfo_map_congr_cond ν (fun q => fA q.1) (fun q => fT q.2.2) hfB
            (fun _ _ => rfl)
      _ = condMutualInfo (ν.map fun q => (q.2.1, fA q.1, q.2.2)) :=
          condMutualInfo_map_congr ν (fun q => q.2.1) (fun q => fA q.1) hfT (fun _ _ => rfl)
      _ = condMutualInfo (ν.map fun q => (q.2.1, q.2.2, fA q.1)) :=
          condMutualInfo_map_swap _ _ _ _
      _ = condMutualInfo (ν.map fun q => (q.2.1, q.2.2, q.1)) :=
          condMutualInfo_map_congr ν (fun q => q.2.1) (fun q => q.2.2) hfA (fun _ _ => rfl)
      _ = condMutualInfo (ν.map fun q => (q.2.1, q.1, q.2.2)) :=
          condMutualInfo_map_swap _ _ _ _
  · calc condMutualInfo (ν.map fun q => (fA q.1, fB q.2.1, fT q.2.2))
        = condMutualInfo (ν.map fun q => (q.1, fB q.2.1, fT q.2.2)) :=
          condMutualInfo_map_congr_cond ν (fun q => fB q.2.1) (fun q => fT q.2.2) hfA
            (fun _ _ => rfl)
      _ = condMutualInfo (ν.map fun q => (q.1, fB q.2.1, q.2.2)) :=
          condMutualInfo_map_congr ν (fun q => q.1) (fun q => fB q.2.1) hfT (fun _ _ => rfl)
      _ = condMutualInfo (ν.map fun q => (q.1, q.2.2, fB q.2.1)) :=
          condMutualInfo_map_swap _ _ _ _
      _ = condMutualInfo (ν.map fun q => (q.1, q.2.2, q.2.1)) :=
          condMutualInfo_map_congr ν (fun q => q.1) (fun q => q.2.2) hfB (fun _ _ => rfl)
      _ = condMutualInfo (ν.map fun q => (q.1, q.2.1, q.2.2)) :=
          condMutualInfo_map_swap _ _ _ _

/-- Comapping inputs and mapping outputs of a `FinitePrivateProtocol`. -/
private noncomputable def FinitePrivateProtocol.comapMap {U V W U' V' W' : Type*}
    (fX : U' → U) (fY : V' → V) (fZ : W → W') (P : FinitePrivateProtocol U V W) :
    FinitePrivateProtocol U' V' W' where
  aliceCoins := P.aliceCoins
  bobCoins := P.bobCoins
  rhoA := P.rhoA
  rhoB := P.rhoB
  proto := (P.proto.comap (Prod.map fX id) (Prod.map fY id)).map fZ

private theorem FinitePrivateProtocol.errorMass_comapMap_le {U V W U' V' W' : Type*}
    (fX : U' → U) (fY : V' → V) (fZ : W → W') (P : FinitePrivateProtocol U V W)
    {R : U → V → W → Prop} {R' : U' → V' → W' → Prop} {u' : U'} {v' : V'}
    (himpl : ∀ w, R (fX u') (fY v') w → R' u' v' (fZ w)) :
    (P.comapMap fX fY fZ).errorMass R' u' v' ≤ P.errorMass R (fX u') (fY v') := by
  refine MeasureTheory.OuterMeasure.mono _ fun r hr => ?_
  intro hR
  exact hr (by
    simp only [comapMap, Protocol.run_map, Protocol.run_comap, Prod.map_apply, id_eq]
    exact himpl _ hR)

private theorem FinitePrivateProtocol.internalInfoCost_comapMap_eq {U V W U' V' W' : Type*}
    [Finite U] [Finite V] [Finite U'] [Finite V']
    (fX : U' → U) (fY : V' → V) (fZ : W → W') (P : FinitePrivateProtocol U V W)
    (ν : PMF (U' × V')) (hfX : Function.Injective fX) (hfY : Function.Injective fY) :
    Communication.internalInfoCost ((P.comapMap fX fY fZ).transcriptLaw ν) =
      Communication.internalInfoCost (P.transcriptLaw (ν.map (Prod.map fX fY))) := by
  have hlc : (P.comapMap fX fY fZ).proto.leafCount = P.proto.leafCount := by
    simp only [comapMap, Protocol.leafCount_map, Protocol.leafCount_comap]
  let eLeaf : Fin P.proto.leafCount ≃ Fin (P.comapMap fX fY fZ).proto.leafCount :=
    (Fin.castOrderIso hlc).toEquiv.symm
  have hlaw : P.transcriptLaw (ν.map (Prod.map fX fY)) =
      ((P.comapMap fX fY fZ).transcriptLaw ν).map
        (fun q => (fX q.1, fY q.2.1, eLeaf.symm q.2.2)) := by
    simp only [transcriptLaw, inputLaw, comapMap, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    refine congrArg ν.bind (funext fun uv => congrArg P.rhoA.bind (funext fun rA =>
      congrArg (fun f => P.rhoB.map f) (funext fun rB => ?_)))
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    change (P.proto.leaf (fX uv.1, rA) (fY uv.2, rB)).val =
      (((P.proto.comap (Prod.map fX id) (Prod.map fY id)).map fZ).leaf (uv.1, rA) (uv.2, rB)).val
    rw [leaf_map_val, leaf_comap_val]
    rfl
  rw [hlaw, internalInfoCost_map_injective _ hfX hfY eLeaf.symm.injective]

private theorem infoComplexity_le_of_embedding {U V W U' V' W' : Type*}
    [Finite U] [Finite V] [Finite U'] [Finite V']
    {ε : ℝ} {R : U → V → W → Prop} {R' : U' → V' → W' → Prop}
    {A : Set U} {B : Set V} {A' : Set U'} {B' : Set V'}
    (fX : U' → U) (fY : V' → V) (fZ : W → W')
    (hfX : Function.Injective fX) (hfY : Function.Injective fY)
    (hA : ∀ u' ∈ A', fX u' ∈ A) (hB : ∀ v' ∈ B', fY v' ∈ B)
    (hR : ∀ u' ∈ A', ∀ v' ∈ B', ∀ w, R (fX u') (fY v') w → R' u' v' (fZ w))
    (ν : PMF (U' × V')) :
    MixedProtocol.infoComplexity ε R' A' B' ν ≤
      MixedProtocol.infoComplexity ε R A B (ν.map (Prod.map fX fY)) := by
  refine MixedProtocol.le_infoComplexity_iff.mpr fun π hπ => ?_
  let π' : MixedProtocol U' V' W' := π.map (FinitePrivateProtocol.comapMap fX fY fZ)
  have hsol : π'.Solves ε R' A' B' := by
    intro u' hu' v' hv'
    have hle : ∑' Q, π' Q * Q.errorMass R' u' v' ≤
        ∑' P, π P * P.errorMass R (fX u') (fY v') := by
      dsimp only [π']
      rw [tsum_map_mul]
      exact tsum_le_tsum fun P =>
        mul_le_mul_of_nonneg_left (P.errorMass_comapMap_le fX fY fZ (hR u' hu' v' hv')) zero_le
    have hfin : (∑' P, π P * P.errorMass R (fX u') (fY v')) ≠ ⊤ := by
      have h1 : (∑' P, π P * P.errorMass R (fX u') (fY v')) ≤ ∑' P, π P * 1 :=
        tsum_le_tsum fun P => mul_le_mul_of_nonneg_left (P.errorMass_le_one _ _ _) zero_le
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at h1
      exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
    exact (ENNReal.toReal_mono hfin hle).trans (hπ (fX u') (hA u' hu') (fY v') (hB v' hv'))
  have hcost : π'.internalInfoCost ν = π.internalInfoCost (ν.map (Prod.map fX fY)) := by
    dsimp only [π']
    rw [MixedProtocol.internalInfoCost, MixedProtocol.internalInfoCost, tsum_map_mul]
    exact tsum_congr fun P => by rw [P.internalInfoCost_comapMap_eq fX fY fZ ν hfX hfY]
  exact (MixedProtocol.infoComplexity_le_internalInfoCost hsol ν).trans_eq hcost

private theorem protocol_nonempty_output {U V W : Type*} (p : Protocol U V W) : Nonempty W := by
  induction p with
  | output w => exact ⟨w⟩
  | alice _ _ _ ih _ => exact ih
  | bob _ _ _ ih _ => exact ih

private def sumPairRel (R₁ : X₁ → Y₁ → Z₁ → Prop) (R₂ : X₂ → Y₂ → Z₂ → Prop) :
    Fin 2 → (X₁ ⊕ X₂) → (Y₁ ⊕ Y₂) → (Z₁ ⊕ Z₂) → Prop
  | ⟨0, _⟩, .inl x₁, .inl y₁, .inl z₁ => R₁ x₁ y₁ z₁
  | ⟨1, _⟩, .inr x₂, .inr y₂, .inr z₂ => R₂ x₂ y₂ z₂
  | _, _, _, _ => False

private def sumPairSet (A₁ : Set X₁) (A₂ : Set X₂) : Fin 2 → Set (X₁ ⊕ X₂) :=
  ![Sum.inl '' A₁, Sum.inr '' A₂]

private noncomputable def sumPairDist (μ₁ : PMF (X₁ × Y₁)) (μ₂ : PMF (X₂ × Y₂)) :
    Fin 2 → PMF ((X₁ ⊕ X₂) × (Y₁ ⊕ Y₂)) :=
  ![μ₁.map (Prod.map Sum.inl Sum.inl), μ₂.map (Prod.map Sum.inr Sum.inr)]

private def fromPairSum (p : X₁ × X₂) : Fin 2 → X₁ ⊕ X₂ :=
  ![Sum.inl p.1, Sum.inr p.2]

private def toPairSum (a₁₀ : X₁) (a₂₀ : X₂) (x : Fin 2 → X₁ ⊕ X₂) : X₁ × X₂ :=
  ((x 0).elim id fun _ => a₁₀, (x 1).elim (fun _ => a₂₀) id)

private theorem fromPairSum_injective : Function.Injective (fromPairSum (X₁ := X₁) (X₂ := X₂)) :=
  fun _ _ h => Prod.ext (Sum.inl.inj (congrFun h 0)) (Sum.inr.inj (congrFun h 1))

private theorem toPairSum_fromPairSum (a₁₀ : X₁) (a₂₀ : X₂) (p : X₁ × X₂) :
    toPairSum a₁₀ a₂₀ (fromPairSum p) = p := by
  rcases p with ⟨x₁, x₂⟩; rfl

private theorem piProd_sumPair_eq_map_pairProd [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    (μ₁ : PMF (X₁ × Y₁)) (μ₂ : PMF (X₂ × Y₂)) :
    piProd (sumPairDist μ₁ μ₂) =
      (pairProd μ₁ μ₂).map (Prod.map fromPairSum fromPairSum) := by
  classical
  let := Fintype.ofFinite X₁
  let := Fintype.ofFinite Y₁
  let := Fintype.ofFinite X₂
  let := Fintype.ofFinite Y₂
  ext ⟨x, y⟩
  rw [piProd_apply, Fin.prod_univ_two]
  conv_rhs => rw [PMF.map_apply, tsum_fintype]
  by_cases hform : ∃ pq : (X₁ × X₂) × (Y₁ × Y₂),
      (x, y) = (fromPairSum pq.1, fromPairSum pq.2)
  · obtain ⟨⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩, hxy⟩ := hform
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    rw [Finset.sum_eq_single ((x₁, x₂), (y₁, y₂))]
    · simp only [Prod.map_apply, ↓reduceIte, fromPairSum, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sumPairDist]
      have hinl : Function.Injective (Prod.map (Sum.inl : X₁ → X₁ ⊕ X₂) (Sum.inl : Y₁ → Y₁ ⊕ Y₂)) :=
        Sum.inl_injective.prodMap Sum.inl_injective
      have hinr : Function.Injective (Prod.map (Sum.inr : X₂ → X₁ ⊕ X₂) (Sum.inr : Y₂ → Y₁ ⊕ Y₂)) :=
        Sum.inr_injective.prodMap Sum.inr_injective
      have hm₁ : (μ₁.map (Prod.map Sum.inl Sum.inl)) (Sum.inl x₁, Sum.inl y₁) = μ₁ (x₁, y₁) :=
        map_apply_of_injective _ hinl (x₁, y₁)
      have hm₂ : (μ₂.map (Prod.map Sum.inr Sum.inr)) (Sum.inr x₂, Sum.inr y₂) = μ₂ (x₂, y₂) :=
        map_apply_of_injective _ hinr (x₂, y₂)
      rw [hm₁, hm₂, pairProd_apply]
    · intro pq' _ hpq'
      rw [ite_eq_right]
      intro heq
      exact hpq' (Prod.ext (fromPairSum_injective (congrArg Prod.fst heq).symm)
        (fromPairSum_injective (congrArg Prod.snd heq).symm))
    · intro h; exact absurd (Finset.mem_univ _) h
  · trans (0 : ℝ≥0∞)
    · by_cases h0 : ∃ (x₁ : X₁) (y₁ : Y₁), x 0 = Sum.inl x₁ ∧ y 0 = Sum.inl y₁
      · obtain ⟨x₁, y₁, hx0, hy0⟩ := h0
        have h1 : ¬ ∃ (x₂ : X₂) (y₂ : Y₂), x 1 = Sum.inr x₂ ∧ y 1 = Sum.inr y₂ := by
          rintro ⟨x₂, y₂, hx1, hy1⟩
          refine hform ⟨((x₁, x₂), (y₁, y₂)), Prod.ext ?_ ?_⟩
          · funext i; fin_cases i <;> simp [fromPairSum, hx0, hx1]
          · funext i; fin_cases i <;> simp [fromPairSum, hy0, hy1]
        have hz : sumPairDist μ₁ μ₂ 1 (x 1, y 1) = 0 := by
          simp only [sumPairDist, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
          rintro ⟨⟨x₂, y₂⟩, _, heq⟩
          exact h1 ⟨x₂, y₂, (congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
        rw [hz, mul_zero]
      · have hz : sumPairDist μ₁ μ₂ 0 (x 0, y 0) = 0 := by
          simp only [sumPairDist, Matrix.cons_val_zero]
          rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
          rintro ⟨⟨x₁, y₁⟩, _, heq⟩
          exact h0 ⟨x₁, y₁, (congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
        rw [hz, zero_mul]
    · symm
      exact Finset.sum_eq_zero fun pq _ => ite_eq_right fun heq => hform ⟨pq, heq⟩

private theorem internalInfoCost_comapMap_lift [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    (a₁₀ : X₁) (a₂₀ : X₂) (b₁₀ : Y₁) (b₂₀ : Y₂)
    (P : FinitePrivateProtocol (X₁ × X₂) (Y₁ × Y₂) (Z₁ × Z₂))
    (μ₁ : PMF (X₁ × Y₁)) (μ₂ : PMF (X₂ × Y₂)) :
    Communication.internalInfoCost
        ((P.comapMap (toPairSum a₁₀ a₂₀) (toPairSum b₁₀ b₂₀) fromPairSum).transcriptLaw
          (piProd (sumPairDist μ₁ μ₂))) =
      Communication.internalInfoCost (P.transcriptLaw (pairProd μ₁ μ₂)) := by
  have hlc : (P.comapMap (toPairSum a₁₀ a₂₀) (toPairSum b₁₀ b₂₀) fromPairSum).proto.leafCount =
      P.proto.leafCount := by
    simp only [FinitePrivateProtocol.comapMap, Protocol.leafCount_map, Protocol.leafCount_comap]
  let eLeaf : Fin P.proto.leafCount ≃
      Fin (P.comapMap (toPairSum a₁₀ a₂₀) (toPairSum b₁₀ b₂₀) fromPairSum).proto.leafCount :=
    (Fin.castOrderIso hlc).toEquiv.symm
  have hlaw :
      (P.comapMap (toPairSum a₁₀ a₂₀) (toPairSum b₁₀ b₂₀) fromPairSum).transcriptLaw
          (piProd (sumPairDist μ₁ μ₂)) =
        (P.transcriptLaw (pairProd μ₁ μ₂)).map
          (fun q => (fromPairSum q.1, fromPairSum q.2.1, eLeaf q.2.2)) := by
    rw [piProd_sumPair_eq_map_pairProd]
    simp only [FinitePrivateProtocol.transcriptLaw, FinitePrivateProtocol.inputLaw,
      FinitePrivateProtocol.comapMap, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine congrArg (pairProd μ₁ μ₂).bind (funext fun pq =>
      congrArg P.rhoA.bind (funext fun rA =>
        congrArg (fun f => P.rhoB.map f) (funext fun rB => ?_)))
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    change (((P.proto.comap (Prod.map (toPairSum a₁₀ a₂₀) id)
      (Prod.map (toPairSum b₁₀ b₂₀) id)).map fromPairSum).leaf
      (fromPairSum pq.1, rA) (fromPairSum pq.2, rB)).val = (P.proto.leaf (pq.1, rA) (pq.2, rB)).val
    rw [FinitePrivateProtocol.leaf_map_val, FinitePrivateProtocol.leaf_comap_val]
    simp only [Prod.map_apply, id_eq, toPairSum_fromPairSum]
  rw [hlaw, internalInfoCost_map_injective _ fromPairSum_injective fromPairSum_injective
    eLeaf.injective]

private theorem solves_comapMap_lift
    {ε : ℝ} {R₁ : X₁ → Y₁ → Z₁ → Prop} {R₂ : X₂ → Y₂ → Z₂ → Prop}
    {A₁ : Set X₁} {B₁ : Set Y₁} {A₂ : Set X₂} {B₂ : Set Y₂}
    (a₁₀ : X₁) (a₂₀ : X₂) (b₁₀ : Y₁) (b₂₀ : Y₂)
    {π : MixedProtocol (X₁ × X₂) (Y₁ × Y₂) (Z₁ × Z₂)}
    (hπ : π.Solves ε (ProductRel R₁ R₂) (A₁ ×ˢ A₂) (B₁ ×ˢ B₂)) :
    MixedProtocol.Solves
      (π.map (FinitePrivateProtocol.comapMap (toPairSum a₁₀ a₂₀) (toPairSum b₁₀ b₂₀)
        fromPairSum)) ε
      (fun x y z => ∀ i, sumPairRel R₁ R₂ i (x i) (y i) (z i))
      {x | ∀ i, x i ∈ sumPairSet A₁ A₂ i} {y | ∀ i, y i ∈ sumPairSet B₁ B₂ i} := by
  intro x hx y hy
  have hx0' : x 0 ∈ Sum.inl '' A₁ := hx 0
  have hx1' : x 1 ∈ Sum.inr '' A₂ := hx 1
  have hy0' : y 0 ∈ Sum.inl '' B₁ := hy 0
  have hy1' : y 1 ∈ Sum.inr '' B₂ := hy 1
  obtain ⟨x₁, hx₁, hx0⟩ := hx0'
  obtain ⟨x₂, hx₂, hx1⟩ := hx1'
  obtain ⟨y₁, hy₁, hy0⟩ := hy0'
  obtain ⟨y₂, hy₂, hy1⟩ := hy1'
  have hpx : toPairSum a₁₀ a₂₀ x = (x₁, x₂) := by
    simp only [toPairSum, ← hx0, ← hx1, Sum.elim_inl, Sum.elim_inr, id_eq]
  have hpy : toPairSum b₁₀ b₂₀ y = (y₁, y₂) := by
    simp only [toPairSum, ← hy0, ← hy1, Sum.elim_inl, Sum.elim_inr, id_eq]
  have hle : ∑' Q, (π.map (FinitePrivateProtocol.comapMap (toPairSum a₁₀ a₂₀)
        (toPairSum b₁₀ b₂₀) fromPairSum)) Q *
        Q.errorMass (fun x y z => ∀ i, sumPairRel R₁ R₂ i (x i) (y i) (z i)) x y ≤
      ∑' P, π P * P.errorMass (ProductRel R₁ R₂) (x₁, x₂) (y₁, y₂) := by
    rw [tsum_map_mul]
    refine tsum_le_tsum fun P => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← hpx, ← hpy]
    refine P.errorMass_comapMap_le (toPairSum a₁₀ a₂₀) (toPairSum b₁₀ b₂₀) fromPairSum
      fun ⟨z₁, z₂⟩ ⟨h1, h2⟩ i => ?_
    rw [hpx, hpy] at h1 h2
    fin_cases i
    · change sumPairRel R₁ R₂ 0 (x 0) (y 0) (fromPairSum (z₁, z₂) 0)
      rw [← hx0, ← hy0]; exact h1
    · change sumPairRel R₁ R₂ 1 (x 1) (y 1) (fromPairSum (z₁, z₂) 1)
      rw [← hx1, ← hy1]; exact h2
  have hfin : (∑' P, π P * P.errorMass (ProductRel R₁ R₂) (x₁, x₂) (y₁, y₂)) ≠ ⊤ := by
    have h1 : (∑' P, π P * P.errorMass (ProductRel R₁ R₂) (x₁, x₂) (y₁, y₂)) ≤ ∑' P, π P * 1 :=
      tsum_le_tsum fun P => mul_le_mul_of_nonneg_left (P.errorMass_le_one _ _ _) zero_le
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at h1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
  exact (ENNReal.toReal_mono hfin hle).trans (hπ (x₁, x₂) ⟨hx₁, hx₂⟩ (y₁, y₂) ⟨hy₁, hy₂⟩)

/-- **Heterogeneous 2-Relation BBCR / Braverman–Rao Direct Sum Theorem** [BravermanRao2011]:
for any two (possibly heterogeneous) finite search relations `R₁, R₂` on `A₁ × B₁` and `A₂ × B₂`
and any per-coordinate correlated distributions `μ₁, μ₂` supported on `A₁ × B₁` and `A₂ × B₂`,
`IC^{mix}_{μ₁, ε}(R₁) + IC^{mix}_{μ₂, ε}(R₂) ≤ IC^{mix}_{μ₁ ⊗ μ₂, ε}(R₁ × R₂)`. -/
theorem add_mixedInfoComplexity_le_productRel [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    (ε : ℝ) (R₁ : X₁ → Y₁ → Z₁ → Prop) (R₂ : X₂ → Y₂ → Z₂ → Prop)
    (A₁ : Set X₁) (B₁ : Set Y₁) (A₂ : Set X₂) (B₂ : Set Y₂)
    (μ₁ : PMF (X₁ × Y₁)) (μ₂ : PMF (X₂ × Y₂))
    (hμ₁ : ∀ q ∈ μ₁.support, q.1 ∈ A₁ ∧ q.2 ∈ B₁)
    (hμ₂ : ∀ q ∈ μ₂.support, q.1 ∈ A₂ ∧ q.2 ∈ B₂) :
    MixedProtocol.infoComplexity ε R₁ A₁ B₁ μ₁ +
      MixedProtocol.infoComplexity ε R₂ A₂ B₂ μ₂ ≤
      MixedProtocol.infoComplexity ε (ProductRel R₁ R₂) (A₁ ×ˢ A₂) (B₁ ×ˢ B₂)
        (pairProd μ₁ μ₂) := by
  refine MixedProtocol.le_infoComplexity_iff.mpr fun π hπ => ?_
  obtain ⟨P₀, _⟩ := π.support_nonempty
  obtain ⟨⟨z₁₀, z₂₀⟩⟩ : Nonempty (Z₁ × Z₂) := protocol_nonempty_output P₀.proto
  obtain ⟨⟨a₁₀, b₁₀⟩, _⟩ := μ₁.support_nonempty
  obtain ⟨⟨a₂₀, b₂₀⟩, _⟩ := μ₂.support_nonempty
  have hμsum : ∀ j : Fin 2, ∀ q ∈ (sumPairDist μ₁ μ₂ j).support,
      q.1 ∈ sumPairSet A₁ A₂ j ∧ q.2 ∈ sumPairSet B₁ B₂ j := by
    intro j q hq
    fin_cases j
    · change q ∈ (μ₁.map (Prod.map Sum.inl Sum.inl)).support at hq
      rw [PMF.mem_support_map_iff] at hq
      obtain ⟨q₁, hq₁, rfl⟩ := hq
      exact ⟨⟨q₁.1, (hμ₁ q₁ hq₁).1, rfl⟩, ⟨q₁.2, (hμ₁ q₁ hq₁).2, rfl⟩⟩
    · change q ∈ (μ₂.map (Prod.map Sum.inr Sum.inr)).support at hq
      rw [PMF.mem_support_map_iff] at hq
      obtain ⟨q₂, hq₂, rfl⟩ := hq
      exact ⟨⟨q₂.1, (hμ₂ q₂ hq₂).1, rfl⟩, ⟨q₂.2, (hμ₂ q₂ hq₂).2, rfl⟩⟩
  have hIC₁ : MixedProtocol.infoComplexity ε R₁ A₁ B₁ μ₁ ≤
      MixedProtocol.infoComplexity ε (sumPairRel R₁ R₂ 0) (sumPairSet A₁ A₂ 0)
        (sumPairSet B₁ B₂ 0) (sumPairDist μ₁ μ₂ 0) :=
    infoComplexity_le_of_embedding (A := Sum.inl '' A₁) (B := Sum.inl '' B₁)
      Sum.inl Sum.inl (Sum.elim id fun _ => z₁₀)
      Sum.inl_injective Sum.inl_injective
      (fun x hx => ⟨x, hx, rfl⟩) (fun y hy => ⟨y, hy, rfl⟩)
      (fun _ _ _ _ w hw => by cases w with | inl z₁ => exact hw | inr _ => exact False.elim hw) μ₁
  have hIC₂ : MixedProtocol.infoComplexity ε R₂ A₂ B₂ μ₂ ≤
      MixedProtocol.infoComplexity ε (sumPairRel R₁ R₂ 1) (sumPairSet A₁ A₂ 1)
        (sumPairSet B₁ B₂ 1) (sumPairDist μ₁ μ₂ 1) :=
    infoComplexity_le_of_embedding (A := Sum.inr '' A₂) (B := Sum.inr '' B₂)
      Sum.inr Sum.inr (Sum.elim (fun _ => z₂₀) id)
      Sum.inr_injective Sum.inr_injective
      (fun x hx => ⟨x, hx, rfl⟩) (fun y hy => ⟨y, hy, rfl⟩)
      (fun _ _ _ _ w hw => by cases w with | inl _ => exact False.elim hw | inr z₂ => exact hw) μ₂
  let πsum : MixedProtocol (Fin 2 → X₁ ⊕ X₂) (Fin 2 → Y₁ ⊕ Y₂) (Fin 2 → Z₁ ⊕ Z₂) :=
    π.map (FinitePrivateProtocol.comapMap (toPairSum a₁₀ a₂₀) (toPairSum b₁₀ b₂₀) fromPairSum)
  have hsol_sum := solves_comapMap_lift a₁₀ a₂₀ b₁₀ b₂₀ hπ
  have hcost_sum :
      πsum.internalInfoCost (piProd (sumPairDist μ₁ μ₂)) = π.internalInfoCost (pairProd μ₁ μ₂) := by
    dsimp only [πsum]
    rw [MixedProtocol.internalInfoCost, MixedProtocol.internalInfoCost, tsum_map_mul]
    exact tsum_congr fun P => congrArg (π P * ENNReal.ofReal ·)
      (internalInfoCost_comapMap_lift a₁₀ a₂₀ b₁₀ b₂₀ P μ₁ μ₂)
  have hsum2 := sum_mixedInfoComplexity_le_piProd ε (sumPairRel R₁ R₂) (sumPairSet A₁ A₂)
    (sumPairSet B₁ B₂) (sumPairDist μ₁ μ₂) hμsum
  rw [Fin.sum_univ_two] at hsum2
  exact (add_le_add hIC₁ hIC₂).trans
    (hsum2.trans ((MixedProtocol.infoComplexity_le_internalInfoCost hsol_sum
      (piProd (sumPairDist μ₁ μ₂))).trans_eq hcost_sum))

/-- **Heterogeneous 2-Relation BBCR Communication Lower Bound
(`IC^{mix}_{μ₁, ε}(R₁) + IC^{mix}_{μ₂, ε}(R₂) ≤ CC^{pub}_ε(R₁ × R₂)`):**
solving two independent heterogeneous search relations `R₁, R₂` simultaneously with error `≤ ε`
requires public-coin communication at least the sum of their mixed internal information
complexities under any distributions `μ₁, μ₂` supported on `A₁ × B₁` and `A₂ × B₂`. -/
theorem add_mixedInfoComplexity_le_ecomplexity_productRel
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    (ε : ℝ) (R₁ : X₁ → Y₁ → Z₁ → Prop) (R₂ : X₂ → Y₂ → Z₂ → Prop)
    (A₁ : Set X₁) (B₁ : Set Y₁) (A₂ : Set X₂) (B₂ : Set Y₂)
    (μ₁ : PMF (X₁ × Y₁)) (μ₂ : PMF (X₂ × Y₂))
    (hμ₁ : ∀ q ∈ μ₁.support, q.1 ∈ A₁ ∧ q.2 ∈ B₁)
    (hμ₂ : ∀ q ∈ μ₂.support, q.1 ∈ A₂ ∧ q.2 ∈ B₂) :
    MixedProtocol.infoComplexity ε R₁ A₁ B₁ μ₁ +
      MixedProtocol.infoComplexity ε R₂ A₂ B₂ μ₂ ≤
      PublicCoin.ecomplexity ε (ProductRel R₁ R₂) (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) :=
  (add_mixedInfoComplexity_le_productRel ε R₁ R₂ A₁ B₁ A₂ B₂ μ₁ μ₂ hμ₁ hμ₂).trans
    (MixedProtocol.infoComplexity_le_ecomplexity ε (ProductRel R₁ R₂)
      (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) (pairProd μ₁ μ₂))

end HeterogeneousDirectSum

end Cslib.Communication
