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
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.MutualInformation.KLBridge
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Information-Cost Direct Sum Theorems (Mixed Public and Private Coins)

This file develops a mixed public+private-coin information-complexity model and proves
information-cost direct sum theorems for `k` independent (possibly per-coordinate correlated)
instances of a communication search relation `R`, following the prefix/suffix coordinate-embedding
method of Barak–Braverman–Chen–Rao and Braverman–Rao [BravermanRao2011] (and the direct-sum
paradigm of [KarchmerRazWigderson1995]).

## Model conventions

Two conventions match `CslibFrontier.Computability.Communication.Information` and are worth
noting when comparing against the literature:

1. **Arbitrary finite private-coin distributions (`FinitePrivateProtocol`, `MixedProtocol`):**
   each player holds an arbitrary finite `PMF` over `Fin n` rather than uniform bitstrings
   (`PrivateCoin`). This lets Alice and Bob sample conditional suffix/prefix distributions
   `X_{>i} | Y_{>i}` and `Y_{<i} | X_{<i}` exactly without dyadic rounding loss.
2. **Worst-case error on `A × B` (`MixedProtocol.Solves`):** matching `PublicCoin.Solves` and
   `PublicCoin.infoComplexity`, correctness requires error at most `ε` on every input pair
   `(x, y) ∈ A × B` (rather than distributional error averaged over `μ`), with `μ` supported on
   `A × B`.

## Main definitions

* `Cslib.Communication.piProd`: independent `k`-tuple joint distribution `⨂_{i : Fin k} μ i` over
  `(Fin k → X) × (Fin k → Y)`, allowing arbitrary correlation between `X_i` and `Y_i` within each
  coordinate `i`.
* `Cslib.Communication.SimulRel`: `k`-fold simultaneous relation
  `fun x y z => ∀ i, R (x i) (y i) (z i)`.
* `Cslib.Communication.FinitePrivateProtocol`, `Cslib.Communication.MixedProtocol`: mixed public
  plus arbitrary finite private-coin protocols, with `MixedProtocol.errorProb`,
  `MixedProtocol.Solves`, `MixedProtocol.internalInfoCost`, `MixedProtocol.externalInfoCost`,
  `MixedProtocol.infoComplexity`, and `MixedProtocol.externalInfoComplexity`.
* `Cslib.Communication.coordMarginalLaw`, `Cslib.Communication.condInternalInfoCostPrefixSuffix`:
  per-coordinate marginal transcript law and prefix/suffix-conditioned internal information cost
  `I(T; X_i | X_{<i}, Y_{>i}, Y_i) + I(T; Y_i | X_{<i}, Y_{>i}, X_i)`.

## Main results

* `Cslib.Communication.MixedProtocol.infoComplexity_le_publicCoin`,
  `Cslib.Communication.MixedProtocol.infoComplexity_le_ecomplexity`: mixed information complexity
  is at most `PublicCoin.infoComplexity` and `PublicCoin.ecomplexity`.
* `Cslib.Communication.sum_externalInfoCost_coordMarginal_le`: external information cost
  superadditivity `∑ i, I(T; X_i Y_i) ≤ I(T; X Y)` on independent input pairs `piProd μ`.
* `Cslib.Communication.sum_condInternalInfoCostPrefixSuffix_le`: internal information cost
  superadditivity
  `∑ i, (I(T; X_i | X_{<i}, Y_{>i}, Y_i) + I(T; Y_i | X_{<i}, Y_{>i}, X_i))`
  `≤ I(T; X | Y) + I(T; Y | X)`
  on arbitrary independent-coordinate distributions `piProd μ`.
* `Cslib.Communication.sum_mixedInfoComplexity_le_piProd`,
  `Cslib.Communication.directSum_mixedInfoComplexity`: indexed and homogeneous internal
  information-cost direct sum theorems for `MixedProtocol` [BravermanRao2011].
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

variable {X Y Z : Type*}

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

/-- A **mixed public+private-coin protocol**: public randomness draws a `FinitePrivateProtocol`,
which is then executed with independent private coins for Alice and Bob. -/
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
  let e : (X × Y) × Fin P.aliceCoins × Fin P.bobCoins ≃
      (X × Fin P.aliceCoins) × (Y × Fin P.bobCoins) :=
    { toFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
      invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hlaw : P.inputLaw μ =
      (μ.bind fun xy => (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).map (xy, ·)).map e := by
    simp only [inputLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, e, Equiv.coe_fn_mk]
  rw [hlaw, map_equiv_apply, bind_map_prodMk_apply, bind_map_prodMk_apply, mul_assoc]
  rfl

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

private theorem infoCost_map_leaf_cast [Finite X] [Finite Y] {n m : ℕ} (h : n = m)
    (law : PMF (X × Y × Fin n)) :
    Communication.internalInfoCost (law.map fun (x, y, t) => (x, y, Fin.cast h t)) =
      Communication.internalInfoCost law ∧
    Communication.externalInfoCost (law.map fun (x, y, t) => (x, y, Fin.cast h t)) =
      Communication.externalInfoCost law := by
  have hid : law = law.map fun q => (q.1, q.2.1, q.2.2) := (PMF.map_id _).symm
  constructor
  · conv_rhs => rw [hid]
    exact internalInfoCost_map_congr law (fun q => q.1) (fun q => q.2.1)
      (Fin.cast_injective h) (fun _ _ => rfl)
  · conv_rhs => rw [hid]
    exact externalInfoCost_map_congr law (fun q => q.1) (fun q => q.2.1)
      (Fin.cast_injective h) (fun _ _ => rfl)

theorem transcriptLaw_ofProtocol (p : Protocol X Y Z) (μ : PMF (X × Y)) :
    (ofProtocol p).transcriptLaw μ =
      (p.transcriptLaw μ).map fun (x, y, t) =>
        (x, y, Fin.cast (Protocol.leafCount_comap Prod.fst Prod.fst p).symm t) := by
  dsimp only [transcriptLaw, inputLaw, ofProtocol]
  rw [Protocol.transcriptLaw_eq]
  simp only [PMF.map_bind, PMF.map_comp, PMF.pure_bind, Function.comp_def]
  refine congrArg μ.bind (funext fun xy => ?_)
  have hleaf : (p.comap Prod.fst Prod.fst).leaf (xy.1, (0 : Fin 1)) (xy.2, (0 : Fin 1)) =
      Fin.cast (Protocol.leafCount_comap Prod.fst Prod.fst p).symm (p.leaf xy.1 xy.2) :=
    Fin.ext (Protocol.leaf_comap_val Prod.fst Prod.fst p (xy.1, (0 : Fin 1)) (xy.2, (0 : Fin 1)))
  rw [PMF.map, PMF.pure_bind]
  exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl hleaf))

theorem internalInfoCost_ofProtocol [Finite X] [Finite Y] (p : Protocol X Y Z)
    (μ : PMF (X × Y)) :
    Communication.internalInfoCost ((ofProtocol p).transcriptLaw μ) =
      Communication.internalInfoCost (p.transcriptLaw μ) := by
  rw [transcriptLaw_ofProtocol]
  exact (infoCost_map_leaf_cast _ _).1

theorem externalInfoCost_ofProtocol [Finite X] [Finite Y] (p : Protocol X Y Z)
    (μ : PMF (X × Y)) :
    Communication.externalInfoCost ((ofProtocol p).transcriptLaw μ) =
      Communication.externalInfoCost (p.transcriptLaw μ) := by
  rw [transcriptLaw_ofProtocol]
  exact (infoCost_map_leaf_cast _ _).2

theorem errorMass_ofFinite {ΩA ΩB : Type*} [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    (ofFinite ρA ρB p).errorMass R x y =
      (ρA.bind fun rA => ρB.map (rA, ·)).toOuterMeasure
        {r | ¬ R x y (p.run (x, r.1) (y, r.2))} := by
  let := Fintype.ofFinite ΩA
  let := Fintype.ofFinite ΩB
  let eA := Fintype.equivFin ΩA
  let eB := Fintype.equivFin ΩB
  rw [errorMass, ofFinite]
  have hlaw : ((ρA.map eA).bind fun rA => (ρB.map eB).map (rA, ·)) =
      (ρA.bind fun rA => ρB.map (rA, ·)).map (Prod.map eA eB) := by
    simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply]
  dsimp only
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  congr 1
  ext ⟨rA, rB⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_apply, Protocol.run_comap,
    id_eq, eA, eB, Equiv.symm_apply_apply]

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
  exact (Protocol.leaf_comap_val (Prod.map id eA.symm) (Prod.map id eB.symm) p
    (xy.1, eA rA) (xy.2, eB rB)).trans
    (by simp only [Prod.map_apply, id_eq, Equiv.symm_apply_apply]; rfl)

theorem internalInfoCost_ofFinite [Finite X] [Finite Y] {ΩA ΩB : Type*}
    [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z) (μ : PMF (X × Y)) :
    Communication.internalInfoCost ((ofFinite ρA ρB p).transcriptLaw μ) =
      Communication.internalInfoCost
        (μ.bind fun xy => ρA.bind fun rA => ρB.map fun rB =>
          (xy.1, xy.2, p.leaf (xy.1, rA) (xy.2, rB))) := by
  have htr := transcriptLaw_ofFinite_eq ρA ρB p μ
  dsimp only at htr
  rw [htr]
  exact (infoCost_map_leaf_cast _ _).1

theorem externalInfoCost_ofFinite [Finite X] [Finite Y] {ΩA ΩB : Type*}
    [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z) (μ : PMF (X × Y)) :
    Communication.externalInfoCost ((ofFinite ρA ρB p).transcriptLaw μ) =
      Communication.externalInfoCost
        (μ.bind fun xy => ρA.bind fun rA => ρB.map fun rB =>
          (xy.1, xy.2, p.leaf (xy.1, rA) (xy.2, rB))) := by
  have htr := transcriptLaw_ofFinite_eq ρA ρB p μ
  dsimp only at htr
  rw [htr]
  exact (infoCost_map_leaf_cast _ _).2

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
          · have hl : P.proto.leaf (x, rA) (y, rB) ≠ t :=
              fun h => hA (Protocol.leaf_eq_iff.mp h).1
            simp only [Prod.mk.injEq, and_true, hA, ↓reduceIte, zero_mul]
            rw [ite_eq_right (fun h => hl h.symm)]
        · intro y' _ hy'
          refine Finset.sum_eq_zero fun rB _ => ?_
          rw [ite_eq_right]
          intro h
          exact hy' (congrArg (fun q => q.2.2) h).symm
        · intro hy
          exact absurd (Finset.mem_univ y) hy
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun rA _ => Finset.sum_eq_zero fun v _ => ?_
        rw [ite_eq_right]
        intro h
        exact hx' (congrArg (fun q => q.2.1) h).symm
      · intro hx
        exact absurd (Finset.mem_univ x) hx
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

/-- **Mixed internal information complexity** `IC^{mix}_{μ, ε}(R)`: the least internal information
cost of a mixed public+private-coin protocol solving `R` on `A × B` with worst-case error `≤ ε`,
or `⊤` if none exists. -/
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

/-! ### Section 3: Prefix/suffix coordinate factorization and superadditivity on `piProd μ` -/

section PrefixSuffixFactorization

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

/-- Equivalence splitting `(X, Y)` at coordinate `i` into public context `W_i = (X_{<i}, Y_{>i})`
and remaining coordinates `((X_i, Y_i), X_{>i}, Y_{<i})`. -/
private def splitPairEquiv (X Y : Type*) {k : ℕ} (i : Fin k) :
    (Fin k → X) × (Fin k → Y) ≃
      (({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) ×
        ((X × Y) × ({j : Fin k // i < j} → X) × ({j : Fin k // j < i} → Y)) where
  toFun xy := ((prefixAt i xy.1, suffixAt i xy.2),
    ((xy.1 i, xy.2 i), suffixAt i xy.1, prefixAt i xy.2))
  invFun t := (spliceCoord i t.1.1 t.2.1.1 t.2.2.1, spliceCoord i t.2.2.2 t.2.1.2 t.1.2)
  left_inv xy := Prod.ext (spliceCoord_prefix_suffix i xy.1) (spliceCoord_prefix_suffix i xy.2)
  right_inv t := by
    refine Prod.ext (Prod.ext (funext fun j => spliceCoord_lt j.property _ _ _)
        (funext fun j => spliceCoord_gt j.property _ _ _))
      (Prod.ext (Prod.ext (spliceCoord_self i _ _ _) (spliceCoord_self i _ _ _))
        (Prod.ext (funext fun j => spliceCoord_gt j.property _ _ _)
          (funext fun j => spliceCoord_lt j.property _ _ _)))

/-- Public-coin distribution of `W_i = (X_{<i}, Y_{>i})` under `piProd μ`. -/
private noncomputable def publicPrefixSuffixLaw [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    PMF (({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :=
  (PMF.pi fun j : {j : Fin k // j < i} => (μ j.val).map Prod.fst).bind fun xpre =>
    (PMF.pi fun j : {j : Fin k // i < j} => (μ j.val).map Prod.snd).map (xpre, ·)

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

/-- Conditional law of `((X_i, Y_i), X_{>i}, Y_{<i})` given `W_i = w`. -/
private noncomputable def embedInputRest [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k)
    (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :
    PMF ((X × Y) × ({j : Fin k // i < j} → X) × ({j : Fin k // j < i} → Y)) :=
  (μ i).bind fun xy =>
    ((aliceSuffixDist μ i w.2).bind fun xsuf => (bobPrefixDist μ i w.1).map (xsuf, ·)).map (xy, ·)

/-- Conditional law of full inputs `(X, Y)` given public prefix/suffix `W_i = w`. -/
private noncomputable def embedInputLaw [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k)
    (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :
    PMF ((Fin k → X) × (Fin k → Y)) :=
  (embedInputRest μ i w).map fun t =>
    (spliceCoord i w.1 t.1.1 t.2.1, spliceCoord i t.2.2 t.1.2 w.2)

/-- Exact product factorization of `piProd μ` under `splitPairEquiv X Y i`: sampling `(X, Y)` from
`piProd μ` is identical to sampling `W_i = (X_{<i}, Y_{>i})` from `publicPrefixSuffixLaw μ i` and
then independently sampling `(X_i, Y_i) ~ μ i`, `X_{>i} ~ aliceSuffixDist μ i w.2`, and
`Y_{<i} ~ bobPrefixDist μ i w.1`. -/
private theorem piProd_map_splitPairEquiv [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    (piProd μ).map (splitPairEquiv X Y i) =
      (publicPrefixSuffixLaw μ i).bind fun w => (embedInputRest μ i w).map (w, ·) := by
  ext ⟨w, xy, xsuf, ypre⟩
  rw [map_equiv_apply, bind_map_prodMk_apply, embedInputRest, bind_map_prodMk_apply,
    bind_map_prodMk_apply, publicPrefixSuffixLaw, bind_map_prodMk_apply,
    aliceSuffixDist, bobPrefixDist, pi_apply, pi_apply, pi_apply, pi_apply, piProd_apply]
  dsimp only [splitPairEquiv, Equiv.coe_fn_symm_mk]
  have hsplit : ∀ f : Fin k → ℝ≥0∞,
      ∏ j : Fin k, f j =
        (∏ j : {j : Fin k // j < i}, f j.val) * f i * (∏ j : {j : Fin k // i < j}, f j.val) := by
    intro f
    have hge : (∏ j : {j : Fin k // ¬ j < i}, f j.val) =
        f i * ∏ j : {j : Fin k // i < j}, f j.val := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : {j : Fin k // ¬ j < i} => j.val = i)]
      have heq1 : (∏ j : {j : {j : Fin k // ¬ j < i} // j.val = i}, f j.val.val) = f i := by
        refine Finset.prod_eq_single (⟨⟨i, lt_irrefl i⟩, rfl⟩ :
            {j : {j : Fin k // ¬ j < i} // j.val = i}) ?_ ?_
        · rintro ⟨⟨_, _⟩, hji⟩ _ hne
          exact absurd (Subtype.ext (Subtype.ext hji)) hne
        · intro h
          exact absurd (Finset.mem_univ _) h
      let eGt : {j : {j : Fin k // ¬ j < i} // j.val ≠ i} ≃ {j : Fin k // i < j} :=
        { toFun := fun j => ⟨j.val.val, lt_of_le_of_ne (not_lt.mp j.val.property) j.property.symm⟩
          invFun := fun j => ⟨⟨j.val, not_lt_of_gt j.property⟩, ne_of_gt j.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [heq1, Fintype.prod_equiv eGt (fun j => f j.val.val) (fun j => f j.val) (fun _ => rfl)]
    rw [← Fintype.prod_subtype_mul_prod_subtype (· < i) f, hge, mul_assoc]
  rw [hsplit, spliceCoord_self, spliceCoord_self]
  have hpre : (∏ j : {j : Fin k // j < i}, ((μ j.val).map Prod.fst) (w.1 j)) *
      (∏ j : {j : Fin k // j < i}, conditionalSnd (μ j.val) (w.1 j) (ypre j)) =
      ∏ j : {j : Fin k // j < i},
        μ j.val (spliceCoord i w.1 xy.1 xsuf j.val, spliceCoord i ypre xy.2 w.2 j.val) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [spliceCoord_lt j.property, spliceCoord_lt j.property, marginal_mul_conditionalSnd]
  have hsuf : (∏ j : {j : Fin k // i < j}, ((μ j.val).map Prod.snd) (w.2 j)) *
      (∏ j : {j : Fin k // i < j},
        conditionalSnd ((μ j.val).map Prod.swap) (w.2 j) (xsuf j)) =
      ∏ j : {j : Fin k // i < j},
        μ j.val (spliceCoord i w.1 xy.1 xsuf j.val, spliceCoord i ypre xy.2 w.2 j.val) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hfst_swap : ((μ j.val).map Prod.swap).map Prod.fst = (μ j.val).map Prod.snd := by
      rw [PMF.map_comp]
      rfl
    rw [spliceCoord_gt j.property, spliceCoord_gt j.property, ← hfst_swap,
      marginal_mul_conditionalSnd, show (w.2 j, xsuf j) = Prod.swap (xsuf j, w.2 j) from rfl,
      map_apply_of_injective _ Prod.swap_injective]
  rw [← hpre, ← hsuf]
  ring

private theorem piProd_map_prefixSuffix_eq_bind [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    (piProd μ).map (fun xy => ((prefixAt i xy.1, suffixAt i xy.2), xy)) =
      (publicPrefixSuffixLaw μ i).bind fun w => (embedInputLaw μ i w).map (w, ·) := by
  have h := congrArg (PMF.map fun t => (t.1, (splitPairEquiv X Y i).symm t))
    (piProd_map_splitPairEquiv μ i)
  simp only [embedInputLaw, PMF.map_comp, PMF.map_bind, Function.comp_def,
    Equiv.symm_apply_apply] at h ⊢
  exact h

private theorem publicPrefixSuffixLaw_eq_map [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    publicPrefixSuffixLaw μ i = (piProd μ).map fun xy => (prefixAt i xy.1, suffixAt i xy.2) := by
  have h := congrArg (PMF.map Prod.fst) (piProd_map_prefixSuffix_eq_bind μ i)
  rw [map_fst_bind_pair, PMF.map_comp] at h
  exact h.symm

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
      rw [PMF.map_comp]
      rfl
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

/-- Conditional independence `X_i ⊥ Y_{<i} | (X_{<i}, Y_{>i}, Y_i)` under `piProd μ`. -/
private theorem piProd_condIndep_alice [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    MutualInformation.CondIndep (piProd μ) (fun xy => xy.1 i) (fun xy => prefixAt i xy.2)
      (fun xy => ((prefixAt i xy.1, suffixAt i xy.2), xy.2 i)) := by
  let eOut :
      (({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) ×
        ((X × Y) × ({j : Fin k // j < i} → Y)) ≃
      ((({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) × Y) ×
        X × ({j : Fin k // j < i} → Y) :=
    { toFun := fun t => ((t.1, t.2.1.2), t.2.1.1, t.2.2)
      invFun := fun q => (q.1.1, (q.2.1, q.1.2), q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hlaw : ((piProd μ).map fun xy =>
      (((prefixAt i xy.1, suffixAt i xy.2), xy.2 i), xy.1 i, prefixAt i xy.2)) =
      ((publicPrefixSuffixLaw μ i).bind fun w =>
        ((μ i).bind fun xy => (bobPrefixDist μ i w.1).map (xy, ·)).map (w, ·)).map eOut := by
    have h := congrArg (PMF.map fun t => eOut (t.1, t.2.1, t.2.2.2))
      (piProd_map_splitPairEquiv μ i)
    simp only [PMF.map_comp, PMF.map_bind, embedInputRest, Function.comp_def] at h ⊢
    refine h.trans (congrArg _ (funext fun w => congrArg _ (funext fun xy => ?_)))
    exact PMF.bind_const _ _
  rw [MutualInformation.condIndep_iff, hlaw]
  refine condMutualInfo_eq_zero_of_apply_eq_mul _
    (fun c xi => publicPrefixSuffixLaw μ i c.1 * μ i (xi, c.2))
    (fun c ypre => bobPrefixDist μ i c.1.1 ypre) fun ⟨w, yi⟩ xi ypre => ?_
  rw [map_equiv_apply, bind_map_prodMk_apply, bind_map_prodMk_apply, mul_assoc]
  rfl

/-- First half of internal information superadditivity on an arbitrary joint law `ν` whose `(X, Y)`
marginal is `piProd μ`: `∑ i, I(X_i; T | (X_{<i}, Y_{>i}), Y_i) ≤ I(X; T | Y)`. -/
private theorem sum_condMutualInfo_alice_le {k : ℕ} {τ : Type*} [Finite X] [Finite Y] [Finite τ]
    (μ : Fin k → PMF (X × Y)) (ν : PMF (((Fin k → X) × (Fin k → Y)) × τ))
    (hfst : ν.map Prod.fst = piProd μ) :
    ∑ i : Fin k, condMutualInfo
        (ν.map fun q => (((prefixAt i q.1.1, suffixAt i q.1.2), q.1.2 i), q.1.1 i, q.2)) ≤
      condMutualInfo (ν.map fun q => (q.1.2, q.1.1, q.2)) := by
  rw [← MutualInformation.sum_condMutualInfo_maskedPrefix ν (fun q => q.1.2) (fun q => q.1.1)
    Prod.snd]
  refine Finset.sum_le_sum fun i _ => ?_
  let eMask : ((Fin k → Y) × ({j : Fin k // j < i} → X)) →
      ((Fin k → Y) × (Fin k → Option X)) :=
    Prod.map id fun f j => if h : j < i then some (f ⟨j, h⟩) else none
  have heMask : Function.Injective eMask :=
    Function.injective_id.prodMap fun f₁ f₂ h => funext fun j => by
      have := congrFun h j.val
      simpa only [j.property, ↓reduceDIte, Option.some.injEq] using this
  have hmask : condMutualInfo (ν.map fun q =>
      ((q.1.2, MutualInformation.maskedPrefix q.1.1 i), q.1.1 i, q.2)) =
      condMutualInfo (ν.map fun q => ((q.1.2, prefixAt i q.1.1), q.1.1 i, q.2)) :=
    condMutualInfo_map_congr_cond ν (fun q => q.1.1 i) Prod.snd heMask fun q _ =>
      Prod.ext rfl (funext fun j => by
        dsimp only [MutualInformation.maskedPrefix, prefixAt, eMask, Prod.map_apply]
        split_ifs <;> rfl)
  let eCond : (Fin k → Y) × ({j : Fin k // j < i} → X) ≃
      ((({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) × Y) ×
        ({j : Fin k // j < i} → Y) :=
    { toFun := fun p => (((p.2, suffixAt i p.1), p.1 i), prefixAt i p.1)
      invFun := fun q => (spliceCoord i q.2 q.1.2 q.1.1.2, q.1.1.1)
      left_inv := fun p => Prod.ext (spliceCoord_prefix_suffix i p.1) rfl
      right_inv := fun q => Prod.ext (Prod.ext (Prod.ext rfl
        (funext fun j => spliceCoord_gt j.property _ _ _)) (spliceCoord_self i _ _ _))
        (funext fun j => spliceCoord_lt j.property _ _ _) }
  rw [hmask, ← condMutualInfo_map_congr_cond ν (fun q => q.1.1 i) Prod.snd
    (e := eCond) eCond.injective (fun _ _ => rfl)]
  refine MutualInformation.condMutualInfo_le_of_condIndep_left ν
    (fun q => q.1.1 i) Prod.snd (fun q => ((prefixAt i q.1.1, suffixAt i q.1.2), q.1.2 i))
    (fun q => prefixAt i q.1.2) ?_
  have hlaw : (ν.map fun q =>
      (((prefixAt i q.1.1, suffixAt i q.1.2), q.1.2 i), q.1.1 i, prefixAt i q.1.2)) =
      (piProd μ).map fun xy =>
        (((prefixAt i xy.1, suffixAt i xy.2), xy.2 i), xy.1 i, prefixAt i xy.2) := by
    rw [← hfst, PMF.map_comp]
    rfl
  rw [MutualInformation.condIndep_iff, hlaw]
  exact (MutualInformation.condIndep_iff ..).mp (piProd_condIndep_alice μ i)

/-- General internal information superadditivity on any transcript law `law` over
`(Fin k → X) × (Fin k → Y) × τ` whose `(X, Y)` marginal is `piProd μ`. -/
private theorem sum_internalInfoCost_prefixSuffix_le_of_transcriptLaw {k : ℕ} {τ : Type*}
    [Finite X] [Finite Y] [Finite τ]
    (μ : Fin k → PMF (X × Y)) (law : PMF ((Fin k → X) × (Fin k → Y) × τ))
    (hmarg : law.map (fun q => (q.1, q.2.1)) = piProd μ) :
    ∑ i : Fin k,
      (condMutualInfo
          (law.map fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.2.1 i), q.1 i, q.2.2)) +
        condMutualInfo
          (law.map fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.1 i), q.2.1 i, q.2.2))) ≤
      Communication.internalInfoCost law := by
  let ν : PMF (((Fin k → X) × (Fin k → Y)) × τ) := law.map fun q => ((q.1, q.2.1), q.2.2)
  have hfst : ν.map Prod.fst = piProd μ := by
    rw [PMF.map_comp]
    exact hmarg
  have hlaw_eq : ν.map (fun q => (q.1.1, q.1.2, q.2)) = law := by
    rw [PMF.map_comp]
    exact PMF.map_id _
  conv_rhs => rw [← hlaw_eq]
  rw [Finset.sum_add_distrib, internalInfoCost_map]
  have hA : ∑ i : Fin k, condMutualInfo
      (law.map fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.2.1 i), q.1 i, q.2.2)) ≤
      condMutualInfo (ν.map fun q => (q.1.2, q.1.1, q.2)) := by
    simpa only [ν, PMF.map_comp, Function.comp_def] using sum_condMutualInfo_alice_le μ ν hfst
  refine add_le_add hA ?_
  let revSwap : ((Fin k → X) × (Fin k → Y)) × τ → ((Fin k → Y) × (Fin k → X)) × τ :=
    fun q => ((q.1.2 ∘ Fin.rev, q.1.1 ∘ Fin.rev), q.2)
  let μ' : Fin k → PMF (Y × X) := fun j => (μ j.rev).map Prod.swap
  have hfst' : (ν.map revSwap).map Prod.fst = piProd μ' := by
    let e : (Fin k → X) × (Fin k → Y) ≃ (Fin k → Y) × (Fin k → X) :=
      { toFun := fun xy => (xy.2 ∘ Fin.rev, xy.1 ∘ Fin.rev)
        invFun := fun yx => (yx.2 ∘ Fin.rev, yx.1 ∘ Fin.rev)
        left_inv := fun xy => Prod.ext (funext fun j => by simp) (funext fun j => by simp)
        right_inv := fun yx => Prod.ext (funext fun j => by simp) (funext fun j => by simp) }
    have h1 : (ν.map revSwap).map Prod.fst = (piProd μ).map e := by
      calc (ν.map revSwap).map Prod.fst = ν.map (e ∘ Prod.fst) := by
            rw [PMF.map_comp]
            rfl
        _ = (piProd μ).map e := by rw [← PMF.map_comp, hfst]
    rw [h1]
    ext ⟨y, x⟩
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
      _ = condMutualInfo (ν.map fun q => (q.1.1, q.2, eY q.1.2)) := condMutualInfo_map_swap ..
      _ = condMutualInfo (ν.map fun q => (q.1.1, q.2, q.1.2)) :=
          condMutualInfo_map_congr ν (fun q => q.1.1) Prod.snd eY.injective (fun _ _ => rfl)
      _ = condMutualInfo (ν.map fun q => (q.1.1, q.1.2, q.2)) := condMutualInfo_map_swap ..
  rw [hrhs] at hbob
  refine (le_of_eq ?_).trans hbob
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PMF.map_comp]
  let ePre : ({j : Fin k // j < i} → X) ≃ ({j : Fin k // i.rev < j} → X) :=
    { toFun := fun f j => f ⟨j.val.rev,
        Fin.rev_lt_rev.mp (by simpa only [Fin.rev_rev] using j.property)⟩
      invFun := fun g j => g ⟨j.val.rev, Fin.rev_lt_rev.mpr j.property⟩
      left_inv := fun _ => funext fun _ => by simp
      right_inv := fun _ => funext fun _ => by simp }
  let eSuf : ({j : Fin k // i < j} → Y) ≃ ({j : Fin k // j < i.rev} → Y) :=
    { toFun := fun f j => f ⟨j.val.rev,
        Fin.rev_lt_rev.mp (by simpa only [Fin.rev_rev] using j.property)⟩
      invFun := fun g j => g ⟨j.val.rev, Fin.rev_lt_rev.mpr j.property⟩
      left_inv := fun _ => funext fun _ => by simp
      right_inv := fun _ => funext fun _ => by simp }
  let eW : (({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) × X ≃
      (({j : Fin k // j < i.rev} → Y) × ({j : Fin k // i.rev < j} → X)) × X :=
    ((ePre.prodCongr eSuf).trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl X)
  have hcongr := condMutualInfo_map_congr_cond ν
    (C := fun q => ((prefixAt i q.1.1, suffixAt i q.1.2), q.1.1 i))
    (C' := fun q => ((prefixAt i.rev (q.1.2 ∘ Fin.rev), suffixAt i.rev (q.1.1 ∘ Fin.rev)),
      (q.1.1 ∘ Fin.rev) i.rev))
    (fun q => q.1.2 i) Prod.snd (e := eW) eW.injective fun q _ => by
    refine Prod.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)) ?_
    change q.1.1 i.rev.rev = q.1.1 i
    rw [Fin.rev_rev]
  have hlaw_lhs : (law.map fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.1 i), q.2.1 i, q.2.2)) =
      ν.map fun q => (((prefixAt i q.1.1, suffixAt i q.1.2), q.1.1 i), q.1.2 i, q.2) := by
    simp only [ν, PMF.map_comp, Function.comp_def]
  rw [hlaw_lhs, ← hcongr]
  refine congrArg condMutualInfo (congrArg (fun f => ν.map f) (funext fun q => ?_))
  simp only [revSwap, Function.comp_apply, Fin.rev_rev, Fin.revPerm_apply]
  rfl

/-- **Internal information cost superadditivity:** for any independent-coordinate distribution
`piProd μ` (with arbitrary per-coordinate correlation), summing
`condInternalInfoCostPrefixSuffix p μ i` over `i : Fin k` is at most
`internalInfoCost (p.transcriptLaw (piProd μ))` [BravermanRao2011]. -/
theorem sum_condInternalInfoCostPrefixSuffix_le [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) :
    ∑ i : Fin k, condInternalInfoCostPrefixSuffix p μ i ≤
      Communication.internalInfoCost (p.transcriptLaw (piProd μ)) :=
  sum_internalInfoCost_prefixSuffix_le_of_transcriptLaw μ (p.transcriptLaw (piProd μ))
    (p.map_transcriptLaw (piProd μ))

end PrefixSuffixFactorization

/-! ### Section 4: Coordinate embedding and direct-sum theorems -/

section DirectSum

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

private theorem transcriptLaw_map_prefixSuffix_eq_bind [Finite X] [Finite Y] {k : ℕ}
    (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    (P.transcriptLaw (piProd μ)).map (fun q => ((prefixAt i q.1, suffixAt i q.2.1), q)) =
      (publicPrefixSuffixLaw μ i).bind fun w =>
        (P.transcriptLaw (embedInputLaw μ i w)).map (w, ·) := by
  have hstep : ∀ ν : PMF ((Fin k → X) × (Fin k → Y)),
      P.transcriptLaw ν = ν.bind fun xy => P.transcriptLaw (PMF.pure xy) := fun ν => by
    simp only [FinitePrivateProtocol.transcriptLaw, FinitePrivateProtocol.inputLaw,
      PMF.map_bind, PMF.pure_bind]
  have h := congrArg (fun law =>
      law.bind fun wxy => (P.transcriptLaw (PMF.pure wxy.2)).map (wxy.1, ·))
    (piProd_map_prefixSuffix_eq_bind μ i)
  simp only [pmf_norm] at h
  have hlhs : ((piProd μ).bind fun xy =>
      (P.transcriptLaw (PMF.pure xy)).map ((prefixAt i xy.1, suffixAt i xy.2), ·)) =
      (P.transcriptLaw (piProd μ)).map (fun q => ((prefixAt i q.1, suffixAt i q.2.1), q)) := by
    rw [hstep (piProd μ), PMF.map_bind]
    refine congrArg _ (funext fun xy => ?_)
    simp only [FinitePrivateProtocol.transcriptLaw, FinitePrivateProtocol.inputLaw,
      PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hrhs : ∀ w, ((embedInputLaw μ i w).bind fun xy =>
      (P.transcriptLaw (PMF.pure xy)).map (w, ·)) =
      (P.transcriptLaw (embedInputLaw μ i w)).map (w, ·) := fun w => by
    rw [hstep (embedInputLaw μ i w), PMF.map_bind]
  simpa only [hlhs, hrhs] using h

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
  rw [transcriptLaw_map_prefixSuffix_eq_bind, conditionalSnd_bind_pair _ _ w hw,
    embedFinite, FinitePrivateProtocol.internalInfoCost_ofFinite]
  let νW := (μ i).bind fun xy =>
    ((aliceSuffixDist μ i w.2).bind fun xsuf => P.rhoA.map (xsuf, ·)).bind fun rA' =>
      ((bobPrefixDist μ i w.1).bind fun ypre => P.rhoB.map (ypre, ·)).map fun rB' =>
        (xy, rA', rB')
  let pEmb := (P.proto.comap
    (fun u : X × (({j : Fin k // i < j} → X) × Fin P.aliceCoins) =>
      (spliceCoord i w.1 u.1 u.2.1, u.2.2))
    (fun v : Y × (({j : Fin k // j < i} → Y) × Fin P.bobCoins) =>
      (spliceCoord i v.2.1 v.1 w.2, v.2.2))).map fun z => z i
  have hsrc : ((μ i).bind fun xy =>
      ((aliceSuffixDist μ i w.2).bind fun xsuf => P.rhoA.map (xsuf, ·)).bind fun rA' =>
        ((bobPrefixDist μ i w.1).bind fun ypre => P.rhoB.map (ypre, ·)).map fun rB' =>
          (xy.1, xy.2, pEmb.leaf (xy.1, rA') (xy.2, rB'))) =
      νW.map fun t => (t.1.1, t.1.2, pEmb.leaf (t.1.1, t.2.1) (t.1.2, t.2.2)) := by
    simp only [νW, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hleafCount : pEmb.leafCount = P.proto.leafCount := by
    rw [Protocol.leafCount_map, Protocol.leafCount_comap]
  rw [hsrc, internalInfoCost_map_congr νW (fun t => t.1.1) (fun t => t.1.2)
    (T := fun t => P.proto.leaf (spliceCoord i w.1 t.1.1 t.2.1.1, t.2.1.2)
      (spliceCoord i t.2.2.1 t.1.2 w.2, t.2.2.2))
    (e := Fin.cast hleafCount.symm) (Fin.cast_injective _) fun t _ => by
      ext
      simp only [Fin.val_cast, pEmb]
      rw [Protocol.leaf_map_val, Protocol.leaf_comap_val]]
  congr 1
  simp only [νW, FinitePrivateProtocol.transcriptLaw, FinitePrivateProtocol.inputLaw,
    embedInputLaw, embedInputRest, pmf_norm, spliceCoord_self]
  pmf_swap

private theorem errorMass_embedFinite [Finite X] [Finite Y] {k : ℕ}
    (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k)
    (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y))
    (R : X → Y → Z → Prop) (a : X) (b : Y) :
    (embedFinite P μ i w).errorMass R a b =
      ∑' xsuf, aliceSuffixDist μ i w.2 xsuf *
        ∑' ypre, bobPrefixDist μ i w.1 ypre *
          (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
            {r | ¬ R a b ((P.proto.run
              (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)} := by
  rw [embedFinite, FinitePrivateProtocol.errorMass_ofFinite]
  have hlaw : (((aliceSuffixDist μ i w.2).bind fun xsuf => P.rhoA.map (xsuf, ·)).bind fun rA' =>
        ((bobPrefixDist μ i w.1).bind fun ypre => P.rhoB.map (ypre, ·)).map (rA', ·)) =
      (aliceSuffixDist μ i w.2).bind fun xsuf =>
        (bobPrefixDist μ i w.1).bind fun ypre =>
          (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).map fun r => ((xsuf, r.1), (ypre, r.2)) := by
    pmf_swap
  rw [hlaw, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun xsuf => congrArg _ ?_
  rw [PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun ypre => congrArg _ ?_
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  ext ⟨rA, rB⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_map, Protocol.run_comap]

private theorem spliceCoord_mem_of_support [Finite X] [Finite Y] {k : ℕ}
    {A : Fin k → Set X} {B : Fin k → Set Y}
    (μ : Fin k → PMF (X × Y)) (hμ : ∀ j, ∀ q ∈ (μ j).support, q.1 ∈ A j ∧ q.2 ∈ B j)
    (i : Fin k) {a : X} {b : Y} (ha : a ∈ A i) (hb : b ∈ B i)
    {w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)}
    (hw : w ∈ (publicPrefixSuffixLaw μ i).support)
    {xsuf : {j : Fin k // i < j} → X} (hxsuf : xsuf ∈ (aliceSuffixDist μ i w.2).support)
    {ypre : {j : Fin k // j < i} → Y} (hypre : ypre ∈ (bobPrefixDist μ i w.1).support) :
    (∀ j : Fin k, spliceCoord i w.1 a xsuf j ∈ A j) ∧
    (∀ j : Fin k, spliceCoord i ypre b w.2 j ∈ B j) := by
  rw [publicPrefixSuffixLaw, PMF.mem_support_bind_iff] at hw
  obtain ⟨xpre, hxpre, hw'⟩ := hw
  rw [PMF.mem_support_map_iff] at hw'
  obtain ⟨ysuf, hysuf, rfl⟩ := hw'
  rw [mem_support_pi_iff] at hxpre hysuf
  rw [aliceSuffixDist, mem_support_pi_iff] at hxsuf
  rw [bobPrefixDist, mem_support_pi_iff] at hypre
  constructor
  · intro j
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · rw [spliceCoord_lt hlt]
      obtain ⟨q, hq, hq1⟩ := (PMF.mem_support_map_iff _ _ _).mp (hxpre ⟨j, hlt⟩)
      dsimp only
      rw [← hq1]
      exact (hμ j q hq).1
    · rw [spliceCoord_self]
      exact ha
    · rw [spliceCoord_gt hgt]
      have hy_fst : ysuf ⟨j, hgt⟩ ∈ (((μ j).map Prod.swap).map Prod.fst).support := by
        simpa only [PMF.map_comp, Function.comp_def, Prod.fst_swap] using hysuf ⟨j, hgt⟩
      have hmem := (mem_support_conditionalSnd_iff _ _ hy_fst _).mp (hxsuf ⟨j, hgt⟩)
      obtain ⟨q, hq, hq_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      have hq1 : q.1 = xsuf ⟨j, hgt⟩ := congrArg Prod.snd hq_eq
      exact hq1 ▸ (hμ j q hq).1
  · intro j
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · rw [spliceCoord_lt hlt]
      exact (hμ j _ ((mem_support_conditionalSnd_iff _ _ (hxpre ⟨j, hlt⟩) _).mp (hypre ⟨j, hlt⟩))).2
    · rw [spliceCoord_self]
      exact hb
    · rw [spliceCoord_gt hgt]
      obtain ⟨q, hq, hq2⟩ := (PMF.mem_support_map_iff _ _ _).mp (hysuf ⟨j, hgt⟩)
      dsimp only
      rw [← hq2]
      exact (hμ j q hq).2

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
  intro a ha b hb
  have hε0 : 0 ≤ ε := by
    choose q₀ hq₀ using fun j : Fin k => (μ j).support_nonempty
    exact ENNReal.toReal_nonneg.trans
      (hπ (fun j => (q₀ j).1) (fun j => (hμ j _ (hq₀ j)).1)
        (fun j => (q₀ j).2) (fun j => (hμ j _ (hq₀ j)).2))
  rw [MixedProtocol.errorProb, embedMixed]
  refine ENNReal.toReal_le_of_le_ofReal hε0 ?_
  have hswap : (∑' Q, (π.bind fun P => (publicPrefixSuffixLaw μ i).map (embedFinite P μ i)) Q *
        Q.errorMass (R i) a b) =
      ∑' w, publicPrefixSuffixLaw μ i w *
        ∑' xsuf, aliceSuffixDist μ i w.2 xsuf *
          ∑' ypre, bobPrefixDist μ i w.1 ypre *
            ∑' P, π P *
              (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
                {r | ¬ R i a b ((P.proto.run
                  (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)} := by
    calc _ = ∑' P, π P * ∑' w, publicPrefixSuffixLaw μ i w *
              (embedFinite P μ i w).errorMass (R i) a b := by
            simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
            rw [tsum_comm]
            refine tsum_congr fun P => ?_
            simp_rw [mul_assoc]
            rw [ENNReal.tsum_mul_left, tsum_map_mul]
      _ = ∑' w, publicPrefixSuffixLaw μ i w *
            ∑' xsuf, aliceSuffixDist μ i w.2 xsuf *
              ∑' ypre, bobPrefixDist μ i w.1 ypre *
                ∑' P, π P * _ := by
            simp_rw [errorMass_embedFinite, ← ENNReal.tsum_mul_left]
            rw [tsum_comm]
            refine tsum_congr fun w => ?_
            rw [tsum_comm]
            refine tsum_congr fun xsuf => ?_
            rw [tsum_comm]
            refine tsum_congr fun ypre => tsum_congr fun P => by ring
  rw [hswap]
  refine tsum_mul_le_of_support _ fun w hw => tsum_mul_le_of_support _ fun xsuf hxsuf =>
    tsum_mul_le_of_support _ fun ypre hypre => ?_
  obtain ⟨hxA, hyB⟩ := spliceCoord_mem_of_support μ hμ i ha hb hw hxsuf hypre
  have hmono :
      (∑' P, π P * (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
        {r | ¬ R i a b ((P.proto.run
          (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)}) ≤
      ∑' P, π P * P.errorMass (fun x y z => ∀ j, R j (x j) (y j) (z j))
        (spliceCoord i w.1 a xsuf) (spliceCoord i ypre b w.2) :=
    tsum_le_tsum fun P => mul_le_mul_of_nonneg_left
      (MeasureTheory.OuterMeasure.mono _ fun r hr hall =>
        hr (by simpa only [spliceCoord_self] using hall i)) zero_le
  have hfin : (∑' P, π P * P.errorMass (fun x y z => ∀ j, R j (x j) (y j) (z j))
      (spliceCoord i w.1 a xsuf) (spliceCoord i ypre b w.2)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (tsum_mul_le_of_support π fun P _ => P.errorMass_le_one ..)
  exact hmono.trans ((ENNReal.le_ofReal_iff_toReal_le hfin hε0).mpr (hπ _ hxA _ hyB))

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
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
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
    have hA := MutualInformation.condMutualInfo_eq_sum_condMutualInfo (P.transcriptLaw (piProd μ))
      (fun q => (prefixAt i q.1, suffixAt i q.2.1)) (fun q => q.2.1 i) (fun q => q.1 i)
      (fun q => q.2.2)
    have hB := MutualInformation.condMutualInfo_eq_sum_condMutualInfo (P.transcriptLaw (piProd μ))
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
  exact ENNReal.ofReal_le_ofReal
    (sum_internalInfoCost_prefixSuffix_le_of_transcriptLaw μ (P.transcriptLaw (piProd μ))
      (P.map_transcriptLaw (piProd μ)))

/-- **Indexed Internal Information-Cost Direct Sum Theorem** [BravermanRao2011]:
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

/-- **Internal Information-Cost Direct Sum Theorem** [BravermanRao2011]:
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

end Cslib.Communication
