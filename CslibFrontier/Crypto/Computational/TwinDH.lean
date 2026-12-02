/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Uniform
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic

/-!
# Twin Diffie–Hellman and the Trapdoor Test Theorem

This module formalizes the Twin Diffie–Hellman (`2DH`) relation, the trapdoor key
reparametrization, the exact single-query **Trapdoor Test Theorem**, and both non-adaptive
`Q`-batch and adaptive `Q`-query oracle-simulation bounds of Cash, Kiltz, and Shoup
(EUROCRYPT 2008 / J. Cryptology 2009), over any prime-order cyclic group written as an additive
`ZMod q`-module `G` (`[Fact q.Prime]`, `Fintype.card G = q`, nonzero generator `g : G`).

## Overview

1. **Structures and predicates (`TwinQuery`, `TrapdoorKey`, `isDH`, `isTwinDH`, `trapdoorSecond`,
   `trapdoorShift`, `trapdoorTest`, `trapdoorTestBool`):**
   - `isDH q g X Y Z` asserts `∃ y : ZMod q, Y = y • g ∧ Z = y • X`.
   - `isTwinDH q g X₁ X₂ qry` asserts `∃ y : ZMod q, qry.Y = y • g ∧ qry.Z₁ = y • X₁ ∧
     qry.Z₂ = y • X₂` (equivalent to `isDH q g X₁ qry.Y qry.Z₁ ∧ isDH q g X₂ qry.Y qry.Z₂` when
     `g ≠ 0`, `isTwinDH_iff_and_isDH`).
   - Given `X₁ = x₁ • g` and trapdoor scalars `(r, s)`, `trapdoorSecond g X₁ r s = s • g - r • X₁`
     equals `x₂ • g` iff `s = trapdoorShift x₁ x₂ r = x₂ + r * x₁`.
   - `trapdoorTest r s qry` checks `qry.Z₂ + r • qry.Z₁ = s • qry.Y`, with computable Boolean test
     `trapdoorTestBool`.
   - The core predicates omit `[Fact q.Prime]` so degenerate (`g = 0`) and composite-modulus
     (e.g. `ZMod 6`) counterexamples can invoke them directly.

2. **Joint and conditional uniformity (`eval_trapdoorSecond_uniform`, `eval_trapdoorKey_uniform`,
   `eval_trapdoor_reparam`, `trapdoorFiberEquiv`, `eval_fiber_map_r_uniform`):**
   - For fixed `X₁` and uniform `(r, s) : ZMod q × ZMod q`, `X₂ = trapdoorSecond g X₁ r s` is
     exact uniform over `G`.
   - Over independent uniform `(x₁, r, s)`, `⟨x₁ • g, trapdoorSecond g (x₁ • g) r s, r, s⟩` has the
     exact same joint `PMF` as drawing independent uniform `(x₁, x₂, r)` and setting
     `s = trapdoorShift x₁ x₂ r` (`eval_trapdoor_reparam`).
   - Conditioned on any fixed `(x₁, x₂)`, the fiber `{(r, s) | trapdoorSecond g (x₁ • g) r s =
     x₂ • g}` bijects with `ZMod q` via `trapdoorFiberEquiv`, making `r` exact uniform and
     information-theoretically hidden from `(X₁, X₂)`.

3. **Exact Trapdoor Test Theorem (`trapdoorTest_of_isTwinDH`, `eval_trapdoorTest_of_isTwinDH`,
   `not_trapdoorTest_of_fst_eq_snd_ne`, `eval_trapdoorTest_eq_zero`,
   `card_filter_trapdoorTest_eq_one`, `eval_trapdoorTest_eq_inv_q`,
   `eval_trapdoorTest_le_inv_q`, `eval_trapdoorTest_toReal_le`):**
   For fixed `x₁, x₂ : ZMod q` and any query `qry` with `qry.Y = y • g`:
   - **Completeness:** if `isTwinDH q g (x₁ • g) (x₂ • g) qry`, every `r : ZMod q` passes
     (`Pr = 1`).
   - **False-accept case 1 (`qry.Z₁ = y • (x₁ • g)` and `qry.Z₂ ≠ y • (x₂ • g)`):** zero `r` pass
     (`Pr = 0`).
   - **False-accept case 2 (`qry.Z₁ ≠ y • (x₁ • g)`):** a unique `r` passes, giving exact
     `PMF` acceptance probability `(q : ℝ≥0∞)⁻¹` (`1 / q` in `ℝ`).
   - **Uniform false-accept bound:** for every `¬ isTwinDH q g (x₁ • g) (x₂ • g) qry`, acceptance
     probability is at most `(q : ℝ≥0∞)⁻¹` (`1 / q` in `ℝ`).

4. **Multi-query batch and adaptive oracle simulation (`batchDisagree_prob_le`,
   `batchDisagree_prob_toReal_le`, `AdaptiveAdv`, `AdaptiveAdv.run`, `AdaptiveAdv.disagreed`,
   `adaptiveDisagreed_prob_le`, `adaptiveDisagreed_prob_toReal_le`,
   `abs_adaptive_real_sub_trapdoor_le`, `abs_randAdaptive_real_sub_trapdoor_le`,
   `abs_adaptive_fullKey_sub_le`):**
   - For any non-adaptive batch `queries : Fin Q → TwinQuery G`, the probability over uniform `r`
     that the trapdoor test disagrees with `isTwinDH` on any query is at most `Q / q`.
   - For any adaptive deterministic decision-tree adversary `adv : AdaptiveAdv G Bool Q` (and any
     finite coin distribution `μ : PMF Coin` over adaptive adversaries, and for deterministic `adv`
     averaged over full key generation `⟨x₁ • g, s • g - r • (x₁ • g), r, s⟩`), the probability that
     the real `isTwinDH` oracle and the trapdoor oracle ever disagree along the execution is at
     most `Q / q`, and `|Pr[A^real = true] - Pr[A^trapdoor = true]| ≤ Q / q`.

## Main definitions

* `Cslib.Crypto.TwinDH.TwinQuery`: triple `(Y, Z₁, Z₂)` queried to a Twin-DH or trapdoor oracle.
* `Cslib.Crypto.TwinDH.TrapdoorKey`: tuple `(X₁, X₂, r, s)` pairing a public Twin-DH key with its
  trapdoor scalars.
* `Cslib.Crypto.TwinDH.isDH`, `Cslib.Crypto.TwinDH.isTwinDH`: Diffie–Hellman and Twin
  Diffie–Hellman predicates with respect to generator `g`.
* `Cslib.Crypto.TwinDH.trapdoorSecond`, `Cslib.Crypto.TwinDH.trapdoorShift`: trapdoor second public
  key `s • g - r • X₁` and matching shift `x₂ + r * x₁`.
* `Cslib.Crypto.TwinDH.trapdoorTest`, `Cslib.Crypto.TwinDH.trapdoorTestBool`: propositional and
  computable Boolean trapdoor test `Z₂ + r • Z₁ = s • Y`.
* `Cslib.Crypto.TwinDH.realTwinDHOracle`: classical Boolean indicator of `isTwinDH q g X₁ X₂`.
* `Cslib.Crypto.TwinDH.trapdoorFiberEquiv`: bijection between `ZMod q` and the `(r, s)` fiber
  mapping to a fixed `x₂ • g`.
* `Cslib.Crypto.TwinDH.AdaptiveAdv`, `Cslib.Crypto.TwinDH.AdaptiveAdv.run`,
  `Cslib.Crypto.TwinDH.AdaptiveAdv.disagreed`: deterministic adaptive `Q`-query oracle decision
  tree, execution, and first-disagreement indicator.

## Main results

* `Cslib.Crypto.TwinDH.isTwinDH_iff_and_isDH`: `isTwinDH` splits into two `isDH` instances when
  `g ≠ 0`.
* `Cslib.Crypto.TwinDH.eval_trapdoorSecond_uniform`,
  `Cslib.Crypto.TwinDH.eval_trapdoorKey_uniform`,
  `Cslib.Crypto.TwinDH.eval_trapdoor_reparam`,
  `Cslib.Crypto.TwinDH.eval_fiber_map_r_uniform`: exact joint and conditional uniformity of the
  trapdoor key and hidden scalar `r`.
* `Cslib.Crypto.TwinDH.trapdoorTest_of_isTwinDH`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_of_isTwinDH`: exact completeness (`Pr = 1`).
* `Cslib.Crypto.TwinDH.not_trapdoorTest_of_fst_eq_snd_ne`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_eq_zero`,
  `Cslib.Crypto.TwinDH.card_filter_trapdoorTest_eq_one`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_eq_inv_q`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_le_inv_q`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_toReal_le`: exact Trapdoor Test false-accept law (`0` in
  case 1, `1 / q` in case 2, `≤ 1 / q` uniformly).
* `Cslib.Crypto.TwinDH.batchDisagree_prob_le`,
  `Cslib.Crypto.TwinDH.batchDisagree_prob_toReal_le`: non-adaptive `Q`-query batch union bound
  `≤ Q / q`.
* `Cslib.Crypto.TwinDH.adaptiveDisagreed_prob_le`,
  `Cslib.Crypto.TwinDH.adaptiveDisagreed_prob_toReal_le`,
  `Cslib.Crypto.TwinDH.abs_adaptive_real_sub_trapdoor_le`,
  `Cslib.Crypto.TwinDH.abs_randAdaptive_real_sub_trapdoor_le`,
  `Cslib.Crypto.TwinDH.abs_adaptive_fullKey_sub_le`: adaptive `Q`-query oracle-simulation bounds
  `≤ Q / q` (deterministic, randomized, and averaged over trapdoor key generation).

## Scope

* This module covers the exact finite-group algebraic and `PMF` Trapdoor Test Theorem together with
  the non-adaptive and adaptive `Q`-query oracle-simulation bounds (`≤ Q / q`). Asymptotic uniform
  strict-PPT reductions from Strong Twin Diffie–Hellman (`2DH`) to `CDH` (`IsPPTOn` /
  `PrimeOrderGroupFamily`) and concrete PKE/KEM constructions are left out of scope.

## References

* D. Cash, E. Kiltz, and V. Shoup, *The Twin Diffie–Hellman Problem and Applications*,
  EUROCRYPT 2008 / Journal of Cryptology 2009.
-/

public section

namespace Cslib.Crypto.TwinDH

open Cslib.Probability
open scoped ENNReal

/-! ### Core structures, predicates, and computable trapdoor test -/

/-- A query triple `(Y, Z₁, Z₂)` submitted to a Twin Diffie–Hellman or trapdoor oracle. -/
structure TwinQuery (G : Type*) where
  /-- Base challenge element `Y`. -/
  Y : G
  /-- First candidate Diffie–Hellman value `Z₁`. -/
  Z₁ : G
  /-- Second candidate Diffie–Hellman value `Z₂`. -/
  Z₂ : G
  deriving DecidableEq

/-- A public Twin Diffie–Hellman key `(X₁, X₂)` bundled with trapdoor scalars `(r, s)`. -/
structure TrapdoorKey (q : ℕ) (G : Type*) where
  /-- First public group element `X₁`. -/
  X₁ : G
  /-- Second public group element `X₂`. -/
  X₂ : G
  /-- First trapdoor scalar `r`. -/
  r : ZMod q
  /-- Second trapdoor scalar `s`. -/
  s : ZMod q
  deriving DecidableEq

section BasicDefs

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Diffie–Hellman triple predicate relative to modulus `q` and generator `g`: `Y = y • g` and
`Z = y • X` for some scalar `y : ZMod q`. -/
@[expose] def isDH (q : ℕ) {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g X Y Z : G) : Prop :=
  ∃ y : ZMod q, Y = y • g ∧ Z = y • X

/-- Twin Diffie–Hellman predicate relative to modulus `q`, generator `g`, and public pair
`(X₁, X₂)`: `qry.Y = y • g`, `qry.Z₁ = y • X₁`, and `qry.Z₂ = y • X₂` for a common scalar
`y : ZMod q`. -/
@[expose] def isTwinDH (q : ℕ) {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g X₁ X₂ : G) (qry : TwinQuery G) : Prop :=
  ∃ y : ZMod q, qry.Y = y • g ∧ qry.Z₁ = y • X₁ ∧ qry.Z₂ = y • X₂

/-- Trapdoor derivation of the second public key `X₂ = s • g - r • X₁`. -/
@[expose] def trapdoorSecond (g X₁ : G) (r s : ZMod q) : G :=
  s • g - r • X₁

/-- Shift `s = x₂ + r * x₁` such that `trapdoorSecond g (x₁ • g) r s = x₂ • g`. -/
@[expose] def trapdoorShift (x₁ x₂ r : ZMod q) : ZMod q :=
  x₂ + r * x₁

/-- Propositional trapdoor test: `qry.Z₂ + r • qry.Z₁ = s • qry.Y`. -/
@[expose] def trapdoorTest (r s : ZMod q) (qry : TwinQuery G) : Prop :=
  qry.Z₂ + r • qry.Z₁ = s • qry.Y

/-- Computable Boolean trapdoor test `decide (qry.Z₂ + r • qry.Z₁ = s • qry.Y)`. -/
@[expose] def trapdoorTestBool [DecidableEq G] (r s : ZMod q) (qry : TwinQuery G) : Bool :=
  decide (qry.Z₂ + r • qry.Z₁ = s • qry.Y)

/-- `trapdoorTestBool` returns `true` iff `trapdoorTest` holds. -/
theorem trapdoorTestBool_eq_true_iff [DecidableEq G] (r s : ZMod q) (qry : TwinQuery G) :
    trapdoorTestBool r s qry = true ↔ trapdoorTest r s qry :=
  decide_eq_true_iff

/-- Classical Boolean indicator for the real Twin Diffie–Hellman oracle `isTwinDH q g X₁ X₂`. -/
@[expose] noncomputable def realTwinDHOracle (q : ℕ) {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] (g X₁ X₂ : G) (qry : TwinQuery G) : Bool :=
  open scoped Classical in
  decide (isTwinDH q g X₁ X₂ qry)

/-- `realTwinDHOracle` returns `true` iff `isTwinDH q g X₁ X₂ qry` holds. -/
theorem realTwinDHOracle_eq_true_iff (g X₁ X₂ : G) (qry : TwinQuery G) :
    realTwinDHOracle q g X₁ X₂ qry = true ↔ isTwinDH q g X₁ X₂ qry := by
  classical
  exact decide_eq_true_iff

/-- Setting `s = trapdoorShift x₁ x₂ r` makes `trapdoorSecond g (x₁ • g) r s` equal `x₂ • g`. -/
theorem trapdoorSecond_trapdoorShift (g : G) (x₁ x₂ r : ZMod q) :
    trapdoorSecond g (x₁ • g) r (trapdoorShift x₁ x₂ r) = x₂ • g := by
  rw [trapdoorSecond, trapdoorShift, add_smul, mul_smul, add_sub_cancel_right]

/-- **Completeness of the trapdoor test**: every valid Twin-DH query passes `trapdoorTest` for
every scalar `r : ZMod q` when `s = trapdoorShift x₁ x₂ r`. -/
theorem trapdoorTest_of_isTwinDH {g : G} {x₁ x₂ : ZMod q} {qry : TwinQuery G}
    (h : isTwinDH q g (x₁ • g) (x₂ • g) qry) (r : ZMod q) :
    trapdoorTest r (trapdoorShift x₁ x₂ r) qry := by
  rcases h with ⟨y, hY, hZ₁, hZ₂⟩
  rw [trapdoorTest, trapdoorShift, hY, hZ₁, hZ₂]
  simp only [smul_smul, ← add_smul]
  congr 1
  ring

end BasicDefs

/-! ### Prime-order module algebra and key uniformity -/

section PrimeOrder

variable {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Scalar multiplication by a nonzero element `g` in a `ZMod q`-module (`q` prime) is injective. -/
theorem smul_injective {g : G} (hg : g ≠ 0) : Function.Injective fun a : ZMod q => a • g := by
  intro a b hab
  dsimp only at hab
  have hsub : (a - b) • g = 0 := by rw [sub_smul, hab, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)

/-- When `Fintype.card G = q` (`q` prime) and `g ≠ 0`, `a ↦ a • g` is a bijection `ZMod q → G`. -/
theorem smul_bijective [Fintype G] (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) :
    Function.Bijective fun a : ZMod q => a • g := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨smul_injective hg, ?_⟩
  rw [ZMod.card, hcard]

/-- Over a prime-order module with `g ≠ 0`, `isTwinDH q g X₁ X₂ qry` is equivalent to the
conjunction of two `isDH` triples. -/
theorem isTwinDH_iff_and_isDH {g X₁ X₂ : G} (hg : g ≠ 0) (qry : TwinQuery G) :
    isTwinDH q g X₁ X₂ qry ↔ isDH q g X₁ qry.Y qry.Z₁ ∧ isDH q g X₂ qry.Y qry.Z₂ := by
  constructor
  · rintro ⟨y, hY, hZ₁, hZ₂⟩
    exact ⟨⟨y, hY, hZ₁⟩, ⟨y, hY, hZ₂⟩⟩
  · rintro ⟨⟨y₁, hY₁, hZ₁⟩, ⟨y₂, hY₂, hZ₂⟩⟩
    have hy : y₁ = y₂ := smul_injective hg (hY₁.symm.trans hY₂)
    subst hy
    exact ⟨y₁, hY₁, hZ₁, hZ₂⟩

/-- Coordinate characterization of `isTwinDH` when `qry.Y = y • g` and `g ≠ 0`. -/
theorem isTwinDH_iff_coords {g : G} (hg : g ≠ 0) {x₁ x₂ y : ZMod q} {qry : TwinQuery G}
    (hY : qry.Y = y • g) :
    isTwinDH q g (x₁ • g) (x₂ • g) qry ↔
      qry.Z₁ = y • (x₁ • g) ∧ qry.Z₂ = y • (x₂ • g) := by
  constructor
  · rintro ⟨y', hY', hZ₁, hZ₂⟩
    have hy : y' = y := smul_injective hg (hY'.symm.trans hY)
    subst hy
    exact ⟨hZ₁, hZ₂⟩
  · rintro ⟨hZ₁, hZ₂⟩
    exact ⟨y, hY, hZ₁, hZ₂⟩

/-- `trapdoorSecond g (x₁ • g) r s = x₂ • g` iff `s = trapdoorShift x₁ x₂ r` (when `g ≠ 0`). -/
theorem trapdoorSecond_eq_iff {g : G} (hg : g ≠ 0) (x₁ x₂ r s : ZMod q) :
    trapdoorSecond g (x₁ • g) r s = x₂ • g ↔ s = trapdoorShift x₁ x₂ r := by
  constructor
  · intro h
    rw [trapdoorSecond, smul_smul, ← sub_smul] at h
    have hsub : s - r * x₁ = x₂ := smul_injective hg h
    rw [trapdoorShift, ← hsub, sub_add_cancel]
  · intro hs
    rw [hs]
    exact trapdoorSecond_trapdoorShift g x₁ x₂ r

/-- **Single-scalar trapdoor uniformity**: for any fixed `X₁ : G` and `r : ZMod q`,
`trapdoorSecond g X₁ r s` is uniformly distributed over `G` when `s` is uniform in `ZMod q`. -/
theorem eval_trapdoorSecond_uniform [Fintype G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (X₁ : G) (r : ZMod q) :
    haveI : Nonempty G := ⟨g⟩
    (PMF.uniformOfFintype (ZMod q)).map (fun s => trapdoorSecond g X₁ r s) =
      PMF.uniformOfFintype G := by
  have : Nonempty G := ⟨g⟩
  let e : ZMod q ≃ G :=
    (Equiv.ofBijective _ (smul_bijective hcard hg)).trans (Equiv.subRight (r • X₁))
  exact PMF.uniformOfFintype_map_equiv e

/-- **Public-key uniformity**: for fixed `X₁ : G` and uniform `(r, s) : ZMod q × ZMod q`, the pair
`(X₁, trapdoorSecond g X₁ r s)` has the exact law of `(X₁, X₂)` for uniform `X₂ : G`. -/
theorem eval_trapdoorKey_uniform [Fintype G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (X₁ : G) :
    haveI : Nonempty G := ⟨g⟩
    (PMF.uniformOfFintype (ZMod q × ZMod q)).map
        (fun rs => (X₁, trapdoorSecond g X₁ rs.fst rs.snd)) =
      (PMF.uniformOfFintype G).map (fun X₂ => (X₁, X₂)) := by
  have : Nonempty G := ⟨g⟩
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  have hstep : ∀ r : ZMod q,
      ((PMF.uniformOfFintype (ZMod q)).map (fun s => (r, s))).map
          (fun rs => (X₁, trapdoorSecond g X₁ rs.fst rs.snd)) =
        (PMF.uniformOfFintype G).map (fun X₂ => (X₁, X₂)) := fun r => by
    rw [PMF.map_comp]
    change (PMF.uniformOfFintype (ZMod q)).map
        ((fun X₂ => (X₁, X₂)) ∘ fun s => trapdoorSecond g X₁ r s) = _
    rw [← PMF.map_comp, eval_trapdoorSecond_uniform hcard hg X₁ r]
  simp_rw [hstep]
  exact PMF.bind_const _ _

/-- **Joint trapdoor reparametrization**: sampling independent uniform `(x₁, r, s)` and setting
`X₂ = s • g - r • (x₁ • g)` induces the exact same `PMF` on `TrapdoorKey q G` as sampling
independent uniform `(x₁, x₂, r)` and setting `s = x₂ + r * x₁`. Thus `r` is independent of
`(X₁, X₂)` and uniformly distributed on `ZMod q`. -/
theorem eval_trapdoor_reparam (g : G) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun x₁ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)).map fun s =>
          (⟨x₁ • g, trapdoorSecond g (x₁ • g) r s, r, s⟩ : TrapdoorKey q G)) =
    ((PMF.uniformOfFintype (ZMod q)).bind fun x₁ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun x₂ =>
        (PMF.uniformOfFintype (ZMod q)).map fun r =>
          (⟨x₁ • g, x₂ • g, r, trapdoorShift x₁ x₂ r⟩ : TrapdoorKey q G)) := by
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun x₁ => ?_)
  have hinner : ∀ r : ZMod q,
      ((PMF.uniformOfFintype (ZMod q)).map fun s =>
          (⟨x₁ • g, trapdoorSecond g (x₁ • g) r s, r, s⟩ : TrapdoorKey q G)) =
        ((PMF.uniformOfFintype (ZMod q)).map fun x₂ =>
          (⟨x₁ • g, x₂ • g, r, trapdoorShift x₁ x₂ r⟩ : TrapdoorKey q G)) := fun r => by
    conv_lhs =>
      rw [← PMF.uniformOfFintype_map_equiv (Equiv.addRight (r * x₁)), PMF.map_comp]
    refine congrArg (fun f => (PMF.uniformOfFintype (ZMod q)).map f) (funext fun x₂ => ?_)
    change (⟨x₁ • g, trapdoorSecond g (x₁ • g) r (x₂ + r * x₁), r, x₂ + r * x₁⟩ :
        TrapdoorKey q G) =
      ⟨x₁ • g, x₂ • g, r, trapdoorShift x₁ x₂ r⟩
    rw [← trapdoorShift, trapdoorSecond_trapdoorShift]
  simp_rw [hinner]
  simp only [PMF.map, Function.comp_def]
  exact PMF.bind_comm _ _ _

/-- Bijection between `ZMod q` and the trapdoor fiber
`{(r, s) | trapdoorSecond g (x₁ • g) r s = x₂ • g}` for fixed `x₁, x₂` (`g ≠ 0`). -/
@[expose] def trapdoorFiberEquiv {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) :
    ZMod q ≃ {rs : ZMod q × ZMod q // trapdoorSecond g (x₁ • g) rs.fst rs.snd = x₂ • g} where
  toFun r := ⟨(r, trapdoorShift x₁ x₂ r), trapdoorSecond_trapdoorShift g x₁ x₂ r⟩
  invFun p :=
    match p with
    | ⟨(r, _), _⟩ => r
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨r, s⟩, hs⟩
    apply Subtype.ext
    have hsEq : s = trapdoorShift x₁ x₂ r := (trapdoorSecond_eq_iff hg x₁ x₂ r s).mp hs
    exact Prod.ext rfl hsEq.symm

/-- **Conditional uniformity on `r`**: projecting the uniform distribution over the fiber
`{(r, s) | trapdoorSecond g (x₁ • g) r s = x₂ • g}` onto its first coordinate `r` yields the exact
uniform distribution `PMF.uniformOfFintype (ZMod q)`. -/
theorem eval_fiber_map_r_uniform {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q)
    [Fintype {rs : ZMod q × ZMod q // trapdoorSecond g (x₁ • g) rs.fst rs.snd = x₂ • g}] :
    haveI : Nonempty {rs : ZMod q × ZMod q // trapdoorSecond g (x₁ • g) rs.fst rs.snd = x₂ • g} :=
      ⟨trapdoorFiberEquiv hg x₁ x₂ 0⟩
    (PMF.uniformOfFintype
        {rs : ZMod q × ZMod q // trapdoorSecond g (x₁ • g) rs.fst rs.snd = x₂ • g}).map
        (fun p => match p with | ⟨(r, _), _⟩ => r) =
      PMF.uniformOfFintype (ZMod q) := by
  have : Nonempty {rs : ZMod q × ZMod q // trapdoorSecond g (x₁ • g) rs.fst rs.snd = x₂ • g} :=
    ⟨trapdoorFiberEquiv hg x₁ x₂ 0⟩
  exact PMF.uniformOfFintype_map_equiv (trapdoorFiberEquiv hg x₁ x₂).symm

/-! ### Exact Trapdoor Test Theorem (single query) -/

/-- Exact scalar equation for `trapdoorTest r (trapdoorShift x₁ x₂ r) qry` in generator
coordinates (`g ≠ 0`). -/
theorem trapdoorTest_trapdoorShift_iff {g : G} (hg : g ≠ 0) {x₁ x₂ y z₁ z₂ : ZMod q}
    {qry : TwinQuery G} (hY : qry.Y = y • g) (hZ₁ : qry.Z₁ = z₁ • g) (hZ₂ : qry.Z₂ = z₂ • g)
    (r : ZMod q) :
    trapdoorTest r (trapdoorShift x₁ x₂ r) qry ↔ r * (z₁ - y * x₁) = y * x₂ - z₂ := by
  rw [trapdoorTest, trapdoorShift, hY, hZ₁, hZ₂]
  simp only [smul_smul, ← add_smul]
  constructor
  · intro h
    have hsc : z₂ + r * z₁ - (x₂ + r * x₁) * y = 0 := sub_eq_zero.mpr (smul_injective hg h)
    apply sub_eq_zero.mp
    rw [← hsc]
    ring
  · intro h
    congr 1
    have hsc : r * (z₁ - y * x₁) - (y * x₂ - z₂) = 0 := sub_eq_zero.mpr h
    apply sub_eq_zero.mp
    rw [← hsc]
    ring

/-- **Exact completeness probability (`Pr = 1`)**: if `isTwinDH q g (x₁ • g) (x₂ • g) qry`, the
trapdoor test accepts with probability `1` over uniform `r : ZMod q`. -/
theorem eval_trapdoorTest_of_isTwinDH [DecidableEq G] {g : G} {x₁ x₂ : ZMod q} {qry : TwinQuery G}
    (h : isTwinDH q g (x₁ • g) (x₂ • g) qry) :
    ((PMF.uniformOfFintype (ZMod q)).map
      fun r => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true = 1 := by
  have hfun : (fun r : ZMod q => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) =
      Function.const (ZMod q) true := funext fun r =>
    (trapdoorTestBool_eq_true_iff _ _ _).mpr (trapdoorTest_of_isTwinDH h r)
  rw [hfun, PMF.map_const, PMF.pure_apply]
  simp only [↓reduceIte]

/-- **Trapdoor Test false-accept case 1**: if `qry.Y = y • g`, `qry.Z₁ = y • (x₁ • g)`, and
`qry.Z₂ ≠ y • (x₂ • g)`, no scalar `r : ZMod q` passes the trapdoor test. -/
theorem not_trapdoorTest_of_fst_eq_snd_ne {g : G} {x₁ x₂ y : ZMod q} {qry : TwinQuery G}
    (hY : qry.Y = y • g) (hZ₁ : qry.Z₁ = y • (x₁ • g)) (hZ₂ : qry.Z₂ ≠ y • (x₂ • g))
    (r : ZMod q) :
    ¬ trapdoorTest r (trapdoorShift x₁ x₂ r) qry := by
  intro htest
  rw [trapdoorTest, trapdoorShift, hY, hZ₁] at htest
  have hrhs : (x₂ + r * x₁) • (y • g) = y • (x₂ • g) + r • (y • (x₁ • g)) := by
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  rw [hrhs] at htest
  exact hZ₂ (add_right_cancel htest)

/-- **Trapdoor Test exact `0` probability (case 1)**: when `qry.Z₁ = y • (x₁ • g)` and
`qry.Z₂ ≠ y • (x₂ • g)`, the trapdoor test accepts with probability `0`. -/
theorem eval_trapdoorTest_eq_zero [DecidableEq G] {g : G} {x₁ x₂ y : ZMod q} {qry : TwinQuery G}
    (hY : qry.Y = y • g) (hZ₁ : qry.Z₁ = y • (x₁ • g)) (hZ₂ : qry.Z₂ ≠ y • (x₂ • g)) :
    ((PMF.uniformOfFintype (ZMod q)).map
      fun r => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true = 0 := by
  have hfun : (fun r : ZMod q => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) =
      Function.const (ZMod q) false := funext fun r =>
    decide_eq_false (not_trapdoorTest_of_fst_eq_snd_ne hY hZ₁ hZ₂ r)
  rw [hfun, PMF.map_const, PMF.pure_apply]
  simp only [Bool.true_eq_false, ↓reduceIte]

/-- **Trapdoor Test false-accept case 2 (unique `r`)**: when `qry.Z₁ ≠ y • (x₁ • g)` (`g ≠ 0`),
`trapdoorTest r (trapdoorShift x₁ x₂ r) qry` holds iff `r = (y * x₂ - z₂) * (z₁ - y * x₁)⁻¹`. -/
theorem trapdoorTest_iff_eq_unique {g : G} (hg : g ≠ 0) {x₁ x₂ y z₁ z₂ : ZMod q}
    {qry : TwinQuery G} (hY : qry.Y = y • g) (hZ₁ : qry.Z₁ = z₁ • g) (hZ₂ : qry.Z₂ = z₂ • g)
    (hne : qry.Z₁ ≠ y • (x₁ • g)) (r : ZMod q) :
    trapdoorTest r (trapdoorShift x₁ x₂ r) qry ↔
      r = (y * x₂ - z₂) * (z₁ - y * x₁)⁻¹ := by
  have hdiff : z₁ - y * x₁ ≠ 0 := by
    intro h0
    apply hne
    rw [hZ₁, smul_smul, sub_eq_zero.mp h0]
  rw [trapdoorTest_trapdoorShift_iff hg hY hZ₁ hZ₂]
  constructor
  · intro hr
    rw [← hr, mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
  · intro hr
    rw [hr, mul_assoc, inv_mul_cancel₀ hdiff, mul_one]

/-- **Trapdoor Test exact filter cardinality `1` (case 2)**: when `Fintype.card G = q`, `g ≠ 0`,
`qry.Y = y • g`, and `qry.Z₁ ≠ y • (x₁ • g)`, exactly one `r : ZMod q` passes `trapdoorTest`. -/
theorem card_filter_trapdoorTest_eq_one [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) {x₁ x₂ y : ZMod q} {qry : TwinQuery G}
    (hY : qry.Y = y • g) (hne : qry.Z₁ ≠ y • (x₁ • g)) :
    (Finset.univ.filter fun r : ZMod q =>
      trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry = true).card = 1 := by
  obtain ⟨z₁, hz₁⟩ := (smul_bijective hcard hg).surjective qry.Z₁
  obtain ⟨z₂, hz₂⟩ := (smul_bijective hcard hg).surjective qry.Z₂
  have hset : (Finset.univ.filter fun r : ZMod q =>
      trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry = true) =
      {(y * x₂ - z₂) * (z₁ - y * x₁)⁻¹} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      trapdoorTestBool_eq_true_iff]
    exact trapdoorTest_iff_eq_unique hg hY hz₁.symm hz₂.symm hne r
  rw [hset, Finset.card_singleton]

/-- **Trapdoor Test exact `1 / q` probability (case 2)**: when `qry.Y = y • g` and
`qry.Z₁ ≠ y • (x₁ • g)`, the trapdoor test accepts with exact probability `(q : ℝ≥0∞)⁻¹`. -/
theorem eval_trapdoorTest_eq_inv_q [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) {x₁ x₂ y : ZMod q} {qry : TwinQuery G}
    (hY : qry.Y = y • g) (hne : qry.Z₁ ≠ y • (x₁ • g)) :
    ((PMF.uniformOfFintype (ZMod q)).map
      fun r => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true = (q : ℝ≥0∞)⁻¹ := by
  rw [PMF.map, Function.comp_def]
  have hdec : (fun r : ZMod q => PMF.pure (trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) =
      fun r => PMF.pure (decide (trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry = true)) :=
    funext fun r => by simp only [Bool.decide_eq_true]
  rw [hdec, PMF.bind_pure_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype, ZMod.card]
  have hfc := card_filter_trapdoorTest_eq_one hcard hg (x₂ := x₂) hY hne
  change (Finset.univ.filter fun r : ZMod q =>
    trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry = true).card * (q : ℝ≥0∞)⁻¹ = _
  rw [hfc, Nat.cast_one, one_mul]

/-- At most one scalar `r : ZMod q` makes `trapdoorTestBool` pass on any non-Twin-DH query. -/
theorem card_filter_trapdoorTest_le_one [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) {x₁ x₂ : ZMod q} {qry : TwinQuery G}
    (hnot : ¬ isTwinDH q g (x₁ • g) (x₂ • g) qry) :
    (Finset.univ.filter fun r : ZMod q =>
      trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry = true).card ≤ 1 := by
  obtain ⟨y, hy⟩ := (smul_bijective hcard hg).surjective qry.Y
  by_cases hZ₁ : qry.Z₁ = y • (x₁ • g)
  · have hZ₂ : qry.Z₂ ≠ y • (x₂ • g) := fun h2 => hnot ⟨y, hy.symm, hZ₁, h2⟩
    have hemp : (Finset.univ.filter fun r : ZMod q =>
        trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      rw [trapdoorTestBool_eq_true_iff]
      exact not_trapdoorTest_of_fst_eq_snd_ne hy.symm hZ₁ hZ₂ r
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le 1
  · exact le_of_eq (card_filter_trapdoorTest_eq_one hcard hg hy.symm hZ₁)

/-- **Uniform single-query false-accept bound (`ℝ≥0∞`)**: for every non-Twin-DH query `qry`,
the trapdoor test accepts with probability at most `(q : ℝ≥0∞)⁻¹`. -/
theorem eval_trapdoorTest_le_inv_q [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) {x₁ x₂ : ZMod q} {qry : TwinQuery G}
    (hnot : ¬ isTwinDH q g (x₁ • g) (x₂ • g) qry) :
    ((PMF.uniformOfFintype (ZMod q)).map
      fun r => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true ≤ (q : ℝ≥0∞)⁻¹ := by
  obtain ⟨y, hy⟩ := (smul_bijective hcard hg).surjective qry.Y
  by_cases hZ₁ : qry.Z₁ = y • (x₁ • g)
  · have hZ₂ : qry.Z₂ ≠ y • (x₂ • g) := fun h2 => hnot ⟨y, hy.symm, hZ₁, h2⟩
    rw [eval_trapdoorTest_eq_zero hy.symm hZ₁ hZ₂]
    exact zero_le
  · exact le_of_eq (eval_trapdoorTest_eq_inv_q hcard hg hy.symm hZ₁)

/-- **Uniform single-query false-accept bound (`ℝ`)**: for every non-Twin-DH query `qry`,
the real acceptance probability is at most `1 / (q : ℝ)`. -/
theorem eval_trapdoorTest_toReal_le [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) {x₁ x₂ : ZMod q} {qry : TwinQuery G}
    (hnot : ¬ isTwinDH q g (x₁ • g) (x₂ • g) qry) :
    (((PMF.uniformOfFintype (ZMod q)).map
      fun r => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true).toReal ≤ 1 / (q : ℝ) := by
  have hle := eval_trapdoorTest_le_inv_q hcard hg hnot
  have hne : ((q : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hr := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at hr

/-- For *any* query `qry` (valid or invalid), at most one `r : ZMod q` causes `trapdoorTestBool`
to disagree with `realTwinDHOracle q g (x₁ • g) (x₂ • g)`. -/
theorem card_filter_disagree_le_one [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) (qry : TwinQuery G) :
    (Finset.univ.filter fun r : ZMod q =>
      trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry ≠
        realTwinDHOracle q g (x₁ • g) (x₂ • g) qry).card ≤ 1 := by
  by_cases h : isTwinDH q g (x₁ • g) (x₂ • g) qry
  · have hemp : (Finset.univ.filter fun r : ZMod q =>
        trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry ≠
          realTwinDHOracle q g (x₁ • g) (x₂ • g) qry) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      have h1 : trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry = true :=
        (trapdoorTestBool_eq_true_iff _ _ _).mpr (trapdoorTest_of_isTwinDH h r)
      have h2 : realTwinDHOracle q g (x₁ • g) (x₂ • g) qry = true :=
        (realTwinDHOracle_eq_true_iff _ _ _ _).mpr h
      rw [h1, h2]
      exact not_not.mpr rfl
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le 1
  · have h2 : realTwinDHOracle q g (x₁ • g) (x₂ • g) qry = false := by
      cases hb : realTwinDHOracle q g (x₁ • g) (x₂ • g) qry with
      | false => rfl
      | true => exact absurd ((realTwinDHOracle_eq_true_iff _ _ _ _).mp hb) h
    have hEq : (Finset.univ.filter fun r : ZMod q =>
        trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry ≠
          realTwinDHOracle q g (x₁ • g) (x₂ • g) qry) =
        Finset.univ.filter fun r : ZMod q =>
          trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry = true := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h2, ne_eq,
        Bool.not_eq_false]
    rw [hEq]
    exact card_filter_trapdoorTest_le_one hcard hg h

/-! ### Helper converting Boolean filter cardinality to `PMF` probability -/

/-- For any Boolean predicate `f : ZMod q → Bool`, the probability of `true` under uniform `ZMod q`
equals `(filter card) * q⁻¹`. -/
private theorem uniform_map_bool_apply_true (f : ZMod q → Bool) :
    ((PMF.uniformOfFintype (ZMod q)).map f) true =
      ((Finset.univ.filter fun r : ZMod q => f r = true).card : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  rw [PMF.map, Function.comp_def]
  have hdec : (fun r : ZMod q => PMF.pure (f r)) = fun r => PMF.pure (decide (f r = true)) :=
    funext fun r => by simp only [Bool.decide_eq_true]
  rw [hdec, PMF.bind_pure_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype, ZMod.card]
  rfl

/-- `ℝ≥0∞` upper bound `k * q⁻¹` turned into `.toReal ≤ k / q`. -/
private theorem toReal_le_div_of_le_mul_inv {x : ℝ≥0∞} {k : ℕ}
    (hle : x ≤ (k : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) :
    x.toReal ≤ (k : ℝ) / (q : ℝ) := by
  have hne : (k : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero))
  have hr := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← div_eq_mul_inv] at hr

/-! ### Non-adaptive `Q`-query batch union bound -/

/-- **Non-adaptive `Q`-batch cardinality bound**: at most `Q` values of `r : ZMod q` disagree with
the real Twin-DH oracle on any query in `queries : Fin Q → TwinQuery G`. -/
theorem card_filter_batchDisagree_le [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) {Q : ℕ} (queries : Fin Q → TwinQuery G) :
    (Finset.univ.filter fun r : ZMod q =>
      ∃ i : Fin Q, trapdoorTestBool r (trapdoorShift x₁ x₂ r) (queries i) ≠
        realTwinDHOracle q g (x₁ • g) (x₂ • g) (queries i)).card ≤ Q := by
  have hsub : (Finset.univ.filter fun r : ZMod q =>
      ∃ i : Fin Q, trapdoorTestBool r (trapdoorShift x₁ x₂ r) (queries i) ≠
        realTwinDHOracle q g (x₁ • g) (x₂ • g) (queries i)) ⊆
      Finset.univ.biUnion (fun i : Fin Q => Finset.univ.filter fun r : ZMod q =>
        trapdoorTestBool r (trapdoorShift x₁ x₂ r) (queries i) ≠
          realTwinDHOracle q g (x₁ • g) (x₂ • g) (queries i)) := by
    intro r hr
    rcases (Finset.mem_filter.mp hr).right with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hi⟩⟩
  calc _ ≤ (Finset.univ.biUnion fun i : Fin Q => Finset.univ.filter fun r : ZMod q =>
          trapdoorTestBool r (trapdoorShift x₁ x₂ r) (queries i) ≠
            realTwinDHOracle q g (x₁ • g) (x₂ • g) (queries i)).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin Q, (Finset.univ.filter fun r : ZMod q =>
          trapdoorTestBool r (trapdoorShift x₁ x₂ r) (queries i) ≠
            realTwinDHOracle q g (x₁ • g) (x₂ • g) (queries i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin Q, 1 := Finset.sum_le_sum fun i _ =>
          card_filter_disagree_le_one hcard hg x₁ x₂ (queries i)
    _ = Q := by simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]

/-- **Non-adaptive `Q`-batch disagreement bound (`ℝ≥0∞`)**: the probability over uniform `r` that
any query in a `Q`-query batch disagrees with `realTwinDHOracle` is at most `Q * q⁻¹`. -/
theorem batchDisagree_prob_le [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) {Q : ℕ} (queries : Fin Q → TwinQuery G) :
    ((PMF.uniformOfFintype (ZMod q)).map fun r =>
      decide (∃ i : Fin Q, trapdoorTestBool r (trapdoorShift x₁ x₂ r) (queries i) ≠
        realTwinDHOracle q g (x₁ • g) (x₂ • g) (queries i))) true ≤
      (Q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  rw [uniform_map_bool_apply_true]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have hc := card_filter_batchDisagree_le hcard hg x₁ x₂ queries
  simpa only [decide_eq_true_eq] using (Nat.cast_le (α := ℝ≥0∞)).mpr hc

/-- **Non-adaptive `Q`-batch disagreement bound (`ℝ`)**: the real disagreement probability is at
most `(Q : ℝ) / (q : ℝ)`. -/
theorem batchDisagree_prob_toReal_le [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) {Q : ℕ} (queries : Fin Q → TwinQuery G) :
    (((PMF.uniformOfFintype (ZMod q)).map fun r =>
      decide (∃ i : Fin Q, trapdoorTestBool r (trapdoorShift x₁ x₂ r) (queries i) ≠
        realTwinDHOracle q g (x₁ • g) (x₂ • g) (queries i))) true).toReal ≤
      (Q : ℝ) / (q : ℝ) :=
  toReal_le_div_of_le_mul_inv (batchDisagree_prob_le hcard hg x₁ x₂ queries)

end PrimeOrder

/-! ### Adaptive `Q`-query oracle adversary and simulation bound -/

/-- A deterministic adaptive oracle adversary issuing at most `Q` Twin Diffie–Hellman queries in
`G` and returning an output in `α`. -/
inductive AdaptiveAdv (G α : Type*) : ℕ → Type _ where
  /-- Halt immediately and return `a`. -/
  | done {Q : ℕ} (a : α) : AdaptiveAdv G α Q
  /-- Issue query `qry` and continue with `cont b` on Boolean oracle reply `b`. -/
  | query {Q : ℕ} (qry : TwinQuery G) (cont : Bool → AdaptiveAdv G α Q) :
      AdaptiveAdv G α (Q + 1)

namespace AdaptiveAdv

/-- Execute a deterministic adaptive oracle adversary against Boolean oracle `O`. -/
@[expose] def run {G α : Type*} (O : TwinQuery G → Bool) :
    {Q : ℕ} → AdaptiveAdv G α Q → α
  | _, .done a => a
  | _, .query qry cont => (cont (O qry)).run O

/-- Returns `true` iff `O₁` and `O₂` disagree on at least one query along the canonical execution
guided by `O₁`. -/
@[expose] def disagreed {G α : Type*} (O₁ O₂ : TwinQuery G → Bool) :
    {Q : ℕ} → AdaptiveAdv G α Q → Bool
  | _, .done _ => false
  | _, .query qry cont => (O₁ qry != O₂ qry) || (cont (O₁ qry)).disagreed O₁ O₂

/-- If `O₁` and `O₂` never disagree along `adv`'s canonical `O₁`-transcript, then `adv.run O₁` and
`adv.run O₂` produce the exact same output. -/
theorem run_eq_of_disagreed_false {G α : Type*} {O₁ O₂ : TwinQuery G → Bool} :
    ∀ {Q : ℕ} (adv : AdaptiveAdv G α Q), adv.disagreed O₁ O₂ = false → adv.run O₁ = adv.run O₂
  | _, .done _, _ => rfl
  | _, .query qry cont, h => by
    simp only [disagreed, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
    simp only [run, ← h.left]
    exact run_eq_of_disagreed_false (cont (O₁ qry)) h.right

end AdaptiveAdv

section AdaptiveBounds

variable {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- **Adaptive `Q`-query cardinality bound**: for any deterministic adaptive `Q`-query adversary
`adv`, at most `Q` values of `r : ZMod q` cause `trapdoorTestBool r (trapdoorShift x₁ x₂ r)` to
disagree with `realTwinDHOracle q g (x₁ • g) (x₂ • g)` along `adv`'s execution. -/
theorem card_filter_adaptiveDisagreed_le [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) {α : Type*} :
    ∀ {Q : ℕ} (adv : AdaptiveAdv G α Q),
      (Finset.univ.filter fun r : ZMod q =>
        adv.disagreed (realTwinDHOracle q g (x₁ • g) (x₂ • g))
          (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) = true).card ≤ Q
  | Q, .done _ => by
    simp only [AdaptiveAdv.disagreed, Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
    exact Nat.zero_le Q
  | Q + 1, .query qry cont => by
    have hsub :
        (Finset.univ.filter fun r : ZMod q =>
          (AdaptiveAdv.query qry cont).disagreed (realTwinDHOracle q g (x₁ • g) (x₂ • g))
            (fun q' => trapdoorTestBool r (trapdoorShift x₁ x₂ r) q') = true) ⊆
        (Finset.univ.filter fun r : ZMod q =>
          trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry ≠
            realTwinDHOracle q g (x₁ • g) (x₂ • g) qry) ∪
        (Finset.univ.filter fun r : ZMod q =>
          (cont (realTwinDHOracle q g (x₁ • g) (x₂ • g) qry)).disagreed
            (realTwinDHOracle q g (x₁ • g) (x₂ • g))
            (fun q' => trapdoorTestBool r (trapdoorShift x₁ x₂ r) q') = true) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, AdaptiveAdv.disagreed,
        Bool.or_eq_true, bne_iff_ne] at hr
      rw [Finset.mem_union]
      rcases hr with hq | hrest
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hq.symm⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrest⟩)
    have h1 := card_filter_disagree_le_one hcard hg x₁ x₂ qry
    have h2 := card_filter_adaptiveDisagreed_le hcard hg x₁ x₂
      (cont (realTwinDHOracle q g (x₁ • g) (x₂ • g) qry))
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **Adaptive `Q`-query disagreement probability bound (`ℝ≥0∞`)**: `≤ Q * q⁻¹`. -/
theorem adaptiveDisagreed_prob_le [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) {α : Type*} {Q : ℕ} (adv : AdaptiveAdv G α Q) :
    ((PMF.uniformOfFintype (ZMod q)).map fun r =>
      adv.disagreed (realTwinDHOracle q g (x₁ • g) (x₂ • g))
        (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) true ≤
      (Q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  rw [uniform_map_bool_apply_true]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α := ℝ≥0∞)).mpr (card_filter_adaptiveDisagreed_le hcard hg x₁ x₂ adv))
    zero_le

/-- **Adaptive `Q`-query disagreement probability bound (`ℝ`)**: `≤ Q / q`. -/
theorem adaptiveDisagreed_prob_toReal_le [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) {α : Type*} {Q : ℕ} (adv : AdaptiveAdv G α Q) :
    (((PMF.uniformOfFintype (ZMod q)).map fun r =>
      adv.disagreed (realTwinDHOracle q g (x₁ • g) (x₂ • g))
        (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) true).toReal ≤
      (Q : ℝ) / (q : ℝ) :=
  toReal_le_div_of_le_mul_inv (adaptiveDisagreed_prob_le hcard hg x₁ x₂ adv)

/-- **Adaptive oracle-simulation distinguishing bound in `ℝ` (deterministic adversary)**: for any
fixed `(x₁, x₂)` and any deterministic adaptive `Q`-query adversary `adv : AdaptiveAdv G Bool Q`,
`|Pr[adv^real = true] - Pr[adv^trapdoor = true]| ≤ (Q : ℝ) / (q : ℝ)`. -/
theorem abs_adaptive_real_sub_trapdoor_le [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) {Q : ℕ}
    (adv : AdaptiveAdv G Bool Q) :
    |(PMF.pure (adv.run (realTwinDHOracle q g (x₁ • g) (x₂ • g))) true).toReal -
      (((PMF.uniformOfFintype (ZMod q)).map fun r =>
        adv.run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) true).toReal| ≤
      (Q : ℝ) / (q : ℝ) := by
  have hprob : (((PMF.uniformOfFintype (ZMod q)).map fun r =>
      adv.run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) true).toReal =
      ((Finset.univ.filter fun r : ZMod q =>
        adv.run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) = true).card : ℝ) /
        (q : ℝ) := by
    rw [uniform_map_bool_apply_true, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hbadCard := card_filter_adaptiveDisagreed_le hcard hg x₁ x₂ adv
  rw [hprob]
  cases hreal : adv.run (realTwinDHOracle q g (x₁ • g) (x₂ • g)) with
  | false =>
    simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, zero_sub,
      abs_neg]
    have hnn : 0 ≤ ((Finset.univ.filter fun r : ZMod q =>
        adv.run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) = true).card : ℝ) /
        (q : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hqPos)
    rw [abs_of_nonneg hnn]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hqPos)
    refine (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card ?_).trans hbadCard)
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ r, ?_⟩
    cases hd : adv.disagreed (realTwinDHOracle q g (x₁ • g) (x₂ • g))
        (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) with
    | true => rfl
    | false =>
      have heq := AdaptiveAdv.run_eq_of_disagreed_false adv hd
      rw [hreal, hr.right] at heq
      exact absurd heq (by decide)
  | true =>
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
    have hsubEq : 1 - ((Finset.univ.filter fun r : ZMod q =>
        adv.run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) = true).card : ℝ) /
        (q : ℝ) =
        ((Finset.univ.filter fun r : ZMod q =>
          adv.run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) ≠ true).card : ℝ) /
          (q : ℝ) := by
      have hpart : (Finset.univ.filter fun r : ZMod q =>
          adv.run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) = true).card +
        (Finset.univ.filter fun r : ZMod q =>
          adv.run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) ≠ true).card = q := by
        simpa only [Finset.card_univ, ZMod.card] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod q)))
            (fun r => adv.run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) = true)
      have hpartR : ((Finset.univ.filter fun r : ZMod q =>
          adv.run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) = true).card : ℝ) +
        ((Finset.univ.filter fun r : ZMod q =>
          adv.run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) ≠ true).card : ℝ) =
        (q : ℝ) := by exact_mod_cast hpart
      have hqNe : (q : ℝ) ≠ 0 := ne_of_gt hqPos
      rw [one_sub_div hqNe, ← hpartR, add_sub_cancel_left]
    rw [hsubEq, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hqPos))]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hqPos)
    refine (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card ?_).trans hbadCard)
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ r, ?_⟩
    cases hd : adv.disagreed (realTwinDHOracle q g (x₁ • g) (x₂ • g))
        (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) with
    | true => rfl
    | false =>
      have heq := AdaptiveAdv.run_eq_of_disagreed_false adv hd
      rw [hreal] at heq
      exact absurd heq.symm hr.right

/-- **Adaptive oracle-simulation distinguishing bound (randomized adversary)**: averaging over any
finite coin distribution `μ : PMF Coin` and coin-indexed adaptive `Q`-query adversary
`adv : Coin → AdaptiveAdv G Bool Q`, `|Pr[A^real = true] - Pr[A^trapdoor = true]| ≤ Q / q`. -/
theorem abs_randAdaptive_real_sub_trapdoor_le [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) {Coin : Type*}
    [Finite Coin] (μ : PMF Coin) {Q : ℕ} (adv : Coin → AdaptiveAdv G Bool Q) :
    |((μ.map fun c => (adv c).run (realTwinDHOracle q g (x₁ • g) (x₂ • g))) true).toReal -
      ((μ.bind fun c => (PMF.uniformOfFintype (ZMod q)).map fun r =>
        (adv c).run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) true).toReal| ≤
      (Q : ℝ) / (q : ℝ) := by
  cases nonempty_fintype Coin
  have hfin : ∀ (F : Coin → PMF Bool) (c : Coin), μ c * F c true ≠ ⊤ := fun F c =>
    ENNReal.mul_ne_top
      (ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one μ c) ENNReal.one_lt_top))
      (ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one (F c) true) ENNReal.one_lt_top))
  have hexp : ∀ (F : Coin → PMF Bool),
      ((μ.bind F) true).toReal = ∑ c : Coin, (μ c).toReal * (F c true).toReal := fun F => by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun c _ => hfin F c)]
    exact Finset.sum_congr rfl fun c _ => ENNReal.toReal_mul
  let pReal : Coin → ℝ := fun c =>
    (PMF.pure ((adv c).run (realTwinDHOracle q g (x₁ • g) (x₂ • g))) true).toReal
  let pTrap : Coin → ℝ := fun c =>
    (((PMF.uniformOfFintype (ZMod q)).map fun r =>
      (adv c).run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) true).toReal
  have hL : ((μ.map fun c => (adv c).run (realTwinDHOracle q g (x₁ • g) (x₂ • g))) true).toReal =
      ∑ c : Coin, (μ c).toReal * pReal c :=
    hexp (fun c => PMF.pure ((adv c).run (realTwinDHOracle q g (x₁ • g) (x₂ • g))))
  have hR : ((μ.bind fun c => (PMF.uniformOfFintype (ZMod q)).map fun r =>
        (adv c).run (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) true).toReal =
      ∑ c : Coin, (μ c).toReal * pTrap c :=
    hexp _
  rw [hL, hR, ← Finset.sum_sub_distrib]
  have hsumOne : ∑ c : Coin, (μ c).toReal = 1 := by
    have hμfin : ∀ c : Coin, μ c ≠ ⊤ := fun c =>
      ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one μ c) ENNReal.one_lt_top)
    have htsum : ∑ c : Coin, μ c = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
    rw [← ENNReal.toReal_sum (fun c _ => hμfin c), htsum, ENNReal.toReal_one]
  calc _ ≤ ∑ c : Coin, |(μ c).toReal * pReal c - (μ c).toReal * pTrap c| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c : Coin, (μ c).toReal * |pReal c - pTrap c| :=
        Finset.sum_congr rfl fun c _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ c : Coin, (μ c).toReal * ((Q : ℝ) / (q : ℝ)) :=
        Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left
            (abs_adaptive_real_sub_trapdoor_le hcard hg x₁ x₂ (adv c)) ENNReal.toReal_nonneg
    _ = (Q : ℝ) / (q : ℝ) := by
        rw [← Finset.sum_mul, hsumOne, one_mul]

/-- **Adaptive oracle-simulation bound averaged over full trapdoor key generation**: for any
family of deterministic adaptive `Q`-query adversaries `adv : G → G → AdaptiveAdv G Bool Q` taking
the public key `(X₁, X₂)`, comparing the real `isTwinDH` oracle on uniform `(x₁ • g, x₂ • g)`
against the trapdoor oracle on `(x₁ • g, trapdoorSecond g (x₁ • g) r s)` for uniform `(x₁, r, s)`
gives distinguishing gap at most `(Q : ℝ) / (q : ℝ)`. -/
theorem abs_adaptive_fullKey_sub_le [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) {Q : ℕ} (adv : G → G → AdaptiveAdv G Bool Q) :
    |((((PMF.uniformOfFintype (ZMod q)).bind fun x₁ =>
        (PMF.uniformOfFintype (ZMod q)).map fun x₂ =>
          (adv (x₁ • g) (x₂ • g)).run (realTwinDHOracle q g (x₁ • g) (x₂ • g))) true).toReal) -
      ((((PMF.uniformOfFintype (ZMod q)).bind fun x₁ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).map fun s =>
            (adv (x₁ • g) (trapdoorSecond g (x₁ • g) r s)).run
              (fun qry => trapdoorTestBool r s qry)) true).toReal)| ≤
      (Q : ℝ) / (q : ℝ) := by
  have hreparam :
      ((PMF.uniformOfFintype (ZMod q)).bind fun x₁ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).map fun s =>
            (adv (x₁ • g) (trapdoorSecond g (x₁ • g) r s)).run
              (fun qry => trapdoorTestBool r s qry)) =
      ((PMF.uniformOfFintype (ZMod q)).bind fun x₁ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x₂ =>
          (PMF.uniformOfFintype (ZMod q)).map fun r =>
            (adv (x₁ • g) (x₂ • g)).run
              (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) := by
    have hmap := congrArg (PMF.map fun k : TrapdoorKey q G =>
      (adv k.X₁ k.X₂).run (fun qry => trapdoorTestBool k.r k.s qry)) (eval_trapdoor_reparam g)
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap
  rw [hreparam]
  let fReal : ZMod q → ZMod q → ℝ := fun x₁ x₂ =>
    (PMF.pure ((adv (x₁ • g) (x₂ • g)).run (realTwinDHOracle q g (x₁ • g) (x₂ • g))) true).toReal
  let fTrap : ZMod q → ZMod q → ℝ := fun x₁ x₂ =>
    (((PMF.uniformOfFintype (ZMod q)).map fun r =>
      (adv (x₁ • g) (x₂ • g)).run
        (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) true).toReal
  have havg : ∀ (F : ZMod q → ZMod q → PMF Bool),
      (((PMF.uniformOfFintype (ZMod q)).bind fun x₁ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun x₂ => F x₁ x₂) true).toReal =
        (∑ x₁ : ZMod q, ∑ x₂ : ZMod q, (F x₁ x₂ true).toReal) / ((q : ℝ) * (q : ℝ)) := by
    intro F
    have hle1 : ∀ x₁ x₂ : ZMod q, F x₁ x₂ true ≠ ⊤ := fun x₁ x₂ =>
      ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one (F x₁ x₂) true) ENNReal.one_lt_top)
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype,
      ← Finset.mul_sum]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun x₁ _ => ENNReal.sum_ne_top.mpr fun x₂ _ => hle1 x₁ x₂)]
    simp_rw [ENNReal.toReal_sum (fun x₂ _ => hle1 _ x₂)]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, mul_inv]
    ring
  have hL : (((PMF.uniformOfFintype (ZMod q)).bind fun x₁ =>
      (PMF.uniformOfFintype (ZMod q)).map fun x₂ =>
        (adv (x₁ • g) (x₂ • g)).run (realTwinDHOracle q g (x₁ • g) (x₂ • g))) true).toReal =
      (∑ x₁ : ZMod q, ∑ x₂ : ZMod q, fReal x₁ x₂) / ((q : ℝ) * (q : ℝ)) := by
    exact havg (fun x₁ x₂ => PMF.pure ((adv (x₁ • g) (x₂ • g)).run
      (realTwinDHOracle q g (x₁ • g) (x₂ • g))))
  have hR : (((PMF.uniformOfFintype (ZMod q)).bind fun x₁ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun x₂ =>
        (PMF.uniformOfFintype (ZMod q)).map fun r =>
          (adv (x₁ • g) (x₂ • g)).run
            (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) true).toReal =
      (∑ x₁ : ZMod q, ∑ x₂ : ZMod q, fTrap x₁ x₂) / ((q : ℝ) * (q : ℝ)) :=
    havg _
  rw [hL, hR, ← sub_div, ← Finset.sum_sub_distrib]
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hqqPos : (0 : ℝ) < (q : ℝ) * (q : ℝ) := mul_pos hqPos hqPos
  rw [abs_div, abs_of_pos hqqPos]
  have hsumLe : |∑ x₁ : ZMod q, ((∑ x₂ : ZMod q, fReal x₁ x₂) - ∑ x₂ : ZMod q, fTrap x₁ x₂)| ≤
      ((q : ℝ) * (q : ℝ)) * ((Q : ℝ) / (q : ℝ)) := by
    calc _ ≤ ∑ x₁ : ZMod q, |(∑ x₂ : ZMod q, fReal x₁ x₂) - ∑ x₂ : ZMod q, fTrap x₁ x₂| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x₁ : ZMod q, ∑ x₂ : ZMod q, |fReal x₁ x₂ - fTrap x₁ x₂| := by
            refine Finset.sum_le_sum fun x₁ _ => ?_
            rw [← Finset.sum_sub_distrib]
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x₁ : ZMod q, ∑ _x₂ : ZMod q, ((Q : ℝ) / (q : ℝ)) :=
            Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
              abs_adaptive_real_sub_trapdoor_le hcard hg x₁ x₂ (adv (x₁ • g) (x₂ • g))
      _ = ((q : ℝ) * (q : ℝ)) * ((Q : ℝ) / (q : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_assoc]
  exact (div_le_iff₀ hqqPos).mpr (by rw [mul_comm]; exact hsumLe)

end AdaptiveBounds

end Cslib.Crypto.TwinDH
