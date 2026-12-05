/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card

/-!
# Twin Diffie–Hellman Trapdoor Test (Finite-Group Step)

This module formalizes the finite-group algebraic and `PMF` core of the Twin Diffie–Hellman (`2DH`)
Trapdoor Test: the `isTwinDH` relation, trapdoor key reparametrization, the exact single-query
Trapdoor Test acceptance probabilities, and adaptive `Q`-query oracle-simulation bounds (`≤ Q / q`)
over any prime-order cyclic group written as an additive `ZMod q`-module `G` (`[Fact q.Prime]`,
`Fintype.card G = q`, nonzero generator `g : G`).

## Overview

1. **Structures and predicates (`TwinQuery`, `TrapdoorKey`, `isDH`, `isTwinDH`, `trapdoorSecond`,
   `trapdoorShift`, `trapdoorTest`, `trapdoorTestBool`):**
   - `isDH q g X Y Z` asserts `∃ y : ZMod q, Y = y • g ∧ Z = y • X`.
   - `isTwinDH q g X₁ X₂ qry` asserts `∃ y : ZMod q, qry.Y = y • g ∧ qry.Z₁ = y • X₁ ∧
     qry.Z₂ = y • X₂` (equivalent to `isDH q g X₁ qry.Y qry.Z₁ ∧ isDH q g X₂ qry.Y qry.Z₂` when
     `g ≠ 0`, `isTwinDH_iff_and_isDH`).
   - Given `X₁ = x₁ • g` and trapdoor scalars `(r, s)`, `trapdoorSecond g X₁ r s = s • g - r • X₁`
     equals `x₂ • g` when `s = trapdoorShift x₁ x₂ r = x₂ + r * x₁`.
   - `trapdoorTest r s qry` checks `qry.Z₂ + r • qry.Z₁ = s • qry.Y`, with computable Boolean test
     `trapdoorTestBool`.
   - The core predicates omit `[Fact q.Prime]` so degenerate (`g = 0`) and composite-modulus
     (e.g. `ZMod 6`) counterexamples can invoke them directly.

2. **Trapdoor key uniformity and reparametrization (`eval_trapdoorSecond_uniform`,
   `eval_trapdoorKey_uniform`, `eval_trapdoor_reparam`):**
   - For fixed `X₁` and uniform `(r, s) : ZMod q × ZMod q`, `X₂ = trapdoorSecond g X₁ r s` is
     exact uniform over `G`.
   - For fixed `x₁ : ZMod q` and uniform `(r, s)`, `⟨x₁ • g, trapdoorSecond g (x₁ • g) r s, r, s⟩`
     has the exact same joint `PMF` as drawing independent uniform `(x₂, r)` and setting
     `s = trapdoorShift x₁ x₂ r` (`eval_trapdoor_reparam`).

3. **Exact Trapdoor Test probabilities (`trapdoorTest_of_isTwinDH`, `eval_trapdoorTest_of_isTwinDH`,
   `not_trapdoorTest_of_fst_eq_snd_ne`, `eval_trapdoorTest_eq_zero`,
   `eval_trapdoorTest_eq_inv_q`, `eval_trapdoorTest_le_inv_q`):**
   For fixed `x₁, x₂ : ZMod q` and any query `qry` with `qry.Y = y • g`:
   - **Completeness:** if `isTwinDH q g (x₁ • g) (x₂ • g) qry`, every `r : ZMod q` passes
     (`Pr = 1`).
   - **False-accept case 1 (`qry.Z₁ = y • (x₁ • g)` and `qry.Z₂ ≠ y • (x₂ • g)`):** zero `r` pass
     (`Pr = 0`).
   - **False-accept case 2 (`qry.Z₁ ≠ y • (x₁ • g)`):** a unique `r` passes, giving exact `PMF`
     acceptance probability `(q : ℝ≥0∞)⁻¹`.
   - **Uniform false-accept bound:** for every `¬ isTwinDH q g (x₁ • g) (x₂ • g) qry`, acceptance
     probability is at most `(q : ℝ≥0∞)⁻¹`.

4. **Adaptive `Q`-query oracle simulation (`evalOracle`, `abs_adaptive_real_sub_trapdoor_le`,
   `abs_adaptive_fullKey_sub_le`):**
   - Any randomized adaptive `Q`-query adversary
     `adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool` with `adv.IsQueryBounded Q`
     satisfies distinguishing advantage at most `(Q : ℝ) / (q : ℝ)` between the real
     `realTwinDHOracle` and the trapdoor oracle `trapdoorTestBool r s`, both for fixed `(x₁, x₂)`
     and averaged over full key generation `(r, s)` with fixed `x₁`.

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
* `Cslib.Crypto.TwinDH.evalOracle`: evaluate a randomized adaptive adversary against a Boolean
  `TwinQuery G → Bool` oracle.

## Main results

* `Cslib.Crypto.TwinDH.isTwinDH_iff_and_isDH`: `isTwinDH` splits into two `isDH` instances when
  `g ≠ 0`.
* `Cslib.Crypto.TwinDH.eval_trapdoorSecond_uniform`,
  `Cslib.Crypto.TwinDH.eval_trapdoorKey_uniform`,
  `Cslib.Crypto.TwinDH.eval_trapdoor_reparam`: exact uniformity and reparametrization of the
  trapdoor key.
* `Cslib.Crypto.TwinDH.trapdoorTest_of_isTwinDH`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_of_isTwinDH`: exact completeness (`Pr = 1`).
* `Cslib.Crypto.TwinDH.not_trapdoorTest_of_fst_eq_snd_ne`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_eq_zero`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_eq_inv_q`,
  `Cslib.Crypto.TwinDH.eval_trapdoorTest_le_inv_q`: exact Trapdoor Test false-accept law (`0` in
  case 1, `q⁻¹` in case 2, `≤ q⁻¹` uniformly).
* `Cslib.Crypto.TwinDH.abs_adaptive_real_sub_trapdoor_le`,
  `Cslib.Crypto.TwinDH.abs_adaptive_fullKey_sub_le`: adaptive `Q`-query `ProbOracleComp`
  oracle-simulation bounds (`≤ Q / q`) for fixed `(x₁, x₂)` and averaged over trapdoor key
  generation with fixed `x₁`.

## Scope

* This module is an intermediate finite-group algebraic and `PMF` step toward the Trapdoor Test
  Lemma and Strong Twin Diffie–Hellman (`2DH`) reductions. Asymptotic uniform strict-PPT reductions
  from Strong `2DH` to `CDH` (`IsPPTOn` / `PrimeOrderGroupFamily`) and concrete PKE/KEM
  constructions are left out of scope for future work.

## References

* Mathematical background context: D. Cash, E. Kiltz, and V. Shoup, *The Twin Diffie–Hellman
  Problem and Applications*, EUROCRYPT 2008 / *J. Cryptology* 2009 (not verified line-by-line at
  source; no section/theorem locator or result-registry entry is claimed here).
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
@[simp] theorem trapdoorTestBool_eq_true_iff [DecidableEq G] (r s : ZMod q) (qry : TwinQuery G) :
    trapdoorTestBool r s qry = true ↔ trapdoorTest r s qry :=
  decide_eq_true_iff

/-- Classical Boolean indicator for the real Twin Diffie–Hellman oracle `isTwinDH q g X₁ X₂`. -/
noncomputable def realTwinDHOracle (q : ℕ) {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] (g X₁ X₂ : G) (qry : TwinQuery G) : Bool :=
  open scoped Classical in
  decide (isTwinDH q g X₁ X₂ qry)

/-- `realTwinDHOracle` returns `true` iff `isTwinDH q g X₁ X₂ qry` holds. -/
@[simp] theorem realTwinDHOracle_eq_true_iff (g X₁ X₂ : G) (qry : TwinQuery G) :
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

end BasicDefs

/-! ### Reparametrization and completeness/zero-probability laws (`NeZero q`) -/

section NeZeroOrder

variable {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- **Trapdoor reparametrization (fixed `x₁`)**: sampling independent uniform `(r, s)` and setting
`X₂ = s • g - r • (x₁ • g)` induces the exact same `PMF` on `TrapdoorKey q G` as sampling
independent uniform `(x₂, r)` and setting `s = x₂ + r * x₁`. -/
theorem eval_trapdoor_reparam (g : G) (x₁ : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype (ZMod q)).map fun s =>
        (⟨x₁ • g, trapdoorSecond g (x₁ • g) r s, r, s⟩ : TrapdoorKey q G)) =
    ((PMF.uniformOfFintype (ZMod q)).bind fun x₂ =>
      (PMF.uniformOfFintype (ZMod q)).map fun r =>
        (⟨x₁ • g, x₂ • g, r, trapdoorShift x₁ x₂ r⟩ : TrapdoorKey q G)) := by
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

end NeZeroOrder

/-! ### Prime-order module algebra, key uniformity, and false-accept law -/

section PrimeOrder

variable {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

private theorem smul_bijective [Fintype G] (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) :
    Function.Bijective fun a : ZMod q => a • g := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨smul_left_injective (ZMod q) hg, ?_⟩
  rw [ZMod.card, hcard]

/-- Over a prime-order module with `g ≠ 0`, `isTwinDH q g X₁ X₂ qry` is equivalent to the
conjunction of two `isDH` triples. -/
theorem isTwinDH_iff_and_isDH {g X₁ X₂ : G} (hg : g ≠ 0) (qry : TwinQuery G) :
    isTwinDH q g X₁ X₂ qry ↔ isDH q g X₁ qry.Y qry.Z₁ ∧ isDH q g X₂ qry.Y qry.Z₂ := by
  constructor
  · rintro ⟨y, hY, hZ₁, hZ₂⟩
    exact ⟨⟨y, hY, hZ₁⟩, ⟨y, hY, hZ₂⟩⟩
  · rintro ⟨⟨y₁, hY₁, hZ₁⟩, ⟨y₂, hY₂, hZ₂⟩⟩
    have hy : y₁ = y₂ := smul_left_injective (ZMod q) hg (hY₁.symm.trans hY₂)
    subst hy
    exact ⟨y₁, hY₁, hZ₁, hZ₂⟩

/-- **Single-scalar trapdoor uniformity**: for any fixed `X₁ : G` and `r : ZMod q`,
`trapdoorSecond g X₁ r s` is uniformly distributed over `G` when `s` is uniform in `ZMod q`. -/
theorem eval_trapdoorSecond_uniform [Fintype G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (X₁ : G) (r : ZMod q) :
    (PMF.uniformOfFintype (ZMod q)).map (fun s => trapdoorSecond g X₁ r s) =
      PMF.uniformOfFintype G := by
  let e : ZMod q ≃ G :=
    (Equiv.ofBijective _ (smul_bijective hcard hg)).trans (Equiv.subRight (r • X₁))
  exact PMF.uniformOfFintype_map_equiv e

/-- **Public-key uniformity**: for fixed `X₁ : G` and uniform `(r, s) : ZMod q × ZMod q`, the pair
`(X₁, trapdoorSecond g X₁ r s)` has the exact law of `(X₁, X₂)` for uniform `X₂ : G`. -/
theorem eval_trapdoorKey_uniform [Fintype G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (X₁ : G) :
    (PMF.uniformOfFintype (ZMod q × ZMod q)).map
        (fun rs => (X₁, trapdoorSecond g X₁ rs.fst rs.snd)) =
      (PMF.uniformOfFintype G).map (fun X₂ => (X₁, X₂)) := by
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

private theorem trapdoorTest_trapdoorShift_iff {g : G} (hg : g ≠ 0) {x₁ x₂ y z₁ z₂ : ZMod q}
    {qry : TwinQuery G} (hY : qry.Y = y • g) (hZ₁ : qry.Z₁ = z₁ • g) (hZ₂ : qry.Z₂ = z₂ • g)
    (r : ZMod q) :
    trapdoorTest r (trapdoorShift x₁ x₂ r) qry ↔ r * (z₁ - y * x₁) = y * x₂ - z₂ := by
  rw [trapdoorTest, trapdoorShift, hY, hZ₁, hZ₂]
  simp only [smul_smul, ← add_smul]
  constructor
  · intro h
    have hsc : z₂ + r * z₁ - (x₂ + r * x₁) * y = 0 :=
      sub_eq_zero.mpr (smul_left_injective (ZMod q) hg h)
    apply sub_eq_zero.mp
    rw [← hsc]
    ring
  · intro h
    congr 1
    have hsc : r * (z₁ - y * x₁) - (y * x₂ - z₂) = 0 := sub_eq_zero.mpr h
    apply sub_eq_zero.mp
    rw [← hsc]
    ring

private theorem trapdoorTest_iff_eq_unique {g : G} (hg : g ≠ 0) {x₁ x₂ y z₁ z₂ : ZMod q}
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

private theorem card_filter_trapdoorTest_eq_one [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) {x₁ x₂ y : ZMod q} {qry : TwinQuery G}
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

private theorem uniform_map_bool_apply_true (f : ZMod q → Bool) :
    ((PMF.uniformOfFintype (ZMod q)).map f) true =
      ((Finset.univ.filter fun r : ZMod q => f r = true).card : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  rw [PMF.map, Function.comp_def]
  have hdec : (fun r : ZMod q => PMF.pure (f r)) = fun r => PMF.pure (decide (f r = true)) :=
    funext fun r => by simp only [Bool.decide_eq_true]
  rw [hdec, PMF.bind_pure_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype, ZMod.card]
  rfl

/-- **Trapdoor Test exact `1 / q` probability (case 2)**: when `qry.Y = y • g` and
`qry.Z₁ ≠ y • (x₁ • g)`, the trapdoor test accepts with exact probability `(q : ℝ≥0∞)⁻¹`. -/
theorem eval_trapdoorTest_eq_inv_q [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) {x₁ x₂ y : ZMod q} {qry : TwinQuery G}
    (hY : qry.Y = y • g) (hne : qry.Z₁ ≠ y • (x₁ • g)) :
    ((PMF.uniformOfFintype (ZMod q)).map
      fun r => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true = (q : ℝ≥0∞)⁻¹ := by
  rw [uniform_map_bool_apply_true]
  simpa only [decide_eq_true_eq, Nat.cast_one, one_mul] using
    congrArg (fun k : ℕ => (k : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹)
      (card_filter_trapdoorTest_eq_one hcard hg (x₂ := x₂) hY hne)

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

private theorem card_filter_disagree_le_one [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) (qry : TwinQuery G) :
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
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h2, ne_eq, Bool.not_eq_false]
    rw [hEq]
    obtain ⟨y, hy⟩ := (smul_bijective hcard hg).surjective qry.Y
    by_cases hZ₁ : qry.Z₁ = y • (x₁ • g)
    · have hZ₂ : qry.Z₂ ≠ y • (x₂ • g) := fun h2 => h ⟨y, hy.symm, hZ₁, h2⟩
      have hemp : (Finset.univ.filter fun r : ZMod q =>
          trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _
        rw [trapdoorTestBool_eq_true_iff]
        exact not_trapdoorTest_of_fst_eq_snd_ne hy.symm hZ₁ hZ₂ r
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le 1
    · exact le_of_eq (card_filter_trapdoorTest_eq_one hcard hg hy.symm hZ₁)

end PrimeOrder

/-! ### Adaptive `Q`-query `ProbOracleComp` oracle simulation bounds -/

section AdaptiveBounds

/-- Evaluate a randomized adaptive oracle adversary
`adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool` against a deterministic Boolean oracle
`O : TwinQuery G → Bool`. -/
noncomputable def evalOracle {G : Type*} (O : TwinQuery G → Bool)
    (adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool) : PMF Bool :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fun qry => PMF.pure (O qry)))
    adv

@[simp] theorem evalOracle_pure {G : Type*} (O : TwinQuery G → Bool) (b : Bool) :
    evalOracle O (pure b) = PMF.pure b := by
  rw [evalOracle, OracleComp.evalWith_pure]

@[simp] theorem evalOracle_query_bind {G : Type*} (O : TwinQuery G → Bool) (qry : TwinQuery G)
    (cont : Bool → ProbOracleComp (fun _ : TwinQuery G => Bool) Bool) :
    evalOracle O (ProbOracleComp.query qry >>= cont) = evalOracle O (cont (O qry)) := by
  simp [evalOracle, ProbOracleComp.query, OracleComp.evalWith_bind, OracleComp.evalWith_query]

private noncomputable def trackOracle {G : Type*} (ans O₁ O₂ : TwinQuery G → Bool)
    (q : ℕ ⊕ TwinQuery G) (bad : Bool) :
    PMF ((probOracleSpec (fun _ : TwinQuery G => Bool)) q × Bool) :=
  match q with
  | .inl n => (ProbComp.unifOracle n).map (·, bad)
  | .inr qry => PMF.pure (ans qry, bad || (O₁ qry != O₂ qry))

private theorem runWith_trackOracle_fst {G : Type*} (ans O₁ O₂ : TwinQuery G → Bool)
    (adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool) (bad : Bool) :
    (OracleComp.runWith (trackOracle ans O₁ O₂) adv bad).map Prod.fst = evalOracle ans adv := by
  induction adv using OracleComp.induction generalizing bad with
  | pure a => simp [evalOracle]
  | query_bind q cont ih =>
    rcases q with n | qry
    · simp only [trackOracle, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        evalOracle, OracleComp.evalWith_freeMBind, OracleComp.evalWith_query,
        OracleComp.sumHandler, PMF.map_bind, PMF.bind_map, Function.comp_def]
      exact congrArg (PMF.bind (ProbComp.unifOracle n)) (funext fun c => ih c bad)
    · simp only [trackOracle, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        evalOracle, OracleComp.evalWith_freeMBind, OracleComp.evalWith_query,
        OracleComp.sumHandler, PMF.pure_bind]
      exact ih (ans qry) (bad || (O₁ qry != O₂ qry))

private theorem runWith_trackOracle_absorb {G : Type*} (ans O₁ O₂ : TwinQuery G → Bool)
    (adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool) :
    ∀ x ∈ (OracleComp.runWith (trackOracle ans O₁ O₂) adv true).support, x.snd = true := by
  induction adv using OracleComp.induction with
  | pure a =>
    intro x hx
    simp only [OracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
    exact hx ▸ rfl
  | query_bind q cont ih =>
    intro x hx
    rw [OracleComp.runWith_freeMBind, OracleComp.runWith_query, PMF.mem_support_bind_iff] at hx
    rcases hx with ⟨⟨a, s'⟩, hs', hx⟩
    rcases q with n | qry
    · simp only [trackOracle, PMF.mem_support_map_iff] at hs'
      rcases hs' with ⟨_, _, hpair⟩
      have hsEq : s' = true := congrArg Prod.snd hpair.symm
      subst hsEq
      exact ih a x hx
    · simp only [trackOracle, Bool.true_or, PMF.mem_support_pure_iff] at hs'
      have hsEq : s' = true := congrArg Prod.snd hs'
      subst hsEq
      exact ih a x hx

private theorem runWith_trackOracle_agree {G : Type*} (O₁ O₂ : TwinQuery G → Bool)
    (adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool) (b : Bool) :
    OracleComp.runWith (trackOracle O₁ O₁ O₂) adv false (b, false) =
      OracleComp.runWith (trackOracle O₂ O₁ O₂) adv false (b, false) := by
  induction adv using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    rcases q with n | qry
    · simp only [OracleComp.runWith_freeMBind, OracleComp.runWith_query, trackOracle,
        PMF.bind_map, PMF.bind_apply]
      exact tsum_congr fun c => congrArg _ (ih c)
    · simp only [OracleComp.runWith_freeMBind, OracleComp.runWith_query, trackOracle,
        PMF.pure_bind, Bool.false_or]
      by_cases hq : O₁ qry = O₂ qry
      · simp only [hq, bne_self_eq_false]
        exact ih (O₂ qry)
      · have hne : (O₁ qry != O₂ qry) = true := bne_iff_ne.mpr hq
        rw [hne]
        have hz1 : OracleComp.runWith (trackOracle O₁ O₁ O₂) (cont (O₁ qry)) true (b, false) =
            0 := (PMF.apply_eq_zero_iff _ _).mpr fun hmem =>
          Bool.false_ne_true (runWith_trackOracle_absorb O₁ O₁ O₂ (cont (O₁ qry)) _ hmem)
        have hz2 : OracleComp.runWith (trackOracle O₂ O₁ O₂) (cont (O₂ qry)) true (b, false) =
            0 := (PMF.apply_eq_zero_iff _ _).mpr fun hmem =>
          Bool.false_ne_true (runWith_trackOracle_absorb O₂ O₁ O₂ (cont (O₂ qry)) _ hmem)
        rw [hz1, hz2]

private theorem trackOracle_flip {G : Type*} (ans O₁ O₂ : TwinQuery G → Bool) :
    trackOracle ans O₁ O₂ = trackOracle ans O₂ O₁ := by
  funext q bad
  cases q with
  | inl n => rfl
  | inr qry => simp [trackOracle, bne_comm]

private theorem runWith_trackOracle_bad_eq {G : Type*} (O₁ O₂ : TwinQuery G → Bool)
    (adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool) :
    ((OracleComp.runWith (trackOracle O₁ O₁ O₂) adv false).map Prod.snd) true =
      ((OracleComp.runWith (trackOracle O₂ O₂ O₁) adv false).map Prod.snd) true := by
  let p₁ := (OracleComp.runWith (trackOracle O₁ O₁ O₂) adv false).map Prod.snd
  let p₂ := (OracleComp.runWith (trackOracle O₂ O₂ O₁) adv false).map Prod.snd
  have hfalse : p₁ false = p₂ false := by
    simp only [p₁, p₂, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
    have hagree := runWith_trackOracle_agree O₁ O₂ adv
    rw [trackOracle_flip O₂ O₁ O₂] at hagree
    simp [hagree true, hagree false]
  have hsum : p₁ false + p₁ true = p₁ false + p₂ true := by
    rw [add_comm, Cslib.Probability.PMF.apply_true_add_apply_false p₁, hfalse, add_comm,
      Cslib.Probability.PMF.apply_true_add_apply_false p₂]
  exact (ENNReal.add_right_inj (PMF.apply_ne_top p₁ false)).mp hsum

private theorem evalOracle_le_add_bad {G : Type*} (O₁ O₂ : TwinQuery G → Bool)
    (adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool) (b : Bool) :
    evalOracle O₁ adv b ≤
      evalOracle O₂ adv b +
        ((OracleComp.runWith (trackOracle O₁ O₁ O₂) adv false).map Prod.snd) true := by
  have h1 : evalOracle O₁ adv b =
      OracleComp.runWith (trackOracle O₁ O₁ O₂) adv false (b, false) +
        OracleComp.runWith (trackOracle O₁ O₁ O₂) adv false (b, true) := by
    rw [← runWith_trackOracle_fst O₁ O₁ O₂ adv false, PMF.map_apply, tsum_fintype,
      Fintype.sum_prod_type]
    cases b <;> simp [add_comm]
  have h2 : OracleComp.runWith (trackOracle O₂ O₁ O₂) adv false (b, false) ≤
      evalOracle O₂ adv b := by
    rw [← runWith_trackOracle_fst O₂ O₁ O₂ adv false, PMF.map_apply, tsum_fintype,
      Fintype.sum_prod_type]
    cases b <;> simp
  have h3 : OracleComp.runWith (trackOracle O₁ O₁ O₂) adv false (b, true) ≤
      ((OracleComp.runWith (trackOracle O₁ O₁ O₂) adv false).map Prod.snd) true := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    cases b <;> simp
  rw [h1, runWith_trackOracle_agree O₁ O₂ adv b]
  exact add_le_add h2 h3

private theorem bind_evalOracle_le_add_bad {α G : Type*} (μ : PMF α)
    (O₁ O₂ : α → TwinQuery G → Bool)
    (adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool) :
    (μ.bind fun r => evalOracle (O₁ r) adv) true ≤
      (μ.bind fun r => evalOracle (O₂ r) adv) true +
        (μ.bind fun r => (OracleComp.runWith (trackOracle (O₁ r) (O₁ r) (O₂ r)) adv false).map
          Prod.snd) true := by
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  simp_rw [← mul_add]
  exact tsum_le_tsum fun r =>
    mul_le_mul_of_nonneg_left (evalOracle_le_add_bad (O₁ r) (O₂ r) adv true) zero_le

private theorem filter_disagree_prob_le {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q) {g : G}
    (hg : g ≠ 0) (x₁ x₂ : ZMod q) (qry : TwinQuery G) :
    ((PMF.uniformOfFintype (ZMod q)).map fun r =>
      realTwinDHOracle q g (x₁ • g) (x₂ • g) qry !=
        trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) true ≤ (1 : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  rw [uniform_map_bool_apply_true]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have hswap : (Finset.univ.filter fun r : ZMod q =>
      (realTwinDHOracle q g (x₁ • g) (x₂ • g) qry !=
        trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) = true) =
      Finset.univ.filter fun r : ZMod q =>
        trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry ≠
          realTwinDHOracle q g (x₁ • g) (x₂ • g) qry := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases realTwinDHOracle q g (x₁ • g) (x₂ • g) qry <;>
      cases trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry <;> simp
  rw [hswap]
  simpa only [Nat.cast_one] using
    (Nat.cast_le (α := ℝ≥0∞)).mpr (card_filter_disagree_le_one hcard hg x₁ x₂ qry)

private theorem runWith_trackOracle_query_bad_le {G : Type*} (O₁ O₂ : TwinQuery G → Bool)
    (qry : TwinQuery G) (cont : Bool → ProbOracleComp (fun _ : TwinQuery G => Bool) Bool) :
    ((OracleComp.runWith (trackOracle O₁ O₁ O₂) (OracleComp.query (Sum.inr qry) >>= cont)
        false).map Prod.snd) true ≤
      (if O₁ qry != O₂ qry then (1 : ℝ≥0∞) else 0) +
        ((OracleComp.runWith (trackOracle O₁ O₁ O₂) (cont (O₁ qry)) false).map
          Prod.snd) true := by
  rw [← PFunctor.FreeM.bind_eq_bind, OracleComp.runWith_freeMBind, OracleComp.runWith_query]
  simp only [trackOracle, PMF.pure_bind, Bool.false_or]
  by_cases hne : (O₁ qry != O₂ qry) = true
  · simp only [hne, ↓reduceIte]
    exact le_trans (PMF.coe_le_one _ _) le_self_add
  · simp only [Bool.eq_false_iff.mpr hne]
    exact le_add_self

private theorem bind_bad_runWith_le {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q) {g : G}
    (hg : g ≠ 0) (x₁ x₂ : ZMod q) {Q : ℕ}
    {adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool}
    (hq : adv.IsQueryBounded Q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (OracleComp.runWith (trackOracle (realTwinDHOracle q g (x₁ • g) (x₂ • g))
        (realTwinDHOracle q g (x₁ • g) (x₂ • g))
        (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)) adv false).map
          Prod.snd) true ≤
      (Q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  let realO := realTwinDHOracle q g (x₁ • g) (x₂ • g)
  let trapO : ZMod q → TwinQuery G → Bool := fun r qry =>
    trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry
  change ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (OracleComp.runWith (trackOracle realO realO (trapO r)) adv false).map Prod.snd) true ≤ _
  induction hq with
  | pure a Q =>
    simp [OracleComp.runWith_pure]
  | liftBind q' cont Q hcont ih =>
    rcases q' with n | qry
    · simp only [Sum.elim_inl, Nat.add_zero] at ih ⊢
      have hin (r : ZMod q) :
          ((OracleComp.runWith (trackOracle realO realO (trapO r))
              (OracleComp.query (Sum.inl n) >>= cont) false).map Prod.snd) true =
            ((ProbComp.unifOracle n).bind fun c =>
              (OracleComp.runWith (trackOracle realO realO (trapO r))
                (cont c) false).map Prod.snd) true := by
        rw [← PFunctor.FreeM.bind_eq_bind, OracleComp.runWith_freeMBind, OracleComp.runWith_query]
        simp only [trackOracle, PMF.bind_map, PMF.map_bind, Function.comp_def]
      rw [PMF.bind_apply]
      simp_rw [hin]
      rw [← PMF.bind_apply, PMF.bind_comm, PMF.bind_apply]
      calc ∑' c, ProbComp.unifOracle n c * _
          ≤ ∑' c, ProbComp.unifOracle n c * ((Q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) :=
            tsum_le_tsum fun c => mul_le_mul_of_nonneg_left (ih c) zero_le
        _ = (Q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.tsum_mul_right, (ProbComp.unifOracle n).tsum_coe, one_mul]
    · simp only [Sum.elim_inr] at ih ⊢
      rw [PMF.bind_apply]
      calc ∑' r, PMF.uniformOfFintype (ZMod q) r * _
          ≤ ∑' r, PMF.uniformOfFintype (ZMod q) r *
              ((if realO qry != trapO r qry then (1 : ℝ≥0∞) else 0) +
                ((OracleComp.runWith (trackOracle realO realO (trapO r))
                  (cont (realO qry)) false).map Prod.snd) true) :=
            tsum_le_tsum fun r => mul_le_mul_of_nonneg_left
              (runWith_trackOracle_query_bad_le realO (trapO r) qry cont) zero_le
        _ = ((PMF.uniformOfFintype (ZMod q)).map fun r => realO qry != trapO r qry) true +
              ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
                (OracleComp.runWith (trackOracle realO realO (trapO r))
                  (cont (realO qry)) false).map Prod.snd) true := by
            simp only [mul_add, tsum_add, PMF.bind_apply, PMF.map_apply]
            congr 1
            refine tsum_congr fun r => ?_
            cases realO qry != trapO r qry <;> simp
        _ ≤ (1 : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ + (Q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ :=
            add_le_add (filter_disagree_prob_le hcard hg x₁ x₂ qry) (ih (realO qry))
        _ = ((Q + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
            rw [Nat.cast_add, Nat.cast_one, add_mul, add_comm]

variable {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- **Adaptive oracle-simulation distinguishing bound (randomized adversary)**: for any fixed
`(x₁, x₂)` and any randomized adaptive `Q`-query adversary
`adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool` with `adv.IsQueryBounded Q`,
the distinguishing advantage between `realTwinDHOracle` and
`trapdoorTestBool r (trapdoorShift x₁ x₂ r)` (with uniform `r : ZMod q`) is at most
`(Q : ℝ) / (q : ℝ)`. -/
theorem abs_adaptive_real_sub_trapdoor_le [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) (x₁ x₂ : ZMod q) {Q : ℕ}
    {adv : ProbOracleComp (fun _ : TwinQuery G => Bool) Bool} (hq : adv.IsQueryBounded Q) :
    (Game.advantage (evalOracle (realTwinDHOracle q g (x₁ • g) (x₂ • g)) adv)
      ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
        evalOracle (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry) adv) : ℝ) ≤
      (Q : ℝ) / (q : ℝ) := by
  let realO := realTwinDHOracle q g (x₁ • g) (x₂ • g)
  let trapO : ZMod q → TwinQuery G → Bool := fun r qry =>
    trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry
  let err : ℝ≥0∞ := (Q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹
  have herrTop : err ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top Q)
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero))
  have hbad := bind_bad_runWith_le hcard hg x₁ x₂ hq
  have h1 : evalOracle realO adv true ≤
      ((PMF.uniformOfFintype (ZMod q)).bind fun r => evalOracle (trapO r) adv) true + err := by
    rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod q)) (evalOracle realO adv)]
    exact (bind_evalOracle_le_add_bad _ (fun _ => realO) trapO adv).trans
      (add_le_add le_rfl hbad)
  have h2 : ((PMF.uniformOfFintype (ZMod q)).bind fun r => evalOracle (trapO r) adv) true ≤
      evalOracle realO adv true + err := by
    refine (bind_evalOracle_le_add_bad _ trapO (fun _ => realO) adv).trans ?_
    rw [PMF.bind_const]
    refine add_le_add le_rfl ((le_of_eq ?_).trans hbad)
    simp only [PMF.bind_apply]
    exact tsum_congr fun r => congrArg _ (runWith_trackOracle_bad_eq (trapO r) realO adv)
  have hadv := Game.advantage_le_of_apply_le herrTop h1 h2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← div_eq_mul_inv] at hadv

/-- **Adaptive oracle-simulation bound averaged over trapdoor key generation
(fixed `X₁ = x₁ • g`)**: for any fixed `x₁ : ZMod q` and any family of randomized adaptive `Q`-query
adversaries `adv : G → G → ProbOracleComp (fun _ : TwinQuery G => Bool) Bool` with
`∀ X₂, (adv (x₁ • g) X₂).IsQueryBounded Q`, comparing the real `isTwinDH` oracle on
`(x₁ • g, x₂ • g)` for uniform `x₂` against the trapdoor oracle on
`(x₁ • g, trapdoorSecond g (x₁ • g) r s)` for uniform `(r, s)` gives distinguishing advantage at
most `(Q : ℝ) / (q : ℝ)`. -/
theorem abs_adaptive_fullKey_sub_le [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) (x₁ : ZMod q) {Q : ℕ}
    (adv : G → G → ProbOracleComp (fun _ : TwinQuery G => Bool) Bool)
    (hq : ∀ X₂ : G, (adv (x₁ • g) X₂).IsQueryBounded Q) :
    (Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun x₂ =>
        evalOracle (realTwinDHOracle q g (x₁ • g) (x₂ • g)) (adv (x₁ • g) (x₂ • g)))
      ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)).bind fun s =>
          evalOracle (fun qry => trapdoorTestBool r s qry)
            (adv (x₁ • g) (trapdoorSecond g (x₁ • g) r s))) : ℝ) ≤
      (Q : ℝ) / (q : ℝ) := by
  have hreparam :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)).bind fun s =>
          evalOracle (fun qry => trapdoorTestBool r s qry)
            (adv (x₁ • g) (trapdoorSecond g (x₁ • g) r s))) =
      ((PMF.uniformOfFintype (ZMod q)).bind fun x₂ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          evalOracle (fun qry => trapdoorTestBool r (trapdoorShift x₁ x₂ r) qry)
            (adv (x₁ • g) (x₂ • g))) := by
    have hbind := congrArg (fun μ => μ.bind fun k : TrapdoorKey q G =>
      evalOracle (fun qry => trapdoorTestBool k.r k.s qry) (adv k.X₁ k.X₂))
      (eval_trapdoor_reparam g x₁)
    simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using hbind
  rw [hreparam]
  exact Game.advantage_bind_le (PMF.uniformOfFintype (ZMod q)) _ _ fun x₂ =>
    abs_adaptive_real_sub_trapdoor_le hcard hg x₁ x₂ (hq (x₂ • g))

end AdaptiveBounds

end Cslib.Crypto.TwinDH
