/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# 3-Party 1-Private Replicated Secret Sharing and 1-Round Multiplication over Commutative Rings

This module formalizes 3-party 1-private replicated secret sharing (RSS) and 1-round honest-majority
3-party multiplication over an arbitrary finite commutative ring `R` (`[CommRing R] [Fintype R]
[DecidableEq R]`), including composite rings such as `ZMod (2^k)` where Shamir polynomial
interpolation fails due to zero-divisors:

1. **3-Party Replicated Secret Sharing (`RSS3Share`, `reconstruct`, `partyHold`):**
   - A 3-additive sharing `x : Fin 3 → R` with reconstructed secret
     `reconstruct x = x 0 + x 1 + x 2`.
   - Each party `i : Fin 3` holds the cyclic pair `partyHold x i = (x i, x (i + 1))`.
   - **Linearity and 2-of-3 reconstruction (`reconstruct_add`, `reconstruct_smul`,
     `reconstruct_addConst`, `reconstructTwo_partyHold`, `reconstruct_of_two_parties`):** linear
     operations on shares reconstruct linearly, and any two distinct parties `i ≠ j` jointly hold
     all three additive components and uniquely determine `x` and `reconstruct x`.
   - **Exact 1-privacy (`rss3ShareDist`, `eval_partyHold_rss3ShareDist`):** sampling `x₀, x₁ ← $ᵗ R`
     and setting `x₂ = s - x₀ - x₁` produces a sharing of `s` whose marginal distribution
     `partyHold x i` for every single party `i : Fin 3` is exact `PMF.uniformOfFintype (R × R)`,
     independent of `s`.
2. **Correlated Zero-Sharing (`zeroShare3Dist`, `sum_zeroShare3`, `eval_pair_zeroShare3Dist`,
   `eval_zeroShare3Dist_eq_bind_fromTwo`):**
   - Sampling `α₀, α₁ ← $ᵗ R` and setting `α₂ = -(α₀ + α₁)` yields a zero-sum triple
     `α 0 + α 1 + α 2 = 0` in which every cyclic pair `(α i, α (i + 1))` is exact uniform on
     `R × R`: conditioned on party `i`'s own mask `α i`, the adjacent mask `α (i + 1)` remains
     independently uniform on `R`, with `α (i + 2) = -(α i + α (i + 1))`.
3. **1-Round 3PC Replicated Multiplication (`rss3MulLocal`, `rss3MulProtocol`,
   `perfectSemiHonestPrivateLeWithSetup_rss3Mul`):**
   - Each party `i` locally computes
     `rss3MulLocal x y α i = x i * y i + x i * y (i + 1) + x (i + 1) * y i + α i` using only
     `partyHold x i`, `partyHold y i`, and `α i`.
   - **Master algebraic identity (`reconstruct_rss3MulLocal`):** whenever `α 0 + α 1 + α 2 = 0`,
     `rss3MulLocal x y α 0 + rss3MulLocal x y α 1 + rss3MulLocal x y α 2 =
     reconstruct x * reconstruct y` over any `CommRing R`.
   - **1-round resharing protocol (`rss3MulSchedule`, `rss3MulProtocol`):** in a single synchronous
     round of three point-to-point messages (`1 → 0`, `2 → 1`, `0 → 2`), party `i` sends `z i` to
     party `i + 2`, so every party `i` outputs `partyHold z i = (z i, z (i + 1))` forming a valid
     `RSS3Share` of `reconstruct x * reconstruct y` (`output_rss3MulProtocol`).
   - **Exact 1-party semi-honest privacy (`eval_rss3MulCondView_eq_sim`,
     `perfectSemiHonestPrivateLeWithSetup_rss3Mul`):** conditioned on party `i`'s input shares and
     own zero-share `α i`, the incoming message `z (i + 1)` is exact uniform on `R`; averaging
     over the zero-sharing setup `rss3ZeroSetup R`, the joint view-and-output distribution for any
     coalition `I` with `I.card ≤ 1` matches `rss3MulSetupSim R I` identically.

Motivated by the 3-party 1-private replicated secret-sharing multiplication protocol of Araki,
Furukawa, Lindell, Nof, and Ohara (CCS 2016).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Replicated3PC.RSS3Share`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.partyHold`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.addConst`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstructTwo`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.mkRSS3Share`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3ShareDist`: 3-party replicated secret sharing,
  reconstruction, constant addition, and uniform sharing sampler.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.mkZeroShare3`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.zeroShareFromTwo`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.zeroShare3Dist`: correlated 3-party zero-sharing.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulLocalOfHold`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulLocal`: local cross-product multiplication
  step.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.RSS3MulPartyInput`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.RSS3MulHold`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulSchedule`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulProtocol`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3ZeroSetup`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulFunctionality`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulSetupSim`: 1-round synchronous 3PC
  multiplication protocol over `CslibFrontier.Crypto.Protocols.MPC.Basic` and its 1-private
  simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_add`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_smul`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_addConst`: linear and affine share
  homomorphisms.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstructTwo_partyHold`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_of_two_parties`: 2-of-3 reconstruction and
  uniqueness.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_rss3ShareDist`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.eval_partyHold_rss3ShareDist`: correctness and exact
  1-privacy of `rss3ShareDist`.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.sum_zeroShare3`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.eval_pair_zeroShare3Dist`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.eval_zeroShare3Dist_eq_bind_fromTwo`: zero-sum
  invariant and cyclic pair uniformity of `zeroShare3Dist`.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_rss3MulLocal`: master ring multiplication
  identity.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.output_rss3MulProtocol`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.eval_rss3MulCondView_eq_sim`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.perfectSemiHonestPrivateLeWithSetup_rss3Mul`: output
  correctness, conditional incoming-message uniformity, and exact 1-private semi-honest security
  of `rss3MulProtocol`.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622) and Section 7.5.1.2 (Definition 7.5.1,
  pp. 696–697).
* [G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for Perfectly Secure Multiparty
  Computation*][AsharovLindell2017], Section 2.1 (Definition 2.1).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Replicated3PC

open Cslib.Probability Cslib.ProbComp Cslib.Crypto.Protocols.MPC

/-! ### 1. 3-party Replicated Secret Sharing (`RSS3Share`) -/

/-- A 3-party replicated secret sharing over `R`, represented by its three additive components
`(x 0, x 1, x 2) : Fin 3 → R`. Party `i : Fin 3` holds `partyHold x i = (x i, x (i + 1))`. -/
abbrev RSS3Share (R : Type*) := Fin 3 → R

/-- Reconstruct the shared secret `x 0 + x 1 + x 2` from a 3-party replicated sharing `x`. -/
@[expose] def reconstruct {R : Type*} [AddCommMonoid R] (x : RSS3Share R) : R :=
  x 0 + x 1 + x 2

/-- The pair of additive components `(x i, x (i + 1))` held by party `i : Fin 3` (with cyclic
addition `0 + 1 = 1`, `1 + 1 = 2`, `2 + 1 = 0` in `Fin 3`). -/
@[expose] def partyHold {R : Type*} (x : RSS3Share R) (i : Fin 3) : R × R :=
  (x i, x (i + 1))

theorem reconstruct_eq_sum {R : Type*} [AddCommMonoid R] (x : RSS3Share R) :
    reconstruct x = ∑ i : Fin 3, x i := by
  simp only [reconstruct, Fin.sum_univ_three, add_assoc]

@[simp] theorem reconstruct_zero {R : Type*} [AddCommMonoid R] :
    reconstruct (0 : RSS3Share R) = 0 := by
  simp [reconstruct]

@[simp] theorem reconstruct_add {R : Type*} [AddCommMonoid R] (x y : RSS3Share R) :
    reconstruct (x + y) = reconstruct x + reconstruct y := by
  simp only [reconstruct, Pi.add_apply]
  abel

@[simp] theorem reconstruct_neg {R : Type*} [AddCommGroup R] (x : RSS3Share R) :
    reconstruct (-x) = -reconstruct x := by
  simp only [reconstruct, Pi.neg_apply]
  abel

@[simp] theorem reconstruct_sub {R : Type*} [AddCommGroup R] (x y : RSS3Share R) :
    reconstruct (x - y) = reconstruct x - reconstruct y := by
  simp only [reconstruct, Pi.sub_apply]
  abel

@[simp] theorem reconstruct_smul {R : Type*} [Semiring R] (c : R) (x : RSS3Share R) :
    reconstruct (c • x) = c * reconstruct x := by
  simp only [reconstruct, Pi.smul_apply, smul_eq_mul, mul_add]

/-- Add a public constant `c : R` to a 3-party replicated sharing by updating component `0` (held by
parties `0` and `2`). -/
@[expose] def addConst {R : Type*} [AddCommMonoid R] (x : RSS3Share R) (c : R) : RSS3Share R :=
  ![x 0 + c, x 1, x 2]

@[simp] theorem reconstruct_addConst {R : Type*} [AddCommMonoid R] (x : RSS3Share R) (c : R) :
    reconstruct (addConst x c) = reconstruct x + c := by
  simp only [reconstruct, addConst, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change (x 0 + c) + x 1 + x 2 = x 0 + x 1 + x 2 + c
  abel

@[simp] theorem partyHold_add {R : Type*} [AddCommMonoid R] (x y : RSS3Share R) (i : Fin 3) :
    partyHold (x + y) i = (partyHold x i + partyHold y i) := rfl

@[simp] theorem partyHold_smul {R : Type*} [Semiring R] (c : R) (x : RSS3Share R) (i : Fin 3) :
    partyHold (c • x) i = c • partyHold x i := rfl

/-- Explicit reconstruction of the shared secret from the held pairs `hi = partyHold x i` and
`hj = partyHold x j` of any two distinct parties `i ≠ j`. -/
@[expose] def reconstructTwo {R : Type*} [AddCommMonoid R]
    (i j : Fin 3) (hi hj : R × R) : R :=
  if j = i + 1 then hi.fst + hj.fst + hj.snd else hj.fst + hi.fst + hi.snd

/-- Any two distinct parties `i ≠ j` reconstruct `reconstruct x` via `reconstructTwo`. -/
theorem reconstructTwo_partyHold {R : Type*} [AddCommMonoid R] (x : RSS3Share R)
    {i j : Fin 3} (hij : i ≠ j) :
    reconstructTwo i j (partyHold x i) (partyHold x j) = reconstruct x := by
  fin_cases i <;> fin_cases j <;>
    simp_all [reconstructTwo, partyHold, reconstruct] <;> abel

/-- Any two distinct parties `i ≠ j` uniquely determine the full sharing `x`. -/
theorem eq_of_partyHold_eq_of_ne {R : Type*} {x y : RSS3Share R} {i j : Fin 3} (hij : i ≠ j)
    (hi : partyHold x i = partyHold y i) (hj : partyHold x j = partyHold y j) :
    x = y := by
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [partyHold]

/-- Any two distinct parties `i ≠ j` uniquely determine the reconstructed secret. -/
theorem reconstruct_of_two_parties {R : Type*} [AddCommMonoid R] {x y : RSS3Share R}
    {i j : Fin 3} (hij : i ≠ j)
    (hi : partyHold x i = partyHold y i) (hj : partyHold x j = partyHold y j) :
    reconstruct x = reconstruct y :=
  congrArg reconstruct (eq_of_partyHold_eq_of_ne hij hi hj)

/-- Construct a 3-party replicated sharing of `s` from two random components `x₀, x₁ : R` by
setting `x₂ = s - x₀ - x₁`. -/
@[expose] def mkRSS3Share {R : Type*} [Sub R] (s x₀ x₁ : R) : RSS3Share R :=
  ![x₀, x₁, s - x₀ - x₁]

@[simp] theorem reconstruct_mkRSS3Share {R : Type*} [CommRing R] (s x₀ x₁ : R) :
    reconstruct (mkRSS3Share s x₀ x₁) = s := by
  simp only [reconstruct, mkRSS3Share]
  change x₀ + x₁ + (s - x₀ - x₁) = s
  ring

/-- Uniform 3-party replicated sharing distribution for secret `s : R`: samples `x₀, x₁ ← $ᵗ R`
and sets `x₂ = s - x₀ - x₁`. -/
@[expose] noncomputable def rss3ShareDist {R : Type} [CommRing R] [Fintype R]
    (s : R) : ProbComp (RSS3Share R) := do
  let x₀ ← ProbComp.uniform R
  let x₁ ← ProbComp.uniform R
  return mkRSS3Share s x₀ x₁

private theorem eval_rss3ShareDist_eq_map {R : Type} [CommRing R] [Fintype R] (s : R) :
    ProbComp.eval (rss3ShareDist s) =
      (PMF.uniformOfFintype (R × R)).map (fun p => mkRSS3Share s p.fst p.snd) := by
  simp only [rss3ShareDist, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]

/-- Every sharing in the support of `rss3ShareDist s` reconstructs to `s`. -/
theorem reconstruct_rss3ShareDist {R : Type} [CommRing R] [Fintype R] (s : R)
    {x : RSS3Share R} (hx : x ∈ (ProbComp.eval (rss3ShareDist s)).support) :
    reconstruct x = s := by
  rw [eval_rss3ShareDist_eq_map, PMF.mem_support_map_iff] at hx
  obtain ⟨p, _, rfl⟩ := hx
  exact reconstruct_mkRSS3Share s p.fst p.snd

private def rss3Equiv1 {R : Type*} [CommRing R] (s : R) : (R × R) ≃ (R × R) where
  toFun p := (p.snd, s - p.fst - p.snd)
  invFun q := (s - q.fst - q.snd, q.fst)
  left_inv p := by ext <;> ring
  right_inv q := by ext <;> ring

private def rss3Equiv2 {R : Type*} [CommRing R] (s : R) : (R × R) ≃ (R × R) where
  toFun p := (s - p.fst - p.snd, p.fst)
  invFun q := (q.snd, s - q.fst - q.snd)
  left_inv p := by ext <;> ring
  right_inv q := by ext <;> ring

/-- **Exact 1-privacy of `RSS3Share`:** for every secret `s : R` and every single party
`i : Fin 3`, the marginal distribution of party `i`'s held pair `partyHold x i` under
`rss3ShareDist s` is exact `PMF.uniformOfFintype (R × R)`, independent of `s`. -/
theorem eval_partyHold_rss3ShareDist {R : Type} [CommRing R] [Fintype R]
    (s : R) (i : Fin 3) :
    (ProbComp.eval (rss3ShareDist s)).map (fun x => partyHold x i) =
      PMF.uniformOfFintype (R × R) := by
  rw [eval_rss3ShareDist_eq_map, PMF.map_comp]
  fin_cases i
  · exact PMF.map_id _
  · exact PMF.uniformOfFintype_map_equiv (rss3Equiv1 s)
  · exact PMF.uniformOfFintype_map_equiv (rss3Equiv2 s)

/-! ### 2. Correlated 3-party zero-sharing (`zeroShare3Dist`) -/

/-- Construct a 3-party zero-sum triple `(α₀, α₁, -(α₀ + α₁)) : Fin 3 → R`. -/
@[expose] def mkZeroShare3 {R : Type*} [AddGroup R] (α₀ α₁ : R) : Fin 3 → R :=
  ![α₀, α₁, -(α₀ + α₁)]

@[simp] theorem sum_mkZeroShare3 {R : Type*} [AddCommGroup R] (α₀ α₁ : R) :
    mkZeroShare3 α₀ α₁ 0 + mkZeroShare3 α₀ α₁ 1 + mkZeroShare3 α₀ α₁ 2 = 0 := by
  simp only [mkZeroShare3]
  change α₀ + α₁ + -(α₀ + α₁) = 0
  abel

/-- Construct a zero-sum triple `α : Fin 3 → R` from party `i`'s mask `αi` and party `(i + 1)`'s
mask `αnext`, setting `α (i + 2) = -(αi + αnext)`. -/
@[expose] def zeroShareFromTwo {R : Type*} [AddCommGroup R]
    (i : Fin 3) (αi αnext : R) : Fin 3 → R :=
  fun j =>
    if j = i then αi
    else if j = i + 1 then αnext
    else -(αi + αnext)

@[simp] theorem zeroShareFromTwo_apply_self {R : Type*} [AddCommGroup R]
    (i : Fin 3) (αi αnext : R) :
    zeroShareFromTwo i αi αnext i = αi := by
  simp [zeroShareFromTwo]

@[simp] theorem zeroShareFromTwo_apply_succ {R : Type*} [AddCommGroup R]
    (i : Fin 3) (αi αnext : R) :
    zeroShareFromTwo i αi αnext (i + 1) = αnext := by
  fin_cases i <;> rfl

@[simp] theorem zeroShareFromTwo_apply_succ_succ {R : Type*} [AddCommGroup R]
    (i : Fin 3) (αi αnext : R) :
    zeroShareFromTwo i αi αnext (i + 2) = -(αi + αnext) := by
  fin_cases i <;> rfl

@[simp] theorem sum_zeroShareFromTwo {R : Type*} [AddCommGroup R]
    (i : Fin 3) (αi αnext : R) :
    zeroShareFromTwo i αi αnext 0 + zeroShareFromTwo i αi αnext 1 +
      zeroShareFromTwo i αi αnext 2 = 0 := by
  fin_cases i
  · change αi + αnext + -(αi + αnext) = 0
    exact add_neg_cancel (αi + αnext)
  · change -(αi + αnext) + αi + αnext = 0
    rw [add_assoc, neg_add_cancel]
  · change αnext + -(αi + αnext) + αi = 0
    rw [add_comm _ αi, ← add_assoc, add_neg_cancel]

/-- Correlated zero-sharing distribution over `R`: samples `α₀, α₁ ← $ᵗ R` and sets
`α₂ = -(α₀ + α₁)`. -/
@[expose] noncomputable def zeroShare3Dist (R : Type) [CommRing R] [Fintype R] :
    ProbComp (Fin 3 → R) := do
  let α₀ ← ProbComp.uniform R
  let α₁ ← ProbComp.uniform R
  return mkZeroShare3 α₀ α₁

private theorem zeroShare3Dist_eq_rss3ShareDist_zero (R : Type) [CommRing R] [Fintype R] :
    zeroShare3Dist R = rss3ShareDist (0 : R) := by
  have hmk : (mkZeroShare3 : R → R → Fin 3 → R) = mkRSS3Share (0 : R) := by
    funext α₀ α₁
    ext j
    fin_cases j <;> simp [mkZeroShare3, mkRSS3Share]
    ring
  simp only [zeroShare3Dist, rss3ShareDist, hmk]

/-- Every triple in the support of `zeroShare3Dist R` sums to `0`. -/
theorem sum_zeroShare3 {R : Type} [CommRing R] [Fintype R]
    {α : Fin 3 → R} (hα : α ∈ (ProbComp.eval (zeroShare3Dist R)).support) :
    α 0 + α 1 + α 2 = 0 := by
  rw [zeroShare3Dist_eq_rss3ShareDist_zero] at hα
  exact reconstruct_rss3ShareDist (0 : R) hα

/-- For every party `i : Fin 3`, the cyclic pair `(α i, α (i + 1))` under `zeroShare3Dist R` is
exact uniform `PMF.uniformOfFintype (R × R)`. In particular, given party `i`'s own mask `α i`,
party `(i + 1)`'s mask `α (i + 1)` is independently uniform on `R`. -/
theorem eval_pair_zeroShare3Dist {R : Type} [CommRing R] [Fintype R] (i : Fin 3) :
    (ProbComp.eval (zeroShare3Dist R)).map (fun α => (α i, α (i + 1))) =
      PMF.uniformOfFintype (R × R) := by
  rw [zeroShare3Dist_eq_rss3ShareDist_zero]
  exact eval_partyHold_rss3ShareDist (0 : R) i

/-- From the viewpoint of any single party `i : Fin 3`, sampling `α ← zeroShare3Dist R` is
identically distributed to sampling party `i`'s own mask `αi ← $ᵗ R`, independently sampling
party `(i + 1)`'s mask `αnext ← $ᵗ R`, and setting `α (i + 2) = -(αi + αnext)`. -/
theorem eval_zeroShare3Dist_eq_bind_fromTwo {R : Type} [CommRing R] [Fintype R] (i : Fin 3) :
    ProbComp.eval (zeroShare3Dist R) =
      (PMF.uniformOfFintype R).bind fun αi =>
        (PMF.uniformOfFintype R).map fun αnext =>
          zeroShareFromTwo i αi αnext := by
  rw [zeroShare3Dist_eq_rss3ShareDist_zero, eval_rss3ShareDist_eq_map,
    PMF.uniformOfFintype_bind_map]
  let e : (R × R) ≃ (R × R) := match i with
    | 0 => Equiv.refl (R × R)
    | 1 => rss3Equiv1 (0 : R)
    | 2 => rss3Equiv2 (0 : R)
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  fin_cases i <;>
    (ext j; fin_cases j <;>
      simp [e, rss3Equiv1, rss3Equiv2, zeroShareFromTwo, mkRSS3Share])
  ring

/-! ### 3. 1-round 3PC Replicated Multiplication (`rss3MulLocal`, `rss3MulProtocol`) -/

/-- Local cross-product computation for party `i` from its held input pairs `(xi, yi)` and its
zero-share `αi`: `xi.fst * yi.fst + xi.fst * yi.snd + xi.snd * yi.fst + αi`. -/
@[expose] def rss3MulLocalOfHold {R : Type*} [Ring R] (xi yi : R × R) (αi : R) : R :=
  xi.fst * yi.fst + xi.fst * yi.snd + xi.snd * yi.fst + αi

/-- Local cross-product share `x i * y i + x i * y (i + 1) + x (i + 1) * y i + α i` computed
by party `i : Fin 3`. -/
@[expose] def rss3MulLocal {R : Type*} [Ring R] (x y α : Fin 3 → R) (i : Fin 3) : R :=
  rss3MulLocalOfHold (partyHold x i) (partyHold y i) (α i)

/-- **Master algebraic identity for 3-party replicated multiplication:** over any commutative ring
`R` (including composite rings such as `ZMod (2^k)`), whenever `α 0 + α 1 + α 2 = 0`, the three
local cross-product terms sum to `reconstruct x * reconstruct y`. -/
theorem reconstruct_rss3MulLocal {R : Type*} [CommRing R] {x y α : Fin 3 → R}
    (hα : α 0 + α 1 + α 2 = 0) :
    reconstruct (rss3MulLocal x y α) = reconstruct x * reconstruct y := by
  have halg :
      rss3MulLocal x y α 0 + rss3MulLocal x y α 1 + rss3MulLocal x y α 2 =
        (x 0 + x 1 + x 2) * (y 0 + y 1 + y 2) + (α 0 + α 1 + α 2) := by
    simp only [rss3MulLocal, rss3MulLocalOfHold, partyHold]
    change (x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + α 0) +
        (x 1 * y 1 + x 1 * y 2 + x 2 * y 1 + α 1) +
        (x 2 * y 2 + x 2 * y 0 + x 0 * y 2 + α 2) =
      (x 0 + x 1 + x 2) * (y 0 + y 1 + y 2) + (α 0 + α 1 + α 2)
    ring
  rw [reconstruct, halg, hα, add_zero, reconstruct, reconstruct]

/-- Local input of party `i` in `rss3MulProtocol`: its held shares `xHold = partyHold x i`,
`yHold = partyHold y i`, and its zero-sharing mask `alpha = α i`. -/
structure RSS3MulPartyInput (R : Type) where
  /-- Party `i`'s replicated share pair `(x i, x (i + 1))` of the first factor. -/
  xHold : R × R
  /-- Party `i`'s replicated share pair `(y i, y (i + 1))` of the second factor. -/
  yHold : R × R
  /-- Party `i`'s zero-sharing component `α i`. -/
  alpha : R
  deriving DecidableEq

/-- 1-round synchronous 3-party resharing schedule over `noOracleSpec`: party `1` sends `z 1` to
party `0`, party `2` sends `z 2` to party `1`, and party `0` sends `z 0` to party `2`. -/
@[expose, reducible] def rss3MulSchedule (R : Type) : Schedule 3 noOracleSpec :=
  [.message 1 0 R, .message 2 1 R, .message 0 2 R]

/-- Local step-by-step computation for `rss3MulProtocol`: each party `s` sends its local
cross-product `z s = rss3MulLocalOfHold inp.xHold inp.yHold inp.alpha` to party `s + 2`, and each
party `i` outputs `(z i, z (i + 1))`. -/
@[expose] def rss3MulSteps (R : Type) [Ring R] :
    Steps (fun _ : Fin 3 => RSS3MulPartyInput R × Unit) (fun _ : Fin 3 => R × R)
      (rss3MulSchedule R) :=
  .message (sender := 1) (receiver := 0)
    (fun (inp, _) => rss3MulLocalOfHold inp.xHold inp.yHold inp.alpha)
    (.message (sender := 2) (receiver := 1)
      (fun ((inp, _), _) => rss3MulLocalOfHold inp.xHold inp.yHold inp.alpha)
      (.message (sender := 0) (receiver := 2)
        (fun (((inp, _), _), _) => rss3MulLocalOfHold inp.xHold inp.yHold inp.alpha)
        (.done fun i ((((inp, _), msg0), msg1), msg2) =>
          let zi := rss3MulLocalOfHold inp.xHold inp.yHold inp.alpha
          let zNext := match i with
            | 0 => msg0 rfl
            | 1 => msg1 rfl
            | 2 => msg2 rfl
          (zi, zNext))))

/-- 1-round synchronous 3-party replicated multiplication protocol over `R` in `MPC.Basic`. -/
@[expose] noncomputable def rss3MulProtocol (R : Type) [Ring R] :
    Protocol 3 noOracleSpec (rss3MulSchedule R)
      (fun _ => RSS3MulPartyInput R) (fun _ => Unit) (fun _ => R × R) where
  sampleCoins _ := pure ()
  steps := rss3MulSteps R

/-- Party `i`'s received transcript in `rss3MulProtocol` when party `i + 1` sends `zNext`. -/
@[expose] def rss3MulReceived {R : Type} (i : Fin 3) (zNext : R) :
    (rss3MulSchedule R).Received i :=
  (fun _ => zNext, (fun _ => zNext, (fun _ => zNext, ())))

/-- Party `i`'s complete `PartyView` in `rss3MulProtocol` from its local input `inp_i` and the
message `zNext` received from party `i + 1`. -/
@[expose] def rss3MulViewOf {R : Type} (i : Fin 3) (inp_i : RSS3MulPartyInput R) (zNext : R) :
    PartyView (fun _ => RSS3MulPartyInput R) (fun _ => Unit) (rss3MulSchedule R) i where
  input := inp_i
  coins := ()
  received := rss3MulReceived i zNext

private theorem eval_pi_pure_unit :
    ProbComp.eval (OracleComp.pi (fun _ : Fin 3 => (pure () : ProbComp Unit))) =
      PMF.pure (fun _ : Fin 3 => ()) := by
  simp only [OracleComp.pi, pure_bind]
  refine congrArg PMF.pure (funext fun i => ?_)
  fin_cases i <;> rfl

/-- Evaluating `rss3MulProtocol R` in `noOracleWorld` deterministically delivers `z (i + 1)` to
each party `i` and produces outputs `(z i, z (i + 1))`. -/
theorem evalWith_rss3MulProtocol (R : Type) [Ring R]
    (inp : Fin 3 → RSS3MulPartyInput R) :
    (rss3MulProtocol R).evalWith noOracleWorld inp =
      let z : Fin 3 → R := fun j =>
        rss3MulLocalOfHold (inp j).xHold (inp j).yHold (inp j).alpha
      PMF.pure
        (fun i => rss3MulViewOf i (inp i) (z (i + 1)),
         fun i => partyHold z i) := by
  rw [Protocol.evalWith_eq]
  simp only [rss3MulProtocol, eval_pi_pure_unit, PMF.pure_bind, rss3MulSteps,
    Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map, Protocol.outputOfView,
    Steps.outputAt]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · refine PartyView.ext rfl rfl ?_
    fin_cases i <;>
      (refine Prod.ext (Round.received_message_ext fun h => ?_)
        (Prod.ext (Round.received_message_ext fun h => ?_)
          (Prod.ext (Round.received_message_ext fun h => ?_) rfl)) <;>
        first | exact absurd h (by decide) | rfl)
  · fin_cases i <;> rfl

/-- **Output correctness of `rss3MulProtocol`:** on replicated shares `x, y : RSS3Share R` and any
zero-sum mask `α` (`α 0 + α 1 + α 2 = 0`), the unique supported execution outputs `partyHold z i`
for every party `i`, where `z = rss3MulLocal x y α` satisfies
`reconstruct z = reconstruct x * reconstruct y`. -/
theorem output_rss3MulProtocol {R : Type} [CommRing R] {x y α : Fin 3 → R}
    (hα : α 0 + α 1 + α 2 = 0)
    {res : ((i : Fin 3) → PartyView (fun _ => RSS3MulPartyInput R) (fun _ => Unit)
      (rss3MulSchedule R) i) × (Fin 3 → R × R)}
    (hres : res ∈ ((rss3MulProtocol R).evalWith noOracleWorld
      (fun i => ⟨partyHold x i, partyHold y i, α i⟩)).support) :
    res.snd = (fun i => partyHold (rss3MulLocal x y α) i) ∧
      reconstruct (rss3MulLocal x y α) = reconstruct x * reconstruct y := by
  rw [evalWith_rss3MulProtocol, PMF.mem_support_pure_iff] at hres
  subst hres
  exact ⟨rfl, reconstruct_rss3MulLocal hα⟩

/-! ### 4. Exact 1-corrupt-party semi-honest privacy and simulation -/

/-- Reconstruct a full `RSS3Share R` summing to `target` from party `i`'s two consecutive
components `zi` and `zNext`. -/
@[expose] def mkRSS3ShareFromTwo {R : Type*} [CommRing R]
    (i : Fin 3) (target zi zNext : R) : RSS3Share R :=
  fun j =>
    if j = i then zi
    else if j = i + 1 then zNext
    else target - zi - zNext

@[simp] theorem mkRSS3ShareFromTwo_apply_self {R : Type*} [CommRing R]
    (i : Fin 3) (target zi zNext : R) :
    mkRSS3ShareFromTwo i target zi zNext i = zi := by
  simp [mkRSS3ShareFromTwo]

@[simp] theorem mkRSS3ShareFromTwo_apply_succ {R : Type*} [CommRing R]
    (i : Fin 3) (target zi zNext : R) :
    mkRSS3ShareFromTwo i target zi zNext (i + 1) = zNext := by
  fin_cases i <;> simp [mkRSS3ShareFromTwo]

@[simp] theorem mkRSS3ShareFromTwo_apply_succ_succ {R : Type*} [CommRing R]
    (i : Fin 3) (target zi zNext : R) :
    mkRSS3ShareFromTwo i target zi zNext (i + 2) = target - zi - zNext := by
  fin_cases i <;> simp [mkRSS3ShareFromTwo]

@[simp] theorem reconstruct_mkRSS3ShareFromTwo {R : Type*} [CommRing R]
    (i : Fin 3) (target zi zNext : R) :
    reconstruct (mkRSS3ShareFromTwo i target zi zNext) = target := by
  fin_cases i <;> simp [reconstruct, mkRSS3ShareFromTwo]; ring

private theorem rss3MulLocal_eq_mkRSS3ShareFromTwo {R : Type*} [CommRing R]
    (x y : RSS3Share R) (i : Fin 3) (αi αnext : R) :
    rss3MulLocal x y (zeroShareFromTwo i αi αnext) =
      mkRSS3ShareFromTwo i (reconstruct x * reconstruct y)
        (rss3MulLocalOfHold (partyHold x i) (partyHold y i) αi)
        (rss3MulLocalOfHold (partyHold x (i + 1)) (partyHold y (i + 1)) αnext) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [rss3MulLocal, rss3MulLocalOfHold, partyHold, zeroShareFromTwo,
      mkRSS3ShareFromTwo, reconstruct]
  all_goals ring

/-- **Conditional incoming-message uniformity & simulation:** given party `i`'s held input shares
`(partyHold x i, partyHold y i)` and its own zero-share component `αi`, sampling party `(i + 1)`'s
mask `αnext ← $ᵗ R` (with `α (i + 2) = -(αi + αnext)`) produces the exact same joint distribution
on `(z (i + 1), z)` as sampling `zNext ← $ᵗ R` uniformly and setting
`z = mkRSS3ShareFromTwo i (reconstruct x * reconstruct y) zi zNext`. -/
theorem eval_rss3MulCondView_eq_sim {R : Type} [CommRing R] [Fintype R]
    (x y : RSS3Share R) (i : Fin 3) (αi : R) :
    ((PMF.uniformOfFintype R).map fun αnext =>
        let z := rss3MulLocal x y (zeroShareFromTwo i αi αnext)
        (z (i + 1), z)) =
      ((PMF.uniformOfFintype R).map fun zNext =>
        let zi := rss3MulLocalOfHold (partyHold x i) (partyHold y i) αi
        (zNext, mkRSS3ShareFromTwo i (reconstruct x * reconstruct y) zi zNext)) := by
  let c₁ := rss3MulLocalOfHold (partyHold x (i + 1)) (partyHold y (i + 1)) 0
  have hshift :
      ∀ αnext : R,
        rss3MulLocalOfHold (partyHold x (i + 1)) (partyHold y (i + 1)) αnext = c₁ + αnext := by
    intro αnext
    simp only [c₁, rss3MulLocalOfHold]
    ring
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_add_left c₁, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun αnext => ?_)
  dsimp only [Function.comp_def]
  rw [rss3MulLocal_eq_mkRSS3ShareFromTwo, mkRSS3ShareFromTwo_apply_succ, hshift]

/-- Trusted zero-sharing setup for `rss3MulProtocol`: given input sharings `(x, y)`, samples
`α ← zeroShare3Dist R` and deals `⟨partyHold x i, partyHold y i, α i⟩` to each party `i`. -/
@[expose] noncomputable def rss3ZeroSetup (R : Type) [CommRing R] [Fintype R]
    (xy : RSS3Share R × RSS3Share R) : ProbComp (Fin 3 → RSS3MulPartyInput R) := do
  let α ← zeroShare3Dist R
  return fun i => ⟨partyHold xy.fst i, partyHold xy.snd i, α i⟩

/-- A single party's functionality input for 3-party replicated multiplication: strictly that
party's own held share pairs `(x i, x (i + 1))` and `(y i, y (i + 1))`, excluding the third
component held only by the other two parties. -/
structure RSS3MulHold (R : Type) where
  /-- Party `i`'s held share pair `(x i, x (i + 1))`. -/
  xHold : R × R
  /-- Party `i`'s held share pair `(y i, y (i + 1))`. -/
  yHold : R × R

/-- Ideal 3-party replicated multiplication functionality: each party `i` submits only its own held
pairs `xy i : RSS3MulHold R`, the functionality reconstructs `xVal = ∑ i, (xy i).xHold.fst` and
`yVal = ∑ i, (xy i).yHold.fst`, samples a fresh uniform replicated sharing
`z ← rss3ShareDist (xVal * yVal)`, and outputs `partyHold z i` to each party `i`. -/
@[expose] noncomputable def rss3MulFunctionality (R : Type) [CommRing R] [Fintype R] :
    Functionality 3 (fun _ => RSS3MulHold R) (fun _ => R × R) :=
  fun xy => do
    let xVal := reconstruct (fun i => (xy i).xHold.fst)
    let yVal := reconstruct (fun i => (xy i).yHold.fst)
    let z ← rss3ShareDist (xVal * yVal)
    return fun i => partyHold z i

/-- 1-corrupt-party setup simulator for `rss3MulProtocol` (`I.card ≤ 1`): given only each corrupted
party `i`'s own held share pairs `xyI i : RSS3MulHold R` and its ideal output `(z i, z (i + 1))`,
deterministically recovers party `i`'s simulated zero-share
`α_sim = z i - rss3MulLocalOfHold (xyI i).xHold (xyI i).yHold 0` and constructs party `i`'s
`PartyView`. -/
@[expose] def rss3MulSetupSim (R : Type) [CommRing R] (I : Finset (Fin 3)) :
    SetupSimulator (rss3MulSchedule R)
      (fun _ => RSS3MulHold R)
      (fun _ => RSS3MulPartyInput R)
      (fun _ => Unit)
      (fun _ => R × R) I :=
  fun xyI outI =>
    pure fun i =>
      let h := xyI i
      let αSim := (outI i).fst - rss3MulLocalOfHold h.xHold h.yHold 0
      rss3MulViewOf i.val ⟨h.xHold, h.yHold, αSim⟩ (outI i).snd

private theorem eval_rss3ShareDist_eq_bind_fromTwo {R : Type} [CommRing R] [Fintype R]
    (target : R) (i : Fin 3) :
    ProbComp.eval (rss3ShareDist target) =
      (PMF.uniformOfFintype (R × R)).map fun p =>
        mkRSS3ShareFromTwo i target p.fst p.snd := by
  rw [eval_rss3ShareDist_eq_map]
  let e : (R × R) ≃ (R × R) := match i with
    | 0 => Equiv.refl (R × R)
    | 1 => rss3Equiv1 target
    | 2 => rss3Equiv2 target
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  fin_cases i <;>
    (ext j; fin_cases j <;>
      simp [e, rss3Equiv1, rss3Equiv2, mkRSS3ShareFromTwo, mkRSS3Share])
  ring

/-- **Exact 1-private semi-honest security of `rss3MulProtocol` (`I.card ≤ 1`):** for every static
coalition `I : Finset (Fin 3)` of size at most `1` and every pair of replicated input sharings
`(x, y)`, where each party `i`'s ideal input is strictly its own held pair
`⟨partyHold x i, partyHold y i⟩ : RSS3MulHold R`, the ideal joint view-and-output distribution
under `rss3MulFunctionality R` and `rss3MulSetupSim R I` is identical to the real joint
view-and-output distribution of `rss3MulProtocol R` with zero-sharing setup `rss3ZeroSetup R`. -/
theorem perfectSemiHonestPrivateLeWithSetup_rss3Mul (R : Type) [CommRing R] [Fintype R]
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) (x y : RSS3Share R) :
    ProbComp.eval
        (idealJoint (rss3MulFunctionality R) I (rss3MulSetupSim R I)
          (fun i => ⟨partyHold x i, partyHold y i⟩)) =
      (ProbComp.eval (rss3ZeroSetup R (x, y))).bind
        ((rss3MulProtocol R).realJoint noOracleWorld I) := by
  have hreal :
      (ProbComp.eval (rss3ZeroSetup R (x, y))).bind
          ((rss3MulProtocol R).realJoint noOracleWorld I) =
        (ProbComp.eval (zeroShare3Dist R)).map fun α =>
          let z := rss3MulLocal x y α
          (fun i : I =>
            rss3MulViewOf i.val ⟨partyHold x i.val, partyHold y i.val, α i.val⟩
              (z (i.val + 1)),
           fun j : Fin 3 => partyHold z j) := by
    have hsub :
        ∀ α : Fin 3 → R,
          (rss3MulProtocol R).realJoint noOracleWorld I
              (fun i => ⟨partyHold x i, partyHold y i, α i⟩) =
            PMF.pure
              (fun i : I =>
                rss3MulViewOf i.val ⟨partyHold x i.val, partyHold y i.val, α i.val⟩
                  (rss3MulLocal x y α (i.val + 1)),
               fun j : Fin 3 => partyHold (rss3MulLocal x y α) j) := by
      intro α
      simp only [Protocol.realJoint, evalWith_rss3MulProtocol, PMF.pure_map]
      rfl
    simp only [rss3ZeroSetup, bind_pure_comp, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def, hsub]
    rfl
  rw [hreal, eval_idealJoint]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    have hlhs :
        (ProbComp.eval
            (rss3MulFunctionality R fun i => ⟨partyHold x i, partyHold y i⟩)).bind (fun out =>
          (ProbComp.eval
            (rss3MulSetupSim R ∅
              ((∅ : Finset (Fin 3)).restrict fun i =>
                RSS3MulHold.mk (partyHold x i) (partyHold y i))
              ((∅ : Finset (Fin 3)).restrict out))).map (·, out)) =
          (PMF.uniformOfFintype (R × R)).map fun p =>
            (fun i : (∅ : Finset (Fin 3)) => (Finset.notMem_empty i.val i.property).elim,
             fun j : Fin 3 =>
               partyHold (mkRSS3Share (reconstruct x * reconstruct y) p.fst p.snd) j) := by
      simp only [rss3MulFunctionality, rss3MulSetupSim, eval_rss3ShareDist_eq_map,
        bind_pure_comp, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.bind_map,
        PMF.map_comp, partyHold]
      refine congrArg (PMF.map · _) (funext fun p => ?_)
      exact Prod.ext (funext fun i => (Finset.notMem_empty i.val i.property).elim) rfl
    rw [hlhs, eval_zeroShare3Dist_eq_bind_fromTwo 0, PMF.uniformOfFintype_bind_map, PMF.map_comp]
    let c₀ := rss3MulLocalOfHold (partyHold x 0) (partyHold y 0) 0
    let c₁ := rss3MulLocalOfHold (partyHold x 1) (partyHold y 1) 0
    let shift : (R × R) ≃ (R × R) := Equiv.prodCongr (Equiv.addLeft c₀) (Equiv.addLeft c₁)
    conv_lhs =>
      rw [← PMF.uniformOfFintype_map_equiv shift, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun p => ?_)
    simp only [Function.comp_def, shift, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.coe_addLeft]
    refine Prod.ext (funext fun i => (Finset.notMem_empty i.val i.property).elim)
      (funext fun j => ?_)
    have hz := rss3MulLocal_eq_mkRSS3ShareFromTwo x y 0 p.fst p.snd
    have hc₀ : rss3MulLocalOfHold (partyHold x 0) (partyHold y 0) p.fst = c₀ + p.fst := by
      simp only [c₀, rss3MulLocalOfHold]; ring
    have hc₁ :
        rss3MulLocalOfHold (partyHold x (0 + 1)) (partyHold y (0 + 1)) p.snd = c₁ + p.snd := by
      change rss3MulLocalOfHold (partyHold x 1) (partyHold y 1) p.snd = c₁ + p.snd
      simp only [c₁, rss3MulLocalOfHold]; ring
    rw [hz, hc₀, hc₁]
    fin_cases j <;> simp [partyHold, mkRSS3ShareFromTwo, mkRSS3Share]
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
    have hlhs :
        (ProbComp.eval
            (rss3MulFunctionality R fun i => ⟨partyHold x i, partyHold y i⟩)).bind (fun out =>
          (ProbComp.eval
            (rss3MulSetupSim R {i₀}
              (({i₀} : Finset (Fin 3)).restrict fun i =>
                RSS3MulHold.mk (partyHold x i) (partyHold y i))
              (({i₀} : Finset (Fin 3)).restrict out))).map (·, out)) =
          (PMF.uniformOfFintype (R × R)).map fun p =>
            let z := mkRSS3ShareFromTwo i₀ (reconstruct x * reconstruct y) p.fst p.snd
            (fun i : ({i₀} : Finset (Fin 3)) =>
              let xHold := partyHold x i.val
              let yHold := partyHold y i.val
              let αSim := z i.val - rss3MulLocalOfHold xHold yHold 0
              rss3MulViewOf i.val ⟨xHold, yHold, αSim⟩ (z (i.val + 1)),
             fun j : Fin 3 => partyHold z j) := by
      simp only [rss3MulFunctionality, rss3MulSetupSim, eval_rss3ShareDist_eq_bind_fromTwo _ i₀,
        bind_pure_comp, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.bind_map,
        PMF.map_comp]
      rfl
    rw [hlhs, eval_zeroShare3Dist_eq_bind_fromTwo i₀, PMF.uniformOfFintype_bind_map, PMF.map_comp]
    let c₀ := rss3MulLocalOfHold (partyHold x i₀) (partyHold y i₀) 0
    let c₁ := rss3MulLocalOfHold (partyHold x (i₀ + 1)) (partyHold y (i₀ + 1)) 0
    let shift : (R × R) ≃ (R × R) := Equiv.prodCongr (Equiv.addLeft c₀) (Equiv.addLeft c₁)
    conv_lhs =>
      rw [← PMF.uniformOfFintype_map_equiv shift, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun p => ?_)
    simp only [Function.comp_def, shift, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.coe_addLeft]
    have hz := rss3MulLocal_eq_mkRSS3ShareFromTwo x y i₀ p.fst p.snd
    have hc₀ : rss3MulLocalOfHold (partyHold x i₀) (partyHold y i₀) p.fst = c₀ + p.fst := by
      simp only [c₀, rss3MulLocalOfHold]; ring
    have hc₁ :
        rss3MulLocalOfHold (partyHold x (i₀ + 1)) (partyHold y (i₀ + 1)) p.snd = c₁ + p.snd := by
      simp only [c₁, rss3MulLocalOfHold]; ring
    rw [hz, hc₀, hc₁]
    refine Prod.ext (funext fun ⟨k, hk⟩ => ?_) (funext fun j => ?_)
    · rw [Finset.mem_singleton] at hk
      subst hk
      have hα : (c₀ + p.fst) - c₀ = p.fst := add_sub_cancel_left c₀ p.fst
      simp only [mkRSS3ShareFromTwo_apply_self, mkRSS3ShareFromTwo_apply_succ,
        zeroShareFromTwo_apply_self, c₀, hα]
    · rfl

end Cslib.Crypto.Protocols.MPC.Replicated3PC
