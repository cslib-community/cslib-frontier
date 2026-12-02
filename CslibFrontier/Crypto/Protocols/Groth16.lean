/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fin.Tuple.Basic

/-!
# R1CS-to-QAP Compilation and Groth16 Pairing Verification

This module formalizes the algebraic and exact-`PMF` core of the Groth16 pairing-based zk-SNARK
(Groth, EUROCRYPT 2016) over additive `ZMod q`-modules `G₁`, `G₂`, `GT` equipped with a bilinear
pairing `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT`.

## Overview

1. **Rank-1 Constraint Systems (`R1CS`) and Quadratic Arithmetic Programs (`QAP`):**
   - `R1CS q m ℓ n` records `m` multiplicative constraints over `ℓ` public instance wires and `n`
     private witness wires (`Fin (ℓ + n)` indexed via `Fin.append pub priv`), with decidable
     satisfaction predicate `R1CS.Satisfies`.
   - `QAP q ℓ n` holds wire polynomials `u, v, w : Fin (ℓ + n) → Polynomial (ZMod q)` and a target
     polynomial `target : Polynomial (ZMod q)`, with `QAP.evalLin`, `QAP.residual`, and divisibility
     predicate `QAP.Satisfies`.
   - Given `m` distinct roots `roots : Fin m → ZMod q` (`Function.Injective roots`) over a prime
     field `ZMod q`, `vanishingPoly roots = ∏ j, (X - C (roots j))` (Mathlib's
     `Lagrange.nodal Finset.univ roots`) and `R1CS.toQAP` builds the
     Lagrange-interpolated wire polynomials via Mathlib's `Lagrange.interpolate`.
   - `R1CS.toQAP_satisfies_iff` proves `(inst.toQAP roots).Satisfies pub priv ↔
     inst.Satisfies pub priv`, and `R1CS.toQAP_quotient_coeff_eq_zero` establishes the quotient
     degree bound `∀ k, m ≤ k → h.coeff k = 0`.

2. **Groth16 SRS, Prover, Verifier, and Completeness:**
   - Named structures `Trapdoor`, `ProvingKey`, `VerifyingKey`, and `Proof` (with handwritten
     `DecidableEq` on `Proof`), setup functions `setupPK` / `setupVK`, computable prover `prove`
     (taking quotient coefficients `hCoeff : Fin d → ZMod q` and blinding scalars `r, s : ZMod q`,
     without access to `Trapdoor`), and decidable pairing verifier `verify`.
   - `verify_prove` proves exact completeness for every valid trapdoor (`γ ≠ 0 ∧ δ ≠ 0`), every
     satisfied QAP instance/witness with quotient degree `< d`, and all blinding scalars `r, s`.
   - `exists_proof_of_r1cs_satisfies` combines R1CS-to-QAP compilation, the quotient degree bound
     `d = m`, and `verify_prove` end to end.

3. **Proof Rerandomization and Exact `PMF` Perfect Zero-Knowledge Simulation:**
   - `rerand` rerandomizes any `Proof` using `r₁ : (ZMod q)ˣ` and `r₂ : ZMod q` given only `vk`,
     preserving verification (`verify_rerand`, valid over any modulus `q`).
   - `simProof` constructs a proof from `(td, pub, aRand, bRand)` without any private witness or
     quotient polynomial, and always passes `verify` (`verify_simProof`).
   - `proveDist_eq_simDist` proves exact `PMF` equality between `proveDist` (uniform blinding
     `(r, s)`) and `simDist` (uniform `(aRand, bRand)`) whenever `td.delta ≠ 0`, yielding
     `proveDist_witnessIndistinguishable` as an immediate corollary.
   - `prove_elemA_elemB_of_delta_zero` and `verify_elemC_irrelevant_of_delta_zero` record the
     `δ = 0` degeneracy where `elemA`/`elemB` lose all blinding and `elemC` is unconstrained by
     `verify`.

## Main definitions

* `Cslib.Crypto.Protocols.Groth16.R1CS`, `Cslib.Crypto.Protocols.Groth16.R1CS.Satisfies`: rank-1
  constraint system and decidable satisfaction predicate.
* `Cslib.Crypto.Protocols.Groth16.QAP`, `Cslib.Crypto.Protocols.Groth16.QAP.evalLin`,
  `Cslib.Crypto.Protocols.Groth16.QAP.residual`, `Cslib.Crypto.Protocols.Groth16.QAP.Satisfies`:
  quadratic arithmetic program, linear wire combination, residual polynomial, and divisibility
  satisfaction.
* `Cslib.Crypto.Protocols.Groth16.vanishingPoly`, `Cslib.Crypto.Protocols.Groth16.R1CS.toQAP`:
  vanishing polynomial and Lagrange-interpolated R1CS-to-QAP compilation.
* `Cslib.Crypto.Protocols.Groth16.Trapdoor`, `Cslib.Crypto.Protocols.Groth16.Trapdoor.Valid`,
  `Cslib.Crypto.Protocols.Groth16.ProvingKey`, `Cslib.Crypto.Protocols.Groth16.VerifyingKey`,
  `Cslib.Crypto.Protocols.Groth16.Proof`: Groth16 trapdoor, structured reference string, and proof.
* `Cslib.Crypto.Protocols.Groth16.wireCombo`, `Cslib.Crypto.Protocols.Groth16.setupPK`,
  `Cslib.Crypto.Protocols.Groth16.setupVK`, `Cslib.Crypto.Protocols.Groth16.prove`,
  `Cslib.Crypto.Protocols.Groth16.verify`, `Cslib.Crypto.Protocols.Groth16.rerand`,
  `Cslib.Crypto.Protocols.Groth16.simProof`, `Cslib.Crypto.Protocols.Groth16.proveDist`,
  `Cslib.Crypto.Protocols.Groth16.simDist`: setup, prover, verifier, rerandomizer, trapdoor
  simulator, and their induced `PMF`s.

## Main results

* `Cslib.Crypto.Protocols.Groth16.vanishingPoly_dvd_iff`: multi-root divisibility equivalence for
  the vanishing polynomial.
* `Cslib.Crypto.Protocols.Groth16.R1CS.toQAP_satisfies_iff`,
  `Cslib.Crypto.Protocols.Groth16.R1CS.toQAP_quotient_coeff_eq_zero`: R1CS ↔ QAP equivalence and
  quotient degree bound `d = m`.
* `Cslib.Crypto.Protocols.Groth16.verify_simProof`,
  `Cslib.Crypto.Protocols.Groth16.prove_setupPK_eq_simProof`,
  `Cslib.Crypto.Protocols.Groth16.verify_prove`,
  `Cslib.Crypto.Protocols.Groth16.exists_proof_of_r1cs_satisfies`: simulator soundness, exact
  prover-to-simulator scalar correspondence, Groth16 completeness, and end-to-end R1CS completeness.
* `Cslib.Crypto.Protocols.Groth16.verify_rerand`: proof rerandomization preserves verification.
* `Cslib.Crypto.Protocols.Groth16.proveDist_eq_simDist`,
  `Cslib.Crypto.Protocols.Groth16.proveDist_witnessIndistinguishable`: exact `PMF` perfect
  zero-knowledge simulation and witness indistinguishability.
* `Cslib.Crypto.Protocols.Groth16.prove_elemA_elemB_of_delta_zero`,
  `Cslib.Crypto.Protocols.Groth16.verify_elemC_irrelevant_of_delta_zero`: degenerate `δ = 0`
  behavior showing `td.delta ≠ 0` is essential.

## Scope

This module covers the algebraic R1CS-to-QAP reduction, Groth16 setup/prover/verifier equations,
completeness, rerandomization, and exact finite-`PMF` perfect zero-knowledge simulation. Generic
group model (GGM) and algebraic group model (AGM) knowledge soundness, trusted-setup multiparty
ceremonies, elliptic-curve encodings, and polynomial-time complexity bounds are out of scope.

Perfect zero knowledge (`proveDist_eq_simDist`) needs only `td.delta ≠ 0`: it imposes no condition
on `γ`, on the pairing, or on the group order, because every real proof equals a simulated proof
at affinely shifted scalars (`prove_setupPK_eq_simProof`).

## References

* J. Groth, *On the Size of Pairing-Based Non-interactive Arguments*, EUROCRYPT 2016.
-/

public section

namespace Cslib.Crypto.Protocols.Groth16

open Cslib.Probability Polynomial

/-! ### R1CS and QAP definitions -/

/-- A Rank-1 Constraint System (`R1CS`) over `ZMod q` with `m` constraints, `ℓ` public wires, and
`n` private witness wires (total `ℓ + n` wires ordered as `Fin.append pub priv`). -/
structure R1CS (q m ℓ n : ℕ) where
  /-- Left input wire coefficient matrix `A`. -/
  matA : Fin m → Fin (ℓ + n) → ZMod q
  /-- Right input wire coefficient matrix `B`. -/
  matB : Fin m → Fin (ℓ + n) → ZMod q
  /-- Output wire coefficient matrix `C`. -/
  matC : Fin m → Fin (ℓ + n) → ZMod q

/-- Satisfaction of an `R1CS` by public input `pub` and private witness `priv`: every constraint
row satisfies `⟨a, A_j⟩ * ⟨a, B_j⟩ = ⟨a, C_j⟩` for `a = Fin.append pub priv`. -/
@[expose] def R1CS.Satisfies {q m ℓ n : ℕ} (inst : R1CS q m ℓ n)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) : Prop :=
  ∀ j : Fin m,
    (∑ i : Fin (ℓ + n), Fin.append pub priv i * inst.matA j i) *
      (∑ i : Fin (ℓ + n), Fin.append pub priv i * inst.matB j i) =
    ∑ i : Fin (ℓ + n), Fin.append pub priv i * inst.matC j i

/-- Decidability of `R1CS.Satisfies`. -/
instance instDecidableR1CSSatisfies {q m ℓ n : ℕ} (inst : R1CS q m ℓ n)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) :
    Decidable (inst.Satisfies pub priv) :=
  inferInstanceAs (Decidable (∀ j : Fin m,
    (∑ i : Fin (ℓ + n), Fin.append pub priv i * inst.matA j i) *
      (∑ i : Fin (ℓ + n), Fin.append pub priv i * inst.matB j i) =
    ∑ i : Fin (ℓ + n), Fin.append pub priv i * inst.matC j i))

/-- A Quadratic Arithmetic Program (`QAP`) over `ZMod q` with `ℓ` public wires and `n` private
wires. -/
structure QAP (q ℓ n : ℕ) where
  /-- Left wire polynomials `u_i(X)`. -/
  u : Fin (ℓ + n) → Polynomial (ZMod q)
  /-- Right wire polynomials `v_i(X)`. -/
  v : Fin (ℓ + n) → Polynomial (ZMod q)
  /-- Output wire polynomials `w_i(X)`. -/
  w : Fin (ℓ + n) → Polynomial (ZMod q)
  /-- Target vanishing polynomial `t(X)`. -/
  target : Polynomial (ZMod q)

/-- Linear combination `∑ i, C (assignment i) * polys i` of wire polynomials. -/
@[expose] noncomputable def QAP.evalLin {q k : ℕ} (polys : Fin k → Polynomial (ZMod q))
    (assignment : Fin k → ZMod q) : Polynomial (ZMod q) :=
  ∑ i : Fin k, C (assignment i) * polys i

/-- Residual polynomial `(∑ a_i u_i) * (∑ a_i v_i) - ∑ a_i w_i` for `a = Fin.append pub priv`. -/
@[expose] noncomputable def QAP.residual {q ℓ n : ℕ} (qap : QAP q ℓ n)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) : Polynomial (ZMod q) :=
  QAP.evalLin qap.u (Fin.append pub priv) * QAP.evalLin qap.v (Fin.append pub priv) -
    QAP.evalLin qap.w (Fin.append pub priv)

/-- Satisfaction of a `QAP`: the target polynomial divides `qap.residual pub priv`. -/
@[expose] def QAP.Satisfies {q ℓ n : ℕ} (qap : QAP q ℓ n)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) : Prop :=
  qap.target ∣ qap.residual pub priv

/-- Evaluation of `QAP.evalLin` at a point `x : ZMod q`. -/
private theorem eval_evalLin {q k : ℕ} (polys : Fin k → Polynomial (ZMod q))
    (assignment : Fin k → ZMod q) (x : ZMod q) :
    (QAP.evalLin polys assignment).eval x = ∑ i : Fin k, assignment i * (polys i).eval x := by
  rw [QAP.evalLin, ← coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [coe_evalRingHom, eval_mul, eval_C]

/-! ### Vanishing polynomial and R1CS-to-QAP compilation -/

section R1CSToQAP

variable {q m ℓ n : ℕ}

/-- Monic vanishing polynomial `∏ j, (X - C (roots j))` over `ZMod q`, i.e. Mathlib's
`Lagrange.nodal Finset.univ roots`. -/
@[expose] noncomputable def vanishingPoly (roots : Fin m → ZMod q) : Polynomial (ZMod q) :=
  Lagrange.nodal Finset.univ roots

/-- Over a prime field `ZMod q`, `vanishingPoly roots` divides `p` iff `p` vanishes at every
distinct root `roots j`. -/
theorem vanishingPoly_dvd_iff [Fact q.Prime] {roots : Fin m → ZMod q}
    (hinj : Function.Injective roots) (p : Polynomial (ZMod q)) :
    vanishingPoly roots ∣ p ↔ ∀ j : Fin m, p.eval (roots j) = 0 :=
  ⟨fun hd j => dvd_iff_isRoot.mp ((Lagrange.X_sub_C_dvd_nodal roots (Finset.mem_univ j)).trans hd),
    fun h => by
      rw [vanishingPoly, Lagrange.nodal]
      exact Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hinj).set_pairwise _)
        fun j _ => dvd_iff_isRoot.mpr (h j)⟩

/-- Lagrange-interpolated `QAP` compiled from an `R1CS` on `m` constraint roots `roots`. -/
@[expose] noncomputable def R1CS.toQAP [Fact q.Prime] (inst : R1CS q m ℓ n)
    (roots : Fin m → ZMod q) : QAP q ℓ n where
  u i := Lagrange.interpolate Finset.univ roots (fun j => inst.matA j i)
  v i := Lagrange.interpolate Finset.univ roots (fun j => inst.matB j i)
  w i := Lagrange.interpolate Finset.univ roots (fun j => inst.matC j i)
  target := vanishingPoly roots

/-- Evaluation of a Lagrange-interpolated linear combination at node `roots j`. -/
private theorem eval_evalLin_interpolate [Fact q.Prime] {k : ℕ} {roots : Fin m → ZMod q}
    (hinj : Function.Injective roots) (mat : Fin m → Fin k → ZMod q)
    (assignment : Fin k → ZMod q) (j : Fin m) :
    (QAP.evalLin (fun i => Lagrange.interpolate Finset.univ roots (fun r => mat r i))
      assignment).eval (roots j) = ∑ i : Fin k, assignment i * mat j i := by
  rw [eval_evalLin]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Lagrange.eval_interpolate_at_node _ hinj.injOn (Finset.mem_univ j)]

/-- **R1CS ↔ QAP equivalence**: for any `m` distinct roots over prime `ZMod q`, `(inst.toQAP roots)`
is satisfied by `(pub, priv)` if and only if `inst` is satisfied by `(pub, priv)`. -/
theorem R1CS.toQAP_satisfies_iff [Fact q.Prime] (inst : R1CS q m ℓ n)
    {roots : Fin m → ZMod q} (hinj : Function.Injective roots)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) :
    (inst.toQAP roots).Satisfies pub priv ↔ inst.Satisfies pub priv := by
  rw [QAP.Satisfies, R1CS.toQAP, vanishingPoly_dvd_iff hinj, R1CS.Satisfies]
  refine forall_congr' fun j => ?_
  simp only [QAP.residual, eval_sub, eval_mul, eval_evalLin_interpolate hinj, sub_eq_zero]

/-- Multiplying a polynomial by a constant does not increase its degree. -/
private theorem degree_const_mul_le [Fact q.Prime] (c : ZMod q) (p : Polynomial (ZMod q)) :
    (C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · rw [hc, map_zero, zero_mul, degree_zero]
    exact bot_le
  · rw [degree_mul, degree_C hc, zero_add]

/-- Degree bound `degree < m` for any linear combination of `m`-node Lagrange interpolants. -/
private theorem degree_evalLin_interpolate_lt [Fact q.Prime] {k : ℕ} {roots : Fin m → ZMod q}
    (hinj : Function.Injective roots) (mat : Fin m → Fin k → ZMod q)
    (assignment : Fin k → ZMod q) :
    (QAP.evalLin (fun i => Lagrange.interpolate Finset.univ roots (fun r => mat r i))
      assignment).degree < (m : WithBot ℕ) := by
  refine (degree_sum_le Finset.univ _).trans_lt ?_
  have hbot : (⊥ : WithBot ℕ) < (m : WithBot ℕ) := WithBot.bot_lt_coe m
  exact (Finset.sup_lt_iff hbot).mpr fun i _ => by
    have hlt : (Lagrange.interpolate Finset.univ roots (fun r => mat r i)).degree <
        (m : WithBot ℕ) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (fun r => mat r i) (s := Finset.univ) (v := roots)
          hinj.injOn
    exact (degree_const_mul_le (assignment i) _).trans_lt hlt

/-- `natDegree` bound `< m' + 1` for a linear combination of `(m' + 1)`-node Lagrange
interpolants. -/
private theorem natDegree_evalLin_interpolate_lt [Fact q.Prime] {m' k : ℕ}
    {roots : Fin (m' + 1) → ZMod q} (hinj : Function.Injective roots)
    (mat : Fin (m' + 1) → Fin k → ZMod q) (assignment : Fin k → ZMod q) :
    (QAP.evalLin (fun i => Lagrange.interpolate Finset.univ roots (fun r => mat r i))
      assignment).natDegree < m' + 1 := by
  by_cases hp : QAP.evalLin (fun i => Lagrange.interpolate Finset.univ roots (fun r => mat r i))
      assignment = 0
  · rw [hp, natDegree_zero]
    exact Nat.succ_pos m'
  · exact (natDegree_lt_iff_degree_lt hp).mpr (degree_evalLin_interpolate_lt hinj mat assignment)

/-- **Quotient degree bound**: for any quotient `h` witnessing
`(inst.toQAP roots).residual pub priv = vanishingPoly roots * h` on distinct roots `roots`, every
coefficient of `h` at index `k ≥ m` is `0` (so an SRS of size `d = m` suffices for every `m`,
including `m = 0`). -/
theorem R1CS.toQAP_quotient_coeff_eq_zero [Fact q.Prime] (inst : R1CS q m ℓ n)
    {roots : Fin m → ZMod q} (hinj : Function.Injective roots)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) {h : Polynomial (ZMod q)}
    (hres : (inst.toQAP roots).residual pub priv = vanishingPoly roots * h) :
    ∀ k : ℕ, m ≤ k → h.coeff k = 0 := by
  intro k hk
  by_cases hh : h = 0
  · rw [hh, coeff_zero]
  · cases m with
    | zero =>
      have hz : (inst.toQAP roots).residual pub priv = 0 := by
        simp only [QAP.residual, QAP.evalLin, R1CS.toQAP, Lagrange.interpolate_apply,
          Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_self]
      have h1 : vanishingPoly roots = 1 := by
        simp only [vanishingPoly, Lagrange.nodal, Finset.univ_eq_empty, Finset.prod_empty]
      rw [hz, h1, one_mul] at hres
      exact (hh hres.symm).elim
    | succ m' =>
      have hu : (QAP.evalLin (inst.toQAP roots).u (Fin.append pub priv)).natDegree < m' + 1 :=
        natDegree_evalLin_interpolate_lt hinj _ _
      have hv : (QAP.evalLin (inst.toQAP roots).v (Fin.append pub priv)).natDegree < m' + 1 :=
        natDegree_evalLin_interpolate_lt hinj _ _
      have hw : (QAP.evalLin (inst.toQAP roots).w (Fin.append pub priv)).natDegree < m' + 1 :=
        natDegree_evalLin_interpolate_lt hinj _ _
      have hmul : (QAP.evalLin (inst.toQAP roots).u (Fin.append pub priv) *
          QAP.evalLin (inst.toQAP roots).v (Fin.append pub priv)).natDegree < 2 * (m' + 1) :=
        (natDegree_mul_le).trans_lt (by omega)
      have hresDeg : ((inst.toQAP roots).residual pub priv).natDegree < 2 * (m' + 1) :=
        (natDegree_sub_le _ _).trans_lt (max_lt hmul (by omega))
      have hprodDeg : (vanishingPoly roots * h).natDegree = m' + 1 + h.natDegree := by
        rw [vanishingPoly, Lagrange.nodal_monic.natDegree_mul' hh, Lagrange.natDegree_nodal,
          Finset.card_univ, Fintype.card_fin]
      rw [hres, hprodDeg] at hresDeg
      exact coeff_eq_zero_of_natDegree_lt (by omega)

end R1CSToQAP

/-! ### Groth16 structures, setup, prover, verifier, rerandomization, and simulator -/

/-- Toxic-waste trapdoor `(α, β, γ, δ, τ)` sampled during Groth16 trusted setup. -/
structure Trapdoor (q : ℕ) where
  /-- Pairing shift scalar `α`. -/
  alpha : ZMod q
  /-- Pairing shift scalar `β`. -/
  beta : ZMod q
  /-- Public-input separation scalar `γ`. -/
  gamma : ZMod q
  /-- Witness/blinding separation scalar `δ`. -/
  delta : ZMod q
  /-- Secret evaluation point `τ`. -/
  tau : ZMod q

/-- A Groth16 trapdoor is valid when both separation scalars `γ` and `δ` are nonzero. -/
@[expose] def Trapdoor.Valid {q : ℕ} (td : Trapdoor q) : Prop :=
  td.gamma ≠ 0 ∧ td.delta ≠ 0

/-- Groth16 proving key (structured reference string) for `ℓ` public wires, `n` private wires, and
quotient polynomials of coefficient length `d`. -/
structure ProvingKey (ℓ n d : ℕ) (G₁ G₂ : Type*) where
  /-- Element `α • g₁`. -/
  alphaG1 : G₁
  /-- Element `β • g₁`. -/
  betaG1 : G₁
  /-- Element `β • g₂`. -/
  betaG2 : G₂
  /-- Element `δ • g₁`. -/
  deltaG1 : G₁
  /-- Element `δ • g₂`. -/
  deltaG2 : G₂
  /-- Wire evaluations `u_i(τ) • g₁`. -/
  uG1 : Fin (ℓ + n) → G₁
  /-- Wire evaluations `v_i(τ) • g₁`. -/
  vG1 : Fin (ℓ + n) → G₁
  /-- Wire evaluations `v_i(τ) • g₂`. -/
  vG2 : Fin (ℓ + n) → G₂
  /-- Private-wire combinations `((β u_{ℓ+j}(τ) + α v_{ℓ+j}(τ) + w_{ℓ+j}(τ)) * δ⁻¹) • g₁`. -/
  lG1 : Fin n → G₁
  /-- Quotient powers `(τ ^ k * t(τ) * δ⁻¹) • g₁` for `k < d`. -/
  hG1 : Fin d → G₁

/-- Groth16 verifying key for `ℓ` public wires. -/
structure VerifyingKey (ℓ : ℕ) (G₁ G₂ GT : Type*) where
  /-- Precomputed target-group element `pair (α • g₁) (β • g₂)`. -/
  alphaBetaGT : GT
  /-- Element `γ • g₂`. -/
  gammaG2 : G₂
  /-- Element `δ • g₂`. -/
  deltaG2 : G₂
  /-- Public-wire combinations `((β u_i(τ) + α v_i(τ) + w_i(τ)) * γ⁻¹) • g₁` for `i < ℓ`. -/
  icG1 : Fin ℓ → G₁

/-- A Groth16 proof `(A, B, C) ∈ G₁ × G₂ × G₁`. -/
@[ext]
structure Proof (G₁ G₂ : Type*) where
  /-- First proof element `A ∈ G₁`. -/
  elemA : G₁
  /-- Second proof element `B ∈ G₂`. -/
  elemB : G₂
  /-- Third proof element `C ∈ G₁`. -/
  elemC : G₁

/-- Handwritten decidable equality for `Proof` so client modules can evaluate with `decide`. -/
instance instDecidableEqProof {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂] :
    DecidableEq (Proof G₁ G₂)
  | ⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩ =>
    if ha : a₁ = a₂ then
      if hb : b₁ = b₂ then
        if hc : c₁ = c₂ then
          isTrue (by subst ha hb hc; rfl)
        else isFalse (fun h => hc (by cases h; rfl))
      else isFalse (fun h => hb (by cases h; rfl))
    else isFalse (fun h => ha (by cases h; rfl))

section CoreOps

variable {q ℓ n d : ℕ} {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Scalar wire combination `β * u_i(τ) + α * v_i(τ) + w_i(τ)` shared by setup and simulation. -/
@[expose] noncomputable def wireCombo (qap : QAP q ℓ n) (td : Trapdoor q) (i : Fin (ℓ + n)) :
    ZMod q :=
  td.beta * (qap.u i).eval td.tau + td.alpha * (qap.v i).eval td.tau + (qap.w i).eval td.tau

/-- Construct the Groth16 proving key from a `QAP`, quotient length `d`, generators `(g₁, g₂)`,
and trapdoor `td`. -/
@[expose] noncomputable def setupPK (qap : QAP q ℓ n) (d : ℕ) (g₁ : G₁) (g₂ : G₂)
    (td : Trapdoor q) : ProvingKey ℓ n d G₁ G₂ where
  alphaG1 := td.alpha • g₁
  betaG1 := td.beta • g₁
  betaG2 := td.beta • g₂
  deltaG1 := td.delta • g₁
  deltaG2 := td.delta • g₂
  uG1 i := (qap.u i).eval td.tau • g₁
  vG1 i := (qap.v i).eval td.tau • g₁
  vG2 i := (qap.v i).eval td.tau • g₂
  lG1 j := (wireCombo qap td (Fin.natAdd ℓ j) * td.delta⁻¹) • g₁
  hG1 k := (td.tau ^ k.val * qap.target.eval td.tau * td.delta⁻¹) • g₁

/-- Construct the Groth16 verifying key from a `QAP`, pairing `pair`, generators `(g₁, g₂)`, and
trapdoor `td`. -/
@[expose] noncomputable def setupVK (qap : QAP q ℓ n) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (td : Trapdoor q) : VerifyingKey ℓ G₁ G₂ GT where
  alphaBetaGT := pair (td.alpha • g₁) (td.beta • g₂)
  gammaG2 := td.gamma • g₂
  deltaG2 := td.delta • g₂
  icG1 i := (wireCombo qap td (Fin.castAdd n i) * td.gamma⁻¹) • g₁

/-- Computable Groth16 prover taking only the proving key `pk`, public input `pub`, private witness
`priv`, quotient coefficients `hCoeff : Fin d → ZMod q`, and blinding scalars `r, s : ZMod q`. -/
@[expose] def prove (pk : ProvingKey ℓ n d G₁ G₂) (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q)
    (hCoeff : Fin d → ZMod q) (r s : ZMod q) : Proof G₁ G₂ where
  elemA := pk.alphaG1 + (∑ i : Fin (ℓ + n), Fin.append pub priv i • pk.uG1 i) + r • pk.deltaG1
  elemB := pk.betaG2 + (∑ i : Fin (ℓ + n), Fin.append pub priv i • pk.vG2 i) + s • pk.deltaG2
  elemC :=
    (∑ j : Fin n, priv j • pk.lG1 j) +
    (∑ k : Fin d, hCoeff k • pk.hG1 k) +
    s • (pk.alphaG1 + (∑ i : Fin (ℓ + n), Fin.append pub priv i • pk.uG1 i) + r • pk.deltaG1) +
    r • (pk.betaG1 + ∑ i : Fin (ℓ + n), Fin.append pub priv i • pk.vG1 i)

/-- Groth16 pairing verification equation:
`pair A B = αβ + pair (∑ i, pub i • IC_i) γ₂ + pair C δ₂`. -/
@[expose] def verify (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (vk : VerifyingKey ℓ G₁ G₂ GT)
    (pub : Fin ℓ → ZMod q) (prf : Proof G₁ G₂) : Prop :=
  pair prf.elemA prf.elemB =
    vk.alphaBetaGT + pair (∑ i : Fin ℓ, pub i • vk.icG1 i) vk.gammaG2 + pair prf.elemC vk.deltaG2

/-- Decidability of `verify`. -/
instance instDecidableVerify [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (vk : VerifyingKey ℓ G₁ G₂ GT) (pub : Fin ℓ → ZMod q) (prf : Proof G₁ G₂) :
    Decidable (verify pair vk pub prf) :=
  inferInstanceAs (Decidable (pair prf.elemA prf.elemB =
    vk.alphaBetaGT + pair (∑ i : Fin ℓ, pub i • vk.icG1 i) vk.gammaG2 + pair prf.elemC vk.deltaG2))

/-- Publicly computable Groth16 proof rerandomization using `r₁ : (ZMod q)ˣ` and `r₂ : ZMod q`. -/
@[expose] def rerand (vk : VerifyingKey ℓ G₁ G₂ GT) (prf : Proof G₁ G₂)
    (r₁ : (ZMod q)ˣ) (r₂ : ZMod q) : Proof G₁ G₂ where
  elemA := (r₁ : ZMod q) • prf.elemA
  elemB := ((r₁⁻¹ : (ZMod q)ˣ) : ZMod q) • prf.elemB + r₂ • vk.deltaG2
  elemC := prf.elemC + (r₂ * (r₁ : ZMod q)) • prf.elemA

/-- **Rerandomization preserves verification** (valid over every modulus `q`, using only `vk`). -/
theorem verify_rerand (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (vk : VerifyingKey ℓ G₁ G₂ GT)
    (pub : Fin ℓ → ZMod q) (prf : Proof G₁ G₂) (r₁ : (ZMod q)ˣ) (r₂ : ZMod q)
    (hver : verify pair vk pub prf) :
    verify pair vk pub (rerand vk prf r₁ r₂) := by
  rw [verify] at hver
  rw [verify, rerand]
  have hunit : ((r₁⁻¹ : (ZMod q)ˣ) : ZMod q) * (r₁ : ZMod q) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [map_add, map_smul, LinearMap.smul_apply, LinearMap.add_apply, smul_smul, hunit,
    one_smul]
  rw [hver, add_assoc]

/-- Zero-knowledge trapdoor simulator constructing a valid proof from `(td, pub, aRand, bRand)`
without access to any private witness or quotient polynomial. -/
@[expose] noncomputable def simProof (qap : QAP q ℓ n) (g₁ : G₁) (g₂ : G₂) (td : Trapdoor q)
    (pub : Fin ℓ → ZMod q) (aRand bRand : ZMod q) : Proof G₁ G₂ where
  elemA := aRand • g₁
  elemB := bRand • g₂
  elemC :=
    ((aRand * bRand - td.alpha * td.beta -
      ∑ i : Fin ℓ, pub i * wireCombo qap td (Fin.castAdd n i)) * td.delta⁻¹) • g₁

/-- **Degeneracy at `δ = 0` (`elemA`/`elemB` unblinded)**: when `td.delta = 0`, the `elemA` and
`elemB` proof components do not depend on the blinding scalars `r, s`. -/
theorem prove_elemA_elemB_of_delta_zero (qap : QAP q ℓ n) (g₁ : G₁) (g₂ : G₂) (td : Trapdoor q)
    (hδ : td.delta = 0) (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) (hCoeff : Fin d → ZMod q)
    (r s : ZMod q) :
    (prove (setupPK qap d g₁ g₂ td) pub priv hCoeff r s).elemA =
      (prove (setupPK qap d g₁ g₂ td) pub priv hCoeff 0 0).elemA ∧
    (prove (setupPK qap d g₁ g₂ td) pub priv hCoeff r s).elemB =
      (prove (setupPK qap d g₁ g₂ td) pub priv hCoeff 0 0).elemB := by
  simp only [prove, setupPK, hδ, zero_smul, smul_zero, add_zero, and_self]

/-- **Degeneracy at `δ = 0` (`elemC` unconstrained)**: when `vk.deltaG2 = 0` (in particular for
`setupVK` with `td.delta = 0`), replacing `prf.elemC` by an arbitrary `c' : G₁` preserves `verify`.
-/
theorem verify_elemC_irrelevant_of_delta_zero (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (vk : VerifyingKey ℓ G₁ G₂ GT) (hδ : vk.deltaG2 = 0) (pub : Fin ℓ → ZMod q)
    (prf : Proof G₁ G₂) (c' : G₁) :
    verify pair vk pub ⟨prf.elemA, prf.elemB, c'⟩ ↔ verify pair vk pub prf := by
  simp only [verify, hδ, map_zero, add_zero]

end CoreOps

/-! ### Completeness and exact `PMF` perfect zero-knowledge simulation -/

section PrimeSecurity

variable {q m ℓ n d : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Evaluating a polynomial `h` whose coefficients vanish at indices `k ≥ d` as a `Fin d` sum. -/
private theorem eval_eq_sum_fin {h : Polynomial (ZMod q)} {d : ℕ}
    (hdeg : ∀ k : ℕ, d ≤ k → h.coeff k = 0) (x : ZMod q) :
    h.eval x = ∑ k : Fin d, h.coeff k.val * x ^ k.val := by
  by_cases hh : h = 0
  · simp only [hh, eval_zero, coeff_zero, zero_mul, Finset.sum_const_zero]
  · have hlt : h.natDegree < d := by
      by_contra hge
      exact leadingCoeff_ne_zero.mpr hh (hdeg h.natDegree (Nat.le_of_not_lt hge))
    rw [eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]

/-- The quotient part of `elemC`: evaluating the `hG1` powers against the coefficients of a QAP
quotient `h` gives `(U * V - W) * δ⁻¹` for the wire evaluations `U, V, W` at `τ`. -/
private theorem sum_coeff_hG1_eq {qap : QAP q ℓ n} {pub : Fin ℓ → ZMod q} {priv : Fin n → ZMod q}
    {h : Polynomial (ZMod q)} (hres : qap.residual pub priv = qap.target * h)
    (hdeg : ∀ k : ℕ, d ≤ k → h.coeff k = 0) (td : Trapdoor q) :
    (∑ k : Fin d, h.coeff k.val * (td.tau ^ k.val * qap.target.eval td.tau * td.delta⁻¹)) =
      ((∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.u i).eval td.tau) *
        (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.v i).eval td.tau) -
        (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.w i).eval td.tau)) * td.delta⁻¹ := by
  have hev := congrArg (eval td.tau) hres
  simp only [QAP.residual, eval_sub, eval_mul, eval_evalLin] at hev
  calc ∑ k : Fin d, h.coeff k.val * (td.tau ^ k.val * qap.target.eval td.tau * td.delta⁻¹)
      = (∑ k : Fin d, h.coeff k.val * td.tau ^ k.val) *
          (qap.target.eval td.tau * td.delta⁻¹) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = (qap.target.eval td.tau * h.eval td.tau) * td.delta⁻¹ := by
        rw [← eval_eq_sum_fin hdeg td.tau]
        ring
    _ = _ := by rw [← hev]

/-- **Simulator soundness**: for every valid trapdoor (`γ ≠ 0 ∧ δ ≠ 0`), every public input `pub`,
and all scalars `aRand, bRand : ZMod q`, `simProof` passes `verify`. -/
theorem verify_simProof (qap : QAP q ℓ n) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) {td : Trapdoor q} (htd : td.Valid) (pub : Fin ℓ → ZMod q)
    (aRand bRand : ZMod q) :
    verify pair (setupVK qap pair g₁ g₂ td) pub (simProof qap g₁ g₂ td pub aRand bRand) := by
  rw [verify, setupVK, simProof]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  have hpub : td.gamma * ∑ i : Fin ℓ, pub i * (wireCombo qap td (Fin.castAdd n i) * td.gamma⁻¹) =
      ∑ i : Fin ℓ, pub i * wireCombo qap td (Fin.castAdd n i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hγ := htd.left
    field_simp [hγ]
  have hδ := htd.right
  rw [hpub]
  field_simp [hδ]
  ring

/-- **Exact prover-to-simulator correspondence**: for any satisfied QAP witness `(priv, h)` with
`∀ k, d ≤ k → h.coeff k = 0` and `td.delta ≠ 0`, `prove` with blinding `(r, s)` equals `simProof`
at the affinely shifted scalars `(α + ∑ a_i u_i(τ) + r * δ, β + ∑ a_i v_i(τ) + s * δ)`. -/
theorem prove_setupPK_eq_simProof (qap : QAP q ℓ n) (g₁ : G₁) (g₂ : G₂) {td : Trapdoor q}
    (hδ : td.delta ≠ 0) (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) {h : Polynomial (ZMod q)}
    (hres : qap.residual pub priv = qap.target * h) (hdeg : ∀ k : ℕ, d ≤ k → h.coeff k = 0)
    (r s : ZMod q) :
    prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s =
      simProof qap g₁ g₂ td pub
        (td.alpha + (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.u i).eval td.tau) +
          r * td.delta)
        (td.beta + (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.v i).eval td.tau) +
          s * td.delta) := by
  have hA : (prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s).elemA =
      (td.alpha + (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.u i).eval td.tau) +
        r * td.delta) • g₁ := by
    simp only [prove, setupPK, smul_smul, ← Finset.sum_smul, ← add_smul]
  have hB : (prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s).elemB =
      (td.beta + (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.v i).eval td.tau) +
        s * td.delta) • g₂ := by
    simp only [prove, setupPK, smul_smul, ← Finset.sum_smul, ← add_smul]
  have hC : (prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s).elemC =
      (simProof qap g₁ g₂ td pub
        (td.alpha + (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.u i).eval td.tau) +
          r * td.delta)
        (td.beta + (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.v i).eval td.tau) +
          s * td.delta)).elemC := by
    simp only [prove, setupPK, simProof, smul_smul, ← Finset.sum_smul, ← add_smul]
    congr 1
    have hsplit : ∑ i : Fin (ℓ + n), Fin.append pub priv i * wireCombo qap td i =
        (∑ i : Fin ℓ, pub i * wireCombo qap td (Fin.castAdd n i)) +
          ∑ j : Fin n, priv j * wireCombo qap td (Fin.natAdd ℓ j) := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
    have hfull : ∑ i : Fin (ℓ + n), Fin.append pub priv i * wireCombo qap td i =
        td.beta * (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.u i).eval td.tau) +
        td.alpha * (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.v i).eval td.tau) +
        ∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.w i).eval td.tau := by
      simp only [wireCombo, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hpriv : (∑ j : Fin n, priv j * (wireCombo qap td (Fin.natAdd ℓ j) * td.delta⁻¹)) =
        (∑ j : Fin n, priv j * wireCombo qap td (Fin.natAdd ℓ j)) * td.delta⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hprivVal : ∑ j : Fin n, priv j * wireCombo qap td (Fin.natAdd ℓ j) =
        (td.beta * (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.u i).eval td.tau) +
          td.alpha * (∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.v i).eval td.tau) +
          ∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.w i).eval td.tau) -
        ∑ i : Fin ℓ, pub i * wireCombo qap td (Fin.castAdd n i) :=
      eq_sub_of_add_eq' (hsplit.symm.trans hfull)
    rw [hpriv, hprivVal, sum_coeff_hG1_eq hres hdeg td]
    field_simp [hδ]
    ring
  exact Proof.ext hA hB hC

/-- **Groth16 completeness**: for every valid trapdoor, satisfied QAP witness `(priv, h)` with
`∀ k, d ≤ k → h.coeff k = 0`, and all blinding scalars `r, s : ZMod q`, `prove` passes `verify`. -/
theorem verify_prove (qap : QAP q ℓ n) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) {td : Trapdoor q} (htd : td.Valid) (pub : Fin ℓ → ZMod q)
    (priv : Fin n → ZMod q) {h : Polynomial (ZMod q)}
    (hres : qap.residual pub priv = qap.target * h) (hdeg : ∀ k : ℕ, d ≤ k → h.coeff k = 0)
    (r s : ZMod q) :
    verify pair (setupVK qap pair g₁ g₂ td) pub
      (prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s) := by
  rw [prove_setupPK_eq_simProof qap g₁ g₂ htd.right pub priv hres hdeg r s]
  exact verify_simProof qap pair g₁ g₂ htd pub _ _

/-- **End-to-end R1CS completeness**: every satisfied `m`-constraint R1CS compiles via `toQAP` on
any `m` distinct roots to a Groth16 proof with SRS size `d = m` that passes `verify` for all
blinding scalars `r, s : ZMod q`. -/
theorem exists_proof_of_r1cs_satisfies (inst : R1CS q m ℓ n) {roots : Fin m → ZMod q}
    (hinj : Function.Injective roots) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) {td : Trapdoor q} (htd : td.Valid) (pub : Fin ℓ → ZMod q)
    (priv : Fin n → ZMod q) (hsat : inst.Satisfies pub priv) :
    ∃ h : Polynomial (ZMod q),
      (∀ k : ℕ, m ≤ k → h.coeff k = 0) ∧
      ∀ r s : ZMod q,
        verify pair (setupVK (inst.toQAP roots) pair g₁ g₂ td) pub
          (prove (setupPK (inst.toQAP roots) m g₁ g₂ td) pub priv (fun k => h.coeff k.val)
            r s) := by
  obtain ⟨h, hres⟩ := (inst.toQAP_satisfies_iff hinj pub priv).mpr hsat
  have hdeg := inst.toQAP_quotient_coeff_eq_zero hinj pub priv hres
  exact ⟨h, hdeg, fun r s =>
    verify_prove (inst.toQAP roots) pair g₁ g₂ htd pub priv hres hdeg r s⟩

/-- Real Groth16 proof distribution over independent uniform blinding scalars `(r, s) : ZMod q`. -/
@[expose] noncomputable def proveDist (qap : QAP q ℓ n) (d : ℕ) (g₁ : G₁) (g₂ : G₂)
    (td : Trapdoor q) (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q)
    (h : Polynomial (ZMod q)) : PMF (Proof G₁ G₂) :=
  (PMF.uniformOfFintype (ZMod q)).bind fun r =>
    (PMF.uniformOfFintype (ZMod q)).map fun s =>
      prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s

/-- Simulated Groth16 proof distribution over independent uniform `(aRand, bRand) : ZMod q`. -/
@[expose] noncomputable def simDist (qap : QAP q ℓ n) (g₁ : G₁) (g₂ : G₂) (td : Trapdoor q)
    (pub : Fin ℓ → ZMod q) : PMF (Proof G₁ G₂) :=
  (PMF.uniformOfFintype (ZMod q)).bind fun aRand =>
    (PMF.uniformOfFintype (ZMod q)).map fun bRand =>
      simProof qap g₁ g₂ td pub aRand bRand

/-- **Perfect zero-knowledge simulation (`PMF` equality)**: whenever `td.delta ≠ 0`, `proveDist`
for any valid witness `(priv, h)` with `∀ k, d ≤ k → h.coeff k = 0` is identically distributed to
`simDist`, which depends only on `(qap, g₁, g₂, td, pub)`. -/
theorem proveDist_eq_simDist (qap : QAP q ℓ n) (d : ℕ) (g₁ : G₁) (g₂ : G₂) {td : Trapdoor q}
    (hδ : td.delta ≠ 0) (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) {h : Polynomial (ZMod q)}
    (hres : qap.residual pub priv = qap.target * h) (hdeg : ∀ k : ℕ, d ≤ k → h.coeff k = 0) :
    proveDist qap d g₁ g₂ td pub priv h = simDist qap g₁ g₂ td pub := by
  let eA : ZMod q ≃ ZMod q :=
    (Equiv.mulRight₀ td.delta hδ).trans
      (Equiv.addLeft (td.alpha +
        ∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.u i).eval td.tau))
  let eB : ZMod q ≃ ZMod q :=
    (Equiv.mulRight₀ td.delta hδ).trans
      (Equiv.addLeft (td.beta +
        ∑ i : Fin (ℓ + n), Fin.append pub priv i * (qap.v i).eval td.tau))
  have hpoint : ∀ r s : ZMod q,
      prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s =
        simProof qap g₁ g₂ td pub (eA r) (eB s) := fun r s =>
    prove_setupPK_eq_simProof qap g₁ g₂ hδ pub priv hres hdeg r s
  rw [proveDist, simDist]
  have hstep : ∀ r : ZMod q,
      ((PMF.uniformOfFintype (ZMod q)).map fun s =>
          prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s) =
        ((PMF.uniformOfFintype (ZMod q)).map fun bRand =>
          simProof qap g₁ g₂ td pub (eA r) bRand) := fun r => by
    conv_rhs => rw [← PMF.uniformOfFintype_map_equiv eB, PMF.map_comp]
    exact congrArg (fun f => (PMF.uniformOfFintype (ZMod q)).map f) (funext fun s => hpoint r s)
  calc ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).map fun s =>
            prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s)
      = ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).map fun bRand =>
            simProof qap g₁ g₂ td pub (eA r) bRand) :=
        congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext hstep)
    _ = (((PMF.uniformOfFintype (ZMod q)).map eA).bind fun aRand =>
          (PMF.uniformOfFintype (ZMod q)).map fun bRand =>
            simProof qap g₁ g₂ td pub aRand bRand) := by
        rw [PMF.bind_map]
        rfl
    _ = _ := by rw [PMF.uniformOfFintype_map_equiv eA]

/-- **Perfect witness indistinguishability**: for any two valid witnesses `(priv₁, h₁)` and
`(priv₂, h₂)` of the same public instance `pub` (with `td.delta ≠ 0`), `proveDist` produces the
exact same distribution. -/
theorem proveDist_witnessIndistinguishable (qap : QAP q ℓ n) (d : ℕ) (g₁ : G₁) (g₂ : G₂)
    {td : Trapdoor q} (hδ : td.delta ≠ 0) (pub : Fin ℓ → ZMod q)
    (priv₁ priv₂ : Fin n → ZMod q) {h₁ h₂ : Polynomial (ZMod q)}
    (hres₁ : qap.residual pub priv₁ = qap.target * h₁) (hdeg₁ : ∀ k : ℕ, d ≤ k → h₁.coeff k = 0)
    (hres₂ : qap.residual pub priv₂ = qap.target * h₂) (hdeg₂ : ∀ k : ℕ, d ≤ k → h₂.coeff k = 0) :
    proveDist qap d g₁ g₂ td pub priv₁ h₁ = proveDist qap d g₁ g₂ td pub priv₂ h₂ := by
  rw [proveDist_eq_simDist qap d g₁ g₂ hδ pub priv₁ hres₁ hdeg₁,
    proveDist_eq_simDist qap d g₁ g₂ hδ pub priv₂ hres₂ hdeg₂]

end PrimeSecurity

end Cslib.Crypto.Protocols.Groth16
