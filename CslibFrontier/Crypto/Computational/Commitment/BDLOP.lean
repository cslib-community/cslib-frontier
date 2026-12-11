/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Hermite
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Foundations.Algebra.Negacyclic.Map
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.Vector

import CslibFrontier.Crypto.Computational.SIS.Native
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# BDLOP Lattice Commitments and Algebraic Sigma Relation Proofs

Formalizes the BDLOP (Baum–Damgård–Lyubashevsky–Oechsner–Peikert) commitment scheme over the
negacyclic ring `R_q = ℤ_q[X] / (X^d + 1)` (`Negacyclic (ZMod q) d`), with systematic
Hermite-normal-form keys used uniformly across both binding and hiding:

* `A₁ = [I_{n_b} | A'₁₁ | A'₁₂] = ModuleSIS.hermiteMatrix A₁_right` (`n_b × (n_b + l + k_s)`),
* `A₂ = [0_{l × n_b} | I_l | A₂_right]` (`l × (n_b + l + k_s)`),
* commitment `com = ⟨A₁ · r, A₂ · r + m⟩` (`BDLOPCommitment`).

We prove:

1. **Relaxed-Opening Binding**: deterministic kernel extraction (`bdlop_binding_of_moduleSIS`) and
   a uniform strict-PPT reduction (`bdlopBindingToHermiteSIS`, certified by
   `isPPT_bdlopBindingToHermiteSIS`) bounding `bdlopBindingExperiment` by
   `ModuleSIS.hermiteExperiment` plus `(l * k_s * d) / 2 ^ prec` from modular sampling.
2. **Asymptotic and Concrete Hiding from `DecisionModuleLWEWith`**: under the same systematic key
   distribution, real commitments are computationally indistinguishable from uniform commitments
   (`bdlop_hiding_indistinguishable_uniform`, `bdlop_hiding_indistinguishable`) via the
   uniform strict-PPT word processor `bdlopHidingWordProc`, backed by a concrete Module-LWE game
   hop (`bdlop_hiding_advantage_le_moduleLWE`).
3. **Algebraic Sigma Relation Checks (Non-ZK)**: completeness, 2- or 3-challenge special soundness /
   relaxed extraction, and deterministic algebraic transcript simulation (`bdlopLinSim`,
   `bdlopMulSim`) for exact openings, hidden-message openings, linear relations
   `m₃ = α * m₁ + β * m₂ + γ`, and an auxiliary-commitment masked multiplicative check
   `m₃ = m₁ * m₂` using `com₀` and a single masked scalar `v = (a₂ · y₁)(a₂ · y₂) + a₂ · y₀`.

## Scope

* **No zero-knowledge proof**: this module proves completeness, relaxed soundness extraction, and
  algebraic transcript reconstruction for the sigma verifier equations only. Full statistical or
  computational honest-verifier zero-knowledge (rejection sampling over bounded-norm aborts, and
  hiding of the auxiliary commitment `com₀` in `BDLOPMulCommit`) is outside the scope of this
  module.
* **Binding scope**: `bdlop_binding_succProbability_le_hermiteExperiment` reduces systematic-key
  relaxed binding via an `IsPPT`-certified solver to `ModuleSIS.hermiteExperiment`
  (`CslibFrontier.Crypto.Computational.SIS.Hermite`). `CslibFrontier` currently provides
  asymptotic `ModuleSIS` (`CslibFrontier.Crypto.Computational.SIS.Module`) only for unstructured
  uniform matrices and has no asymptotic Hermite Module-SIS assumption; bridging uniform and
  Hermite `ModuleSIS` requires invertible-subblock probabilities (not proved here).
* **Reference attribution**: `[BaumDLOP2018]` is cited only as background for the commitment and
  masked-product construction; the primary PDF was not locally opened, so no internal theorem,
  section, or lemma locators are attributed here.

## Main definitions

* `Cslib.Crypto.BDLOPKey`, `Cslib.Crypto.BDLOPCommitment`, `Cslib.Crypto.BDLOPRelaxedOpening`,
  `Cslib.Crypto.BDLOPBindingOutput`: BDLOP keys, commitments, relaxed openings, and binding
  adversary outputs.
* `Cslib.Crypto.bdlopCommit`, `Cslib.Crypto.IsBDLOPRelaxedOpening`,
  `Cslib.Crypto.bdlopSystematicKey`, `Cslib.Crypto.bdlopSystematicKeyLaw`: commitment evaluation,
  relaxed opening verification, and shared systematic key distribution.
* `Cslib.Crypto.bdlopBindingExperiment`, `Cslib.Crypto.bdlopBindingToHermiteSIS`,
  `Cslib.Crypto.bdlopHidingGame`, `Cslib.Crypto.bdlopHidingEnsemble`,
  `Cslib.Crypto.bdlopUniformEnsemble`: binding/hiding games and asymptotic ensembles.
* `Cslib.Crypto.BDLOPOpeningVerify`, `Cslib.Crypto.BDLOPHiddenOpeningVerify`,
  `Cslib.Crypto.bdlopAugmentedMatrix`, `Cslib.Crypto.BDLOPLinCommit`,
  `Cslib.Crypto.BDLOPLinVerify`, `Cslib.Crypto.BDLOPMulCommit`, `Cslib.Crypto.BDLOPMulResponse`,
  `Cslib.Crypto.BDLOPMulVerify`, `Cslib.Crypto.bdlopLinSim`, `Cslib.Crypto.bdlopMulSim`: algebraic
  sigma protocol messages, verifiers, and transcript simulators.

## Main results

* `Cslib.Crypto.bdlopCommit_isBDLOPRelaxedOpening`, `Cslib.Crypto.bdlop_binding_of_moduleSIS`,
  `Cslib.Crypto.isPPT_bdlopBindingToHermiteSIS`,
  `Cslib.Crypto.bdlop_binding_succProbability_le_hermiteExperiment`.
* `Cslib.Crypto.bdlop_hiding_advantage_le_moduleLWE`,
  `Cslib.Crypto.bdlop_hiding_indistinguishable_uniform`,
  `Cslib.Crypto.bdlop_hiding_indistinguishable`.
* `Cslib.Crypto.bdlop_openingProof_complete`, `Cslib.Crypto.bdlop_openingProof_specialSound`,
  `Cslib.Crypto.bdlop_hiddenOpeningProof_specialSound`,
  `Cslib.Crypto.bdlop_relaxedOpening_of_augmentedSolution`,
  `Cslib.Crypto.bdlop_linProof_complete`, `Cslib.Crypto.bdlop_linProof_relaxedSound`,
  `Cslib.Crypto.bdlopLinVerify_bdlopLinSim`,
  `Cslib.Crypto.bdlop_mulProof_complete`, `Cslib.Crypto.bdlop_mulProof_relaxedSound`,
  `Cslib.Crypto.bdlopMulVerify_bdlopMulSim`.

## References

Background construction (primary PDF was not locally opened for internal locators):

* [C. Baum, I. Damgård, V. Lyubashevsky, S. Oechsner, and C. Peikert, *More Efficient
  Commitments from Structured Lattice Assumptions*][BaumDLOP2018], SCN 2018.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### Internal Vector Scaling and Cast Helpers -/

private abbrev castPoly {d q : ℕ} (f : Fin d → ℤ) : Negacyclic (ZMod q) d :=
  Negacyclic.castPoly (Negacyclic.ofCoeffs f)

private abbrev castPolyVec {k d q : ℕ} (r : Fin k → Fin d → ℤ) : Fin k → Fin d → ZMod q :=
  fun j i => (r j i : ZMod q)

private def polyScale {k d : ℕ} {R : Type*} [Ring R]
    (f : Fin d → R) (r : Fin k → Fin d → R) : Fin k → Fin d → R :=
  fun j => negacyclicMul f (r j)

private theorem castPoly_coeffs_one {d q : ℕ} :
    castPoly (d := d) (q := q) (1 : Negacyclic ℤ d).coeffs = 1 := by
  ext i
  simp [castPoly, Negacyclic.coeffs_one]

private theorem castPoly_sub {d q : ℕ} (a b : Fin d → ℤ) :
    castPoly (q := q) (a - b) = castPoly a - castPoly b := by
  ext i
  simp [castPoly]

private theorem castPolyVec_add {k d q : ℕ} (a b : Fin k → Fin d → ℤ) :
    castPolyVec (q := q) (a + b) = castPolyVec a + castPolyVec b := by
  funext j i
  simp [castPolyVec]

private theorem castPolyVec_sub {k d q : ℕ} (a b : Fin k → Fin d → ℤ) :
    castPolyVec (q := q) (a - b) = castPolyVec a - castPolyVec b := by
  funext j i
  simp [castPolyVec]

private theorem castPolyVec_polyScale {k d q : ℕ} (f : Fin d → ℤ) (r : Fin k → Fin d → ℤ) :
    castPolyVec (q := q) (polyScale f r) =
      polyScale (castPoly (q := q) f).coeffs (castPolyVec r) := by
  funext j i
  exact congrFun (map_negacyclicMul (Int.castRingHom (ZMod q)) f (r j)) i

@[simp] private theorem polyScale_one {k d : ℕ} {R : Type*} [Ring R] (r : Fin k → Fin d → R) :
    polyScale (1 : Negacyclic R d).coeffs r = r := by
  funext j
  exact Negacyclic.one_negacyclicMul (r j)

private theorem polyScale_sub_left {k d : ℕ} {R : Type*} [Ring R]
    (a b : Fin d → R) (r : Fin k → Fin d → R) :
    polyScale (a - b) r = polyScale a r - polyScale b r := by
  funext j
  exact sub_negacyclicMul a b (r j)

private theorem polyScale_add_right {k d : ℕ} {R : Type*} [Ring R]
    (f : Fin d → R) (r s : Fin k → Fin d → R) :
    polyScale f (r + s) = polyScale f r + polyScale f s := by
  funext j
  exact negacyclicMul_add f (r j) (s j)

private theorem polyScale_comm_apply {k d : ℕ} {R : Type*} [CommRing R]
    (a b : Fin d → R) (r : Fin k → Fin d → R) :
    polyScale a (polyScale b r) = polyScale b (polyScale a r) := by
  funext j
  simp only [polyScale, ← negacyclicMul_assoc, negacyclicMul_comm a b]

private theorem eq_of_polyScale_eq_of_isUnit {k d q : ℕ} {f : Fin d → ZMod q}
    (hf : IsUnit (Negacyclic.ofCoeffs f)) {u v : Fin k → Fin d → ZMod q}
    (h : polyScale f u = polyScale f v) : u = v := by
  funext j
  have hj : Negacyclic.ofCoeffs f * Negacyclic.ofCoeffs (u j) =
      Negacyclic.ofCoeffs f * Negacyclic.ofCoeffs (v j) := by
    simpa only [polyScale, Negacyclic.ofCoeffs_negacyclicMul] using
      congrArg Negacyclic.ofCoeffs (congrFun h j)
  simpa only [Negacyclic.coeffs_ofCoeffs] using congrArg Negacyclic.coeffs (hf.mul_left_cancel hj)

/-! ### BDLOP Key, Commitment, and Relaxed Opening -/

/-- A BDLOP commitment key over `ℤ_q[X] / (X^d + 1)` consists of a binding matrix
`A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q)` and a message-hiding matrix
`A₂ : Matrix (Fin l) (Fin k) (Fin d → ZMod q)`. -/
@[ext]
structure BDLOPKey (d q n_b l k : ℕ) where
  /-- Binding matrix `A₁ ∈ R_q^{n_b × k}`. -/
  A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q)
  /-- Message matrix `A₂ ∈ R_q^{l × k}`. -/
  A₂ : Matrix (Fin l) (Fin k) (Fin d → ZMod q)

/-- A BDLOP commitment `(t₁, t₂) ∈ R_q^{n_b} × R_q^l`. -/
@[ext]
structure BDLOPCommitment (d q n_b l : ℕ) where
  /-- Binding component `t₁ = A₁ · r`. -/
  t₁ : Fin n_b → Fin d → ZMod q
  /-- Message-hiding component `t₂ = A₂ · r + m`. -/
  t₂ : Fin l → Fin d → ZMod q

instance {d q n_b l : ℕ} [NeZero q] : Fintype (BDLOPCommitment d q n_b l) :=
  Fintype.ofEquiv ((Fin n_b → Fin d → ZMod q) × (Fin l → Fin d → ZMod q))
    { toFun := fun ⟨t₁, t₂⟩ => ⟨t₁, t₂⟩
      invFun := fun ⟨t₁, t₂⟩ => (t₁, t₂)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance {d q n_b l : ℕ} : Nonempty (BDLOPCommitment d q n_b l) :=
  ⟨⟨0, 0⟩⟩

/-- A relaxed BDLOP opening `(fBar, r, m)` of a commitment with relaxation factor `fBar`,
integer randomness `r`, and message `m`. -/
@[ext]
structure BDLOPRelaxedOpening (d q n_b l k : ℕ) where
  /-- Integer relaxation polynomial `fBar`. -/
  fBar : Fin d → ℤ
  /-- Opening integer randomness vector `r`. -/
  r : Fin k → Fin d → ℤ
  /-- Committed message vector `m`. -/
  m : Fin l → Fin d → ZMod q

/-- An adversary's attempted binding collision for BDLOP: one commitment and two relaxed openings
`opening₁` and `opening₂`. -/
@[ext]
structure BDLOPBindingOutput (d q n_b l k : ℕ) where
  /-- The commitment opened twice. -/
  com : BDLOPCommitment d q n_b l
  /-- First relaxed opening. -/
  opening₁ : BDLOPRelaxedOpening d q n_b l k
  /-- Second relaxed opening. -/
  opening₂ : BDLOPRelaxedOpening d q n_b l k

/-- Compute the BDLOP commitment `⟨A₁ · r, A₂ · r + m⟩` over `ℤ_q[X] / (X^d + 1)`. -/
@[expose] def bdlopCommit {d q n_b l k : ℕ} (key : BDLOPKey d q n_b l k)
    (r : Fin k → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q) : BDLOPCommitment d q n_b l where
  t₁ := moduleSISMap key.A₁ r
  t₂ := moduleSISMap key.A₂ r + m

/-- A relaxed (weak) BDLOP opening `op = ⟨fBar, r, m⟩` of commitment `com` with bounds
`(B_f, B_open)`: `Negacyclic.castPoly (Negacyclic.ofCoeffs fBar)` is a unit in
`Negacyclic (ZMod q) d`, `‖fBar‖_∞ ≤ B_f`, `‖r‖_∞ ≤ B_open`, `A₁ · r = fBar · com.t₁`, and
`A₂ · r + fBar · m = fBar · com.t₂`. -/
@[expose] def IsBDLOPRelaxedOpening {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (op : BDLOPRelaxedOpening d q n_b l k) (B_f B_open : ℕ) : Prop :=
  IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs op.fBar)) ∧
  (∀ i, |op.fBar i| ≤ B_f) ∧
  (∀ j i, |op.r j i| ≤ B_open) ∧
  moduleSISMap key.A₁ (fun j i => (op.r j i : ZMod q)) =
    (fun i => negacyclicMul (fun t => (op.fBar t : ZMod q)) (com.t₁ i)) ∧
  moduleSISMap key.A₂ (fun j i => (op.r j i : ZMod q)) +
      (fun i => negacyclicMul (fun t => (op.fBar t : ZMod q)) (op.m i)) =
    (fun i => negacyclicMul (fun t => (op.fBar t : ZMod q)) (com.t₂ i))

/-- Every honest BDLOP commitment with short integer randomness `‖r‖_∞ ≤ B_open` admits a relaxed
opening with unit relaxation factor `fBar = 1`. -/
theorem bdlopCommit_isBDLOPRelaxedOpening {d q n_b l k B_f B_open : ℕ}
    (key : BDLOPKey d q n_b l k) (r : Fin k → Fin d → ℤ) (m : Fin l → Fin d → ZMod q)
    (hBf : 1 ≤ B_f) (hr : ∀ j i, |r j i| ≤ B_open) :
    IsBDLOPRelaxedOpening key (bdlopCommit key (fun j i => (r j i : ZMod q)) m)
      ⟨(1 : Negacyclic ℤ d).coeffs, r, m⟩ B_f B_open := by
  have h1 : (fun t : Fin d => ((1 : Negacyclic ℤ d).coeffs t : ZMod q)) =
      (1 : Negacyclic (ZMod q) d).coeffs := by
    funext t
    simp only [Negacyclic.coeffs_one]
    split_ifs <;> simp
  refine ⟨by
      rw [show Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (1 : Negacyclic ℤ d).coeffs) =
        1 from castPoly_coeffs_one]
      exact isUnit_one, fun i => ?_, hr, ?_, ?_⟩
  · simp only [Negacyclic.coeffs_one]
    split_ifs <;> simp
    omega
  · change moduleSISMap key.A₁ (castPolyVec r) =
      polyScale (fun t => ((1 : Negacyclic ℤ d).coeffs t : ZMod q))
        (moduleSISMap key.A₁ (castPolyVec r))
    rw [h1, polyScale_one]
  · change moduleSISMap key.A₂ (castPolyVec r) +
        polyScale (fun t => ((1 : Negacyclic ℤ d).coeffs t : ZMod q)) m =
      polyScale (fun t => ((1 : Negacyclic ℤ d).coeffs t : ZMod q))
        (moduleSISMap key.A₂ (castPolyVec r) + m)
    rw [h1, polyScale_one, polyScale_one]

/-! ### Systematic Keys and Computational Binding to Hermite Module-SIS -/

/-- Systematic BDLOP key with `n_b` binding rows, `l` message rows, and `k = n_b + (l + k_s)`
columns: `A₁ = [I_{n_b} | A₁_right] = ModuleSIS.hermiteMatrix A₁_right` and
`A₂ = [0_{l × n_b} | I_l | A₂_right]`. Both binding and hiding use this key form. -/
@[expose] def bdlopSystematicKey {d q n_b l k_s : ℕ}
    (A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q)) :
    BDLOPKey d q n_b l (n_b + (l + k_s)) where
  A₁ := ModuleSIS.hermiteMatrix A₁_right
  A₂ := fun i => Fin.append 0 (Fin.append
    (fun j => if j = i then (1 : Negacyclic (ZMod q) d).coeffs else 0) (A₂_right i))

/-- Uniform systematic key distribution sampling `A₁_right` and `A₂_right` independently and
uniformly. -/
@[expose] noncomputable def bdlopSystematicKeyLaw (n_b l k_s d q : ℕ) [NeZero q] :
    PMF (BDLOPKey d q n_b l (n_b + (l + k_s))) :=
  (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))).bind fun A₁_right =>
    (PMF.uniformOfFintype (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))).map fun A₂_right =>
      bdlopSystematicKey A₁_right A₂_right

private theorem bdlop_binding_of_isUnit {d q n_b l k B_f B_open : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {f₁ f₂ : Fin d → ℤ} {r₁ r₂ : Fin k → Fin d → ℤ} {m₁ m₂ : Fin l → Fin d → ZMod q}
    (hf₁ : IsUnit (castPoly (q := q) f₁)) (hf₂ : IsUnit (castPoly (q := q) f₂))
    (hbf₁ : ∀ i, |f₁ i| ≤ B_f) (hbf₂ : ∀ i, |f₂ i| ≤ B_f)
    (hbr₁ : ∀ j i, |r₁ j i| ≤ B_open) (hbr₂ : ∀ j i, |r₂ j i| ≤ B_open)
    (hA1₁ : moduleSISMap key.A₁ (castPolyVec r₁) = polyScale (castPoly (q := q) f₁).coeffs com.t₁)
    (hA1₂ : moduleSISMap key.A₁ (castPolyVec r₂) = polyScale (castPoly (q := q) f₂).coeffs com.t₁)
    (hA2₁ : moduleSISMap key.A₂ (castPolyVec r₁) + polyScale (castPoly (q := q) f₁).coeffs m₁ =
      polyScale (castPoly (q := q) f₁).coeffs com.t₂)
    (hA2₂ : moduleSISMap key.A₂ (castPolyVec r₂) + polyScale (castPoly (q := q) f₂).coeffs m₂ =
      polyScale (castPoly (q := q) f₂).coeffs com.t₂)
    (hm : m₁ ≠ m₂) :
    ModuleSIS.IsSolution key.A₁ (2 * d * B_f * B_open) (polyScale f₂ r₁ - polyScale f₁ r₂) := by
  let z : Fin k → Fin d → ℤ := polyScale f₂ r₁ - polyScale f₁ r₂
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hcast : polyScale (castPoly (q := q) f₂).coeffs (castPolyVec r₁) =
        polyScale (castPoly (q := q) f₁).coeffs (castPolyVec r₂) := by
      have h0 : castPolyVec (q := q) (polyScale f₂ r₁ - polyScale f₁ r₂) = 0 := by
        rw [show polyScale f₂ r₁ - polyScale f₁ r₂ = 0 from hz]
        ext j i
        simp [castPolyVec]
      rw [castPolyVec_sub, castPolyVec_polyScale, castPolyVec_polyScale] at h0
      exact sub_eq_zero.mp h0
    have hmap : polyScale (castPoly (q := q) f₂).coeffs (moduleSISMap key.A₂ (castPolyVec r₁)) =
        polyScale (castPoly (q := q) f₁).coeffs (moduleSISMap key.A₂ (castPolyVec r₂)) := by
      rw [show polyScale (castPoly (q := q) f₂).coeffs (moduleSISMap key.A₂ (castPolyVec r₁)) =
          moduleSISMap key.A₂ (polyScale (castPoly (q := q) f₂).coeffs (castPolyVec r₁)) from
          (moduleSISMap_negacyclicMul key.A₂ _ _).symm,
        show polyScale (castPoly (q := q) f₁).coeffs (moduleSISMap key.A₂ (castPolyVec r₂)) =
          moduleSISMap key.A₂ (polyScale (castPoly (q := q) f₁).coeffs (castPolyVec r₂)) from
          (moduleSISMap_negacyclicMul key.A₂ _ _).symm, hcast]
    have h1 := congrArg (polyScale (castPoly (q := q) f₂).coeffs) hA2₁
    have h2 := congrArg (polyScale (castPoly (q := q) f₁).coeffs) hA2₂
    simp only [polyScale_add_right] at h1 h2
    rw [polyScale_comm_apply (castPoly (q := q) f₂).coeffs (castPoly (q := q) f₁).coeffs com.t₂,
      ← h2, hmap] at h1
    have hprod : polyScale (castPoly (q := q) f₂).coeffs
          (polyScale (castPoly (q := q) f₁).coeffs m₁) =
        polyScale (castPoly (q := q) f₂).coeffs
          (polyScale (castPoly (q := q) f₁).coeffs m₂) := by
      rw [polyScale_comm_apply (castPoly (q := q) f₂).coeffs (castPoly (q := q) f₁).coeffs m₂]
      exact add_left_cancel h1
    exact hm (eq_of_polyScale_eq_of_isUnit (by simpa using hf₁)
      (eq_of_polyScale_eq_of_isUnit (by simpa using hf₂) hprod))
  · intro j i
    calc |negacyclicMul f₂ (r₁ j) i - negacyclicMul f₁ (r₂ j) i|
        ≤ |negacyclicMul f₂ (r₁ j) i| + |negacyclicMul f₁ (r₂ j) i| := abs_sub _ _
      _ ≤ (d : ℤ) * B_f * B_open + (d : ℤ) * B_f * B_open :=
          add_le_add (abs_negacyclicMul_le hbf₂ (hbr₁ j) i) (abs_negacyclicMul_le hbf₁ (hbr₂ j) i)
      _ = ((2 * d * B_f * B_open : ℕ) : ℤ) := by push_cast; ring
  · change moduleSISMap key.A₁ (castPolyVec (polyScale f₂ r₁ - polyScale f₁ r₂)) = 0
    rw [castPolyVec_sub, castPolyVec_polyScale, castPolyVec_polyScale, moduleSISMap_sub,
      show moduleSISMap key.A₁ (polyScale (castPoly (q := q) f₂).coeffs (castPolyVec r₁)) =
        polyScale (castPoly (q := q) f₂).coeffs (moduleSISMap key.A₁ (castPolyVec r₁)) from by
        unfold polyScale; exact moduleSISMap_negacyclicMul key.A₁ _ _,
      show moduleSISMap key.A₁ (polyScale (castPoly (q := q) f₁).coeffs (castPolyVec r₂)) =
        polyScale (castPoly (q := q) f₁).coeffs (moduleSISMap key.A₁ (castPolyVec r₂)) from by
        unfold polyScale; exact moduleSISMap_negacyclicMul key.A₁ _ _,
      hA1₁, hA1₂, polyScale_comm_apply, sub_self]

/-- **BDLOP Relaxed-Opening Binding from `ModuleSIS.IsSolution`**: any commitment `com` admitting
two valid relaxed openings `op₁, op₂` with `op₁.m ≠ op₂.m` produces a non-zero `ModuleSIS` kernel
solution `z = f₂ · r₁ - f₁ · r₂` for `key.A₁` of infinity norm at most `2 * d * B_f * B_open`. -/
theorem bdlop_binding_of_moduleSIS {d q n_b l k B_f B_open : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {op₁ op₂ : BDLOPRelaxedOpening d q n_b l k}
    (ho₁ : IsBDLOPRelaxedOpening key com op₁ B_f B_open)
    (ho₂ : IsBDLOPRelaxedOpening key com op₂ B_f B_open)
    (hm : op₁.m ≠ op₂.m) :
    ModuleSIS.IsSolution key.A₁ (2 * d * B_f * B_open)
      (fun j => negacyclicMul op₂.fBar (op₁.r j) - negacyclicMul op₁.fBar (op₂.r j)) :=
  bdlop_binding_of_isUnit key com ho₁.1 ho₂.1 ho₁.2.1 ho₂.2.1 ho₁.2.2.1 ho₂.2.2.1
    ho₁.2.2.2.1 ho₂.2.2.2.1 ho₁.2.2.2.2 ho₂.2.2.2.2 hm

/-- Canonical prefix-free encoding of a BDLOP commitment `⟨t₁, t₂⟩`. -/
@[expose] def encodeBDLOPCom {d q n_b l : ℕ} (com : BDLOPCommitment d q n_b l) : List Bool :=
  encProd (encList (encList encNat)) (encList (encList encNat))
    (List.ofFn fun j => List.ofFn fun i => (com.t₁ j i).val,
     List.ofFn fun j => List.ofFn fun i => (com.t₂ j i).val)

private theorem polyVecOfFn_injective {m d q : ℕ} [NeZero q] :
    Function.Injective (fun v : Fin m → Fin d → ZMod q =>
      List.ofFn fun j => List.ofFn fun i => (v j i).val) := by
  intro u v huv
  funext j i
  have hj := congrFun (List.ofFn_injective huv) j
  exact ZMod.val_injective q (congrFun (List.ofFn_injective hj) i)

theorem encodeBDLOPCom_injective {d q n_b l : ℕ} [NeZero q] :
    Function.Injective (encodeBDLOPCom (d := d) (q := q) (n_b := n_b) (l := l)) := by
  rintro ⟨t₁, t₂⟩ ⟨t₁', t₂'⟩ h
  simp only [encodeBDLOPCom, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  rw [polyVecOfFn_injective h.1, polyVecOfFn_injective h.2]

/-- Canonical prefix-free encoding of a BDLOP key `⟨A₁, A₂⟩`. -/
@[expose] def encodeBDLOPKey {d q n_b l k : ℕ} (key : BDLOPKey d q n_b l k) : List Bool :=
  encProd encBits encBits (ModuleSIS.encodeMatrix key.A₁, ModuleSIS.encodeMatrix key.A₂)

theorem encodeBDLOPKey_injective {d q n_b l k : ℕ} [NeZero q] :
    Function.Injective (encodeBDLOPKey (d := d) (q := q) (n_b := n_b) (l := l) (k := k)) := by
  rintro ⟨A₁, A₂⟩ ⟨A₁', A₂'⟩ h
  simp only [encodeBDLOPKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  rw [ModuleSIS.encodeMatrix_injective h.1, ModuleSIS.encodeMatrix_injective h.2]

/-- Canonical prefix-free encoding of a `BDLOPRelaxedOpening`. -/
@[expose] def encodeBDLOPRelaxedOpening {d q n_b l k : ℕ}
    (op : BDLOPRelaxedOpening d q n_b l k) : List Bool :=
  encProd (encList encIntBin) (encProd (encList (encList encIntBin)) (encList (encList encNat)))
    (List.ofFn op.fBar, List.ofFn fun j => List.ofFn (op.r j),
      List.ofFn fun j => List.ofFn fun i => (op.m j i).val)

/-- Canonical prefix-free encoding of a `BDLOPBindingOutput`. -/
@[expose] def encodeBDLOPBindingOutput {d q n_b l k : ℕ}
    (out : BDLOPBindingOutput d q n_b l k) : List Bool :=
  encProd encBits (encProd encBits encBits)
    (encodeBDLOPCom out.com, encodeBDLOPRelaxedOpening out.opening₁,
      encodeBDLOPRelaxedOpening out.opening₂)

/-- `ModuleSISParams` matching the Hermite binding problem of systematic BDLOP keys at schedules
`(n_b, l, k_s, d, q, β_f, β_r)`: `n_b κ × (l κ + k_s κ)` over `ℤ_{q κ}[X]/(X^{d κ} + 1)` with
norm bound `2 * d κ * β_f κ * β_r κ`. -/
@[expose] def bdlopSISParams (n_b l k_s d q β_f β_r : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ)) :
    ModuleSISParams where
  n := d
  d := n_b
  k κ := l κ + k_s κ
  q := q
  β κ := 2 * d κ * β_f κ * β_r κ
  hq := hq

/-- Input to a BDLOP binding adversary over parameter schedules `(n_b, l, k_s, d, q)`. -/
structure BDLOPBindingInput (n_b l k_s d q : ℕ → ℕ) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Commitment key at `secParam`. -/
  key : BDLOPKey (d secParam) (q secParam) (n_b secParam) (l secParam)
    (n_b secParam + (l secParam + k_s secParam))

/-- Word layout `(κ, encodeBDLOPKey key)` of a BDLOP binding input. -/
@[expose] def BDLOPBindingInput.words {n_b l k_s d q : ℕ → ℕ}
    (x : BDLOPBindingInput n_b l k_s d q) : ℕ × List Bool :=
  (x.secParam, encodeBDLOPKey x.key)

theorem BDLOPBindingInput.words_injective {n_b l k_s d q : ℕ → ℕ} [∀ κ, NeZero (q κ)] :
    Function.Injective (BDLOPBindingInput.words (n_b := n_b) (l := l) (k_s := k_s) (d := d)
      (q := q)) := by
  rintro ⟨κ, key⟩ ⟨κ', key'⟩ h
  simp only [BDLOPBindingInput.words, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [encodeBDLOPKey_injective h]

/-- Canonical framing of `BDLOPBindingInput` matching `ModuleSISParams.encInput`. -/
@[expose] def BDLOPBindingInput.encInput (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    BDLOPBindingInput n_b l k_s d q ↪ List Bool :=
  (⟨BDLOPBindingInput.words, BDLOPBindingInput.words_injective⟩ :
    BDLOPBindingInput n_b l k_s d q ↪ _).trans (encProd encUnary encBits)

/-- Family-indexed BDLOP relaxed-binding adversary against systematic keys. -/
abbrev BDLOPBindingAdversary (n_b l k_s d q : ℕ → ℕ) : Type :=
  (κ : ℕ) → BDLOPKey (d κ) (q κ) (n_b κ) (l κ) (n_b κ + (l κ + k_s κ)) →
    ProbComp (BDLOPBindingOutput (d κ) (q κ) (n_b κ) (l κ) (n_b κ + (l κ + k_s κ)))

/-- Uniform strict-PPT efficiency predicate for a BDLOP binding adversary. -/
def BDLOPBindingAdversary.IsPPT {n_b l k_s d q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (𝒜 : BDLOPBindingAdversary n_b l k_s d q) : Prop :=
  IsPPTOn (BDLOPBindingInput.encInput n_b l k_s d q) encBits fun x =>
    encodeBDLOPBindingOutput <$> 𝒜 x.secParam x.key

/-- Fixed-parameter BDLOP relaxed-binding experiment under systematic keys: draw uniform
`A₁_right` and `A₂_right`, pass `bdlopSystematicKey A₁_right A₂_right` to `𝒜`, and accept when the
output contains two valid relaxed openings of `out.com` to distinct messages `m₁ ≠ m₂`. -/
@[expose] noncomputable def bdlopBindingExperiment {d q n_b l k_s : ℕ} [NeZero q]
    (β_f β_r : ℕ)
    (𝒜 : BDLOPKey d q n_b l (n_b + (l + k_s)) →
      ProbComp (BDLOPBindingOutput d q n_b l (n_b + (l + k_s)))) : ProbComp Bool :=
  open Classical in do
  let A₁_right ← ProbComp.uniform (Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
  let A₂_right ← ProbComp.uniform (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))
  let key := bdlopSystematicKey A₁_right A₂_right
  let out ← 𝒜 key
  return decide (out.opening₁.m ≠ out.opening₂.m ∧
    IsBDLOPRelaxedOpening key out.com out.opening₁ β_f β_r ∧
    IsBDLOPRelaxedOpening key out.com out.opening₂ β_f β_r)

/-- Modular matrix sampler drawing independent entries via `ProbComp.sampleModNat width q`. -/
@[expose] noncomputable def sampleModMatrix (rows cols deg width q : ℕ) :
    ProbComp (Matrix (Fin rows) (Fin cols) (Fin deg → ZMod q)) :=
  OracleComp.replicateFin rows (OracleComp.replicateFin cols
    (OracleComp.replicateFin deg ((Nat.cast : ℕ → ZMod q) <$> ProbComp.sampleModNat width q)))

private theorem eval_sampleModMatrix (rows cols deg width q : ℕ) [NeZero q] :
    ProbComp.eval (sampleModMatrix rows cols deg width q) =
      (PMF.pi fun _ : Fin rows => PMF.pi fun _ : Fin cols => PMF.pi fun _ : Fin deg =>
        (ProbComp.eval (ProbComp.sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)) := by
  change ProbComp.eval (OracleComp.replicateFin rows (OracleComp.replicateFin cols
      (OracleComp.replicateFin deg ((Nat.cast : ℕ → ZMod q) <$> ProbComp.sampleModNat width q)))) =
    _
  rw [ProbComp.eval_replicateFin]
  refine congrArg Probability.PMF.pi (funext fun _ => ?_)
  rw [ProbComp.eval_replicateFin]
  refine congrArg Probability.PMF.pi (funext fun _ => ?_)
  rw [ProbComp.eval_replicateFin]
  exact congrArg Probability.PMF.pi (funext fun _ => ProbComp.eval_map _ _)

/-- Certified Hermite Module-SIS reduction from a systematic BDLOP binding adversary `𝒜`:
on Hermite right block `A₁_right`, sample `A₂_right` via `ProbComp.sampleModNat ((q κ).size +
prec κ) (q κ)`, run `𝒜` on `bdlopSystematicKey A₁_right A₂_right`, and return
`f₂ · r₁ - f₁ · r₂`. -/
@[expose] noncomputable def bdlopBindingToHermiteSIS
    (n_b l k_s d q prec : ℕ → ℕ)
    (𝒜 : BDLOPBindingAdversary n_b l k_s d q)
    (κ : ℕ) (A₁_right : Matrix (Fin (n_b κ)) (Fin (l κ + k_s κ)) (Fin (d κ) → ZMod (q κ))) :
    ProbComp (Fin (n_b κ + (l κ + k_s κ)) → Fin (d κ) → ℤ) := do
  let A₂_right ← sampleModMatrix (l κ) (k_s κ) (d κ) ((q κ).size + prec κ) (q κ)
  let out ← 𝒜 κ (bdlopSystematicKey A₁_right A₂_right)
  return fun j => negacyclicMul out.opening₂.fBar (out.opening₁.r j) -
    negacyclicMul out.opening₁.fBar (out.opening₂.r j)

private def unitPolyResidues (d q : ℕ) : List ℕ :=
  (List.range d).map fun t => if t = 0 then 1 % q else 0

private def zeroPolyResidues (d : ℕ) : List ℕ :=
  List.replicate d 0

private def hermiteResidues (n_b d q : ℕ) (R : List (List (List ℕ))) :
    List (List (List ℕ)) :=
  (List.range n_b).map fun i =>
    ((List.range n_b).map fun j =>
      if j = i then unitPolyResidues d q else zeroPolyResidues d) ++ R.getD i []

private def a2Residues (n_b l d q : ℕ) (R : List (List (List ℕ))) :
    List (List (List ℕ)) :=
  (List.range l).map fun i =>
    List.replicate n_b (zeroPolyResidues d) ++
    ((List.range l).map fun j =>
      if j = i then unitPolyResidues d q else zeroPolyResidues d) ++
    R.getD i []

private theorem polyResidues_unit {d q : ℕ} :
    polyResidues ((1 : Negacyclic (ZMod q) d).coeffs) = unitPolyResidues d q := by
  apply List.ext_getElem (by simp [polyResidues, unitPolyResidues]) fun t ht _ => ?_
  have htd : t < d := by simpa [polyResidues] using ht
  simp only [polyResidues, List.getElem_ofFn, Negacyclic.coeffs_one, unitPolyResidues,
    List.getElem_map, List.getElem_range]
  split_ifs with h
  · simp [ZMod.val_one_eq_one_mod]
  · simp

private theorem polyResidues_zero {d q : ℕ} :
    polyResidues (0 : Fin d → ZMod q) = zeroPolyResidues d := by
  apply List.ext_getElem (by simp [polyResidues, zeroPolyResidues]) fun t ht _ => ?_
  simp [polyResidues, zeroPolyResidues]

private theorem hermiteResidues_eq {n_b k d q : ℕ}
    (A : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q)) :
    hermiteResidues n_b d q (List.ofFn fun i => polyVecResidues (A i)) =
      List.ofFn fun i => polyVecResidues (ModuleSIS.hermiteMatrix A i) := by
  apply List.ext_getElem (by simp [hermiteResidues]) fun i hi _ => ?_
  have hin : i < n_b := by simpa [hermiteResidues] using hi
  simp only [hermiteResidues, List.getElem_map, List.getElem_range, ModuleSIS.hermiteMatrix,
    polyVecResidues, List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hin,
    dite_true, Option.getD_some]
  apply List.ext_getElem (by simp) fun j hj _ => ?_
  have hjb : j < n_b + k := by simpa using hj
  simp only [List.getElem_append, List.length_map, List.length_range, List.getElem_ofFn]
  split_ifs with hlt
  · simp only [List.getElem_map, List.getElem_range]
    rw [show (⟨j, hjb⟩ : Fin (n_b + k)) = Fin.castAdd k ⟨j, hlt⟩ by ext; rfl, Fin.append_left]
    by_cases hj_i : j = i
    · simp [hj_i, polyResidues_unit]
    · simp [hj_i, Fin.ext_iff, polyResidues_zero]
  · have hjk : j - n_b < k := by omega
    rw [show (⟨j, hjb⟩ : Fin (n_b + k)) = Fin.natAdd n_b ⟨j - n_b, hjk⟩ by ext; simp; omega,
      Fin.append_right]

private theorem a2Residues_eq {n_b l k_s d q : ℕ}
    (A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q)) :
    a2Residues n_b l d q (List.ofFn fun i => polyVecResidues (A₂_right i)) =
      List.ofFn fun i => polyVecResidues ((bdlopSystematicKey A₁_right A₂_right).A₂ i) := by
  apply List.ext_getElem (by simp [a2Residues]) fun i hi _ => ?_
  have hil : i < l := by simpa [a2Residues] using hi
  simp only [a2Residues, List.getElem_map, List.getElem_range, bdlopSystematicKey, polyVecResidues,
    List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hil, dite_true,
    Option.getD_some, List.append_assoc]
  apply List.ext_getElem (by simp) fun j hj _ => ?_
  have hjb : j < n_b + (l + k_s) := by simpa using hj
  simp only [List.getElem_append, List.length_replicate, List.length_map, List.length_range,
    List.getElem_ofFn]
  split_ifs with h1 h2
  · rw [show (⟨j, hjb⟩ : Fin (n_b + (l + k_s))) = Fin.castAdd (l + k_s) ⟨j, h1⟩ by ext; rfl,
      Fin.append_left]
    simp [polyResidues_zero]
  · have hjl : j - n_b < l := by omega
    simp only [List.getElem_map, List.getElem_range]
    rw [show (⟨j, hjb⟩ : Fin (n_b + (l + k_s))) =
        Fin.natAdd n_b (Fin.castAdd k_s ⟨j - n_b, hjl⟩) by ext; simp; omega,
      Fin.append_right, Fin.append_left]
    by_cases hj_i : j - n_b = i
    · simp [hj_i, polyResidues_unit]
    · simp [hj_i, Fin.ext_iff, polyResidues_zero]
  · have hjk : j - n_b - l < k_s := by omega
    rw [show (⟨j, hjb⟩ : Fin (n_b + (l + k_s))) =
        Fin.natAdd n_b (Fin.natAdd l ⟨j - n_b - l, hjk⟩) by ext; simp; omega,
      Fin.append_right, Fin.append_right]

@[fun_prop]
private theorem computableInPolyTime_unitPolyResidues {α : Type} {encIn : α ↪ List Bool}
    {d q : α → ℕ} (hd : ComputableInPolyTime d encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun x => unitPolyResidues (d x) (q x)) encIn (encList encNat) := by
  realize_ppt [unitPolyResidues]

@[fun_prop]
private theorem computableInPolyTime_hermiteResidues {α : Type} {encIn : α ↪ List Bool}
    {n_b d q : α → ℕ} {R : α → List (List (List ℕ))}
    (hn : ComputableInPolyTime n_b encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hR : ComputableInPolyTime R encIn (encList encPolyVecResidues)) :
    ComputableInPolyTime (fun x => hermiteResidues (n_b x) (d x) (q x) (R x)) encIn
      (encList encPolyVecResidues) := by
  realize_ppt [hermiteResidues, zeroPolyResidues]

@[fun_prop]
private theorem computableInPolyTime_a2Residues {α : Type} {encIn : α ↪ List Bool}
    {n_b l d q : α → ℕ} {R : α → List (List (List ℕ))}
    (hn : ComputableInPolyTime n_b encIn encUnary)
    (hl : ComputableInPolyTime l encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hR : ComputableInPolyTime R encIn (encList encPolyVecResidues)) :
    ComputableInPolyTime (fun x => a2Residues (n_b x) (l x) (d x) (q x) (R x)) encIn
      (encList encPolyVecResidues) := by
  realize_ppt [a2Residues, zeroPolyResidues]

private def extractBindingDiffWord (k d : ℕ) (outWord : List Bool) : List Bool :=
  let opDec := Decoder.pair (Decoder.list Decoder.intBin)
    (Decoder.pair (Decoder.list (Decoder.list Decoder.intBin))
      (Decoder.list (Decoder.list Decoder.nat)))
  let outer := (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).decode outWord
  let o₁ := opDec.decode outer.2.1
  let o₂ := opDec.decode outer.2.2
  let flat := ((List.range k).map fun j =>
    let p₁ := mulZJet (2 * d) (o₂.1.take d) ((o₁.2.1.getD j []).take d)
    let p₂ := mulZJet (2 * d) (o₁.1.take d) ((o₂.2.1.getD j []).take d)
    (List.range d).map fun t => (p₁.getD t 0 - p₁.getD (d + t) 0) -
      (p₂.getD t 0 - p₂.getD (d + t) 0)).flatten
  encList encIntBin flat

private theorem mulZJet_sub_eq_negacyclicMul {d : ℕ} (a b : Fin d → ℤ) (t : Fin d) :
    let p := mulZJet (2 * d) (List.ofFn a) (List.ofFn b)
    p.getD t.val 0 - p.getD (d + t.val) 0 = negacyclicMul a b t := by
  dsimp only
  rw [← _root_.Polynomial.coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    ← _root_.Polynomial.coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    ← negacyclicMul_eq_coeff_mul a b t]

private theorem flatten_ofFn_diff {k d : ℕ} (z : Fin k → Fin d → ℤ) :
    (List.ofFn fun j : Fin k => List.ofFn fun t : Fin d => z j t).flatten =
      List.ofFn (flattenPolyVec z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, ih (fun j => z j.succ)]
    apply List.ext_getElem (by simp; ring) fun c hc _ => ?_
    have hcd : c < (k + 1) * d := by simpa [Nat.succ_mul, add_comm] using hc
    rw [List.getElem_append]
    split_ifs with hl
    · have hlt : c < d := by simpa using hl
      have hfst : (finProdFinEquiv.symm ⟨c, hcd⟩).1 = 0 := by
        ext; simp [finProdFinEquiv, Nat.div_eq_of_lt hlt]
      have hsnd : (finProdFinEquiv.symm ⟨c, hcd⟩).2 = ⟨c, hlt⟩ := by
        ext; simp [finProdFinEquiv, Nat.mod_eq_of_lt hlt]
      simp only [List.getElem_ofFn, flattenPolyVec]
      change z 0 ⟨c, hlt⟩ = z (finProdFinEquiv.symm ⟨c, hcd⟩).1 (finProdFinEquiv.symm ⟨c, hcd⟩).2
      rw [hfst, hsnd]
    · have hge : d ≤ c := by simpa using hl
      have hd0 : 0 < d := Nat.pos_of_ne_zero fun hd => by simp [hd] at hcd
      have hcd' : c - d < k * d :=
        Nat.sub_lt_left_of_lt_add hge (by simpa [Nat.succ_mul, add_comm] using hcd)
      have hfst : (finProdFinEquiv.symm ⟨c - d, hcd'⟩).1.succ =
          (finProdFinEquiv.symm ⟨c, hcd⟩).1 := by
        ext; simp only [finProdFinEquiv_symm_apply, Fin.val_succ, Fin.coe_divNat]
        rw [← Nat.add_div_right _ hd0, Nat.sub_add_cancel hge]
      have hsnd : (finProdFinEquiv.symm ⟨c - d, hcd'⟩).2 =
          (finProdFinEquiv.symm ⟨c, hcd⟩).2 := by
        ext; simp only [finProdFinEquiv_symm_apply, Fin.coe_modNat]
        rw [← Nat.add_mod_right (c - d) d, Nat.sub_add_cancel hge]
      simp only [List.getElem_ofFn, List.length_ofFn, flattenPolyVec]
      change z (finProdFinEquiv.symm ⟨c - d, hcd'⟩).1.succ
          (finProdFinEquiv.symm ⟨c - d, hcd'⟩).2 =
        z (finProdFinEquiv.symm ⟨c, hcd⟩).1 (finProdFinEquiv.symm ⟨c, hcd⟩).2
      rw [hfst, hsnd]

private theorem extractBindingDiffWord_encode {d q n_b l k : ℕ}
    (out : BDLOPBindingOutput d q n_b l k) :
    extractBindingDiffWord k d (encodeBDLOPBindingOutput out) =
      ModuleSIS.encodeVec (fun j => negacyclicMul out.opening₂.fBar (out.opening₁.r j) -
        negacyclicMul out.opening₁.fBar (out.opening₂.r j)) := by
  unfold extractBindingDiffWord ModuleSIS.encodeVec SIS.encodeVec
  simp only [encodeBDLOPBindingOutput, encodeBDLOPRelaxedOpening, Decoder.decode_enc]
  rw [List.take_of_length_le List.length_ofFn.le, List.take_of_length_le List.length_ofFn.le]
  have hrows : ((List.range k).map fun j =>
      let p₁ := mulZJet (2 * d) (List.ofFn out.opening₂.fBar)
        (((List.ofFn fun j => List.ofFn (out.opening₁.r j)).getD j []).take d)
      let p₂ := mulZJet (2 * d) (List.ofFn out.opening₁.fBar)
        (((List.ofFn fun j => List.ofFn (out.opening₂.r j)).getD j []).take d)
      (List.range d).map fun t => (p₁.getD t 0 - p₁.getD (d + t) 0) -
        (p₂.getD t 0 - p₂.getD (d + t) 0)) =
      List.ofFn fun j : Fin k => List.ofFn fun t : Fin d =>
        negacyclicMul out.opening₂.fBar (out.opening₁.r j) t -
          negacyclicMul out.opening₁.fBar (out.opening₂.r j) t := by
    apply List.ext_getElem (by simp) fun j hj _ => ?_
    have hjk : j < k := by simpa using hj
    apply List.ext_getElem (by simp) fun t ht _ => ?_
    have htd : t < d := by simpa using ht
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjk, dite_true, Option.getD_some,
      List.take_of_length_le List.length_ofFn.le]
    exact congrArg₂ (· - ·) (mulZJet_sub_eq_negacyclicMul _ _ ⟨t, htd⟩)
      (mulZJet_sub_eq_negacyclicMul _ _ ⟨t, htd⟩)
  change encList encIntBin _ = encList encIntBin _
  rw [hrows]
  exact congrArg (encList encIntBin) (flatten_ofFn_diff _)

@[fun_prop]
private theorem computableInPolyTime_extractBindingDiffWord {α : Type} {encIn : α ↪ List Bool}
    {k d : α → ℕ} {w : α → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => extractBindingDiffWord (k x) (d x) (w x)) encIn encBits := by
  have _ : ComputableInPolyTime (fun l : List (List ℤ) => l.flatten)
      (encList (encList encIntBin)) (encList encIntBin) := ComputableInPolyTime.flatten encIntBin
  have _ :=
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).computableInPolyTime
  have _ := (Decoder.pair (Decoder.list Decoder.intBin)
    (Decoder.pair (Decoder.list (Decoder.list Decoder.intBin))
      (Decoder.list (Decoder.list Decoder.nat)))).computableInPolyTime
  realize_ppt [extractBindingDiffWord]

private noncomputable def bdlopBindingSolverWord
    (n_b l k_s d q prec : ℕ → ℕ) (W : ℕ × List Bool → ProbComp (List Bool))
    (κ : ℕ) (matWord : List Bool) : ProbComp (List Bool) :=
  let expand := Classical.choose exists_computableInPolyTime_encodeModuleMatrix
  let A₁_res := ModuleLWE.entryResidues (n_b κ) (l κ + k_s κ) (d κ)
    ((Decoder.list (Decoder.list Decoder.nat)).decode matWord)
  do
    let A₂_list ← OracleComp.replicate (l κ) (OracleComp.replicate (k_s κ)
      (OracleComp.replicate (d κ) (ProbComp.sampleModNat ((q κ).size + prec κ) (q κ))))
    let keyWord := encProd encBits encBits
      (expand ((((n_b κ, n_b κ + (l κ + k_s κ)), d κ), q κ),
        hermiteResidues (n_b κ) (d κ) (q κ) A₁_res),
       expand ((((l κ, n_b κ + (l κ + k_s κ)), d κ), q κ),
        a2Residues (n_b κ) (l κ) (d κ) (q κ) A₂_list))
    let outWord ← W (κ, keyWord)
    return extractBindingDiffWord (n_b κ + (l κ + k_s κ)) (d κ) outWord

private theorem isPPTOn_bdlopBindingSolverWord_words
    (n_b l k_s d q prec : ℕ → ℕ)
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    {W : ℕ × List Bool → ProbComp (List Bool)}
    (hW : IsPPTOn (encProd encUnary encBits) encBits W) :
    IsPPTOn (encProd encUnary encBits) encBits fun x : ℕ × List Bool =>
      bdlopBindingSolverWord n_b l k_s d q prec W x.1 x.2 := by
  have _ := (Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).1
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have hfst : ComputableInPolyTime (fun x : ℕ × List Bool => x.1)
      (encProd encUnary encBits) encUnary := ComputableInPolyTime.fst encUnary encBits
  have hq' : ComputableInPolyTime (fun x : ℕ × List Bool => q x.1)
      (encProd encUnary encBits) encNat := hq_pt.comp' hfst
  have hsize : ComputableInPolyTime (fun x : ℕ × List Bool => (q x.1).size + prec x.1)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hq') (hprec.comp' hfst)
  have _ : IsPPTOn (encProd encUnary encBits) encNat
      (fun x : ℕ × List Bool => ProbComp.sampleModNat ((q x.1).size + prec x.1) (q x.1)) :=
    isPPTOn_sampleModNat hsize hq'
  realize_ppt [bdlopBindingSolverWord]

private theorem isPPTOn_bdlopBindingSolverWord
    (n_b l k_s d q β_f β_r prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    {W : ℕ × List Bool → ProbComp (List Bool)}
    (hW : IsPPTOn (encProd encUnary encBits) encBits W) :
    IsPPTOn (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encBits fun x =>
      bdlopBindingSolverWord n_b l k_s d q prec W x.secParam
        (ModuleSIS.encodeMatrix x.matrix) :=
  (isPPTOn_bdlopBindingSolverWord_words n_b l k_s d q prec hn_b hl hks hd hq_pt hprec hW).preprocess
    (prepare := ModuleSISParams.Input.words) (ComputableInPolyTime.of_eq fun _ => rfl)

private theorem bdlopBindingSolverWord_key_eq
    (n_b l k_s d q : ℕ) [NeZero q]
    (A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q)) :
    let expand := Classical.choose exists_computableInPolyTime_encodeModuleMatrix
    let A₁_res := ModuleLWE.entryResidues n_b (l + k_s) d
      ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix A₁_right))
    let A₂_list := List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A₂_right i j t).val
    encProd encBits encBits
      (expand ((((n_b, n_b + (l + k_s)), d), q), hermiteResidues n_b d q A₁_res),
       expand ((((l, n_b + (l + k_s)), d), q), a2Residues n_b l d q A₂_list)) =
      encodeBDLOPKey (bdlopSystematicKey A₁_right A₂_right) := by
  have hexpand := (Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).2
  dsimp only
  rw [ModuleLWE.entryResidues_encodeMatrix A₁_right, hermiteResidues_eq,
    show (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A₂_right i j t).val) =
      List.ofFn fun i => polyVecResidues (A₂_right i) from rfl,
    a2Residues_eq A₁_right A₂_right]
  dsimp only [polyVecResidues, polyResidues]
  rw [hexpand n_b _ d q (NeZero.pos q), hexpand l _ d q (NeZero.pos q)]
  rfl

/-- **Uniform strict-PPT witness for `bdlopBindingToHermiteSIS`**: whenever the parameter
schedules `n_b, l, k_s, d, prec` (unary) and `q` (binary) are poly-time and `𝒜` is uniform strict
PPT on `(κ, encodeBDLOPKey key)`, `bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜` is strict PPT
on `(bdlopSISParams n_b l k_s d q β_f β_r hq).encInput`. -/
theorem isPPT_bdlopBindingToHermiteSIS
    (n_b l k_s d q β_f β_r prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    {𝒜 : BDLOPBindingAdversary n_b l k_s d q} (h𝒜 : 𝒜.IsPPT) :
    IsPPTOn (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encBits fun x =>
      ModuleSIS.encodeVec <$>
        bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜 x.secParam x.matrix := by
  obtain ⟨W, hW_ppt, hW_eq⟩ := h𝒜.exists_factor (words := encProd encUnary encBits)
    (toWords := BDLOPBindingInput.words) (fun _ => rfl) ComputableInPolyTime.id' (fun _ => rfl)
  refine (isPPTOn_bdlopBindingSolverWord n_b l k_s d q β_f β_r prec hq hn_b hl hks hd hq_pt hprec
    hW_ppt).congr fun x => ?_
  unfold bdlopBindingSolverWord bdlopBindingToHermiteSIS
  let κ := x.secParam
  let A₁m : Matrix (Fin (n_b κ)) (Fin (l κ + k_s κ)) (Fin (d κ) → ZMod (q κ)) := x.matrix
  rw [ProbComp.eval_bind, eval_sampleModNat_coefficients, PMF.bind_map,
    ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind, eval_sampleModMatrix]
  refine congrArg (PMF.bind _) (funext fun A₂ => ?_)
  dsimp only [κ, Function.comp_def]
  let key := bdlopSystematicKey A₁m A₂
  have hkey := bdlopBindingSolverWord_key_eq (n_b κ) (l κ) (k_s κ) (d κ) (q κ) A₁m A₂
  dsimp only at hkey
  rw [show Decoder.nat.list.list.decode (ModuleSIS.encodeMatrix x.matrix) =
      (Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix A₁m) from rfl,
    hkey]
  change ProbComp.eval (W (κ, encodeBDLOPKey key) >>= fun outWord =>
    pure (extractBindingDiffWord (n_b κ + (l κ + k_s κ)) (d κ) outWord)) = _
  rw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind]
  have h𝒜w := congrArg (PMF.map (extractBindingDiffWord (n_b κ + (l κ + k_s κ)) (d κ)))
    (congrArg ProbComp.eval (hW_eq ⟨κ, key⟩))
  dsimp only [BDLOPBindingInput.words] at h𝒜w
  simp only [ProbComp.eval_map, PMF.map_comp, ProbComp.eval_pure, Function.comp_def] at h𝒜w ⊢
  rw [show ((W (κ, encodeBDLOPKey key)).eval.bind fun a =>
      PMF.pure (extractBindingDiffWord (n_b κ + (l κ + k_s κ)) (d κ) a)) =
      PMF.map (extractBindingDiffWord (n_b κ + (l κ + k_s κ)) (d κ))
        (W (κ, encodeBDLOPKey key)).eval from PMF.bind_pure_comp _ _, ← h𝒜w]
  rw [show ((𝒜 κ (bdlopSystematicKey x.matrix A₂)).eval.bind fun out =>
      PMF.map ModuleSIS.encodeVec (PMF.pure fun j =>
        negacyclicMul out.opening₂.fBar (out.opening₁.r j) -
          negacyclicMul out.opening₁.fBar (out.opening₂.r j))) =
      PMF.map (fun out => ModuleSIS.encodeVec fun j =>
        negacyclicMul out.opening₂.fBar (out.opening₁.r j) -
          negacyclicMul out.opening₁.fBar (out.opening₂.r j)) (𝒜 κ key).eval from by
    rw [← PMF.bind_pure_comp]; congr 1; funext out
    rw [← PMF.bind_pure_comp, PMF.pure_bind]; rfl]
  refine congrArg (fun f => PMF.map f (ProbComp.eval (𝒜 κ key))) ?_
  funext out
  exact extractBindingDiffWord_encode out

private theorem bdlop_binding_closeTo_hermite
    (n_b l k_s d q β_f β_r prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (𝒜 : BDLOPBindingAdversary n_b l k_s d q) (κ : ℕ)
    (test : Matrix (Fin (n_b κ)) (Fin (l κ + k_s κ)) (Fin (d κ) → ZMod (q κ)) →
      Matrix (Fin (l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) → Game)
    (htest : ∀ A₁ A₂, test A₁ A₂ =
      (ProbComp.eval (𝒜 κ (bdlopSystematicKey A₁ A₂))).bind fun out =>
        PMF.pure (decide (ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A₁)
          (2 * d κ * β_f κ * β_r κ)
          (fun j => negacyclicMul out.opening₂.fBar (out.opening₁.r j) -
            negacyclicMul out.opening₁.fBar (out.opening₂.r j))))) :
    CloseTo
      ((PMF.uniformOfFintype _).bind fun A₁ => (PMF.uniformOfFintype _).bind fun A₂ =>
        test A₁ A₂)
      (ProbComp.eval (ModuleSIS.hermiteExperiment (2 * d κ * β_f κ * β_r κ)
        (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜 κ)))
      (ENNReal.ofReal (((l κ * k_s κ * d κ : ℕ) : ℝ) / 2 ^ prec κ)) := by
  have hmat := closeTo_uniform_pi_sampleModNat_precision (l κ) (k_s κ) (d κ) (prec κ) (q κ)
  rw [← eval_sampleModMatrix] at hmat
  have hbind : ∀ A₁, CloseTo ((PMF.uniformOfFintype _).bind fun A₂ => test A₁ A₂)
      ((ProbComp.eval (sampleModMatrix (l κ) (k_s κ) (d κ) ((q κ).size + prec κ) (q κ))).bind
        fun A₂ => test A₁ A₂)
      (ENNReal.ofReal (((l κ * k_s κ * d κ : ℕ) : ℝ) / 2 ^ prec κ)) := fun A₁ => by
    refine (hmat.bind_left (fun A₂ => test A₁ A₂)).mono ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    push_cast
    simp only [mul_assoc]
    exact le_rfl
  have heq :
      ((PMF.uniformOfFintype _).bind fun A₁ =>
        (ProbComp.eval (sampleModMatrix (l κ) (k_s κ) (d κ) ((q κ).size + prec κ)
          (q κ))).bind fun A₂ => test A₁ A₂) =
      ProbComp.eval (ModuleSIS.hermiteExperiment (2 * d κ * β_f κ * β_r κ)
        (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜 κ)) := by
    unfold ModuleSIS.hermiteExperiment bdlopBindingToHermiteSIS
    simp only [htest, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
  rw [← heq]
  exact CloseTo.bind_right _ fun A₁ _ => hbind A₁

/-- **Concrete Certified Binding Reduction to Hermite Module-SIS**: for any systematic BDLOP
binding adversary `𝒜`, its binding success probability at `(n_b, l, k_s, d, q, β_f, β_r)` is
bounded by the `ModuleSIS.hermiteExperiment` success probability of the `IsPPT`-certified solver
`bdlopBindingToHermiteSIS` plus `(l * k_s * d) / 2 ^ prec` from `ProbComp.sampleModNat`. -/
theorem bdlop_binding_succProbability_le_hermiteExperiment
    (n_b l k_s d q β_f β_r prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (𝒜 : BDLOPBindingAdversary n_b l k_s d q) (κ : ℕ) :
    Game.succProbability (ProbComp.eval (bdlopBindingExperiment
        (β_f κ) (β_r κ) (𝒜 κ))) ≤
      Game.succProbability (ProbComp.eval (ModuleSIS.hermiteExperiment
        (2 * d κ * β_f κ * β_r κ) (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜 κ))) +
        ((l κ * k_s κ * d κ : ℕ) : ℝ≥0) / 2 ^ prec κ := by
  let test : Matrix (Fin (n_b κ)) (Fin (l κ + k_s κ)) (Fin (d κ) → ZMod (q κ)) →
      Matrix (Fin (l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) → Game := fun A₁ A₂ =>
    (ProbComp.eval (𝒜 κ (bdlopSystematicKey A₁ A₂))).bind fun out =>
      PMF.pure (decide (ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A₁)
        (2 * d κ * β_f κ * β_r κ)
        (fun j => negacyclicMul out.opening₂.fBar (out.opening₁.r j) -
          negacyclicMul out.opening₁.fBar (out.opening₂.r j))))
  have hmono :
      Game.succProbability (ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ) (𝒜 κ))) ≤
      Game.succProbability ((PMF.uniformOfFintype _).bind fun A₁ =>
        (PMF.uniformOfFintype _).bind fun A₂ => test A₁ A₂) := by
    apply Game.succProbability_mono
    unfold bdlopBindingExperiment
    simp only [test, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun A₁ _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun A₂ _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
    simp only [PMF.pure_apply]
    split_ifs with hw hs
    · exact le_rfl
    · exfalso
      rw [eq_comm] at hw hs
      simp only [decide_eq_true_eq] at hw hs
      exact hs (bdlop_binding_of_moduleSIS (bdlopSystematicKey A₁ A₂) out.com hw.2.1 hw.2.2 hw.1)
    · exact zero_le
    · exact le_rfl
  have hp := (bdlop_binding_closeTo_hermite n_b l k_s d q β_f β_r prec hq 𝒜 κ test
      fun _ _ => rfl).abs_toReal_sub_le (by positivity) {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at hp
  have hadv : Game.advantage
      ((PMF.uniformOfFintype _).bind fun A₁ => (PMF.uniformOfFintype _).bind fun A₂ => test A₁ A₂)
      (ProbComp.eval (ModuleSIS.hermiteExperiment (2 * d κ * β_f κ * β_r κ)
        (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜 κ))) ≤
      ((l κ * k_s κ * d κ : ℕ) : ℝ≥0) / 2 ^ prec κ := by
    rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
      Game.coe_succProbability]
    push_cast
    simpa only [Nat.cast_mul, mul_assoc] using hp
  exact hmono.trans (Game.succProbability_le_add_of_advantage_le hadv)

/-! ### Computational Hiding from Decision Module-LWE -/

/-- BDLOP computational hiding game under the systematic key distribution `bdlopSystematicKeyLaw`:
draw uniform `(A₁_right, A₂_right)`, build `key = bdlopSystematicKey A₁_right A₂_right`, draw
randomness `(r₁, r₂, r₃)` from `(r₁Law, r₂Law, r₃Law)`, and run `D` on `(key, commit key r m)`. -/
@[expose] noncomputable def bdlopHidingGame {n_b l k_s d q : ℕ} [NeZero q]
    (r₁Law : PMF (Fin n_b → Fin d → ZMod q))
    (r₂Law : PMF (Fin l → Fin d → ZMod q))
    (r₃Law : PMF (Fin k_s → Fin d → ZMod q))
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + (l + k_s)) × BDLOPCommitment d q n_b l → ProbComp Bool) :
    Game :=
  (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))).bind
    fun A₁_right =>
      (PMF.uniformOfFintype (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))).bind fun A₂_right =>
        r₁Law.bind fun r₁ =>
          r₂Law.bind fun r₂ =>
            r₃Law.bind fun r₃ =>
              let key := bdlopSystematicKey A₁_right A₂_right
              ProbComp.eval (D (key, bdlopCommit key (Fin.append r₁ (Fin.append r₂ r₃)) m))

/-- Ideal uniform BDLOP hiding game under the same systematic key distribution: uniform
`(A₁_right, A₂_right)` and an independent uniform commitment `com : BDLOPCommitment`. -/
@[expose] noncomputable def bdlopUniformGame {n_b l k_s d q : ℕ} [NeZero q]
    (D : BDLOPKey d q n_b l (n_b + (l + k_s)) × BDLOPCommitment d q n_b l → ProbComp Bool) :
    Game :=
  (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))).bind
    fun A₁_right =>
      (PMF.uniformOfFintype (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))).bind fun A₂_right =>
        (PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).bind fun com =>
          ProbComp.eval (D (bdlopSystematicKey A₁_right A₂_right, com))

/-- Module-polynomial matrix product `(M ⬝ N) i k = ∑ j, negacyclicMul (M i j) (N j k)`. -/
@[expose] def polyMatMul {n_b l k_s d : ℕ} {R : Type*} [Ring R]
    (M : Matrix (Fin n_b) (Fin l) (Fin d → R))
    (N : Matrix (Fin l) (Fin k_s) (Fin d → R)) : Matrix (Fin n_b) (Fin k_s) (Fin d → R) :=
  fun i k => ∑ j : Fin l, negacyclicMul (M i j) (N j k)

private theorem moduleSISMap_polyMatMul {n_b l k_s d q : ℕ}
    (M : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (N : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))
    (s : Fin k_s → Fin d → ZMod q) :
    moduleSISMap (polyMatMul M N) s = moduleSISMap M (moduleSISMap N s) := by
  funext i
  simp only [moduleSISMap, polyMatMul, sum_negacyclicMul, negacyclicMul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact negacyclicMul_assoc (M i j) (N j k) (s k)

/-- Joint BDLOP error distribution appending `r₁` (`n_b` rows) and `r₂` (`l` rows). -/
@[expose] noncomputable def bdlopCombineError {n_b l d q : ℕ}
    (r₁Law : PMF (Fin n_b → Fin d → ZMod q))
    (r₂Law : PMF (Fin l → Fin d → ZMod q)) : PMF (Fin (n_b + l) → Fin d → ZMod q) :=
  r₁Law.bind fun r₁ => r₂Law.map fun r₂ => Fin.append r₁ r₂

private theorem bdlopHiding_algebra_t1 {n_b l k_s d q : ℕ}
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (s : Fin k_s → Fin d → ZMod q) (e₁ : Fin n_b → Fin d → ZMod q)
    (e₂ : Fin l → Fin d → ZMod q) :
    let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.castAdd l i)
    let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.natAdd n_b i)
    let b := ModuleLWE.sample A_lwe s (Fin.append e₁ e₂)
    let A₁₂ := A_top + polyMatMul A₁₁ A_bot
    moduleSISMap (ModuleSIS.hermiteMatrix (fun i => Fin.append (A₁₁ i) (A₁₂ i)))
        (Fin.append e₁ (Fin.append e₂ s)) =
      (fun i => b (Fin.castAdd l i)) + moduleSISMap A₁₁ (fun i => b (Fin.natAdd n_b i)) := by
  dsimp only [ModuleLWE.sample]
  let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.castAdd l i)
  let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.natAdd n_b i)
  let M : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := A_top + polyMatMul A₁₁ A_bot
  have hherm := ModuleSIS.moduleSISMap_hermiteMatrix
    (fun i => Fin.append (A₁₁ i) (M i)) e₁ (Fin.append e₂ s)
  conv_lhs =>
    change moduleSISMap (ModuleSIS.hermiteMatrix (fun i => Fin.append (A₁₁ i) (M i)))
      (Fin.append e₁ (Fin.append e₂ s))
    rw [hherm]
  have hsplit : moduleSISMap (fun i => Fin.append (A₁₁ i) (M i)) (Fin.append e₂ s) =
      moduleSISMap A₁₁ e₂ + moduleSISMap (fun i => A_lwe (Fin.castAdd l i)) s +
        moduleSISMap A₁₁ (moduleSISMap (fun i => A_lwe (Fin.natAdd n_b i)) s) := by
    funext r
    simp only [moduleSISMap, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    have hpoly : (∑ j : Fin k_s, negacyclicMul (M r j) (s j)) =
        moduleSISMap (fun i => A_lwe (Fin.castAdd l i)) s r +
          moduleSISMap (polyMatMul A₁₁ fun i => A_lwe (Fin.natAdd n_b i)) s r := by
      change ∑ j : Fin k_s, negacyclicMul (A_top r j + polyMatMul A₁₁ A_bot r j) (s j) = _
      simp only [add_negacyclicMul, Finset.sum_add_distrib, moduleSISMap]
      rfl
    rw [hpoly, moduleSISMap_polyMatMul A₁₁ (fun i => A_lwe (Fin.natAdd n_b i)) s]
    change moduleSISMap A₁₁ e₂ r + _ = _
    simp only [Pi.add_apply]
    abel
  rw [hsplit]
  funext i c
  have ha := congrFun (congrFun (moduleSISMap_add A₁₁
    (fun r => moduleSISMap A_lwe s (Fin.natAdd n_b r)) e₂) i) c
  simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at ha ⊢
  have hb : moduleSISMap A₁₁ (fun i => moduleSISMap A_lwe s (Fin.natAdd n_b i) + e₂ i) i c =
      moduleSISMap A₁₁ (fun r => moduleSISMap A_lwe s (Fin.natAdd n_b r)) i c +
        moduleSISMap A₁₁ e₂ i c := ha
  rw [hb]
  change e₁ i c + (moduleSISMap A₁₁ e₂ i c + moduleSISMap A_lwe s (Fin.castAdd l i) c +
      moduleSISMap A₁₁ (fun r => moduleSISMap A_lwe s (Fin.natAdd n_b r)) i c) = _
  abel

private theorem bdlopHiding_algebra {n_b l k_s d q : ℕ}
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (m : Fin l → Fin d → ZMod q) (s : Fin k_s → Fin d → ZMod q)
    (e₁ : Fin n_b → Fin d → ZMod q) (e₂ : Fin l → Fin d → ZMod q) :
    let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.castAdd l i)
    let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.natAdd n_b i)
    let b := ModuleLWE.sample A_lwe s (Fin.append e₁ e₂)
    let b₁ : Fin n_b → Fin d → ZMod q := fun i => b (Fin.castAdd l i)
    let b₂ : Fin l → Fin d → ZMod q := fun i => b (Fin.natAdd n_b i)
    let A₁₂ := A_top + polyMatMul A₁₁ A_bot
    let key := bdlopSystematicKey (fun i => Fin.append (A₁₁ i) (A₁₂ i)) A_bot
    (key, bdlopCommit key (Fin.append e₁ (Fin.append e₂ s)) m) =
      (key, ⟨b₁ + moduleSISMap A₁₁ b₂, b₂ + m⟩) := by
  dsimp only
  congr 1
  ext i c
  · exact congrFun (congrFun (bdlopHiding_algebra_t1 A₁₁ A_lwe s e₁ e₂) i) c
  · simp only [bdlopCommit, bdlopSystematicKey, ModuleLWE.sample, Fin.append_right, Pi.add_apply]
    have h2 : moduleSISMap (fun i => Fin.append (0 : Fin n_b → Fin d → ZMod q)
        (Fin.append (fun j => if j = i then (1 : Negacyclic (ZMod q) d).coeffs else 0)
          (A_lwe (Fin.natAdd n_b i)))) (Fin.append e₁ (Fin.append e₂ s)) =
        e₂ + moduleSISMap (fun i => A_lwe (Fin.natAdd n_b i)) s := by
      funext r
      simp only [moduleSISMap, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.add_apply]
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hjr
        simp [hjr]
      · simp
    have h2' := congrFun (congrFun h2 i) c
    simp only [Pi.add_apply] at h2' ⊢
    rw [h2']
    change _ = _
    simp only [moduleSISMap]
    ring

private def bdlopRealEquiv {n_b l k_s d q : ℕ}
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q)) :
    Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q) ≃
      Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) × Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) where
  toFun A :=
    let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A (Fin.castAdd l i)
    let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A (Fin.natAdd n_b i)
    (A_top + polyMatMul A₁₁ A_bot, A_bot)
  invFun p i := Fin.addCases (fun i₁ => p.1 i₁ - polyMatMul A₁₁ p.2 i₁) (fun i₂ => p.2 i₂) i
  left_inv A := by
    ext i c x
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · dsimp only
      simp only [Fin.addCases_left, Pi.sub_apply]
      exact add_sub_cancel_right _ _
    · simp
  right_inv p := by
    rcases p with ⟨A₁₂, A₂⟩
    ext i c x
    · dsimp only
      simp only [Fin.addCases_left, Fin.addCases_right]
      exact sub_add_cancel _ _
    · simp

private def bdlopRightSplitEquiv {n_b l k_s d q : ℕ} :
    ((Fin n_b → Fin l → Fin d → ZMod q) × Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q)) ≃
      Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) where
  toFun p i := Fin.append (p.1 i) (p.2 i)
  invFun A := (fun i j => A i (Fin.castAdd k_s j), fun i j => A i (Fin.natAdd l j))
  left_inv p := by rcases p with ⟨M, N⟩; ext i j <;> simp
  right_inv A := by
    ext i j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;> simp

private def bdlopTargetEquiv {n_b l d q : ℕ}
    (A₁₁ : Fin n_b → Fin l → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q) :
    (Fin (n_b + l) → Fin d → ZMod q) ≃ BDLOPCommitment d q n_b l where
  toFun b :=
    let b₁ : Fin n_b → Fin d → ZMod q := fun i => b (Fin.castAdd l i)
    let b₂ : Fin l → Fin d → ZMod q := fun i => b (Fin.natAdd n_b i)
    ⟨b₁ + moduleSISMap A₁₁ b₂, b₂ + m⟩
  invFun com := Fin.addCases
    (fun i₁ => (com.t₁ - moduleSISMap A₁₁ (com.t₂ - m)) i₁)
    (fun i₂ => (com.t₂ - m) i₂)
  left_inv b := by
    ext i c
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;> simp
  right_inv com := by
    ext i c
    · simp only [Fin.addCases_left, Fin.addCases_right, Pi.add_apply, Pi.sub_apply]
      change com.t₁ i c - moduleSISMap A₁₁ (com.t₂ - m) i c +
          moduleSISMap A₁₁ (com.t₂ - m) i c = com.t₁ i c
      exact sub_add_cancel _ _
    · simp

private theorem uniform_bdlopRightSplit_bind {n_b l k_s d q : ℕ} [NeZero q] {γ : Type*}
    (f : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) → PMF γ) :
    (PMF.uniformOfFintype (Fin n_b → Fin l → Fin d → ZMod q)).bind (fun A₁₁ =>
      (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q))).bind fun A₁₂ =>
        f (bdlopRightSplitEquiv (n_b := n_b) (l := l) (k_s := k_s) (d := d) (q := q)
          (A₁₁, A₁₂))) =
      (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))).bind f := by
  relabel_uniform (bdlopRightSplitEquiv (n_b := n_b) (l := l) (k_s := k_s) (d := d) (q := q))

private theorem uniform_bdlopReal_bind {n_b l k_s d q : ℕ} [NeZero q] {γ : Type*}
    (A₁₁ : Fin n_b → Fin l → Fin d → ZMod q)
    (f : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) →
      Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) → PMF γ) :
    (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q))).bind (fun A₁₂ =>
      (PMF.uniformOfFintype (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))).bind (f A₁₂)) =
      (PMF.uniformOfFintype (Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))).bind fun A =>
        f (bdlopRealEquiv A₁₁ A).1 (bdlopRealEquiv A₁₁ A).2 := by
  relabel_uniform ← (bdlopRealEquiv A₁₁)

private theorem uniform_bdlopTarget_bind {n_b l d q : ℕ} [NeZero q] {γ : Type*}
    (A₁₁ : Fin n_b → Fin l → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q)
    (f : BDLOPCommitment d q n_b l → PMF γ) :
    (PMF.uniformOfFintype (Fin (n_b + l) → Fin d → ZMod q)).bind (fun b =>
      f (bdlopTargetEquiv A₁₁ m b)) =
      (PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).bind f := by
  relabel_uniform (bdlopTargetEquiv A₁₁ m)

private theorem bdlopHidingGame_eq_moduleLWE_realGame {n_b l k_s d q : ℕ} [NeZero q]
    (r₁Law : PMF (Fin n_b → Fin d → ZMod q))
    (r₂Law : PMF (Fin l → Fin d → ZMod q))
    (r₃Law : PMF (Fin k_s → Fin d → ZMod q))
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + (l + k_s)) × BDLOPCommitment d q n_b l → ProbComp Bool) :
    bdlopHidingGame r₁Law r₂Law r₃Law m D =
      ModuleLWE.realGame r₃Law (bdlopCombineError r₁Law r₂Law) (fun A_lwe b_lwe => do
        let A₁₁ ← ProbComp.uniform (Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
        let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.castAdd l i)
        let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.natAdd n_b i)
        let b₁ : Fin n_b → Fin d → ZMod q := fun i => b_lwe (Fin.castAdd l i)
        let b₂ : Fin l → Fin d → ZMod q := fun i => b_lwe (Fin.natAdd n_b i)
        let A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) :=
          fun i => Fin.append (A₁₁ i) (A_top i + polyMatMul A₁₁ A_bot i)
        D (bdlopSystematicKey A₁_right A_bot, ⟨b₁ + moduleSISMap A₁₁ b₂, b₂ + m⟩)) := by
  unfold bdlopHidingGame ModuleLWE.realGame bdlopCombineError
  simp only [ModuleLWE.eval_realExperiment, pmf_norm, ProbComp.eval_uniform]
  rw [← uniform_bdlopRightSplit_bind]
  conv_lhs =>
    arg 2; ext A₁₁
    rw [uniform_bdlopReal_bind A₁₁]
  conv_rhs =>
    rw [show PMF.uniformOfFintype (Matrix (Fin n_b) (Fin l) (Fin d → ZMod q)) =
      PMF.uniformOfFintype (Fin n_b → Fin l → Fin d → ZMod q) from rfl]
  pmf_swap
  exact congrArg (fun x => ProbComp.eval (D x)) (bdlopHiding_algebra _ _ m _ _ _)

private theorem bdlopUniformGame_eq_moduleLWE_randomGame {n_b l k_s d q : ℕ} [NeZero q]
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + (l + k_s)) × BDLOPCommitment d q n_b l → ProbComp Bool) :
    bdlopUniformGame D =
      ModuleLWE.randomGame (fun A_lwe b_lwe => do
        let A₁₁ ← ProbComp.uniform (Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
        let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.castAdd l i)
        let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.natAdd n_b i)
        let b₁ : Fin n_b → Fin d → ZMod q := fun i => b_lwe (Fin.castAdd l i)
        let b₂ : Fin l → Fin d → ZMod q := fun i => b_lwe (Fin.natAdd n_b i)
        let A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) :=
          fun i => Fin.append (A₁₁ i) (A_top i + polyMatMul A₁₁ A_bot i)
        D (bdlopSystematicKey A₁_right A_bot, ⟨b₁ + moduleSISMap A₁₁ b₂, b₂ + m⟩)) := by
  unfold bdlopUniformGame ModuleLWE.randomGame
  simp only [ModuleLWE.eval_randomExperiment, pmf_norm, ProbComp.eval_uniform]
  rw [← uniform_bdlopRightSplit_bind]
  conv_lhs =>
    arg 2; ext A₁₁; arg 2; ext A₁₂; arg 2; ext A₂
    rw [← uniform_bdlopTarget_bind A₁₁ m]
  conv_lhs =>
    arg 2; ext A₁₁
    rw [uniform_bdlopReal_bind A₁₁]
  conv_rhs =>
    rw [show PMF.uniformOfFintype (Matrix (Fin n_b) (Fin l) (Fin d → ZMod q)) =
      PMF.uniformOfFintype (Fin n_b → Fin l → Fin d → ZMod q) from rfl]
  pmf_swap

/-- **Concrete BDLOP Hiding Advantage Bound from Decision Module-LWE**: for any distinguisher `D`
and message `m`, the hiding advantage under `bdlopSystematicKeyLaw` between `bdlopHidingGame`
and `bdlopUniformGame` is bounded by `ModuleLWE.advantage`. -/
theorem bdlop_hiding_advantage_le_moduleLWE {n_b l k_s d q : ℕ} [NeZero q]
    (r₁Law : PMF (Fin n_b → Fin d → ZMod q))
    (r₂Law : PMF (Fin l → Fin d → ZMod q))
    (r₃Law : PMF (Fin k_s → Fin d → ZMod q))
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + (l + k_s)) × BDLOPCommitment d q n_b l → ProbComp Bool) :
    Game.advantage (bdlopHidingGame r₁Law r₂Law r₃Law m D) (bdlopUniformGame D) ≤
      ModuleLWE.advantage r₃Law (bdlopCombineError r₁Law r₂Law) (fun A_lwe b_lwe => do
        let A₁₁ ← ProbComp.uniform (Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
        let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.castAdd l i)
        let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.natAdd n_b i)
        let b₁ : Fin n_b → Fin d → ZMod q := fun i => b_lwe (Fin.castAdd l i)
        let b₂ : Fin l → Fin d → ZMod q := fun i => b_lwe (Fin.natAdd n_b i)
        let A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) :=
          fun i => Fin.append (A₁₁ i) (A_top i + polyMatMul A₁₁ A_bot i)
        D (bdlopSystematicKey A₁_right A_bot, ⟨b₁ + moduleSISMap A₁₁ b₂, b₂ + m⟩)) := by
  rw [bdlopHidingGame_eq_moduleLWE_realGame, bdlopUniformGame_eq_moduleLWE_randomGame]
  exact le_rfl

/-- Encoded real BDLOP `(key, commit key r (m κ))` ensemble under `bdlopSystematicKeyLaw`. -/
@[expose] noncomputable def bdlopHidingEnsemble (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (bdlopSystematicKeyLaw (n_b κ) (l κ) (k_s κ) (d κ) (q κ)).bind fun key =>
    (r₁Law κ).bind fun r₁ =>
      (r₂Law κ).bind fun r₂ =>
        (r₃Law κ).map fun r₃ =>
          encProd encBits encBits
            (encodeBDLOPKey key,
              encodeBDLOPCom (bdlopCommit key (Fin.append r₁ (Fin.append r₂ r₃)) (m κ)))

/-- Encoded ideal uniform BDLOP `(key, com)` ensemble under `bdlopSystematicKeyLaw`. -/
@[expose] noncomputable def bdlopUniformEnsemble (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) : PMF (List Bool) :=
  (bdlopSystematicKeyLaw (n_b κ) (l κ) (k_s κ) (d κ) (q κ)).bind fun key =>
    (PMF.uniformOfFintype (BDLOPCommitment (d κ) (q κ) (n_b κ) (l κ))).map fun com =>
      encProd encBits encBits (encodeBDLOPKey key, encodeBDLOPCom com)

private def bdlopHidingA12Residues (nb ks dd qq : ℕ)
    (A_top A_bot A₁₁_res : List (List (List ℕ))) : List (List (List ℕ)) :=
  (List.range nb).map fun i => (List.range ks).map fun c =>
    addResidues qq ((A_top.getD i []).getD c [])
      (negacyclicInnerResidues dd qq (A₁₁_res.getD i []) (A_bot.map fun row => row.getD c []))

private noncomputable def bdlopHidingBuildWord
    (nb ll ks dd qq : ℕ) (mRes : List (List ℕ)) (A₁₁_res : List (List (List ℕ)))
    (sw : List Bool) : List Bool :=
  let expand := Classical.choose exists_computableInPolyTime_encodeModuleMatrix
  let p := ModuleLWE.sampleDecoder.decode sw
  let A_res := ModuleLWE.entryResidues (nb + ll) ks dd
    ((Decoder.list (Decoder.list Decoder.nat)).decode p.1)
  let b_res := ModuleLWE.chunkResidues (nb + ll) dd p.2
  let A_top := (List.range nb).map fun i => A_res.getD i []
  let A_bot := (List.range ll).map fun i => A_res.getD (nb + i) []
  let b₁ := (List.range nb).map fun i => b_res.getD i []
  let b₂ := (List.range ll).map fun i => b_res.getD (nb + i) []
  let A₁₂_res := bdlopHidingA12Residues nb ks dd qq A_top A_bot A₁₁_res
  let A₁_right_res := (List.range nb).map fun i => A₁₁_res.getD i [] ++ A₁₂_res.getD i []
  let keyWord := encProd encBits encBits
    (expand ((((nb, nb + (ll + ks)), dd), qq), hermiteResidues nb dd qq A₁_right_res),
     expand ((((ll, nb + (ll + ks)), dd), qq), a2Residues nb ll dd qq A_bot))
  let t₁_res := (List.range nb).map fun i =>
    addResidues qq (b₁.getD i []) (negacyclicInnerResidues dd qq (A₁₁_res.getD i []) b₂)
  let t₂_res := (List.range ll).map fun i =>
    addResidues qq (b₂.getD i []) (mRes.getD i [])
  encProd encBits encBits
    (keyWord, encProd (encList (encList encNat)) (encList (encList encNat)) (t₁_res, t₂_res))

@[fun_prop]
private theorem computableInPolyTime_bdlopHidingA12Residues {α : Type} {encIn : α ↪ List Bool}
    {nb ks dd qq : α → ℕ} {A_top A_bot A₁₁_res : α → List (List (List ℕ))}
    (hnb : ComputableInPolyTime nb encIn encUnary)
    (hks : ComputableInPolyTime ks encIn encUnary)
    (hdd : ComputableInPolyTime dd encIn encUnary)
    (hqq : ComputableInPolyTime qq encIn encNat)
    (h1 : ComputableInPolyTime A_top encIn (encList (encList (encList encNat))))
    (h2 : ComputableInPolyTime A_bot encIn (encList (encList (encList encNat))))
    (h3 : ComputableInPolyTime A₁₁_res encIn (encList (encList (encList encNat)))) :
    ComputableInPolyTime
      (fun x => bdlopHidingA12Residues (nb x) (ks x) (dd x) (qq x) (A_top x) (A_bot x)
        (A₁₁_res x)) encIn (encList (encList (encList encNat))) := by
  realize_ppt [bdlopHidingA12Residues]

@[fun_prop]
private theorem computableInPolyTime_bdlopHidingBuildWord {α : Type} {encIn : α ↪ List Bool}
    {nb ll ks dd qq : α → ℕ} {mRes : α → List (List ℕ)} {A₁₁_res : α → List (List (List ℕ))}
    {sw : α → List Bool}
    (hnb : ComputableInPolyTime nb encIn encUnary)
    (hll : ComputableInPolyTime ll encIn encUnary)
    (hks : ComputableInPolyTime ks encIn encUnary)
    (hdd : ComputableInPolyTime dd encIn encUnary)
    (hqq : ComputableInPolyTime qq encIn encNat)
    (hm : ComputableInPolyTime mRes encIn (encList (encList encNat)))
    (h11 : ComputableInPolyTime A₁₁_res encIn (encList (encList (encList encNat))))
    (hsw : ComputableInPolyTime sw encIn encBits) :
    ComputableInPolyTime
      (fun x => bdlopHidingBuildWord (nb x) (ll x) (ks x) (dd x) (qq x) (mRes x)
        (A₁₁_res x) (sw x)) encIn encBits := by
  have _ := (Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).1
  have _ := ModuleLWE.sampleDecoder.computableInPolyTime
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  realize_ppt [bdlopHidingBuildWord]

private noncomputable def bdlopHidingWordProc
    (n_b l k_s d q : ℕ → ℕ) (mRes : ℕ → List (List ℕ))
    (κ : ℕ) (sw : List Bool) : ProbComp (List Bool) := do
  let A₁₁_res ← OracleComp.replicate (n_b κ) (OracleComp.replicate (l κ)
    (OracleComp.replicate (d κ) (ProbComp.sampleModNat ((q κ).size + κ) (q κ))))
  return bdlopHidingBuildWord (n_b κ) (l κ) (k_s κ) (d κ) (q κ) (mRes κ) A₁₁_res sw

private theorem isPPT_bdlopHidingWordProc (n_b l k_s d q : ℕ → ℕ) (mRes : ℕ → List (List ℕ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mRes encUnary (encList (encList encNat))) :
    IsPPT encBits (bdlopHidingWordProc n_b l k_s d q mRes) := by
  have hfst : ComputableInPolyTime (fun x : ℕ × List Bool => x.1)
      (encProd encUnary encBits) encUnary := ComputableInPolyTime.fst encUnary encBits
  have hq' : ComputableInPolyTime (fun x : ℕ × List Bool => q x.1)
      (encProd encUnary encBits) encNat := hq.comp' hfst
  have hsize : ComputableInPolyTime (fun x : ℕ × List Bool => (q x.1).size + x.1)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hq') hfst
  have _ : IsPPTOn (encProd encUnary encBits) encNat
      (fun x : ℕ × List Bool => ProbComp.sampleModNat ((q x.1).size + x.1) (q x.1)) :=
    isPPTOn_sampleModNat hsize hq'
  realize_ppt [bdlopHidingWordProc]

private theorem bdlopHidingBuildWord_eq_A12 {n_b l k_s d q : ℕ} [NeZero q]
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q)) :
    bdlopHidingA12Residues n_b k_s d q
      (List.ofFn fun i : Fin n_b => polyVecResidues (A_lwe (Fin.castAdd l i)))
      (List.ofFn fun i : Fin l => polyVecResidues (A_lwe (Fin.natAdd n_b i)))
      (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A₁₁ i j t).val) =
      List.ofFn fun i : Fin n_b => polyVecResidues
        (A_lwe (Fin.castAdd l i) + polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i) := by
  apply List.ext_getElem (by simp [bdlopHidingA12Residues]) fun i hi _ => ?_
  have hi' : i < n_b := by simpa [bdlopHidingA12Residues] using hi
  apply List.ext_getElem (by simp [bdlopHidingA12Residues, polyVecResidues]) fun c hc _ => ?_
  have hc' : c < k_s := by simpa [bdlopHidingA12Residues] using hc
  simp only [bdlopHidingA12Residues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    polyVecResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi', hc', dite_true,
    Option.getD_some, Pi.add_apply, polyMatMul]
  have hcol : (List.ofFn fun i => polyVecResidues (A_lwe (Fin.natAdd n_b i))).map
      (fun row => row[c]?.getD []) =
      polyVecResidues (fun j : Fin l => A_lwe (Fin.natAdd n_b j) ⟨c, hc'⟩) := by
    apply List.ext_getElem (by simp [polyVecResidues]) fun j hj _ => ?_
    simp [polyVecResidues, hc']
  dsimp only [polyVecResidues] at hcol
  rw [hcol]
  change addResidues q (polyResidues (A_lwe (Fin.castAdd l ⟨i, hi'⟩) ⟨c, hc'⟩))
      (negacyclicInnerResidues d q (polyVecResidues (A₁₁ ⟨i, hi'⟩))
        (polyVecResidues fun j => A_lwe (Fin.natAdd n_b j) ⟨c, hc'⟩)) =
    polyResidues (A_lwe (Fin.castAdd l ⟨i, hi'⟩) ⟨c, hc'⟩ +
      ∑ x, negacyclicMul (A₁₁ ⟨i, hi'⟩ x) (A_lwe (Fin.natAdd n_b x) ⟨c, hc'⟩))
  rw [negacyclicInnerResidues_polyVecResidues, addResidues_polyResidues]
  rfl

private theorem list_range_getD_ofFn_castAdd {α : Type*} (n_b l : ℕ) (dflt : α)
    (f : Fin (n_b + l) → α) :
    (List.range n_b).map (fun i => (List.ofFn f).getD i dflt) =
      List.ofFn fun i : Fin n_b => f (Fin.castAdd l i) := by
  apply List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < n_b := by simpa using hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show i < n_b + l by omega, Fin.castAdd]

private theorem list_range_getD_ofFn_natAdd {α : Type*} (n_b l : ℕ) (dflt : α)
    (f : Fin (n_b + l) → α) :
    (List.range l).map (fun i => (List.ofFn f).getD (n_b + i) dflt) =
      List.ofFn fun i : Fin l => f (Fin.natAdd n_b i) := by
  apply List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < l := by simpa using hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi', Fin.natAdd]

private theorem bdlopHidingBuildWord_eq_key1 {n_b l k_s d q : ℕ}
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q)) :
    let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.castAdd l i)
    let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.natAdd n_b i)
    let A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) :=
      fun i => Fin.append (A₁₁ i) (A_top i + polyMatMul A₁₁ A_bot i)
    hermiteResidues n_b d q ((List.range n_b).map fun i =>
      (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A₁₁ i j t).val).getD i [] ++
        (List.ofFn fun i : Fin n_b => polyVecResidues (A_lwe (Fin.castAdd l i) +
          polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i)).getD i []) =
      List.ofFn fun i => polyVecResidues ((bdlopSystematicKey A₁_right A_bot).A₁ i) := by
  rw [show ((List.range n_b).map fun i => _) =
      List.ofFn fun i : Fin n_b => polyVecResidues (Fin.append (A₁₁ i)
        (A_lwe (Fin.castAdd l i) + polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i)) from
    by
    apply List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < n_b := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hi', dite_true, Option.getD_some, polyVecResidues]
    apply List.ext_getElem (by simp) fun j hj _ => ?_
    have hjl : j < l + k_s := by simpa using hj
    simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn]
    split_ifs with hjl1
    · rw [show (⟨j, hjl⟩ : Fin (l + k_s)) = Fin.castAdd k_s ⟨j, hjl1⟩ by ext; rfl,
        Fin.append_left]; rfl
    · have hjk : j - l < k_s := by omega
      rw [show (⟨j, hjl⟩ : Fin (l + k_s)) = Fin.natAdd l ⟨j - l, hjk⟩ by ext; simp; omega,
        Fin.append_right]]
  exact hermiteResidues_eq _

private theorem bdlopHidingBuildWord_eq_targets {n_b l d q : ℕ} [NeZero q]
    (m : Fin l → Fin d → ZMod q)
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (b_lwe : Fin (n_b + l) → Fin d → ZMod q) :
    ((List.range n_b).map (fun i => addResidues q
        ((List.ofFn fun i => polyResidues (b_lwe (Fin.castAdd l i))).getD i [])
        (negacyclicInnerResidues d q ((List.ofFn fun i => List.ofFn fun j =>
          List.ofFn fun t => (A₁₁ i j t).val).getD i [])
          (List.ofFn fun i => polyResidues (b_lwe (Fin.natAdd n_b i))))) =
      List.ofFn fun i => List.ofFn fun t => ((b_lwe (Fin.castAdd l i) +
        moduleSISMap A₁₁ (fun j => b_lwe (Fin.natAdd n_b j)) i) t).val) ∧
    ((List.range l).map (fun i => addResidues q
        ((List.ofFn fun i => polyResidues (b_lwe (Fin.natAdd n_b i))).getD i [])
        ((polyVecResidues m).getD i [])) =
      List.ofFn fun i => List.ofFn fun t => ((b_lwe (Fin.natAdd n_b i) + m i) t).val) := by
  refine ⟨?_, ?_⟩
  · change ((List.range n_b).map (fun i => addResidues q
        ((List.ofFn fun i => polyResidues (b_lwe (Fin.castAdd l i))).getD i [])
        (negacyclicInnerResidues d q ((List.ofFn fun i => List.ofFn fun j =>
          List.ofFn fun t => (A₁₁ i j t).val).getD i [])
          (polyVecResidues (fun i => b_lwe (Fin.natAdd n_b i))))) =
      List.ofFn fun i => List.ofFn fun t => ((b_lwe (Fin.castAdd l i) +
        moduleSISMap A₁₁ (fun j => b_lwe (Fin.natAdd n_b j)) i) t).val)
    apply List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < n_b := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hi', dite_true, Option.getD_some, List.getElem_ofFn]
    change addResidues q (polyResidues (b_lwe (Fin.castAdd l ⟨i, hi'⟩)))
        (negacyclicInnerResidues d q (polyVecResidues (A₁₁ ⟨i, hi'⟩))
          (polyVecResidues fun j => b_lwe (Fin.natAdd n_b j))) = _
    rw [negacyclicInnerResidues_polyVecResidues, addResidues_polyResidues]
    rfl
  · apply List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < l := by simpa using hi
    simp only [polyVecResidues, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hi', dite_true, Option.getD_some, List.getElem_ofFn]
    rw [addResidues_polyResidues]
    rfl

private theorem bdlopHidingBuildWord_eq {n_b l k_s d q : ℕ} [NeZero q]
    (m : Fin l → Fin d → ZMod q)
    (A₁₁ : Matrix (Fin n_b) (Fin l) (Fin d → ZMod q))
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (b_lwe : Fin (n_b + l) → Fin d → ZMod q) :
    let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.castAdd l i)
    let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.natAdd n_b i)
    let b₁ : Fin n_b → Fin d → ZMod q := fun i => b_lwe (Fin.castAdd l i)
    let b₂ : Fin l → Fin d → ZMod q := fun i => b_lwe (Fin.natAdd n_b i)
    let A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) :=
      fun i => Fin.append (A₁₁ i) (A_top i + polyMatMul A₁₁ A_bot i)
    bdlopHidingBuildWord n_b l k_s d q (polyVecResidues m)
      (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A₁₁ i j t).val)
      (ModuleLWE.encodeSample (A_lwe, b_lwe)) =
      encProd encBits encBits
        (encodeBDLOPKey (bdlopSystematicKey A₁_right A_bot),
          encodeBDLOPCom ⟨b₁ + moduleSISMap A₁₁ b₂, b₂ + m⟩) := by
  dsimp only
  unfold bdlopHidingBuildWord
  have hdec1 : ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A_lwe, b_lwe)) =
      (ModuleSIS.encodeMatrix A_lwe,
        List.ofFn fun c : Fin ((n_b + l) * d) => (flattenPolyVec b_lwe c).val) :=
    Decoder.decode_enc _ _
  rw [hdec1]
  dsimp only
  rw [ModuleLWE.entryResidues_encodeMatrix, ModuleLWE.chunkResidues_flattenPolyVec,
    list_range_getD_ofFn_castAdd, list_range_getD_ofFn_natAdd,
    show polyVecResidues b_lwe = List.ofFn fun i => polyResidues (b_lwe i) from rfl,
    list_range_getD_ofFn_castAdd, list_range_getD_ofFn_natAdd,
    bdlopHidingBuildWord_eq_A12 A₁₁ A_lwe,
    bdlopHidingBuildWord_eq_key1 A₁₁ A_lwe,
    a2Residues_eq (fun i => Fin.append (A₁₁ i)
      (A_lwe (Fin.castAdd l i) + polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i))
      (fun i => A_lwe (Fin.natAdd n_b i)),
    (bdlopHidingBuildWord_eq_targets m A₁₁ b_lwe).1,
    (bdlopHidingBuildWord_eq_targets m A₁₁ b_lwe).2]
  have hexpand := (Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).2
  have h1 := hexpand n_b (n_b + (l + k_s)) d q (NeZero.pos q)
    (bdlopSystematicKey (fun i => Fin.append (A₁₁ i)
      (A_lwe (Fin.castAdd l i) + polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i))
      (fun i => A_lwe (Fin.natAdd n_b i))).A₁
  have h2 := hexpand l (n_b + (l + k_s)) d q (NeZero.pos q)
    (bdlopSystematicKey (fun i => Fin.append (A₁₁ i)
      (A_lwe (Fin.castAdd l i) + polyMatMul A₁₁ (fun j => A_lwe (Fin.natAdd n_b j)) i))
      (fun i => A_lwe (Fin.natAdd n_b i))).A₂
  dsimp only [polyVecResidues, polyResidues] at h1 h2 ⊢
  rw [h1, h2]
  rfl

private theorem eval_bdlopHidingWordProc {n_b l k_s d q : ℕ} [NeZero q] (κ : ℕ)
    (m : Fin l → Fin d → ZMod q)
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (b_lwe : Fin (n_b + l) → Fin d → ZMod q) :
    ProbComp.eval (bdlopHidingWordProc (fun _ => n_b) (fun _ => l) (fun _ => k_s)
      (fun _ => d) (fun _ => q) (fun _ => polyVecResidues m) κ
      (ModuleLWE.encodeSample (A_lwe, b_lwe))) =
      (PMF.pi fun _ : Fin n_b => PMF.pi fun _ : Fin l => PMF.pi fun _ : Fin d =>
        (ProbComp.eval (ProbComp.sampleModNat (q.size + κ) q)).map (Nat.cast : ℕ → ZMod q)).map
          fun A₁₁ : Fin n_b → Fin l → Fin d → ZMod q =>
            let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) :=
              fun i => A_lwe (Fin.castAdd l i)
            let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) :=
              fun i => A_lwe (Fin.natAdd n_b i)
            let b₁ : Fin n_b → Fin d → ZMod q := fun i => b_lwe (Fin.castAdd l i)
            let b₂ : Fin l → Fin d → ZMod q := fun i => b_lwe (Fin.natAdd n_b i)
            let A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) :=
              fun i => Fin.append (A₁₁ i) (A_top i + polyMatMul A₁₁ A_bot i)
            encProd encBits encBits
              (encodeBDLOPKey (bdlopSystematicKey A₁_right A_bot),
                encodeBDLOPCom ⟨b₁ + moduleSISMap A₁₁ b₂, b₂ + m⟩) := by
  unfold bdlopHidingWordProc
  rw [ProbComp.eval_bind, eval_sampleModNat_coefficients, PMF.bind_map]
  simp only [ProbComp.eval_pure]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext A₁₁
  exact congrArg PMF.pure (bdlopHidingBuildWord_eq m A₁₁ A_lwe b_lwe)

private def bdlopMkView (n_b l k_s d q : ℕ) (m : Fin l → Fin d → ZMod q)
    (A₁₁ : Fin n_b → Fin l → Fin d → ZMod q)
    (A_lwe : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (b_lwe : Fin (n_b + l) → Fin d → ZMod q) : List Bool :=
  let A_top : Matrix (Fin n_b) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.castAdd l i)
  let A_bot : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q) := fun i => A_lwe (Fin.natAdd n_b i)
  let b₁ : Fin n_b → Fin d → ZMod q := fun i => b_lwe (Fin.castAdd l i)
  let b₂ : Fin l → Fin d → ZMod q := fun i => b_lwe (Fin.natAdd n_b i)
  let A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q) :=
    fun i => Fin.append (A₁₁ i) (A_top i + polyMatMul A₁₁ A_bot i)
  encProd encBits encBits
    (encodeBDLOPKey (bdlopSystematicKey A₁_right A_bot),
      encodeBDLOPCom ⟨b₁ + moduleSISMap A₁₁ b₂, b₂ + m⟩)

private theorem bdlopHidingEnsemble_eq_cont (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) (κ : ℕ) :
    bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ =
      (PMF.uniformOfFintype (Fin (n_b κ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))).bind
        fun A₁₁ =>
          (ModuleLWE.sampleLaw (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ))).map fun pair =>
            bdlopMkView (n_b κ) (l κ) (k_s κ) (d κ) (q κ) (m κ) A₁₁ pair.1 pair.2 := by
  unfold bdlopHidingEnsemble bdlopSystematicKeyLaw ModuleLWE.sampleLaw bdlopCombineError
  simp only [pmf_norm, Function.comp_def]
  rw [← uniform_bdlopRightSplit_bind]
  conv_lhs =>
    arg 2; ext A₁₁
    rw [uniform_bdlopReal_bind A₁₁]
  simp only [bdlopMkView, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
  pmf_swap
  refine congrArg PMF.pure (congrArg (encProd encBits encBits) (Prod.ext ?_ ?_))
  · exact congrArg encodeBDLOPKey rfl
  · exact congrArg encodeBDLOPCom (congrArg Prod.snd (bdlopHiding_algebra _ _ (m κ) _ _ _))

private theorem eval_bdlopHidingWordProc_bind_map (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) (κ : ℕ)
    (ν : PMF (Matrix (Fin (n_b κ + l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) ×
      (Fin (n_b κ + l κ) → Fin (d κ) → ZMod (q κ)))) :
    (ν.map ModuleLWE.encodeSample).bind (fun sw =>
      ProbComp.eval (bdlopHidingWordProc n_b l k_s d q
        (fun κ => polyVecResidues (m κ)) κ sw)) =
    (PMF.pi fun _ : Fin (n_b κ) => PMF.pi fun _ : Fin (l κ) => PMF.pi fun _ : Fin (d κ) =>
      (ProbComp.eval (ProbComp.sampleModNat ((q κ).size + κ) (q κ))).map
        (Nat.cast : ℕ → ZMod (q κ))).bind fun A₁₁ =>
      ν.map fun pair => bdlopMkView (n_b κ) (l κ) (k_s κ) (d κ) (q κ) (m κ) A₁₁ pair.1 pair.2 := by
  simp only [PMF.bind_map, Function.comp_def]
  have hev (p : Matrix (Fin (n_b κ + l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) ×
      (Fin (n_b κ + l κ) → Fin (d κ) → ZMod (q κ))) :
      ProbComp.eval (bdlopHidingWordProc n_b l k_s d q
        (fun κ => polyVecResidues (m κ)) κ (ModuleLWE.encodeSample p)) =
      ProbComp.eval (bdlopHidingWordProc (fun _ => n_b κ) (fun _ => l κ) (fun _ => k_s κ)
        (fun _ => d κ) (fun _ => q κ) (fun _ => polyVecResidues (m κ)) κ
        (ModuleLWE.encodeSample (p.1, p.2))) := rfl
  simp_rw [hev, eval_bdlopHidingWordProc, bdlopMkView]
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  pmf_swap

private theorem bdlop_hiding_closeTo_real (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    StatisticallyIndistinguishable
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m)
      (fun κ => (ModuleLWE.realEnsemble (fun κ => n_b κ + l κ) k_s d q r₃Law
        (fun κ => bdlopCombineError (r₁Law κ) (r₂Law κ)) κ).bind fun sw =>
          ProbComp.eval (bdlopHidingWordProc n_b l k_s d q
            (fun κ => polyVecResidues (m κ)) κ sw)) := by
  refine ⟨_, (by negligible : Negligible fun κ => ((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ),
    fun κ => ?_⟩
  let cont (A₁₁ : Fin (n_b κ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) : PMF (List Bool) :=
    (ModuleLWE.sampleLaw (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ))).map fun pair =>
      bdlopMkView (n_b κ) (l κ) (k_s κ) (d κ) (q κ) (m κ) A₁₁ pair.1 pair.2
  have h1 : bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ =
      (PMF.uniformOfFintype _).bind cont := bdlopHidingEnsemble_eq_cont _ _ _ _ _ _ _ _ _ _
  have h2 :
      (ModuleLWE.realEnsemble (fun κ => n_b κ + l κ) k_s d q r₃Law
        (fun κ => bdlopCombineError (r₁Law κ) (r₂Law κ)) κ).bind (fun sw =>
          ProbComp.eval (bdlopHidingWordProc n_b l k_s d q
            (fun κ => polyVecResidues (m κ)) κ sw)) =
      (PMF.pi fun _ : Fin (n_b κ) => PMF.pi fun _ : Fin (l κ) => PMF.pi fun _ : Fin (d κ) =>
        (ProbComp.eval (ProbComp.sampleModNat ((q κ).size + κ) (q κ))).map
          (Nat.cast : ℕ → ZMod (q κ))).bind cont := by
    unfold ModuleLWE.realEnsemble
    exact eval_bdlopHidingWordProc_bind_map n_b l k_s d q m κ _
  dsimp only
  rw [h1, h2]
  refine ((closeTo_uniform_pi_sampleModNat_precision (n_b κ) (l κ) (d κ) κ (q κ)).bind_left
    cont).mono ?_
  exact le_of_eq (by push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]; ring)

private theorem bdlopUniformEnsemble_eq_cont (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ)
    (m : Fin (l κ) → Fin (d κ) → ZMod (q κ)) :
    bdlopUniformEnsemble n_b l k_s d q κ =
      (PMF.uniformOfFintype (Fin (n_b κ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))).bind
        fun A₁₁ =>
          (PMF.uniformOfFintype (Matrix (Fin (n_b κ + l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) ×
            (Fin (n_b κ + l κ) → Fin (d κ) → ZMod (q κ)))).map fun pair =>
            bdlopMkView (n_b κ) (l κ) (k_s κ) (d κ) (q κ) m A₁₁ pair.1 pair.2 := by
  unfold bdlopUniformEnsemble bdlopSystematicKeyLaw
  simp only [pmf_norm, Function.comp_def]
  rw [← uniform_bdlopRightSplit_bind]
  conv_lhs =>
    arg 2; ext A₁₁; arg 2; ext A₁₂; arg 2; ext A₂
    rw [← PMF.bind_pure_comp, ← uniform_bdlopTarget_bind A₁₁ m]
  conv_lhs =>
    arg 2; ext A₁₁
    rw [uniform_bdlopReal_bind A₁₁]
  simp only [bdlopMkView, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def,
    ← PMF.uniformOfFintype_prod]
  pmf_swap

private theorem bdlop_hiding_closeTo_uniform (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    StatisticallyIndistinguishable
      (fun κ => (ModuleLWE.uniformEnsemble (fun κ => n_b κ + l κ) k_s d q κ).bind fun sw =>
        ProbComp.eval (bdlopHidingWordProc n_b l k_s d q
          (fun κ => polyVecResidues (m κ)) κ sw))
      (bdlopUniformEnsemble n_b l k_s d q) := by
  refine ⟨_, (by negligible : Negligible fun κ => ((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ),
    fun κ => ?_⟩
  let cont (A₁₁ : Fin (n_b κ) → Fin (l κ) → Fin (d κ) → ZMod (q κ)) : PMF (List Bool) :=
    (PMF.uniformOfFintype (Matrix (Fin (n_b κ + l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) ×
      (Fin (n_b κ + l κ) → Fin (d κ) → ZMod (q κ)))).map fun pair =>
      bdlopMkView (n_b κ) (l κ) (k_s κ) (d κ) (q κ) (m κ) A₁₁ pair.1 pair.2
  have h1 :
      (ModuleLWE.uniformEnsemble (fun κ => n_b κ + l κ) k_s d q κ).bind (fun sw =>
        ProbComp.eval (bdlopHidingWordProc n_b l k_s d q
          (fun κ => polyVecResidues (m κ)) κ sw)) =
      (PMF.pi fun _ : Fin (n_b κ) => PMF.pi fun _ : Fin (l κ) => PMF.pi fun _ : Fin (d κ) =>
        (ProbComp.eval (ProbComp.sampleModNat ((q κ).size + κ) (q κ))).map
          (Nat.cast : ℕ → ZMod (q κ))).bind cont := by
    unfold ModuleLWE.uniformEnsemble
    exact eval_bdlopHidingWordProc_bind_map n_b l k_s d q m κ _
  have h2 : bdlopUniformEnsemble n_b l k_s d q κ = (PMF.uniformOfFintype _).bind cont :=
    bdlopUniformEnsemble_eq_cont n_b l k_s d q κ (m κ)
  dsimp only
  rw [h1, h2]
  refine ((closeTo_uniform_pi_sampleModNat_precision (n_b κ) (l κ) (d κ) κ
    (q κ)).symm.bind_left cont).mono ?_
  exact le_of_eq (by push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]; ring)

/-- **Asymptotic BDLOP Computational Hiding (Uniform Indistinguishability)**: under
`DecisionModuleLWEWith` on `(n_b + l) × k_s` over `R_q` with secret law `r₃Law` and joint error law
`r₁Law ⊗ r₂Law`, for any poly-time parameter schedules and poly-time message `m`, the real encoded
BDLOP commitment ensemble `bdlopHidingEnsemble` is computationally indistinguishable from the
message-independent uniform ensemble `bdlopUniformEnsemble`. -/
theorem bdlop_hiding_indistinguishable_uniform (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m κ j i).val)
      encUnary (encList (encList encNat)))
    (hMLWE : DecisionModuleLWEWith (fun κ => n_b κ + l κ) k_s d q r₃Law
      (fun κ => bdlopCombineError (r₁Law κ) (r₂Law κ))) :
    ComputationallyIndistinguishable (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m)
      (bdlopUniformEnsemble n_b l k_s d q) := by
  have hproc := isPPT_bdlopHidingWordProc n_b l k_s d q (fun κ => polyVecResidues (m κ))
    hn_b hl hks hd hq hm
  exact ((bdlop_hiding_closeTo_real n_b l k_s d q r₁Law r₂Law r₃Law m hn_b hl
    hd).computationallyIndistinguishable.trans (hMLWE.encoded.bind hproc)).trans
    (bdlop_hiding_closeTo_uniform n_b l k_s d q m hn_b hl hd).computationallyIndistinguishable

/-- **Asymptotic BDLOP Computational Hiding (Pair Indistinguishability)**: under
`DecisionModuleLWEWith`, any two poly-time computable message families `m₀` and `m₁` yield
computationally indistinguishable encoded BDLOP `(key, com)` ensembles. -/
theorem bdlop_hiding_indistinguishable (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m₀ κ j i).val)
      encUnary (encList (encList encNat)))
    (hm₁ : ComputableInPolyTime (fun κ => List.ofFn fun j => List.ofFn fun i => (m₁ κ j i).val)
      encUnary (encList (encList encNat)))
    (hMLWE : DecisionModuleLWEWith (fun κ => n_b κ + l κ) k_s d q r₃Law
      (fun κ => bdlopCombineError (r₁Law κ) (r₂Law κ))) :
    ComputationallyIndistinguishable (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀)
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁) :=
  (bdlop_hiding_indistinguishable_uniform n_b l k_s d q r₁Law r₂Law r₃Law m₀
      hn_b hl hks hd hq hm₀ hMLWE).trans
    (bdlop_hiding_indistinguishable_uniform n_b l k_s d q r₁Law r₂Law r₃Law m₁
      hn_b hl hks hd hq hm₁ hMLWE).symm

/-! ### Algebraic Sigma Relation Proofs (Non-ZK) -/

/-- Compute a masked opening response `z = y + c · r` over `ℤ[X] / (X^d + 1)`. -/
@[expose] def bdlopOpeningRespond {k d : ℕ}
    (y r : Fin k → Fin d → ℤ) (c : Fin d → ℤ) : Fin k → Fin d → ℤ :=
  fun j => y j + negacyclicMul c (r j)

/-- Verifier for an exact-message BDLOP opening proof: checks short response `‖z‖_∞ ≤ B_z`
and both `A₁ · z = w.t₁ + c · com.t₁` and `A₂ · z + c · m = w.t₂ + c · com.t₂`. -/
@[expose] def BDLOPOpeningVerify {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (m : Fin l → Fin d → ZMod q) (B_z : ℕ) (w : BDLOPCommitment d q n_b l)
    (c : Fin d → ℤ) (z : Fin k → Fin d → ℤ) : Prop :=
  (∀ j i, |z j i| ≤ B_z) ∧
  moduleSISMap key.A₁ (fun j i => (z j i : ZMod q)) =
    w.t₁ + (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com.t₁ i)) ∧
  moduleSISMap key.A₂ (fun j i => (z j i : ZMod q)) +
      (fun i => negacyclicMul (fun t => (c t : ZMod q)) (m i)) =
    w.t₂ + (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com.t₂ i))

private theorem moduleSISMap_bdlopOpeningRespond {d q n_b k : ℕ}
    (A : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
    (y r : Fin k → Fin d → ℤ) (c : Fin d → ℤ) :
    moduleSISMap A (fun j i => (bdlopOpeningRespond y r c j i : ZMod q)) =
      moduleSISMap A (fun j i => (y j i : ZMod q)) +
        fun i => negacyclicMul (fun t => (c t : ZMod q))
          (moduleSISMap A (fun j i => (r j i : ZMod q)) i) := by
  change moduleSISMap A (castPolyVec (y + polyScale c r)) = _
  rw [castPolyVec_add, castPolyVec_polyScale, moduleSISMap_add]
  unfold polyScale
  rw [moduleSISMap_negacyclicMul]
  rfl

/-- **Completeness of the BDLOP Opening Proof**: for any honest commitment
`com = bdlopCommit key r m`, mask `w = bdlopCommit key y 0`, and response `z = y + c · r`
within `‖z‖_∞ ≤ B_z`, the opening verifier accepts. -/
theorem bdlop_openingProof_complete {d q n_b l k B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (r y : Fin k → Fin d → ℤ) (m : Fin l → Fin d → ZMod q)
    (c : Fin d → ℤ) (hz : ∀ j i, |bdlopOpeningRespond y r c j i| ≤ B_z) :
    BDLOPOpeningVerify key (bdlopCommit key (fun j i => (r j i : ZMod q)) m) m B_z
      (bdlopCommit key (fun j i => (y j i : ZMod q)) 0) c (bdlopOpeningRespond y r c) := by
  refine ⟨hz, moduleSISMap_bdlopOpeningRespond key.A₁ y r c, ?_⟩
  change moduleSISMap key.A₂ (fun j i => (bdlopOpeningRespond y r c j i : ZMod q)) +
      polyScale (castPoly (q := q) c).coeffs m =
    (moduleSISMap key.A₂ (castPolyVec y) + 0) +
      polyScale (castPoly (q := q) c).coeffs (moduleSISMap key.A₂ (castPolyVec r) + m)
  rw [moduleSISMap_bdlopOpeningRespond key.A₂ y r c, polyScale_add_right, add_zero]
  have hcc : (castPoly (q := q) c).coeffs = fun t => (c t : ZMod q) := funext fun _ => rfl
  unfold polyScale
  simp only [hcc]
  abel

private theorem bdlop_diff_relaxed_core {d q n_b l k B_c B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (w₁ : Fin n_b → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q)
    {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (castPoly (q := q) (c₁ - c₂)))
    (hb₁ : ∀ j i, |z₁ j i| ≤ B_z) (hb₂ : ∀ j i, |z₂ j i| ≤ B_z)
    (hA₁ : moduleSISMap key.A₁ (castPolyVec z₁) =
      w₁ + polyScale (castPoly (q := q) c₁).coeffs com.t₁)
    (hA₂ : moduleSISMap key.A₁ (castPolyVec z₂) =
      w₁ + polyScale (castPoly (q := q) c₂).coeffs com.t₁)
    (hmsg : moduleSISMap key.A₂ (castPolyVec (z₁ - z₂)) +
        polyScale (castPoly (q := q) (c₁ - c₂)).coeffs m =
      polyScale (castPoly (q := q) (c₁ - c₂)).coeffs com.t₂) :
    IsBDLOPRelaxedOpening key com ⟨c₁ - c₂, z₁ - z₂, m⟩ (2 * B_c) (2 * B_z) := by
  refine ⟨hunit, fun i => ?_, fun j i => ?_, ?_, hmsg⟩
  · calc |c₁ i - c₂ i| ≤ |c₁ i| + |c₂ i| := abs_sub _ _
      _ ≤ (B_c : ℤ) + B_c := add_le_add (hc₁ i) (hc₂ i)
      _ = ((2 * B_c : ℕ) : ℤ) := by push_cast; ring
  · calc |z₁ j i - z₂ j i| ≤ |z₁ j i| + |z₂ j i| := abs_sub _ _
      _ ≤ (B_z : ℤ) + B_z := add_le_add (hb₁ j i) (hb₂ j i)
      _ = ((2 * B_z : ℕ) : ℤ) := by push_cast; ring
  · change moduleSISMap key.A₁ (castPolyVec (z₁ - z₂)) =
      polyScale (castPoly (q := q) (c₁ - c₂)).coeffs com.t₁
    rw [castPolyVec_sub, moduleSISMap_sub, hA₁, hA₂, castPoly_sub, Negacyclic.coeffs_sub,
      polyScale_sub_left]
    abel

/-- **2-Special Soundness of the BDLOP Opening Proof**: from any two accepting transcripts
`(w, c₁, z₁)` and `(w, c₂, z₂)` with common first message `w` and invertible challenge difference
`IsUnit (Negacyclic.castPoly (Negacyclic.ofCoeffs (c₁ - c₂)))`, `⟨c₁ - c₂, z₁ - z₂, m⟩` is a
valid relaxed opening of `com` with bounds `(2 * B_c, 2 * B_z)`. -/
theorem bdlop_openingProof_specialSound {d q n_b l k B_c B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (m : Fin l → Fin d → ZMod q) (w : BDLOPCommitment d q n_b l)
    {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂))))
    (h₁ : BDLOPOpeningVerify key com m B_z w c₁ z₁)
    (h₂ : BDLOPOpeningVerify key com m B_z w c₂ z₂) :
    IsBDLOPRelaxedOpening key com ⟨c₁ - c₂, z₁ - z₂, m⟩ (2 * B_c) (2 * B_z) := by
  refine bdlop_diff_relaxed_core key com w.t₁ m hc₁ hc₂ hunit h₁.1 h₂.1 h₁.2.1 h₂.2.1 ?_
  have hsub :
      (moduleSISMap key.A₂ (castPolyVec z₁) + polyScale (castPoly (q := q) c₁).coeffs m) -
      (moduleSISMap key.A₂ (castPolyVec z₂) + polyScale (castPoly (q := q) c₂).coeffs m) =
      (w.t₂ + polyScale (castPoly (q := q) c₁).coeffs com.t₂) -
      (w.t₂ + polyScale (castPoly (q := q) c₂).coeffs com.t₂) := by
    change (moduleSISMap key.A₂ (fun j i => (z₁ j i : ZMod q)) +
        fun i => negacyclicMul (fun t => (c₁ t : ZMod q)) (m i)) -
      (moduleSISMap key.A₂ (fun j i => (z₂ j i : ZMod q)) +
        fun i => negacyclicMul (fun t => (c₂ t : ZMod q)) (m i)) =
      (w.t₂ + fun i => negacyclicMul (fun t => (c₁ t : ZMod q)) (com.t₂ i)) -
      (w.t₂ + fun i => negacyclicMul (fun t => (c₂ t : ZMod q)) (com.t₂ i))
    rw [h₁.2.2, h₂.2.2]
  rw [castPolyVec_sub, moduleSISMap_sub, castPoly_sub, Negacyclic.coeffs_sub,
    polyScale_sub_left, polyScale_sub_left]
  have hlhs :
      moduleSISMap key.A₂ (castPolyVec z₁) - moduleSISMap key.A₂ (castPolyVec z₂) +
        (polyScale (castPoly (q := q) c₁).coeffs m -
          polyScale (castPoly (q := q) c₂).coeffs m) =
      (moduleSISMap key.A₂ (castPolyVec z₁) + polyScale (castPoly (q := q) c₁).coeffs m) -
        (moduleSISMap key.A₂ (castPolyVec z₂) +
          polyScale (castPoly (q := q) c₂).coeffs m) := by
    abel
  rw [hlhs, hsub]
  abel

/-- Hidden-message opening verifier: checks only the binding equation `A₁ · z = w₁ + c · com.t₁`
and short response `‖z‖_∞ ≤ B_z`, keeping the committed message `m` hidden. -/
@[expose] def BDLOPHiddenOpeningVerify {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l) (B_z : ℕ)
    (w₁ : Fin n_b → Fin d → ZMod q) (c : Fin d → ℤ) (z : Fin k → Fin d → ℤ) : Prop :=
  (∀ j i, |z j i| ≤ B_z) ∧
  moduleSISMap key.A₁ (fun j i => (z j i : ZMod q)) =
    w₁ + (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com.t₁ i))

/-- Extract the unique message `m = com.t₂ - f⁻¹ · (A₂ · r)` determined by a unit relaxation
factor `f` and opening vector `r`. -/
@[expose] noncomputable def extractRelaxedMsg {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {f : Fin d → ℤ} (hf : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs f)))
    (r : Fin k → Fin d → ℤ) : Fin l → Fin d → ZMod q :=
  fun i =>
    (Negacyclic.ofCoeffs (com.t₂ i) -
      (hf.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) *
        Negacyclic.ofCoeffs (moduleSISMap key.A₂ (fun j t => (r j t : ZMod q)) i)).coeffs

/-- The message extracted by `extractRelaxedMsg` satisfies `A₂ · r + f · m = f · com.t₂`. -/
theorem extractRelaxedMsg_spec {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {f : Fin d → ℤ} (hf : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs f)))
    (r : Fin k → Fin d → ℤ) :
    moduleSISMap key.A₂ (fun j i => (r j i : ZMod q)) +
        (fun i => negacyclicMul (fun t => (f t : ZMod q)) (extractRelaxedMsg key com hf r i)) =
      (fun i => negacyclicMul (fun t => (f t : ZMod q)) (com.t₂ i)) := by
  funext i
  have hc : (castPoly (q := q) f).coeffs = fun t => (f t : ZMod q) := rfl
  have hr : castPolyVec r = (fun j i => (r j i : ZMod q)) := rfl
  suffices h :
      Negacyclic.ofCoeffs
          (moduleSISMap key.A₂ (castPolyVec r) i +
            negacyclicMul (castPoly (q := q) f).coeffs (extractRelaxedMsg key com hf r i)) =
        Negacyclic.ofCoeffs (negacyclicMul (castPoly (q := q) f).coeffs (com.t₂ i)) by
    have h' := congrArg Negacyclic.coeffs h
    simpa only [Negacyclic.coeffs_ofCoeffs, hc, hr, Pi.add_apply] using h'
  have hinv : castPoly (q := q) f * (↑hf.unit⁻¹ : Negacyclic (ZMod q) d) = 1 := by
    have hmul : (↑hf.unit : Negacyclic (ZMod q) d) * ↑hf.unit⁻¹ = 1 := Units.mul_inv hf.unit
    rwa [hf.unit_spec] at hmul
  change Negacyclic.ofCoeffs (moduleSISMap key.A₂ (castPolyVec r) i) +
      castPoly (q := q) f *
        (Negacyclic.ofCoeffs (com.t₂ i) -
          (↑hf.unit⁻¹ : Negacyclic (ZMod q) d) *
            Negacyclic.ofCoeffs (moduleSISMap key.A₂ (castPolyVec r) i)) =
    castPoly (q := q) f * Negacyclic.ofCoeffs (com.t₂ i)
  rw [mul_sub, ← mul_assoc, hinv, one_mul]
  abel

/-- **2-Special Soundness for Hidden-Message Opening Proofs**: from two accepting transcripts
`(w₁, c₁, z₁)` and `(w₁, c₂, z₂)` with invertible challenge difference, `extractRelaxedMsg`
recovers a hidden message `m` giving a valid relaxed opening of `com`. -/
theorem bdlop_hiddenOpeningProof_specialSound {d q n_b l k B_c B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (w₁ : Fin n_b → Fin d → ZMod q)
    {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂))))
    (h₁ : BDLOPHiddenOpeningVerify key com B_z w₁ c₁ z₁)
    (h₂ : BDLOPHiddenOpeningVerify key com B_z w₁ c₂ z₂) :
    IsBDLOPRelaxedOpening key com
      ⟨c₁ - c₂, z₁ - z₂, extractRelaxedMsg key com hunit (z₁ - z₂)⟩ (2 * B_c) (2 * B_z) :=
  bdlop_diff_relaxed_core key com w₁ _ hc₁ hc₂ hunit h₁.1 h₂.1 h₁.2 h₂.2
    (extractRelaxedMsg_spec key com hunit (z₁ - z₂))

/-- Augmented Module-SIS matrix `[A₁ | -t₁]` embedding the opening equation `w₁ = A₁ · z - c · t₁`
into `[A₁ | -t₁] · (z, c)`. -/
@[expose] def bdlopAugmentedMatrix {d q n_b k : ℕ}
    (A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
    (t₁ : Fin n_b → Fin d → ZMod q) :
    Matrix (Fin n_b) (Fin (k + 1)) (Fin d → ZMod q) :=
  Matrix.of fun i => Fin.snoc (A₁ i) (-t₁ i)

/-- Applying `moduleSISMap` to `bdlopAugmentedMatrix A₁ t₁` and `Fin.snoc z c` computes
`A₁ · z - c · t₁`. -/
theorem moduleSISMap_bdlopAugmentedMatrix {d q n_b k : ℕ}
    (A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
    (t₁ : Fin n_b → Fin d → ZMod q)
    (z : Fin k → Fin d → ZMod q) (c : Fin d → ZMod q) :
    moduleSISMap (bdlopAugmentedMatrix A₁ t₁) (Fin.snoc z c) =
      moduleSISMap A₁ z - fun i => negacyclicMul c (t₁ i) := by
  funext i
  simp only [moduleSISMap, bdlopAugmentedMatrix, Matrix.of_apply, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Pi.sub_apply, neg_negacyclicMul,
    negacyclicMul_comm (t₁ i) c, sub_eq_add_neg]

/-- Any `ModuleSIS.IsSolution` `w` of `bdlopAugmentedMatrix key.A₁ com.t₁` whose last coordinate
`f = w (Fin.last k)` reduces to a unit in `Negacyclic (ZMod q) d` yields a valid BDLOP relaxed
opening of `com`. -/
theorem bdlop_relaxedOpening_of_augmentedSolution {d q n_b l k β : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {w : Fin (k + 1) → Fin d → ℤ}
    (hsol : ModuleSIS.IsSolution (bdlopAugmentedMatrix key.A₁ com.t₁) β w)
    (hunit : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (w (Fin.last k))))) :
    IsBDLOPRelaxedOpening key com
      ⟨w (Fin.last k), Fin.init w, extractRelaxedMsg key com hunit (Fin.init w)⟩ β β := by
  refine ⟨hunit, fun i => hsol.2.1 (Fin.last k) i, fun j i => hsol.2.1 j.castSucc i, ?_,
    extractRelaxedMsg_spec key com hunit (Fin.init w)⟩
  have hsnoc : castPolyVec (q := q) w =
      Fin.snoc (castPolyVec (q := q) (Fin.init w)) (castPoly (q := q) (w (Fin.last k))).coeffs := by
    funext j i
    refine Fin.lastCases ?_ (fun _ => ?_) j
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]; rfl
  have hzero : moduleSISMap (bdlopAugmentedMatrix key.A₁ com.t₁) (castPolyVec (q := q) w) = 0 :=
    hsol.2.2
  rw [hsnoc, moduleSISMap_bdlopAugmentedMatrix] at hzero
  exact sub_eq_zero.mp hzero

/-! #### Linear and Auxiliary-Commitment Masked Multiplicative Relation Checks -/

/-- Extract the single message polynomial of a rank-`1` BDLOP commitment in
`Negacyclic (ZMod q) d`. -/
@[expose] def bdlopMsgPoly {d q : ℕ} (v : Fin 1 → Fin d → ZMod q) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs (v 0)

/-- Evaluate the single-row message inner product `a₂ · z` in `Negacyclic (ZMod q) d`. -/
@[expose] def bdlopA₂Dot {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k) (z : Fin k → Fin d → ℤ) :
    Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs (moduleSISMap key.A₂ (fun j i => (z j i : ZMod q)) 0)

/-- Masked message evaluation `f(c, z) = c · t₂ - a₂ · z` in `Negacyclic (ZMod q) d`. -/
@[expose] def bdlopMaskedEval {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com : BDLOPCommitment d q n_b 1) (c : Fin d → ℤ) (z : Fin k → Fin d → ℤ) :
    Negacyclic (ZMod q) d :=
  Negacyclic.castPoly (Negacyclic.ofCoeffs c) * bdlopMsgPoly com.t₂ - bdlopA₂Dot key z

private theorem bdlopA₂Dot_add {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (y z : Fin k → Fin d → ℤ) :
    bdlopA₂Dot key (y + z) = bdlopA₂Dot key y + bdlopA₂Dot key z := by
  ext i
  change moduleSISMap key.A₂ (castPolyVec (y + z)) 0 i =
    (moduleSISMap key.A₂ (castPolyVec y) + moduleSISMap key.A₂ (castPolyVec z)) 0 i
  rw [castPolyVec_add, moduleSISMap_add]

private theorem bdlopA₂Dot_sub {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (y z : Fin k → Fin d → ℤ) :
    bdlopA₂Dot key (y - z) = bdlopA₂Dot key y - bdlopA₂Dot key z := by
  ext i
  change moduleSISMap key.A₂ (castPolyVec (y - z)) 0 i =
    (moduleSISMap key.A₂ (castPolyVec y) - moduleSISMap key.A₂ (castPolyVec z)) 0 i
  rw [castPolyVec_sub, moduleSISMap_sub]

private theorem bdlopA₂Dot_polyScale {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (c : Fin d → ℤ) (r : Fin k → Fin d → ℤ) :
    bdlopA₂Dot key (polyScale c r) = castPoly (q := q) c * bdlopA₂Dot key r := by
  ext i
  change moduleSISMap key.A₂ (castPolyVec (polyScale c r)) 0 i =
    (castPoly (q := q) c * bdlopA₂Dot key r).coeffs i
  rw [castPolyVec_polyScale]
  unfold polyScale
  rw [moduleSISMap_negacyclicMul]
  simp [bdlopA₂Dot, castPoly]

private theorem bdlopMaskedEval_honest {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (r y : Fin k → Fin d → ℤ) (m : Negacyclic (ZMod q) d) (c : Fin d → ℤ) :
    bdlopMaskedEval key (bdlopCommit key (fun j i => (r j i : ZMod q)) (fun _ => m.coeffs)) c
        (bdlopOpeningRespond y r c) =
      castPoly (q := q) c * m - bdlopA₂Dot key y := by
  have hmsg : bdlopMsgPoly (bdlopCommit key (fun j i => (r j i : ZMod q))
      (fun _ => m.coeffs)).t₂ = bdlopA₂Dot key r + m := by
    ext i
    simp [bdlopMsgPoly, bdlopCommit, bdlopA₂Dot]
  rw [bdlopMaskedEval, hmsg]
  change castPoly (q := q) c * (bdlopA₂Dot key r + m) - bdlopA₂Dot key (y + polyScale c r) = _
  rw [bdlopA₂Dot_add, bdlopA₂Dot_polyScale]
  ring

private theorem bdlopMaskedEval_sub_eq_mul_extracted {d q n_b k : ℕ}
    (key : BDLOPKey d q n_b 1 k) (com : BDLOPCommitment d q n_b 1)
    {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hunit : IsUnit (castPoly (q := q) (c₁ - c₂))) :
    bdlopMaskedEval key com c₁ z₁ - bdlopMaskedEval key com c₂ z₂ =
      (castPoly (q := q) c₁ - castPoly (q := q) c₂) *
        bdlopMsgPoly (extractRelaxedMsg key com hunit (z₁ - z₂)) := by
  have hu : (hunit.unit : Negacyclic (ZMod q) d) = castPoly (q := q) c₁ - castPoly (q := q) c₂ := by
    rw [hunit.unit_spec, castPoly_sub]
  have hmsg : bdlopMsgPoly (extractRelaxedMsg key com hunit (z₁ - z₂)) =
      bdlopMsgPoly com.t₂ - (hunit.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) *
        bdlopA₂Dot key (z₁ - z₂) := by
    ext i
    simp [bdlopMsgPoly, extractRelaxedMsg, bdlopA₂Dot]
  rw [bdlopMaskedEval, bdlopMaskedEval, hmsg, mul_sub, ← hu, ← mul_assoc, Units.mul_inv,
    one_mul, hu, sub_mul, bdlopA₂Dot_sub]
  ring

/-- Shared response triple `(z₁, z₂, z₃)` for three-commitment BDLOP linear relation checks. -/
structure BDLOPTripleResponse (d k : ℕ) where
  /-- Opening response for `com₁`. -/
  z₁ : Fin k → Fin d → ℤ
  /-- Opening response for `com₂`. -/
  z₂ : Fin k → Fin d → ℤ
  /-- Opening response for `com₃`. -/
  z₃ : Fin k → Fin d → ℤ

/-- Compute the honest response triple `zᵢ = yᵢ + c · rᵢ`. -/
@[expose] def bdlopTripleRespond {d k : ℕ} (y₁ y₂ y₃ r₁ r₂ r₃ : Fin k → Fin d → ℤ)
    (c : Fin d → ℤ) : BDLOPTripleResponse d k where
  z₁ := bdlopOpeningRespond y₁ r₁ c
  z₂ := bdlopOpeningRespond y₂ r₂ c
  z₃ := bdlopOpeningRespond y₃ r₃ c

/-! #### Linear Relation Proof (`m₃ = α * m₁ + β * m₂ + γ`) -/

/-- First prover message for the BDLOP linear-relation check `m₃ = α * m₁ + β * m₂ + γ` across
three commitments `(com₁, com₂, com₃)`. -/
structure BDLOPLinCommit (d q n_b : ℕ) where
  /-- Binding mask `w₁ = A₁ · y₁`. -/
  w₁ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₂ = A₁ · y₂`. -/
  w₂ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₃ = A₁ · y₃`. -/
  w₃ : Fin n_b → Fin d → ZMod q
  /-- Linear combination of `a₂ · yᵢ` canceling the mask terms in the `t₂` check. -/
  v : Negacyclic (ZMod q) d

/-- Honest first prover message for the linear relation `m₃ = α * m₁ + β * m₂ + γ`. -/
@[expose] def bdlopLinCommit {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (α β : Negacyclic (ZMod q) d) (y₁ y₂ y₃ : Fin k → Fin d → ℤ) : BDLOPLinCommit d q n_b where
  w₁ := moduleSISMap key.A₁ (fun j i => (y₁ j i : ZMod q))
  w₂ := moduleSISMap key.A₁ (fun j i => (y₂ j i : ZMod q))
  w₃ := moduleSISMap key.A₁ (fun j i => (y₃ j i : ZMod q))
  v := bdlopA₂Dot key y₃ - α * bdlopA₂Dot key y₁ - β * bdlopA₂Dot key y₂

/-- Verifier predicate for the BDLOP linear-relation check `m₃ = α * m₁ + β * m₂ + γ`. -/
@[expose] def BDLOPLinVerify {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1)
    (α β γ : Negacyclic (ZMod q) d) (B_z : ℕ)
    (msg : BDLOPLinCommit d q n_b) (c : Fin d → ℤ) (resp : BDLOPTripleResponse d k) : Prop :=
  BDLOPHiddenOpeningVerify key com₁ B_z msg.w₁ c resp.z₁ ∧
  BDLOPHiddenOpeningVerify key com₂ B_z msg.w₂ c resp.z₂ ∧
  BDLOPHiddenOpeningVerify key com₃ B_z msg.w₃ c resp.z₃ ∧
  α * bdlopMaskedEval key com₁ c resp.z₁ + β * bdlopMaskedEval key com₂ c resp.z₂ -
      bdlopMaskedEval key com₃ c resp.z₃ + Negacyclic.castPoly (Negacyclic.ofCoeffs c) * γ = msg.v

/-- Algebraic transcript simulator for `BDLOPLinVerify`: given `com₁, com₂, com₃, c, resp`, computes
the unique first message `(w₁, w₂, w₃, v)` making all four verifier equations hold. -/
@[expose] def bdlopLinSim {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (α β γ : Negacyclic (ZMod q) d)
    (c : Fin d → ℤ) (resp : BDLOPTripleResponse d k) : BDLOPLinCommit d q n_b where
  w₁ := moduleSISMap key.A₁ (fun j i => (resp.z₁ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₁.t₁ i))
  w₂ := moduleSISMap key.A₁ (fun j i => (resp.z₂ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₂.t₁ i))
  w₃ := moduleSISMap key.A₁ (fun j i => (resp.z₃ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₃.t₁ i))
  v := α * bdlopMaskedEval key com₁ c resp.z₁ + β * bdlopMaskedEval key com₂ c resp.z₂ -
    bdlopMaskedEval key com₃ c resp.z₃ + Negacyclic.castPoly (Negacyclic.ofCoeffs c) * γ

/-- Any response triple within `B_z` makes `bdlopLinSim` satisfy `BDLOPLinVerify`. -/
theorem bdlopLinVerify_bdlopLinSim {d q n_b k B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (α β γ : Negacyclic (ZMod q) d)
    (c : Fin d → ℤ) (resp : BDLOPTripleResponse d k)
    (hz₁ : ∀ j i, |resp.z₁ j i| ≤ B_z) (hz₂ : ∀ j i, |resp.z₂ j i| ≤ B_z)
    (hz₃ : ∀ j i, |resp.z₃ j i| ≤ B_z) :
    BDLOPLinVerify key com₁ com₂ com₃ α β γ B_z
      (bdlopLinSim key com₁ com₂ com₃ α β γ c resp) c resp :=
  ⟨⟨hz₁, (sub_add_cancel _ _).symm⟩, ⟨hz₂, (sub_add_cancel _ _).symm⟩,
    ⟨hz₃, (sub_add_cancel _ _).symm⟩, rfl⟩

/-- **Completeness of the BDLOP Linear-Relation Check** (`m₃ = α * m₁ + β * m₂ + γ`). -/
theorem bdlop_linProof_complete {d q n_b k B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (r₁ r₂ r₃ y₁ y₂ y₃ : Fin k → Fin d → ℤ)
    (m₁ m₂ m₃ α β γ : Negacyclic (ZMod q) d) (c : Fin d → ℤ)
    (hrel : m₃ = α * m₁ + β * m₂ + γ)
    (hz₁ : ∀ j i, |bdlopOpeningRespond y₁ r₁ c j i| ≤ B_z)
    (hz₂ : ∀ j i, |bdlopOpeningRespond y₂ r₂ c j i| ≤ B_z)
    (hz₃ : ∀ j i, |bdlopOpeningRespond y₃ r₃ c j i| ≤ B_z) :
    BDLOPLinVerify key
      (bdlopCommit key (fun j i => (r₁ j i : ZMod q)) (fun _ => m₁.coeffs))
      (bdlopCommit key (fun j i => (r₂ j i : ZMod q)) (fun _ => m₂.coeffs))
      (bdlopCommit key (fun j i => (r₃ j i : ZMod q)) (fun _ => m₃.coeffs))
      α β γ B_z (bdlopLinCommit key α β y₁ y₂ y₃) c
      (bdlopTripleRespond y₁ y₂ y₃ r₁ r₂ r₃ c) := by
  refine ⟨⟨hz₁, moduleSISMap_bdlopOpeningRespond key.A₁ y₁ r₁ c⟩,
    ⟨hz₂, moduleSISMap_bdlopOpeningRespond key.A₁ y₂ r₂ c⟩,
    ⟨hz₃, moduleSISMap_bdlopOpeningRespond key.A₁ y₃ r₃ c⟩, ?_⟩
  simp only [bdlopTripleRespond, bdlopMaskedEval_honest, bdlopLinCommit, hrel]
  ring

/-- **2-Challenge Relaxed Soundness of the BDLOP Linear-Relation Check**: from two accepting
transcripts with invertible challenge difference, we extract valid relaxed openings of
`(com₁, com₂, com₃)` whose messages satisfy `m₃ = α * m₁ + β * m₂ + γ`. -/
theorem bdlop_linProof_relaxedSound {d q n_b k B_c B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1)
    (α β γ : Negacyclic (ZMod q) d) (msg : BDLOPLinCommit d q n_b)
    {c₁ c₂ : Fin d → ℤ} {resp₁ resp₂ : BDLOPTripleResponse d k}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂))))
    (h₁ : BDLOPLinVerify key com₁ com₂ com₃ α β γ B_z msg c₁ resp₁)
    (h₂ : BDLOPLinVerify key com₁ com₂ com₃ α β γ B_z msg c₂ resp₂) :
    let m₁ := extractRelaxedMsg key com₁ hunit (resp₁.z₁ - resp₂.z₁)
    let m₂ := extractRelaxedMsg key com₂ hunit (resp₁.z₂ - resp₂.z₂)
    let m₃ := extractRelaxedMsg key com₃ hunit (resp₁.z₃ - resp₂.z₃)
    IsBDLOPRelaxedOpening key com₁ ⟨c₁ - c₂, resp₁.z₁ - resp₂.z₁, m₁⟩ (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key com₂ ⟨c₁ - c₂, resp₁.z₂ - resp₂.z₂, m₂⟩ (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key com₃ ⟨c₁ - c₂, resp₁.z₃ - resp₂.z₃, m₃⟩ (2 * B_c) (2 * B_z) ∧
    bdlopMsgPoly m₃ = α * bdlopMsgPoly m₁ + β * bdlopMsgPoly m₂ + γ := by
  refine ⟨bdlop_hiddenOpeningProof_specialSound key com₁ msg.w₁ hc₁ hc₂ hunit h₁.1 h₂.1,
    bdlop_hiddenOpeningProof_specialSound key com₂ msg.w₂ hc₁ hc₂ hunit h₁.2.1 h₂.2.1,
    bdlop_hiddenOpeningProof_specialSound key com₃ msg.w₃ hc₁ hc₂ hunit h₁.2.2.1 h₂.2.2.1, ?_⟩
  have hsub :
      (castPoly (q := q) c₁ - castPoly (q := q) c₂) *
        (α * bdlopMsgPoly (extractRelaxedMsg key com₁ hunit (resp₁.z₁ - resp₂.z₁)) +
         β * bdlopMsgPoly (extractRelaxedMsg key com₂ hunit (resp₁.z₂ - resp₂.z₂)) + γ -
         bdlopMsgPoly (extractRelaxedMsg key com₃ hunit (resp₁.z₃ - resp₂.z₃))) = 0 := by
    have he1 := bdlopMaskedEval_sub_eq_mul_extracted key com₁ (z₁ := resp₁.z₁) (z₂ := resp₂.z₁)
      hunit
    have he2 := bdlopMaskedEval_sub_eq_mul_extracted key com₂ (z₁ := resp₁.z₂) (z₂ := resp₂.z₂)
      hunit
    have he3 := bdlopMaskedEval_sub_eq_mul_extracted key com₃ (z₁ := resp₁.z₃) (z₂ := resp₂.z₃)
      hunit
    linear_combination h₁.2.2.2 - h₂.2.2.2 - α * he1 - β * he2 + he3
  have hu : IsUnit (castPoly (q := q) c₁ - castPoly (q := q) c₂) := by rwa [← castPoly_sub]
  exact (sub_eq_zero.mp (hu.mul_right_eq_zero.mp hsub)).symm

/-! #### Auxiliary-Commitment Masked Multiplicative Relation Check (`m₃ = m₁ * m₂`) -/

/-- First prover message for the auxiliary-commitment BDLOP multiplicative relation check
`m₃ = m₁ * m₂` across `(com₁, com₂, com₃)`. Rather than revealing `(a₂ · y₁)(a₂ · y₂)` and
`a₂ · y₃ - m₁(a₂ · y₂) - m₂(a₂ · y₁)` in the clear, `v₁` is committed inside `com₀` and the
degree-0 mask is blinded as `v = (a₂ · y₁)(a₂ · y₂) + a₂ · y₀`. -/
@[ext]
structure BDLOPMulCommit (d q n_b : ℕ) where
  /-- Auxiliary commitment `com₀` to `v₁ = a₂ · y₃ - m₁(a₂ · y₂) - m₂(a₂ · y₁)`. -/
  com₀ : BDLOPCommitment d q n_b 1
  /-- Binding mask `w₁ = A₁ · y₁`. -/
  w₁ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₂ = A₁ · y₂`. -/
  w₂ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₃ = A₁ · y₃`. -/
  w₃ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₀ = A₁ · y₀` for the auxiliary commitment `com₀`. -/
  w₀ : Fin n_b → Fin d → ZMod q
  /-- Masked degree-0 product term `v = (a₂ · y₁) * (a₂ · y₂) + a₂ · y₀`. -/
  v : Negacyclic (ZMod q) d

/-- Response tuple `(z₁, z₂, z₃, z₀)` for the auxiliary-commitment BDLOP multiplicative check. -/
@[ext]
structure BDLOPMulResponse (d k : ℕ) where
  /-- Opening response for `com₁`. -/
  z₁ : Fin k → Fin d → ℤ
  /-- Opening response for `com₂`. -/
  z₂ : Fin k → Fin d → ℤ
  /-- Opening response for `com₃`. -/
  z₃ : Fin k → Fin d → ℤ
  /-- Opening response for `com₀`. -/
  z₀ : Fin k → Fin d → ℤ

/-- Honest response tuple `zᵢ = yᵢ + c · rᵢ` for `i ∈ {1, 2, 3, 0}`. -/
@[expose] def bdlopMulRespond {d k : ℕ}
    (y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ : Fin k → Fin d → ℤ) (c : Fin d → ℤ) : BDLOPMulResponse d k where
  z₁ := bdlopOpeningRespond y₁ r₁ c
  z₂ := bdlopOpeningRespond y₂ r₂ c
  z₃ := bdlopOpeningRespond y₃ r₃ c
  z₀ := bdlopOpeningRespond y₀ r₀ c

/-- Honest first prover message for the auxiliary-commitment multiplicative relation check
`m₃ = m₁ * m₂`, masking the cross term inside `com₀` and the degree-0 product with `a₂ · y₀`. -/
@[expose] def bdlopMulCommit {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (m₁ m₂ : Negacyclic (ZMod q) d) (y₁ y₂ y₃ y₀ r₀ : Fin k → Fin d → ℤ) :
    BDLOPMulCommit d q n_b where
  com₀ := bdlopCommit key (fun j i => (r₀ j i : ZMod q))
    (fun _ => (bdlopA₂Dot key y₃ - m₁ * bdlopA₂Dot key y₂ - m₂ * bdlopA₂Dot key y₁).coeffs)
  w₁ := moduleSISMap key.A₁ (fun j i => (y₁ j i : ZMod q))
  w₂ := moduleSISMap key.A₁ (fun j i => (y₂ j i : ZMod q))
  w₃ := moduleSISMap key.A₁ (fun j i => (y₃ j i : ZMod q))
  w₀ := moduleSISMap key.A₁ (fun j i => (y₀ j i : ZMod q))
  v := bdlopA₂Dot key y₁ * bdlopA₂Dot key y₂ + bdlopA₂Dot key y₀

/-- Verifier predicate for the auxiliary-commitment BDLOP multiplicative relation check
`m₃ = m₁ * m₂`: checks all four hidden-message opening equations (`com₁, com₂, com₃, msg.com₀`)
and `f₁(c) * f₂(c) - c * f₃(c) - f₀(c) = msg.v`. -/
@[expose] def BDLOPMulVerify {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (B_z : ℕ)
    (msg : BDLOPMulCommit d q n_b) (c : Fin d → ℤ) (resp : BDLOPMulResponse d k) : Prop :=
  BDLOPHiddenOpeningVerify key com₁ B_z msg.w₁ c resp.z₁ ∧
  BDLOPHiddenOpeningVerify key com₂ B_z msg.w₂ c resp.z₂ ∧
  BDLOPHiddenOpeningVerify key com₃ B_z msg.w₃ c resp.z₃ ∧
  BDLOPHiddenOpeningVerify key msg.com₀ B_z msg.w₀ c resp.z₀ ∧
  bdlopMaskedEval key com₁ c resp.z₁ * bdlopMaskedEval key com₂ c resp.z₂ -
      Negacyclic.castPoly (Negacyclic.ofCoeffs c) * bdlopMaskedEval key com₃ c resp.z₃ -
      bdlopMaskedEval key msg.com₀ c resp.z₀ = msg.v

/-- Algebraic transcript simulator for `BDLOPMulVerify`: given `(com₁, com₂, com₃, com₀, c, resp)`
with `‖resp.zᵢ‖_∞ ≤ B_z`, reconstructs the unique masks `(w₁, w₂, w₃, w₀)` and `v` accepted by
`BDLOPMulVerify`. -/
@[expose] def bdlopMulSim {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ com₀ : BDLOPCommitment d q n_b 1)
    (c : Fin d → ℤ) (resp : BDLOPMulResponse d k) : BDLOPMulCommit d q n_b where
  com₀ := com₀
  w₁ := moduleSISMap key.A₁ (fun j i => (resp.z₁ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₁.t₁ i))
  w₂ := moduleSISMap key.A₁ (fun j i => (resp.z₂ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₂.t₁ i))
  w₃ := moduleSISMap key.A₁ (fun j i => (resp.z₃ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₃.t₁ i))
  w₀ := moduleSISMap key.A₁ (fun j i => (resp.z₀ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₀.t₁ i))
  v := bdlopMaskedEval key com₁ c resp.z₁ * bdlopMaskedEval key com₂ c resp.z₂ -
    Negacyclic.castPoly (Negacyclic.ofCoeffs c) * bdlopMaskedEval key com₃ c resp.z₃ -
    bdlopMaskedEval key com₀ c resp.z₀

/-- Any response tuple within `B_z` makes `bdlopMulSim` satisfy `BDLOPMulVerify`. -/
theorem bdlopMulVerify_bdlopMulSim {d q n_b k B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ com₀ : BDLOPCommitment d q n_b 1)
    (c : Fin d → ℤ) (resp : BDLOPMulResponse d k)
    (hz₁ : ∀ j i, |resp.z₁ j i| ≤ B_z) (hz₂ : ∀ j i, |resp.z₂ j i| ≤ B_z)
    (hz₃ : ∀ j i, |resp.z₃ j i| ≤ B_z) (hz₀ : ∀ j i, |resp.z₀ j i| ≤ B_z) :
    BDLOPMulVerify key com₁ com₂ com₃ B_z
      (bdlopMulSim key com₁ com₂ com₃ com₀ c resp) c resp :=
  ⟨⟨hz₁, (sub_add_cancel _ _).symm⟩, ⟨hz₂, (sub_add_cancel _ _).symm⟩,
    ⟨hz₃, (sub_add_cancel _ _).symm⟩, ⟨hz₀, (sub_add_cancel _ _).symm⟩, rfl⟩

/-- **Completeness of the BDLOP Multiplicative-Relation Check**: for honest commitments to
`m₁, m₂, m₃` with `m₃ = m₁ * m₂`, `bdlopMulCommit` and `bdlopMulRespond` satisfy `BDLOPMulVerify`
whenever the responses satisfy `‖zᵢ‖_∞ ≤ B_z`. -/
theorem bdlop_mulProof_complete {d q n_b k B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (r₁ r₂ r₃ r₀ y₁ y₂ y₃ y₀ : Fin k → Fin d → ℤ)
    (m₁ m₂ m₃ : Negacyclic (ZMod q) d) (c : Fin d → ℤ)
    (hmul : m₃ = m₁ * m₂)
    (hz₁ : ∀ j i, |bdlopOpeningRespond y₁ r₁ c j i| ≤ B_z)
    (hz₂ : ∀ j i, |bdlopOpeningRespond y₂ r₂ c j i| ≤ B_z)
    (hz₃ : ∀ j i, |bdlopOpeningRespond y₃ r₃ c j i| ≤ B_z)
    (hz₀ : ∀ j i, |bdlopOpeningRespond y₀ r₀ c j i| ≤ B_z) :
    BDLOPMulVerify key
      (bdlopCommit key (fun j i => (r₁ j i : ZMod q)) (fun _ => m₁.coeffs))
      (bdlopCommit key (fun j i => (r₂ j i : ZMod q)) (fun _ => m₂.coeffs))
      (bdlopCommit key (fun j i => (r₃ j i : ZMod q)) (fun _ => m₃.coeffs))
      B_z (bdlopMulCommit key m₁ m₂ y₁ y₂ y₃ y₀ r₀) c
      (bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c) := by
  refine ⟨⟨hz₁, moduleSISMap_bdlopOpeningRespond key.A₁ y₁ r₁ c⟩,
    ⟨hz₂, moduleSISMap_bdlopOpeningRespond key.A₁ y₂ r₂ c⟩,
    ⟨hz₃, moduleSISMap_bdlopOpeningRespond key.A₁ y₃ r₃ c⟩,
    ⟨hz₀, moduleSISMap_bdlopOpeningRespond key.A₁ y₀ r₀ c⟩, ?_⟩
  simp only [bdlopMulRespond, bdlopMulCommit, bdlopMaskedEval_honest, hmul]
  ring

private theorem bdlop_mulProof_extractOpenings {d q n_b k B_c B_z : ℕ}
    (key : BDLOPKey d q n_b 1 k) (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1)
    (msg : BDLOPMulCommit d q n_b) {c₁ c₂ : Fin d → ℤ} {resp₁ resp₂ : BDLOPMulResponse d k}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (castPoly (q := q) (c₁ - c₂)))
    (h₁ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₁ resp₁)
    (h₂ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₂ resp₂) :
    IsBDLOPRelaxedOpening key com₁
      ⟨c₁ - c₂, resp₁.z₁ - resp₂.z₁, extractRelaxedMsg key com₁ hunit (resp₁.z₁ - resp₂.z₁)⟩
      (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key com₂
      ⟨c₁ - c₂, resp₁.z₂ - resp₂.z₂, extractRelaxedMsg key com₂ hunit (resp₁.z₂ - resp₂.z₂)⟩
      (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key com₃
      ⟨c₁ - c₂, resp₁.z₃ - resp₂.z₃, extractRelaxedMsg key com₃ hunit (resp₁.z₃ - resp₂.z₃)⟩
      (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key msg.com₀
      ⟨c₁ - c₂, resp₁.z₀ - resp₂.z₀, extractRelaxedMsg key msg.com₀ hunit (resp₁.z₀ - resp₂.z₀)⟩
      (2 * B_c) (2 * B_z) :=
  ⟨bdlop_hiddenOpeningProof_specialSound key com₁ msg.w₁ hc₁ hc₂ hunit h₁.1 h₂.1,
   bdlop_hiddenOpeningProof_specialSound key com₂ msg.w₂ hc₁ hc₂ hunit h₁.2.1 h₂.2.1,
   bdlop_hiddenOpeningProof_specialSound key com₃ msg.w₃ hc₁ hc₂ hunit h₁.2.2.1 h₂.2.2.1,
   bdlop_hiddenOpeningProof_specialSound key msg.com₀ msg.w₀ hc₁ hc₂ hunit h₁.2.2.2.1 h₂.2.2.2.1⟩

private theorem quadratic_eq_zero_of_three_units {R : Type*} [CommRing R]
    {x₁ x₂ x₃ A B C : R}
    (hu₁₂ : IsUnit (x₁ - x₂)) (hu₁₃ : IsUnit (x₁ - x₃)) (hu₂₃ : IsUnit (x₂ - x₃))
    (h₁ : x₁ ^ 2 * A + x₁ * B + C = 0)
    (h₂ : x₂ ^ 2 * A + x₂ * B + C = 0)
    (h₃ : x₃ ^ 2 * A + x₃ * B + C = 0) : A = 0 := by
  have h12 : (x₁ + x₂) * A + B = 0 := hu₁₂.mul_right_eq_zero.mp (by linear_combination h₁ - h₂)
  have h13 : (x₁ + x₃) * A + B = 0 := hu₁₃.mul_right_eq_zero.mp (by linear_combination h₁ - h₃)
  exact hu₂₃.mul_right_eq_zero.mp (by linear_combination h12 - h13)

private theorem bdlopMaskedEval_affine {d q n_b k : ℕ}
    (key : BDLOPKey d q n_b 1 k) (com : BDLOPCommitment d q n_b 1)
    {c₁ c : Fin d → ℤ} {z₁ z : Fin k → Fin d → ℤ} {m : Fin 1 → Fin d → ZMod q}
    (hunit : IsUnit (castPoly (q := q) (c₁ - c)))
    (hm : m = extractRelaxedMsg key com hunit (z₁ - z)) :
    bdlopMaskedEval key com c z =
      castPoly (q := q) c * bdlopMsgPoly m -
        (castPoly (q := q) c₁ * bdlopMsgPoly m - bdlopMaskedEval key com c₁ z₁) := by
  have hd := bdlopMaskedEval_sub_eq_mul_extracted key com (z₁ := z₁) (z₂ := z) hunit
  rw [← hm] at hd
  linear_combination -hd

private theorem bdlop_mulProof_rel_eq {d q n_b k B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (msg : BDLOPMulCommit d q n_b)
    {c₁ c₂ c₃ : Fin d → ℤ} {resp₁ resp₂ resp₃ : BDLOPMulResponse d k}
    (hu₁₂ : IsUnit (castPoly (q := q) (c₁ - c₂)))
    (hu₁₃ : IsUnit (castPoly (q := q) (c₁ - c₃)))
    (hu₂₃ : IsUnit (castPoly (q := q) (c₂ - c₃)))
    (h₁ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₁ resp₁)
    (h₂ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₂ resp₂)
    (h₃ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₃ resp₃)
    (hm₁ : extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁) =
      extractRelaxedMsg key com₁ hu₁₃ (resp₁.z₁ - resp₃.z₁))
    (hm₂ : extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂) =
      extractRelaxedMsg key com₂ hu₁₃ (resp₁.z₂ - resp₃.z₂))
    (hm₃ : extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃) =
      extractRelaxedMsg key com₃ hu₁₃ (resp₁.z₃ - resp₃.z₃))
    (hm₀ : extractRelaxedMsg key msg.com₀ hu₁₂ (resp₁.z₀ - resp₂.z₀) =
      extractRelaxedMsg key msg.com₀ hu₁₃ (resp₁.z₀ - resp₃.z₀)) :
    bdlopMsgPoly (extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃)) =
      bdlopMsgPoly (extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁)) *
        bdlopMsgPoly (extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂)) := by
  let m₁ := extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁)
  let m₂ := extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂)
  let m₃ := extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃)
  let m₀ := extractRelaxedMsg key msg.com₀ hu₁₂ (resp₁.z₀ - resp₂.z₀)
  let u₁ := castPoly (q := q) c₁ * bdlopMsgPoly m₁ - bdlopMaskedEval key com₁ c₁ resp₁.z₁
  let u₂ := castPoly (q := q) c₁ * bdlopMsgPoly m₂ - bdlopMaskedEval key com₂ c₁ resp₁.z₂
  let u₃ := castPoly (q := q) c₁ * bdlopMsgPoly m₃ - bdlopMaskedEval key com₃ c₁ resp₁.z₃
  let u₀ := castPoly (q := q) c₁ * bdlopMsgPoly m₀ - bdlopMaskedEval key msg.com₀ c₁ resp₁.z₀
  have he12 := bdlopMaskedEval_affine key com₁ hu₁₂ (rfl : m₁ = _)
  have he22 := bdlopMaskedEval_affine key com₂ hu₁₂ (rfl : m₂ = _)
  have he32 := bdlopMaskedEval_affine key com₃ hu₁₂ (rfl : m₃ = _)
  have he02 := bdlopMaskedEval_affine key msg.com₀ hu₁₂ (rfl : m₀ = _)
  have he13 := bdlopMaskedEval_affine key com₁ hu₁₃ hm₁
  have he23 := bdlopMaskedEval_affine key com₂ hu₁₃ hm₂
  have he33 := bdlopMaskedEval_affine key com₃ hu₁₃ hm₃
  have he03 := bdlopMaskedEval_affine key msg.com₀ hu₁₃ hm₀
  have hq : bdlopMsgPoly m₁ * bdlopMsgPoly m₂ - bdlopMsgPoly m₃ = 0 :=
    quadratic_eq_zero_of_three_units
      (x₁ := castPoly (q := q) c₁) (x₂ := castPoly (q := q) c₂) (x₃ := castPoly (q := q) c₃)
      (B := u₃ - bdlopMsgPoly m₁ * u₂ - bdlopMsgPoly m₂ * u₁ - bdlopMsgPoly m₀)
      (C := u₁ * u₂ + u₀ - msg.v)
      (by rwa [← castPoly_sub]) (by rwa [← castPoly_sub]) (by rwa [← castPoly_sub])
      (by have hv := h₁.2.2.2.2; dsimp only [u₁, u₂, u₃, u₀] at *; linear_combination hv)
      (by have hv := h₂.2.2.2.2; rw [he12, he22, he32, he02] at hv; linear_combination hv)
      (by have hv := h₃.2.2.2.2; rw [he13, he23, he33, he03] at hv; linear_combination hv)
  exact (sub_eq_zero.mp hq).symm

/-- **3-Challenge Relaxed Soundness of the Auxiliary-Commitment Multiplicative Check**: from three
accepting transcripts at `c₁, c₂, c₃` with pairwise invertible differences, we extract EITHER
valid relaxed openings for `(com₁, com₂, com₃)` satisfying `m₃ = m₁ * m₂` OR a short `ModuleSIS`
solution for `key.A₁` of norm at most `8 * d * B_c * B_z`. -/
theorem bdlop_mulProof_relaxedSound {d q n_b k B_c B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (msg : BDLOPMulCommit d q n_b)
    {c₁ c₂ c₃ : Fin d → ℤ} {resp₁ resp₂ resp₃ : BDLOPMulResponse d k}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c) (hc₃ : ∀ i, |c₃ i| ≤ B_c)
    (hu₁₂ : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂))))
    (hu₁₃ : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₃))))
    (hu₂₃ : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₂ - c₃))))
    (h₁ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₁ resp₁)
    (h₂ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₂ resp₂)
    (h₃ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₃ resp₃) :
    (let m₁ := extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁)
     let m₂ := extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂)
     let m₃ := extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃)
     IsBDLOPRelaxedOpening key com₁ ⟨c₁ - c₂, resp₁.z₁ - resp₂.z₁, m₁⟩ (2 * B_c) (2 * B_z) ∧
     IsBDLOPRelaxedOpening key com₂ ⟨c₁ - c₂, resp₁.z₂ - resp₂.z₂, m₂⟩ (2 * B_c) (2 * B_z) ∧
     IsBDLOPRelaxedOpening key com₃ ⟨c₁ - c₂, resp₁.z₃ - resp₂.z₃, m₃⟩ (2 * B_c) (2 * B_z) ∧
     bdlopMsgPoly m₃ = bdlopMsgPoly m₁ * bdlopMsgPoly m₂) ∨
    (∃ z, ModuleSIS.IsSolution key.A₁ (8 * d * B_c * B_z) z) := by
  have hext₁₂ := bdlop_mulProof_extractOpenings key com₁ com₂ com₃ msg hc₁ hc₂ hu₁₂ h₁ h₂
  have hext₁₃ := bdlop_mulProof_extractOpenings key com₁ com₂ com₃ msg hc₁ hc₃ hu₁₃ h₁ h₃
  have hnorm : 2 * d * (2 * B_c) * (2 * B_z) = 8 * d * B_c * B_z := by ring
  by_cases hm₁ : extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁) =
      extractRelaxedMsg key com₁ hu₁₃ (resp₁.z₁ - resp₃.z₁)
  · by_cases hm₂ : extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂) =
        extractRelaxedMsg key com₂ hu₁₃ (resp₁.z₂ - resp₃.z₂)
    · by_cases hm₃ : extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃) =
          extractRelaxedMsg key com₃ hu₁₃ (resp₁.z₃ - resp₃.z₃)
      · by_cases hm₀ : extractRelaxedMsg key msg.com₀ hu₁₂ (resp₁.z₀ - resp₂.z₀) =
            extractRelaxedMsg key msg.com₀ hu₁₃ (resp₁.z₀ - resp₃.z₀)
        · exact Or.inl ⟨hext₁₂.1, hext₁₂.2.1, hext₁₂.2.2.1,
            bdlop_mulProof_rel_eq key com₁ com₂ com₃ msg hu₁₂ hu₁₃ hu₂₃
              h₁ h₂ h₃ hm₁ hm₂ hm₃ hm₀⟩
        · exact Or.inr ⟨_, hnorm ▸ bdlop_binding_of_moduleSIS key msg.com₀ hext₁₂.2.2.2
            hext₁₃.2.2.2 hm₀⟩
      · exact Or.inr ⟨_, hnorm ▸ bdlop_binding_of_moduleSIS key com₃ hext₁₂.2.2.1
          hext₁₃.2.2.1 hm₃⟩
    · exact Or.inr ⟨_, hnorm ▸ bdlop_binding_of_moduleSIS key com₂ hext₁₂.2.1 hext₁₃.2.1 hm₂⟩
  · exact Or.inr ⟨_, hnorm ▸ bdlop_binding_of_moduleSIS key com₁ hext₁₂.1 hext₁₃.1 hm₁⟩

end Cslib.Crypto
