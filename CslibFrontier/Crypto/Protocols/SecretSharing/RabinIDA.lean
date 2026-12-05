/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import Mathlib.LinearAlgebra.Lagrange

/-!
# Rabin Information Dispersal: Under-Threshold Coordinate Equivocation

Formalizes the algebraic partial-disclosure / under-threshold equivocation behavior of Rabin's
`(m, n)` Information Dispersal Algorithm ([Rabin1989], Section 2, pp. 337–340) over an arbitrary
field `F`:

* **Shared Encoding & Erasure Recovery (`Cslib.Code.reedSolomonEncode`,
  `Cslib.Code.reedSolomonErasureDecode`):** Dispersing an `m`-symbol block `msg : Fin m → F` along
  points `α : ι → F` (giving Vandermonde evaluation rows `(1, α i, …, (α i)^(m - 1))`,
  [Rabin1989], p. 339, via `Cslib.Code.reedSolomonEncode_eval_eq_sum`) and reconstructing from any
  `m ≤ S.card` distinct evaluation points ([Rabin1989], pp. 337–338, via
  `Cslib.Code.reedSolomonErasureDecode_reedSolomonEncode_eq`) live alongside
  `Cslib.Code.reedSolomon` in `CslibFrontier/Foundations/Data/Code/ReedSolomon.lean`.
* **Under-Threshold Equivocation (`underThreshold_equivocation_last`,
  `underThreshold_equivocation_const`):** Complementing [Rabin1989], Section 2, p. 340's remark
  that fewer than `m` shares can leak partial information (illustrated by the `ZMod 11` symmetric
  points `1` and `-1` uniquely determining `msg 1`), any observed subset `S` with `S.card < m`
  leaves coordinate `m - 1` (and, when `α` avoids `0` on `S`, coordinate `0`) completely
  unconstrained, without requiring distinctness of `α`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.RabinIDA.underThreshold_equivocation_last`:
  top-coordinate equivocation when `S.card < m`.
* `Cslib.Crypto.Protocols.SecretSharing.RabinIDA.underThreshold_equivocation_const`:
  constant-coordinate equivocation when `S.card < m` and `∀ i ∈ S, α i ≠ 0`.

## Scope

* Thin cryptographic protocol module over `Cslib.Code.reedSolomonEncode` focusing on single-block
  under-threshold coordinate equivocation; `IDAParams` is omitted so encoding and equivocation
  require only `α : ι → F`, while distinctness (`Set.InjOn α S`) is imposed solely by erasure
  recovery in `CslibFrontier/Foundations/Data/Code/ReedSolomon.lean`.
* Multi-block file packing, matrix inversion, bit-length accounting, running-time bounds, and
  computational short-share secret sharing (e.g., PRG-based SSMS) are out of scope.

## References

* [M. O. Rabin, *Efficient Dispersal of Information for Security, Load Balancing, and Fault
  Tolerance*][Rabin1989], Section 2 (pp. 337–340).
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.RabinIDA

open Cslib.Code Finset Polynomial

variable {F ι : Type*} [Field F]

/-- Top-coordinate equivocation ([Rabin1989], Section 2, p. 340): for any evaluation points
`α : ι → F`, any observed subset `S : Finset ι` with `S.card < m`, payload `msg : Fin m → F`, and
target `v : F`, there exists `msg'` producing the same `reedSolomonEncode α m` shares on `S`
with `msg' ⟨m - 1, _⟩ = v`. No distinctness hypothesis on `α` is needed. -/
theorem underThreshold_equivocation_last (α : ι → F) {m : ℕ}
    {S : Finset ι} (hS : S.card < m) (msg : Fin m → F) (v : F) :
    ∃ msg' : Fin m → F,
      (∀ i ∈ S, reedSolomonEncode α m msg' i = reedSolomonEncode α m msg i) ∧
        msg' ⟨m - 1, Nat.sub_lt (Nat.zero_lt_of_lt hS) one_pos⟩ = v := by
  classical
  let jLast : Fin m := ⟨m - 1, Nat.sub_lt (Nat.zero_lt_of_lt hS) one_pos⟩
  let z := Lagrange.nodal S α
  let f : F[X] := X ^ (m - 1 - S.card) * z
  have hmonic : f.Monic := (monic_X_pow _).mul Lagrange.nodal_monic
  have hnat : f.natDegree = m - 1 := by
    rw [(monic_X_pow _).natDegree_mul' Lagrange.nodal_ne_zero, natDegree_X_pow,
      Lagrange.natDegree_nodal]
    omega
  have hdeg : f ∈ degreeLT F m := mem_degreeLT.mpr <| by
    rw [degree_eq_natDegree hmonic.ne_zero, hnat]
    exact_mod_cast jLast.isLt
  let δ : Fin m → F := degreeLTEquiv F m ⟨f, hdeg⟩
  have hδj : δ jLast = 1 := by
    change f.coeff (m - 1) = 1
    rw [← hnat]
    exact hmonic.leadingCoeff
  let c : F := v - msg jLast
  refine ⟨msg + c • δ, fun i hi => ?_, ?_⟩
  · have hδi : reedSolomonEncode α m δ i = f.eval (α i) := by
      simp [reedSolomonEncode_apply, δ]
    have hfz : f.eval (α i) = 0 := by
      simp [f, z, Lagrange.eval_nodal_at_node hi]
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hδi, hfz, mul_zero, add_zero]
  · simp [jLast, hδj, c]

/-- Constant-coordinate equivocation ([Rabin1989], Section 2, p. 340): for any evaluation points
`α : ι → F`, any observed subset `S : Finset ι` with `S.card < m` on which `α` avoids `0`,
payload `msg : Fin m → F`, and target `v : F`, there exists `msg'` producing the same
`reedSolomonEncode α m` shares on `S` with `msg' ⟨0, _⟩ = v`.
No distinctness hypothesis on `α` is needed. -/
theorem underThreshold_equivocation_const (α : ι → F) {m : ℕ}
    {S : Finset ι} (hS : S.card < m)
    (hnz : ∀ i ∈ S, α i ≠ 0) (msg : Fin m → F) (v : F) :
    ∃ msg' : Fin m → F,
      (∀ i ∈ S, reedSolomonEncode α m msg' i = reedSolomonEncode α m msg i) ∧
        msg' ⟨0, Nat.zero_lt_of_lt hS⟩ = v := by
  classical
  let z := Lagrange.nodal S α
  have hdeg : z ∈ degreeLT F m := mem_degreeLT.mpr <|
    (Lagrange.degree_nodal (s := S) (v := α)).trans_lt (by exact_mod_cast hS)
  have hz0 : z.eval 0 ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun i hi h => hnz i hi h.symm
  let δ : Fin m → F := degreeLTEquiv F m ⟨z, hdeg⟩
  have hδ0 : δ ⟨0, Nat.zero_lt_of_lt hS⟩ = z.eval 0 := by
    change z.coeff 0 = z.eval 0
    exact coeff_zero_eq_eval_zero z
  let c : F := (v - msg ⟨0, Nat.zero_lt_of_lt hS⟩) * (z.eval 0)⁻¹
  refine ⟨msg + c • δ, fun i hi => ?_, ?_⟩
  · have hδi : reedSolomonEncode α m δ i = z.eval (α i) := by
      simp [reedSolomonEncode_apply, δ]
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hδi,
      Lagrange.eval_nodal_at_node hi, mul_zero, add_zero]
  · simp [hδ0, c, mul_assoc, inv_mul_cancel₀ hz0]

end Cslib.Crypto.Protocols.SecretSharing.RabinIDA
