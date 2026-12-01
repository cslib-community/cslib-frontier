/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.RabinIDA
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for Rabin IDA and Krawczyk Secret Sharing Made Short

Non-redundant finite witnesses over `ZMod 11` exercising
`Cslib.Crypto.Protocols.SecretSharing.RabinIDA`:

1. **`(3, 5)` Rabin IDA (`ZMod 11`):**
   - Exact recovery from two distinct `3`-element subsets `{0, 2, 4}` and `{1, 3, 4}`
     (`idaReconstruct_idaShare_eq`).
   - Under-threshold `{0, 1}` witnesses: nonzero kernel vector
     (`ida_underThreshold_nontrivial_kernel`),
     top-coordinate `j = 2` and constant-coordinate `j = 0` equivocation
     (`ida_underThreshold_equivocation_last`, `ida_underThreshold_equivocation_const`), plus an
     explicit negative witness showing evaluation points `1` and `10 = -1 (mod 11)` determine the
     middle coordinate `msg 1` from `{0, 1}` alone (motivating SSMS masking).
2. **`(3, 5)` Krawczyk OTP-keyed SSMS (`ZMod 11`):**
   - Exact recovery via `ssmsScheme.reconstruct` on `{0, 2, 4}` and `{1, 3, 4}`.
   - Exact `< 3` (`{0, 2}`) `PMF` privacy across `![2, 5, 9]` and `![7, 1, 4]`.
-/

public section

namespace CslibFrontierTests.Crypto.RabinIDA

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.RabinIDA

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Public evaluation points `1, 2, 3, 4, 5` in `ZMod 11` for `(3, 5)` tests. -/
@[expose] def evalPoints35 : Fin 5 → ZMod 11 := ![1, 2, 3, 4, 5]

/-- `(3, 5)` Rabin IDA parameters over `ZMod 11`. -/
@[expose] def ida35 : IDAParams (ZMod 11) 3 5 where
  le_n := by omega
  point := evalPoints35
  point_injective := by decide

/-- `(3, 5)` Shamir parameters over `ZMod 11` (`threshold = 2`). -/
@[expose] def shamir35 : Shamir.Params (ZMod 11) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point := evalPoints35
  point_injective := by decide
  point_nonzero := by decide

/-! ### 1. `(3, 5)` Rabin IDA over `ZMod 11`: recovery, dispersion, and linear leak boundary -/

/-- `(3, 5)` Rabin IDA recovers `msg = ![2, 5, 9]` from both `{0, 2, 4}` and `{1, 3, 4}`, while
under-threshold `{0, 1}` admits a nonzero kernel element, every value in `ZMod 11` for both
`msg 0` and `msg 2`, and a `0`-kernel witness over `![1, 10, 2, 3, 4]` where `{0, 1}` determines
`msg 1`. -/
theorem rabinIDA_35_zmod11_witness :
    let msg : Fin 3 → ZMod 11 := ![2, 5, 9]
    let S024 : Finset (Fin 5) := {0, 2, 4}
    let S134 : Finset (Fin 5) := {1, 3, 4}
    let S01 : Finset (Fin 5) := {0, 1}
    let idaSym : IDAParams (ZMod 11) 3 5 :=
      { le_n := by omega, point := ![1, 10, 2, 3, 4], point_injective := by decide }
    idaReconstruct ida35 S024 (fun i => idaShare ida35 msg i) = msg ∧
      idaReconstruct ida35 S134 (fun i => idaShare ida35 msg i) = msg ∧
      (∃ δ ≠ (0 : Fin 3 → ZMod 11), ∀ i ∈ S01, idaShare ida35 δ i = 0) ∧
      (∃ msg' : Fin 3 → ZMod 11,
        (∀ i ∈ S01, idaShare ida35 msg' i = idaShare ida35 msg i) ∧ msg' 2 = 4) ∧
      (∃ msg' : Fin 3 → ZMod 11,
        (∀ i ∈ S01, idaShare ida35 msg' i = idaShare ida35 msg i) ∧ msg' 0 = 7) ∧
      (∀ msg' : Fin 3 → ZMod 11,
        (∀ i ∈ S01, idaShare idaSym msg' i = idaShare idaSym msg i) → msg' 1 = msg 1) := by
  let msg : Fin 3 → ZMod 11 := ![2, 5, 9]
  let S024 : Finset (Fin 5) := {0, 2, 4}
  let S134 : Finset (Fin 5) := {1, 3, 4}
  let S01 : Finset (Fin 5) := {0, 1}
  let idaSym : IDAParams (ZMod 11) 3 5 :=
    { le_n := by omega, point := ![1, 10, 2, 3, 4], point_injective := by decide }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact idaReconstruct_idaShare_eq ida35 msg (by decide)
  · exact idaReconstruct_idaShare_eq ida35 msg (by decide)
  · exact ida_underThreshold_nontrivial_kernel ida35 (by decide)
  · exact ida_underThreshold_equivocation_last ida35 (by decide) msg 4
  · exact ida_underThreshold_equivocation_const ida35 (by decide) (by omega)
      (fun i _ => shamir35.point_nonzero i) msg 7
  · intro msg' h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have heval (v : Fin 3 → ZMod 11) (i : Fin 5) :
        idaShare idaSym v i = v 0 + v 1 * idaSym.point i + v 2 * idaSym.point i ^ 2 := by
      have hdeg : (Shamir.Polynomial.tailPolynomial 3 v).natDegree < 3 := by
        by_cases hp : Shamir.Polynomial.tailPolynomial 3 v = 0
        · simp [hp]
        · have hlt := Shamir.Polynomial.tailPolynomial_degree_lt 3 v
          rw [_root_.Polynomial.degree_eq_natDegree hp] at hlt
          exact_mod_cast hlt
      have hc0 : (Shamir.Polynomial.tailPolynomial 3 v).coeff 0 = v 0 :=
        Shamir.Polynomial.tailPolynomial_coeff 3 v 0
      have hc1 : (Shamir.Polynomial.tailPolynomial 3 v).coeff 1 = v 1 :=
        Shamir.Polynomial.tailPolynomial_coeff 3 v 1
      have hc2 : (Shamir.Polynomial.tailPolynomial 3 v).coeff 2 = v 2 :=
        Shamir.Polynomial.tailPolynomial_coeff 3 v 2
      rw [idaShare, _root_.Polynomial.eval_eq_sum_range' hdeg]
      simp [Finset.sum_range_succ, hc0, hc1, hc2]
    have heval0 (v : Fin 3 → ZMod 11) : idaShare idaSym v 0 = v 0 + v 1 + v 2 := by
      rw [heval]
      have hp0 : idaSym.point 0 = (1 : ZMod 11) := by decide
      rw [hp0]
      ring
    have heval1 (v : Fin 3 → ZMod 11) : idaShare idaSym v 1 = v 0 - v 1 + v 2 := by
      rw [heval]
      have hp1 : idaSym.point 1 = (-1 : ZMod 11) := by decide
      rw [hp1]
      ring
    rw [heval0 msg', heval0 msg] at h0
    rw [heval1 msg', heval1 msg] at h1
    have hdiff : (msg' 1 - msg 1) * 2 = 0 := by
      linear_combination h0 - h1
    rcases mul_eq_zero.mp hdiff with hzero | htwo
    · exact sub_eq_zero.mp hzero
    · exact absurd htwo (by decide)

/-! ### 2. `(3, 5)` Krawczyk OTP-keyed SSMS over `ZMod 11`: recovery & `< 3` privacy -/

/-- `(3, 5)` `ssmsScheme` over `ZMod 11` recovers `![2, 5, 9]` from both `{0, 2, 4}` and
`{1, 3, 4}`, and induces identical `PMF` views on `{0, 2}` for `![2, 5, 9]` and `![7, 1, 4]`. -/
theorem krawczykSSMS_35_zmod11_witness :
    let scheme := ssmsScheme ida35 shamir35 rfl
    let rand : (Fin 3 → ZMod 11) × (Fin 3 → Shamir.Randomness shamir35) :=
      (![4, 8, 1], ![ (![3, 6] : Fin 2 → ZMod 11), ![9, 2], ![5, 7] ])
    let msg₁ : Fin 3 → ZMod 11 := ![2, 5, 9]
    let msg₂ : Fin 3 → ZMod 11 := ![7, 1, 4]
    scheme.reconstruct {0, 2, 4} (scheme.view {0, 2, 4} rand msg₁) = msg₁ ∧
      scheme.reconstruct {1, 3, 4} (scheme.view {1, 3, 4} rand msg₁) = msg₁ ∧
      viewDistOf scheme.gen scheme.share {0, 2} msg₁ =
        viewDistOf scheme.gen scheme.share {0, 2} msg₂ := by
  let scheme := ssmsScheme ida35 shamir35 rfl
  let rand : (Fin 3 → ZMod 11) × (Fin 3 → Shamir.Randomness shamir35) :=
    (![4, 8, 1], ![ ![3, 6], ![9, 2], ![5, 7] ])
  refine ⟨?_, ?_, ?_⟩
  · exact scheme.reconstruct_view_eq_secret rand ![2, 5, 9]
      (show 3 ≤ ({0, 2, 4} : Finset (Fin 5)).card by decide)
  · exact scheme.reconstruct_view_eq_secret rand ![2, 5, 9]
      (show 3 ≤ ({1, 3, 4} : Finset (Fin 5)).card by decide)
  · exact scheme.view_indist {0, 2}
      (show ¬ 3 ≤ ({0, 2} : Finset (Fin 5)).card by decide) ![2, 5, 9] ![7, 1, 4]

end CslibFrontierTests.Crypto.RabinIDA
