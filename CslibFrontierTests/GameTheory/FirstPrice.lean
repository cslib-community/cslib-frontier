/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Mechanism.AllPay
import Mathlib.Tactic.NormNum

/-!
# First-price and all-pay uniform-bid boundary checks

Checked boundary witnesses for the domain-guarded uniform first-price and all-pay theorems in
`CslibFrontier.GameTheory.Mechanism.FirstPrice` and `CslibFrontier.GameTheory.Mechanism.AllPay`:

* `n = 1` and `n = 2` witnesses for `FirstPrice.uniformBid_nonneg`,
  `FirstPrice.equilibriumBid_uniform`, and `AllPay.equilibriumBid_uniform`.
* `Fintype.card ι = 2` witness for `FirstPrice.interimAllocation_uniformBid`.
* `Fintype.card ι = 1` single-bidder checks for `FirstPrice.interimAllocation_uniformBid_uniformBid`
  and `FirstPrice.interimAllocation_uniformBid_of_le` without dividing by `0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.FirstPrice

open MeasureTheory Set Cslib.GameTheory.SingleParameter

/-- Boundary checks at `n = 1` and `n = 2` for `FirstPrice.uniformBid_nonneg`,
`FirstPrice.equilibriumBid_uniform`, and `AllPay.equilibriumBid_uniform`. -/
example :
    0 ≤ FirstPrice.uniformBid 1 (1 / 2) ∧
      0 ≤ FirstPrice.uniformBid 2 (1 / 2) ∧
      FirstPrice.equilibriumBid (volume.restrict (Icc (0 : ℝ) 1)) 1 (1 / 2) = 0 ∧
      FirstPrice.equilibriumBid (volume.restrict (Icc (0 : ℝ) 1)) 2 (1 / 2) = 1 / 4 ∧
      AllPay.equilibriumBid (volume.restrict (Icc (0 : ℝ) 1)) 1 (1 / 2) = 0 ∧
      AllPay.equilibriumBid (volume.restrict (Icc (0 : ℝ) 1)) 2 (1 / 2) = 1 / 8 := by
  have hv : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨FirstPrice.uniformBid_nonneg le_rfl hv.1,
    FirstPrice.uniformBid_nonneg (by decide) hv.1, ?_, ?_, ?_, ?_⟩
  · rw [FirstPrice.equilibriumBid_uniform le_rfl hv, FirstPrice.uniformBid]
    norm_num
  · rw [FirstPrice.equilibriumBid_uniform (by decide) hv, FirstPrice.uniformBid_two]
    norm_num
  · rw [AllPay.equilibriumBid_uniform le_rfl hv]
    norm_num
  · rw [AllPay.equilibriumBid_uniform (by decide) hv]
    norm_num

/-- Two-bidder (`Fintype.card (Fin 2) = 2`) check for `FirstPrice.interimAllocation_uniformBid`:
against a single opponent bidding `v / 2`, a bid of `1 / 4` wins with probability `1 / 2`. -/
example :
    FirstPrice.mechanism.interimAllocation
        (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => FirstPrice.uniformBid 2) 0 (1 / 4) = 1 / 2 := by
  have h := FirstPrice.interimAllocation_uniformBid (ι := Fin 2) (by decide) 0
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Fintype.card_fin] at h
  rw [h]
  norm_num

/-- Single-bidder (`Fintype.card (Fin 1) = 1`) checks: the lone bidder wins with probability `1`
under both `interimAllocation_uniformBid_uniformBid` and `interimAllocation_uniformBid_of_le`. -/
example :
    FirstPrice.mechanism.interimAllocation
        (fun _ : Fin 1 => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => FirstPrice.uniformBid 1) 0 (FirstPrice.uniformBid 1 (1 / 2)) = 1 ∧
      FirstPrice.mechanism.interimAllocation
        (fun _ : Fin 1 => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => FirstPrice.uniformBid 1) 0 1 = 1 := by
  refine ⟨?_, ?_⟩
  · simpa [Fintype.card_fin] using
      FirstPrice.interimAllocation_uniformBid_uniformBid (ι := Fin 1) 0
        ⟨by norm_num, by norm_num⟩
  · simpa [Fintype.card_fin] using
      FirstPrice.interimAllocation_uniformBid_of_le (ι := Fin 1) 0 (z := 1) (by simp)

end CslibFrontierTests.GameTheory.FirstPrice
