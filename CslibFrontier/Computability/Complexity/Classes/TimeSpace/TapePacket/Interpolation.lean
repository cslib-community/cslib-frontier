/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.CatalyticRegisterStep
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees

/-!
# Asymmetric interpolation for tape packets

Fix one output coordinate. A descriptor `y` contributes a product of `r` local factors.
They all read the same history, but factor `i` reads its own packet `b y i`. The history
shift sits outside the descriptor sum. Each factor can then remove its packet mask
independently, with a degree bound that does not grow with `r`.

This original algebraic result uses Lagrange interpolation at zero from distinct nonzero
nodes. The two nested low-degree extensions interpolate a total table on the two digit
grids. The statement concerns field values only and gives no space bound.

## Main results

* `Cslib.TapePacket.interpolate_history_packet` recovers the sum of products on the true inputs
  from the masked history and packets.
-/

public section

namespace Cslib.TapePacket

open Cslib.Code Cslib.TreeEval

variable {F H Y : Type*} [Field F] [Fintype H] [DecidableEq H] [Fintype Y]
  {m n r k l : ℕ}

/-- Shift the history `a` once per outer node `α s`, before choosing `y`. The packet mask
`σ s y i` may vary with the shift, descriptor and factor. Only the degree bound for the
history needs the factor count `r`. The number of descriptors affects neither bound. -/
theorem interpolate_history_packet (h : H ↪ F) (α : Fin k ↪ Fˣ) (β : Fin l ↪ Fˣ)
    (hB : n * (Fintype.card H - 1) < l) (hA : r * (m * (Fintype.card H - 1)) < k)
    (f : Y → Fin r → (Fin m → H) → (Fin n → H) → F)
    (a : Fin m → H) (b : Y → Fin r → Fin n → H)
    (τ : Fin m → F) (σ : Fin k → Y → Fin r → Fin n → F) :
    ∑ s, lagrangeZeroWeight α s * (∑ y, ∏ i, ∑ u, lagrangeZeroWeight β u *
      lowDegreeExtension h (fun c => lowDegreeExtension h (fun w => f y i w c)
        (fun j => (α s : F) * τ j + h (a j)))
        (fun j => (β u : F) * σ s y i j + h (b y i j))) =
      ∑ y, ∏ i, f y i a (b y i) := by
  -- Remove each packet mask before taking the product.
  simp only [sum_lagrangeZeroWeight_lowDegreeExtension β h _ hB]
  choose P hP heval using fun y i => mem_reedMuller.1
    (lowDegreeExtension_mem_reedMuller h (fun w => f y i w (b y i)))
  -- The sum over descriptors preserves the degree bound for a single product.
  have hdeg : (∑ y, ∏ i, P y i).totalDegree < k := by
    refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum_le fun y _ => ?_) hA
    simpa only [Finset.card_univ, Fintype.card_fin] using
      MvPolynomial.totalDegree_finsetProd_le_card_mul
        (s := Finset.univ) (f := P y) (fun i _ => hP y i)
  have hEval (y : Y) (i : Fin r) (x : Fin m → F) := congrFun (heval y i) x
  simpa only [map_sum, map_prod, hEval, lowDegreeExtension_apply_embed] using
    sum_lagrangeZeroWeight_eval_mul_add α hdeg τ (fun j => h (a j))

end Cslib.TapePacket
