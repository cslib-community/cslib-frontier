/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Languages.Probabilistic.Notation

/-!
# Tests for Beaver squaring triples, SPDZ lifting, and odd-prime random bits

Concrete checks for `CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring`:
1. One-opening Beaver squaring over `ZMod 7` (`m = 3`) and `ZMod 11` (`m = 3`), uniform single
   masked opening `d`, protocol correctness, and `PerfectSemiHonestPrivateProper` instantiation.
2. SPDZ `AuthSquare` lifting (`authSquareOnline`, `Valid.authSquareOnline`,
   `secret_authSquareOnline_eq_sq`), plus both pair-against-pair (`≤ 2 / q`) and pair-against-triple
   (`= 1 / q`) sacrifice checks over `ZMod 7` and `ZMod 11`.
3. Odd-prime random-bit generation (`canonicalSqrt`, `randBitOfSquare`, `randBitShare`,
   `randBitAuthShare`) over `ZMod 7` and `ZMod 11`, checking exact bit values `{0, 1}` on every
   nonzero unit and exact conditional `{0, 1}` uniformity given quadratic residue `s = r²`.
4. Negative boundary witnesses at `q = 2` (characteristic `2` makes `2⁻¹ = 0`, collapsing
   `randBitOfSquare 2 c r = 0` everywhere) and `r = 0` over `ZMod 7` (`randBitOfSquare 7 0 0 = 4`,
   outside `{0, 1}`).
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.MPCBeaverSquaring

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Crypto.Protocols.MPC.BeaverSquaring
open scoped ENNReal

/-! ### 1. One-opening Beaver squaring and protocol privacy over `ZMod 7` and `ZMod 11` -/

def sampleSqPair7 : Fin 3 → SquareShare (ZMod 7) :=
  ![⟨2, 1⟩, ⟨1, 3⟩, ⟨3, 4⟩]

def sampleInput7 : Fin 3 → ZMod 7 :=
  ![4, 5, 2]

theorem beaverSquare_concrete_zmod7 :
    let d := ∑ j : Fin 3, localMaskedSquareOpening (sampleInput7 j) (sampleSqPair7 j)
    (∑ i : Fin 3, beaverSquareShare i d (sampleSqPair7 i)) =
      (∑ i : Fin 3, sampleInput7 i) * (∑ i : Fin 3, sampleInput7 i) := by
  decide

def sampleSqPair11 : Fin 3 → SquareShare (ZMod 11) :=
  ![⟨3, 5⟩, ⟨2, 7⟩, ⟨4, 3⟩]

def sampleInput11 : Fin 3 → ZMod 11 :=
  ![6, 1, 8]

theorem beaverSquare_concrete_zmod11 :
    let d := ∑ j : Fin 3, localMaskedSquareOpening (sampleInput11 j) (sampleSqPair11 j)
    (∑ i : Fin 3, beaverSquareShare i d (sampleSqPair11 i)) =
      (∑ i : Fin 3, sampleInput11 i) * (∑ i : Fin 3, sampleInput11 i) := by
  decide

theorem maskedSquareOpening_zmod7_uniform :
    (ProbComp.eval do
      let t ← sampleSquareShares 7 3
      pure (∑ j : Fin 3, localMaskedSquareOpening (sampleInput7 j) (t j))) =
      PMF.uniformOfFintype (ZMod 7) :=
  eval_maskedSquareOpening_eq_uniform sampleInput7

theorem beaverSquareProtocol_zmod7_private :
    PerfectSemiHonestPrivateProper (beaverSquareProtocol 7 3) (squareTripleWorld 7 3)
      (sharedSquareFunctionality 3) (beaverSquareSim 7 3) :=
  perfectSemiHonestPrivateProper_beaverSquare 7 3

theorem beaverSquareProtocol_zmod11_correct
    {res : ((i : Fin 3) → PartyView (fun _ => ZMod 11) (fun _ => Unit)
        (beaverSquareSchedule 11 3) i) × ((i : Fin 3) → ZMod 11)}
    (hres : res ∈ ((beaverSquareProtocol 11 3).evalWith (squareTripleWorld 11 3)
      sampleInput11).support) :
    (∑ i : Fin 3, res.snd i) = (∑ i : Fin 3, sampleInput11 i) * (∑ i : Fin 3, sampleInput11 i) :=
  sum_output_beaverSquareProtocol sampleInput11 hres

/-! ### 2. SPDZ `AuthSquare` online squaring and sacrifice checks -/

def authAlpha11 : ZMod 11 := 5

def spdzX11 : AuthShare 11 3 :=
  { delta := 1
    valShares := ![2, 4, 3]
    macShares := ![10, 20, 20] }

def spdzSq11 : AuthSquare 11 3 :=
  { r := { delta := 2, valShares := ![1, 2, 1], macShares := ![10, 10, 10] }
    s := { delta := 0, valShares := ![3, 1, 1], macShares := ![5, 10, 10] } }

theorem spdzX11_valid : spdzX11.Valid authAlpha11 := by
  decide

theorem spdzSq11_valid_and_isSquare :
    spdzSq11.Valid authAlpha11 ∧ spdzSq11.IsSquare :=
  ⟨⟨by decide, by decide⟩, by dsimp only [AuthSquare.IsSquare]; decide⟩

theorem spdz_authSquareOnline_zmod11 :
    let d := spdzX11.secret - spdzSq11.r.secret
    (authSquareOnline spdzSq11 d).Valid authAlpha11 ∧
      (authSquareOnline spdzSq11 d).secret = spdzX11.secret * spdzX11.secret := by
  have hv := spdzSq11_valid_and_isSquare
  exact ⟨Valid.authSquareOnline _ hv.left,
    secret_authSquareOnline_eq_sq spdzX11 spdzSq11 _ rfl hv.right⟩

theorem spdz_pair_sacrifice_zmod7_soundness :
    Pr[squareSacrificePairGame 7 (1 : ZMod 7) (1 : ZMod 7)] ≤ 2 / 7 := by
  have hΔ : (1 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa using probability_squareSacrificePairGame_le (q := 7) hΔ (1 : ZMod 7)

theorem spdz_triple_sacrifice_zmod11_soundness :
    Pr[squareSacrificeTripleGame 11 (2 : ZMod 11) (5 : ZMod 11)] = 1 / 11 := by
  have hΔ : (2 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  simpa using probability_squareSacrificeTripleGame_eq (q := 11) hΔ (5 : ZMod 11)

theorem spdz_authSquareSacrificePair_residual_zero :
    let t : ZMod 11 := 4
    let rho := t * spdzSq11.r.secret - spdzSq11.r.secret
    (authSquareSacrificePair spdzSq11 spdzSq11 t rho).Valid authAlpha11 ∧
      (authSquareSacrificePair spdzSq11 spdzSq11 t rho).secret = 0 :=
  ⟨Valid.authSquareSacrificePair _ _
      spdzSq11_valid_and_isSquare.left spdzSq11_valid_and_isSquare.left,
    by decide⟩

/-! ### 3. Odd-prime random-bit generation and conditional uniformity -/

theorem canonicalSqrt_zmod7_two :
    canonicalSqrt 7 (2 : ZMod 7) = 3 ∧ canonicalSqrt 7 (2 : ZMod 7) ^ 2 = 2 := by
  decide

theorem randBitOfSquare_zmod7_all_units :
    ∀ u : (ZMod 7)ˣ,
      let r : ZMod 7 := u
      let c := canonicalSqrt 7 (r * r)
      randBitOfSquare 7 c r = 0 ∨ randBitOfSquare 7 c r = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro u
  exact randBitOfSquare_mem_zero_one (by decide) u.ne_zero (canonicalSqrt_sq ⟨u, rfl⟩)

theorem randBitOfSquare_zmod7_fiber_two :
    let c := canonicalSqrt 7 (2 : ZMod 7)
    (3 : ZMod 7) * 3 = 2 ∧ (4 : ZMod 7) * 4 = 2 ∧
      randBitOfSquare 7 c 3 = 1 ∧ randBitOfSquare 7 c 4 = 0 := by
  have hc : canonicalSqrt 7 (2 : ZMod 7) = 3 := canonicalSqrt_zmod7_two.left
  have h3ne : (3 : ZMod 7) ≠ 0 := by decide
  have h2ne : (2 : ZMod 7) ≠ 0 := by decide
  have h35 : (3 : ZMod 7) * 5 = 1 := by decide
  have h24 : (2 : ZMod 7) * 4 = 1 := by decide
  have h1bit : (5 * 3 + 1 : ZMod 7) * 4 = 1 := by decide
  have h0bit : (5 * 4 + 1 : ZMod 7) * 4 = 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h3inv : (3 : ZMod 7)⁻¹ = 5 := by
    rw [← mul_one (3 : ZMod 7)⁻¹, ← h35, ← mul_assoc, inv_mul_cancel₀ h3ne, one_mul]
  have h2inv : (2 : ZMod 7)⁻¹ = 4 := by
    rw [← mul_one (2 : ZMod 7)⁻¹, ← h24, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp only [randBitOfSquare, hc, h3inv, h2inv]
    exact h1bit
  · simp only [randBitOfSquare, hc, h3inv, h2inv]
    exact h0bit

theorem randBitOfSquare_zmod11_cond_uniform :
    ∀ (s₀ : SquareRooted 11) (b₀ : Bool),
      ((PMF.uniformOfFintype (ZMod 11)ˣ).map (fun u : (ZMod 11)ˣ =>
        (⟨(u : ZMod 11) * u, u, rfl⟩,
         decide (randBitOfSquare 11 (canonicalSqrt 11 ((u : ZMod 11) * u)) u = 1)))) (s₀, b₀) =
        (10 : ℝ≥0∞)⁻¹ := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro s₀ b₀
  have hsub : ((11 : ℝ≥0∞) - 1)⁻¹ = (10 : ℝ≥0∞)⁻¹ := by
    rw [show (11 : ℝ≥0∞) = 10 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  rw [← hsub]
  exact eval_unitSquare_and_randBit_apply (q := 11) (by decide) s₀ b₀

theorem randBitShare_zmod7_exact (c : ZMod 7) (r : Fin 3 → ZMod 7) :
    (∑ i : Fin 3, randBitShare i c (r i)) =
      randBitOfSquare 7 c (∑ i : Fin 3, r i) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact sum_randBitShare_eq c r

theorem randBitAuthShare_zmod11_valid :
    let c := canonicalSqrt 11 (spdzSq11.r.secret * spdzSq11.r.secret)
    (randBitAuthShare c spdzSq11.r).Valid authAlpha11 ∧
      ((randBitAuthShare c spdzSq11.r).secret = 0 ∨
        (randBitAuthShare c spdzSq11.r).secret = 1) := by
  have hr : spdzSq11.r.secret ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hsq : canonicalSqrt 11 (spdzSq11.r.secret * spdzSq11.r.secret) *
      canonicalSqrt 11 (spdzSq11.r.secret * spdzSq11.r.secret) =
      spdzSq11.r.secret * spdzSq11.r.secret :=
    canonicalSqrt_sq ⟨spdzSq11.r.secret, rfl⟩
  refine ⟨Valid.randBitAuthShare _ spdzSq11_valid_and_isSquare.left.left, ?_⟩
  rw [secret_randBitAuthShare_eq]
  exact randBitOfSquare_mem_zero_one (q := 11) (by decide) hr hsq

/-! ### 4. Negative boundary witnesses (`q = 2` and `r = 0`) -/

theorem neg_randBitOfSquare_char2_collapses :
    ∀ c r : ZMod 2, randBitOfSquare 2 c r = 0 := by
  intro c r
  have h2zero : (2 : ZMod 2) = 0 := by decide
  simp only [randBitOfSquare, h2zero, inv_zero, mul_zero]

theorem neg_randBitOfSquare_zero_root_invalid :
    canonicalSqrt 7 (0 : ZMod 7) = 0 ∧
      randBitOfSquare 7 (canonicalSqrt 7 0) 0 = (4 : ZMod 7) ∧
      randBitOfSquare 7 (canonicalSqrt 7 0) 0 ≠ 0 ∧
      randBitOfSquare 7 (canonicalSqrt 7 0) 0 ≠ 1 := by
  have hc0 : canonicalSqrt 7 (0 : ZMod 7) = 0 := by decide
  have h2ne : (2 : ZMod 7) ≠ 0 := by decide
  have h24 : (2 : ZMod 7) * 4 = 1 := by decide
  have h4ne0 : (4 : ZMod 7) ≠ 0 := by decide
  have h4ne1 : (4 : ZMod 7) ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h2inv : (2 : ZMod 7)⁻¹ = 4 := by
    rw [← mul_one (2 : ZMod 7)⁻¹, ← h24, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
  have hval : randBitOfSquare 7 (canonicalSqrt 7 0) 0 = (4 : ZMod 7) := by
    simp only [randBitOfSquare, hc0, inv_zero, mul_zero, zero_add, one_mul, h2inv]
  refine ⟨hc0, hval, ?_, ?_⟩
  · rw [hval]
    exact h4ne0
  · rw [hval]
    exact h4ne1

end CslibFrontierTests.Crypto.MPCBeaverSquaring
