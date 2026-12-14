/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.RGSW.Concrete.Transfers

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Concrete Security Breaks and Re-exported Transfers for RGSW

Re-exports `CslibFrontier.Crypto.Computational.RLWE.RGSW.Concrete.Transfers` (concrete
noise margins, algebraic sharpness counterexamples, and finite-control rank-1 `ModuleLWE`
transfers) and proves sharp computational and statistical breaks for base-`2^b` RGSW encryption
over `Negacyclic (ZMod q) d`:

* **Strict-PPT noiseless even-modulus parity break** (`rgswParityWord`,
  `rgswNoiselessParityDistinguisher`, `isPPT_rgswNoiselessParityDistinguisher`,
  `advantage_rgswNoiselessParity_zero_one`, `advantage_rgswNoiselessParity_uniform_ge`,
  `not_rgsw_controlWithin_of_noiseless`, `not_rgsw_indistinguishable_of_noiseless`,
  `not_decisionModuleLWEWith_of_noiseless`): a uniform strict-PPT `X = 1 (mod 2)` parity
  distinguisher breaks noiseless RGSW for all `0 < d`, `0 < ℓ`, and even `q` (`2 ∣ q`) with exact
  advantage `1 - (1 / 2) ^ (2 * ℓ) ≥ 3 / 4` between `0` and `1` (and advantage
  `≥ 1 - 2 * (1 / 2) ^ (2 * ℓ)` against uniform / rank-1 `ModuleLWE`).
* **Exponential-time bounded-noise secret-search break** (`inZModBall`, `rgswSecretSearchWord`,
  `rgswSecretSearchDistinguisher`, `advantage_rgswSecretSearch_ge`,
  `not_rgsw_secretSearch_indistinguishableWithin`, `one_sub_secretSearch_ratio_pos`): separates
  computational from statistical indistinguishability whenever
  `(2 * B_e + 1) ^ (2 * ℓ) < q ^ (2 * ℓ - 1)`.

## Main definitions

* `Cslib.Crypto.RLWE.rgswParityWord`, `Cslib.Crypto.RLWE.rgswNoiselessParityDistinguisher`,
  `Cslib.Crypto.RLWE.inZModBall`, `Cslib.Crypto.RLWE.allCoeffLists`,
  `Cslib.Crypto.RLWE.negacyclicMulInt`, `Cslib.Crypto.RLWE.matchesSecretRow`,
  `Cslib.Crypto.RLWE.rgswSecretSearchWord`, `Cslib.Crypto.RLWE.rgswSecretSearchDistinguisher`:
  strict-PPT noiseless even-modulus parity distinguisher and exponential-time bounded-noise
  secret-search distinguisher.

## Main results

* `Cslib.Crypto.RLWE.isPPT_rgswNoiselessParityDistinguisher`,
  `Cslib.Crypto.RLWE.succProbability_rgswNoiselessParity_zero`,
  `Cslib.Crypto.RLWE.succProbability_rgswNoiselessParity_one`,
  `Cslib.Crypto.RLWE.succProbability_rgswNoiselessParity_uniform_le`,
  `Cslib.Crypto.RLWE.advantage_rgswNoiselessParity_zero_one`,
  `Cslib.Crypto.RLWE.advantage_rgswNoiselessParity_uniform_ge`,
  `Cslib.Crypto.RLWE.not_rgsw_controlWithin_of_noiseless`,
  `Cslib.Crypto.RLWE.not_rgsw_indistinguishable_of_noiseless`,
  `Cslib.Crypto.RLWE.not_decisionModuleLWEWith_of_noiseless`: strict-PPT noiseless even-modulus
  breaks on RGSW and rank-1 `ModuleLWE`.
* `Cslib.Crypto.RLWE.succProbability_rgswSecretSearch_eq_one`,
  `Cslib.Crypto.RLWE.succProbability_rgswSecretSearch_uniform_le`,
  `Cslib.Crypto.RLWE.advantage_rgswSecretSearch_ge`,
  `Cslib.Crypto.RLWE.not_rgsw_secretSearch_indistinguishableWithin`,
  `Cslib.Crypto.RLWE.one_sub_secretSearch_ratio_pos`: exponential-time bounded-noise statistical /
  unbounded refutations.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-! ### 4. Strict-PPT Noiseless Parity Break and Exponential Secret-Search Break -/

/-- `X = 1 (mod 2)` parity distinguisher word predicate on encoded `(2 * ℓ) × 1` `ModuleLWE` / RGSW
sample words: checks whether either all body polynomials have even coefficient sums or every
body polynomial's coefficient-sum parity matches its mask polynomial's parity. -/
@[expose] def rgswParityWord (ℓ d : ℕ) (sw : List Bool) : Bool :=
  let p := ModuleLWE.sampleDecoder.decode sw
  let aRes := ModuleLWE.entryResidues (2 * ℓ) 1 d
    ((Decoder.list (Decoder.list Decoder.nat)).decode p.1)
  let bRes := ModuleLWE.chunkResidues (2 * ℓ) d p.2
  let oddSum (cs : List ℕ) : Bool := (cs.countP (fun v => decide (v % 2 = 1))) % 2 == 1
  let allZero := (List.range (2 * ℓ)).all fun k => !oddSum (bRes.getD k [])
  let allEq := (List.range (2 * ℓ)).all fun k =>
    oddSum (bRes.getD k []) == oddSum ((aRes.getD k []).getD 0 [])
  allZero || allEq

/-- Family-indexed strict-PPT RGSW parity distinguisher for noiseless even-modulus instances. -/
@[expose] def rgswNoiselessParityDistinguisher (ℓ d : ℕ → ℕ) : Crypto.Distinguisher :=
  fun κ sw => pure (rgswParityWord (ℓ κ) (d κ) sw)

private def parityZ2 {d q : ℕ} (f : Fin d → ZMod q) : ZMod 2 :=
  ∑ i : Fin d, ((f i).val : ZMod 2)

private theorem parityZ2_add {d q : ℕ} [NeZero q] (hq2 : 2 ∣ q) (f g : Fin d → ZMod q) :
    parityZ2 (f + g) = parityZ2 f + parityZ2 g := by
  simp only [parityZ2, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcast : ∀ x : ZMod q, ((x.val : ℕ) : ZMod 2) = ZMod.castHom hq2 (ZMod 2) x := fun x => by
    rw [← map_natCast (ZMod.castHom hq2 (ZMod 2)), ZMod.natCast_zmod_val]
  rw [hcast, hcast, hcast, map_add]

private theorem parityZ2_negacyclicMul {d q : ℕ} [NeZero q] (hq2 : 2 ∣ q) (a s : Fin d → ZMod q) :
    parityZ2 (negacyclicMul a s) = parityZ2 a * parityZ2 s := by
  have hcast : ∀ x : ZMod q, ((x.val : ℕ) : ZMod 2) = ZMod.castHom hq2 (ZMod 2) x := fun x => by
    rw [← map_natCast (ZMod.castHom hq2 (ZMod 2)), ZMod.natCast_zmod_val]
  let φ : ZMod q →+* ZMod 2 := ZMod.castHom hq2 (ZMod 2)
  have hL : parityZ2 (negacyclicMul a s) =
      ∑ r : Fin d, ∑ c : Fin d, φ (rotMatrix a r c) * φ (s c) := by
    simp only [parityZ2, hcast, negacyclicMul, Matrix.mulVec, dotProduct, map_sum, map_mul]
    rfl
  have hrot : ∀ c : Fin d, ∑ r : Fin d, φ (rotMatrix a r c) = parityZ2 a := by
    intro c
    have hc := c.isLt
    let perm : Fin d ≃ Fin d :=
      { toFun := fun r => if hcr : c.val ≤ r.val then ⟨r.val - c.val, by omega⟩
          else ⟨d + r.val - c.val, by have := r.isLt; omega⟩
        invFun := fun i => if hic : i.val + c.val < d then ⟨i.val + c.val, hic⟩
          else ⟨i.val + c.val - d, by have := i.isLt; omega⟩
        left_inv := fun r => by
          have hr := r.isLt
          by_cases hcr : c.val ≤ r.val
          · simp only [hcr, ↓reduceDIte, show r.val - c.val + c.val < d by omega]
            apply Fin.ext
            dsimp
            omega
          · simp only [hcr, ↓reduceDIte, show ¬ d + r.val - c.val + c.val < d by omega]
            apply Fin.ext
            dsimp
            omega
        right_inv := fun i => by
          have hi := i.isLt
          by_cases hic : i.val + c.val < d
          · simp only [hic, ↓reduceDIte, show c.val ≤ i.val + c.val by omega]
            apply Fin.ext
            dsimp
            omega
          · simp only [hic, ↓reduceDIte, show ¬ c.val ≤ i.val + c.val - d by omega]
            apply Fin.ext
            dsimp
            omega }
    have hz2 : ∀ x : ZMod 2, -x = x := by decide
    have hsum : ∑ r : Fin d, φ (rotMatrix a r c) = ∑ r : Fin d, φ (a (perm r)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : c ≤ r
      · simp [rotMatrix, hr, perm]
      · simp [rotMatrix, hr, perm, map_neg, hz2]
    rw [hsum, Fintype.sum_equiv perm _ (fun i => φ (a i)) fun _ => rfl]
    simp only [parityZ2, hcast]
    rfl
  rw [hL, Finset.sum_comm]
  calc
    ∑ c : Fin d, ∑ r : Fin d, φ (rotMatrix a r c) * φ (s c)
      = ∑ c : Fin d, (∑ r : Fin d, φ (rotMatrix a r c)) * φ (s c) :=
        Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ c : Fin d, parityZ2 a * φ (s c) := Finset.sum_congr rfl fun c _ => by rw [hrot c]
    _ = parityZ2 a * parityZ2 s := by
        rw [← Finset.mul_sum]
        simp only [parityZ2, hcast]
        rfl

private theorem oddSum_polyResidues {d q : ℕ} (f : Fin d → ZMod q) :
    ((polyResidues f).countP (fun v => decide (v % 2 = 1)) % 2 == 1) =
      decide (parityZ2 f = 1) := by
  have hcount : ((polyResidues f).countP (fun v => decide (v % 2 = 1)) : ZMod 2) =
      parityZ2 f := by
    rw [polyResidues, List.countP_ofFn, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.mod_two_eq_zero_or_one (f i).val with h0 | h1
    · have hc : ((f i).val : ZMod 2) = 0 := by rw [← ZMod.natCast_mod, h0]; rfl
      simp [h0, hc]
    · have hc : ((f i).val : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
      simp [h1, hc]
  have heq : (((polyResidues f).countP (fun v => decide (v % 2 = 1)) % 2 == 1)) =
      decide (((polyResidues f).countP (fun v => decide (v % 2 = 1)) : ZMod 2) = 1) := by
    rcases Nat.mod_two_eq_zero_or_one ((polyResidues f).countP (fun v => decide (v % 2 = 1)))
        with hm | hm <;>
      simp [hm, ← ZMod.natCast_mod]
  rw [heq, hcount]

private theorem rgswParityWord_encodeSample {d q ℓ : ℕ}
    (A : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q))
    (v : Fin (2 * ℓ) → Fin d → ZMod q) :
    rgswParityWord ℓ d (ModuleLWE.encodeSample (A, v)) =
      decide ((∀ k : Fin (2 * ℓ), parityZ2 (v k) = 0) ∨
        (∀ k : Fin (2 * ℓ), parityZ2 (v k) = parityZ2 (A k 0))) := by
  unfold rgswParityWord ModuleLWE.encodeSample
  dsimp only
  rw [ModuleLWE.sampleDecoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix,
    ModuleLWE.chunkResidues_flattenPolyVec]
  have hvec : ∀ (k : ℕ) (hk : k < 2 * ℓ),
      (polyVecResidues v).getD k [] = polyResidues (v ⟨k, hk⟩) := fun k hk => by
    simp [polyVecResidues, List.getD_eq_getElem?_getD, hk]
  have hz : ∀ (k : Fin (2 * ℓ)),
      !(((polyResidues (v k)).countP (fun n => decide (n % 2 = 1)) % 2 == 1)) = true ↔
        parityZ2 (v k) = 0 := fun k => by
    rw [oddSum_polyResidues]
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (parityZ2 (v k)) with hx | hx <;> simp [hx]
  have heq : ∀ (k : Fin (2 * ℓ)),
      ((((polyResidues (v k)).countP (fun n => decide (n % 2 = 1)) % 2 == 1) ==
        ((polyResidues (A k 0)).countP (fun n => decide (n % 2 = 1)) % 2 == 1)) = true) ↔
        parityZ2 (v k) = parityZ2 (A k 0) := fun k => by
    rw [oddSum_polyResidues, oddSum_polyResidues]
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (parityZ2 (v k)) with hx | hx <;>
      rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (parityZ2 (A k 0)) with hy | hy <;>
      simp [hx, hy]
  refine Bool.eq_iff_iff.mpr ?_
  rw [Bool.or_eq_true, List.all_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · refine Or.inl fun k => (hz k).mp ?_
      have hk := h k.val (List.mem_range.mpr k.isLt)
      rwa [hvec k.val k.isLt] at hk
    · refine Or.inr fun k => (heq k).mp ?_
      have hk := h k.val (List.mem_range.mpr k.isLt)
      rwa [hvec k.val k.isLt, rgswMatrixCol0Residue A k.isLt] at hk
  · rintro (h | h)
    · refine Or.inl fun k hk => ?_
      have hk' := List.mem_range.mp hk
      rw [hvec k hk']
      exact (hz ⟨k, hk'⟩).mpr (h ⟨k, hk'⟩)
    · refine Or.inr fun k hk => ?_
      have hk' := List.mem_range.mp hk
      rw [hvec k hk', rgswMatrixCol0Residue A hk']
      exact (heq ⟨k, hk'⟩).mpr (h ⟨k, hk'⟩)

/-- `rgswNoiselessParityDistinguisher` is uniform strict PPT whenever `ℓ` and `d` are unary
polynomial-time computable. -/
theorem isPPT_rgswNoiselessParityDistinguisher {ℓ d : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    IsPPTOn (encProd encUnary encBits) encBool
      fun x => rgswNoiselessParityDistinguisher ℓ d x.1 x.2 := by
  have _ := ModuleLWE.sampleDecoder.computableInPolyTime
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have _ := hℓ.comp (ComputableInPolyTime.fst encUnary encBits)
  have _ := hd.comp (ComputableInPolyTime.fst encUnary encBits)
  have hword : ComputableInPolyTime (fun x : ℕ × List Bool => rgswParityWord (ℓ x.1) (d x.1) x.2)
      (encProd encUnary encBits) encBool := by
    realize_ppt [rgswParityWord]
  exact hword.isPPTOn

/-- On noiseless (`0` error) RGSW encryptions of `0` with an even modulus `2 ∣ q`,
`rgswNoiselessParityDistinguisher` accepts with probability `1`. -/
theorem succProbability_rgswNoiselessParity_zero (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hq2 : 2 ∣ q κ) :
    Game.succProbability (distinguishingGame
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0) κ)
      (rgswNoiselessParityDistinguisher ℓ d κ)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [distinguishingGame_eq_bind, rgswEncodedEnsemble, rgswCiphertextLaw,
    rgswNoiselessParityDistinguisher, pmf_norm]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₀ _ =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ => ?_
  let C : RGSWCiphertext (d κ) (q κ) (ℓ κ) :=
    ⟨fun j => ⟨a₀ j, a₀ j * s + (2 ^ (j.val * b κ) : ZMod (q κ)) • (-(0 : Negacyclic _ _) * s) + 0⟩,
     fun j => ⟨a₁ j, a₁ j * s + (2 ^ (j.val * b κ) : ZMod (q κ)) • 0 + 0⟩⟩
  change ProbComp.eval (pure (rgswParityWord (ℓ κ) (d κ) (encodeRGSW C))) = PMF.pure true
  rw [ProbComp.eval_pure, encodeRGSW]
  set p := (pairToRGSWEquiv (d κ) (q κ) (ℓ κ)).symm C
  rw [show ModuleLWE.encodeSample p = ModuleLWE.encodeSample (p.1, p.2) from rfl,
    rgswParityWord_encodeSample]
  have hval : ∀ k : Fin (2 * ℓ κ), parityZ2 (p.2 k) = parityZ2 (p.1 k 0) * parityZ2 s.coeffs := by
    intro k
    by_cases hk : k.val < ℓ κ
    · have hm : p.2 k = negacyclicMul (a₀ ⟨k.val, hk⟩).coeffs s.coeffs := by
        simp [p, C, pairToRGSWEquiv, hk, Negacyclic.coeffs_mul]
      have ha : p.1 k 0 = (a₀ ⟨k.val, hk⟩).coeffs := by
        simp [p, C, pairToRGSWEquiv, hk]
      rw [hm, ha, parityZ2_negacyclicMul hq2]
    · have hm : p.2 k = negacyclicMul (a₁ ⟨k.val - ℓ κ, by omega⟩).coeffs s.coeffs := by
        simp [p, C, pairToRGSWEquiv, hk, Negacyclic.coeffs_mul]
      have ha : p.1 k 0 = (a₁ ⟨k.val - ℓ κ, by omega⟩).coeffs := by
        simp [p, C, pairToRGSWEquiv, hk]
      rw [hm, ha, parityZ2_negacyclicMul hq2]
  have hor : (∀ k : Fin (2 * ℓ κ), parityZ2 (p.2 k) = 0) ∨
      (∀ k : Fin (2 * ℓ κ), parityZ2 (p.2 k) = parityZ2 (p.1 k 0)) := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (parityZ2 s.coeffs) with hs | hs
    · exact Or.inl fun k => by rw [hval k, hs, mul_zero]
    · exact Or.inr fun k => by rw [hval k, hs, mul_one]
  simp [hor]

private def zmodEvenEquiv {q : ℕ} [NeZero q] (hq2 : 2 ∣ q) :
    ZMod q ≃ ZMod 2 × Fin (q / 2) :=
  let k := q / 2
  { toFun := fun z => (((z.val : ℕ) : ZMod 2), ⟨z.val / 2, by
      have hqk : q = 2 * k := (Nat.mul_div_cancel' hq2).symm
      have := ZMod.val_lt z; omega⟩)
    invFun := fun p => ((p.2.val * 2 + p.1.val : ℕ) : ZMod q)
    left_inv := fun z => by
      have hqk : q = 2 * k := (Nat.mul_div_cancel' hq2).symm
      have hmod : (z.val : ZMod 2).val = z.val % 2 := by
        simpa using ZMod.val_natCast (n := 2) z.val
      dsimp only
      rw [hmod]
      have hdiv : z.val / 2 * 2 + z.val % 2 = z.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    right_inv := fun p => by
      rcases p with ⟨b, r⟩
      have hqk : q = 2 * k := (Nat.mul_div_cancel' hq2).symm
      have hb : b.val < 2 := ZMod.val_lt b
      have hr : r.val < k := r.isLt
      have hlt : r.val * 2 + b.val < q := by omega
      have hval : ((r.val * 2 + b.val : ℕ) : ZMod q).val = r.val * 2 + b.val :=
        ZMod.val_natCast_of_lt hlt
      refine Prod.ext ?_ (Fin.ext ?_)
      · dsimp only
        rw [hval, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, mul_zero, zero_add, ZMod.natCast_zmod_val]
      · dsimp only
        rw [hval]
        omega }

private theorem prob_uniform_forall_eq {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq ι] (P : ι → α → Bool) :
    ((PMF.uniformOfFintype (ι → α)).map fun w => decide (∀ i : ι, P i (w i) = true)) true =
      ∏ i : ι, ((PMF.uniformOfFintype α).map (P i)) true := by
  have hmap :
      ((PMF.uniformOfFintype (ι → α)).map fun w => decide (∀ i : ι, P i (w i) = true)) true =
        ((PMF.uniformOfFintype (ι → α)).map fun w i => P i (w i)) (fun _ => true) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun w => ?_
    by_cases hw : ∀ i : ι, P i (w i) = true
    · have hfun : (fun i : ι => P i (w i)) = fun _ => true := funext hw
      simp [hw]
    · have hne : (fun _ : ι => true) ≠ fun i : ι => P i (w i) :=
        fun h => hw fun i => (congrFun h i).symm
      simp [hw, hne]
  rw [hmap, ← Probability.PMF.pi_uniformOfFintype, ← Probability.PMF.pi_map,
    Probability.PMF.pi_apply]

private theorem prob_parityZ2_uniform_eq_half {d q : ℕ} [NeZero q] (hd : 0 < d) (hq2 : 2 ∣ q)
    (target : ZMod 2) :
    ((PMF.uniformOfFintype (Fin d → ZMod q)).map fun f =>
      decide (parityZ2 f = target)) true = 1 / 2 := by
  let k := q / 2
  have hqk : q = 2 * k := (Nat.mul_div_cancel' hq2).symm
  have hkpos : 0 < k := by
    have := NeZero.pos q
    omega
  let : NeZero k := ⟨hkpos.ne'⟩
  let eZMod := zmodEvenEquiv hq2
  let i0 : Fin d := ⟨0, hd⟩
  let Rest := Fin k × ({i : Fin d // i ≠ i0} → ZMod q)
  let e : (Fin d → ZMod q) ≃ ZMod 2 × Rest :=
    { toFun := fun f => ((eZMod (f i0)).1, ((eZMod (f i0)).2, fun i => f i.val))
      invFun := fun x i => if h : i = i0 then eZMod.symm (x.1, x.2.1) else x.2.2 ⟨i, h⟩
      left_inv := fun f => by
        ext i
        by_cases h : i = i0
        · subst h
          simp [eZMod]
        · simp [h]
      right_inv := fun ⟨b, r, g⟩ => by
        refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
        funext i
        simp [i.property] }
  let rem (r : Rest) : ZMod 2 :=
    ∑ i ∈ Finset.univ.erase i0,
      (((if h : i = i0 then eZMod.symm (0, r.1) else r.2 ⟨i, h⟩).val : ℕ) : ZMod 2)
  have hparity : ∀ f : Fin d → ZMod q, parityZ2 f = (e f).1 + rem (e f).2 := by
    intro f
    rw [parityZ2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [e, (Finset.mem_erase.mp hi).1]
  have hlaw : ((PMF.uniformOfFintype (Fin d → ZMod q)).map fun f =>
        decide (parityZ2 f = target)) =
      (PMF.uniformOfFintype (ZMod 2)).map fun b => decide (b = target) := by
    calc ((PMF.uniformOfFintype (Fin d → ZMod q)).map fun f => decide (parityZ2 f = target))
        = (PMF.uniformOfFintype (ZMod 2)).bind fun b =>
            (PMF.uniformOfFintype Rest).map fun r => decide (b + rem r = target) := by
          relabel_uniform e with f
          simp [hparity f]
      _ = (PMF.uniformOfFintype Rest).bind fun r =>
            (PMF.uniformOfFintype (ZMod 2)).map fun b => decide (b + rem r = target) := by
          pmf_swap
      _ = (PMF.uniformOfFintype (ZMod 2)).map fun b => decide (b = target) := by
          drop_uniform with r
          relabel_uniform (Equiv.addRight (rem r))
  rw [hlaw, PMF.map_apply, tsum_eq_single target (fun b hb => by simp [hb])]
  simp [PMF.uniformOfFintype_apply, one_div]

private theorem prob_uniform_all_parityZ2_eq {d q m : ℕ} [NeZero q] (hd : 0 < d) (hq2 : 2 ∣ q)
    (g : Fin m → ZMod 2) :
    ((PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).map fun v =>
      decide (∀ k : Fin m, parityZ2 (v k) = g k)) true = (1 / 2 : ℝ≥0∞) ^ m := by
  have heq :
      ((PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).map fun v =>
        decide (∀ k : Fin m, parityZ2 (v k) = g k)) true =
      ((PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).map fun v =>
        decide (∀ k : Fin m, decide (parityZ2 (v k) = g k) = true)) true := by
    congr 2
    funext v
    simp [decide_eq_true_eq]
  have hfac :
      ((PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).map fun v =>
        decide (∀ k : Fin m, decide (parityZ2 (v k) = g k) = true)) true =
      ∏ k : Fin m, ((PMF.uniformOfFintype (Fin d → ZMod q)).map
        fun f => decide (parityZ2 f = g k)) true := by
    convert prob_uniform_forall_eq (fun k (f : Fin d → ZMod q) => decide (parityZ2 f = g k))
  rw [heq, hfac]
  calc (∏ k : Fin m, ((PMF.uniformOfFintype (Fin d → ZMod q)).map
        fun f => decide (parityZ2 f = g k)) true)
      = ∏ _k : Fin m, (1 / 2 : ℝ≥0∞) :=
        Finset.prod_congr rfl fun k _ => prob_parityZ2_uniform_eq_half hd hq2 (g k)
    _ = (1 / 2 : ℝ≥0∞) ^ m := by simp

private theorem parityZ2_smul {d q : ℕ} [NeZero q] (hq2 : 2 ∣ q) (c : ZMod q)
    (f : Fin d → ZMod q) :
    parityZ2 (c • f) = ZMod.castHom hq2 (ZMod 2) c * parityZ2 f := by
  have hcast : ∀ x : ZMod q, ((x.val : ℕ) : ZMod 2) = ZMod.castHom hq2 (ZMod 2) x := fun x => by
    rw [← map_natCast (ZMod.castHom hq2 (ZMod 2)), ZMod.natCast_zmod_val]
  simp only [parityZ2, Pi.smul_apply, smul_eq_mul, hcast, map_mul, ← Finset.mul_sum]

private theorem parityZ2_one {d q : ℕ} (hd : 0 < d) (hq : 1 < q) :
    parityZ2 (1 : Negacyclic (ZMod q) d).coeffs = 1 := by
  have : Fact (1 < q) := ⟨hq⟩
  rw [parityZ2, Finset.sum_eq_single ⟨0, hd⟩]
  · simp [Negacyclic.coeffs_one, ZMod.val_one]
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [Negacyclic.coeffs_one, hi0]
  · simp

private theorem rgswNoiselessOne_parity_body {d q b ℓ : ℕ} [NeZero q] (hd : 0 < d) (hq2 : 2 ∣ q)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (s₀ : Negacyclic (ZMod q) d) (k : Fin (2 * ℓ)) :
    let C : RGSWCiphertext d q ℓ :=
      ⟨fun j => ⟨a₀ j, a₀ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (-(1 : Negacyclic _ _) * s₀)⟩,
       fun j => ⟨a₁ j, a₁ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (1 : Negacyclic _ _)⟩⟩
    parityZ2 (((pairToRGSWEquiv d q ℓ).symm C).2 k) =
      if h : k.val < ℓ then
        (parityZ2 (a₀ ⟨k.val, h⟩).coeffs +
          ZMod.castHom hq2 (ZMod 2) (2 ^ (k.val * b) : ZMod q)) * parityZ2 s₀.coeffs
      else
        parityZ2 (a₁ ⟨k.val - ℓ, by omega⟩).coeffs * parityZ2 s₀.coeffs +
          ZMod.castHom hq2 (ZMod 2) (2 ^ ((k.val - ℓ) * b) : ZMod q) := by
  intro C
  have hq1 : 1 < q := lt_of_lt_of_le (by decide) (Nat.le_of_dvd (NeZero.pos q) hq2)
  by_cases hk : k.val < ℓ
  · have hm : ((pairToRGSWEquiv d q ℓ).symm C).2 k =
        (a₀ ⟨k.val, hk⟩ * s₀).coeffs +
          ((2 ^ (k.val * b) : ZMod q) • (-(1 : Negacyclic (ZMod q) d) * s₀)).coeffs := by
      simp [C, pairToRGSWEquiv, hk]
    have hneg : parityZ2 (-s₀.coeffs) = parityZ2 s₀.coeffs := by
      have hm1 : ZMod.castHom hq2 (ZMod 2) (-1 : ZMod q) = 1 := by rw [map_neg, map_one]; decide
      simpa [hm1] using parityZ2_smul hq2 (-1 : ZMod q) s₀.coeffs
    rw [hm, parityZ2_add hq2, Negacyclic.coeffs_mul, parityZ2_negacyclicMul hq2]
    simp only [dite_eq_left hk, Negacyclic.coeffs_smul, neg_one_mul, Negacyclic.coeffs_neg,
      parityZ2_smul hq2, hneg, add_mul]
  · have hm : ((pairToRGSWEquiv d q ℓ).symm C).2 k =
        (a₁ ⟨k.val - ℓ, by omega⟩ * s₀).coeffs +
          ((2 ^ ((k.val - ℓ) * b) : ZMod q) • (1 : Negacyclic (ZMod q) d)).coeffs := by
      simp [C, pairToRGSWEquiv, hk]
    rw [hm, parityZ2_add hq2, Negacyclic.coeffs_mul, parityZ2_negacyclicMul hq2,
      Negacyclic.coeffs_smul, parityZ2_smul hq2, parityZ2_one hd hq1, mul_one, dite_eq_right hk]

private theorem rgswNoiselessOne_parity_event {d q b ℓ : ℕ} [NeZero q] (hd : 0 < d) (hq2 : 2 ∣ q)
    (hℓ : 0 < ℓ) (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (s₀ : Negacyclic (ZMod q) d) :
    let C : RGSWCiphertext d q ℓ :=
      ⟨fun j => ⟨a₀ j, a₀ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (-(1 : Negacyclic _ _) * s₀)⟩,
       fun j => ⟨a₁ j, a₁ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (1 : Negacyclic _ _)⟩⟩
    rgswParityWord ℓ d (encodeRGSW C) =
      decide (∀ k : Fin (2 * ℓ),
        parityZ2 ((rgswVecSplitEquiv d q ℓ).symm (a₀, a₁) k) =
          if _ : k.val < ℓ then
            if parityZ2 s₀.coeffs = 0 then 0
            else ZMod.castHom hq2 (ZMod 2) (2 ^ (k.val * b) : ZMod q)
          else ZMod.castHom hq2 (ZMod 2) (2 ^ ((k.val - ℓ) * b) : ZMod q)) := by
  intro C
  set p := (pairToRGSWEquiv d q ℓ).symm C
  rw [encodeRGSW, show ModuleLWE.encodeSample p = ModuleLWE.encodeSample (p.1, p.2) from rfl,
    rgswParityWord_encodeSample]
  have hp1 : ∀ k : Fin (2 * ℓ), p.1 k 0 = (rgswVecSplitEquiv d q ℓ).symm (a₀, a₁) k :=
    fun k => by by_cases hk : k.val < ℓ <;> simp [p, C, pairToRGSWEquiv, rgswVecSplitEquiv, hk]
  have hp2 : ∀ k : Fin (2 * ℓ), parityZ2 (p.2 k) =
      if h : k.val < ℓ then
        (parityZ2 (a₀ ⟨k.val, h⟩).coeffs +
          ZMod.castHom hq2 (ZMod 2) (2 ^ (k.val * b) : ZMod q)) * parityZ2 s₀.coeffs
      else
        parityZ2 (a₁ ⟨k.val - ℓ, by omega⟩).coeffs * parityZ2 s₀.coeffs +
          ZMod.castHom hq2 (ZMod 2) (2 ^ ((k.val - ℓ) * b) : ZMod q) :=
    rgswNoiselessOne_parity_body (b := b) hd hq2 a₀ a₁ s₀
  have hpow0 : ZMod.castHom hq2 (ZMod 2) (2 ^ (0 * b) : ZMod q) = 1 := by
    rw [zero_mul, pow_zero, map_one]
  have h0iff : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
  have h1ne : ∀ x : ZMod 2, x + 1 ≠ x := by decide
  refine Bool.eq_iff_iff.mpr ?_
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (parityZ2 s₀.coeffs) with hσ | hσ
  · have hnotz : ¬ ∀ k : Fin (2 * ℓ), parityZ2 (p.2 k) = 0 := by
      intro hz
      have hz0 := hz ⟨ℓ, by omega⟩
      rw [hp2, dite_eq_right (Nat.lt_irrefl ℓ), hσ, mul_zero, zero_add, Nat.sub_self, hpow0] at hz0
      exact one_ne_zero hz0
    simp only [decide_eq_true_eq, hnotz, false_or, hσ, ite_true]
    refine forall_congr' fun k => ?_
    by_cases hlt : k.val < ℓ <;> simp [hp1, hp2, rgswVecSplitEquiv, hlt, hσ, eq_comm]
  · have hnoteq : ¬ ∀ k : Fin (2 * ℓ), parityZ2 (p.2 k) = parityZ2 (p.1 k 0) := by
      intro heq
      have heq0 := heq ⟨0, by omega⟩
      rw [hp2, hp1, rgswVecSplitEquiv, Equiv.coe_fn_symm_mk, dite_eq_left hℓ, dite_eq_left hℓ, hσ,
        mul_one, hpow0] at heq0
      exact h1ne _ heq0
    simp only [decide_eq_true_eq, hnoteq, or_false, hσ, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
    refine forall_congr' fun k => ?_
    by_cases hlt : k.val < ℓ <;> simp [hp2, rgswVecSplitEquiv, hlt, hσ, h0iff]

private theorem rgswUniform_encodeSample_map (d q ℓ : ℕ) [NeZero q] :
    (uniformRGSWCiphertext d q ℓ).map encodeRGSW =
      (PMF.uniformOfFintype
          (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q))).map
        fun p => encodeRGSW (pairToRGSWEquiv d q ℓ p) := by
  have h := congrArg (PMF.map encodeRGSW) (uniform_map_shiftRGSWCt (d := d) (q := q) (ℓ := ℓ) 0 0)
  rw [PMF.map_comp] at h
  refine h.symm.trans ?_
  congr 1
  funext p
  exact congrArg encodeRGSW (by ext j i <;> simp [shiftRGSWCt, pairToRGSWEquiv])

private theorem prob_rgswNoiselessOne_fixed_secret {d q b ℓ : ℕ} [NeZero q] (hd : 0 < d)
    (hq2 : 2 ∣ q) (hℓ : 0 < ℓ) (s₀ : Negacyclic (ZMod q) d) :
    ((PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₀ =>
      (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₁ =>
        PMF.pure (rgswParityWord ℓ d (encodeRGSW
          ⟨fun j => ⟨a₀ j, a₀ j * s₀ + (2 ^ (j.val * b) : ZMod q) •
              (-(1 : Negacyclic _ _) * s₀)⟩,
           fun j => ⟨a₁ j, a₁ j * s₀ + (2 ^ (j.val * b) : ZMod q) •
              (1 : Negacyclic _ _)⟩⟩))) true =
      (1 / 2 : ℝ≥0∞) ^ (2 * ℓ) := by
  let target : Fin (2 * ℓ) → ZMod 2 := fun k =>
    if _ : k.val < ℓ then
      if parityZ2 s₀.coeffs = 0 then 0 else ZMod.castHom hq2 (ZMod 2) (2 ^ (k.val * b) : ZMod q)
    else ZMod.castHom hq2 (ZMod 2) (2 ^ ((k.val - ℓ) * b) : ZMod q)
  have hsplit :
      ((PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₀ =>
        (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₁ =>
          PMF.pure (rgswParityWord ℓ d (encodeRGSW
            ⟨fun j => ⟨a₀ j, a₀ j * s₀ + (2 ^ (j.val * b) : ZMod q) •
                (-(1 : Negacyclic _ _) * s₀)⟩,
             fun j => ⟨a₁ j, a₁ j * s₀ + (2 ^ (j.val * b) : ZMod q) •
                (1 : Negacyclic _ _)⟩⟩))) =
      (PMF.uniformOfFintype (Fin (2 * ℓ) → Fin d → ZMod q)).map
        fun v => decide (∀ k : Fin (2 * ℓ), parityZ2 (v k) = target k) := by
    relabel_uniform (rgswVecSplitEquiv d q ℓ).symm with p
    rcases p with ⟨a₀, a₁⟩
    exact congrArg PMF.pure (rgswNoiselessOne_parity_event (b := b) hd hq2 hℓ a₀ a₁ s₀)
  rw [hsplit, prob_uniform_all_parityZ2_eq hd hq2]

/-- On noiseless (`0` error) RGSW encryptions of `1` with `0 < d`, `0 < ℓ`, and an even modulus
`2 ∣ q`, `rgswNoiselessParityDistinguisher` accepts with exact probability `(1 / 2) ^ (2 * ℓ)`. -/
theorem succProbability_rgswNoiselessParity_one (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) (hℓ : 0 < ℓ κ) :
    Game.succProbability (distinguishingGame
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1) κ)
      (rgswNoiselessParityDistinguisher ℓ d κ)) = (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) := by
  have htrue :
      (distinguishingGame
        (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 1) κ)
        (rgswNoiselessParityDistinguisher ℓ d κ)) true = (1 / 2 : ℝ≥0∞) ^ (2 * ℓ κ) := by
    simp only [distinguishingGame_eq_bind, rgswEncodedEnsemble, rgswCiphertextLaw,
      rgswNoiselessParityDistinguisher, ProbComp.eval_pure, pmf_norm, Pi.zero_apply, add_zero]
    rw [PMF.bind_apply]
    simp_rw [prob_rgswNoiselessOne_fixed_secret (b := b κ) hd hq2 hℓ]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  ennreal_to_nnreal [Game.succProbability] using htrue

/-- On `rgswUniformEnsemble` with `0 < d` and an even modulus `2 ∣ q`,
`rgswNoiselessParityDistinguisher` accepts with probability at most `2 * (1 / 2) ^ (2 * ℓ)`. -/
theorem succProbability_rgswNoiselessParity_uniform_le (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) :
    Game.succProbability (distinguishingGame (rgswUniformEnsemble d q ℓ κ)
      (rgswNoiselessParityDistinguisher ℓ d κ)) ≤ 2 * (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) := by
  have hle :
      (distinguishingGame (rgswUniformEnsemble d q ℓ κ)
        (rgswNoiselessParityDistinguisher ℓ d κ)) true ≤ 2 * (1 / 2 : ℝ≥0∞) ^ (2 * ℓ κ) := by
    rw [distinguishingGame_eq_bind, rgswUniformEnsemble, rgswUniform_encodeSample_map]
    simp only [pmf_norm, rgswNoiselessParityDistinguisher, ProbComp.eval_pure, Function.comp_def]
    have hrw : ∀ p : Matrix (Fin (2 * ℓ κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)) ×
        (Fin (2 * ℓ κ) → Fin (d κ) → ZMod (q κ)),
        rgswParityWord (ℓ κ) (d κ) (encodeRGSW (pairToRGSWEquiv (d κ) (q κ) (ℓ κ) p)) =
          decide ((∀ k : Fin (2 * ℓ κ), parityZ2 (p.2 k) = 0) ∨
            (∀ k : Fin (2 * ℓ κ), parityZ2 (p.2 k) = parityZ2 (p.1 k 0))) := by
      intro p
      rcases p with ⟨A, v⟩
      simp only [encodeRGSW, Equiv.symm_apply_apply]
      exact rgswParityWord_encodeSample A v
    simp_rw [hrw]
    let Mat := Matrix (Fin (2 * ℓ κ)) (Fin 1) (Fin (d κ) → ZMod (q κ))
    let Vec := Fin (2 * ℓ κ) → Fin (d κ) → ZMod (q κ)
    let pairLaw := PMF.uniformOfFintype (Mat × Vec)
    have hbranch (g : Mat → Fin (2 * ℓ κ) → ZMod 2) :
        (pairLaw.map fun p => decide (∀ k : Fin (2 * ℓ κ), parityZ2 (p.2 k) = g p.1 k)) true =
          (1 / 2 : ℝ≥0∞) ^ (2 * ℓ κ) := by
      dsimp only [pairLaw]
      rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_apply]
      have hinner (A : Mat) :
          ((PMF.map (fun v => (A, v)) (PMF.uniformOfFintype Vec)).map fun p =>
            decide (∀ k : Fin (2 * ℓ κ), parityZ2 (p.2 k) = g p.1 k)) true =
          (1 / 2 : ℝ≥0∞) ^ (2 * ℓ κ) := by
        rw [PMF.map_comp]
        exact prob_uniform_all_parityZ2_eq hd hq2 (g A)
      simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have h1 := hbranch fun _ _ => 0
    have h2 := hbranch fun A k => parityZ2 (A k 0)
    have hunion :
        (pairLaw.map fun p => decide ((∀ k : Fin (2 * ℓ κ), parityZ2 (p.2 k) = 0) ∨
          (∀ k : Fin (2 * ℓ κ), parityZ2 (p.2 k) = parityZ2 (p.1 k 0)))) true ≤
          (pairLaw.map fun p => decide (∀ k : Fin (2 * ℓ κ), parityZ2 (p.2 k) = 0)) true +
            (pairLaw.map fun p => decide (∀ k : Fin (2 * ℓ κ),
              parityZ2 (p.2 k) = parityZ2 (p.1 k 0))) true :=
      Cslib.Probability.PMF.map_true_le_add pairLaw fun p _ hp => by simpa using hp
    exact hunion.trans (by rw [h1, h2, ← two_mul])
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Exact distinguishing advantage `1 - (1 / 2) ^ (2 * ℓ κ)` of
`rgswNoiselessParityDistinguisher` between noiseless encryptions of `0` and `1` for `0 < d κ`,
`0 < ℓ κ`, and even modulus `2 ∣ q κ`. -/
theorem advantage_rgswNoiselessParity_zero_one (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) (hℓ : 0 < ℓ κ) :
    Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 0) κ)
          (rgswNoiselessParityDistinguisher ℓ d κ))
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 1) κ)
          (rgswNoiselessParityDistinguisher ℓ d κ)) =
      1 - (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) := by
  have h0 := succProbability_rgswNoiselessParity_zero d q b ℓ secret hq2
  have h1 := succProbability_rgswNoiselessParity_one d q b ℓ secret hd hq2 hℓ
  rw [Game.succProbability_eq_one_iff] at h0
  rw [h0, Game.advantage_pure_true_left, Game.failProbability_eq, h1]

/-- Lower bound `1 - 2 * (1 / 2) ^ (2 * ℓ κ)` on the distinguishing advantage of
`rgswNoiselessParityDistinguisher` between noiseless encryptions of `0` and `rgswUniformEnsemble`.
-/
theorem advantage_rgswNoiselessParity_uniform_ge (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) :
    1 - 2 * (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) ≤
      Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 0) κ)
          (rgswNoiselessParityDistinguisher ℓ d κ))
        (distinguishingGame (rgswUniformEnsemble d q ℓ κ)
          (rgswNoiselessParityDistinguisher ℓ d κ)) := by
  have h0 := succProbability_rgswNoiselessParity_zero d q b ℓ secret hq2
  have hu := succProbability_rgswNoiselessParity_uniform_le d q ℓ hd hq2
  rw [Game.succProbability_eq_one_iff] at h0
  rw [h0, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hu 1

/-- Any concrete adversary class `Within` admitting `rgswNoiselessParityDistinguisher ℓ d` at
`(κ, r)` fails `Game.IndistinguishableWithin` on noiseless RGSW encryptions of `0` vs `1` below
`1 - (1 / 2) ^ (2 * ℓ κ)`. -/
theorem not_rgsw_controlWithin_of_noiseless {Resource : Type*}
    (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {Within : ℕ → Resource → Crypto.Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) (hℓ : 0 < ℓ κ)
    (hW : Within κ r (rgswNoiselessParityDistinguisher ℓ d))
    (hε : ε κ r < 1 - (1 / 2 : ℝ≥0) ^ (2 * ℓ κ)) :
    ¬ Game.IndistinguishableWithin
      (fun D k => distinguishingGame
        (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 0) k) (D k))
      (fun D k => distinguishingGame
        (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 1) k) (D k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r (rgswNoiselessParityDistinguisher ℓ d) hW
    (by rwa [advantage_rgswNoiselessParity_zero_one d q b ℓ secret hd hq2 hℓ])

/-- Asymptotic noiseless even-modulus RGSW refutation: for unary-polytime `ℓ` and `d` with
eventually `0 < d κ`, `0 < ℓ κ`, and `2 ∣ q κ`, noiseless RGSW encryptions of `0` and `1` are
not `ComputationallyIndistinguishable` (for any secret law). -/
theorem not_rgsw_indistinguishable_of_noiseless (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hd_pos : ∀ᶠ κ in Filter.atTop, 0 < d κ)
    (hℓ_pos : ∀ᶠ κ in Filter.atTop, 0 < ℓ κ)
    (hq2 : ∀ᶠ κ in Filter.atTop, 2 ∣ q κ) :
    ¬ ComputationallyIndistinguishable
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0))
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1)) := by
  intro hind
  have hnegl := hind (rgswNoiselessParityDistinguisher ℓ d)
    (isPPT_rgswNoiselessParityDistinguisher hℓ hd)
  have hlt := Filter.Tendsto.eventually_lt_const (u := (1 / 2 : ℝ≥0)) (by norm_num) (hnegl 1)
  obtain ⟨K, hK⟩ := ((hd_pos.and (hℓ_pos.and hq2)).and hlt).exists_forall_of_atTop
  rcases hK (max K 1) (le_max_left _ _) with ⟨⟨hdk, hℓk, hqk⟩, hbound⟩
  have hadv := advantage_rgswNoiselessParity_zero_one d q b ℓ secret hdk hqk hℓk
  have hpow : (1 / 2 : ℝ≥0) ^ (2 * ℓ (max K 1)) ≤ 1 / 4 := by
    have hexp : 2 ≤ 2 * ℓ (max K 1) := by omega
    calc (1 / 2 : ℝ≥0) ^ (2 * ℓ (max K 1))
        ≤ (1 / 2 : ℝ≥0) ^ 2 := pow_le_pow_of_le_one zero_le (by norm_num) hexp
      _ = 1 / 4 := by norm_num
  have hge : (3 / 4 : ℝ≥0) ≤
      Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 0) (max K 1))
          (rgswNoiselessParityDistinguisher ℓ d (max K 1)))
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 1) (max K 1))
          (rgswNoiselessParityDistinguisher ℓ d (max K 1))) := by
    rw [hadv]
    have hsub : (1 : ℝ≥0) - 1 / 4 ≤ 1 - (1 / 2 : ℝ≥0) ^ (2 * ℓ (max K 1)) :=
      tsub_le_tsub_left hpow 1
    have h34 : (1 : ℝ≥0) - 1 / 4 = 3 / 4 := by
      have hle : (1 / 4 : ℝ≥0) ≤ 1 := by
        rw [← NNReal.coe_le_coe]
        norm_num
      apply NNReal.coe_injective
      rw [NNReal.coe_sub hle]
      norm_num
    rwa [h34] at hsub
  have hm1 : (1 : ℝ≥0) ≤ (max K 1 : ℕ) := by exact_mod_cast le_max_right K 1
  have hprod : (3 / 4 : ℝ≥0) ≤ ((max K 1 : ℕ) : ℝ≥0) ^ 1 *
      Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 0) (max K 1))
          (rgswNoiselessParityDistinguisher ℓ d (max K 1)))
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 1) (max K 1))
          (rgswNoiselessParityDistinguisher ℓ d (max K 1))) := by
    rw [pow_one]
    exact (one_mul (3 / 4 : ℝ≥0)).symm.le.trans (mul_le_mul' hm1 hge)
  have h12 : (1 / 2 : ℝ≥0) ≤ 3 / 4 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  exact not_lt.mpr h12 (hprod.trans_lt hbound)

private theorem moduleLWE_advantage_rgswNoiselessParity_ge (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) :
    1 - 2 * (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) ≤
      ModuleLWE.advantage (secret κ) (PMF.pure 0)
        (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
          (n := d) (q := q) (rgswNoiselessParityDistinguisher ℓ d) κ) := by
  have hreal :
      ModuleLWE.realGame (secret κ) (PMF.pure 0)
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) (rgswNoiselessParityDistinguisher ℓ d) κ) =
        distinguishingGame
          (rgswEncodedEnsemble d q (fun _ => 0) ℓ (fun k => polyLaw (secret k))
            (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ)
          (rgswNoiselessParityDistinguisher ℓ d κ) := by
    have hz : (PMF.pure (0 : Fin (2 * ℓ κ) → Fin (d κ) → ZMod (q κ))) =
        combineRGSWErrorLaw (PMF.pure 0) (PMF.pure 0) := by
      simp only [combineRGSWErrorLaw, pmf_norm]
      congr 1
      ext k i
      simp
    rw [hz, distinguishingGame_eq_bind, rgswEncodedEnsemble, rgswCiphertextLaw_eq_moduleLWE_map]
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw,
      ModuleLWE.Distinguisher.ofWords, encodeRGSW, pmf_norm]
    have hsh0 (C : RGSWCiphertext (d κ) (q κ) (ℓ κ)) : shiftRGSWCt 0 0 C = C := by
      ext j i <;> simp [shiftRGSWCt]
    simp_rw [hsh0, Equiv.symm_apply_apply]
    pmf_swap
  have hrand :
      ModuleLWE.randomGame
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) (rgswNoiselessParityDistinguisher ℓ d) κ) =
        distinguishingGame (rgswUniformEnsemble d q ℓ κ)
          (rgswNoiselessParityDistinguisher ℓ d κ) := by
    rw [ModuleLWE.randomGame_eq, distinguishingGame_eq_bind, rgswUniformEnsemble,
      rgswUniform_encodeSample_map]
    simp only [ModuleLWE.Distinguisher.ofWords, encodeRGSW, Equiv.symm_apply_apply, pmf_norm]
  rw [ModuleLWE.advantage, hreal, hrand]
  exact advantage_rgswNoiselessParity_uniform_ge d q (fun _ => 0) ℓ
    (fun k => polyLaw (secret k)) hd hq2

/-- Any concrete adversary class `Within` admitting
`ModuleLWE.Distinguisher.ofWords (rgswNoiselessParityDistinguisher ℓ d)` at `(κ, r)` fails
`Game.IndistinguishableWithin` on noiseless `(2 * ℓ) × 1` `ModuleLWE` with even modulus below
`1 - 2 * (1 / 2) ^ (2 * ℓ κ)`. -/
theorem not_moduleLWE_indistinguishableWithin_of_noiseless {Resource : Type*}
    (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    {Within : ℕ → Resource → ModuleLWE.Distinguisher (fun k => 2 * ℓ k) (fun _ => 1) d q → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (hd : 0 < d κ) (hq2 : 2 ∣ q κ)
    (hW : Within κ r (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
      (n := d) (q := q) (rgswNoiselessParityDistinguisher ℓ d)))
    (hε : ε κ r < 1 - 2 * (1 / 2 : ℝ≥0) ^ (2 * ℓ κ)) :
    ¬ Game.IndistinguishableWithin
        (fun D k => ModuleLWE.realGame (secret k) (PMF.pure 0) (D k))
        (fun D k => ModuleLWE.randomGame (D k)) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r _ hW
    (hε.trans_le (moduleLWE_advantage_rgswNoiselessParity_ge d q ℓ secret hd hq2))

/-- Asymptotic noiseless even-modulus `DecisionModuleLWEWith` break for `(2 * ℓ) × 1` instances
when `ℓ`, `d` are unary-polytime and eventually `0 < d κ`, `0 < ℓ κ`, `2 ∣ q κ`. -/
theorem not_decisionModuleLWEWith_of_noiseless (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hd_pos : ∀ᶠ κ in Filter.atTop, 0 < d κ)
    (hℓ_pos : ∀ᶠ κ in Filter.atTop, 0 < ℓ κ)
    (hq2 : ∀ᶠ κ in Filter.atTop, 2 ∣ q κ) :
    ¬ DecisionModuleLWEWith (fun k => 2 * ℓ k) (fun _ => 1) d q secret
        (fun _ => PMF.pure 0) := by
  intro hlwe
  let D := ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
    (n := d) (q := q) (rgswNoiselessParityDistinguisher ℓ d)
  have hD : ModuleLWE.Distinguisher.IsPPT D := by
    obtain ⟨k, S, hfin, mach, c, d', hrun⟩ := isPPT_rgswNoiselessParityDistinguisher hℓ hd
    refine ⟨k, S, hfin, mach, c, d', fun x => ?_⟩
    simpa [ModuleLWE.encInput, ModuleLWE.Input.words, ModuleLWE.Distinguisher.ofWords, D] using
      hrun x.words
  have hnegl := hlwe D hD
  have hlt := Filter.Tendsto.eventually_lt_const (u := (1 / 4 : ℝ≥0)) (by norm_num) (hnegl 1)
  obtain ⟨K, hK⟩ := ((hd_pos.and (hℓ_pos.and hq2)).and hlt).exists_forall_of_atTop
  rcases hK (max K 1) (le_max_left _ _) with ⟨⟨hdk, hℓk, hqk⟩, hbound⟩
  have hadv := moduleLWE_advantage_rgswNoiselessParity_ge d q ℓ secret hdk hqk
  have hpow : (2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ (2 * ℓ (max K 1)) ≤ 1 / 2 := by
    have hexp : 2 ≤ 2 * ℓ (max K 1) := by omega
    calc (2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ (2 * ℓ (max K 1))
        ≤ 2 * (1 / 2 : ℝ≥0) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one zero_le (by norm_num) hexp) zero_le
      _ = 1 / 2 := by norm_num
  have hge : (1 / 2 : ℝ≥0) ≤ ModuleLWE.advantage (secret (max K 1)) (PMF.pure 0) (D (max K 1)) := by
    have hsub : (1 : ℝ≥0) - 1 / 2 ≤ 1 - 2 * (1 / 2 : ℝ≥0) ^ (2 * ℓ (max K 1)) :=
      tsub_le_tsub_left hpow 1
    have h12 : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (by norm_num)]
      norm_num
    rw [h12] at hsub
    exact hsub.trans hadv
  have hm1 : (1 : ℝ≥0) ≤ (max K 1 : ℕ) := by exact_mod_cast le_max_right K 1
  have hprod : (1 / 2 : ℝ≥0) ≤ ((max K 1 : ℕ) : ℝ≥0) ^ 1 *
      ModuleLWE.advantage (secret (max K 1)) (PMF.pure 0) (D (max K 1)) := by
    rw [pow_one]
    exact (one_mul (1 / 2 : ℝ≥0)).symm.le.trans (mul_le_mul' hm1 hge)
  have hcontr : (1 / 2 : ℝ≥0) < 1 / 4 := hprod.trans_lt hbound
  exact absurd (NNReal.coe_lt_coe.mpr hcontr) (by norm_num)

/-- Centered `ZMod q` ball predicate: `z.val ≤ B ∨ q - B ≤ z.val`. -/
@[expose] def inZModBall (B q : ℕ) (z : ZMod q) : Bool :=
  decide (z.val ≤ B ∨ q - B ≤ z.val)

private theorem inZModBall_intCast {B q : ℕ} [NeZero q] {e : ℤ} (he : |e| ≤ B) :
    inZModBall B q (e : ZMod q) = true := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp he
  rw [inZModBall, decide_eq_true_eq]
  by_cases hnonneg : 0 ≤ e
  · left
    have hnat : (e.toNat : ℤ) = e := Int.toNat_of_nonneg hnonneg
    have hle : e.toNat ≤ B := by omega
    have hval : (e : ZMod q).val = e.toNat % q := by
      have he' : (e : ZMod q) = (e.toNat : ZMod q) :=
        (congrArg (Int.cast : ℤ → ZMod q) hnat.symm).trans (Int.cast_natCast _)
      rw [he', ZMod.val_natCast]
    exact hval ▸ (Nat.mod_le _ _).trans hle
  · right
    let m : ℕ := (-e).toNat
    have hm : (m : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    have hmle : m ≤ B := by omega
    have heq : (e : ZMod q) = -(m : ZMod q) := by
      rw [show e = -(m : ℤ) by omega, Int.cast_neg, Int.cast_natCast]
    rw [heq]
    by_cases h0 : (m : ZMod q) = 0
    · have hdvd : q ∣ m := (ZMod.natCast_eq_zero_iff m q).mp h0
      have hqm : q ≤ m := Nat.le_of_dvd (by omega) hdvd
      simp [h0]
      omega
    · rw [ZMod.neg_val, ite_eq_right h0, ZMod.val_natCast]
      have hmq : m % q ≤ B := (Nat.mod_le m q).trans hmle
      omega

private theorem card_filter_inZModBall_le (B q : ℕ) [NeZero q] :
    (Finset.univ.filter fun z : ZMod q => inZModBall B q z = true).card ≤ 2 * B + 1 := by
  let S : Finset ℕ := Finset.range (B + 1) ∪ Finset.Ico (q - B) q
  have hle : (Finset.univ.filter fun z : ZMod q => inZModBall B q z = true).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn ZMod.val ?_ (fun _ _ _ _ h => ZMod.val_injective q h)
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, inZModBall,
      decide_eq_true_eq] at hz
    simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    rcases hz with h1 | h2
    · exact Or.inl (Nat.lt_succ_of_le h1)
    · exact Or.inr ⟨h2, ZMod.val_lt z⟩
  have hS : S.card ≤ 2 * B + 1 := by
    calc S.card ≤ (Finset.range (B + 1)).card + (Finset.Ico (q - B) q).card :=
          Finset.card_union_le _ _
      _ = (B + 1) + (q - (q - B)) := by simp
      _ ≤ 2 * B + 1 := by omega
  exact hle.trans hS

/-- Enumerates all `d`-element lists of integers in `[0, q)`. -/
@[expose] def allCoeffLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | d + 1, q => (List.range q).flatMap fun c => (allCoeffLists d q).map (c :: ·)

private theorem mem_allCoeffLists_iff {d q : ℕ} {s : List ℕ} :
    s ∈ allCoeffLists d q ↔ s.length = d ∧ ∀ x ∈ s, x < q := by
  induction d generalizing s with
  | zero =>
    simp only [allCoeffLists, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, -⟩; rfl
  | succ d ih =>
    simp only [allCoeffLists, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨c, hc, tail, htail, rfl⟩
      obtain ⟨hlen, hmem⟩ := (ih (s := tail)).mp htail
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact hmem x hx
    · rintro ⟨hlen, hmem⟩
      cases s with
      | nil => simp at hlen
      | cons c tail =>
        refine ⟨c, hmem c List.mem_cons_self, tail, (ih (s := tail)).mpr ⟨by simpa using hlen,
          fun x hx => hmem x (List.mem_cons_of_mem c hx)⟩, rfl⟩

/-- Exact integer `i`-th coefficient of the negacyclic product `a * s mod (X^d + 1)`. -/
@[expose] def negacyclicMulInt (d : ℕ) (a s : List ℕ) (i : ℕ) : ℤ :=
  (List.range d).foldl (fun acc c =>
    if c ≤ i then acc + (a.getD (i - c) 0 : ℤ) * (s.getD c 0 : ℤ)
    else acc - (a.getD (d + i - c) 0 : ℤ) * (s.getD c 0 : ℤ)) 0

private theorem foldl_add_range (n : ℕ) (f : ℕ → ℤ) (init : ℤ) :
    (List.range n).foldl (fun acc c => acc + f c) init = init + ∑ c ∈ Finset.range n, f c := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, Finset.sum_range_succ, add_assoc]

private theorem intCast_negacyclicMulInt {d q : ℕ} [NeZero q] (a s : Fin d → ZMod q)
    {i : ℕ} (hi : i < d) :
    ((negacyclicMulInt d (polyResidues a) (polyResidues s) i : ℤ) : ZMod q) =
      negacyclicMul a s ⟨i, hi⟩ := by
  have hfold : negacyclicMulInt d (polyResidues a) (polyResidues s) i =
      ∑ c : Fin d,
        (if c.val ≤ i then
            ((polyResidues a).getD (i - c.val) 0 : ℤ) * ((polyResidues s).getD c.val 0 : ℤ)
         else
            -(((polyResidues a).getD (d + i - c.val) 0 : ℤ) *
              ((polyResidues s).getD c.val 0 : ℤ))) := by
    unfold negacyclicMulInt
    have hrw : (fun acc c =>
        if c ≤ i then acc + ((polyResidues a).getD (i - c) 0 : ℤ) * ((polyResidues s).getD c 0 : ℤ)
        else acc - ((polyResidues a).getD (d + i - c) 0 : ℤ) * ((polyResidues s).getD c 0 : ℤ)) =
        (fun acc c => acc +
          if c ≤ i then ((polyResidues a).getD (i - c) 0 : ℤ) * ((polyResidues s).getD c 0 : ℤ)
          else -(((polyResidues a).getD (d + i - c) 0 : ℤ) * ((polyResidues s).getD c 0 : ℤ))) := by
      funext acc c
      split_ifs <;> ring
    rw [hrw, foldl_add_range, zero_add, ← Fin.sum_univ_eq_sum_range (fun c : ℕ =>
      if c ≤ i then ((polyResidues a).getD (i - c) 0 : ℤ) * ((polyResidues s).getD c 0 : ℤ)
      else -(((polyResidues a).getD (d + i - c) 0 : ℤ) * ((polyResidues s).getD c 0 : ℤ))) d]
  rw [hfold, Int.cast_sum, negacyclicMul, Matrix.mulVec_apply, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hget : ∀ (f : Fin d → ZMod q) {j : ℕ} (hj : j < d),
      (((polyResidues f).getD j 0 : ℤ) : ZMod q) = f ⟨j, hj⟩ := fun f {_} hj => by
    simp only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj,
      Option.getD_some, Int.cast_natCast, ZMod.natCast_zmod_val]
  by_cases hci : c.val ≤ i
  · have hic : i - c.val < d := by omega
    have hci' : c ≤ ⟨i, hi⟩ := Fin.le_def.mpr hci
    simp only [hci, ↓reduceIte, Int.cast_mul, hget a hic, hget s c.isLt]
    simp [rotMatrix, hci']
  · have hdic : d + i - c.val < d := by
      have := c.isLt
      omega
    have hci' : ¬ c ≤ ⟨i, hi⟩ := fun h => hci (Fin.le_def.mp h)
    simp only [hci, ↓reduceIte, Int.cast_neg, Int.cast_mul, hget a hdic, hget s c.isLt]
    simp [rotMatrix, hci']

/-- Decides whether every coefficient of `b - a * s mod q` lies in the centered `B_e`-ball. -/
@[expose] def matchesSecretRow (d q B_e : ℕ) (a b s : List ℕ) : Bool :=
  (List.range d).all fun i =>
    let r := ((b.getD i 0 : ℤ) - negacyclicMulInt d a s i) % (q : ℤ)
    decide (r ≤ (B_e : ℤ) ∨ (q : ℤ) - (B_e : ℤ) ≤ r)

/-- Computable exponential-time secret-search predicate over all `s ∈ (ZMod q)^d`: checks whether
some secret `s` produces `inZModBall B_e q` residuals across all `(2 * ℓ)` rows of the decoded
RGSW ciphertext. -/
@[expose] def rgswSecretSearchWord (ℓ d q B_e : ℕ) (sw : List Bool) : Bool :=
  let p := ModuleLWE.sampleDecoder.decode sw
  let aRes := ModuleLWE.entryResidues (2 * ℓ) 1 d
    ((Decoder.list (Decoder.list Decoder.nat)).decode p.1)
  let bRes := ModuleLWE.chunkResidues (2 * ℓ) d p.2
  (allCoeffLists d q).any fun s =>
    (List.range (2 * ℓ)).all fun k =>
      matchesSecretRow d q B_e ((aRes.getD k []).getD 0 []) (bRes.getD k []) s

/-- Computable exponential-time secret-search RGSW distinguisher parameterized by
`(ℓ, d, q, B_e)`. -/
@[expose] def rgswSecretSearchDistinguisher (ℓ d q B_e : ℕ → ℕ) : Crypto.Distinguisher :=
  fun κ sw => pure (rgswSecretSearchWord (ℓ κ) (d κ) (q κ) (B_e κ) sw)

private theorem matchesSecretRow_polyResidues {d q B_e : ℕ} [NeZero q]
    (a v s : Fin d → ZMod q) :
    matchesSecretRow d q B_e (polyResidues a) (polyResidues v) (polyResidues s) =
      decide (∀ i : Fin d, inZModBall B_e q (v i - negacyclicMul a s i) = true) := by
  have hqpos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (NeZero.pos q)
  have hz : ∀ (x : ℤ), (((x % (q : ℤ)).toNat : ℕ) : ZMod q) = (x : ZMod q) := fun x => by
    have hnn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x hqpos.ne'
    have htoNat : ((x % (q : ℤ)).toNat : ℤ) = x % (q : ℤ) := Int.toNat_of_nonneg hnn
    rw [← Int.cast_natCast, htoNat, ZMod.intCast_eq_intCast_iff]
    exact Int.emod_emod x q
  have hval : ∀ (x : ℤ), ((x : ZMod q).val : ℤ) = x % (q : ℤ) := fun x => by
    have hnn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x hqpos.ne'
    have hlt : (x % (q : ℤ)).toNat < q := by
      have := Int.emod_lt_of_pos x hqpos
      omega
    rw [← hz x, ZMod.val_natCast_of_lt hlt, Int.toNat_of_nonneg hnn]
  rw [matchesSecretRow]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, inZModBall]
  constructor
  · intro h i
    have hi := h i.val i.isLt
    have hbi : (((polyResidues v).getD i.val 0 : ℤ) : ZMod q) = v i := by
      simp [polyResidues, List.getD_eq_getElem?_getD, i.isLt]
    have hdiff : (((((polyResidues v).getD i.val 0 : ℤ) -
        negacyclicMulInt d (polyResidues a) (polyResidues s) i.val) : ℤ) : ZMod q) =
        v i - negacyclicMul a s i := by
      rw [Int.cast_sub, hbi, intCast_negacyclicMulInt a s i.isLt]
    rw [← hdiff]
    have hvi := hval (((polyResidues v).getD i.val 0 : ℤ) -
      negacyclicMulInt d (polyResidues a) (polyResidues s) i.val)
    omega
  · intro h i hi
    have hvi_pred := h ⟨i, hi⟩
    have hbi : (((polyResidues v).getD i 0 : ℤ) : ZMod q) = v ⟨i, hi⟩ := by
      simp [polyResidues, List.getD_eq_getElem?_getD, hi]
    have hdiff : (((((polyResidues v).getD i 0 : ℤ) -
        negacyclicMulInt d (polyResidues a) (polyResidues s) i) : ℤ) : ZMod q) =
        v ⟨i, hi⟩ - negacyclicMul a s ⟨i, hi⟩ := by
      rw [Int.cast_sub, hbi, intCast_negacyclicMulInt a s hi]
    have hv := hval (((polyResidues v).getD i 0 : ℤ) -
      negacyclicMulInt d (polyResidues a) (polyResidues s) i)
    rw [hdiff] at hv
    omega

private theorem rgswSecretSearchWord_encodeSample {d q ℓ B_e : ℕ} [NeZero q]
    (A : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q))
    (v : Fin (2 * ℓ) → Fin d → ZMod q) :
    rgswSecretSearchWord ℓ d q B_e (ModuleLWE.encodeSample (A, v)) =
      decide (∃ s : Fin d → ZMod q, ∀ (k : Fin (2 * ℓ)) (i : Fin d),
        inZModBall B_e q (v k i - negacyclicMul (A k 0) s i) = true) := by
  unfold rgswSecretSearchWord ModuleLWE.encodeSample
  dsimp only
  rw [ModuleLWE.sampleDecoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix,
    ModuleLWE.chunkResidues_flattenPolyVec]
  have hvec : ∀ (k : ℕ) (hk : k < 2 * ℓ),
      (polyVecResidues v).getD k [] = polyResidues (v ⟨k, hk⟩) := fun k hk => by
    simp [polyVecResidues, List.getD_eq_getElem?_getD, hk]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨sL, hsL, hall⟩
    obtain ⟨hlen, hlt⟩ := mem_allCoeffLists_iff.mp hsL
    let s : Fin d → ZMod q := fun i => (sL[i.val]'(by omega) : ZMod q)
    have hsRes : polyResidues s = sL := by
      refine List.ext_getElem (by simp [polyResidues, hlen]) fun i hi _ => ?_
      have hi' : i < d := by simpa [polyResidues] using hi
      simp only [polyResidues, List.getElem_ofFn, s]
      exact ZMod.val_natCast_of_lt (hlt _ (List.getElem_mem _))
    refine ⟨s, fun k i => ?_⟩
    have hk := hall k.val k.isLt
    rw [rgswMatrixCol0Residue A k.isLt, hvec k.val k.isLt, ← hsRes,
      matchesSecretRow_polyResidues] at hk
    exact (of_decide_eq_true hk) i
  · rintro ⟨s, hs⟩
    refine ⟨polyResidues s, mem_allCoeffLists_iff.mpr ⟨by simp [polyResidues], fun x hx => ?_⟩,
      fun k hk => ?_⟩
    · simp only [polyResidues, List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      exact ZMod.val_lt _
    · rw [rgswMatrixCol0Residue A hk, hvec k hk, matchesSecretRow_polyResidues]
      exact decide_eq_true fun i => hs ⟨k, hk⟩ i

/-- On `B_e`-bounded-error RGSW encryptions of `0`, `rgswSecretSearchDistinguisher` accepts with
probability `1`. -/
theorem succProbability_rgswSecretSearch_eq_one (d q b ℓ B_e : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (errInt₀ errInt₁ : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic ℤ (d κ)))
    {κ : ℕ}
    (he₀ : ∀ e₀ ∈ (errInt₀ κ).support, ∀ j i, |(e₀ j).coeffs i| ≤ B_e κ)
    (he₁ : ∀ e₁ ∈ (errInt₁ κ).support, ∀ j i, |(e₁ j).coeffs i| ≤ B_e κ) :
    Game.succProbability (distinguishingGame
      (rgswEncodedEnsemble d q b ℓ secret
        (fun k => (errInt₀ k).map fun e j => castPoly (e j))
        (fun k => (errInt₁ k).map fun e j => castPoly (e j))
        (fun _ => 0) κ)
      (rgswSecretSearchDistinguisher ℓ d q B_e κ)) = 1 := by
  rw [Game.succProbability_eq_one_iff, distinguishingGame_eq_bind, rgswEncodedEnsemble,
    rgswCiphertextLaw_eq_rgswEncrypt]
  simp only [pmf_norm, rgswSecretSearchDistinguisher, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₀ _ =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ =>
        Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₀ he0 =>
          Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₁ he1 => ?_
  set C := rgswEncrypt (b κ) s (0 : Negacyclic (ZMod (q κ)) (d κ)) a₀ a₁ e₀ e₁
  set p := (pairToRGSWEquiv (d κ) (q κ) (ℓ κ)).symm C
  rw [encodeRGSW, show ModuleLWE.encodeSample p = ModuleLWE.encodeSample (p.1, p.2) from rfl,
    rgswSecretSearchWord_encodeSample]
  congr 1
  refine decide_eq_true ⟨s.coeffs, fun k i => ?_⟩
  by_cases hk : k.val < ℓ κ
  · have hdiff : p.2 k i - negacyclicMul (p.1 k 0) s.coeffs i =
        ((e₀ ⟨k.val, hk⟩).coeffs i : ZMod (q κ)) := by
      have hm : p.2 k = (a₀ ⟨k.val, hk⟩ * s + castPoly (e₀ ⟨k.val, hk⟩)).coeffs := by
        simp [p, C, pairToRGSWEquiv, hk, rgswEncrypt_maskPart]
      have ha : p.1 k 0 = (a₀ ⟨k.val, hk⟩).coeffs := by
        simp [p, C, pairToRGSWEquiv, hk, rgswEncrypt_maskPart]
      rw [hm, ha, Negacyclic.coeffs_add, Negacyclic.coeffs_mul]
      simp [castPoly]
    rw [hdiff]
    exact inZModBall_intCast (he₀ e₀ he0 ⟨k.val, hk⟩ i)
  · have hdiff : p.2 k i - negacyclicMul (p.1 k 0) s.coeffs i =
        ((e₁ ⟨k.val - ℓ κ, by omega⟩).coeffs i : ZMod (q κ)) := by
      have hm : p.2 k = (a₁ ⟨k.val - ℓ κ, by omega⟩ * s +
          castPoly (e₁ ⟨k.val - ℓ κ, by omega⟩)).coeffs := by
        simp [p, C, pairToRGSWEquiv, hk, rgswEncrypt_bodyPart]
      have ha : p.1 k 0 = (a₁ ⟨k.val - ℓ κ, by omega⟩).coeffs := by
        simp [p, C, pairToRGSWEquiv, hk, rgswEncrypt_bodyPart]
      rw [hm, ha, Negacyclic.coeffs_add, Negacyclic.coeffs_mul]
      simp [castPoly]
    rw [hdiff]
    exact inZModBall_intCast (he₁ e₁ he1 ⟨k.val - ℓ κ, by omega⟩ i)

private theorem prob_uniform_inZModBall_le {q B_e : ℕ} [NeZero q] :
    ((PMF.uniformOfFintype (ZMod q)).map (inZModBall B_e q)) true ≤
      ((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, ZMod.card]
  have hfilt : (Finset.univ.filter fun a : ZMod q => true = inZModBall B_e q a) =
      (Finset.univ.filter fun z : ZMod q => inZModBall B_e q z = true) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq_comm
  have hsum : ∑ a : ZMod q, (if true = inZModBall B_e q a then ((q : ℝ≥0∞))⁻¹ else 0) =
      ((Finset.univ.filter fun z : ZMod q => inZModBall B_e q z = true).card : ℝ≥0∞) *
        ((q : ℝ≥0∞))⁻¹ := by
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, div_eq_mul_inv]
  gcongr
  exact_mod_cast card_filter_inZModBall_le B_e q

private theorem prob_uniform_inZModBall_rows_le {d q ℓ B_e : ℕ} [NeZero q]
    (s : Fin d → ZMod q) :
    ((PMF.uniformOfFintype
        (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q))).map
      fun p => decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
        inZModBall B_e q (p.2 k i - negacyclicMul (p.1 k 0) s i) = true)) true ≤
      (((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞)) ^ (2 * ℓ * d) := by
  let Mat := Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q)
  let Vec := Fin (2 * ℓ) → Fin d → ZMod q
  change ((PMF.uniformOfFintype (Mat × Vec)).map fun p =>
    decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
      inZModBall B_e q (p.2 k i - negacyclicMul (p.1 k 0) s i) = true)) true ≤ _
  rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_apply]
  have hfixed (A : Mat) :
      ((PMF.uniformOfFintype Vec).map fun v =>
        decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
          inZModBall B_e q (v k i - negacyclicMul (A k 0) s i) = true)) true ≤
      (((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞)) ^ (2 * ℓ * d) := by
    let shift : Vec ≃ Vec := Equiv.subRight (fun k i => negacyclicMul (A k 0) s i)
    have hshift :
        ((PMF.uniformOfFintype Vec).map fun v =>
          decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
            inZModBall B_e q (v k i - negacyclicMul (A k 0) s i) = true)) =
        (PMF.uniformOfFintype (Fin (2 * ℓ) × Fin d → ZMod q)).map fun w =>
          decide (∀ idx : Fin (2 * ℓ) × Fin d, inZModBall B_e q (w idx) = true) := by
      relabel_uniform (shift.trans (Equiv.curry (Fin (2 * ℓ)) (Fin d) (ZMod q)).symm) with v
      refine Bool.eq_iff_iff.mpr ?_
      simp only [decide_eq_true_eq, Equiv.trans_apply, shift, Equiv.subRight_apply, Prod.forall]
      rfl
    rw [hshift, prob_uniform_forall_eq (fun (_ : Fin (2 * ℓ) × Fin d) z => inZModBall B_e q z)]
    calc (∏ _idx : Fin (2 * ℓ) × Fin d,
          ((PMF.uniformOfFintype (ZMod q)).map (inZModBall B_e q)) true)
        ≤ ∏ _idx : Fin (2 * ℓ) × Fin d, (((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞)) :=
          Finset.prod_le_prod fun _ _ => prob_uniform_inZModBall_le
      _ = (((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞)) ^ (2 * ℓ * d) := by
          simp [Fintype.card_prod]
  have hmap_comp (A : Mat) :
      ((PMF.map (fun v => (A, v)) (PMF.uniformOfFintype Vec)).map fun p =>
        decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
          inZModBall B_e q (p.2 k i - negacyclicMul (p.1 k 0) s i) = true)) true =
      ((PMF.uniformOfFintype Vec).map fun v =>
        decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
          inZModBall B_e q (v k i - negacyclicMul (A k 0) s i) = true)) true := by
    rw [PMF.map_comp]
    rfl
  simp_rw [hmap_comp]
  calc (∑' A : Mat, PMF.uniformOfFintype Mat A *
        ((PMF.uniformOfFintype Vec).map fun v =>
          decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
            inZModBall B_e q (v k i - negacyclicMul (A k 0) s i) = true)) true)
      ≤ ∑' A : Mat, PMF.uniformOfFintype Mat A *
          (((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞)) ^ (2 * ℓ * d) :=
        tsum_le_tsum (fun A => mul_le_mul_of_nonneg_left (hfixed A) zero_le)
    _ = (((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞)) ^ (2 * ℓ * d) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- On `rgswUniformEnsemble`, `rgswSecretSearchDistinguisher` accepts with probability at most
`(q κ ^ d κ) * (((2 * B_e κ + 1) / q κ) ^ (2 * ℓ κ * d κ))`. -/
theorem succProbability_rgswSecretSearch_uniform_le (d q ℓ B_e : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) :
    Game.succProbability (distinguishingGame (rgswUniformEnsemble d q ℓ κ)
      (rgswSecretSearchDistinguisher ℓ d q B_e κ)) ≤
      (q κ : ℝ≥0) ^ d κ * (((2 * B_e κ + 1 : ℕ) : ℝ≥0) / (q κ : ℝ≥0)) ^ (2 * ℓ κ * d κ) := by
  have hle :
      (distinguishingGame (rgswUniformEnsemble d q ℓ κ)
        (rgswSecretSearchDistinguisher ℓ d q B_e κ)) true ≤
      ((q κ : ℝ≥0) ^ d κ : ℝ≥0∞) *
        ((((2 * B_e κ + 1 : ℕ) : ℝ≥0∞) / (q κ : ℝ≥0∞)) ^ (2 * ℓ κ * d κ)) := by
    rw [distinguishingGame_eq_bind, rgswUniformEnsemble, rgswUniform_encodeSample_map]
    simp only [pmf_norm, rgswSecretSearchDistinguisher, ProbComp.eval_pure, Function.comp_def]
    have hrw : ∀ p : Matrix (Fin (2 * ℓ κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)) ×
        (Fin (2 * ℓ κ) → Fin (d κ) → ZMod (q κ)),
        rgswSecretSearchWord (ℓ κ) (d κ) (q κ) (B_e κ)
          (encodeRGSW (pairToRGSWEquiv (d κ) (q κ) (ℓ κ) p)) =
          decide (∃ s : Fin (d κ) → ZMod (q κ), ∀ (k : Fin (2 * ℓ κ)) (i : Fin (d κ)),
            inZModBall (B_e κ) (q κ) (p.2 k i - negacyclicMul (p.1 k 0) s i) = true) := by
      intro p
      rcases p with ⟨A, v⟩
      simp only [encodeRGSW, Equiv.symm_apply_apply]
      exact rgswSecretSearchWord_encodeSample A v
    simp_rw [hrw]
    let pairLaw := PMF.uniformOfFintype
      (Matrix (Fin (2 * ℓ κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)) ×
        (Fin (2 * ℓ κ) → Fin (d κ) → ZMod (q κ)))
    have hunion := Cslib.Probability.PMF.map_true_le_sum pairLaw
      (Finset.univ : Finset (Fin (d κ) → ZMod (q κ)))
      (E := fun p => decide (∃ s : Fin (d κ) → ZMod (q κ),
        ∀ (k : Fin (2 * ℓ κ)) (i : Fin (d κ)),
          inZModBall (B_e κ) (q κ) (p.2 k i - negacyclicMul (p.1 k 0) s i) = true))
      (F := fun s p => decide (∀ (k : Fin (2 * ℓ κ)) (i : Fin (d κ)),
        inZModBall (B_e κ) (q κ) (p.2 k i - negacyclicMul (p.1 k 0) s i) = true))
      fun p _ hp => by
        obtain ⟨s, hs⟩ := of_decide_eq_true hp
        exact ⟨s, Finset.mem_univ s, decide_eq_true hs⟩
    calc (pairLaw.map fun p => decide (∃ s : Fin (d κ) → ZMod (q κ),
          ∀ (k : Fin (2 * ℓ κ)) (i : Fin (d κ)),
            inZModBall (B_e κ) (q κ) (p.2 k i - negacyclicMul (p.1 k 0) s i) = true)) true
        ≤ ∑ s : Fin (d κ) → ZMod (q κ),
            (pairLaw.map fun p => decide (∀ (k : Fin (2 * ℓ κ)) (i : Fin (d κ)),
              inZModBall (B_e κ) (q κ) (p.2 k i - negacyclicMul (p.1 k 0) s i) = true)) true :=
          hunion
      _ ≤ ∑ _s : Fin (d κ) → ZMod (q κ),
            (((2 * B_e κ + 1 : ℕ) : ℝ≥0∞) / (q κ : ℝ≥0∞)) ^ (2 * ℓ κ * d κ) :=
          Finset.sum_le_sum fun s _ => prob_uniform_inZModBall_rows_le s
      _ = ((q κ : ℝ≥0) ^ d κ : ℝ≥0∞) *
            ((((2 * B_e κ + 1 : ℕ) : ℝ≥0∞) / (q κ : ℝ≥0∞)) ^ (2 * ℓ κ * d κ)) := by
          simp [ZMod.card]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Simplified exponential-time secret-search advantage lower bound for `0 < ℓ κ`:
when `(2 * B_e κ + 1) ^ (2 * ℓ κ) < q κ ^ (2 * ℓ κ - 1)` and `0 < d κ`, the advantage of
`rgswSecretSearchDistinguisher` against `rgswUniformEnsemble` is at least
`1 - (((2 * B_e κ + 1) ^ (2 * ℓ κ)) / q κ ^ (2 * ℓ κ - 1)) ^ d κ > 0`. -/
theorem advantage_rgswSecretSearch_ge (d q b ℓ B_e : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (errInt₀ errInt₁ : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic ℤ (d κ)))
    {κ : ℕ} (hℓ : 0 < ℓ κ)
    (he₀ : ∀ e₀ ∈ (errInt₀ κ).support, ∀ j i, |(e₀ j).coeffs i| ≤ B_e κ)
    (he₁ : ∀ e₁ ∈ (errInt₁ κ).support, ∀ j i, |(e₁ j).coeffs i| ≤ B_e κ) :
    1 - (((2 * B_e κ + 1 : ℕ) : ℝ≥0) ^ (2 * ℓ κ) / (q κ : ℝ≥0) ^ (2 * ℓ κ - 1)) ^ d κ ≤
      Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret
            (fun k => (errInt₀ k).map fun e j => castPoly (e j))
            (fun k => (errInt₁ k).map fun e j => castPoly (e j))
            (fun _ => 0) κ)
          (rgswSecretSearchDistinguisher ℓ d q B_e κ))
        (distinguishingGame (rgswUniformEnsemble d q ℓ κ)
          (rgswSecretSearchDistinguisher ℓ d q B_e κ)) := by
  have h1 := succProbability_rgswSecretSearch_eq_one d q b ℓ B_e secret errInt₀ errInt₁ he₀ he₁
  have hu := succProbability_rgswSecretSearch_uniform_le d q ℓ B_e κ
  have hq0 : (q κ : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (q κ))
  have hrw : (q κ : ℝ≥0) ^ d κ * (((2 * B_e κ + 1 : ℕ) : ℝ≥0) / (q κ : ℝ≥0)) ^ (2 * ℓ κ * d κ) =
      (((2 * B_e κ + 1 : ℕ) : ℝ≥0) ^ (2 * ℓ κ) / (q κ : ℝ≥0) ^ (2 * ℓ κ - 1)) ^ d κ := by
    have hexp : 2 * ℓ κ * d κ = (2 * ℓ κ - 1) * d κ + d κ := by
      cases h2 : 2 * ℓ κ with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    have hqpow : (q κ : ℝ≥0) ^ (2 * ℓ κ * d κ) =
        (q κ : ℝ≥0) ^ ((2 * ℓ κ - 1) * d κ) * (q κ : ℝ≥0) ^ d κ := by
      rw [hexp, pow_add]
    have hne : (q κ : ℝ≥0) ^ d κ ≠ 0 := pow_ne_zero _ hq0
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, hqpow, mul_comm ((q κ : ℝ≥0) ^ d κ),
      ← div_div, div_mul_cancel₀ _ hne]
  rw [hrw] at hu
  rw [Game.succProbability_eq_one_iff] at h1
  rw [h1, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hu 1

/-- Any concrete adversary class `Within` admitting the exponential-time secret-search
distinguisher `rgswSecretSearchDistinguisher ℓ d q B_e` at `(κ, r)` fails
`Game.IndistinguishableWithin` against `rgswUniformEnsemble` whenever `0 < d κ`, `0 < ℓ κ`,
`(2 * B_e κ + 1) ^ (2 * ℓ κ) < q κ ^ (2 * ℓ κ - 1)`, and
`ε κ r < 1 - (((2 * B_e κ + 1) ^ (2 * ℓ κ)) / q κ ^ (2 * ℓ κ - 1)) ^ d κ`
(including `ε = 0` when the parameter condition holds). -/
theorem not_rgsw_secretSearch_indistinguishableWithin {Resource : Type*}
    (d q b ℓ B_e : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (errInt₀ errInt₁ : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic ℤ (d κ)))
    {Within : ℕ → Resource → Crypto.Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} (hℓ : 0 < ℓ κ)
    (he₀ : ∀ e₀ ∈ (errInt₀ κ).support, ∀ j i, |(e₀ j).coeffs i| ≤ B_e κ)
    (he₁ : ∀ e₁ ∈ (errInt₁ κ).support, ∀ j i, |(e₁ j).coeffs i| ≤ B_e κ)
    (hW : Within κ r (rgswSecretSearchDistinguisher ℓ d q B_e))
    (hε : ε κ r <
      1 - (((2 * B_e κ + 1 : ℕ) : ℝ≥0) ^ (2 * ℓ κ) / (q κ : ℝ≥0) ^ (2 * ℓ κ - 1)) ^ d κ) :
    ¬ Game.IndistinguishableWithin
      (fun D k => distinguishingGame
        (rgswEncodedEnsemble d q b ℓ secret
          (fun m => (errInt₀ m).map fun e j => castPoly (e j))
          (fun m => (errInt₁ m).map fun e j => castPoly (e j))
          (fun _ => 0) k) (D k))
      (fun D k => distinguishingGame (rgswUniformEnsemble d q ℓ k) (D k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r (rgswSecretSearchDistinguisher ℓ d q B_e) hW
    (hε.trans_le (advantage_rgswSecretSearch_ge d q b ℓ B_e secret errInt₀ errInt₁ hℓ he₀ he₁))

/-- Positivity of `1 - (((2 * B_e + 1) ^ (2 * ℓ)) / q ^ (2 * ℓ - 1)) ^ d` under `0 < d`,
`(2 * B_e + 1) ^ (2 * ℓ) < q ^ (2 * ℓ - 1)`, allowing instantiation with `ε = 0` in
`not_rgsw_secretSearch_indistinguishableWithin`. -/
theorem one_sub_secretSearch_ratio_pos {d q ℓ B_e : ℕ} [NeZero q] (hd : 0 < d)
    (hgap : (2 * B_e + 1) ^ (2 * ℓ) < q ^ (2 * ℓ - 1)) :
    (0 : ℝ≥0) < 1 - (((2 * B_e + 1 : ℕ) : ℝ≥0) ^ (2 * ℓ) / (q : ℝ≥0) ^ (2 * ℓ - 1)) ^ d := by
  have hden : (0 : ℝ≥0) < (q : ℝ≥0) ^ (2 * ℓ - 1) :=
    pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _
  have hnum : ((2 * B_e + 1 : ℕ) : ℝ≥0) ^ (2 * ℓ) < (q : ℝ≥0) ^ (2 * ℓ - 1) := by
    exact_mod_cast hgap
  have hbase : ((2 * B_e + 1 : ℕ) : ℝ≥0) ^ (2 * ℓ) / (q : ℝ≥0) ^ (2 * ℓ - 1) < 1 :=
    (div_lt_one hden).mpr hnum
  exact tsub_pos_of_lt (pow_lt_one₀ zero_le hbase hd.ne')

end Cslib.Crypto.RLWE
