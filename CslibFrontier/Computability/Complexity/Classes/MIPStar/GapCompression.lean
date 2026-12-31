/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIPStar.NormalForm
public import CslibFrontier.Computability.Complexity.Classes.MIPStar.RE
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting
import CslibFrontier.Computability.Complexity.Classes.MIPStar.ValueSemidecider
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Hardwire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.SMN
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.SMNBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ResourceBound
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Gap-preserving compression contract and `RE ⊆ MIP*` reduction

This module freezes the canonical value-form **gap-preserving compression** contract
`Cslib.Complexity.MIPStar.GapCompression` (the value-form soundness variant of
[Ji, Natarajan, Vidick, Wright and Yuen, §12, Theorem 12.1][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4), replacing item 2's entanglement lower
bound `Ent` with value-form soundness) over 9-level conditionally linear normal-form verifiers
(`Cslib.Complexity.MIPStar.NormalFormVerifier clLevels`), and proves the unconditional master
reduction showing that any inhabitant of `GapCompression` directly yields `RE ⊆ MIP*`, `MIP* = RE`,
halting reduction to `TwoProverGame.quantumValue`, and uncomputability of the entangled game value
([JNVWY2020, §1.2-§1.3 and §12.2, Theorem 12.6 & Corollary 12.9][JNVWY2020]).

The reduction implements Lin's value-form compressibility criterion in `Turing.MultiTapeTM`:
(1) consumes `exists_desc_semidecides_valStar_gt_half` at `n₀ = max C₀ 2` for a zero-gap `> 1/2`
value semidecider `uW`; (2) builds a self-referential `λ`-bounded `NormalFormVerifier clLevels`
family via `Universal.hardwire` and `Universal.computableInO_universal_polynomialBound`;
(3) applies exponential tower induction (`tower n₀ (k + 1) = 2 ^ tower n₀ k`) to rule out `uW`
halting before `d_A`, giving `val* = 1` on `a ∈ A` and `val* ≤ 1/2` on `a ∉ A`; and (4) compiles
the family via `familyToGameVerifier` into a polynomial-time `Cslib.Complexity.GameVerifier`.

## Main definitions

* `Cslib.Complexity.MIPStar.encCompressInput`: canonical encoding for compression inputs
  `((S_desc, D_desc), lam)`.
* `Cslib.Complexity.MIPStar.GapCompression`: the value-form gap-preserving compression contract on
  9-level normal-form verifiers (`clLevels = 9`).
* `Cslib.Complexity.MIPStar.GapCompression.baseIndex`,
  `Cslib.Complexity.MIPStar.GapCompression.baseGameOfDesc`: base-level game `n₀ = max C₀ 2`.

## Main results

* `Cslib.Complexity.isRE_subset_MIPStar_of_gapCompression`: any `GapCompression` implies
  `{A | IsRE A enc} ⊆ MIPStar enc` for every `(α, enc)`.
* `Cslib.Complexity.MIPStar_eq_isRE_of_gapCompression`: any `GapCompression` implies
  `MIPStar enc = {A | IsRE A enc}`.
* `Cslib.Complexity.halting_reduces_to_quantumValue_of_gapCompression`: uniform polynomial-time
  reduction from `haltingProblem` to `TwoProverGame.quantumValue` (`1` vs `≤ 1/2`).
* `Cslib.Complexity.quantumValue_uncomputable_of_gapCompression`: no computable decider separates
  entangled value `1` from `≤ 1/2` on polynomial-time `GameVerifier` games.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020], §1.2-§1.3, §5.3-§5.4, and §12 (Theorem 12.1, Theorem 12.6, and
  Corollary 12.9).
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013], §6.1.
* Architectural design of value-form `GapCompression` and Lin's compressibility criterion informed
  by Thomas Vidick, `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural/math reference only, no
  code copied).
* Direct `CslibFrontier` dependencies authored by Christian Reitwiessner
  (`MIPStar/RE`, `Complexity/PolyTime/Nat`) and Karn Seth (`Complexity/PolyTime/Nat/Binary`) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Cslib.Complexity.MIPStar

open Cslib.PCP Cslib.PCP.CL Cslib.BitString Filter Topology Turing.MultiTapeTM

/-! ## Canonical encoding and `GapCompression` contract -/

/-- Canonical encoding for compression inputs `((S_desc, D_desc), lam)`. -/
abbrev encCompressInput : (Universal.Desc × Universal.Desc) × ℕ ↪ List Bool :=
  encProd (encProd Universal.eDesc Universal.eDesc) encNat

/-- **Value-form Gap-Preserving Compression** (value-form soundness variant of
[JNVWY2020, §12, Theorem 12.1][JNVWY2020], replacing item 2's entanglement bound `Ent`) over
9-level conditionally linear normal-form verifiers (`clLevels = 9`).

Given any `λ`-bounded normal-form verifier `V`, `compress` produces in polynomial time a new
decider paired with the `V`-independent 9-level CL sampler `sampler lam` such that at every index
`n ≥ C₀`, the compressed game at `n` preserves perfect PCC completeness from `2 ^ n` and preserves
value-form soundness `val* ≤ 1/2` from `2 ^ n`, with dimension, runtime clocks, and answer length
bounded by `bound.eval (n + lam)` at degree `deg`. -/
structure GapCompression where
  /-- Threshold game index `C₀` above which compression guarantees hold. -/
  C₀ : ℕ
  /-- `V`-independent 9-level CL sampler family indexed by `lam`. -/
  sampler : ℕ → CLSampler clLevels
  /-- Polynomial-time computability of the sampler description from binary `lam`. -/
  samplerDesc_pt : ComputableInPolyTime (fun lam : ℕ => (sampler lam).desc) encNat Universal.eDesc
  /-- Polynomial-time decider compiler taking `((S_desc, D_desc), lam)` to the compressed
  decider. -/
  compress : (Universal.Desc × Universal.Desc) × ℕ → Universal.Desc
  /-- Polynomial-time certificate for `compress`. -/
  compress_pt : ComputableInPolyTime compress encCompressInput Universal.eDesc
  /-- Semantic compressed normal-form verifier `output V lam`. -/
  output : NormalFormVerifier clLevels → ℕ → NormalFormVerifier clLevels
  /-- The compressed verifier always uses `sampler lam`. -/
  output_sampler : ∀ V lam, (output V lam).sampler = sampler lam
  /-- The compressed verifier's decider is `compress ((V.sampler.desc, V.decider), lam)`. -/
  output_decider : ∀ V lam, (output V lam).decider = compress ((V.sampler.desc, V.decider), lam)
  /-- Polynomial clock, dimension, and answer-length bound `bound.eval (n + lam)`. -/
  bound : Polynomial ℕ
  /-- Auxiliary-input degree of `sampler` and compressed deciders. -/
  deg : ℕ
  /-- Dimension of `sampler lam` at index `n` is bounded by `bound.eval (n + lam)`. -/
  sampler_dim : ∀ lam n, (sampler lam).dim n ≤ bound.eval (n + lam)
  /-- `sampler lam` runs within degree-tracked clock `(bound.eval (n + lam), deg)`. -/
  sampler_time : ∀ lam n, (sampler lam).TimeBoundAt n (bound.eval (n + lam)) deg
  /-- For `λ`-bounded `V` and `n ≥ C₀`, the compressed decider runs within
  `(bound.eval (n + lam), deg)`. -/
  decider_time : ∀ (V : NormalFormVerifier clLevels) (lam n : ℕ),
    V.IsLambdaBounded lam → C₀ ≤ n →
    (output V lam).DeciderTimeBoundAt n (bound.eval (n + lam)) deg
  /-- For `λ`-bounded `V` and `n ≥ C₀`, the compressed decider rejects answers longer than
  `bound.eval (n + lam)`. -/
  output_rejects_long : ∀ (V : NormalFormVerifier clLevels) (lam n : ℕ),
    V.IsLambdaBounded lam → C₀ ≤ n →
    (output V lam).RejectsLong n (bound.eval (n + lam))
  /-- **Completeness:** perfect PCC strategies at index `2 ^ n` compress to index `n`. -/
  completeness : ∀ (V : NormalFormVerifier clLevels) (lam n : ℕ),
    V.IsLambdaBounded lam → C₀ ≤ n →
    V.HasPerfectPCC (2 ^ n) ((2 ^ n) ^ lam) →
    (output V lam).HasPerfectPCC n (bound.eval (n + lam))
  /-- **Soundness (value form):** entangled value `≤ 1/2` at index `2 ^ n` compresses to `n`. -/
  soundness : ∀ (V : NormalFormVerifier clLevels) (lam n : ℕ),
    V.IsLambdaBounded lam → C₀ ≤ n →
    V.valStar (2 ^ n) ((2 ^ n) ^ lam) ≤ 1 / 2 →
    (output V lam).valStar n (bound.eval (n + lam)) ≤ 1 / 2

namespace GapCompression

/-- Base tower index `n₀ = max GC.C₀ 2 ≥ 2`. -/
@[expose] def baseIndex (GC : GapCompression) : ℕ := max GC.C₀ 2

/-- Base-level game at `n₀ = GC.baseIndex` for an arbitrary decider description `d` and parameter
`lam`, with answer bound `GC.bound.eval (n₀ + lam)`. -/
@[expose] noncomputable def baseGameOfDesc (GC : GapCompression) (d : Universal.Desc) (lam : ℕ) :
    TwoProverGame (List Bool) (List Bool)
      (BoundedAns (GC.bound.eval (GC.baseIndex + lam)))
      (BoundedAns (GC.bound.eval (GC.baseIndex + lam))) :=
  clGameOfDesc GC.sampler GC.baseIndex (fun lam' => GC.bound.eval (GC.baseIndex + lam')) d lam

/-- When `V.sampler = GC.sampler lam`, `GC.baseGameOfDesc V.decider lam` equals `V.game` at
`GC.baseIndex` with answer bound `GC.bound.eval (GC.baseIndex + lam)`. -/
theorem baseGameOfDesc_eq_game (GC : GapCompression) {V : NormalFormVerifier clLevels} {lam : ℕ}
    (hS : V.sampler = GC.sampler lam) :
    GC.baseGameOfDesc V.decider lam =
      V.game GC.baseIndex (GC.bound.eval (GC.baseIndex + lam)) := by
  unfold baseGameOfDesc clGameOfDesc NormalFormVerifier.game NormalFormVerifier.Accepts
  rw [hS]

/-! ## Binary polynomial evaluation and growth bounds -/

private theorem computableInPolyTime_polyEval_bin (p : Polynomial ℕ) :
    ComputableInPolyTime p.eval encNat encNat := by
  have hpow (k : ℕ) : ComputableInPolyTime (fun x : ℕ => x ^ k) encNat encNat := by
    induction k with
    | zero => exact ComputableInPolyTime.const 1
    | succ k ih =>
      have heq : (fun x : ℕ => x ^ (k + 1)) = fun x => x ^ k * x := funext fun x => pow_succ x k
      rw [heq]
      polytime
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, Function.comp_def] using
      ComputableInPolyTime.binary_add.comp (hp.prod hq)
  | monomial d c =>
    simpa only [Polynomial.eval_monomial, Function.comp_def] using
      ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const c).prod (hpow d))

private theorem poly_eval_le_const_mul_pow (p : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ x : ℕ, p.eval x ≤ C * (x + 1) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Cp, dp, hpe⟩ := hp
    obtain ⟨Cq, dq, hqe⟩ := hq
    refine ⟨Cp + Cq, max dp dq, fun x => by
      rw [Polynomial.eval_add, Nat.add_mul]
      exact Nat.add_le_add ((hpe x).trans (Nat.mul_le_mul_left Cp
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))) ((hqe x).trans
          (Nat.mul_le_mul_left Cq (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))⟩
  | monomial d c =>
    exact ⟨c, d, fun x => by
      rw [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_succ x) d)⟩

private theorem exists_mul_pow_le_two_pow (c d : ℕ) :
    ∃ N₀ : ℕ, ∀ k, N₀ ≤ k → c * (k + 2) ^ d ≤ 2 ^ k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (inv_pos.mpr
    (by positivity : (0 : ℝ) < 4 * (c + 1))))).exists_forall_of_atTop
  refine ⟨N, fun k hk => ?_⟩
  have hlt := hN (k + 2) (by omega)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 2))] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 4 * (c + 1))
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    show (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k by ring] at hmul
  push_cast at hmul
  exact_mod_cast (show (c : ℝ) * ((k : ℝ) + 2) ^ d ≤ (2 : ℝ) ^ k by
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2) d])

private theorem exists_poly_size_le_self (c d : ℕ) :
    ∃ L₀ : ℕ, ∀ lam, L₀ ≤ lam → c * (lam.size + 1) ^ d ≤ lam := by
  obtain ⟨N₀, hN₀⟩ := exists_mul_pow_le_two_pow c d
  refine ⟨2 ^ (N₀ + 1), fun lam hlam => ?_⟩
  have hsz : N₀ + 1 < lam.size := Nat.lt_size.mpr (by simpa using hlam)
  have hk := hN₀ (lam.size - 1) (by omega)
  rw [show lam.size - 1 + 2 = lam.size + 1 by omega] at hk
  exact hk.trans (Nat.lt_size.mp (by omega))

private theorem exists_poly_le_pow_of_two_le (c K : ℕ) :
    ∃ L₀ : ℕ, ∀ lam, L₀ ≤ lam → ∀ n, 2 ≤ n → c * (2 * lam + n + 2) ^ K ≤ n ^ lam := by
  obtain ⟨N₀, hN₀⟩ := exists_mul_pow_le_two_pow (c * 2 ^ K) K
  refine ⟨max (N₀ + K) (2 * K + 2), fun lam hlam n hn => ?_⟩
  have h1 : c * (2 * lam + n + 2) ^ K ≤ (c * (lam + 2) ^ K) * n ^ K := by
    have hlin : 2 * lam + n + 2 ≤ n * (lam + 2) := by nlinarith
    exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlin K)).trans_eq (by
      rw [Nat.mul_pow]
      ring)
  have h2 : c * (lam + 2) ^ K ≤ 2 ^ (lam - K) :=
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega : lam + 2 ≤ 2 * (lam - K + 2)) K)).trans
      ((by rw [Nat.mul_pow, Nat.mul_assoc] :
          c * (2 * (lam - K + 2)) ^ K = c * 2 ^ K * (lam - K + 2) ^ K).trans_le
        (hN₀ (lam - K) (by omega)))
  exact h1.trans ((Nat.mul_le_mul_right _ (h2.trans (Nat.pow_le_pow_left hn _))).trans_eq
    (by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]))

private theorem exists_desc_semidecides_baseGame (GC : GapCompression) :
    ∃ uW : Universal.Desc,
      ∀ (d : Universal.Desc) (lam : ℕ),
        (1 / 2 : ℝ) < (GC.baseGameOfDesc d lam).quantumValue ↔
          ∃ t : ℕ, (Universal.runWord uW (encSemidecInput (d, lam)) t).isSome = true :=
  exists_desc_semidecides_valStar_gt_half (by decide : 1 ≤ clLevels) GC.sampler GC.samplerDesc_pt
    GC.baseIndex (fun lam => GC.bound.eval (GC.baseIndex + lam))
    ((computableInPolyTime_polyEval_bin GC.bound).comp (by polytime))

/-! ## Exact-clock Kleene fixed point and self-referential normal-form verifier -/

private theorem runWord_hardwire_add (d : Universal.Desc) (p x : List Bool) (t : ℕ) :
    Universal.runWord (Universal.hardwire d p) x (2 * (p.length + x.length) + 4 + t) =
      Universal.runWord d (p ++ x) t := by
  unfold Universal.runWord Universal.universal Universal.simulate
  dsimp only
  rw [Universal.Hardwire.iterate_hardwire]
  simp [Universal.Redirect.redirectCfg]

private theorem tri_bound_add {M X a b C₁ C₂ K₁ K₂ D₁ D₂ : ℕ} (hM : 1 ≤ M) (hX : 1 ≤ X)
    (ha : a ≤ C₁ * M ^ K₁ * X ^ D₁) (hb : b ≤ C₂ * M ^ K₂ * X ^ D₂) :
    a + b ≤ (C₁ + C₂) * M ^ max K₁ K₂ * X ^ max D₁ D₂ := by
  have h1 := ha.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C₁
    (Nat.pow_le_pow_right hM (le_max_left K₁ K₂))) (Nat.pow_le_pow_right hX (le_max_left D₁ D₂)))
  have h2 := hb.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C₂
    (Nat.pow_le_pow_right hM (le_max_right K₁ K₂))) (Nat.pow_le_pow_right hX (le_max_right D₁ D₂)))
  nlinarith

private theorem tri_bound_pow {M X a C K D e : ℕ} (ha : a ≤ C * M ^ K * X ^ D) :
    a ^ e ≤ C ^ e * M ^ (K * e) * X ^ (D * e) := by
  calc a ^ e ≤ (C * M ^ K * X ^ D) ^ e := Nat.pow_le_pow_left ha e
    _ = C ^ e * (M ^ K) ^ e * (X ^ D) ^ e := by rw [Nat.mul_pow, Nat.mul_pow]
    _ = C ^ e * M ^ (K * e) * X ^ (D * e) := by rw [← Nat.pow_mul, ← Nat.pow_mul]

/-- Generic dynamic universal-simulation cost bound for tri-factored bounds `C * M^K * X^deg`. -/
private theorem computableInO_runWord_dynamic {α : Type} {enc : α ↪ List Bool}
    {dFn : α → Universal.Desc} {wFn : α → List Bool} {tFn M X : α → ℕ} {Ct Kt dt : ℕ}
    (hM : ∀ u, 1 ≤ M u) (hX : ∀ u, 1 ≤ X u)
    (hlen : ∀ u, (enc u).length + 1 ≤ 4 * M u * X u)
    (hd : ComputableInPolyTime dFn enc Universal.eDesc)
    (hw : ComputableInPolyTime wFn enc encBits)
    (ht : ComputableInPolyTime tFn enc encNat)
    (ht_le : ∀ u, tFn u ≤ Ct * (M u) ^ Kt * (X u) ^ dt) :
    ∃ C K deg,
      ComputableInOWithOutput (fun u => Universal.runWord (dFn u) (wFn u) (tFn u))
        enc (encSilentOption encBits)
        (fun u => C * (M u) ^ K * (X u) ^ deg)
        (fun u => C * (M u) ^ K * (X u) ^ deg) := by
  let simIn : α → Universal.Desc × List ℕ × ℕ := fun u => (dFn u, (wFn u).map Universal.eBit, tFn u)
  have hsimIn : ComputableInPolyTime simIn enc Universal.eIn := by
    have _ := Universal.computableInPolyTime_map_eBit.comp hw
    polytime [simIn]
  have hdec : ComputableInPolyTime
      (fun r : List ℕ × Bool => if r.2 then some (r.1.map (· != 0)) else none)
      Universal.eOut (encSilentOption encBits) := by polytime
  obtain ⟨d_in, e_in, hdeg_in⟩ := hsimIn.exists_degree
  obtain ⟨d_dec, _, hdeg_dec⟩ := hdec.exists_degree
  obtain ⟨c_in, hc_in⟩ := hdeg_in.2
  obtain ⟨c_out, hc_out⟩ := Universal.computableInO_universal_polynomialBound.length_le
  have hcomp := hdeg_dec.inO.comp
    (Universal.computableInO_universal_polynomialBound.comp hdeg_in.inO)
  let C₀ := 4 ^ d_in + (c_in * 4 ^ e_in + 1) ^ 4 * (Ct + 1) ^ 2
  let K₀ := max d_in (4 * e_in + 2 * Kt)
  let D₀ := max d_in (4 * e_in + 2 * dt)
  have hsq (u : α) : ((Universal.eIn (simIn u)).length + 1) ^ 2 * (tFn u + 1) ≤
      ((Universal.eIn (simIn u)).length + 1) ^ 4 * (tFn u + 1) ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
      (Nat.le_self_pow (by decide) _)
  refine ⟨C₀ + (c_out * (C₀ + 1) + 1) ^ d_dec, max K₀ (K₀ * d_dec), max D₀ (D₀ * d_dec), ?_⟩
  have hstep (u : α) :
      ((enc u).length + 1) ^ d_in +
        ((Universal.eIn (simIn u)).length + 1) ^ 4 * (tFn u + 1) ^ 2 +
        ((Universal.eOut (Universal.universal (simIn u))).length + 1) ^ d_dec ≤
        (C₀ + (c_out * (C₀ + 1) + 1) ^ d_dec) * (M u) ^ max K₀ (K₀ * d_dec) *
          (X u) ^ max D₀ (D₀ * d_dec) := by
    have hpow (k : ℕ) : ((enc u).length + 1) ^ k ≤ 4 ^ k * (M u) ^ k * (X u) ^ k := by
      simpa only [one_mul] using tri_bound_pow (e := k) (K := 1) (D := 1)
        (by simpa only [pow_one] using hlen u)
    have hIn : (Universal.eIn (simIn u)).length + 1 ≤
        (c_in * 4 ^ e_in + 1) * (M u) ^ e_in * (X u) ^ e_in := by
      have := (hc_in u).trans (Nat.mul_le_mul_left c_in (hpow e_in))
      nlinarith [Nat.one_le_pow e_in (M u) (hM u), Nat.one_le_pow e_in (X u) (hX u)]
    have htk : tFn u + 1 ≤ (Ct + 1) * (M u) ^ Kt * (X u) ^ dt := by
      nlinarith [ht_le u, Nat.one_le_pow Kt (M u) (hM u), Nat.one_le_pow dt (X u) (hX u)]
    have hmid : ((Universal.eIn (simIn u)).length + 1) ^ 4 * (tFn u + 1) ^ 2 ≤
        (c_in * 4 ^ e_in + 1) ^ 4 * (Ct + 1) ^ 2 * (M u) ^ (4 * e_in + 2 * Kt) *
          (X u) ^ (4 * e_in + 2 * dt) :=
      (Nat.mul_le_mul (tri_bound_pow (e := 4) hIn) (tri_bound_pow (e := 2) htk)).trans_eq (by
        rw [Nat.pow_add, Nat.pow_add]
        ring)
    have hbase := tri_bound_add (hM u) (hX u) (hpow d_in) hmid
    have hout1 : (Universal.eOut (Universal.universal (simIn u))).length + 1 ≤
        (c_out * (C₀ + 1) + 1) * (M u) ^ K₀ * (X u) ^ D₀ := by
      set P := (M u) ^ K₀ * (X u) ^ D₀
      have hP1 : 1 ≤ P := Nat.mul_pos (Nat.one_le_pow _ _ (hM u)) (Nat.one_le_pow _ _ (hX u))
      have h2a : (Universal.eOut (Universal.universal (simIn u))).length ≤
          c_out * (C₀ * P + 1) := by
        simpa only [mul_assoc, C₀, K₀, D₀, P] using (hc_out (simIn u)).trans
          (Nat.mul_le_mul_left c_out
            (Nat.add_le_add_right ((hsq u).trans ((Nat.le_add_left _ _).trans hbase)) 1))
      have h2 : _ ≤ c_out * ((C₀ + 1) * P) := h2a.trans (Nat.mul_le_mul_left c_out (by nlinarith))
      rw [mul_assoc]
      change _ ≤ (c_out * (C₀ + 1) + 1) * P
      nlinarith [h2, hP1]
    exact tri_bound_add (hM u) (hX u) hbase (tri_bound_pow (e := d_dec) hout1)
  exact (hcomp.mono 2 (fun u => (hstep u).trans (by omega)) fun u =>
    (Nat.add_le_add_right (Nat.add_le_add_left (hsq u) _) _).trans
      ((hstep u).trans (by omega))).of_enc_eq fun _ => rfl

private abbrev DiagInput := Universal.Desc × ((List Bool × ℕ) × (ℕ × List Bool))

private abbrev encDiagInput : DiagInput ↪ List Bool :=
  encProd Universal.eDesc (encProd (encProd encBits encNat) encIndexedBits)

private def diagPrefix (tCode : Universal.Desc) (encA : List Bool) (lam : ℕ) : List Bool :=
  delimit (Universal.eDesc tCode) ++ delimit (encProd encBits encNat (encA, lam))

private theorem diagPrefix_append_eq (tCode : Universal.Desc) (encA : List Bool)
    (lam n : ℕ) (w : List Bool) :
    diagPrefix tCode encA lam ++ encIndexedBits (n, w) =
      encDiagInput (tCode, ((encA, lam), (n, w))) := by
  simp [diagPrefix, encDiagInput, encProd, List.append_assoc]

private def diagSelfDesc (tCode : Universal.Desc) (encA : List Bool) (lam : ℕ) :
    Universal.Desc :=
  Universal.hardwire tCode (diagPrefix tCode encA lam)

private def diagTemplate (GC : GapCompression) (dA uW : Universal.Desc) (u : DiagInput) :
    List Bool :=
  let tCode := u.1
  let encA := u.2.1.1
  let lam := u.2.1.2
  let n := u.2.2.1
  let w := u.2.2.2
  let dSelf := diagSelfDesc tCode encA lam
  let dS := (GC.sampler lam).desc
  let dCompr := GC.compress ((dS, dSelf), lam)
  let r1 := Universal.runWord dA encA n
  let r2 := Universal.runWord uW (encSemidecInput (dSelf, lam)) n
  let r3 := Universal.runWord dS (encIndexedCLQuery (n, .dimension))
    (GC.bound.eval (n + lam) * ((encCLQuery .dimension).length + 1) ^ GC.deg)
  let r4 := Universal.runWord dCompr (encIndexedBits (n, w))
    (GC.bound.eval (n + lam) * (w.length + 1) ^ GC.deg)
  let payload := decDeciderPayload.decode w
  let lenOk := encNat payload.1.1.length == r3.getD [] && encNat payload.1.2.length == r3.getD []
  if !lenOk then [false]
  else if r1.isSome then [true]
  else if r2.isSome then [false]
  else r4.getD []

private theorem computableInO_tri_comp_polyTime {α β γ : Type}
    {encIn : α ↪ List Bool} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {f : α → β} {g : α × β → γ} {M X : α → ℕ} {Cf Kf Df : ℕ}
    (hM : ∀ u, 1 ≤ M u) (hX : ∀ u, 1 ≤ X u)
    (hlen : ∀ u, (encIn u).length + 1 ≤ 4 * M u * X u)
    (hf : ComputableInOWithOutput f encIn encMid
      (fun u => Cf * (M u) ^ Kf * (X u) ^ Df) (fun u => Cf * (M u) ^ Kf * (X u) ^ Df))
    (hg : ComputableInPolyTime g (encProd encIn encMid) encOut) :
    ∃ C K D,
      ComputableInOWithOutput (fun u => g (u, f u)) encIn encOut
        (fun u => C * (M u) ^ K * (X u) ^ D) (fun u => C * (M u) ^ K * (X u) ^ D) := by
  obtain ⟨dg, _, hdg⟩ := hg.exists_degree
  obtain ⟨cf, hcf⟩ := hf.length_le
  have hcomp := hdg.inO.comp ((ComputableInOWithOutput.id' (encMid := encIn)).prod hf)
  let K₀ := max 1 Kf
  let D₀ := max 1 Df
  let C₀ := 4 + Cf
  let C₁ := 8 + cf * (Cf + 1) + 2
  refine ⟨C₀ + C₁ ^ dg, max K₀ (K₀ * dg), max D₀ (D₀ * dg), ?_⟩
  have hstep (u : α) :
      ((encIn u).length + Cf * (M u) ^ Kf * (X u) ^ Df) +
        ((encProd encIn encMid (u, f u)).length + 1) ^ dg ≤
        (C₀ + C₁ ^ dg) * (M u) ^ max K₀ (K₀ * dg) * (X u) ^ max D₀ (D₀ * dg) := by
    have hlen1 : (encIn u).length ≤ 4 * (M u) ^ 1 * (X u) ^ 1 := by
      have := hlen u
      simp only [pow_one]
      omega
    have hAB := tri_bound_add (hM u) (hX u) hlen1 (le_refl (Cf * (M u) ^ Kf * (X u) ^ Df))
    have hprod : (encProd encIn encMid (u, f u)).length + 1 ≤ C₁ * (M u) ^ K₀ * (X u) ^ D₀ := by
      set P := (M u) ^ K₀ * (X u) ^ D₀
      have hP1 : 1 ≤ P := Nat.mul_pos (Nat.one_le_pow _ _ (hM u)) (Nat.one_le_pow _ _ (hX u))
      have hmid_le : (encMid (f u)).length ≤ cf * (Cf + 1) * P := by
        have hpow1 : (M u) ^ Kf * (X u) ^ Df ≤ P :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (hM u) (le_max_right 1 Kf))
            (Nat.pow_le_pow_right (hX u) (le_max_right 1 Df))
        have hstep1 : Cf * (M u) ^ Kf * (X u) ^ Df + 1 ≤ (Cf + 1) * P := by
          rw [mul_assoc]
          nlinarith [hpow1, hP1]
        simpa only [mul_assoc] using (hcf u).trans (Nat.mul_le_mul_left cf hstep1)
      have hin_le : (encIn u).length ≤ 4 * P := by
        have hmx : M u * X u ≤ P := by
          simpa only [pow_one] using Nat.mul_le_mul (Nat.pow_le_pow_right (hM u) (le_max_left 1 Kf))
            (Nat.pow_le_pow_right (hX u) (le_max_left 1 Df))
        nlinarith [hlen u, hmx]
      rw [length_encProd, mul_assoc]
      change 2 * (encIn u).length + 1 + (encMid (f u)).length + 1 ≤ C₁ * P
      dsimp only [C₁]
      nlinarith [hmid_le, hin_le, hP1]
    exact tri_bound_add (hM u) (hX u) hAB (tri_bound_pow (e := dg) hprod)
  exact hcomp.mono_le hstep hstep

private abbrev DiagCallsOut :=
  (Option (List Bool) × Option (List Bool)) × (Option (List Bool) × Option (List Bool))

private abbrev encDiagCallsOut : DiagCallsOut ↪ List Bool :=
  encProd (encProd (encSilentOption encBits) (encSilentOption encBits))
    (encProd (encSilentOption encBits) (encSilentOption encBits))

private def diagPost (q : DiagInput × DiagCallsOut) : List Bool :=
  let payload := decDeciderPayload.decode q.1.2.2.2
  let lenOk := encNat payload.1.1.length == q.2.2.1.getD [] &&
    encNat payload.1.2.length == q.2.2.1.getD []
  if !lenOk then [false]
  else if q.2.1.1.isSome then [true]
  else if q.2.1.2.isSome then [false]
  else q.2.2.2.getD []

private theorem computableInPolyTime_diagPost :
    ComputableInPolyTime diagPost (encProd encDiagInput encDiagCallsOut) encBits := by
  have _ : ComputableInPolyTime
      (fun q : DiagInput × DiagCallsOut => encNat (decDeciderPayload.decode q.1.2.2.2).1.1.length)
      (encProd encDiagInput encDiagCallsOut) encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  have _ : ComputableInPolyTime
      (fun q : DiagInput × DiagCallsOut => encNat (decDeciderPayload.decode q.1.2.2.2).1.2.length)
      (encProd encDiagInput encDiagCallsOut) encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  polytime [diagPost]

private theorem diagInput_len_le (u : DiagInput) :
    (encDiagInput u).length + 1 ≤
      4 * (Universal.descLen u.1 + u.2.1.1.length + u.2.1.2 + u.2.2.1 + 2) *
        (u.2.2.2.length + 1) := by
  have h1 : (encNat u.2.1.2).length ≤ u.2.1.2 := by
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_self u.2.1.2
  have h2 : (encNat u.2.2.1).length ≤ u.2.2.1 := by
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_self u.2.2.1
  have hlenEq : (encDiagInput u).length =
      2 * Universal.descLen u.1 + 1 +
        (2 * (2 * u.2.1.1.length + 1 + (encNat u.2.1.2).length) + 1 +
          (2 * (encNat u.2.2.1).length + 1 + u.2.2.2.length)) := by
    simp [encDiagInput, encIndexedBits, Universal.descLen]
  nlinarith

private theorem tri_prod_mono {α β₁ β₂ : Type}
    {encIn : α ↪ List Bool} {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool}
    {f₁ : α → β₁} {f₂ : α → β₂} {M X : α → ℕ} {C₁ K₁ D₁ C₂ K₂ D₂ : ℕ}
    (hM : ∀ u, 1 ≤ M u) (hX : ∀ u, 1 ≤ X u)
    (h₁ : ComputableInOWithOutput f₁ encIn enc₁
      (fun u => C₁ * (M u) ^ K₁ * (X u) ^ D₁) (fun u => C₁ * (M u) ^ K₁ * (X u) ^ D₁))
    (h₂ : ComputableInOWithOutput f₂ encIn enc₂
      (fun u => C₂ * (M u) ^ K₂ * (X u) ^ D₂) (fun u => C₂ * (M u) ^ K₂ * (X u) ^ D₂)) :
    ComputableInOWithOutput (fun u => (f₁ u, f₂ u)) encIn (encProd enc₁ enc₂)
      (fun u => (C₁ + C₂) * (M u) ^ max K₁ K₂ * (X u) ^ max D₁ D₂)
      (fun u => (C₁ + C₂) * (M u) ^ max K₁ K₂ * (X u) ^ max D₁ D₂) :=
  (h₁.prod h₂).mono_le (fun u => tri_bound_add (hM u) (hX u) le_rfl le_rfl)
    (fun u => tri_bound_add (hM u) (hX u) le_rfl le_rfl)

private theorem exists_desc_of_tri {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    {M X : α → ℕ} {C K D : ℕ} (hM : ∀ u, 1 ≤ M u) (hX : ∀ u, 1 ≤ X u)
    (hf : ComputableInOWithOutput f enc encBits
      (fun u => C * (M u) ^ K * (X u) ^ D) (fun u => C * (M u) ^ K * (X u) ^ D)) :
    ∃ (d : Universal.Desc) (C' : ℕ),
      ∀ u, Universal.runWord d (enc u) (C' * (M u) ^ K * (X u) ^ D) = some (f u) := by
  obtain ⟨c, hts, -⟩ := hf
  obtain ⟨_, State, _, tm, htm⟩ := hts
  have _ := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨Universal.desc eS Universal.eBit tm, c * (C + 1), fun u => ?_⟩
  obtain ⟨p, hp_head, hp_halt, hp_out, hp_len, -⟩ :=
    (tm.computesInTimeAndSpace_iff_exists_runPath).mp (htm u)
  have hlast : p.last = tm.runFrom (tm.initCfg (enc u)) p.length :=
    (tm.runPath_last_eq_runFrom p).trans (congrArg (fun cfg => tm.runFrom cfg p.length) hp_head)
  rw [hlast] at hp_halt hp_out
  have h1 : 1 ≤ (M u) ^ K * (X u) ^ D :=
    Nat.mul_pos (Nat.one_le_pow _ _ (hM u)) (Nat.one_le_pow _ _ (hX u))
  simpa only [hp_out, encBits_apply] using Universal.runWord_desc_of_halted eS tm hp_halt
    (by nlinarith [hp_len])

private theorem exists_diagTemplate_desc (GC : GapCompression) (dA uW : Universal.Desc) :
    ∃ (tSelf : Universal.Desc) (C K deg : ℕ),
      ∀ (tCode : Universal.Desc) (encA : List Bool) (lam n : ℕ) (w : List Bool),
        Universal.runWord tSelf (encDiagInput (tCode, ((encA, lam), (n, w))))
          (C * (Universal.descLen tCode + encA.length + lam + n + 2) ^ K * (w.length + 1) ^ deg) =
          some (diagTemplate GC dA uW (tCode, ((encA, lam), (n, w)))) := by
  let M (u : DiagInput) : ℕ := Universal.descLen u.1 + u.2.1.1.length + u.2.1.2 + u.2.2.1 + 2
  let X (u : DiagInput) : ℕ := u.2.2.2.length + 1
  have hM (u : DiagInput) : 1 ≤ M u := Nat.le_add_left 1 _
  have hX (u : DiagInput) : 1 ≤ X u := Nat.succ_pos _
  have hleM (u : DiagInput) : u.2.2.1 ≤ 1 * (M u) ^ 1 * (X u) ^ 0 := by
    simp only [M, one_mul, pow_one, pow_zero, mul_one]
    omega
  have hdSelf : ComputableInPolyTime (fun u : DiagInput => diagSelfDesc u.1 u.2.1.1 u.2.1.2)
      encDiagInput Universal.eDesc := by
    have _ : ComputableInPolyTime (fun u : DiagInput => Universal.eDesc u.1)
        encDiagInput encBits := ComputableInPolyTime.encoding_comp (by polytime)
    have _ : ComputableInPolyTime (fun u : DiagInput => encProd encBits encNat (u.2.1.1, u.2.1.2))
        encDiagInput encBits := ComputableInPolyTime.encoding_comp (by polytime)
    exact Universal.computableInPolyTime_hardwire_comp (by polytime) (by polytime [diagPrefix])
  have hdS : ComputableInPolyTime (fun u : DiagInput => (GC.sampler u.2.1.2).desc)
      encDiagInput Universal.eDesc := GC.samplerDesc_pt.comp (by polytime)
  have hdCompr : ComputableInPolyTime (fun u : DiagInput =>
      GC.compress (((GC.sampler u.2.1.2).desc, diagSelfDesc u.1 u.2.1.1 u.2.1.2), u.2.1.2))
      encDiagInput Universal.eDesc := GC.compress_pt.comp (by polytime)
  have _ : ComputableInPolyTime (fun u : DiagInput => GC.bound.eval (u.2.2.1 + u.2.1.2))
      encDiagInput encNat := (computableInPolyTime_polyEval_bin GC.bound).comp (by polytime)
  obtain ⟨CB, dB, hCB⟩ := poly_eval_le_const_mul_pow GC.bound
  have hBound_le (u : DiagInput) : GC.bound.eval (u.2.2.1 + u.2.1.2) ≤ CB * (M u) ^ dB := by
    refine (hCB _).trans (Nat.mul_le_mul_left CB (Nat.pow_le_pow_left ?_ dB))
    dsimp only [M]
    omega
  obtain ⟨_, _, _, hr1⟩ := computableInO_runWord_dynamic hM hX diagInput_len_le
    (ComputableInPolyTime.const dA) (wFn := fun u : DiagInput => u.2.1.1) (by polytime)
    (tFn := fun u : DiagInput => u.2.2.1) (by polytime) (Ct := 1) (Kt := 1) (dt := 0) hleM
  obtain ⟨_, _, _, hr2⟩ := computableInO_runWord_dynamic hM hX diagInput_len_le
    (ComputableInPolyTime.const uW)
    (wFn := fun u : DiagInput => encSemidecInput (diagSelfDesc u.1 u.2.1.1 u.2.1.2, u.2.1.2))
    (ComputableInPolyTime.encoding_comp (hdSelf.prod (by polytime)))
    (tFn := fun u : DiagInput => u.2.2.1) (by polytime) (Ct := 1) (Kt := 1) (dt := 0) hleM
  obtain ⟨_, _, _, hr3⟩ := computableInO_runWord_dynamic hM hX diagInput_len_le hdS
    (wFn := fun u : DiagInput => encIndexedCLQuery (u.2.2.1, .dimension))
    (ComputableInPolyTime.encoding_comp (by polytime))
    (tFn := fun u : DiagInput =>
      GC.bound.eval (u.2.2.1 + u.2.1.2) * ((encCLQuery .dimension).length + 1) ^ GC.deg)
    (by polytime) (Ct := CB * ((encCLQuery .dimension).length + 1) ^ GC.deg) (Kt := dB) (dt := 0)
    (fun u => by simpa only [pow_zero, mul_one, Nat.mul_right_comm] using
      Nat.mul_le_mul_right _ (hBound_le u))
  have hclk4_pt : ComputableInPolyTime (fun u : DiagInput =>
      GC.bound.eval (u.2.2.1 + u.2.1.2) * (u.2.2.2.length + 1) ^ GC.deg) encDiagInput encNat := by
    have _ : ComputableInPolyTime (fun u : DiagInput => (u.2.2.2.length + 1) ^ GC.deg)
        encDiagInput encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.unary_pow GC.deg).comp (by polytime))
    polytime
  obtain ⟨_, _, _, hr4⟩ := computableInO_runWord_dynamic hM hX diagInput_len_le hdCompr
    (wFn := fun u : DiagInput => encIndexedBits (u.2.2.1, u.2.2.2))
    (ComputableInPolyTime.encoding_comp (by polytime)) hclk4_pt
    (Ct := CB) (Kt := dB) (dt := GC.deg) (fun u => Nat.mul_le_mul_right _ (hBound_le u))
  have hcalls := tri_prod_mono hM hX (tri_prod_mono hM hX hr1 hr2) (tri_prod_mono hM hX hr3 hr4)
  obtain ⟨Ctot, Ktot, Dtot, hfinal⟩ :=
    computableInO_tri_comp_polyTime hM hX diagInput_len_le hcalls computableInPolyTime_diagPost
  obtain ⟨tSelf, C', htSelf⟩ := exists_desc_of_tri hM hX hfinal
  exact ⟨tSelf, C', Ktot, Dtot, fun tCode encA lam n w => htSelf (tCode, ((encA, lam), (n, w)))⟩

private theorem runWord_diagSelfDesc_bound {GC : GapCompression} {dA uW tSelf : Universal.Desc}
    {Ct Kt dt : ℕ}
    (htSelf : ∀ (tCode : Universal.Desc) (encA : List Bool) (lam n : ℕ) (w : List Bool),
      Universal.runWord tSelf (encDiagInput (tCode, ((encA, lam), (n, w))))
        (Ct * (Universal.descLen tCode + encA.length + lam + n + 2) ^ Kt * (w.length + 1) ^ dt) =
        some (diagTemplate GC dA uW (tCode, ((encA, lam), (n, w)))))
    (encA : List Bool) (lam n : ℕ) (w : List Bool) :
    Universal.runWord (diagSelfDesc tSelf encA lam) (encIndexedBits (n, w))
      ((Ct * (Universal.descLen tSelf + 2) ^ Kt + 8 * Universal.descLen tSelf + 16) *
        (encA.length + lam + n + 2) ^ max 1 Kt * (w.length + 1) ^ max 1 dt) =
      some (diagTemplate GC dA uW (tSelf, ((encA, lam), (n, w)))) := by
  have hhw := runWord_hardwire_add tSelf (diagPrefix tSelf encA lam) (encIndexedBits (n, w))
    (Ct * (Universal.descLen tSelf + encA.length + lam + n + 2) ^ Kt * (w.length + 1) ^ dt)
  rw [diagPrefix_append_eq, htSelf tSelf encA lam n w] at hhw
  refine Universal.runWord_mono ?_ hhw
  have hlenNat (m : ℕ) : (encNat m).length ≤ m := by
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_self m
  have hplen : (diagPrefix tSelf encA lam).length ≤
      4 * Universal.descLen tSelf + 4 * encA.length + 2 * lam + 6 := by
    simp only [diagPrefix, List.length_append, length_delimit, length_encProd,
      Universal.descLen, encBits_apply]
    linarith [hlenNat lam]
  have hilen : (encIndexedBits (n, w)).length ≤ 2 * n + w.length + 1 := by
    simp only [encIndexedBits, length_encProd, encBits_apply]
    linarith [hlenNat n]
  set B := encA.length + lam + n + 2
  have hB : 1 ≤ B := Nat.le_add_left 1 _
  have hW : 1 ≤ w.length + 1 := Nat.succ_pos _
  have hpref : 2 * ((diagPrefix tSelf encA lam).length + (encIndexedBits (n, w)).length) + 4 ≤
      (8 * Universal.descLen tSelf + 16) * B ^ max 1 Kt * (w.length + 1) ^ max 1 dt := by
    have h1 : 2 * ((diagPrefix tSelf encA lam).length + (encIndexedBits (n, w)).length) + 4 ≤
        (8 * Universal.descLen tSelf + 16) * B + 2 * w.length := by
      dsimp only [B]
      nlinarith [hplen, hilen]
    have h2 : 2 ≤ (8 * Universal.descLen tSelf + 16) * B := by
      dsimp only [B]
      nlinarith
    refine (h1.trans (by nlinarith [h2] :
        _ ≤ (8 * Universal.descLen tSelf + 16) * B * (w.length + 1))).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (by simpa only [pow_one] using Nat.pow_le_pow_right hB (le_max_left 1 Kt)))
      (by simpa only [pow_one] using Nat.pow_le_pow_right hW (le_max_left 1 dt)))
  have ht_le : Ct * (Universal.descLen tSelf + encA.length + lam + n + 2) ^ Kt *
        (w.length + 1) ^ dt ≤
      Ct * (Universal.descLen tSelf + 2) ^ Kt * B ^ max 1 Kt * (w.length + 1) ^ max 1 dt := by
    have hpow : (Universal.descLen tSelf + encA.length + lam + n + 2) ^ Kt ≤
        (Universal.descLen tSelf + 2) ^ Kt * B ^ max 1 Kt :=
      (Nat.pow_le_pow_left (show Universal.descLen tSelf + encA.length + lam + n + 2 ≤
          (Universal.descLen tSelf + 2) * B by
        dsimp only [B]
        nlinarith) Kt).trans (by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (le_max_right 1 Kt)))
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left Ct hpow)
      (Nat.pow_le_pow_right hW (le_max_right 1 dt))).trans_eq (by ring)
  nlinarith

private theorem descLen_diagSelfDesc_le (tSelf : Universal.Desc) (encA : List Bool) {lam : ℕ}
    (h1 : 10000 * (4 * Universal.descLen tSelf + 16) ^ 2 * (encA.length + 2) ^ 2 ≤ lam)
    (h2 : 80000 * (lam.size + 1) ^ 2 ≤ lam) :
    Universal.descLen (diagSelfDesc tSelf encA lam) ≤ lam := by
  let A0 := 4 * Universal.descLen tSelf + 12
  have hhw := Universal.Hardwire.descLen_hardwire_le tSelf (diagPrefix tSelf encA lam)
  have hlen : (encProd Universal.eDesc encBits (tSelf, diagPrefix tSelf encA lam)).length ≤
      (A0 + 4) * (encA.length + 2) + 2 * (lam.size + 1) := by
    simp only [diagPrefix, length_encProd, List.length_append, length_delimit,
      Universal.descLen, encBits_apply, encNat_apply, ← Nat.size_eq_bits_len, A0]
    nlinarith
  have hsq : ((A0 + 4) * (encA.length + 2) + 2 * (lam.size + 1)) ^ 2 ≤
      2 * ((A0 + 4) * (encA.length + 2)) ^ 2 + 8 * (lam.size + 1) ^ 2 := by
    zify
    nlinarith [sq_nonneg (((A0 + 4) * (encA.length + 2) : ℤ) - 2 * (lam.size + 1))]
  have hA : 5000 * ((A0 + 4) * (encA.length + 2)) ^ 2 ≤ lam / 2 := by
    have : ((A0 + 4) * (encA.length + 2)) ^ 2 =
        (4 * Universal.descLen tSelf + 16) ^ 2 * (encA.length + 2) ^ 2 := by
      dsimp only [A0]
      ring
    rw [mul_assoc] at h1
    omega
  exact (hhw.trans (Nat.mul_le_mul_left 2500 (Nat.pow_le_pow_left hlen 2))).trans
    ((Nat.mul_le_mul_left 2500 hsq).trans (by omega))

private def diagSelfVerifier (GC : GapCompression) (dA uW tSelf : Universal.Desc)
    (encA : List Bool) (lam : ℕ)
    (hrun : ∀ n w, ∃ t, Universal.runWord (diagSelfDesc tSelf encA lam) (encIndexedBits (n, w)) t =
      some (diagTemplate GC dA uW (tSelf, ((encA, lam), (n, w))))) :
    NormalFormVerifier clLevels where
  sampler := GC.sampler lam
  decider := diagSelfDesc tSelf encA lam
  decider_halts n z := by
    obtain ⟨t, ht⟩ := hrun n z
    exact ⟨t, Option.isSome_iff_exists.mpr ⟨_, ht⟩⟩
  accepts_length n x y a b hacc := by
    obtain ⟨t, ht⟩ := hrun n (encDeciderPayload ((x, y), (a, b)))
    rw [deciderAccepts_iff_of_runWord ht] at hacc
    have hdimRun := (GC.sampler lam).runWord_dimension_of_timeBoundAt (GC.sampler_time lam n)
    dsimp only [diagTemplate] at hacc
    rw [decDeciderPayload.decode_enc, hdimRun, Option.getD_some] at hacc
    dsimp only at hacc
    by_cases hnot : (!(encNat x.length == encNat ((GC.sampler lam).dim n) &&
        encNat y.length == encNat ((GC.sampler lam).dim n))) = true
    · simp only [hnot, ↓reduceIte] at hacc
      cases hacc
    · simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hnot
      exact ⟨encNat.injective hnot.1, encNat.injective hnot.2⟩

private theorem exists_selfRef_verifier_family (GC : GapCompression) (dA uW : Universal.Desc) :
    ∃ (tSelf : Universal.Desc) (Clam Llam Cdec Kdec degDec : ℕ)
      (Vfam : List Bool → NormalFormVerifier clLevels),
      let lamFn : ℕ → ℕ := fun m => Clam * (m + 2) ^ 2 + Llam
      (∀ encA, (Vfam encA).sampler = GC.sampler (lamFn encA.length)) ∧
      (∀ encA, (Vfam encA).decider = diagSelfDesc tSelf encA (lamFn encA.length)) ∧
      (∀ encA n w,
        Universal.runWord (Vfam encA).decider (encIndexedBits (n, w))
          (Cdec * (encA.length + lamFn encA.length + n + 2) ^ Kdec * (w.length + 1) ^ degDec) =
          some (diagTemplate GC dA uW (tSelf, ((encA, lamFn encA.length), (n, w))))) ∧
      (∀ encA, (Vfam encA).IsLambdaBounded (lamFn encA.length)) ∧
      (∀ (encA : List Bool) (n : ℕ),
        2 ≤ n → GC.bound.eval (n + lamFn encA.length) ≤ n ^ lamFn encA.length) := by
  obtain ⟨tSelf, Ct, Kt, dt, htSelf⟩ := exists_diagTemplate_desc GC dA uW
  obtain ⟨_, dS, hcS⟩ := GC.samplerDesc_pt.exists_degree
  obtain ⟨cSlen, hcSlen⟩ := hcS.2
  obtain ⟨LS, hLS⟩ := exists_poly_size_le_self cSlen dS
  obtain ⟨Lsz, hLsz⟩ := exists_poly_size_le_self (80000 : ℕ) 2
  obtain ⟨CB, dB, hCB⟩ := poly_eval_le_const_mul_pow GC.bound
  let Cdec := Ct * (Universal.descLen tSelf + 2) ^ Kt + 8 * Universal.descLen tSelf + 16
  let Kdec := max 1 Kt
  let degDec := max 1 dt
  obtain ⟨LD, hLD⟩ := exists_poly_le_pow_of_two_le Cdec Kdec
  obtain ⟨LB, hLB⟩ := exists_poly_le_pow_of_two_le CB dB
  let Clam := 10000 * (4 * Universal.descLen tSelf + 16) ^ 2 + 1
  let Llam := max (max LS Lsz) (max (max LD LB) (max GC.deg degDec))
  let lamFn (m : ℕ) : ℕ := Clam * (m + 2) ^ 2 + Llam
  have hrun (encA : List Bool) (n : ℕ) (w : List Bool) :=
    runWord_diagSelfDesc_bound htSelf encA (lamFn encA.length) n w
  let Vfam (encA : List Bool) :=
    diagSelfVerifier GC dA uW tSelf encA (lamFn encA.length) fun n w => ⟨_, hrun encA n w⟩
  have hL_le (m : ℕ) : Llam ≤ lamFn m := Nat.le_add_left _ _
  have hboundPow (encA : List Bool) (n : ℕ) (hn : 2 ≤ n) :
      GC.bound.eval (n + lamFn encA.length) ≤ n ^ lamFn encA.length :=
    ((hCB _).trans (Nat.mul_le_mul_left CB (Nat.pow_le_pow_left (by omega) dB))).trans
      (hLB _ (((le_max_right LD LB).trans (le_max_left _ _)).trans
        ((le_max_right _ _).trans (hL_le _))) n hn)
  refine ⟨tSelf, Clam, Llam, Cdec, Kdec, degDec, Vfam, fun _ => rfl, fun _ => rfl, hrun,
    fun encA => ?_, hboundPow⟩
  set lam := lamFn encA.length
  have hlamL : Llam ≤ lam := hL_le encA.length
  have hdescS : Universal.descLen (GC.sampler lam).desc ≤ lam := by
    have hcS : Universal.descLen (GC.sampler lam).desc ≤ cSlen * (lam.size + 1) ^ dS := by
      simpa only [Universal.descLen, encNat_apply, Nat.size_eq_bits_len] using hcSlen lam
    exact hcS.trans (hLS lam (((le_max_left LS Lsz).trans (le_max_left _ _)).trans hlamL))
  have hdescD : Universal.descLen (diagSelfDesc tSelf encA lam) ≤ lam :=
    descLen_diagSelfDesc_le tSelf encA
      (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.le_add_right _ _))
      (hLsz lam (((le_max_right LS Lsz).trans (le_max_left _ _)).trans hlamL))
  refine ⟨hdescS, hdescD, fun n hn => ?_⟩
  have hdecPow : Cdec * (encA.length + lam + n + 2) ^ Kdec ≤ n ^ lam := by
    have h1 : encA.length ≤ lam := by
      have hsq : encA.length ≤ 1 * (encA.length + 2) ^ 2 := by nlinarith
      exact (hsq.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _)))).trans
        (Nat.le_add_right _ _)
    exact (Nat.mul_le_mul_left Cdec (Nat.pow_le_pow_left (by omega) Kdec)).trans
      (hLD lam (((le_max_left LD LB).trans (le_max_left _ _)).trans
        ((le_max_right _ _).trans hlamL)) n hn)
  refine ⟨(GC.sampler_dim lam n).trans (hboundPow encA n hn),
    (GC.sampler_time lam n).mono (hboundPow encA n hn)
      (((le_max_left GC.deg degDec).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans hlamL)),
    fun w => ?_⟩
  exact Option.isSome_iff_exists.mpr ⟨_, Universal.runWord_mono
    (Nat.mul_le_mul hdecPow (Nat.pow_le_pow_right (Nat.succ_pos _)
      (((le_max_right GC.deg degDec).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans hlamL)))) (hrun encA n w)⟩

/-! ## Exponential tower induction (Lin's value-form compressibility criterion) -/

private def tower (n₀ : ℕ) : ℕ → ℕ
  | 0 => n₀
  | k + 1 => 2 ^ tower n₀ k

private theorem tower_ge_base (n₀ k : ℕ) : n₀ ≤ tower n₀ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans Nat.lt_two_pow_self.le

private theorem le_tower (n₀ k : ℕ) : k ≤ tower n₀ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact (Nat.succ_le_succ ih).trans Nat.lt_two_pow_self

private theorem diagSelf_cases {GC : GapCompression} {dA uW tSelf : Universal.Desc}
    {V : NormalFormVerifier clLevels} {encA : List Bool} {lam n : ℕ}
    (hS : V.sampler = GC.sampler lam) (hD : V.decider = diagSelfDesc tSelf encA lam)
    (hLam : V.IsLambdaBounded lam) (hn : GC.C₀ ≤ n)
    (hrun : ∀ w, ∃ t, Universal.runWord V.decider (encIndexedBits (n, w)) t =
      some (diagTemplate GC dA uW (tSelf, ((encA, lam), (n, w))))) :
    ((Universal.runWord dA encA n).isSome = true → ∀ T, V.HasPerfectPCC n T) ∧
    ((Universal.runWord dA encA n).isSome = false →
      (Universal.runWord uW (encSemidecInput (V.decider, lam)) n).isSome = true →
      ∀ T, V.valStar n T = 0) ∧
    ((Universal.runWord dA encA n).isSome = false →
      (Universal.runWord uW (encSemidecInput (V.decider, lam)) n).isSome = false →
      ∀ x y a b, V.Accepts n x y a b ↔ (GC.output V lam).Accepts n x y a b) := by
  have hdimRun := (GC.sampler lam).runWord_dimension_of_timeBoundAt (GC.sampler_time lam n)
  have hacc_eq (x y a b : List Bool) :
      V.Accepts n x y a b ↔
        diagTemplate GC dA uW (tSelf, ((encA, lam), (n, encDeciderPayload ((x, y), (a, b))))) =
          [true] := by
    obtain ⟨t, ht⟩ := hrun (encDeciderPayload ((x, y), (a, b)))
    exact deciderAccepts_iff_of_runWord ht
  refine ⟨fun h1 T => ?_, fun h1 h2 T => ?_, fun h1 h2 x y a b => ?_⟩
  · refine V.hasPerfectPCC_of_le (Nat.zero_le T) (TwoProverGame.HasPerfectPCC.of_deterministic
      (fun _ => ⟨[], le_rfl⟩) (fun _ => ⟨[], le_rfl⟩) fun x y hxy => ?_)
    obtain ⟨hx, hy⟩ := V.sampler.mem_support_questionBitDist_length hxy
    rw [NormalFormVerifier.game_accepts, hacc_eq]
    dsimp only [diagTemplate]
    rw [decDeciderPayload.decode_enc, hdimRun, Option.getD_some, hS] at *
    simp [hx, hy, h1]
  · refine V.valStar_eq_zero_of_all_reject fun x y a b hacc => ?_
    rw [hacc_eq] at hacc
    dsimp only [diagTemplate] at hacc
    rw [← hD] at hacc
    split_ifs at hacc <;> simp_all
  · rw [hacc_eq]
    dsimp only [diagTemplate]
    have hcomp_eq : GC.compress (((GC.sampler lam).desc, V.decider), lam) =
        (GC.output V lam).decider := by rw [GC.output_decider V lam, hS]
    rw [decDeciderPayload.decode_enc, hdimRun, Option.getD_some, ← hD, h1, h2, hcomp_eq]
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp
      (GC.decider_time V lam n hLam hn (encDeciderPayload ((x, y), (a, b))))
    rw [hout, Option.getD_some]
    by_cases hlen : x.length = (GC.sampler lam).dim n ∧ y.length = (GC.sampler lam).dim n
    · simp only [hlen.1, hlen.2, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, NormalFormVerifier.Accepts]
      exact (deciderAccepts_iff_of_runWord hout).symm
    · have hlenB : (encNat x.length == encNat ((GC.sampler lam).dim n) &&
          encNat y.length == encNat ((GC.sampler lam).dim n)) = false := by
        by_contra hc
        simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
        exact hlen ⟨encNat.injective hc.1, encNat.injective hc.2⟩
      simp only [hlenB, Bool.not_false, ↓reduceIte, List.cons.injEq, Bool.false_eq_true, and_true,
        false_iff]
      intro haccC
      exact hlen (GC.output_sampler V lam ▸ (GC.output V lam).accepts_length n x y a b haccC)

private theorem tower_step_equiv {GC : GapCompression} {dA uW tSelf : Universal.Desc}
    {V : NormalFormVerifier clLevels} {encA : List Bool} {lam j : ℕ}
    (hS : V.sampler = GC.sampler lam) (hD : V.decider = diagSelfDesc tSelf encA lam)
    (hLam : V.IsLambdaBounded lam)
    (hrun : ∀ w, ∃ t, Universal.runWord V.decider (encIndexedBits (tower GC.baseIndex j, w)) t =
      some (diagTemplate GC dA uW (tSelf, ((encA, lam), (tower GC.baseIndex j, w)))))
    (hnoA : (Universal.runWord dA encA (tower GC.baseIndex j)).isSome = false)
    (hnoW : (Universal.runWord uW (encSemidecInput (V.decider, lam))
      (tower GC.baseIndex j)).isSome = false) :
    2 ≤ tower GC.baseIndex j ∧ GC.C₀ ≤ tower GC.baseIndex j ∧
      V.sampler.questionBitDist (tower GC.baseIndex j) =
        (GC.output V lam).sampler.questionBitDist (tower GC.baseIndex j) ∧
      ∀ x y a b, V.Accepts (tower GC.baseIndex j) x y a b ↔
        (GC.output V lam).Accepts (tower GC.baseIndex j) x y a b :=
  let hjC : GC.C₀ ≤ tower GC.baseIndex j := (le_max_left GC.C₀ 2).trans (tower_ge_base _ j)
  ⟨(le_max_right GC.C₀ 2).trans (tower_ge_base _ j), hjC, by rw [GC.output_sampler, hS],
    (diagSelf_cases hS hD hLam hjC hrun).2.2 hnoA hnoW⟩

private theorem not_uW_halts_before_dA {GC : GapCompression} {dA uW tSelf : Universal.Desc}
    {V : NormalFormVerifier clLevels} {encA : List Bool} {lam k : ℕ}
    (hS : V.sampler = GC.sampler lam) (hD : V.decider = diagSelfDesc tSelf encA lam)
    (hLam : V.IsLambdaBounded lam)
    (hbound : ∀ n, 2 ≤ n → GC.bound.eval (n + lam) ≤ n ^ lam)
    (hrun : ∀ n w, ∃ t, Universal.runWord V.decider (encIndexedBits (n, w)) t =
      some (diagTemplate GC dA uW (tSelf, ((encA, lam), (n, w)))))
    (huW : ∀ d lam', (1 / 2 : ℝ) < (GC.baseGameOfDesc d lam').quantumValue ↔
      ∃ t, (Universal.runWord uW (encSemidecInput (d, lam')) t).isSome = true)
    (hnoA : ∀ j ≤ k, (Universal.runWord dA encA (tower GC.baseIndex j)).isSome = false)
    (hnoW : ∀ j < k,
      (Universal.runWord uW (encSemidecInput (V.decider, lam))
        (tower GC.baseIndex j)).isSome = false)
    (hWk : (Universal.runWord uW (encSemidecInput (V.decider, lam)) (tower GC.baseIndex k)).isSome =
      true) : False := by
  have hn₀C : GC.C₀ ≤ GC.baseIndex := le_max_left _ _
  have hgt : (1 / 2 : ℝ) < V.valStar GC.baseIndex (GC.bound.eval (GC.baseIndex + lam)) := by
    simpa only [GC.baseGameOfDesc_eq_game hS, NormalFormVerifier.valStar] using
      (huW V.decider lam).mpr ⟨_, hWk⟩
  have hdown : ∀ d ≤ k,
      V.valStar (tower GC.baseIndex (k - d))
        (GC.bound.eval (tower GC.baseIndex (k - d) + lam)) ≤ 1 / 2 ∧
      V.valStar (tower GC.baseIndex (k - d)) ((tower GC.baseIndex (k - d)) ^ lam) ≤ 1 / 2 := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have h0 := (diagSelf_cases hS hD hLam
        (hn₀C.trans (tower_ge_base GC.baseIndex k)) (hrun (tower GC.baseIndex k))).2.1
        (hnoA k le_rfl) hWk
      rw [h0, h0]
      norm_num
    | succ d ih =>
      intro hd
      set j := k - (d + 1)
      have hnext := (ih (by omega)).2
      rw [show k - d = j + 1 by omega] at hnext
      obtain ⟨hj2, hjC, hq, hacc_iff⟩ := tower_step_equiv hS hD hLam (hrun _)
        (hnoA j (by omega)) (hnoW j (by omega))
      have hsnd := GC.soundness V lam (tower GC.baseIndex j) hLam hjC hnext
      refine ⟨by rwa [NormalFormVerifier.valStar_congr hq hacc_iff], ?_⟩
      rw [NormalFormVerifier.valStar_congr hq hacc_iff,
        (GC.output V lam).valStar_eq_of_rejectsLong
          (GC.output_rejects_long V lam (tower GC.baseIndex j) hLam hjC)
          (hbound (tower GC.baseIndex j) hj2)]
      exact hsnd
  linarith [show V.valStar GC.baseIndex (GC.bound.eval (GC.baseIndex + lam)) ≤ 1 / 2 by
    simpa [tower] using (hdown k le_rfl).1]

private theorem exists_tower_halts (n₀ : ℕ) {d : Universal.Desc} {w : List Bool}
    (h : ∃ t, (Universal.runWord d w t).isSome = true) :
    ∃ k, (Universal.runWord d w (tower n₀ k)).isSome = true := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ht
  exact ⟨t, Option.isSome_iff_exists.mpr ⟨o, Universal.runWord_mono (le_tower n₀ t) ho⟩⟩

private theorem selfRef_valStar_of_halting {GC : GapCompression} {dA uW tSelf : Universal.Desc}
    {V : NormalFormVerifier clLevels} {encA : List Bool} {lam : ℕ}
    (hS : V.sampler = GC.sampler lam) (hD : V.decider = diagSelfDesc tSelf encA lam)
    (hLam : V.IsLambdaBounded lam)
    (hbound : ∀ n, 2 ≤ n → GC.bound.eval (n + lam) ≤ n ^ lam)
    (hrun : ∀ n w, ∃ t, Universal.runWord V.decider (encIndexedBits (n, w)) t =
      some (diagTemplate GC dA uW (tSelf, ((encA, lam), (n, w)))))
    (huW : ∀ d lam', (1 / 2 : ℝ) < (GC.baseGameOfDesc d lam').quantumValue ↔
      ∃ t, (Universal.runWord uW (encSemidecInput (d, lam')) t).isSome = true) :
    ((∃ t, (Universal.runWord dA encA t).isSome = true) →
      V.valStar GC.baseIndex (GC.bound.eval (GC.baseIndex + lam)) = 1) ∧
    ((¬ ∃ t, (Universal.runWord dA encA t).isSome = true) →
      V.valStar GC.baseIndex (GC.bound.eval (GC.baseIndex + lam)) ≤ 1 / 2) := by
  classical
  have hn₀C : GC.C₀ ≤ GC.baseIndex := le_max_left _ _
  constructor
  · intro hHalts
    have hexk := exists_tower_halts GC.baseIndex hHalts
    let k := Nat.find hexk
    have hk := Nat.find_spec hexk
    have hnoA : ∀ j < k, (Universal.runWord dA encA (tower GC.baseIndex j)).isSome = false :=
      fun j hj => Bool.eq_false_iff.mpr (Nat.find_min hexk hj)
    have hnoW : ∀ j < k,
        (Universal.runWord uW (encSemidecInput (V.decider, lam))
          (tower GC.baseIndex j)).isSome = false := by
      by_contra hEx
      push Not at hEx
      obtain ⟨j₀, hj₀, hjW⟩ := hEx
      have hexm : ∃ m, (Universal.runWord uW (encSemidecInput (V.decider, lam))
          (tower GC.baseIndex m)).isSome = true := ⟨j₀, Bool.eq_true_of_not_eq_false hjW⟩
      have hm_lt : Nat.find hexm < k :=
        lt_of_le_of_lt (Nat.find_min' hexm (Bool.eq_true_of_not_eq_false hjW)) hj₀
      exact not_uW_halts_before_dA hS hD hLam hbound hrun huW
        (fun j hj => hnoA j (lt_of_le_of_lt hj hm_lt))
        (fun j hj => Bool.eq_false_iff.mpr (Nat.find_min hexm hj)) (Nat.find_spec hexm)
    have hup : ∀ d ≤ k,
        V.HasPerfectPCC (tower GC.baseIndex (k - d))
          (GC.bound.eval (tower GC.baseIndex (k - d) + lam)) ∧
        V.HasPerfectPCC (tower GC.baseIndex (k - d)) ((tower GC.baseIndex (k - d)) ^ lam) := by
      intro d
      induction d with
      | zero =>
        intro _
        have h1 := (diagSelf_cases hS hD hLam
          (hn₀C.trans (tower_ge_base GC.baseIndex k)) (hrun (tower GC.baseIndex k))).1 hk
        exact ⟨h1 _, h1 _⟩
      | succ d ih =>
        intro hd
        set j := k - (d + 1)
        have hnext := (ih (by omega)).2
        rw [show k - d = j + 1 by omega] at hnext
        obtain ⟨hj2, hjC, hq, hacc⟩ := tower_step_equiv hS hD hLam (hrun _)
          (hnoA j (by omega)) (hnoW j (by omega))
        have hpcc1 := (NormalFormVerifier.hasPerfectPCC_congr hq hacc).mpr
          (GC.completeness V lam (tower GC.baseIndex j) hLam hjC hnext)
        exact ⟨hpcc1, V.hasPerfectPCC_of_le (hbound (tower GC.baseIndex j) hj2) hpcc1⟩
    exact V.hasPerfectPCC_implies_valStar_eq_one (by simpa [tower] using (hup k le_rfl).1)
  · intro hnoHalts
    by_contra hnotLe
    have hexm := exists_tower_halts GC.baseIndex ((huW V.decider lam).mp
      ((GC.baseGameOfDesc_eq_game hS).symm ▸ lt_of_not_ge hnotLe))
    exact not_uW_halts_before_dA hS hD hLam hbound hrun huW
      (fun j _ => Bool.eq_false_iff.mpr fun h => hnoHalts ⟨_, h⟩)
      (fun j hj => Bool.eq_false_iff.mpr (Nat.find_min hexm hj)) (Nat.find_spec hexm)

end GapCompression

end Cslib.Complexity.MIPStar

namespace Cslib.Complexity

open Cslib.Complexity.MIPStar Cslib.PCP Cslib.PCP.CL Turing.MultiTapeTM

/-! ## Master reduction: `GapCompression` implies `RE ⊆ MIP*` and `MIP* = RE` -/

/-- **Master Reduction (`GapCompression → RE ⊆ MIP*`)**
([Ji, Natarajan, Vidick, Wright and Yuen, §12.2][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)): any inhabitant of
`Cslib.Complexity.MIPStar.GapCompression` unconditionally implies `{A | IsRE A enc} ⊆ MIPStar enc`
for every type `α` and encoding `enc : α ↪ List Bool`. -/
theorem isRE_subset_MIPStar_of_gapCompression (GC : GapCompression) {α : Type}
    (enc : α ↪ List Bool) : {A | IsRE A enc} ⊆ MIPStar enc := by
  intro A hA
  obtain ⟨dA, hdA⟩ := exists_desc_of_isRE hA
  obtain ⟨uW, huW⟩ := GC.exists_desc_semidecides_baseGame
  obtain ⟨tSelf, Clam, Llam, Cdec, Kdec, degDec, Vfam, hS, hD, hrun, hLam, hbound⟩ :=
    GC.exists_selfRef_verifier_family dA uW
  let lamFn (m : ℕ) : ℕ := Clam * (m + 2) ^ 2 + Llam
  let n₀ := GC.baseIndex
  let V (a : α) : NormalFormVerifier clLevels := Vfam (enc a)
  let lamPoly : Polynomial ℕ :=
    Polynomial.C n₀ + Polynomial.C Clam * (Polynomial.X + Polynomial.C 2) ^ 2 + Polynomial.C Llam
  let lenPoly : Polynomial ℕ := GC.bound.comp lamPoly + Polynomial.C 1
  let T_S (a : α) : ℕ := GC.bound.eval (n₀ + lamFn (enc a).length)
  let T_D (a : α) : ℕ := Cdec * ((enc a).length + lamFn (enc a).length + n₀ + 2) ^ Kdec
  let Vg := familyToGameVerifier V (fun _ => n₀) lenPoly T_S GC.deg T_D degDec T_S
  have henc_pt : ComputableInPolyTime (fun a : α => enc a) enc encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have hlamU : ComputableInPolyTime (fun a : α => lamFn (enc a).length) enc encUnary := by
    have _ : ComputableInPolyTime (fun a : α => ((enc a).length + 2) ^ 2) enc encUnary :=
      (ComputableInPolyTime.unary_pow 2).comp (by polytime)
    polytime [lamFn]
  have hlamB : ComputableInPolyTime (fun a : α => lamFn (enc a).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlamU
  have hD_pt : ComputableInPolyTime (fun a : α => (V a).decider) enc Universal.eDesc := by
    have _ : ComputableInPolyTime
        (fun a : α => encProd encBits encNat (enc a, lamFn (enc a).length)) enc encBits :=
      ComputableInPolyTime.encoding_comp (henc_pt.prod hlamB)
    have hpref : ComputableInPolyTime
        (fun a : α => GapCompression.diagPrefix tSelf (enc a) (lamFn (enc a).length))
        enc encBits := by polytime [GapCompression.diagPrefix]
    exact (Universal.computableInPolyTime_hardwire_comp (ComputableInPolyTime.const tSelf)
      hpref).of_enc_eq fun a => by simp [V, hD, GapCompression.diagSelfDesc, lamFn]
  have hTS_pt : ComputableInPolyTime T_S enc encUnary :=
    (ComputableInPolyTime.unary_eval GC.bound).comp (by polytime)
  have hTD_pt : ComputableInPolyTime T_D enc encUnary := by
    have _ : ComputableInPolyTime
        (fun a : α => ((enc a).length + lamFn (enc a).length + n₀ + 2) ^ Kdec) enc encUnary :=
      (ComputableInPolyTime.unary_pow Kdec).comp (by polytime)
    polytime [T_D]
  have hS_pt : ComputableInPolyTime (fun a : α => (V a).sampler.desc) enc Universal.eDesc :=
    (GC.samplerDesc_pt.comp hlamB).of_enc_eq fun a => by simp [V, hS, lamFn]
  have hVg_pt := familyToGameVerifier_isPolyTime V (fun _ => n₀) lenPoly T_S GC.deg T_D degDec T_S
    hS_pt hD_pt (ComputableInPolyTime.const n₀) hTS_pt hTD_pt hTS_pt
  refine mem_MIPStar.mpr ⟨Vg, hVg_pt, fun a => ?_⟩
  have hlenEq : lenPoly.eval (enc a).length = T_S a + 1 := by
    simp only [lenPoly, lamPoly, T_S, lamFn, Polynomial.eval_add, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, add_assoc]
  have hdim_le : (V a).sampler.dim n₀ ≤ lenPoly.eval (enc a).length := by
    rw [hlenEq, hS]
    exact (GC.sampler_dim _ _).trans (Nat.le_succ _)
  have hSt : (V a).sampler.TimeBoundAt n₀ (T_S a) GC.deg := by
    rw [hS]
    exact GC.sampler_time _ _
  have hDt : (V a).DeciderTimeBoundAt n₀ (T_D a) degDec := fun w =>
    Option.isSome_iff_exists.mpr ⟨_, hrun (enc a) n₀ w⟩
  rw [familyToGameVerifier_quantumValue (by decide : 1 ≤ clLevels) enc V (fun _ => n₀) lenPoly
    T_S GC.deg T_D degDec T_S a hdim_le hlenEq.ge hSt hDt]
  have hmain := GapCompression.selfRef_valStar_of_halting (hS (enc a)) (hD (enc a))
    (hLam (enc a)) (hbound (enc a)) (fun n w => ⟨_, hrun (enc a) n w⟩) huW
  exact ⟨fun ha => hmain.1 ((hdA a).mp ha), fun hna => hmain.2 (mt (hdA a).mpr hna)⟩

/-- **`MIP* = RE` conditional on `GapCompression`**
([JNVWY2020, §1.2 and §12.2, Corollary 12.9][JNVWY2020]): combines landed `MIPStar_subset_isRE`
(`CslibFrontier/Computability/Complexity/Classes/MIPStar/RE.lean`) with
`isRE_subset_MIPStar_of_gapCompression`. -/
theorem MIPStar_eq_isRE_of_gapCompression (GC : GapCompression) {α : Type}
    (enc : α ↪ List Bool) : MIPStar enc = {A | IsRE A enc} :=
  Set.Subset.antisymm (MIPStar_subset_isRE enc) (isRE_subset_MIPStar_of_gapCompression GC enc)

/-- **Native Halting Reduction to Entangled Game Value**
([JNVWY2020, §12.2, Theorem 12.6][JNVWY2020]): from any `GapCompression`, there is a uniform
polynomial-time `GameVerifier` on `List Bool × List Bool` whose game has entangled value `1` on
halting pairs and at most `1/2` on non-halting pairs. -/
theorem halting_reduces_to_quantumValue_of_gapCompression (GC : GapCompression) :
    ∃ V : GameVerifier (List Bool × List Bool),
      V.IsPolyTime (encProd encBits encBits) ∧
      ∀ p : List Bool × List Bool,
        (p ∈ haltingProblem → (V.game (encProd encBits encBits) p).quantumValue = 1) ∧
        (p ∉ haltingProblem → (V.game (encProd encBits encBits) p).quantumValue ≤ 1 / 2) :=
  mem_MIPStar.mp
    (isRE_subset_MIPStar_of_gapCompression GC (encProd encBits encBits) isRE_haltingProblem)

/-- **Uncomputability of the Entangled Value** (direct consequence of
[JNVWY2020, §12.2, Theorem 12.6][JNVWY2020]; see §1.2-§1.3): from any `GapCompression`, there exists
a polynomial-time `GameVerifier` whose games of entangled value `1` cannot be separated from those
of entangled value at most `1/2` by any computable Boolean decider. -/
theorem quantumValue_uncomputable_of_gapCompression (GC : GapCompression) :
    ∃ V : GameVerifier (List Bool × List Bool),
      V.IsPolyTime (encProd encBits encBits) ∧
      ¬ ∃ f : List Bool × List Bool → Bool,
        IsComputable f (encProd encBits encBits) encBool ∧
        (∀ p, (V.game (encProd encBits encBits) p).quantumValue = 1 → f p = true) ∧
        (∀ p, (V.game (encProd encBits encBits) p).quantumValue ≤ 1 / 2 → f p = false) := by
  obtain ⟨V, hVpt, hred⟩ := halting_reduces_to_quantumValue_of_gapCompression GC
  refine ⟨V, hVpt, ?_⟩
  rintro ⟨f, hf, h1, h0⟩
  refine not_isDecidable_haltingProblem (isDecidable_iff.mpr ⟨f, hf, fun p =>
    ⟨fun hp => h1 p ((hred p).1 hp), fun hfp => by
      by_contra hnp
      rw [h0 p ((hred p).2 hnp)] at hfp
      cases hfp⟩⟩)

/-! ## End-to-end composability witness -/

private example (GC : GapCompression) :
    MIPStar encBits = {A | IsRE A encBits} ∧
      ∃ V : GameVerifier (List Bool × List Bool),
        V.IsPolyTime (encProd encBits encBits) ∧
        ∀ p,
          (p ∈ haltingProblem → (V.game (encProd encBits encBits) p).quantumValue = 1) ∧
          (p ∉ haltingProblem → (V.game (encProd encBits encBits) p).quantumValue ≤ 1 / 2) :=
  ⟨MIPStar_eq_isRE_of_gapCompression GC encBits,
    halting_reduces_to_quantumValue_of_gapCompression GC⟩

end Cslib.Complexity
