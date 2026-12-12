/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.DistanceAwareOT.Basic
public import CslibFrontier.Crypto.Protocols.MPC.DCF.Privacy
public import CslibFrontier.Foundations.Data.BitString.BinaryOrder

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sublinear 1D Distance-Aware Random OT (`da-ROT`) from Distributed Interval Functions

Original formalization of preprocessing DIF-based 1D distance-aware random oblivious transfer
(`da-ROT`), motivated by Piske, Singh, Trieu, Kolesnikov, and Zikas
([PiskeSinghTrieuKolesnikovZikas2025], ACM CCS 2025) and stacked on
`CslibFrontier.Crypto.Protocols.DistanceAwareOT.Basic`,
`CslibFrontier.Crypto.Protocols.MPC.DCF`,
`CslibFrontier.Crypto.Protocols.MPC.DCF.Privacy`, and
`CslibFrontier.Foundations.Data.BitString.BinaryOrder`:

1. **Cyclic window decomposition** (`cycHi`, `cycWrap`, `cycWindow_sum`): splits the cyclic window
   `[c, c + 2 * δ] mod 2 ^ w` (for `2 * δ < 2 ^ w`) into two disjoint non-wrapping intervals
   `[c, min (c + 2 * δ) (2 ^ w - 1)]` and `[0, c + 2 * δ - 2 ^ w]`.
2. **Preprocessing DIF-based 1D `da-ROT`** (`DIFOutcome`, `daROT1DOfDIF`, `daROT1DOfDIF_correct`,
   `daROT1DOfDIF_map_payload`, `daROT1DOfDIF_far_collision`): a dealer samples mask `r` (shared as
   `(rS, r - rS)`), payload `β`, and pad `s` (shared as `(s, s - β)`), and generates two
   `MPC.DCF.difGenZMod` key pairs over `BitString.highBits`. Under `B + δ ≤ 2 ^ w` (`x, y < B`)
   and `2 * δ < 2 ^ w`, online evaluation yields `keyR = keyS` on near inputs and
   `keyS - keyR = β` on far inputs (so far collisions occur with probability exactly `2 ^ (-m)`).
3. **Wire length, online hiding, and fixed-`(w, m)` PRG key privacy**
   (`daROT1DOfDIF_singleKey_indistinguishable`, `daROT1DOfDIF_keyLength`,
   `daROT1DOfDIF_onlineMasks_uniform`): each party's two DIF keys serialize to
   `4 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1)` bits (`O(w * (lam + m))`, independent of `δ`),
   the online masked views are uniform on `ZMod (2 ^ w) × ZMod (2 ^ w)`, and each individual DIF
   key is computationally indistinguishable from `uniformDIFKeyWord` at fixed `(w, m)`.

## Scope

* Original formalization motivated by [PiskeSinghTrieuKolesnikovZikas2025]; primary paper PDFs
  were not locally inspected for internal theorem or section locators.
* **Fixed-`(w, m)` single-key PRG privacy (`daROT1DOfDIF_singleKey_indistinguishable`)**:
  inherits the fixed-depth, fixed-width single-key PRG privacy intermediate step from
  `Cslib.Crypto.Protocols.MPC.DCF.dif_singleKey_indistinguishable` (`#5293`); polynomial-growth
  `(w(lam), m(lam))` families and full joint preprocessing-plus-online simulation remain open.

## Main definitions

* `Cslib.Crypto.Protocols.DistanceAwareOT.cycHi`, `.cycWrap`: upper endpoints of the two
  non-wrapping intervals covering a cyclic window modulo `2 ^ w`.
* `Cslib.Crypto.Protocols.DistanceAwareOT.DIFOutcome`, `.daROT1DOfDIF`: outcome record and
  preprocessing DIF-based 1D `da-ROT` program.

## Main results

* `Cslib.Crypto.Protocols.DistanceAwareOT.cycWindow_sum`: additive decomposition of the cyclic
  window indicator into two non-wrapping intervals.
* `Cslib.Crypto.Protocols.DistanceAwareOT.daROT1DOfDIF_correct`,
  `.daROT1DOfDIF_map_payload`, `.daROT1DOfDIF_far_collision`: exact near correctness, uniform
  hidden payload, and exact `2 ^ (-m)` far collision probability.
* `Cslib.Crypto.Protocols.DistanceAwareOT.daROT1DOfDIF_singleKey_indistinguishable`,
  `.daROT1DOfDIF_keyLength`, `.daROT1DOfDIF_onlineMasks_uniform`: fixed-`(w, m)` single-key PRG
  privacy, unconditional `O(w * (lam + m))` preprocessing key length, and uniform online masks.

## References

Background references (primary paper PDFs were not locally inspected for internal theorem or
section locators):

* [L. Piske, J. Singh, N. Trieu, V. Kolesnikov, and V. Zikas, *Distance-Aware OT with Application
  to Fuzzy PSI*][PiskeSinghTrieuKolesnikovZikas2025], ACM CCS 2025, pp. 4679–4691.
* [E. Boyle, N. Chandran, N. Gilboa, D. Gupta, Y. Ishai, N. Kumar, and M. Rathee, *Function Secret
  Sharing for Mixed-Mode and Fixed-Point Secure
  Computation*][BoyleChandranGilboaGuptaIshaiKumarRathee2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.Protocols.DistanceAwareOT

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC.DCF Cslib.Probability
open scoped ENNReal

private theorem binaryValue_ofFn_highBits {w x : ℕ} (hx : x < 2 ^ w) :
    binaryValue (List.ofFn (highBits w x)) = x := by
  have hrev : (List.ofFn (highBits w x)).reverse = lowBits w x := by
    apply List.ext_getElem
    · simp [lowBits]
    · intro i hi _
      have hi' : i < w := by simpa using hi
      rw [List.getElem_reverse, List.getElem_ofFn, highBits_apply_testBit hx]
      simp only [lowBits, List.getElem_map, List.getElem_range, List.length_ofFn, Fin.rev]
      congr 1
      omega
  rw [← List.reverse_reverse (List.ofFn (highBits w x)), hrev, ← lsbValue_eq_binaryValue_reverse,
    lsbValue_lowBits hx]

private theorem intervalFn_highBits {G : Type*} [Zero G] {w a b z : ℕ} (ha : a < 2 ^ w)
    (hb : b < 2 ^ w) (hz : z < 2 ^ w) (β : G) :
    intervalFn (highBits w a) (highBits w b) β (highBits w z) =
      if a ≤ z ∧ z ≤ b then β else 0 := by
  rw [intervalFn, binaryValue_ofFn_highBits ha, binaryValue_ofFn_highBits hb,
    binaryValue_ofFn_highBits hz]

/-- Upper endpoint `min (c + 2 * δ) (2 ^ w - 1)` of the first non-wrapping window interval. -/
@[expose] def cycHi (w δ c : ℕ) : ℕ := min (c + 2 * δ) (2 ^ w - 1)

/-- Upper endpoint `c + 2 * δ - 2 ^ w` of the wrapped window interval `[0, c + 2 * δ - 2 ^ w]`. -/
@[expose] def cycWrap (w δ c : ℕ) : ℕ := c + 2 * δ - 2 ^ w

/-- The two non-wrapping interval functions sum to the cyclic window indicator when `2 * δ < 2 ^ w`
(so the two intervals are disjoint). -/
theorem cycWindow_sum {G : Type*} [AddCommGroup G] (β : G) {w δ c z : ℕ} (hc : c < 2 ^ w)
    (hz : z < 2 ^ w) (hδ : 2 * δ < 2 ^ w) :
    ((if c ≤ z ∧ z ≤ cycHi w δ c then β else 0) +
        if 0 ≤ z ∧ z ≤ cycWrap w δ c then (if 2 ^ w ≤ c + 2 * δ then β else 0) else 0) =
      if ((z : ZMod (2 ^ w)) - c).val ≤ 2 * δ then β else 0 := by
  have := cyclicWindow_iff (L := 2 * δ) hc hz
  unfold cycHi cycWrap
  split_ifs <;> first | (exfalso; omega) | simp

/-- Execution outcome of `daROT1DOfDIF`: dealer's secret payload `payload = β`, sender key `keyS`,
and receiver key `keyR`. -/
structure DIFOutcome (m : ℕ) where
  /-- Dealer's hidden uniform payload `β` (given to neither party). -/
  payload : ZMod (2 ^ m)
  /-- Sender's output key `k_S`. -/
  keyS : ZMod (2 ^ m)
  /-- Receiver's output key `k_R`. -/
  keyR : ZMod (2 ^ m)

variable (prg : List Bool → List Bool) (lam m w δ : ℕ)

/-- **Preprocessing DIF-based 1D `da-ROT`**: a dealer samples input mask `r` (shared as
`(rS, r - rS)`), payload `β`, and pad `s` (shared as `(s, s - β)`), and generates two `difGenZMod`
key pairs covering `[r - δ, r + δ] mod 2 ^ w` via `[c, cycHi w δ c]` and `[0, cycWrap w δ c]` with
`c = (r - δ).val`. Online, the parties exchange masked inputs `rS - x` and `(r - rS) + y`,
evaluate both keys at `highBits w (r + y - x).val`, and output `k_S = s - e_S`,
`k_R = (s - β) + e_R`. -/
noncomputable def daROT1DOfDIF (x y : ℕ) : ProbComp (DIFOutcome m) := do
  let r ← ProbComp.uniform (ZMod (2 ^ w))
  let rS ← ProbComp.uniform (ZMod (2 ^ w))
  let β ← ProbComp.uniform (ZMod (2 ^ m))
  let s ← ProbComp.uniform (ZMod (2 ^ m))
  let c := (r - (δ : ZMod (2 ^ w))).val
  let κ ← difGenZMod prg lam m w (highBits w c) (highBits w (cycHi w δ c)) β
  let κ' ← difGenZMod prg lam m w (highBits w 0) (highBits w (cycWrap w δ c))
    (if 2 ^ w ≤ c + 2 * δ then β else 0)
  let z := highBits w ((rS - (x : ZMod (2 ^ w))) + ((r - rS) + (y : ZMod (2 ^ w)))).val
  let conv := fun bits : BitString m => wordToZModPow2 m (List.ofFn bits)
  let convLeaf := fun bits : BitString lam => wordToZModPow2 m (List.ofFn bits)
  let ev : DIFKey lam w (ZMod (2 ^ m)) → ZMod (2 ^ m) :=
    fun k => difEval prg conv convLeaf k z
  pure ⟨β, s - (ev κ.1 + ev κ'.1), (s - β) + (ev κ.2 + ev κ'.2)⟩

/-- **Exact correctness of `daROT1DOfDIF`**: under the padding guard `B + δ ≤ 2 ^ w` (`x, y < B`)
and `2 * δ < 2 ^ w`, every execution satisfies `keyR = keyS` on near inputs and
`keyS - keyR = payload` on far inputs. -/
theorem daROT1DOfDIF_correct {B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hδ : 2 * δ < 2 ^ w)
    (hx : x < B) (hy : y < B) {o : DIFOutcome m}
    (ho : o ∈ (ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)).support) :
    (NatNear δ x y → o.keyR = o.keyS) ∧ (¬ NatNear δ x y → o.keyS - o.keyR = o.payload) := by
  supp_cases ho [daROT1DOfDIF] with ⟨r, rS, β, s, ⟨κ₀, κ₁⟩, hκ, ⟨κ₀', κ₁'⟩, hκ', rfl⟩
  rw [difGenZMod_eq] at hκ hκ'
  have hcl := ZMod.val_lt (r - (δ : ZMod (2 ^ w)))
  have hzl := ZMod.val_lt (rS - (x : ZMod (2 ^ w)) + (r - rS + (y : ZMod (2 ^ w))))
  have h1 := difEval_add_eq_intervalFn prg lam m w _ _ _ _ β hκ
    (highBits w (rS - (x : ZMod (2 ^ w)) + (r - rS + (y : ZMod (2 ^ w)))).val)
  have h2 := difEval_add_eq_intervalFn prg lam m w _ _ _ _ _ hκ'
    (highBits w (rS - (x : ZMod (2 ^ w)) + (r - rS + (y : ZMod (2 ^ w)))).val)
  rw [intervalFn_highBits hcl (by unfold cycHi; omega) hzl] at h1
  rw [intervalFn_highBits (by positivity) (by unfold cycWrap; omega) hzl] at h2
  have hwin : (((rS - (x : ZMod (2 ^ w)) + (r - rS + (y : ZMod (2 ^ w)))).val : ZMod (2 ^ w)) -
      ((r - (δ : ZMod (2 ^ w))).val : ZMod (2 ^ w))).val ≤ 2 * δ ↔ NatNear δ x y := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← shiftedWindow_iff_natNear hB hx hy]
    rw [show rS - (x : ZMod (2 ^ w)) + (r - rS + y) - (r - δ) = (y : ZMod (2 ^ w)) - x + δ by
      ring]
  have hsum := cycWindow_sum β hcl hzl hδ
  simp only [hwin] at hsum
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · simp only [hn, ↓reduceIte] at hsum
    linear_combination h1 + h2 + hsum
  · simp only [hn, ↓reduceIte] at hsum
    linear_combination -(h1 + h2 + hsum)

/-- The dealer's hidden payload `β` is marginally uniform under `daROT1DOfDIF`. -/
theorem daROT1DOfDIF_map_payload (x y : ℕ) :
    (ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)).map DIFOutcome.payload =
      PMF.uniformOfFintype (ZMod (2 ^ m)) := by
  simp only [daROT1DOfDIF, pmf_norm, ProbComp.eval_uniform, PMF.bind_const]

/-- **Far collision probability**: on far inputs, the parties' keys collide with probability
exactly `2 ^ (-m)` (precisely when the dealer's hidden payload is `0`). -/
theorem daROT1DOfDIF_far_collision {B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hδ : 2 * δ < 2 ^ w)
    (hx : x < B) (hy : y < B) (hn : ¬ NatNear δ x y) :
    (ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)).toOuterMeasure {o | o.keyR = o.keyS} =
      (Fintype.card (ZMod (2 ^ m)) : ℝ≥0∞)⁻¹ := by
  set μ := ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)
  have hset : {o | o.keyR = o.keyS} ∩ μ.support = (DIFOutcome.payload ⁻¹' {0}) ∩ μ.support := by
    ext o
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun ⟨h, ho⟩ => ⟨?_, ho⟩, fun ⟨h, ho⟩ => ⟨?_, ho⟩⟩
    · rw [← (daROT1DOfDIF_correct prg lam m w δ hB hδ hx hy ho).2 hn, h, sub_self]
    · have hsub := (daROT1DOfDIF_correct prg lam m w δ hB hδ hx hy ho).2 hn
      rw [h] at hsub
      exact (sub_eq_zero.mp hsub).symm
  rw [← PMF.toOuterMeasure_apply_inter_support, hset, PMF.toOuterMeasure_apply_inter_support,
    ← PMF.toOuterMeasure_map_apply, daROT1DOfDIF_map_payload,
    PMF.toOuterMeasure_uniformOfFintype]
  simp [Finset.filter_eq']

/-- **Fixed-`(w, m)` single-key PRG privacy** (intermediate step inherited from
`DCF.dif_singleKey_indistinguishable`, `#5293`): for fixed `(w, m, r, β)` and a uniform strict-PPT
PRG `prg : {0,1}^lam → {0,1}^{2 * lam + 2 * m + 2}`, each party's encoded DIF key for both window
intervals is computationally indistinguishable (asymptotic in `lam`) from `uniformDIFKeyWord`,
which depends on neither `r`, `β`, nor the inputs. -/
theorem daROT1DOfDIF_singleKey_indistinguishable
    (hG : PseudorandomGenerator prg (fun lam => 2 * lam + 2 * m + 2))
    (r : ZMod (2 ^ w)) (β : ZMod (2 ^ m)) (party : Bool) :
    ComputationallyIndistinguishable
        (fun lam => (ProbComp.eval (difGenZMod prg lam m w
          (highBits w (r - (δ : ZMod (2 ^ w))).val)
          (highBits w (cycHi w δ (r - (δ : ZMod (2 ^ w))).val)) β)).map
            fun p => encDIFKey lam w m (if party then p.2 else p.1))
        (fun lam => ProbComp.eval (uniformDIFKeyWord w m lam party)) ∧
      ComputationallyIndistinguishable
        (fun lam => (ProbComp.eval (difGenZMod prg lam m w (highBits w 0)
          (highBits w (cycWrap w δ (r - (δ : ZMod (2 ^ w))).val))
          (if 2 ^ w ≤ (r - (δ : ZMod (2 ^ w))).val + 2 * δ then β else 0))).map
            fun p => encDIFKey lam w m (if party then p.2 else p.1))
        (fun lam => ProbComp.eval (uniformDIFKeyWord w m lam party)) :=
  ⟨dif_singleKey_indistinguishable hG w party _ _ β,
    dif_singleKey_indistinguishable hG w party _ _ _⟩

/-- **Sublinear preprocessing wire length**: each party's two DIF keys serialize to exactly
`4 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1)` bits (`O(w * (lam + m))`), independent of `δ`. -/
theorem daROT1DOfDIF_keyLength (k k' : DIFKey lam w (ZMod (2 ^ m))) :
    (encDIFKey lam w m k).length + (encDIFKey lam w m k').length =
      4 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1) := by
  simp only [encDIFKey_apply, length_encodeDIFKey]
  ring

/-- **Perfectly hiding online messages**: the sender's masked view `(rS, (r - rS) + y)` and the
receiver's masked view `(r - rS, rS - x)` are each exactly uniform on
`ZMod (2 ^ w) × ZMod (2 ^ w)`, independent of `(x, y)`. -/
theorem daROT1DOfDIF_onlineMasks_uniform (x y : ℕ) :
    ((PMF.uniformOfFintype (ZMod (2 ^ w))).bind fun r =>
        (PMF.uniformOfFintype (ZMod (2 ^ w))).map fun rS => (rS, r - rS + (y : ZMod (2 ^ w)))) =
      PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w)) ∧
    ((PMF.uniformOfFintype (ZMod (2 ^ w))).bind fun r =>
        (PMF.uniformOfFintype (ZMod (2 ^ w))).map fun rS => (r - rS, rS - (x : ZMod (2 ^ w)))) =
      PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w)) := by
  rw [PMF.uniformOfFintype_bind_map, PMF.uniformOfFintype_bind_map]
  constructor
  · exact PMF.uniformOfFintype_map_equiv
      { toFun := fun t => (t.2, t.1 - t.2 + (y : ZMod (2 ^ w)))
        invFun := fun t => (t.2 - y + t.1, t.1)
        left_inv := fun t => by simp
        right_inv := fun t => by simp }
  · exact PMF.uniformOfFintype_map_equiv
      { toFun := fun t => (t.1 - t.2, t.2 - (x : ZMod (2 ^ w)))
        invFun := fun t => (t.1 + (t.2 + x), t.2 + x)
        left_inv := fun t => by simp
        right_inv := fun t => by simp }

/-! ### Concrete Non-Vacuity Witness -/

/- Concrete witness on `w = 4, 2 ^ w = 16, B = 8, δ = 2`: verifies `cycHi 4 2 14 = 15` and
`cycWrap 4 2 14 = 2` (wrapping window `[14, 15] ∪ [0, 2]`), `daROT1DOfDIF_correct` on near pair
`(3, 4)`, `daROT1DOfDIF_far_collision` at `2 ^ (-8)` on far pair `(0, 7)` for `m = 8`, and
exact preprocessing key length `516` bits for `lam = 16, m = 8`. -/
private example (prg : List Bool → List Bool) (k k' : DIFKey 16 4 (ZMod (2 ^ 8))) :
    cycHi 4 2 14 = 15 ∧ cycWrap 4 2 14 = 2 ∧
      (∀ o ∈ (ProbComp.eval (daROT1DOfDIF prg 16 8 4 2 3 4)).support, o.keyR = o.keyS) ∧
      (ProbComp.eval (daROT1DOfDIF prg 16 8 4 2 0 7)).toOuterMeasure {o | o.keyR = o.keyS} =
        (Fintype.card (ZMod (2 ^ 8)) : ℝ≥0∞)⁻¹ ∧
      (encDIFKey 16 4 8 k).length + (encDIFKey 16 4 8 k').length = 516 := by
  refine ⟨rfl, rfl,
    fun o ho => (daROT1DOfDIF_correct prg 16 8 4 2 (B := 8) (by decide) (by decide)
      (by decide) (by decide) ho).1 (by decide),
    daROT1DOfDIF_far_collision prg 16 8 4 2 (B := 8) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    (daROT1DOfDIF_keyLength 16 8 4 k k').trans (by decide)⟩

end Cslib.Crypto.Protocols.DistanceAwareOT
