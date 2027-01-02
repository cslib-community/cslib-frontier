/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.KP800Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.PrefixUnpredictableZK
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete `VOLE-ACT` `24`-Byte Prefix, Joint `(Com, Nf)` Unlinkability, and CRT Bridge

This module formalizes concrete unlinkability primitives for `VOLE-ACT`, keeping strict attribution
between `Moderation-of-unLinkable-Endorsements/vole-mole-rs` at commit `653e0e88`
(`src/act/spend.rs`, `src/voleith/{crt,params}.rs`; `24`-byte opening `r`, `312` multiplication
gates, `35` CRT masks) and `VoleAct.Scheme` (`kp800ActCom`, `16`-byte opening `r`, `"rata\x00c0"`
layout building on [VOLEACT2026] and [VoleMole2026] `cloudflareresearch/vole-mole` `87af6871`):

1. **`vole-mole-rs` (`653e0e88`) `24`-byte `r`-first CRT witness-prefix and joint `(Com, Nf)`
   primitives:**
   * `fixedBytes16EquivZMod2Bits`, `fixedBytes24Split16Equiv`, `voleAct653RPrefixSplit`, and
     `voleAct653RPrefix_uniform`: exact bijection splitting the `24`-byte commitment opening `r`
     (`SPEND_WIT_OFF_R = 0`) into its `128`-bit CRT witness prefix `r[0..16] : Fin 128 → ZMod 2`
     and `8`-byte tail `r[16..24]`, proving the projected `128`-bit prefix is uniform.
   * `voleAct653SpendWireLayout`: exact `VoleithWireLayout := ⟨556, 32, true⟩`
     (`SPEND_WITNESS_BYTES = 556`, `QS_DEGREE = 32`, `REUSE_CRT_WITNESS = true`, `nMask = 35`).
   * `toOuterMeasure_prefixHit_r24_le`: for any fixed guess list `L` of length `≤ qH`, projecting
     `qP` independent uniform `24`-byte openings `r : Fin qP → FixedBytes 24` via
     `voleAct653RPrefixSplit` triggers `VoleVitH.PrefixHit` with probability at most
     `qH * 2⁻¹ ^ 128`.
   * `voleAct653ComNfSplitEquiv`, `voleAct653ComNfSplitEquiv_fst_eq`, and
     `voleAct653ComNf_idealPerm_unlink_le`: exact `100`-byte output split
     `FixedBytes 100 ≃ (FixedBytes 32 × FixedBytes 24) × FixedBytes 44` isolating both squeezed
     outputs `(voleAct653Com π t r, voleAct653Nf π t r)` and the `44`-byte (`352`-bit) capacity
     tail, proving that in the bidirectional ideal-permutation model, the joint `(c, nf)` pair
     emitted across issuance and spend is indistinguishable from independent uniform
     `(c, nf) ← FixedBytes 32 × FixedBytes 24` up to `Q * (2⁻¹ ^ 192 + 2⁻¹ ^ 352)`.
2. **`VoleAct.Scheme` (`kp800ActCom`, `16`-byte `r`, `actComValidSet`) CRT binding bridge:**
   * `voleActOpeningCom` and `voleActOpeningCom_bumpBal_ne_state`: wraps `VoleAct.Scheme`'s
     `16`-byte-opening `kp800ActCom π` as an `OpeningCommitment` with `128`-bit opening
     `Fin 128 → ZMod 2` and proves that every `(m, m.bumpBal)` pair differs at byte `0` of
     `natToFixedBytesLE 8`, mapping to distinct states in `actComValidSet` (`|actComValidSet| =
     2^512`) despite mod-`2^64` balance encoding.
   * `voleActOpeningCom_badH5Binding_implies_kp800Collision` and
     `voleActOpeningCom_crtDecouple_of_noCollision`: bridges `CRTDecoupling.badH5BindingReduction`
     directly to genuine distinct-state `KP800` collisions in `actComValidSet` (for arbitrary
     `nMult, nMask`), eliminating the binding term from `CRTDecoupling.crtDecouple_advantage_le`
     whenever `π` is collision-free on `actComValidSet`.

## Scope boundaries (open under `#24661`)

End-to-end adaptive malicious-moderator `ACT.unlinkExperiment` security for `voleAct653Scheme` and
concrete FAEST v3 random-oracle / ideal-cipher instantiation of
`VoleVitH.SatisfiesPrefixUnpredictableZK` remain open under `#24661`.

## Main definitions

* `fixedBytes16EquivZMod2Bits`, `fixedBytes24Split16Equiv`, `voleAct653RPrefixSplit`: bijections
  extracting the `128`-bit CRT witness prefix `r[0..16]` from a `24`-byte `653e0e88` opening `r`.
* `voleAct653SpendWireLayout`: exact `vole-mole-rs` (`653e0e88`) spend wire layout (`556 B`,
  degree `32`, `REUSE_CRT_WITNESS = true`).
* `voleAct653ComNfSplitEquiv`: `100`-byte `KP800` output split isolating squeezed
  `(c, nf) : FixedBytes 32 × FixedBytes 24` and the `44`-byte hidden capacity tail.
* `voleActOpeningCom`, `voleActOpeningComState`: `VoleAct.Scheme` (`kp800ActCom`, `16`-byte `r`)
  `OpeningCommitment` and `100`-byte `KP800` input-state map.

## Main results

* `voleAct653RPrefix_uniform`, `toOuterMeasure_prefixHit_r24_le`: uniform `128`-bit CRT prefix
  projection and `qH * 2⁻¹ ^ 128` prefix-hit bound on `24`-byte openings.
* `voleAct653ComNfSplitEquiv_fst_eq`, `voleAct653ComNf_idealPerm_unlink_le`: joint `(c, nf)`
  bidirectional ideal-permutation unlinkability against independent uniform `(c, nf)`.
* `voleActOpeningCom_bumpBal_ne_state`,
  `voleActOpeningCom_badH5Binding_implies_kp800Collision`,
  `voleActOpeningCom_crtDecouple_of_noCollision`: `badH5BindingReduction`-to-`actComValidSet`
  collision bridge and collision-free CRT decoupling bound for `VoleAct.Scheme`'s `kp800ActCom`.

## References

* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
* [J. Katz, *Security Definitions and Proofs for MOLE*][Katz2026MOLE].
* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST].
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleAct

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Cslib.RandomPermutation
open Cslib.Crypto.Protocols.Commitment.IdealPerm
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.Unlinkability
open Cslib.Crypto.AnonymousToken.CRTHazard
open Cslib.Crypto.AnonymousToken.CRTDecoupling
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.VoleVitH
open scoped ENNReal NNReal

/-! ### 1. `vole-mole-rs` (`653e0e88`) `24`-byte CRT prefix and joint `(Com, Nf)` bounds -/

/-- Little-endian bijection `FixedBytes 16 ≃ (Fin 128 → ZMod 2)` mapping a `16`-byte CRT witness
prefix to `128` `ZMod 2` label-offset bits (reusing `BitString.bitEquiv`). -/
@[expose] def fixedBytes16EquivZMod2Bits : FixedBytes 16 ≃ (Fin 128 → ZMod 2) :=
  (Keccak.fixedBytesEquivBitsLE 16).trans
    (Equiv.piCongrRight fun _ => BitString.bitEquiv.symm.toEquiv)

/-- Split `FixedBytes 24 ≃ FixedBytes 16 × FixedBytes 8` isolating `r[0..16]` and `r[16..24]`. -/
@[expose] def fixedBytes24Split16Equiv : FixedBytes 24 ≃ FixedBytes 16 × FixedBytes 8 where
  toFun r := (fun i => r ⟨i.val, by omega⟩, fun j => r ⟨16 + j.val, by omega⟩)
  invFun p i := if h : i.val < 16 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 16, by omega⟩
  left_inv r := by
    funext i
    by_cases h : i.val < 16
    · simp [h]
    · have heq : 16 + (i.val - 16) = i.val := by omega
      simp [h, heq]
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [i.isLt]
    · have hlt : ¬ (16 + j.val < 16) := by omega
      have hsub : 16 + j.val - 16 = j.val := by omega
      simp [hlt, hsub]

/-- Exact bijection `FixedBytes 24 ≃ (Fin 128 → ZMod 2) × FixedBytes 8` splitting the `24`-byte
opening `r` (`SPEND_WIT_OFF_R = 0`) into its `128`-bit CRT witness prefix and `8`-byte tail. -/
@[expose] def voleAct653RPrefixSplit : FixedBytes 24 ≃ (Fin 128 → ZMod 2) × FixedBytes 8 :=
  fixedBytes24Split16Equiv.trans (Equiv.prodCongr fixedBytes16EquivZMod2Bits (Equiv.refl _))

/-- Under uniform `r ← FixedBytes 24`, the leading `128`-bit CRT witness prefix `r[0..16]` is
uniformly distributed on `Fin 128 → ZMod 2`. -/
theorem voleAct653RPrefix_uniform :
    (PMF.uniformOfFintype (FixedBytes 24)).map (Prod.fst ∘ voleAct653RPrefixSplit) =
      PMF.uniformOfFintype (Fin 128 → ZMod 2) := by
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv voleAct653RPrefixSplit,
    PMF.uniformOfFintype_prod_map_fst]

/-- Exact `vole-mole-rs` (`653e0e88`) spend VOLEitH wire layout (`src/act/spend.rs:22-36, 97-104`):
`SPEND_WITNESS_BYTES = 556` (`24 + 8 + 8 + 32 + 8 + 24 + 119 + 8 + 8 + 1 + 16 + 3 * 100`),
`QS_DEGREE = 32` (`keccak800::Small`), `REUSE_CRT_WITNESS = true`. -/
@[expose] def voleAct653SpendWireLayout : VoleithWireLayout :=
  ⟨556, 32, true⟩

private lemma toOuterMeasure_prefixHit_uniform_ennreal_le (qP : ℕ)
    (L : List (ℕ × (Fin 128 → ZMod 2))) :
    (PMF.uniformOfFintype (Fin qP → Fin 128 → ZMod 2)).toOuterMeasure
        {w | PrefixHit (List.ofFn w) L} ≤
      (L.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  induction L with
  | nil =>
    have hemp : {w : Fin qP → Fin 128 → ZMod 2 | PrefixHit (List.ofFn w) []} = ∅ := by
      ext w
      simp [PrefixHit]
    simp [hemp]
  | cons g rest ih =>
    rcases g with ⟨idx, wHat⟩
    have hunion : {w : Fin qP → Fin 128 → ZMod 2 | PrefixHit (List.ofFn w) ((idx, wHat) :: rest)} =
        {w | (List.ofFn w)[idx]? = some wHat} ∪ {w | PrefixHit (List.ofFn w) rest} := by
      ext w
      simp [PrefixHit]
    rw [hunion]
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    have hhead : (PMF.uniformOfFintype (Fin qP → Fin 128 → ZMod 2)).toOuterMeasure
          {w | (List.ofFn w)[idx]? = some wHat} ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := by
      by_cases hlt : idx < qP
      · have hpre : {w : Fin qP → Fin 128 → ZMod 2 | (List.ofFn w)[idx]? = some wHat} =
            (fun w : Fin qP → Fin 128 → ZMod 2 => w ⟨idx, hlt⟩) ⁻¹' {wHat} := by
          ext w
          simp [hlt]
        rw [hpre, ← PMF.toOuterMeasure_map_apply,
          PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin qP => Fin 128 → ZMod 2)
            (⟨idx, hlt⟩ : Fin qP),
          PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
          ENNReal.inv_pow, le_rfl]
      · have hemp : {w : Fin qP → Fin 128 → ZMod 2 | (List.ofFn w)[idx]? = some wHat} = ∅ := by
          ext w
          simp [hlt]
        rw [hemp]
        simp
    refine (add_le_add hhead ih).trans_eq ?_
    simp [List.length_cons, Nat.cast_add, add_mul, one_mul, add_comm]

/-- **Concrete `24`-byte `vole-mole-rs` (`653e0e88`) opening prefix unpredictability bound**:
projecting `qP` independent uniform `24`-byte openings `r : Fin qP → FixedBytes 24` to their
`128`-bit `r[0..16]` CRT witness prefixes via `voleAct653RPrefixSplit` hits any fixed guess list
`L` (`L.length ≤ qH`) with probability at most `qH * 2⁻¹ ^ 128`. -/
theorem toOuterMeasure_prefixHit_r24_le {qP qH : ℕ}
    (L : List (ℕ × (Fin 128 → ZMod 2))) (hL : L.length ≤ qH) :
    ((PMF.uniformOfFintype (Fin qP → FixedBytes 24)).toOuterMeasure
        {rs | PrefixHit (List.ofFn fun i => (voleAct653RPrefixSplit (rs i)).1) L}).toReal ≤
      (qH : ℝ) * (2 : ℝ)⁻¹ ^ 128 := by
  let eAll : (Fin qP → FixedBytes 24) ≃
      (Fin qP → Fin 128 → ZMod 2) × (Fin qP → FixedBytes 8) :=
    (Equiv.piCongrRight fun _ => voleAct653RPrefixSplit).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have hmap : (PMF.uniformOfFintype (Fin qP → FixedBytes 24)).map
        (fun rs i => (voleAct653RPrefixSplit (rs i)).1) =
      PMF.uniformOfFintype (Fin qP → Fin 128 → ZMod 2) := by
    have hcomp : (fun (rs : Fin qP → FixedBytes 24) (i : Fin qP) =>
        (voleAct653RPrefixSplit (rs i)).1) = Prod.fst ∘ eAll := rfl
    rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv eAll,
      PMF.uniformOfFintype_prod_map_fst]
  have hpre : {rs : Fin qP → FixedBytes 24 |
        PrefixHit (List.ofFn fun i => (voleAct653RPrefixSplit (rs i)).1) L} =
      (fun rs i => (voleAct653RPrefixSplit (rs i)).1) ⁻¹' {w | PrefixHit (List.ofFn w) L} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
  have hle : (PMF.uniformOfFintype (Fin qP → Fin 128 → ZMod 2)).toOuterMeasure
        {w | PrefixHit (List.ofFn w) L} ≤ (qH : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 :=
    (toOuterMeasure_prefixHit_uniform_ennreal_le qP L).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) zero_le)
  ennreal_to_real at hle
  simpa [inv_pow] using hle

/-- Exact `100`-byte `KP800` output split isolating the squeezed `vole-mole-rs` (`653e0e88`) pair
`(c = bytes 0..32, nf = bytes 32..56)` together with the `44`-byte (`352`-bit) hidden capacity tail
`bytes 56..100`. -/
@[expose] def voleAct653ComNfSplitEquiv :
    FixedBytes 100 ≃ (FixedBytes 32 × FixedBytes 24) × FixedBytes 44 where
  toFun s :=
    ((fun i => s ⟨i.val, by omega⟩, fun j => s ⟨32 + j.val, by omega⟩),
      fun k => s ⟨56 + k.val, by omega⟩)
  invFun
    | ((c, nf), tail), idx =>
      if h1 : idx.val < 32 then c ⟨idx.val, h1⟩
      else if h2 : idx.val < 56 then nf ⟨idx.val - 32, by omega⟩
      else tail ⟨idx.val - 56, by omega⟩
  left_inv s := by
    funext idx
    dsimp only
    split_ifs <;> first | rfl | exact congrArg s (Fin.ext (by grind))
  right_inv
    | ((c, nf), tail) => by
      refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun j => ?_)) (funext fun k => ?_)
      · simp [i.isLt]
      · dsimp only
        split_ifs <;> first | exact congrArg nf (Fin.ext (by grind)) | omega
      · dsimp only
        split_ifs <;> first | exact congrArg tail (Fin.ext (by grind)) | omega

/-- First projection of `voleAct653ComNfSplitEquiv` agrees pointwise with
`((kp800StateSplitEquiv s).1, (voleAct653NfSplitEquiv s).1)`. -/
@[simp, scoped grind =] theorem voleAct653ComNfSplitEquiv_fst_eq (s : FixedBytes 100) :
    (voleAct653ComNfSplitEquiv s).1 = ((kp800StateSplitEquiv s).1, (voleAct653NfSplitEquiv s).1) :=
  Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)

private def voleAct653ComNfPermSpec :
    PermCommitmentSpec (FixedBytes 8) (FixedBytes 24) (FixedBytes 32 × FixedBytes 24)
      (FixedBytes 44) (FixedBytes 100) where
  stateEquiv := voleAct653ComNfSplitEquiv
  encode t r := voleAct653ComState ⟨t, r⟩
  encode_inj _ _ _ h := (VoleAct653ComInput.mk.inj (voleAct653ComState_injective h)).2

/-- **Joint `(Com, Nf)` bidirectional ideal-permutation unlinkability (`vole-mole-rs` `653e0e88`)**:
revealing both squeezed outputs `(voleAct653Com π t r, voleAct653Nf π t r)` from a single
`KP800(t, r)` call (as happens across issuance and spend in `voleAct653Scheme`) is indistinguishable
from independent uniform `(c, nf) ← FixedBytes 32 × FixedBytes 24` to any `Q`-query bidirectional
ideal-permutation adversary up to `Q * (2⁻¹ ^ 192 + 2⁻¹ ^ 352)` (`24`-byte opening `r` and
`44`-byte hidden capacity tail). -/
theorem voleAct653ComNf_idealPerm_unlink_le (t : ℕ)
    (A : FixedBytes 32 × FixedBytes 24 → ProbOracleComp (PermOracleSpec (FixedBytes 100)) Bool)
    {Q : ℕ} (hQ : ∀ p, ProbOracleComp.IsQueryBounded (A p) Q) :
    Game.advantage
      ((PMF.uniformOfFintype (Equiv.Perm (FixedBytes 100))).bind fun π =>
        (PMF.uniformOfFintype (FixedBytes 24)).bind fun r =>
          OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q)))
            (A (voleAct653Com π t r, voleAct653Nf π t r)))
      ((PMF.uniformOfFintype (Equiv.Perm (FixedBytes 100))).bind fun π =>
        (PMF.uniformOfFintype (FixedBytes 32)).bind fun c =>
          (PMF.uniformOfFintype (FixedBytes 24)).bind fun nf =>
            OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q)))
              (A (c, nf))) ≤
      (Q : ℝ≥0) * (((2 ^ 192 : ℕ) : ℝ≥0)⁻¹ + ((2 ^ 352 : ℕ) : ℝ≥0)⁻¹) := by
  have hreal : permComHidingWorld voleAct653ComNfPermSpec (natToFixedBytesLE 8 t) A =
      (PMF.uniformOfFintype (Equiv.Perm (FixedBytes 100))).bind fun π =>
        (PMF.uniformOfFintype (FixedBytes 24)).bind fun r =>
          OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q)))
            (A (voleAct653Com π t r, voleAct653Nf π t r)) := by
    simp only [permComHidingWorld, voleAct653ComNfPermSpec, voleAct653Com, voleAct653Nf,
      voleAct653ComNfSplitEquiv_fst_eq]
    rfl
  have hideal : permComHidingIdeal voleAct653ComNfPermSpec A =
      (PMF.uniformOfFintype (Equiv.Perm (FixedBytes 100))).bind fun π =>
        (PMF.uniformOfFintype (FixedBytes 32)).bind fun c =>
          (PMF.uniformOfFintype (FixedBytes 24)).bind fun nf =>
            OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q)))
              (A (c, nf)) := by
    unfold permComHidingIdeal
    refine congrArg ((PMF.uniformOfFintype (Equiv.Perm (FixedBytes 100))).bind ·)
      (funext fun π => ?_)
    have hsplit : (PMF.uniformOfFintype (FixedBytes 100)).map
          (fun y => (voleAct653ComNfSplitEquiv y).1) =
        PMF.uniformOfFintype (FixedBytes 32 × FixedBytes 24) := by
      have hcomp : (fun y => (voleAct653ComNfSplitEquiv y).1) =
          Prod.fst ∘ voleAct653ComNfSplitEquiv := rfl
      rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv voleAct653ComNfSplitEquiv,
        PMF.uniformOfFintype_prod_map_fst]
    calc (PMF.uniformOfFintype (FixedBytes 100)).bind (fun yStar =>
            OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q)))
              (A (voleAct653ComNfPermSpec.stateEquiv yStar).1))
        = ((PMF.uniformOfFintype (FixedBytes 100)).map
            (fun y => (voleAct653ComNfSplitEquiv y).1)).bind (fun p =>
              OracleComp.interpret
                (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q)))
                (A p)) := by
            rw [PMF.bind_map]
            rfl
      _ = (PMF.uniformOfFintype (FixedBytes 32 × FixedBytes 24)).bind (fun p =>
            OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q)))
              (A p)) := by rw [hsplit]
      _ = _ := by
            rw [← PMF.uniformOfFintype_prod]
            simp [pmf_norm]
  have h24 : Fintype.card (FixedBytes 24) = 2 ^ 192 := by
    rw [FixedBytes.card, show 8 * 24 = 192 from rfl]
  have h44 : Fintype.card (FixedBytes 44) = 2 ^ 352 := by
    rw [FixedBytes.card, show 8 * 44 = 352 from rfl]
  have hbound :=
    permComHidingIdeal_advantage_le voleAct653ComNfPermSpec (natToFixedBytesLE 8 t) A hQ
  rwa [hreal, hideal, h24, h44] at hbound

/-! ### 2. `VoleAct.Scheme` (`kp800ActCom`, `16`-byte `r`) `badH5BindingReduction` bridge -/

/-- Concrete `OpeningCommitment` wrapping `VoleAct.Scheme`'s `kp800ActCom π` (`"rata\x00c0"`
layout with `16`-byte opening `r` and `actComValidSet` of size `2^512`; distinct from
`vole-mole-rs` `653e0e88`'s `24`-byte `voleAct653Com`). Because `kp800ActCom` encodes
`CommitMsg.bal : ℕ` mod `2^64` via `natToFixedBytesLE 8`, arbitrary `BindingCollision`s are not
ruled out by injectivity alone, whereas `CRTDecoupling.badH5BindingReduction` only compares
`(m, m.bumpBal)` (`voleActOpeningCom_badH5Binding_implies_kp800Collision`). -/
@[expose] noncomputable def voleActOpeningCom (π : Equiv.Perm (FixedBytes 100)) :
    OpeningCommitment Unit (CommitMsg (FixedBytes 24) (FixedBytes 16)) (FixedBytes 32)
      (Fin 128 → ZMod 2) where
  keyGen := pure ()
  openSample := ProbComp.uniform (Fin 128 → ZMod 2)
  eval _ m rBits := kp800ActCom π ⟨m.nf, m.ctx, m.bal⟩ (fixedBytes16EquivZMod2Bits.symm rBits)

/-- Ruling out mod-`2^64` wraparound for `(m, m.bumpBal)` in `VoleAct.Scheme`'s `kp800ActCom`:
`m.bal` and `m.bumpBal.bal = m.bal + 1` always differ at byte `0` of `natToFixedBytesLE 8`, so
`actComState` maps `(m, r₁)` and `(m.bumpBal, r₂)` to distinct valid `100`-byte `KP800` states in
`actComValidSet` (regardless of `m.bal`, `r₁`, `r₂`). -/
theorem voleActOpeningCom_bumpBal_ne_state (m : CommitMsg (FixedBytes 24) (FixedBytes 16))
    (r₁ r₂ : FixedBytes 16) :
    actComState ⟨m.nf, m.ctx, natToFixedBytesLE 8 m.bal, r₁⟩ ≠
      actComState ⟨m.bumpBal.nf, m.bumpBal.ctx, natToFixedBytesLE 8 m.bumpBal.bal, r₂⟩ := by
  intro h
  have ht := (ActComInput.mk.inj (actComState_injective h)).2.2.1
  have h0 := congrArg (fun b : FixedBytes 8 => (b ⟨0, by decide⟩).val) ht
  simp only [natToFixedBytesLE, CommitMsg.bumpBal, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
  omega

/-- Lift a `(msg, opening)` pair of `voleActOpeningCom` to its `100`-byte `KP800` input state in
`actComValidSet`. -/
@[expose] def voleActOpeningComState (m : CommitMsg (FixedBytes 24) (FixedBytes 16))
    (rBits : Fin 128 → ZMod 2) : FixedBytes 100 :=
  actComState ⟨m.nf, m.ctx, natToFixedBytesLE 8 m.bal, fixedBytes16EquivZMod2Bits.symm rBits⟩

/-- **`badH5BindingReduction`-to-`actComValidSet` collision bridge for `VoleAct.Scheme`**:
for arbitrary `(nMult, nMask, qTok)` and any `G85Setup` using `voleActOpeningCom π`, every winning
`BindingCollision` `col` in the support of `CRTDecoupling.badH5BindingReduction` maps
constructively via `voleActOpeningComState` to two distinct valid `100`-byte `KP800` states
`s₁, s₂ ∈ actComValidSet` (`|actComValidSet| = 2^512`) colliding on their `32`-byte digest
`(kp800StateSplitEquiv (π s)).1`. -/
theorem voleActOpeningCom_badH5Binding_implies_kp800Collision
    {IV : Type} [Fintype IV] [DecidableEq IV]
    {nMult nMask qTok : ℕ} [NeZero qTok]
    (π : Equiv.Perm (FixedBytes 100))
    (msgs : Unit → Fin qTok → CommitMsg (FixedBytes 24) (FixedBytes 16))
    (ivGen : Unit → Fin qTok → ProbComp IV)
    (baseLabel : Unit → Fin qTok → Fin nMult → Fin 128 → ZMod 2)
    (adv : Unit → (Fin qTok → CRTProofToken (FixedBytes 32) IV nMult 128 nMask) →
      ProbOracleComp (H5Spec IV nMult 128 nMask) Bool)
    (col : Commitment.BindingCollision (CommitMsg (FixedBytes 24) (FixedBytes 16))
      (FixedBytes 32) (Fin 128 → ZMod 2))
    (hmem : col ∈ (ProbComp.eval (badH5BindingReduction
      (⟨voleActOpeningCom π, msgs, ivGen, baseLabel, adv⟩ :
        G85Setup Unit (FixedBytes 32) (FixedBytes 24) (FixedBytes 16) IV nMult 128 nMask qTok)
      ())).support)
    (hwin : (voleActOpeningCom π).toScheme.isBindingCollision () col = true) :
    let s₁ := voleActOpeningComState col.msg₀ col.opening₀
    let s₂ := voleActOpeningComState col.msg₁ col.opening₁
    s₁ ∈ actComValidSet ∧ s₂ ∈ actComValidSet ∧
      s₁ ≠ s₂ ∧ (kp800StateSplitEquiv (π s₁)).1 = (kp800StateSplitEquiv (π s₂)).1 := by
  supp_cases hmem [badH5BindingReduction] with ⟨jStar, rDummy, _, ⟨ivStar, dStar, qs⟩, _, hres⟩
  split at hres
  · supp_cases hres
    simp only [Commitment.Scheme.isBindingCollision, OpeningCommitment.toScheme,
      voleActOpeningCom, Bool.and_eq_true, decide_eq_true_eq] at hwin
    refine ⟨mem_actComValidSet.mpr ⟨_, rfl⟩, mem_actComValidSet.mpr ⟨_, rfl⟩,
      voleActOpeningCom_bumpBal_ne_state (msgs () jStar) _ _,
      of_decide_eq_true hwin.1.2⟩
  · supp_cases hres
    simp [Commitment.Scheme.isBindingCollision] at hwin

/-- **Collision-free `G8 -> G8.5` CRT decoupling bound for `VoleAct.Scheme`'s `kp800ActCom`**:
whenever `π` has no `32`-byte commitment collision on `actComValidSet`, `badH5BindingReduction`
succeeds with probability `0` on `voleActOpeningCom π` (by
`voleActOpeningCom_badH5Binding_implies_kp800Collision`), sharpening `crtDecouple_advantage_le` to
depend solely on commitment hiding and `g85IvCollisionProb` (for arbitrary `nMult, nMask`). -/
theorem voleActOpeningCom_crtDecouple_of_noCollision
    {IV : Type} [Fintype IV] [DecidableEq IV]
    {nMult nMask qTok : ℕ} [NeZero qTok]
    (π : Equiv.Perm (FixedBytes 100))
    (hNoColl : ∀ s₁ ∈ actComValidSet, ∀ s₂ ∈ actComValidSet,
      (kp800StateSplitEquiv (π s₁)).1 = (kp800StateSplitEquiv (π s₂)).1 → s₁ = s₂)
    (msgs : Unit → Fin qTok → CommitMsg (FixedBytes 24) (FixedBytes 16))
    (ivGen : Unit → Fin qTok → ProbComp IV)
    (baseLabel : Unit → Fin qTok → Fin nMult → Fin 128 → ZMod 2)
    (adv : Unit → (Fin qTok → CRTProofToken (FixedBytes 32) IV nMult 128 nMask) →
      ProbOracleComp (H5Spec IV nMult 128 nMask) Bool) :
    let setup : G85Setup Unit (FixedBytes 32) (FixedBytes 24) (FixedBytes 16)
        IV nMult 128 nMask qTok :=
      ⟨voleActOpeningCom π, msgs, ivGen, baseLabel, adv⟩
    (Game.advantage (g8Game setup) (g85Game setup) : ℝ) ≤
      (qTok : ℝ) *
        (Experiment.advantage
          ((voleActOpeningCom π).toScheme.hidingExperiment (badH5HidingReduction setup) false)
          ((voleActOpeningCom π).toScheme.hidingExperiment (badH5HidingReduction setup) true) :
            ℝ) +
        g85IvCollisionProb setup := by
  intro setup
  have hbind0 : Experiment.succProbability
      ((voleActOpeningCom π).toScheme.bindingExperiment (badH5BindingReduction setup)) = 0 := by
    have heval : ((voleActOpeningCom π).toScheme.bindingExperiment
        (badH5BindingReduction setup)).eval = PMF.pure false := by
      simp only [Commitment.Scheme.bindingExperiment,
        show (voleActOpeningCom π).toScheme.keyGen = pure () from rfl, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun col hcol => ?_
      cases hwin : (voleActOpeningCom π).toScheme.isBindingCollision () col with
      | false => rfl
      | true =>
        obtain ⟨hs₁, hs₂, hne, heq⟩ :=
          voleActOpeningCom_badH5Binding_implies_kp800Collision π msgs ivGen baseLabel adv
            col hcol hwin
        exact absurd (hNoColl _ hs₁ _ hs₂ heq) hne
    simp [Experiment.succProbability, Game.succProbability, heval]
  have hbase := crtDecouple_advantage_le setup
  simpa [setup, hbind0] using hbase

/-! ### Non-vacuity and concrete wire-layout sanity check -/

private example :
    let s : FixedBytes 100 := 0
    voleAct653SpendWireLayout.Valid ∧
    voleAct653SpendWireLayout.nMask = 35 ∧
    (VoleithWireLayout.mk 556 32 false).em128fProofBytes =
      voleAct653SpendWireLayout.em128fProofBytes + 256 ∧
    (voleAct653ComNfSplitEquiv s).1 =
      ((kp800StateSplitEquiv s).1, (voleAct653NfSplitEquiv s).1) ∧
    (PMF.uniformOfFintype (FixedBytes 24)).map (Prod.fst ∘ voleAct653RPrefixSplit) =
      PMF.uniformOfFintype (Fin 128 → ZMod 2) ∧
    actComState ⟨0, 0, natToFixedBytesLE 8 0, 0⟩ ≠
      actComState ⟨0, 0, natToFixedBytesLE 8 1, 0⟩ := by
  refine ⟨by decide, rfl, ?_, by grind, voleAct653RPrefix_uniform,
    voleActOpeningCom_bumpBal_ne_state ⟨0, 0, 0⟩ 0 0⟩
  simpa [VoleithWireLayout.em128fProofBytes, voleAct653SpendWireLayout] using
    VoleithWireLayout.proofBytes_separate_sub_reuse 556 32 17 105

end Cslib.Crypto.AnonymousToken.VoleAct
