/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204.PolyTime
public import CslibFrontier.Crypto.Computational.MLDSA.SignedExtraction
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified word-level quantum controllers for ML-DSA public-pair signing and extraction

Constructs explicit strict-oracle-PPT (`IsOraclePPTOn`) word-level classical controllers for the
fixed-level FIPS 204 ML-DSA public-pair signing simulator (`publicPairSigning`) and self-target
witness extractor (`publicPairWitness`), proves exact joint `PMF` equalities to the semantic
`QuantumSigningForger` experiments, and transfers the concrete fresh-mask/fresh-digest extraction
bound (`freshMask_freshDigest_le_openFullWitness`) directly to the certified controllers.

All private randomness uses exact fair-coin sampling (`BitString.sampleList`) with zero
distributional approximation error: drawing a uniform signing mask in `(-γ₁, γ₁]^(ℓ×256)` and
checking `ResponseShort` reproduces `simulateFreshSigningAttempt` exactly via
`PMF.shiftReject_eq_sampleWithRatio`. The persistent quantum register and raw SHAKE256 prefix
updates live on the external `PublicPairOp` oracle interface (`publicPairHandler`), while all
classical preprocessing, Algorithm 29 Fisher–Yates expansion, hint generation, signature packing,
prefix-override tracking, and witness extraction are certified strictly polynomial-time on
multitape probabilistic Turing machines.

Scope and limitations: this module certifies the fixed-level (`s : Level`) classical controller
runtime (`IsOraclePPTOn`) and exact `PMF` equivalence to `publicPairSigning` / `publicPairWitness`.
Coherent quantum gate/query-cost accounting and asymptotic hardness reductions identifying the
joint FIPS key-generation and raw-XOF law with independent SelfTargetMSIS / Module-LWE assumptions
remain separate steps.

## Main definitions

* `Cslib.Crypto.MLDSA.FIPS204.PublicPairOp`: external quantum-device and SHAKE256 channels.
* `Cslib.Crypto.MLDSA.FIPS204.WordQuantumForger`, `WordQuantumForger.toQuantumSigningForger`,
  `initialQuantumDevice`: word-level adaptive quantum signing forger and its typed interpretation.
* `Cslib.Crypto.MLDSA.FIPS204.encPublicPairSigningOutput`: canonical output encoding of
  `publicPairSigningController`.
* `Cslib.Crypto.MLDSA.FIPS204.publicPairSigningController`,
  `Cslib.Crypto.MLDSA.FIPS204.publicPairWitnessController`: certified word-level controllers.
* `Cslib.Crypto.MLDSA.FIPS204.publicPairHandler`: stateful quantum-device and SHAKE256 handler.

## Main results

* `Cslib.Crypto.MLDSA.FIPS204.isOraclePPTOn_publicPairSigningController`,
  `Cslib.Crypto.MLDSA.FIPS204.isOraclePPTOn_publicPairWitnessController`: strict oracle-PPT
  certificates for both public-pair controllers from the forger's `IsOraclePPTOn` certificate.
* `Cslib.Crypto.MLDSA.FIPS204.runWith_publicPairSigningController_eq`,
  `Cslib.Crypto.MLDSA.FIPS204.runWith_publicPairWitnessController_eq`: exact `PMF` equalities to
  `QuantumSigningForger.publicPairSigning` and `QuantumSigningForger.publicPairWitness`.
* `Cslib.Crypto.MLDSA.FIPS204.freshMask_freshDigest_le_publicPairWitnessController`: concrete
  fixed-level QROM fresh-digest bound stated directly on the two certified controllers.

## References

* [M. Barbosa et al., *On the (In)security of Signatures from Module Lattices*][BarbosaEtAl2023],
  Figure 7.
* [S. Bai et al., *CRYSTALS-Dilithium: Algorithm Specifications and Supporting
  Documentation*, Version 3.1][BaiEtAl2021Dilithium], §6.2.1, Appendix B.
* [National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature
  Standard*][NISTFIPS204], Algorithms 3, 6–8, 17, 19–22, 26–27, 29, 39–40.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib Cslib.Probability Cslib.Quantum Turing.MultiTapeTM
open scoped ENNReal

/-! ### Exact fair-coin samplers for commitment digests and signing masks -/

/-- Sample a uniform FIPS 204 commitment digest from `8 * digestBytes s` independent fair bits. -/
private noncomputable def sampleDigest (s : Level) : ProbComp (FixedBytes (digestBytes s)) :=
  (fun bits => fun i => (bitsToBytesLE (digestBytes s) bits).getD i.val 0) <$>
    BitString.sampleList (8 * digestBytes s)

/-- `sampleDigest s` evaluates to the exact uniform distribution on `FixedBytes (digestBytes s)`. -/
private theorem eval_sampleDigest (s : Level) :
    ProbComp.eval (sampleDigest s) = PMF.uniformOfFintype (FixedBytes (digestBytes s)) := by
  rw [sampleDigest, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList,
    PMF.map_comp,
    ← PMF.uniformOfFintype_map_equiv (Keccak.fixedBytesEquivBitsLE (digestBytes s)).symm]
  congr 1
  funext bits
  change (fun i : Fin (digestBytes s) =>
    (bitsToBytesLE (digestBytes s) (List.ofFn bits)).getD i.val 0) =
    (Keccak.fixedBytesEquivBitsLE (digestBytes s)).symm bits
  set d := (Keccak.fixedBytesEquivBitsLE (digestBytes s)).symm bits
  have hbits : List.ofFn bits = Keccak.bytesToBitsLE d.toList := by
    rw [← Keccak.ofFn_fixedBytesEquivBitsLE]
    simp only [d, Equiv.apply_symm_apply]
  rw [hbits, bitsToBytesLE_bytesToBitsLE (FixedBytes.length_toList d)]
  funext i
  simp only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some]

/-- `sampleDigest s` is strict fair-coin PPT for every input encoding. -/
@[local fun_prop]
private theorem isPPTOn_sampleDigest (s : Level) {α : Type} (input : α ↪ List Bool) :
    IsPPTOn input (encFixedBytes (digestBytes s)) (fun _ => sampleDigest s) := by
  have hraw : IsPPTOn input Keccak.encByteStringLE
      (fun _ => bitsToBytesLE (digestBytes s) <$> BitString.sampleList (8 * digestBytes s)) :=
    (ComputableInPolyTime.sampleList (ComputableInPolyTime.const (8 * digestBytes s))).map
      (computableInPolyTime_bitsToBytesLE (ComputableInPolyTime.const _) .id')
  refine hraw.congr_enc id (fun _ => rfl) fun _ => ?_
  simp only [sampleDigest, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.map · _) (funext fun bits => ?_)
  change Keccak.encByteStringLE (List.ofFn fun i : Fin (digestBytes s) =>
    (bitsToBytesLE (digestBytes s) bits).getD i.val 0) =
    Keccak.encByteStringLE (bitsToBytesLE (digestBytes s) bits)
  congr 1
  refine List.ext_getElem (by rw [List.length_ofFn, length_bitsToBytesLE]) fun i hi _ => ?_
  have hi' : i < (bitsToBytesLE (digestBytes s) bits).length := by
    simpa only [List.length_ofFn, length_bitsToBytesLE] using hi
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some]

/-- Sample an ideal Algorithm 7 signing mask uniformly over `(-γ₁, γ₁]^(ℓ × 256)` using
`ℓ * 256 * (γ₁.log2 + 1)` independent fair bits. -/
private noncomputable def sampleSigningMask (s : Level) : ProbComp (Fin s.params.ℓ → Poly) :=
  let width := s.params.γ₁.log2 + 1
  (fun bits => fun i j =>
    let u := BitString.lsbValue ((bits.drop (width * (256 * i.val + j.val))).take width)
    ((s.params.γ₁ : ℤ) - (u : ℤ) : ZMod 8380417)) <$>
    BitString.sampleList (s.params.ℓ * 256 * width)

private def maskChunkEquiv (ℓ w : ℕ) :
    BitString (ℓ * 256 * (w + 1)) ≃ (Fin ℓ → Fin 256 → BitString (w + 1)) where
  toFun bits i j k := bits ⟨(w + 1) * (256 * i.val + j.val) + k.val, by
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt; nlinarith⟩
  invFun f idx :=
    f ⟨idx.val / (256 * (w + 1)),
        Nat.div_lt_of_lt_mul (by have h := idx.isLt; nlinarith)⟩
      ⟨(idx.val % (256 * (w + 1))) / (w + 1),
        Nat.div_lt_of_lt_mul (by
          have hm := Nat.mod_lt idx.val (show 0 < 256 * (w + 1) by positivity)
          nlinarith)⟩
      ⟨idx.val % (w + 1), Nat.mod_lt idx.val (Nat.succ_pos w)⟩
  left_inv bits := funext fun idx => by
    dsimp only
    congr 1
    apply Fin.ext
    dsimp only
    have h1 : (w + 1) * ((idx.val % (256 * (w + 1))) / (w + 1)) + idx.val % (w + 1) =
        idx.val % (256 * (w + 1)) := by
      have hmod : (idx.val % (256 * (w + 1))) % (w + 1) = idx.val % (w + 1) :=
        Nat.mod_mod_of_dvd idx.val ⟨256, Nat.mul_comm 256 (w + 1)⟩
      rw [← hmod, Nat.div_add_mod]
    have h2 : 256 * (w + 1) * (idx.val / (256 * (w + 1))) + idx.val % (256 * (w + 1)) = idx.val :=
      Nat.div_add_mod idx.val (256 * (w + 1))
    nlinarith
  right_inv f := funext₃ fun i j k => by
    dsimp only
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    have hw : 0 < w + 1 := Nat.succ_pos w
    have hsub : (w + 1) * j.val + k.val < 256 * (w + 1) := by nlinarith
    have hrew : (w + 1) * (256 * i.val + j.val) + k.val =
        ((w + 1) * j.val + k.val) + (256 * (w + 1)) * i.val := by ring
    have hdiv1 : ((w + 1) * (256 * i.val + j.val) + k.val) / (256 * (w + 1)) = i.val := by
      rw [hrew, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hsub, zero_add]
    have hmod1 : ((w + 1) * (256 * i.val + j.val) + k.val) % (256 * (w + 1)) =
        (w + 1) * j.val + k.val := by
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]
    have hdiv2 : ((w + 1) * j.val + k.val) / (w + 1) = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hk, zero_add]
    have hmod2 : ((w + 1) * (256 * i.val + j.val) + k.val) % (w + 1) = k.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    have hfi : (⟨((w + 1) * (256 * i.val + j.val) + k.val) / (256 * (w + 1)),
        Nat.div_lt_of_lt_mul (by nlinarith)⟩ : Fin ℓ) = i := Fin.ext hdiv1
    have hfj : (⟨(((w + 1) * (256 * i.val + j.val) + k.val) % (256 * (w + 1))) / (w + 1),
        Nat.div_lt_of_lt_mul (by
          have hm := Nat.mod_lt ((w + 1) * (256 * i.val + j.val) + k.val)
            (show 0 < 256 * (w + 1) by positivity)
          nlinarith)⟩ : Fin 256) = j := Fin.ext (by dsimp only; rw [hmod1, hdiv2])
    have hfk : (⟨((w + 1) * (256 * i.val + j.val) + k.val) % (w + 1),
        Nat.mod_lt _ hw⟩ : Fin (w + 1)) = k := Fin.ext hmod2
    exact congr (congr (congrArg f hfi) hfj) hfk

private def maskCoeffEquiv (γ₁ w : ℕ) (hpow : 2 ^ w = 2 * γ₁) :
    Fin (2 ^ w) ≃ Finset.Ioc (-(γ₁ : ℤ)) γ₁ where
  toFun u := ⟨(γ₁ : ℤ) - (u.val : ℤ), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨((γ₁ : ℤ) - x.val).toNat, by
    have hx := Finset.mem_Ioc.mp x.property; omega⟩
  left_inv u := Fin.ext (by dsimp only; omega)
  right_inv x := Subtype.ext (by
    have hx := Finset.mem_Ioc.mp x.property; dsimp only; omega)

/-- `sampleSigningMask s` evaluates to the exact ideal Algorithm 7 mask law `signingMaskLaw`. -/
private theorem eval_sampleSigningMask (s : Level) :
    ProbComp.eval (sampleSigningMask s) = signingMaskLaw s.params (by cases s <;> decide) := by
  have hγ : 0 < s.params.γ₁ := by cases s <;> decide
  have hq : 2 * s.params.γ₁ < s.params.q := by cases s <;> decide
  have hn : s.params.n = 256 := by cases s <;> rfl
  have hpow : 2 ^ (s.params.γ₁.log2 + 1) = 2 * s.params.γ₁ := by cases s <;> decide
  set w := s.params.γ₁.log2 + 1
  have hne : Nonempty ↥(Finset.Ioc (-(s.params.γ₁ : ℤ)) s.params.γ₁) :=
    ⟨⟨0, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩⟩
  let e : BitString (s.params.ℓ * 256 * w) ≃
      (Fin s.params.ℓ → Fin s.params.n → Finset.Ioc (-(s.params.γ₁ : ℤ)) s.params.γ₁) :=
    (maskChunkEquiv s.params.ℓ s.params.γ₁.log2).trans <|
      Equiv.piCongrRight fun _ =>
        (Equiv.piCongrLeft' (fun _ => BitString w) (finCongr hn.symm)).trans <|
          Equiv.piCongrRight fun _ =>
            (BitString.equivFin w).trans (maskCoeffEquiv s.params.γ₁ w hpow)
  rw [signingMaskLaw_eq_map_Ioc s.params hγ hq, sampleSigningMask, ProbComp.eval_map,
    BitString.eval_sampleList, BitString.uniformList, PMF.map_comp,
    ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext bits
  funext i j
  change ((s.params.γ₁ : ℤ) - (BitString.lsbValue
      (((List.ofFn bits).drop (w * (256 * i.val + j.val))).take w) : ℤ) : ZMod 8380417) =
    ((e bits i (finCongr hn.symm j)).val : ZMod 8380417)
  have hslice : ((List.ofFn bits).drop (w * (256 * i.val + j.val))).take w =
      List.ofFn (maskChunkEquiv s.params.ℓ s.params.γ₁.log2 bits i j) := by
    have hi := i.isLt; have hj := j.isLt
    have hlen : (((List.ofFn bits).drop (w * (256 * i.val + j.val))).take w).length = w := by
      rw [List.length_take, List.length_drop, List.length_ofFn]
      have hge : w ≤ s.params.ℓ * 256 * w - w * (256 * i.val + j.val) := by
        have hmul : w * (256 * i.val + j.val) + w ≤ s.params.ℓ * 256 * w := by nlinarith
        omega
      exact Nat.min_eq_left hge
    refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun k hk _ => ?_
    have hk' : k < w := by simpa only [hlen] using hk
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, maskChunkEquiv,
      Equiv.coe_fn_mk]
    congr 1
  rw [hslice, BitString.lsbValue_ofFn]
  have hfin : (finCongr hn.symm).symm (finCongr hn.symm j) = j :=
    (finCongr hn.symm).symm_apply_apply j
  change ((s.params.γ₁ : ℤ) -
      ((BitString.equivFin w (maskChunkEquiv s.params.ℓ s.params.γ₁.log2 bits i j)).val : ℤ) :
        ZMod 8380417) =
    ((maskCoeffEquiv s.params.γ₁ w hpow (BitString.equivFin w
      (maskChunkEquiv s.params.ℓ s.params.γ₁.log2 bits i
        ((finCongr hn.symm).symm (finCongr hn.symm j))))).val : ZMod 8380417)
  rw [hfin]
  simp only [maskCoeffEquiv, Equiv.coe_fn_mk, Int.cast_sub, Int.cast_natCast]

private theorem sampleWithRatio_congr {β : Type*} (p : PMF β) {k₁ k₂ s₁ s₂ : ℕ}
    {h₁ : 0 < s₁} {h₂ : 0 < s₂} (hk : k₁ = k₂) (hs : s₁ = s₂) :
    PMF.sampleWithRatio p k₁ s₁ h₁ = PMF.sampleWithRatio p k₂ s₂ h₂ := by
  subst hk; subst hs; rfl

private theorem card_intervalVectors (s : Level) {lo hi : ℤ}
    (hlo : -(s.params.q : ℤ) < 2 * lo) (hhi : 2 * hi ≤ s.params.q) :
    (intervalVectors s.params lo hi).card = (hi + 1 - lo).toNat ^ (s.params.ℓ * s.params.n) := by
  have : NeZero s.params.q := ⟨by cases s <;> decide⟩
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod s.params.q) (Finset.Icc lo hi) := by
    intro a ha b hb h
    have eqLift (x : ℤ) (hx : x ∈ Finset.Icc lo hi) : (x : ZMod s.params.q).valMinAbs = x :=
      (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by
        obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hx
        exact ⟨by omega, by omega⟩⟩
    simpa only [eqLift a ha, eqLift b hb] using congrArg ZMod.valMinAbs h
  simp only [intervalVectors, Fintype.card_piFinset, Finset.card_image_of_injOn hinj,
    Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    Nat.mul_comm s.params.n s.params.ℓ]

private theorem mem_simulatedResponseSet_iff (s : Level) (z : Fin s.params.ℓ → Poly) :
    z ∈ simulatedResponseSet s.params ↔ ResponseShort s.params z := by
  have : NeZero s.params.q := ⟨by cases s <;> decide⟩
  have hq : 2 * s.params.γ₁ < 8380417 := by cases s <;> decide
  have hβ : s.params.β < s.params.γ₁ := by cases s <;> decide
  unfold ResponseShort
  simp only [simulatedResponseSet, intervalVectors, Fintype.mem_piFinset, Finset.mem_image,
    Finset.mem_Icc]
  dsimp only [Level.params] at hq hβ ⊢
  constructor
  · intro hz i j
    obtain ⟨x, ⟨hl, hu⟩, hx⟩ := hz i j
    have he : (z i j).valMinAbs = x :=
      (ZMod.valMinAbs_spec (z i j) x).2 ⟨hx.symm, ⟨by omega, by omega⟩⟩
    rw [he, abs_lt]
    exact ⟨by omega, by omega⟩
  · intro hz i j
    obtain ⟨hl, hu⟩ := abs_lt.mp (hz i j)
    exact ⟨(z i j).valMinAbs, ⟨by omega, by omega⟩, ZMod.coe_valMinAbs _⟩

/-- Filtering `sampleSigningMask s` by `ResponseShort` and running `finishSimulatedAttempt`
reproduces `simulateFreshSigningAttempt` with exact distributional equality. -/
private theorem eval_sampleSigningMask_simulatedAttempt (s : Level) (pk : MLDSA.PublicKey s.params)
    (c : Poly) :
    (ProbComp.eval (sampleSigningMask s)).map (fun z =>
      if ResponseShort s.params z then
        finishSimulatedAttempt s.params 13 (hintLimit s) pk c z
      else none) =
      simulateFreshSigningAttempt s.params 13 (hintLimit s) (by cases s <;> decide) pk c := by
  classical
  have hγ : 0 < s.params.γ₁ := by cases s <;> decide
  have hβ : s.params.β < s.params.γ₁ := by cases s <;> decide
  have hq : 2 * s.params.γ₁ < s.params.q := by cases s <;> decide
  have hsub : ∀ z ∈ simulatedResponseSet s.params, z - 0 ∈ signingMaskSet s.params := by
    intro z hz
    rw [sub_zero]
    simp only [signingMaskSet, simulatedResponseSet, intervalVectors, Fintype.mem_piFinset,
      Finset.mem_image, Finset.mem_Icc] at hz ⊢
    intro i j
    obtain ⟨x, ⟨hl, hu⟩, hx⟩ := hz i j
    exact ⟨x, ⟨by omega, by omega⟩, hx⟩
  have hmaskCard :
      (signingMaskSet s.params).card = (2 * s.params.γ₁) ^ (s.params.ℓ * s.params.n) := by
    rw [signingMaskSet, card_intervalVectors s (by omega) (by omega)]
    exact congrArg (· ^ (s.params.ℓ * s.params.n)) (by omega)
  have hrespCard : (simulatedResponseSet s.params).card =
      (2 * (s.params.γ₁ - s.params.β) - 1) ^ (s.params.ℓ * s.params.n) := by
    rw [simulatedResponseSet, card_intervalVectors s (by omega) (by omega)]
    exact congrArg (· ^ (s.params.ℓ * s.params.n)) (by omega)
  have hgate := PMF.shiftReject_eq_sampleWithRatio (hB := signingMaskSet_nonempty s.params hγ)
    hsub (simulatedResponseSet_nonempty s.params hβ)
  have hratio :
      PMF.sampleWithRatio
        (PMF.uniformOfFinset (simulatedResponseSet s.params)
          (simulatedResponseSet_nonempty s.params hβ))
        ((2 * (s.params.γ₁ - s.params.β) - 1) ^ (s.params.ℓ * s.params.n))
        ((2 * s.params.γ₁) ^ (s.params.ℓ * s.params.n))
        (pow_pos (by omega) _) =
      PMF.shiftReject (signingMaskSet s.params) (simulatedResponseSet s.params)
        (signingMaskSet_nonempty s.params hγ) 0 := by
    rw [hgate]
    exact sampleWithRatio_congr _ hrespCard.symm hmaskCard.symm
  unfold simulateFreshSigningAttempt
  dsimp only
  rw [hratio, PMF.shiftReject, eval_sampleSigningMask, signingMaskLaw, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun z => ?_)
  simp only [Function.comp_apply, add_zero]
  by_cases h1 : ResponseShort s.params z
  · have h2 : z ∈ simulatedResponseSet s.params := (mem_simulatedResponseSet_iff s z).mpr h1
    simp only [h1, h2, ↓reduceIte, Option.bind_some]
  · have h2 : z ∉ simulatedResponseSet s.params :=
      fun hm => h1 ((mem_simulatedResponseSet_iff s z).mp hm)
    simp only [h1, h2, ↓reduceIte, Option.bind_none]

/-- `sampleSigningMask s` is strict fair-coin PPT for every input encoding. -/
@[local fun_prop]
private theorem isPPTOn_sampleSigningMask (s : Level) {α : Type} (input : α ↪ List Bool) :
    IsPPTOn input (encPolyVec s.params.ℓ) (fun _ => sampleSigningMask s) := by
  let width := s.params.γ₁.log2 + 1
  have hcalc : ComputableInPolyTime
      (fun bits : List Bool =>
        (List.range s.params.ℓ).map fun i =>
          (List.range s.params.n).map fun j =>
            let u := BitString.lsbValue ((bits.drop (width * (256 * i + j))).take width)
            (((s.params.γ₁ : ℤ) - (u : ℤ)) % (8380417 : ℤ)).toNat)
      encBits encPolyVecResidues := by
    polytime
  have hraw : IsPPTOn input encPolyVecResidues
      (fun _ =>
        (fun bits : List Bool =>
          (List.range s.params.ℓ).map fun i =>
            (List.range s.params.n).map fun j =>
              let u := BitString.lsbValue ((bits.drop (width * (256 * i + j))).take width)
              (((s.params.γ₁ : ℤ) - (u : ℤ)) % (8380417 : ℤ)).toNat) <$>
          BitString.sampleList (s.params.ℓ * 256 * width)) :=
    (ComputableInPolyTime.sampleList
      (ComputableInPolyTime.const (s.params.ℓ * 256 * width))).map hcalc
  refine hraw.congr_enc id (fun _ => rfl) fun _ => ?_
  have hn : s.params.n = 256 := by cases s <;> rfl
  simp only [sampleSigningMask, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.map · _) (funext fun bits => ?_)
  rw [encPolyVec_eq_polyVecResidues]
  congr 1
  refine List.ext_getElem (by simp only [polyVecResidues, List.length_ofFn, List.length_map,
    List.length_range]) fun i hi _ => ?_
  have hil : i < s.params.ℓ := by simpa only [polyVecResidues, List.length_ofFn] using hi
  simp only [polyVecResidues, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  refine List.ext_getElem (by simp only [polyResidues, List.length_ofFn, List.length_map,
    List.length_range]) fun j hj _ => ?_
  have hjn : j < 256 := by simpa only [polyResidues, List.length_ofFn] using hj
  simp only [polyResidues, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  simpa only [Int.cast_sub, Int.cast_natCast, Nat.cast_ofNat] using
    (ZMod.toNat_emod_eq_val (m := 8380417) ((s.params.γ₁ : ℤ) -
      (BitString.lsbValue ((bits.drop (width * (256 * i + j))).take width) : ℤ))).symm

/-! ### External channel interface, word quantum forger, and internal attempt record -/

/-- External oracle channels of the certified ML-DSA public-pair controllers: the three quantum
device channels (`gate`, `query`, `measure`), commitment-digest installation into the shared
SHAKE256 table (`writeCommitment`), and 64-byte / 221-byte reads from the initial SHAKE256
stream (`read256_64`, `read256_221`). -/
inductive PublicPairOp where
  /-- Apply one elementary quantum gate to the retained device. -/
  | gate
  /-- Apply one coherent XOR query to the current shared XOFs. -/
  | query
  /-- Measure one wire of the retained quantum device. -/
  | measure
  /-- Install a terminal commitment digest into the shared SHAKE256 table. -/
  | writeCommitment
  /-- Read 64 bytes from the initial (base) SHAKE256 stream at a bit address. -/
  | read256_64
  /-- Read 221 bytes from the initial (base) SHAKE256 stream at a bit address. -/
  | read256_221
  deriving DecidableEq

instance : Fintype PublicPairOp where
  elems := {.gate, .query, .measure, .writeCommitment, .read256_64, .read256_221}
  complete op := by cases op <;> simp

/-- A word-level adaptive quantum signing forger: receives the rounded FIPS 204 public-key bytes
and calls the persistent quantum device (`DeviceOperation`) and classical signing channel (`Unit`)
as a `FunctionOracleComp`. -/
abbrev WordQuantumForger := List Byte → FunctionOracleComp (DeviceOperation ⊕ Unit) Forgery

/-- Output encoding of `publicPairSigningController`: framed `encForgery` followed by the
chronological list of `TerminalSigningWrite s`. -/
abbrev encPublicPairSigningOutput (s : Level) :
    (Forgery × List (TerminalSigningWrite s)) ↪ List Bool :=
  encProd encForgery (encList (encTerminalSigningWrite s))

/-- All-zero initial quantum device state of width `width` with trivial reference and service
state, matching `QuantumSigningForger.initialDevice`. -/
@[expose] noncomputable def initialQuantumDevice (width : ℕ) : DeviceState width Unit Unit :=
  ⟨pureState (ket ((fun _ => false), ())), isDensityMatrix_pureState (norm_ket _), ()⟩

/-- Interpret a word-level quantum signing forger as a typed `QuantumSigningForger` at register
widths `(addressBits, responseBytes, workQubits)`. Canonical device words invoke the typed device
channels, canonical `encSigningQuery` words invoke classical signing and return `encSigningReply`,
and malformed words receive `[]` without invoking either oracle. -/
@[expose] noncomputable def WordQuantumForger.toQuantumSigningForger
    (addressBits responseBytes workQubits : ℕ) (A : WordQuantumForger) : QuantumSigningForger where
  addressBits := addressBits
  responseBytes := responseBytes
  workQubits := workQubits
  program pk :=
    let width := addressBits + 2 + 8 * responseBytes + workQubits
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (fun req : (DeviceOperation ⊕ Unit) × List Bool =>
          match req.1 with
          | .inl op =>
            match (DeviceRequest.codec width Empty).decodeQuery (.inl op, req.2) with
            | some cmd => ProbOracleComp.query (Sum.inl cmd)
            | none => pure []
          | .inr () =>
            match decSigningQuery.decode req.2 with
            | some q => encSigningReply <$> ProbOracleComp.query (Sum.inr q)
            | none => pure []))
      (A pk)

/-- Plain terminating outcome of one simulated signing attempt: commitment high-order point,
fresh digest, and optional encoded signature. -/
private structure TerminalData (s : Level) where
  point : Fin s.params.k → Fin 256 → ℤ
  digest : FixedBytes (digestBytes s)
  reply : Option (List Byte)

private enc_structure encTerminalData (s : Level) : TerminalData s where
  point : (encIntVec s.params.k), digest : (encFixedBytes (digestBytes s)),
  reply : encSigningReply

private def defaultTerminalData (s : Level) : TerminalData s :=
  ⟨fun _ _ => 0, fun _ => 0, none⟩

private def TerminalData.Bounded (s : Level) (td : TerminalData s) : Prop :=
  (∀ i j, 0 ≤ td.point i j ∧ td.point i j < ((s.params.q - 1) / (2 * s.params.γ₂) : ℕ)) ∧
    ∀ sig, td.reply = some sig → sig.length = signatureBytes s

private theorem length_encIntVec_bounded (s : Level) (w : Fin s.params.k → Fin 256 → ℤ)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j < ((s.params.q - 1) / (2 * s.params.γ₂) : ℕ)) :
    (encIntVec s.params.k w).length ≤ s.params.k * (2 * (256 * (2 * 8 + 1)) + 1) := by
  have hmax : (s.params.q - 1) / (2 * s.params.γ₂) ≤ 64 := by cases s <;> decide
  rw [encIntVec, encFinFn_apply]
  refine length_encList_le_mul _ (by simp only [List.length_ofFn, le_refl]) fun row hrow => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
  rw [encFinFn_apply]
  refine length_encList_le_mul _ (by simp only [List.length_ofFn, le_refl]) fun z hz => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
  have ⟨h0, hlt⟩ := hw i j
  rw [length_encIntBin]
  have hnat : (w i j).natAbs < 2 ^ 7 := by omega
  have hsize : (w i j).natAbs.size ≤ 7 := Nat.size_le.mpr hnat
  omega

private theorem length_encFixedBytes_le (n : ℕ) (v : FixedBytes n) :
    (encFixedBytes n v).length ≤ n * (2 * 8 + 1) := by
  rw [encFixedBytes, encFinFn_apply]
  refine length_encList_le_mul _ (by simp only [List.length_ofFn, le_refl]) fun b _ => ?_
  simp only [Keccak.encByteLE, Function.Embedding.coeFn_mk, Keccak.byteBitsLE,
    BitString.length_lowBits, le_refl]

private theorem length_encByteStringLE_le (bs : List Byte) :
    (Keccak.encByteStringLE bs).length ≤ bs.length * (2 * 8 + 1) :=
  length_encList_le_mul _ le_rfl fun b _ => by
    simp only [Keccak.encByteLE, Function.Embedding.coeFn_mk, Keccak.byteBitsLE,
      BitString.length_lowBits, le_refl]

private def terminalDataBound (s : Level) : ℕ :=
  2 * (s.params.k * (2 * (256 * (2 * 8 + 1)) + 1)) +
    2 * (digestBytes s * (2 * 8 + 1)) +
    (1 + signatureBytes s * (2 * 8 + 1)) + 8

private theorem length_encTerminalData_le {s : Level} {td : TerminalData s}
    (h : td.Bounded) : (encTerminalData s td).length ≤ terminalDataBound s := by
  have hpt := length_encIntVec_bounded s td.point h.1
  have hdig := length_encFixedBytes_le (digestBytes s) td.digest
  have hrep : (encSigningReply td.reply).length ≤ 1 + signatureBytes s * (2 * 8 + 1) := by
    cases hr : td.reply with
    | none => simp [encSigningReply]
    | some sig =>
      have hlen := h.2 sig hr
      have hbs := length_encByteStringLE_le sig
      rw [hlen] at hbs
      simp only [encSigningReply, encSilentOption_some, List.length_cons]
      omega
  rw [encTerminalData_apply]
  unfold terminalDataBound
  dsimp only [Level.params] at hpt ⊢
  enc_len [hpt, hdig, hrep]

/-! ### Certified controllers (`publicPairSigningController` and `publicPairWitnessController`) -/

private def read256_64_prog (addr : List Bool) : FunctionOracleComp PublicPairOp (List Byte) :=
  bitsToBytesLE 64 <$> (List.take 512 <$> ProbOracleComp.query (.read256_64, addr))

private theorem isOraclePPTOn_read256_64_prog :
    IsOraclePPTOn encBits Keccak.encByteStringLE read256_64_prog := by
  unfold read256_64_prog
  exact (IsOraclePPTOn.query_take PublicPairOp.read256_64 .id'
      (ComputableInPolyTime.const 512)).map
    (computableInPolyTime_bitsToBytesLE (ComputableInPolyTime.const 64) .id')

private def read256_221_prog (addr : List Bool) : FunctionOracleComp PublicPairOp (List Byte) :=
  bitsToBytesLE 221 <$> (List.take 1768 <$> ProbOracleComp.query (.read256_221, addr))

private theorem isOraclePPTOn_read256_221_prog :
    IsOraclePPTOn encBits Keccak.encByteStringLE read256_221_prog := by
  unfold read256_221_prog
  exact (IsOraclePPTOn.query_take PublicPairOp.read256_221 .id'
      (ComputableInPolyTime.const 1768)).map
    (computableInPolyTime_bitsToBytesLE (ComputableInPolyTime.const 221) .id')

private def writeCommitment_prog (s : Level) (addr : List Bool) (d : FixedBytes (digestBytes s)) :
    FunctionOracleComp PublicPairOp (List Bool) :=
  List.take 0 <$> ProbOracleComp.query
    (.writeCommitment, encProd encBits (encFixedBytes (digestBytes s)) (addr, d))

private theorem isOraclePPTOn_writeCommitment_prog (s : Level) :
    IsOraclePPTOn (encProd encBits (encFixedBytes (digestBytes s))) encBits
      (fun p => writeCommitment_prog s p.1 p.2) := by
  unfold writeCommitment_prog
  have hreq : ComputableInPolyTime
      (fun p : List Bool × FixedBytes (digestBytes s) =>
        encProd encBits (encFixedBytes (digestBytes s)) (p.1, p.2))
      (encProd encBits (encFixedBytes (digestBytes s))) encBits :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  exact IsOraclePPTOn.query_take PublicPairOp.writeCommitment hreq
    (ComputableInPolyTime.const 0)

private noncomputable def finishPublicDraw (s : Level) (inp : PublicPairInput s)
    (d : FixedBytes (digestBytes s)) (ballBytes : List Byte) (y : Fin s.params.ℓ → Poly) :
    Option (TerminalData s) :=
  match sampleInBallBytes s ballBytes with
  | none => some ⟨highBitsVec s.params (moduleSISMap inp.pair.A y), d, none⟩
  | some c =>
    (if ResponseShort s.params y then
      (finishSimulatedAttempt s.params 13 (hintLimit s) inp.pair c y).map fun tr =>
        (tr.commitment, encodeSignature s ⟨d.toList, tr.signature.z, tr.signature.h⟩)
    else none).map fun p => ⟨p.1, d, some p.2⟩

private theorem finishPublicDraw_bounded (s : Level) (inp : PublicPairInput s)
    (d : FixedBytes (digestBytes s)) (ballBytes : List Byte) (y : Fin s.params.ℓ → Poly)
    {td : TerminalData s} (htd : finishPublicDraw s inp d ballBytes y = some td) :
    td.Bounded := by
  have hγ : 0 < s.params.γ₂ := s.valid.γ₂_pos
  have hdvd : 2 * s.params.γ₂ ∣ s.params.q - 1 := s.valid.two_mul_γ₂_dvd
  have hq : 1 < s.params.q := s.valid.one_lt_q
  unfold finishPublicDraw at htd
  cases hball : sampleInBallBytes s ballBytes with
  | none =>
    simp only [hball, Option.some.injEq] at htd
    subst htd
    exact ⟨fun i j => ⟨highBits_nonneg hγ _, highBits_lt hγ hdvd hq _⟩, by simp⟩
  | some c =>
    simp only [hball] at htd
    by_cases hshort : ResponseShort s.params y
    · simp only [hshort, ↓reduceIte, Option.map_eq_some_iff] at htd
      obtain ⟨⟨w, sig⟩, ⟨tr, hfin, hpair⟩, rfl⟩ := htd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have htr : tr.commitment = highBitsVec s.params (verifierCommitment s.params inp.pair y c) ∧
          hintWeight s.params tr.signature.h ≤ hintLimit s := by
        unfold finishSimulatedAttempt at hfin
        simp only [guard, Option.bind_eq_bind, Option.pure_def] at hfin
        by_cases h1 : LowBitsShort s.params (verifierCommitment s.params inp.pair y c)
        · simp only [h1, ↓reduceIte, Option.bind_some] at hfin
          by_cases h2 :
              LowProductShort s.params
                (fun i => negacyclicMul c (publicKeyLowPart s.params 13 inp.pair i)) ∧
              hintWeight s.params
                (fun i => makeHintVec s.params.q s.params.γ₂
                  (-(negacyclicMul c (publicKeyLowPart s.params 13 inp.pair i)))
                  (verifierCommitment s.params inp.pair y c i +
                    negacyclicMul c (publicKeyLowPart s.params 13 inp.pair i))) ≤ hintLimit s
          · simp only [h2, and_self, ↓reduceIte, Option.bind_some, Option.some.injEq] at hfin
            obtain rfl := hfin
            exact ⟨rfl, h2.2⟩
          · simp only [h2, ↓reduceIte] at hfin
            cases hfin
        · simp only [h1, ↓reduceIte] at hfin
          cases hfin
      refine ⟨fun i j => ?_, fun sig' hsig => ?_⟩
      · rw [htr.1]
        exact ⟨highBits_nonneg hγ _, highBits_lt hγ hdvd hq _⟩
      · obtain rfl := Option.some.inj hsig
        exact length_encodeSignature s _ (FixedBytes.length_toList d) htr.2
    · simp [hshort] at htd

private theorem computableInPolyTime_finishPublicDraw (s : Level) :
    ComputableInPolyTime
      (fun x : ((PublicPairInput s × FixedBytes (digestBytes s)) × List Byte) ×
          (Fin s.params.ℓ → Poly) =>
        finishPublicDraw s x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd (encPublicPairInput s) (encFixedBytes (digestBytes s)))
          Keccak.encByteStringLE)
        (encPolyVec s.params.ℓ))
      (encSilentOption (encTerminalData s)) := by
  let encX := encProd (encProd (encProd (encPublicPairInput s) (encFixedBytes (digestBytes s)))
      Keccak.encByteStringLE) (encPolyVec s.params.ℓ)
  have hball : ComputableInPolyTime
      (fun x : ((PublicPairInput s × FixedBytes (digestBytes s)) × List Byte) ×
          (Fin s.params.ℓ → Poly) =>
        sampleInBallBytes s x.1.2)
      encX (encSilentOption encPoly) :=
    computableInPolyTime_sampleInBallBytes s (by realize_ppt)
  have hnone : ComputableInPolyTime
      (fun x : ((PublicPairInput s × FixedBytes (digestBytes s)) × List Byte) ×
          (Fin s.params.ℓ → Poly) =>
        (some ⟨highBitsVec s.params (moduleSISMap x.1.1.1.pair.A x.2), x.1.1.2, none⟩ :
          Option (TerminalData s)))
      encX (encSilentOption (encTerminalData s)) := by
    have hpt : ComputableInPolyTime
        (fun x : ((PublicPairInput s × FixedBytes (digestBytes s)) × List Byte) ×
            (Fin s.params.ℓ → Poly) =>
          highBitsVec s.params (moduleSISMap x.1.1.1.pair.A x.2))
        encX (encIntVec s.params.k) :=
      computableInPolyTime_highBitsModuleSIS s (by realize_ppt) (by realize_ppt)
    have _ := hpt
    realize_ppt
  let someBody (x : ((PublicPairInput s × FixedBytes (digestBytes s)) × List Byte) ×
      (Fin s.params.ℓ → Poly)) (c : Poly) : Option (TerminalData s) :=
    (if ResponseShort s.params x.2 then
      (finishSimulatedAttempt s.params 13 (hintLimit s) x.1.1.1.pair c x.2).map fun tr =>
        (tr.commitment, encodeSignature s ⟨x.1.1.2.toList, tr.signature.z, tr.signature.h⟩)
    else none).elim none fun q => some (TerminalData.mk q.1 x.1.1.2 (some q.2))
  have hsome : ComputableInPolyTime (fun p => someBody p.1 p.2)
      (encProd encX encPoly) (encSilentOption (encTerminalData s)) := by
    have hsim := computableInPolyTime_simulateAttempt s
      (input := encProd encX encPoly)
      (inp := fun p => p.1.1.1.1) (d := fun p => p.1.1.1.2)
      (c := fun p => p.2) (z := fun p => p.1.2)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    have hmk : ComputableInPolyTime
        (fun r : ((((PublicPairInput s × FixedBytes (digestBytes s)) × List Byte) ×
            (Fin s.params.ℓ → Poly)) × Poly) × ((Fin s.params.k → Fin 256 → ℤ) × List Byte) =>
          (some (TerminalData.mk r.2.1 r.1.1.1.1.2 (some r.2.2)) : Option (TerminalData s)))
        (encProd (encProd encX encPoly) (encProd (encIntVec s.params.k) Keccak.encByteStringLE))
        (encSilentOption (encTerminalData s)) :=
      (ComputableInPolyTime.optionSome (encTerminalData s)).comp
        (encTerminalData_mk_polyTime s (by realize_ppt) (by realize_ppt)
          ((ComputableInPolyTime.optionSome Keccak.encByteStringLE).comp (by realize_ppt)))
    exact hsim.optionElimWithInput (ComputableInPolyTime.const none) hmk
  refine (hball.optionElimWithInput hnone hsome).of_enc_eq fun x => ?_
  unfold finishPublicDraw
  cases sampleInBallBytes s x.1.2 with
  | none => rfl
  | some c =>
    simp only [Option.elim_some, someBody]
    cases (if ResponseShort s.params x.2 then
      (finishSimulatedAttempt s.params 13 (hintLimit s) x.1.1.1.pair c x.2).map fun tr =>
        (tr.commitment, encodeSignature s ⟨x.1.1.2.toList, tr.signature.z, tr.signature.h⟩)
    else none) <;> rfl

private noncomputable def publicDrawProgram (s : Level) (inp : PublicPairInput s) :
    FunctionOracleComp PublicPairOp (Option (TerminalData s)) := do
  let d ← ProbOracleComp.sample (sampleDigest s)
  let ballBytes ← read256_221_prog (Keccak.bytesToBitsLE d.toList)
  finishPublicDraw s inp d ballBytes <$> ProbOracleComp.sample (sampleSigningMask s)

private theorem publicDrawProgram_support_bounded (s : Level) (inp : PublicPairInput s)
    {td : TerminalData s} (h : some td ∈ OracleComp.support (publicDrawProgram s inp)) :
    td.Bounded := by
  simp only [publicDrawProgram, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
    OracleComp.mem_supportWith_map_iff] at h
  obtain ⟨d, _, ballBytes, _, y, _, heq⟩ := h
  exact finishPublicDraw_bounded s inp d ballBytes y heq

private theorem isOraclePPTOn_publicDrawProgram (s : Level) :
    IsOraclePPTOn (encPublicPairInput s) (encSilentOption (encTerminalData s))
      (publicDrawProgram s) := by
  have hd : IsOraclePPTOn (Operation := PublicPairOp)
      (encPublicPairInput s) (encFixedBytes (digestBytes s))
      (fun _ => ProbOracleComp.sample (sampleDigest s)) :=
    (isPPTOn_sampleDigest s (encPublicPairInput s)).isOraclePPTOn
  have hread : IsOraclePPTOn (encProd (encPublicPairInput s) (encFixedBytes (digestBytes s)))
      Keccak.encByteStringLE
      (fun p => read256_221_prog (Keccak.bytesToBitsLE p.2.toList)) :=
    isOraclePPTOn_read256_221_prog.preprocess
      (computableInPolyTime_bytesToBitsLE
        ((ComputableInPolyTime.snd _ _).of_enc_eq fun _ => rfl))
  have hy : IsOraclePPTOn (Operation := PublicPairOp)
      (encProd (encProd (encPublicPairInput s) (encFixedBytes (digestBytes s)))
        Keccak.encByteStringLE)
      (encPolyVec s.params.ℓ)
      (fun _ => ProbOracleComp.sample (sampleSigningMask s)) :=
    (isPPTOn_sampleSigningMask s _).isOraclePPTOn
  unfold publicDrawProgram
  refine hd.bind_with (hread.bind_with ?_)
  exact hy.map_with (f := fun p y => finishPublicDraw s p.1.1 p.1.2 p.2 y)
    (computableInPolyTime_finishPublicDraw s)

@[irreducible] private def signingAttemptLimit : ℕ := 814

private theorem signingAttemptLimit_eq : signingAttemptLimit = 814 := by
  unfold signingAttemptLimit; rfl

private theorem computableInPolyTime_signingAttemptLimit {α : Type} (input : α ↪ List Bool) :
    ComputableInPolyTime (fun _ => signingAttemptLimit) input encUnary :=
  (by realize_ppt : ComputableInPolyTime (fun _ : α => 20 * 40 + 14) input encUnary).of_enc_eq
    fun _ => congrArg encUnary (by rw [signingAttemptLimit_eq])

private noncomputable def publicDrawStep (s : Level) (inp : PublicPairInput s)
    (acc : Option (TerminalData s)) :
    FunctionOracleComp PublicPairOp (Option (TerminalData s)) :=
  if acc.isSome then pure acc else publicDrawProgram s inp

private noncomputable def publicDrawLoop (s : Level) (inp : PublicPairInput s) :
    FunctionOracleComp PublicPairOp (Option (TerminalData s)) :=
  OracleComp.iterate signingAttemptLimit (publicDrawStep s inp) none

private theorem publicDrawLoop_spec (s : Level) :
    IsOraclePPTOn (encPublicPairInput s) (encSilentOption (encTerminalData s))
        (publicDrawLoop s) ∧
      ∀ inp, ∀ acc ∈ OracleComp.support (publicDrawLoop s inp),
        ∀ td, acc = some td → td.Bounded := by
  have hstep : IsOraclePPTOn
      (encProd (encPublicPairInput s) (encSilentOption (encTerminalData s)))
      (encSilentOption (encTerminalData s))
      (fun p => publicDrawStep s p.1 p.2) := by
    unfold publicDrawStep
    exact IsOraclePPTOn.cond (by realize_ppt)
      ((ComputableInPolyTime.snd _ _).isPPTOn.isOraclePPTOn (Operation := PublicPairOp))
      ((isOraclePPTOn_publicDrawProgram s).preprocess (ComputableInPolyTime.fst _ _))
  refine IsOraclePPTOn.iterateWith_spec
    (computableInPolyTime_signingAttemptLimit _) (ComputableInPolyTime.const none) hstep
    (fun _ _ acc => ∀ td, acc = some td → td.Bounded)
    (fun _ _ h => nomatch h)
    (fun inp _ acc _ hacc next hnext => ?_)
    (.const (terminalDataBound s + 1))
    (fun _ _ acc _ hacc => by
      cases acc with
      | none => simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
      | some td =>
        simp only [encSilentOption_some, List.length_cons]
        exact Nat.add_le_add_right (length_encTerminalData_le (hacc td rfl)) 1)
  unfold publicDrawStep at hnext
  split_ifs at hnext with hsome
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
    exact hacc
  · intro td htd
    subst htd
    exact publicDrawProgram_support_bounded s inp hnext

private noncomputable def publicSigningCall (s : Level) (caller : PublicPairInput s × List Byte)
    (q : SigningQuery) (revWrites : List (TerminalSigningWrite s)) :
    FunctionOracleComp PublicPairOp (List Bool × List (TerminalSigningWrite s)) :=
  if 255 < q.context.length then
    pure (encSigningReply none, revWrites)
  else do
    let repAddr := representativeInput caller.2 (formatMessage q.message q.context)
    let baseRep ← read256_64_prog repAddr
    let μ := Keccak.bytesToBitsLE (readWithRevWrites revWrites repAddr 64 baseRep)
    let res ← publicDrawLoop s caller.1
    if res.isSome then
      let td := res.getD (defaultTerminalData s)
      let addr := commitmentInput s td.point μ
      let _ ← writeCommitment_prog s addr td.digest
      pure (encSigningReply td.reply, ⟨q, td.point, addr, td.digest, td.reply⟩ :: revWrites)
    else
      pure (encSigningReply none, revWrites)

private noncomputable def publicSigningHandler (s : Level)
    (caller : PublicPairInput s × List Byte)
    (req : (DeviceOperation ⊕ Unit) × List Bool)
    (revWrites : List (TerminalSigningWrite s)) :
    FunctionOracleComp PublicPairOp (List Bool × List (TerminalSigningWrite s)) :=
  match req.1 with
  | .inl .gate => (·, revWrites) <$> (List.take 0 <$> ProbOracleComp.query (.gate, req.2))
  | .inl .query => (·, revWrites) <$> (List.take 0 <$> ProbOracleComp.query (.query, req.2))
  | .inl .measure => (·, revWrites) <$> (List.take 1 <$> ProbOracleComp.query (.measure, req.2))
  | .inr () =>
    if (decSigningQuery.decode req.2).isSome then
      publicSigningCall s caller ((decSigningQuery.decode req.2).getD ⟨[], []⟩) revWrites
    else
      pure ([], revWrites)

private theorem isOraclePPTOn_publicSigningCall (s : Level) :
    IsOraclePPTOn
      (encProd (encProd (encPublicPairInput s) Keccak.encByteStringLE)
        (encProd encSigningQuery (encList (encTerminalSigningWrite s))))
      (encProd encBits (encList (encTerminalSigningWrite s)))
      (fun x => publicSigningCall s x.1 x.2.1 x.2.2) := by
  let encIn := encProd (encProd (encPublicPairInput s) Keccak.encByteStringLE)
    (encProd encSigningQuery (encList (encTerminalSigningWrite s)))
  let encOut := encProd encBits (encList (encTerminalSigningWrite s))
  have hcond : ComputableInPolyTime
      (fun x : (PublicPairInput s × List Byte) × SigningQuery × List (TerminalSigningWrite s) =>
        decide (255 < x.2.1.context.length))
      encIn encBool := by realize_ppt
  have hrej : IsOraclePPTOn (Operation := PublicPairOp) encIn encOut
      (fun x => pure (encSigningReply none, x.2.2)) :=
    (by realize_ppt : ComputableInPolyTime
      (fun x : (PublicPairInput s × List Byte) × SigningQuery × List (TerminalSigningWrite s) =>
        (encSigningReply none, x.2.2)) encIn encOut).isPPTOn.isOraclePPTOn
  have hrepAddr : ComputableInPolyTime
      (fun x : (PublicPairInput s × List Byte) × SigningQuery × List (TerminalSigningWrite s) =>
        representativeInput x.1.2 (formatMessage x.2.1.message x.2.1.context))
      encIn encBits := by realize_ppt
  have hread : IsOraclePPTOn encIn Keccak.encByteStringLE
      (fun x => read256_64_prog
        (representativeInput x.1.2 (formatMessage x.2.1.message x.2.1.context))) :=
    isOraclePPTOn_read256_64_prog.preprocess hrepAddr
  have hloop : IsOraclePPTOn (encProd encIn Keccak.encByteStringLE)
      (encSilentOption (encTerminalData s))
      (fun p => publicDrawLoop s p.1.1.1) :=
    (publicDrawLoop_spec s).1.preprocess (by realize_ppt)
  let encSt := encProd (encProd encIn Keccak.encByteStringLE)
    (encSilentOption (encTerminalData s))
  have htd : ComputableInPolyTime
      (fun p : (((PublicPairInput s × List Byte) × SigningQuery × List (TerminalSigningWrite s)) ×
          List Byte) × Option (TerminalData s) =>
        p.2.getD (defaultTerminalData s))
      encSt (encTerminalData s) := by
    have hopt : ComputableInPolyTime
        (fun p : (((PublicPairInput s × List Byte) × SigningQuery × List (TerminalSigningWrite s)) ×
            List Byte) × Option (TerminalData s) => p.2)
        encSt (encSilentOption (encTerminalData s)) := by realize_ppt
    refine (hopt.optionElimWithInput (ComputableInPolyTime.const (defaultTerminalData s))
      (ComputableInPolyTime.snd _ _)).of_enc_eq fun p => by cases p.2 <;> rfl
  have hμ : ComputableInPolyTime
      (fun p : (((PublicPairInput s × List Byte) × SigningQuery × List (TerminalSigningWrite s)) ×
          List Byte) × Option (TerminalData s) =>
        Keccak.bytesToBitsLE (readWithRevWrites p.1.1.2.2
          (representativeInput p.1.1.1.2 (formatMessage p.1.1.2.1.message p.1.1.2.1.context))
          64 p.1.2))
      encSt encBits := by realize_ppt
  have haddr : ComputableInPolyTime
      (fun p : (((PublicPairInput s × List Byte) × SigningQuery × List (TerminalSigningWrite s)) ×
          List Byte) × Option (TerminalData s) =>
        commitmentInput s (p.2.getD (defaultTerminalData s)).point
          (Keccak.bytesToBitsLE (readWithRevWrites p.1.1.2.2
            (representativeInput p.1.1.1.2 (formatMessage p.1.1.2.1.message p.1.1.2.1.context))
            64 p.1.2)))
      encSt encBits :=
    computableInPolyTime_commitmentInput s
      (encTerminalData_point_polyTime s htd) hμ
  have hdig : ComputableInPolyTime
      (fun p : (((PublicPairInput s × List Byte) × SigningQuery × List (TerminalSigningWrite s)) ×
          List Byte) × Option (TerminalData s) =>
        (p.2.getD (defaultTerminalData s)).digest)
      encSt (encFixedBytes (digestBytes s)) :=
    encTerminalData_digest_polyTime s htd
  have hrepBits : ComputableInPolyTime
      (fun p : (((PublicPairInput s × List Byte) × SigningQuery × List (TerminalSigningWrite s)) ×
          List Byte) × Option (TerminalData s) =>
        encSigningReply (p.2.getD (defaultTerminalData s)).reply)
      encSt encBits :=
    (encTerminalData_reply_polyTime s htd).of_enc_eq fun _ => rfl
  have hwrite : IsOraclePPTOn encSt encBits
      (fun p => writeCommitment_prog s
        (commitmentInput s (p.2.getD (defaultTerminalData s)).point
          (Keccak.bytesToBitsLE (readWithRevWrites p.1.1.2.2
            (representativeInput p.1.1.1.2 (formatMessage p.1.1.2.1.message p.1.1.2.1.context))
            64 p.1.2)))
        (p.2.getD (defaultTerminalData s)).digest) :=
    (isOraclePPTOn_writeCommitment_prog s).preprocess (haddr.prod hdig)
  have hsomeOut : ComputableInPolyTime
      (fun p : (((PublicPairInput s × List Byte) × SigningQuery × List (TerminalSigningWrite s)) ×
          List Byte) × Option (TerminalData s) =>
        let td := p.2.getD (defaultTerminalData s)
        let addr := commitmentInput s td.point
          (Keccak.bytesToBitsLE (readWithRevWrites p.1.1.2.2
            (representativeInput p.1.1.1.2 (formatMessage p.1.1.2.1.message p.1.1.2.1.context))
            64 p.1.2))
        (encSigningReply td.reply,
          (⟨p.1.1.2.1, td.point, addr, td.digest, td.reply⟩ : TerminalSigningWrite s) ::
            p.1.1.2.2))
      encSt encOut := by
    have hpt := encTerminalData_point_polyTime s htd
    have hrep := encTerminalData_reply_polyTime s htd
    have _ := hpt
    have _ := haddr
    have _ := hdig
    have _ := hrep
    have _ := hrepBits
    realize_ppt
  have hsome : IsOraclePPTOn encSt encOut
      (fun p => do
        let td := p.2.getD (defaultTerminalData s)
        let addr := commitmentInput s td.point
          (Keccak.bytesToBitsLE (readWithRevWrites p.1.1.2.2
            (representativeInput p.1.1.1.2 (formatMessage p.1.1.2.1.message p.1.1.2.1.context))
            64 p.1.2))
        let _ ← writeCommitment_prog s addr td.digest
        pure (encSigningReply td.reply,
          (⟨p.1.1.2.1, td.point, addr, td.digest, td.reply⟩ : TerminalSigningWrite s) ::
            p.1.1.2.2)) :=
    hwrite.bind_with
      ((hsomeOut.comp (ComputableInPolyTime.fst encSt encBits)).isPPTOn.isOraclePPTOn
        (Operation := PublicPairOp))
  have hnone : IsOraclePPTOn (Operation := PublicPairOp) encSt encOut
      (fun p => pure (encSigningReply none, p.1.1.2.2)) :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : (((PublicPairInput s × List Byte) × SigningQuery × List (TerminalSigningWrite s)) ×
          List Byte) × Option (TerminalData s) =>
        (encSigningReply none, p.1.1.2.2)) encSt encOut).isPPTOn.isOraclePPTOn
  unfold publicSigningCall
  exact IsOraclePPTOn.ite hcond hrej
    (hread.bind_with (hloop.bind_with (IsOraclePPTOn.cond (by realize_ppt) hsome hnone)))

private theorem isOraclePPTOn_publicSigningHandler (s : Level) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encPublicPairInput s) Keccak.encByteStringLE)
        (encFinite (DeviceOperation ⊕ Unit)) (encList (encTerminalSigningWrite s)))
      (encProd encBits (encList (encTerminalSigningWrite s)))
      (fun ⟨caller, req, revWrites⟩ => publicSigningHandler s caller req revWrites) := by
  let encC := encProd (encPublicPairInput s) Keccak.encByteStringLE
  let encW := encList (encTerminalSigningWrite s)
  let encH := encHandlerCall encC (encFinite (DeviceOperation ⊕ Unit)) encW
  let encOut := encProd encBits encW
  have htag : ComputableInPolyTime
      (fun x : (PublicPairInput s × List Byte) × ((DeviceOperation ⊕ Unit) × List Bool) ×
          List (TerminalSigningWrite s) => x.2.1.1)
      encH (encFinite (DeviceOperation ⊕ Unit)) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.snd _ _))
  have hword : ComputableInPolyTime
      (fun x : (PublicPairInput s × List Byte) × ((DeviceOperation ⊕ Unit) × List Bool) ×
          List (TerminalSigningWrite s) => x.2.1.2)
      encH encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.snd _ _))
  have hlog : ComputableInPolyTime
      (fun x : (PublicPairInput s × List Byte) × ((DeviceOperation ⊕ Unit) × List Bool) ×
          List (TerminalSigningWrite s) => x.2.2)
      encH encW :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hcaller : ComputableInPolyTime
      (fun x : (PublicPairInput s × List Byte) × ((DeviceOperation ⊕ Unit) × List Bool) ×
          List (TerminalSigningWrite s) => x.1)
      encH encC :=
    ComputableInPolyTime.fst _ _
  let branch (choice : DeviceOperation ⊕ Unit)
      (x : (PublicPairInput s × List Byte) × ((DeviceOperation ⊕ Unit) × List Bool) ×
        List (TerminalSigningWrite s)) :
      FunctionOracleComp PublicPairOp (List Bool × List (TerminalSigningWrite s)) :=
    match choice with
    | .inl .gate => (·, x.2.2) <$> (List.take 0 <$> ProbOracleComp.query (.gate, x.2.1.2))
    | .inl .query => (·, x.2.2) <$> (List.take 0 <$> ProbOracleComp.query (.query, x.2.1.2))
    | .inl .measure => (·, x.2.2) <$> (List.take 1 <$> ProbOracleComp.query (.measure, x.2.1.2))
    | .inr () =>
      if (decSigningQuery.decode x.2.1.2).isSome then
        publicSigningCall s x.1 ((decSigningQuery.decode x.2.1.2).getD ⟨[], []⟩) x.2.2
      else
        pure ([], x.2.2)
  have hcases : IsOraclePPTOn encH encOut (fun x => branch x.2.1.1 x) := by
    refine IsOraclePPTOn.finite_cases (Operation := PublicPairOp) htag fun choice => ?_
    rcases choice with op | ⟨⟩
    · cases op with
      | gate =>
        exact ((IsOraclePPTOn.query_take PublicPairOp.gate hword
            (ComputableInPolyTime.const 0)).map_with
          ((ComputableInPolyTime.snd _ _).prod (hlog.comp (ComputableInPolyTime.fst _ _))))
      | query =>
        exact ((IsOraclePPTOn.query_take PublicPairOp.query hword
            (ComputableInPolyTime.const 0)).map_with
          ((ComputableInPolyTime.snd _ _).prod (hlog.comp (ComputableInPolyTime.fst _ _))))
      | measure =>
        exact ((IsOraclePPTOn.query_take PublicPairOp.measure hword
            (ComputableInPolyTime.const 1)).map_with
          ((ComputableInPolyTime.snd _ _).prod (hlog.comp (ComputableInPolyTime.fst _ _))))
    · have hdec : ComputableInPolyTime
          (fun x : (PublicPairInput s × List Byte) × ((DeviceOperation ⊕ Unit) × List Bool) ×
              List (TerminalSigningWrite s) => decSigningQuery.decode x.2.1.2)
          encH (encSilentOption encSigningQuery) :=
        decSigningQuery.computable.comp hword
      have hq : ComputableInPolyTime
          (fun x : (PublicPairInput s × List Byte) × ((DeviceOperation ⊕ Unit) × List Bool) ×
              List (TerminalSigningWrite s) => (decSigningQuery.decode x.2.1.2).getD ⟨[], []⟩)
          encH encSigningQuery := by
        refine (hdec.optionElimWithInput (ComputableInPolyTime.const (⟨[], []⟩ : SigningQuery))
          (ComputableInPolyTime.snd _ _)).of_enc_eq fun x => by
            cases decSigningQuery.decode x.2.1.2 <;> rfl
      exact IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hdec)
        ((isOraclePPTOn_publicSigningCall s).preprocess (hcaller.prod (hq.prod hlog)))
        (((ComputableInPolyTime.const ([] : List Bool)).prod hlog).isPPTOn.isOraclePPTOn
          (Operation := PublicPairOp))
  exact hcases.congr fun ⟨caller, ⟨tag, raw⟩, revWrites⟩ _ _ _ => by
    rcases tag with op | ⟨⟩
    · cases op <;> rfl
    · rfl

private def writeExtraBound (s : Level) : ℕ :=
  2 * (s.params.k * (2 * (256 * (2 * 8 + 1)) + 1)) +
    2 * s.commitmentInputBits +
    2 * (digestBytes s * (2 * 8 + 1)) +
    (1 + signatureBytes s * (2 * 8 + 1)) + 16

private theorem length_readWithRevWrites_64 (s : Level)
    (revWrites : List (TerminalSigningWrite s)) (addr : List Bool) (baseRep : List Byte)
    (hbase : baseRep.length = 64) :
    (readWithRevWrites revWrites addr 64 baseRep).length = 64 := by
  have hd : digestBytes s ≤ 64 := by cases s <;> decide
  unfold readWithRevWrites
  cases revWrites.find? (fun w => w.address == addr) with
  | none => exact hbase
  | some w =>
    simp only [Option.elim_some, List.length_append, List.length_take, FixedBytes.length_toList,
      List.length_drop, hbase]
    omega

private theorem publicSigningHandler_step_cons_le (s : Level)
    (caller : PublicPairInput s × List Byte) (req : (DeviceOperation ⊕ Unit) × List Bool)
    (revWrites : List (TerminalSigningWrite s))
    (result : List Bool × List (TerminalSigningWrite s))
    (hres : result ∈ OracleComp.support (publicSigningHandler s caller req revWrites)) :
    result.2 = revWrites ∨
      ∃ w, result.2 = w :: revWrites ∧
        (encTerminalSigningWrite s w).length ≤ 2 * req.2.length + writeExtraBound s := by
  rcases req with ⟨tag, raw⟩
  rcases tag with op | ⟨⟩
  · cases op <;> (
      simp only [publicSigningHandler, OracleComp.support,
        OracleComp.mem_supportWith_map_iff] at hres
      obtain ⟨_, _, rfl⟩ := hres
      exact Or.inl rfl)
  · simp only [publicSigningHandler] at hres
    cases hdec : decSigningQuery.decode raw with
    | none =>
      simp only [hdec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      exact Or.inl rfl
    | some q =>
      simp only [hdec, Option.isSome_some, ↓reduceIte, Option.getD_some,
        publicSigningCall] at hres
      by_cases hctx : 255 < q.context.length
      · simp only [hctx, ↓reduceIte] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact Or.inl rfl
      · simp only [hctx, ↓reduceIte, OracleComp.support,
          OracleComp.mem_supportWith_bind_iff] at hres
        obtain ⟨baseRep, hbase, res, hresLoop, htail⟩ := hres
        cases res with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at htail
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure htail
          exact Or.inl rfl
        | some td =>
          simp only [Option.isSome_some, ↓reduceIte, Option.getD_some,
            OracleComp.mem_supportWith_bind_iff] at htail
          obtain ⟨_, _, hpure⟩ := htail
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
          have htd := (publicDrawLoop_spec s).2 caller.1 (some td) hresLoop td rfl
          have hqEnc : encSigningQuery q = raw :=
            (decSigningQuery.decode_eq_some_iff raw q).mp hdec
          have hbaseLen : baseRep.length = 64 := by
            simp only [read256_64_prog, OracleComp.mem_supportWith_map_iff] at hbase
            obtain ⟨_, _, rfl⟩ := hbase
            exact length_bitsToBytesLE 64 _
          set repAddr := representativeInput caller.2 (formatMessage q.message q.context)
          set μ := Keccak.bytesToBitsLE (readWithRevWrites revWrites repAddr 64 baseRep)
          have hμLen : μ.length = 512 := by
            simp only [μ, Keccak.length_bytesToBitsLE,
              length_readWithRevWrites_64 s revWrites repAddr baseRep hbaseLen]
          have haddrLen : (commitmentInput s td.point μ).length = s.commitmentInputBits :=
            commitmentInput_length s td.point hμLen
          have hptLen := length_encIntVec_bounded s td.point htd.1
          have hdigLen := length_encFixedBytes_le (digestBytes s) td.digest
          have hrepLen :
              (encSigningReply td.reply).length ≤ 1 + signatureBytes s * (2 * 8 + 1) := by
            cases hr : td.reply with
            | none => simp [encSigningReply]
            | some sig =>
              have hlen := htd.2 sig hr
              have hbs := length_encByteStringLE_le sig
              rw [hlen] at hbs
              simp only [encSigningReply, encSilentOption_some, List.length_cons]
              omega
          refine Or.inr
            ⟨⟨q, td.point, commitmentInput s td.point μ, td.digest, td.reply⟩, rfl, ?_⟩
          rw [encTerminalSigningWrite_apply]
          unfold writeExtraBound
          dsimp only [Level.params] at hptLen haddrLen ⊢
          enc_len [hqEnc, hptLen, haddrLen, hdigLen, hrepLen]

/-- Certified word-level quantum controller implementing the ML-DSA public-pair signing simulator
for a word quantum signing forger `A`. -/
noncomputable def publicPairSigningController (s : Level) (A : WordQuantumForger)
    (inp : PublicPairInput s) :
    FunctionOracleComp PublicPairOp (Forgery × List (TerminalSigningWrite s)) := do
  let pk := encodePublic s inp.rho.toList inp.pair.t
  let tr ← read256_64_prog (Keccak.bytesToBitsLE pk)
  (fun p : Forgery × List (TerminalSigningWrite s) => (p.1, p.2.reverse)) <$>
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (publicSigningHandler s (inp, tr)))
      (A pk)).run []

/-- `publicPairSigningController s A` is strict oracle PPT whenever `A` is strict oracle PPT. -/
theorem isOraclePPTOn_publicPairSigningController (s : Level) (A : WordQuantumForger)
    (hA : IsOraclePPTOn Keccak.encByteStringLE encForgery A) :
    IsOraclePPTOn (encPublicPairInput s) (encPublicPairSigningOutput s)
      (publicPairSigningController s A) := by
  let encC := encProd (encPublicPairInput s) Keccak.encByteStringLE
  have htr : IsOraclePPTOn (encPublicPairInput s) Keccak.encByteStringLE
      (fun inp => read256_64_prog
        (Keccak.bytesToBitsLE (encodePublic s inp.rho.toList inp.pair.t))) :=
    isOraclePPTOn_read256_64_prog.preprocess
      (computableInPolyTime_bytesToBitsLE (computableInPolyTime_encodePublic s .id'))
  have hrun : IsOraclePPTOn encC (encPublicPairSigningOutput s)
      (fun caller =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (publicSigningHandler s caller))
          (A (encodePublic s caller.1.rho.toList caller.1.pair.t))).run []) :=
    hA.run_interpret_preprocess_open_of_cons_le
      (computableInPolyTime_encodePublic s (ComputableInPolyTime.fst _ _))
      (isOraclePPTOn_publicSigningHandler s)
      (ComputableInPolyTime.const [])
      (entryBound := fun _ w => 2 * w.length + writeExtraBound s)
      (by
        refine PolyBounded.of_forall_le (2 + writeExtraBound s) 1 fun p => ?_
        have hw : p.2.length ≤ (encProd encC encBits p).length := by enc_len
        have h1 : 2 * p.2.length + writeExtraBound s ≤
            (2 + writeExtraBound s) * ((encProd encC encBits p).length + 1) := by nlinarith
        simpa only [pow_one] using h1)
      (publicSigningHandler_step_cons_le s)
  have hrev : ComputableInPolyTime
      (fun p : Forgery × List (TerminalSigningWrite s) => (p.1, p.2.reverse))
      (encPublicPairSigningOutput s) (encPublicPairSigningOutput s) :=
    (ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.listReverse _).comp (ComputableInPolyTime.snd _ _))
  unfold publicPairSigningController
  exact htr.bind_with (hrun.map hrev)

/-- Certified word-level quantum controller implementing the ML-DSA public-pair self-target witness
extractor for a word quantum signing forger `A`. -/
noncomputable def publicPairWitnessController (s : Level) (A : WordQuantumForger)
    (inp : PublicPairInput s) :
    FunctionOracleComp PublicPairOp (Option (SelfTargetCandidate s.params)) := do
  let (f, _) ← publicPairSigningController s A inp
  let pk := encodePublic s inp.rho.toList inp.pair.t
  let tr ← read256_64_prog (Keccak.bytesToBitsLE pk)
  let repBytes ← read256_64_prog (representativeInput tr (formattedMessage f))
  let ballBytes ← read256_221_prog (Keccak.bytesToBitsLE (f.signature.take (digestBytes s)))
  pure (extractFullFromReads s inp f repBytes ballBytes)

/-- `publicPairWitnessController s A` is strict oracle PPT whenever `A` is strict oracle PPT. -/
theorem isOraclePPTOn_publicPairWitnessController (s : Level) (A : WordQuantumForger)
    (hA : IsOraclePPTOn Keccak.encByteStringLE encForgery A) :
    IsOraclePPTOn (encPublicPairInput s) (encSelfTargetCandidateOption s)
      (publicPairWitnessController s A) := by
  let enc1 := encProd (encPublicPairInput s) (encPublicPairSigningOutput s)
  let enc2 := encProd enc1 Keccak.encByteStringLE
  let enc3 := encProd enc2 Keccak.encByteStringLE
  let enc4 := encProd enc3 Keccak.encByteStringLE
  have htr : IsOraclePPTOn enc1 Keccak.encByteStringLE
      (fun p => read256_64_prog
        (Keccak.bytesToBitsLE (encodePublic s p.1.rho.toList p.1.pair.t))) :=
    isOraclePPTOn_read256_64_prog.preprocess
      (computableInPolyTime_bytesToBitsLE
        (computableInPolyTime_encodePublic s (ComputableInPolyTime.fst _ _)))
  have hrep : IsOraclePPTOn enc2 Keccak.encByteStringLE
      (fun p => read256_64_prog (representativeInput p.2 (formattedMessage p.1.2.1))) :=
    isOraclePPTOn_read256_64_prog.preprocess
      (computableInPolyTime_representativeInput (by realize_ppt)
        (computableInPolyTime_formatMessage (by realize_ppt) (by realize_ppt)))
  have hball : IsOraclePPTOn enc3 Keccak.encByteStringLE
      (fun p => read256_221_prog
        (Keccak.bytesToBitsLE (p.1.1.2.1.signature.take (digestBytes s)))) :=
    isOraclePPTOn_read256_221_prog.preprocess (by realize_ppt)
  have hext : ComputableInPolyTime
      (fun p : (((PublicPairInput s × (Forgery × List (TerminalSigningWrite s))) × List Byte) ×
          List Byte) × List Byte =>
        extractFullFromReads s p.1.1.1.1 p.1.1.1.2.1 p.1.2 p.2)
      enc4 (encSelfTargetCandidateOption s) :=
    computableInPolyTime_extractFullFromReads s (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt)
  unfold publicPairWitnessController
  exact (isOraclePPTOn_publicPairSigningController s A hA).bind_with
    (htr.bind_with (hrep.bind_with (hball.map_with hext)))

/-! ### Stateful external handler and exact `PMF` equalities -/

/-- Stateful external oracle for `publicPairSigningController` and `publicPairWitnessController`:
quantum device channels execute against the current shared XOFs `G`, `writeCommitment` installs a
digest prefix into `G`, and `read256_64` / `read256_221` read from the fixed base stream `base`. -/
noncomputable def publicPairHandler (base : Xofs) (addressBits responseBytes workQubits : ℕ) :
    PublicPairOp × List Bool →
      DeviceState (addressBits + 2 + 8 * responseBytes + workQubits) Unit Unit × Xofs →
      PMF (List Bool ×
        (DeviceState (addressBits + 2 + 8 * responseBytes + workQubits) Unit Unit × Xofs))
  | (.gate, w), (dev, G) =>
    (deviceWordHandler (m := addressBits + 2 + 8 * responseBytes + workQubits) (κ := Unit)
      (G.queryTable addressBits responseBytes)
      (fun p : Empty × List Bool => p.1.elim (C := StateT Unit PMF (Fin 0 → Bool)))
      (.inl .gate, w) dev).map fun (reply, dev') => (reply, dev', G)
  | (.query, w), (dev, G) =>
    (deviceWordHandler (m := addressBits + 2 + 8 * responseBytes + workQubits) (κ := Unit)
      (G.queryTable addressBits responseBytes)
      (fun p : Empty × List Bool => p.1.elim (C := StateT Unit PMF (Fin 0 → Bool)))
      (.inl .query, w) dev).map fun (reply, dev') => (reply, dev', G)
  | (.measure, w), (dev, G) =>
    (deviceWordHandler (m := addressBits + 2 + 8 * responseBytes + workQubits) (κ := Unit)
      (G.queryTable addressBits responseBytes)
      (fun p : Empty × List Bool => p.1.elim (C := StateT Unit PMF (Fin 0 → Bool)))
      (.inl .measure, w) dev).map fun (reply, dev') => (reply, dev', G)
  | (.writeCommitment, w), (dev, G) =>
    match (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits) decByteStringLE).decode w
      with
    | some (addr, val) => PMF.pure ([], dev, G.writeCommitment addr val)
    | none => PMF.pure ([], dev, G)
  | (.read256_64, addr), st =>
    PMF.pure (Keccak.bytesToBitsLE (base.h256.read addr 64), st)
  | (.read256_221, addr), st =>
    PMF.pure (Keccak.bytesToBitsLE (base.h256.read addr 221), st)

private theorem runWith_read256_64_prog (base : Xofs) (a r w : ℕ) (addr : List Bool)
    (st : DeviceState (a + 2 + 8 * r + w) Unit Unit × Xofs) :
    ProbOracleComp.runWith (publicPairHandler base a r w) (read256_64_prog addr) st =
      PMF.pure (base.h256.read addr 64, st) := by
  have hlen : (Keccak.bytesToBitsLE (base.h256.read addr 64)).length = 512 := by
    rw [Keccak.length_bytesToBitsLE, base.h256.length_read]
  simp only [read256_64_prog, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    publicPairHandler, PMF.pure_map, Prod.map_apply, id_eq,
    List.take_of_length_le hlen.le, bitsToBytesLE_bytesToBitsLE (base.h256.length_read addr 64)]

private theorem runWith_read256_221_prog (base : Xofs) (a r w : ℕ) (addr : List Bool)
    (st : DeviceState (a + 2 + 8 * r + w) Unit Unit × Xofs) :
    ProbOracleComp.runWith (publicPairHandler base a r w) (read256_221_prog addr) st =
      PMF.pure (base.h256.read addr 221, st) := by
  have hlen : (Keccak.bytesToBitsLE (base.h256.read addr 221)).length = 1768 := by
    rw [Keccak.length_bytesToBitsLE, base.h256.length_read]
  simp only [read256_221_prog, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    publicPairHandler, PMF.pure_map, Prod.map_apply, id_eq,
    List.take_of_length_le hlen.le, bitsToBytesLE_bytesToBitsLE (base.h256.length_read addr 221)]

private theorem runWith_writeCommitment_prog (s : Level) (base : Xofs) (a r w : ℕ)
    (addr : List Bool) (d : FixedBytes (digestBytes s))
    (dev : DeviceState (a + 2 + 8 * r + w) Unit Unit) (G : Xofs) :
    ProbOracleComp.runWith (publicPairHandler base a r w)
        (writeCommitment_prog s addr d) (dev, G) =
      PMF.pure ([], dev, G.writeCommitment addr d.toList) := by
  have hdec :
      (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits) decByteStringLE).decode
        (encProd encBits (encFixedBytes (digestBytes s)) (addr, d)) =
      some (addr, d.toList) :=
    ((PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
      decByteStringLE).decode_eq_some_iff _ (addr, d.toList)).mpr rfl
  simp only [writeCommitment_prog, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    publicPairHandler, hdec, PMF.pure_map, Prod.map_apply, List.take_zero, id_eq]

private theorem history_sampleInBall_eq {s : Level} {base G : Xofs} {tr : List Byte}
    {writes : List (TerminalSigningWrite s)}
    (h : TerminalSigningWrite.History s base tr writes G) (d : FixedBytes (digestBytes s)) :
    G.sampleInBall s d.toList = base.sampleInBall s d.toList := by
  induction h with
  | initial => rfl
  | @append past G' _ q w val _ x hx ih =>
    subst hx
    exact (Xofs.sampleInBall_writeCommitment s G' _
      (by simp [Xofs.representativeFromTr, Keccak.length_bytesToBitsLE, G'.h256.length_read])
      w val.toList d).trans ih

private theorem runWith_publicDrawProgram (s : Level) (base G : Xofs) (a r w : ℕ)
    (inp : PublicPairInput s) (dev : DeviceState (a + 2 + 8 * r + w) Unit Unit)
    (hball : ∀ d : FixedBytes (digestBytes s),
      G.sampleInBall s d.toList = base.sampleInBall s d.toList) :
    ProbOracleComp.runWith (publicPairHandler base a r w) (publicDrawProgram s inp) (dev, G) =
      ((QuantumSigningForger.publicDraw s inp.pair G).map fun o =>
        o.map fun t => (⟨t.point, t.digest, t.reply⟩ : TerminalData s)).map (·, (dev, G)) := by
  unfold publicDrawProgram QuantumSigningForger.publicDraw QuantumSigningForger.draw
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
    runWith_read256_221_prog, eval_sampleDigest,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, PMF.pure_bind,
    PMF.map_bind, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  have hread : sampleInBallBytes s (base.h256.read (Keccak.bytesToBitsLE d.toList) 221) =
      G.sampleInBall s d.toList := by
    rw [hball d]
    rfl
  split
  · rename_i hsb
    simp only [PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def,
      finishPublicDraw, hread, hsb, Option.map_some, PMF.map]
    exact congrArg (PMF.bind · _) (eval_sampleSigningMask s)
  · rename_i c hsb
    have hsim := eval_sampleSigningMask_simulatedAttempt s inp.pair c
    have hmap :
        (ProbComp.eval (sampleSigningMask s)).map (fun y =>
          (finishPublicDraw s inp d (base.h256.read (Keccak.bytesToBitsLE d.toList) 221) y,
            (dev, G))) =
        (simulateFreshSigningAttempt s.params 13 (hintLimit s) (by cases s <;> decide)
            inp.pair c).map
          (fun out => ((out.map (QuantumSigningForger.packTranscript s G d)).map
            fun t => (⟨t.point, t.digest, t.reply⟩ : TerminalData s), (dev, G))) := by
      rw [← hsim, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun y => ?_)
      simp only [Function.comp_apply, finishPublicDraw, hread, hsb]
      by_cases hshort : ResponseShort s.params y
      · simp only [hshort, ↓reduceIte]
        cases finishSimulatedAttempt s.params 13 (hintLimit s) inp.pair c y <;>
          rfl
      · simp only [hshort, ↓reduceIte, Option.map_none]
    simpa only [PMF.pure_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq,
      PMF.map, Function.comp_def] using hmap

private theorem findSomeM?_map_const {α β γ : Type} (l : List β) (f : β → γ)
    (p : PMF (Option α)) :
    (l.map f).findSomeM? (fun _ => p) = l.findSomeM? (fun _ => p) := by
  induction l with
  | nil => simp only [List.map_nil, List.findSomeM?_nil]
  | cons _ rest ih =>
    simp only [List.map_cons, List.findSomeM?_cons, ih]

private theorem findSomeM?_map_option {α β γ : Type} (l : List γ) (f : α → β)
    (p : PMF (Option α)) :
    l.findSomeM? (fun _ => p.map (Option.map f)) =
      (l.findSomeM? (fun _ => p)).map (Option.map f) := by
  induction l with
  | nil => simp only [List.findSomeM?_nil, PMF.monad_pure_eq_pure, PMF.pure_map, Option.map_none]
  | cons _ rest ih =>
    simp only [List.findSomeM?_cons, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind p) (funext fun o => ?_)
    cases o with
    | none => exact ih
    | some a => simp

private theorem runWith_iterate_findSome {Query State α : Type} {spec : Query → Type}
    (oracle : (q : Query) → StateT State PMF (spec q))
    (step : ProbOracleComp spec (Option α)) (p : PMF (Option α)) (st : State)
    (hstep : ProbOracleComp.runWith oracle step st = p.map (·, st)) (k : ℕ) :
    ProbOracleComp.runWith oracle
      (OracleComp.iterate k (fun acc => if acc.isSome then pure acc else step) none) st =
      ((List.range k).findSomeM? fun _ => p).map (·, st) := by
  induction k with
  | zero =>
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, List.range_zero,
      List.findSomeM?_nil, PMF.monad_pure_eq_pure, PMF.pure_map]
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, List.range_succ_eq_map, List.findSomeM?_cons,
      findSomeM?_map_const]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
      hstep, PMF.bind_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind]
    refine congrArg (PMF.bind p) (funext fun o => ?_)
    cases o with
    | none => exact ih
    | some a =>
      have hconst : OracleComp.iterate k (fun acc => if acc.isSome then pure acc else step)
          (some a) = pure (some a) :=
        OracleComp.iterate_eq_pure k _ (some a) (by simp)
      simp [hconst]

private theorem runWith_liftBind_inl {Query : Type} {spec : Query → Type} {State β : Type}
    (oracle : (q : Query) → State → PMF (spec q × State)) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp spec β) (s : State) :
    ProbOracleComp.runWith oracle
        (PFunctor.FreeM.liftBind (Sum.inl n) cont : ProbOracleComp spec β) s =
      (ProbComp.unifOracle n).bind fun i => ProbOracleComp.runWith oracle (cont i) s := by
  change ((ProbComp.unifOracle n).map (·, s)).bind
    (fun r => ProbOracleComp.runWith oracle (cont r.1) r.2) = _
  rw [PMF.bind_map]
  rfl

private theorem runWith_liftBind_inr {Query : Type} {spec : Query → Type} {State β : Type}
    (oracle : (q : Query) → State → PMF (spec q × State)) (q : Query)
    (cont : spec q → ProbOracleComp spec β) (s : State) :
    ProbOracleComp.runWith oracle
        (PFunctor.FreeM.liftBind (Sum.inr q) cont : ProbOracleComp spec β) s =
      (oracle q s).bind fun r => ProbOracleComp.runWith oracle (cont r.1) r.2 :=
  rfl

private theorem runWith_run_interpret_sumHandler {Query₁ Query₂ State₁ State₂ α : Type}
    {spec₁ : Query₁ → Type} {spec₂ : Query₂ → Type}
    (ext : (q : Query₂) → StateT State₂ PMF (spec₂ q))
    (handler : (q : Query₁) → StateT State₁ (ProbOracleComp spec₂) (spec₁ q))
    (p : ProbOracleComp spec₁ α) (ext0 : State₂) (loc0 : State₁) :
    (ProbOracleComp.runWith ext
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            handler) p).run loc0) ext0).map (fun ((a, loc), ext') => (a, ext', loc)) =
      ProbOracleComp.runWith
        (fun q (st : State₂ × State₁) =>
          (ProbOracleComp.runWith ext (handler q st.2) st.1).map
            fun ((r, loc'), ext') => (r, ext', loc'))
        p (ext0, loc0) := by
  let h : (q : ℕ ⊕ Query₁) → StateT State₁ (ProbOracleComp spec₂) (probOracleSpec spec₁ q) :=
    OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) handler
  let comb : (q : Query₁) → State₂ × State₁ → PMF (spec₁ q × (State₂ × State₁)) :=
    fun q st => (ProbOracleComp.runWith ext (handler q st.2) st.1).map
      fun ((r, loc'), ext') => (r, ext', loc')
  induction p generalizing ext0 loc0 with
  | pure a =>
    change (ProbOracleComp.runWith (fun q st => ext q st) (pure (a, loc0)) ext0).map _ =
      ProbOracleComp.runWith comb (pure a) (ext0, loc0)
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      rw [runWith_liftBind_inl comb n cont (ext0, loc0)]
      change (ProbOracleComp.runWith (fun q st => ext q st)
          (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun b =>
            (OracleComp.interpret h (cont b)).run loc0) ext0).map _ = _
      rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind, ProbComp.eval_unifFin]
      refine congrArg (PMF.bind _) (funext fun b => ih b ext0 loc0)
    | inr q =>
      rw [runWith_liftBind_inr comb q cont (ext0, loc0)]
      change (ProbOracleComp.runWith (fun q st => ext q st)
          (handler q loc0 >>= fun p =>
            (OracleComp.interpret h (cont p.1)).run p.2) ext0).map _ = _
      rw [ProbOracleComp.runWith_bind, PMF.map_bind]
      dsimp only [comb]
      rw [PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun ((r, loc'), ext') => ih r ext' loc')

/-- Running `publicPairSigningController` against `publicPairHandler` from `initialQuantumDevice`
and `H` has the exact joint `PMF` law of `QuantumSigningForger.publicPairSigning` on
`(forgery, writes, device, xofs)`. -/
theorem runWith_publicPairSigningController_eq (s : Level) (H : Xofs)
    (rho : FixedBytes 32) (pair : MLDSA.PublicKey s.params)
    (addressBits responseBytes workQubits : ℕ) (A : WordQuantumForger) :
    (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
        (publicPairSigningController s A ⟨rho, pair⟩)
        (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
      (fun ((f, writes), dev, G) => (f, writes, dev, G)) =
    ((A.toQuantumSigningForger addressBits responseBytes workQubits).publicPairSigning
        s H rho pair).map
      (fun r => (r.trial.forgery, r.writes, r.device, r.trial.xofs)) := by
  let C := A.toQuantumSigningForger addressBits responseBytes workQubits
  let pk := encodePublic s rho.toList pair.t
  let tr := H.h256.readBytes pk 64
  let ext := publicPairHandler H addressBits responseBytes workQubits
  let width := addressBits + 2 + 8 * responseBytes + workQubits
  let initDev : DeviceState width Unit Unit := initialQuantumDevice width
  let initHist : QuantumSigningForger.History s H tr := ⟨H, [], [], .initial, by simp, by simp⟩
  let typedDecode : (DeviceOperation ⊕ Unit) × List Bool →
      ProbOracleComp (OracleSpec.sum
        (fun _ : DeviceRequest width Empty => List Bool)
        (fun _ : SigningQuery => Option (List Byte))) (List Bool) := fun req =>
    match req.1 with
    | .inl op =>
      match (DeviceRequest.codec width Empty).decodeQuery (.inl op, req.2) with
      | some cmd => ProbOracleComp.query (Sum.inl cmd)
      | none => pure []
    | .inr () =>
      match decSigningQuery.decode req.2 with
      | some q => encSigningReply <$> ProbOracleComp.query (Sum.inr q)
      | none => pure []
  let typedCmds : (q : DeviceRequest width Empty ⊕ SigningQuery) →
      DeviceState width Unit Unit × QuantumSigningForger.History s H tr →
      PMF (OracleSpec.sum (fun _ : DeviceRequest width Empty => List Bool)
            (fun _ : SigningQuery => Option (List Byte)) q ×
          (DeviceState width Unit Unit × QuantumSigningForger.History s H tr)) :=
    fun q st =>
      C.programmedCommands s H tr (QuantumSigningForger.publicDraw s pair) (·.xofs) q st
  let typedOracle : (DeviceOperation ⊕ Unit) × List Bool →
      StateT (DeviceState width Unit Unit × QuantumSigningForger.History s H tr) PMF (List Bool) :=
    fun req => ProbOracleComp.runWith typedCmds (typedDecode req)
  let ctrlOracle : (DeviceOperation ⊕ Unit) × List Bool →
      StateT ((DeviceState width Unit Unit × Xofs) × List (TerminalSigningWrite s)) PMF
        (List Bool) :=
    fun req st =>
      (ProbOracleComp.runWith ext (publicSigningHandler s (⟨rho, pair⟩, tr) req st.2) st.1).map
        fun ((reply, revW'), st') => (reply, st', revW')
  let represent : DeviceState width Unit Unit × QuantumSigningForger.History s H tr →
      (DeviceState width Unit Unit × Xofs) × List (TerminalSigningWrite s) :=
    fun (dev, hist) => ((dev, hist.xofs), hist.writes.reverse)
  have hsim :
      (ProbOracleComp.runWith typedOracle (A pk) (initDev, initHist)).map
        (fun (f, st) => (f, represent st)) =
      ProbOracleComp.runWith ctrlOracle (A pk) ((initDev, H), []) := by
    refine ProbOracleComp.runWith_map_state_of_invariant typedOracle ctrlOracle represent
      (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun req st _ => ?_) (A pk) (initDev, initHist)
      trivial
    rcases st with ⟨dev, hist⟩
    rcases req with ⟨tag, raw⟩
    rcases tag with op | ⟨⟩
    · let qtab := hist.xofs.queryTable addressBits responseBytes
      let noSvc : Empty × List Bool → StateT Unit PMF (Fin 0 → Bool) := fun p => p.1.elim
      have hdevTake : ∀ (d0 : DeviceState width Unit Unit) (cmd : DeviceRequest width Empty),
          cmd.encode = (.inl op, raw) →
          (deviceHandler (m := width) (κ := Unit) qtab noSvc cmd d0).map (fun p =>
              (List.take (match op with | .gate => 0 | .query => 0 | .measure => 1) p.1,
                (p.2, hist.xofs), hist.writes.reverse)) =
          (deviceHandler (m := width) (κ := Unit) qtab noSvc cmd d0).map
            (fun p => (p.1, (p.2, hist.xofs), hist.writes.reverse)) := by
        intro d0 cmd hcmd
        cases cmd with
        | gate code =>
          obtain rfl : op = .gate := by
            simpa [DeviceRequest.encode] using (congrArg Prod.fst hcmd).symm
          rw [deviceHandler_gate]
          simp only [PMF.pure_map, List.take_zero]
        | query =>
          obtain rfl : op = .query := by
            simpa [DeviceRequest.encode] using (congrArg Prod.fst hcmd).symm
          rw [deviceHandler_query]
          simp only [PMF.pure_map, List.take_zero]
        | measure wire =>
          obtain rfl : op = .measure := by
            simpa [DeviceRequest.encode] using (congrArg Prod.fst hcmd).symm
          rw [deviceHandler_measure]
          simp only [PMF.map_comp, Function.comp_def, List.take_succ_cons, List.take_zero]
        | service e _ => exact e.elim
      cases hdec : (DeviceRequest.codec width Empty).decodeQuery (.inl op, raw) with
      | none =>
        have hinv := deviceWordHandler_of_invalid (m := width) (κ := Unit) qtab noSvc
          (.inl op, raw) hdec dev
        cases op <;> simp [typedOracle, ctrlOracle, typedDecode, publicSigningHandler, ext,
          publicPairHandler, hdec, hinv, represent, qtab, noSvc]
      | some cmd =>
        have hcmd : cmd.encode = (.inl op, raw) := by
          have hq := ((DeviceRequest.codec width Empty).decodeQuery_eq_some_iff _ _).mp hdec
          rwa [DeviceRequest.codec_encodeQuery] at hq
        have henc := deviceWordHandler_encode (m := width) (κ := Unit) qtab noSvc cmd
        rw [hcmd] at henc
        have htk := hdevTake dev cmd hcmd
        have hstepL :
            (typedOracle (.inl op, raw) (dev, hist)).map (fun (a, s') => (a, represent s')) =
            (deviceHandler (m := width) (κ := Unit) qtab noSvc cmd dev).map
              (fun p => (p.1, (p.2, hist.xofs), hist.writes.reverse)) := by
          dsimp only [typedOracle, typedDecode]
          rw [hdec, ProbOracleComp.runWith_query]
          dsimp only [typedCmds, QuantumSigningForger.programmedCommands,
            QuantumSigningForger.statefulSigningCommands, QuantumSigningForger.deviceCommand,
            OracleComp.sumHandler, represent, C, WordQuantumForger.toQuantumSigningForger,
            qtab, noSvc]
          rw [PMF.map_comp]
          rfl
        rw [hstepL]
        cases op <;>
          simpa only [represent, ctrlOracle, publicSigningHandler, ext, publicPairHandler, qtab,
            noSvc, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, henc, PMF.map_comp,
            Function.comp_def, Prod.map_apply, id_eq] using htk.symm
    · cases hdec : decSigningQuery.decode raw with
      | none =>
        simp [typedOracle, ctrlOracle, typedDecode, publicSigningHandler, hdec, represent]
      | some q =>
        have hstepL :
            (typedOracle (.inr (), raw) (dev, hist)).map (fun (a, s') => (a, represent s')) =
            (QuantumSigningForger.signingCall s tr (QuantumSigningForger.publicDraw s pair)
                q hist).map
              (fun (r, hist') => (encSigningReply r, (dev, hist'.xofs), hist'.writes.reverse)) := by
          dsimp only [typedOracle, typedDecode]
          rw [hdec, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
          dsimp only [typedCmds, QuantumSigningForger.programmedCommands,
            QuantumSigningForger.statefulSigningCommands, OracleComp.sumHandler, represent,
            C, WordQuantumForger.toQuantumSigningForger]
          rw [PMF.map_comp, PMF.map_comp]
          rfl
        rw [hstepL]
        by_cases hctx : 255 < q.context.length
        · simp [represent, ctrlOracle, publicSigningHandler, publicSigningCall, hdec, hctx,
            QuantumSigningForger.signingCall]
        · have hrep : readWithRevWrites hist.writes.reverse
              (representativeInput tr (formatMessage q.message q.context)) 64
              (H.h256.read (representativeInput tr (formatMessage q.message q.context)) 64) =
              hist.xofs.h256.read (representativeInput tr (formatMessage q.message q.context)) 64 :=
            readWithRevWrites_eq_of_history hist.trace _ 64
          have hloop :
              ProbOracleComp.runWith ext (publicDrawLoop s ⟨rho, pair⟩) (dev, hist.xofs) =
                (((List.range 814).findSomeM? fun _ =>
                    QuantumSigningForger.publicDraw s pair hist.xofs).map
                  (Option.map fun t => (⟨t.point, t.digest, t.reply⟩ : TerminalData s))).map
                  (·, (dev, hist.xofs)) := by
            rw [← findSomeM?_map_option, ← signingAttemptLimit_eq]
            exact runWith_iterate_findSome ext (publicDrawProgram s ⟨rho, pair⟩) _
              (dev, hist.xofs)
              (runWith_publicDrawProgram s H hist.xofs addressBits responseBytes workQubits
                ⟨rho, pair⟩ dev (history_sampleInBall_eq hist.trace))
              signingAttemptLimit
          dsimp only [represent, ctrlOracle, publicSigningHandler, publicSigningCall,
            QuantumSigningForger.signingCall]
          simp only [hdec, Option.isSome_some, ↓reduceIte, Option.getD_some, hctx,
            ProbOracleComp.runWith_bind, runWith_read256_64_prog, hrep, hloop,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.map_bind, ext]
          rw [PMF.bind_map, PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun o => ?_)
          cases o with
          | none =>
            simp only [Function.comp_apply, Option.map_none, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
          | some w =>
            simp only [Function.comp_apply, Option.map_some, Option.isSome_some, ↓reduceIte,
              Option.getD_some, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
              PMF.pure_map, List.reverse_append, List.reverse_singleton, List.singleton_append]
            rw [runWith_writeCommitment_prog, PMF.pure_bind, PMF.pure_map]
            rfl
  have htrRead : H.h256.read (Keccak.bytesToBitsLE pk) 64 = tr := rfl
  have hctrl :
      (ProbOracleComp.runWith ext (publicPairSigningController s A ⟨rho, pair⟩) (initDev, H)).map
        (fun ((f, writes), dev, G) => (f, writes, dev, G)) =
      (ProbOracleComp.runWith ctrlOracle (A pk) ((initDev, H), [])).map
        (fun (f, (dev, G), revW) => (f, revW.reverse, dev, G)) := by
    unfold publicPairSigningController
    rw [ProbOracleComp.runWith_bind, runWith_read256_64_prog, htrRead, PMF.pure_bind,
      ProbOracleComp.runWith_map, PMF.map_comp,
      ← runWith_run_interpret_sumHandler ext (publicSigningHandler s (⟨rho, pair⟩, tr))
        (A pk) (initDev, H) []]
    rw [PMF.map_comp]
    rfl
  have htyped :
      (C.publicPairSigning s H rho pair).map
        (fun r => (r.trial.forgery, r.writes, r.device, r.trial.xofs)) =
      (ProbOracleComp.runWith typedOracle (A pk) (initDev, initHist)).map
        (fun (f, dev, hist) => (f, hist.writes, dev, hist.xofs)) := by
    unfold QuantumSigningForger.publicPairSigning QuantumSigningForger.runProgrammed
      QuantumSigningForger.runSigningProgram
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
    change (ProbOracleComp.runWith typedCmds
        (OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) typedDecode)
          (A pk))
        (initDev, initHist)).bind _ = _
    rw [ProbOracleComp.runWith_interpret_sumHandler]
    rfl
  refine hctrl.trans ?_
  rw [← hsim, PMF.map_comp]
  exact (congrArg (PMF.map · _) (funext fun (f, dev, hist) => by
    simp only [Function.comp_apply, represent, List.reverse_reverse]; rfl)).trans htyped.symm

/-- Running `publicPairWitnessController` against `publicPairHandler` from `initialQuantumDevice`
and `H` has the exact output `PMF` law of `QuantumSigningForger.publicPairWitness`. -/
theorem runWith_publicPairWitnessController_eq (s : Level) (H : Xofs)
    (rho : FixedBytes 32) (pair : MLDSA.PublicKey s.params)
    (addressBits responseBytes workQubits : ℕ) (A : WordQuantumForger) :
    (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
        (publicPairWitnessController s A ⟨rho, pair⟩)
        (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
      Prod.fst =
    (A.toQuantumSigningForger addressBits responseBytes workQubits).publicPairWitness
      s H rho pair := by
  have hsign := congrArg (PMF.map fun p => p.1)
    (runWith_publicPairSigningController_eq s H rho pair addressBits responseBytes workQubits A)
  simp only [PMF.map_comp, Function.comp_def] at hsign
  unfold publicPairWitnessController QuantumSigningForger.publicPairWitness
  simp only [ProbOracleComp.runWith_bind, runWith_read256_64_prog, runWith_read256_221_prog,
    ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  have hlhs :
      (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
          (publicPairSigningController s A ⟨rho, pair⟩)
          (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).bind
        (fun x => PMF.pure (extractFullFromReads s ⟨rho, pair⟩ x.1.1
          (H.h256.read
            (representativeInput (H.h256.read (Keccak.bytesToBitsLE
              (encodePublic s rho.toList pair.t)) 64) (formattedMessage x.1.1)) 64)
          (H.h256.read (Keccak.bytesToBitsLE (x.1.1.signature.take (digestBytes s))) 221))) =
      ((ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
          (publicPairSigningController s A ⟨rho, pair⟩)
          (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
        fun x => x.1.1).map fun f =>
        H.extractFull s rho pair.A pair.t f := by
    rw [PMF.map_comp]
    change _ = (ProbOracleComp.runWith _ _ _).bind _
    refine congrArg (PMF.bind _) (funext fun x => congrArg PMF.pure ?_)
    exact extractFullFromReads_eq s H ⟨rho, pair⟩ x.1.1
  rw [hlhs, hsign, PMF.map_comp]
  rfl

/-! ### Concrete fixed-level QROM bound on the certified controllers -/

/-- Concrete fixed-level QROM fresh-mask/fresh-digest extraction bound stated directly on the
certified word-level controllers `publicPairWitnessController` and `publicPairSigningController`.
Transfers `QuantumSigningForger.freshMask_freshDigest_le_openFullWitness` via
`runWith_publicPairWitnessController_eq` and `runWith_publicPairSigningController_eq`. -/
theorem freshMask_freshDigest_le_publicPairWitnessController (s : Level) (base : Xofs)
    (a b addressBits responseBytes workQubits : ℕ) (A : WordQuantumForger) :
    Game.succProbability ((base.uniformPrefixes a b).bind fun H => H.keyExperiment s fun keys =>
      ((A.toQuantumSigningForger addressBits responseBytes workQubits).freshMaskSigning
          s H keys).map
        (·.any fun r => r.trial.newDigestWin)) ≤
      Game.succProbability ((base.uniformPrefixes a b).bind fun H => H.fullPairExperiment s
        fun rho pk =>
          (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
              (publicPairWitnessController s A ⟨rho, pk⟩)
              (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
            fun p => (p.1.bind (H.openFullWitness s pk)).isSome) +
      Game.succProbability ((base.uniformPrefixes a b).bind fun H => H.fullPairExperiment s
        fun rho pk =>
          (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
              (publicPairSigningController s A ⟨rho, pk⟩)
              (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
            fun ((_, writes), _) =>
              H.terminalRepresentativeMatch (encodePublic s rho.toList pk.t) writes) := by
  let C := A.toQuantumSigningForger addressBits responseBytes workQubits
  have hbase := C.freshMask_freshDigest_le_openFullWitness s base a b
  have hwit (H : Xofs) (rho : FixedBytes 32) (pk : MLDSA.PublicKey s.params) :
      (C.publicPairWitness s H rho pk).map (fun o => (o.bind (H.openFullWitness s pk)).isSome) =
        (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
            (publicPairWitnessController s A ⟨rho, pk⟩)
            (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
          fun p => (p.1.bind (H.openFullWitness s pk)).isSome := by
    rw [← runWith_publicPairWitnessController_eq s H rho pk addressBits responseBytes workQubits A,
      PMF.map_comp]
    rfl
  have hmatch (H : Xofs) (rho : FixedBytes 32) (pk : MLDSA.PublicKey s.params) :
      (C.publicPairSigning s H rho pk).map
          (fun r => H.terminalRepresentativeMatch r.trial.publicKey r.writes) =
        (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
            (publicPairSigningController s A ⟨rho, pk⟩)
            (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
          fun ((_, writes), _) =>
            H.terminalRepresentativeMatch (encodePublic s rho.toList pk.t) writes := by
    have hkey :
        (C.publicPairSigning s H rho pk).map
            (fun r => H.terminalRepresentativeMatch r.trial.publicKey r.writes) =
          (C.publicPairSigning s H rho pk).map
            (fun r => H.terminalRepresentativeMatch (encodePublic s rho.toList pk.t) r.writes) := by
      ext b
      simp only [PMF.map_apply]
      refine tsum_congr fun r => ?_
      by_cases hr : r ∈ (C.publicPairSigning s H rho pk).support
      · rw [(QuantumSigningForger.publicPairSigning_key_of_mem hr).1]
      · simp only [PMF.mem_support_iff, not_not] at hr
        simp [hr]
    have hproj := congrArg
      (PMF.map fun (_, writes, _, _) =>
        H.terminalRepresentativeMatch (encodePublic s rho.toList pk.t) writes)
      (runWith_publicPairSigningController_eq s H rho pk addressBits responseBytes workQubits A)
    simp only [PMF.map_comp, Function.comp_def] at hproj
    exact hkey.trans hproj.symm
  simpa only [hwit, hmatch] using hbase

/-! ### Non-vacuity witness -/

private example (s : Level) :
    let trivialForger : WordQuantumForger := fun _ => pure ⟨[], [], []⟩
    IsOraclePPTOn (encPublicPairInput s) (encPublicPairSigningOutput s)
        (publicPairSigningController s trivialForger) ∧
      IsOraclePPTOn (encPublicPairInput s) (encSelfTargetCandidateOption s)
        (publicPairWitnessController s trivialForger) := by
  intro trivialForger
  have htriv : IsOraclePPTOn Keccak.encByteStringLE encForgery trivialForger :=
    (ComputableInPolyTime.const (⟨[], [], []⟩ : Forgery)).isPPTOn.isOraclePPTOn
  exact ⟨isOraclePPTOn_publicPairSigningController s trivialForger htriv,
    isOraclePPTOn_publicPairWitnessController s trivialForger htriv⟩

end Cslib.Crypto.MLDSA.FIPS204
