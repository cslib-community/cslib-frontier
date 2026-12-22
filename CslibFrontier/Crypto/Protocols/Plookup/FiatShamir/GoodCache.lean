/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.BadCache
import CslibFrontier.Foundations.Data.List.SortedAssoc

/-!
# Non-Interactive Plookup over KZG: Good-Cache Extractor Soundness

Original formalization proving that every random-oracle cache avoiding `BadCache` and yielding a
verifying cheating Fiat–Shamir proof either contains two disagreeing polynomial representations for
the same commitment word (producing a KZG transcript break via `conflictBreak_sound`) or contradicts
`GoodCacheState` preservation across the cache history (`not_badCache_contradiction`).

## Scope

* Connects the word-level algebraic cache (`FSCacheWord`, `CacheRepsValid`, `BadCache`, `repCache`
  from `Plookup.FiatShamir.BadCache`) and the transcript-binding break builders
  (`findDisagreeingRep`, `buildConflictBreak`, `buildHonestBreak` from
  `Plookup.FiatShamir.Reduction`) to `IsEncodedPlookupKZGTranscriptBreak` (`Plookup.AGM`).
* `not_badCache_contradiction` requires only the minimal field-size guard `2 * spec.d n + 2 < q`
  (matching `aggModTensor_slice_ne_zero` in `Plookup.FiatShamir.PolyBounds`) and
  `spec.tSrs n + 1 ≤ q` (matching `eq_of_pairConflictPoint_none` in `Plookup.FiatShamir.BadCache`).
* No primary-source section/page locators or `register_result` entry are claimed; background
  references motivate an original formalization.

## Main results

* `Cslib.Crypto.Protocols.Plookup.conflictBreak_sound`: disagreeing algebraic representations for
  the same commitment word yield a valid `IsEncodedPlookupKZGTranscriptBreak`.
* `Cslib.Crypto.Protocols.Plookup.not_badCache_contradiction`: a good consistent cache with no
  representation disagreement cannot admit a verifying cheating proof without a transcript break.

## References

Background references motivating Fiat–Shamir KZG-Plookup (primary-source text was not inspected for
theorem or section locators; this formalization is original):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Fiat and A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986], CRYPTO 1986.
-/

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Probability RandomOracle Turing.MultiTapeTM Cslib.Crypto Protocols.KZG
open scoped BigOperators

section SoundnessInROM

/-- Two valid degree-`≤ tSrs` representations of the same commitment word that disagree on an
evaluation point in `[0, tSrs + 1)` produce a valid `IsEncodedPlookupKZGTranscriptBreak`. -/
public theorem conflictBreak_sound (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (τ : ZMod (P.G₀.order desc)) (algPrf : PlookupFSAlgProof) (c₄ : FSCacheWord)
    (hrep : IsValidPlookupAlgCommits P desc tSrs (P.G₀.powerTable desc tSrs τ)
      algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃)
    (hc : CacheRepsValid P desc tSrs (P.G₀.powerTable desc tSrs τ) c₄)
    {p₁ p₂ : List Bool × List ℕ}
    (hfind : findDisagreeingRep (P.G₀.order desc) (P.G₀.powerTable desc tSrs τ).length algPrf c₄ =
      some (p₁, p₂)) :
    let x := (pairConflictPoint (P.G₀.order desc) (P.G₀.powerTable desc tSrs τ).length p₁ p₂).getD 0
    IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ
      (buildConflictBreak P desc (P.G₀.powerTable desc tSrs τ) p₁.1 p₁.2 p₂.2 x) := by
  intro x
  let q := P.G₀.order desc
  let powers := P.G₀.powerTable desc tSrs τ
  have hqPrime : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  have hpairs : ∀ p ∈ allFSCommitPairs algPrf c₄,
      IsValidKZGAlgebraicRep P desc tSrs powers p.1 p.2 := fun p hp => by
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact (isValidPlookupAlgCommits_spec P desc tSrs powers [] algPrf hrep).1 p hp1
    · obtain ⟨⟨k, aq, r⟩, hmem, hpair⟩ := List.mem_flatMap.mp hp2
      exact (isValidAlgQueryWord_spec P desc tSrs powers (hc.2 k aq r hmem).2.1).1 p hpair
  have hmemAll := List.mem_of_find?_eq_some hfind
  have his := List.find?_some hfind
  dsimp only at his
  obtain ⟨a, ha1, ha2⟩ := List.mem_flatMap.mp hmemAll
  obtain ⟨b, hb1, hb2⟩ := List.mem_map.mp ha2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb2
  have hvalid1 := hpairs a ha1
  have hvalid2 := hpairs b hb1
  cases hpc : pairConflictPoint q powers.length a b with
  | none => rw [hpc] at his; cases his
  | some k =>
      have hpc' : pairConflictPoint (P.G₀.order desc) (tSrs + 1) a b = some k := by
        simpa only [q, powers, P.G₀.length_powerTable] using hpc
      have hk : x = k := by simp [x, hpc']
      have hcommEq : a.1 = b.1 := by
        by_contra hne
        simp [pairConflictPoint, hne] at hpc
      have hneq : evalModWord q a.2 k ≠ evalModWord q b.2 k := by
        simp only [pairConflictPoint, hcommEq, beq_self_eq_true, ↓reduceIte] at hpc
        exact decide_eq_true_eq.mp (List.find?_some
          (p := fun x => decide (evalModWord q a.2 x ≠ evalModWord q b.2 x)) hpc)
      obtain ⟨s1k1, s1k2, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ a.1 hvalid1 k
      obtain ⟨s101, _, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ a.1 hvalid1 0
      obtain ⟨s2k1, s2k2, _⟩ :=
        boundedKZGOpenSlot_valid P desc tSrs τ a.1 (hcommEq ▸ hvalid2) k
      obtain ⟨s201, _, _⟩ :=
        boundedKZGOpenSlot_valid P desc tSrs τ a.1 (hcommEq ▸ hvalid2) 0
      have hzs : ((0 * k : ℕ) : ZMod q) = (0 : ℕ) := by simp
      refine ⟨?_, ?_, Or.inl fun heq => hneq ?_⟩
      · simp only [IsValidEncodedPlookupOpenings, buildConflictBreak, hk, hzs]
        exact ⟨s1k1, s1k1, s101, s1k1, s101, s1k1, s101, s1k1, s101, s1k1⟩
      · simp only [IsValidEncodedPlookupOpenings, buildConflictBreak, hk, hzs]
        exact ⟨s2k1, s2k1, s201, s2k1, s201, s2k1, s201, s2k1, s201, s2k1⟩
      · have he1 := (PairingGroupFamily.polyDivLinear_negModNat_spec (q := q) k a.2).2
        have he2 := (PairingGroupFamily.polyDivLinear_negModNat_spec (q := q) k b.2).2
        have hz : ((evalModWord q a.2 k : ℕ) : ZMod q) = ((evalModWord q b.2 k : ℕ) : ZMod q) := by
          rw [evalModWord, evalModWord, he1, he2, ← s1k2, ← s2k2]
          simpa [buildConflictBreak, hk] using heq
        have hlt1 : evalModWord q a.2 k < q :=
          BonehBoyenSig.polyDivLinear_rem_lt (m := PrimeOrderGroupFamily.negModNat q k)
            hqPrime.out.pos a.2
        have hlt2 : evalModWord q b.2 k < q :=
          BonehBoyenSig.polyDivLinear_rem_lt (m := PrimeOrderGroupFamily.negModNat q k)
            hqPrime.out.pos b.2
        have hval := congrArg ZMod.val hz
        rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval

private theorem honestBreak_valid_openings (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (hdesc : desc ∈ (spec.setup n).support)
    (τ : ZMod (P.G₀.order desc)) (algPrf : PlookupFSAlgProof) (c₄ : FSCacheWord)
    (hrep : IsValidPlookupAlgCommits P desc (spec.tSrs n)
      (P.G₀.powerTable desc (spec.tSrs n) τ) algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃)
    (hc : CacheRepsValid P desc (spec.tSrs n) (P.G₀.powerTable desc (spec.tSrs n) τ) c₄) :
    let q := P.G₀.order desc
    let inp : BonehBoyenSig.QSDHInput P :=
      ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
    let pubBytes := (encPlookupKZGPublicInput P) (fsPubInput P spec n inp)
    let ro : PlookupFSQuery → ZMod q := fun k => ((repCache q c₄).lookup k).getD 0
    let (_, _, _, kζ) := plookupFSChallengeQueries pubBytes algPrf.proof
    let tb := buildHonestBreak P spec n inp algPrf c₄
    let tP := plookupInterp (spec.d n) (spec.ω n desc : ZMod q) (plookupTableVec spec n desc)
    tb.comms = algPrf.proof.toCommitments
        (P.G₀.encode desc (kzgCommit (KZGSRS.setup P desc (spec.tSrs n) τ) tP)) ∧
      tb.zeta = (ro kζ).val ∧
      IsValidEncodedPlookupOpenings P desc (spec.tSrs n) τ tb.comms tb.omega tb.zeta tb.open₂ ∧
      plookupOpenWordsToEvals q tb.open₂ =
        plookupKZGEvals (spec.ω n desc : ZMod q) (ro kζ)
          (ofNatCoeffList q algPrf.coeffsF) tP
          (ofNatCoeffList q algPrf.coeffsH₁) (ofNatCoeffList q algPrf.coeffsH₂)
          (ofNatCoeffList q algPrf.coeffsZ) (ofNatCoeffList q algPrf.coeffsQ) := by
  intro q inp pubBytes ro
  dsimp only [plookupFSChallengeQueries]
  let kζ := PlookupFSQuery.zeta pubBytes algPrf.proof.commF algPrf.proof.commH₁
    algPrf.proof.commH₂ algPrf.proof.commZ algPrf.proof.commQ
  let tb := buildHonestBreak P spec n inp algPrf c₄
  let tP := plookupInterp (spec.d n) (spec.ω n desc : ZMod q) (plookupTableVec spec n desc)
  have : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  let tSrs := spec.tSrs n
  let powers := P.G₀.powerTable desc tSrs τ
  let tCoeffs := plookupTableInterpCoeffs P spec n desc
  have htSpec := plookupTableInterpCoeffs_spec hdesc (P := P) (spec := spec) (n := n)
  have hcommT' := plookupTableCommitWord_eq_kzgCommit hdesc τ
  have htRep : IsValidKZGAlgebraicRep P desc tSrs powers
      (plookupTableCommitWord P spec n desc powers) tCoeffs :=
    ⟨htSpec.1, hcommT'.trans (by rw [← htSpec.2, groupMsmWord_powerTable_eq_kzgCommit])⟩
  have hzeta : tb.zeta = (ro kζ).val := by
    dsimp only [tb, buildHonestBreak, ro, kζ, plookupFSChallengeQueries]
    rw [lookup_repCache]
    cases hlu : c₄.lookup (PlookupFSQuery.zeta pubBytes algPrf.proof.commF
        algPrf.proof.commH₁ algPrf.proof.commH₂ algPrf.proof.commZ algPrf.proof.commQ) with
    | none => simp
    | some p =>
        rcases p with ⟨aq', r'⟩
        exact (ZMod.val_natCast_of_lt (hc.2 _ aq' r' (List.mem_of_lookup_eq_some hlu)).2.2).symm
  rcases hrep with ⟨hF, hH1, hH2, hZ, hQ⟩
  dsimp only [PlookupFSAlgProof.toCommit₁, PlookupFSAlgProof.toCommit₂,
    PlookupFSAlgProof.toCommit₃] at hF hH1 hH2 hZ hQ
  let ζ := tb.zeta
  let zs := (spec.ω n desc * ζ) % q
  have hzs : (zs : ZMod q) = (spec.ω n desc : ZMod q) * ro kζ := by
    rw [show zs = (spec.ω n desc * ζ) % q from rfl, ZMod.natCast_mod, Nat.cast_mul,
      show ζ = (ro kζ).val from hzeta, ZMod.natCast_zmod_val]
  have hζz : (ζ : ZMod q) = ro kζ := by rw [show ζ = (ro kζ).val from hzeta, ZMod.natCast_zmod_val]
  have hzs' : ((tb.omega * tb.zeta : ℕ) : ZMod q) = (zs : ZMod q) := by
    simp only [tb, buildHonestBreak, inp, zs, ζ, ZMod.natCast_mod, Nat.cast_mul]
  obtain ⟨sF1, sF2, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ algPrf.proof.commF hF ζ
  obtain ⟨sT1, sT2, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ _ htRep ζ
  obtain ⟨sTS1, sTS2, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ _ htRep zs
  obtain ⟨sH11, sH12, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ algPrf.proof.commH₁ hH1 ζ
  obtain ⟨sH1S1, sH1S2, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ algPrf.proof.commH₁ hH1 zs
  obtain ⟨sH21, sH22, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ algPrf.proof.commH₂ hH2 ζ
  obtain ⟨sH2S1, sH2S2, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ algPrf.proof.commH₂ hH2 zs
  obtain ⟨sZ1, sZ2, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ algPrf.proof.commZ hZ ζ
  obtain ⟨sZS1, sZS2, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ algPrf.proof.commZ hZ zs
  obtain ⟨sQ1, sQ2, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ algPrf.proof.commQ hQ ζ
  refine ⟨congrArg (fun x => algPrf.proof.toCommitments x) hcommT', hzeta,
    ⟨sF1, sT1, hzs' ▸ sTS1, sH11, hzs' ▸ sH1S1, sH21, hzs' ▸ sH2S1, sZ1, hzs' ▸ sZS1, sQ1⟩, ?_⟩
  change plookupOpenWordsToEvals q (buildHonestBreakOpenings P desc powers ζ zs algPrf tCoeffs) = _
  simp only [buildHonestBreakOpenings, plookupOpenWordsToEvals, plookupKZGEvals]
  rw [sF2, sT2, sTS2, sH12, sH1S2, sH22, sH2S2, sZ2, sZS2, sQ2, htSpec.2, hζz, hzs]

private theorem plookupCheckEq_of_not_honestBreak (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (n : ℕ) (desc : P.G₀.Desc) (hdesc : desc ∈ (spec.setup n).support)
    (τ : ZMod (P.G₀.order desc)) (algPrf : PlookupFSAlgProof) (c₄ : FSCacheWord)
    (hrep : IsValidPlookupAlgCommits P desc (spec.tSrs n)
      (P.G₀.powerTable desc (spec.tSrs n) τ) algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃)
    (hc : CacheRepsValid P desc (spec.tSrs n) (P.G₀.powerTable desc (spec.tSrs n) τ) c₄)
    (hver : plookupFSVerify P (tSrs := spec.tSrs n) τ (spec.d n) (spec.ω n desc)
      (plookupTableVec spec n desc)
      ((encPlookupKZGPublicInput P) (fsPubInput P spec n
        ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩))
      algPrf.proof (fun k => ((repCache (P.G₀.order desc) c₄).lookup k).getD 0))
    (hnobrk : ¬ IsEncodedPlookupKZGTranscriptBreak P desc (spec.tSrs n) τ
      (buildHonestBreak P spec n
        ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
        algPrf c₄)) :
    let q := P.G₀.order desc
    let inp : BonehBoyenSig.QSDHInput P :=
      ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
    let pubBytes := (encPlookupKZGPublicInput P) (fsPubInput P spec n inp)
    let ro : PlookupFSQuery → ZMod q := fun k => ((repCache q c₄).lookup k).getD 0
    let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes algPrf.proof
    let tP := plookupInterp (spec.d n) (spec.ω n desc : ZMod q) (plookupTableVec spec n desc)
    plookupCheckEq (spec.d n) (spec.ω n desc : ZMod q) (ro kβ) (ro kγ) (ro kv) (ro kζ)
      (plookupKZGEvals (spec.ω n desc : ZMod q) (ro kζ)
        (ofNatCoeffList q algPrf.coeffsF) tP
        (ofNatCoeffList q algPrf.coeffsH₁) (ofNatCoeffList q algPrf.coeffsH₂)
        (ofNatCoeffList q algPrf.coeffsZ) (ofNatCoeffList q algPrf.coeffsQ)) := by
  intro q inp pubBytes ro
  dsimp only [plookupFSChallengeQueries]
  let tP := plookupInterp (spec.d n) (spec.ω n desc : ZMod q) (plookupTableVec spec n desc)
  obtain ⟨hcomms, hzeta, hval2, hevals2⟩ :=
    honestBreak_valid_openings P spec n desc hdesc τ algPrf c₄ hrep hc
  have hval1 : IsValidEncodedPlookupOpenings P desc (spec.tSrs n) τ
      (buildHonestBreak P spec n inp algPrf c₄).comms
      (buildHonestBreak P spec n inp algPrf c₄).omega
      (buildHonestBreak P spec n inp algPrf c₄).zeta
      (buildHonestBreak P spec n inp algPrf c₄).open₁ := by
    rw [hcomms, hzeta]
    exact hver.1
  have hnoDis : ¬ PlookupOpeningsDisagree q
      (buildHonestBreak P spec n inp algPrf c₄).open₁
      (buildHonestBreak P spec n inp algPrf c₄).open₂ := fun hdis =>
    hnobrk ⟨hval1, hval2, hdis⟩
  have heqEvals : plookupOpenWordsToEvals q algPrf.proof.opens =
      plookupOpenWordsToEvals q (buildHonestBreak P spec n inp algPrf c₄).open₂ := by
    simp only [PlookupOpeningsDisagree, not_or, not_ne_iff] at hnoDis
    rcases hnoDis with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
    simp only [plookupOpenWordsToEvals, buildHonestBreak] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 ⊢
    congr 1
  rw [← hevals2, ← heqEvals]
  exact hver.2

private noncomputable def condSliceM {F : Type*} [Field F] (hasV hasB hasG : Bool) (v β γ : F)
    (T : Tensor4 F[X]) : Tensor4 F[X] :=
  let T1 := if hasG then sliceG (C γ) T else T
  let T2 := if hasB then sliceB (C β) T1 else T1
  if hasV then sliceV (C v) T2 else T2

private noncomputable def condSliceS {F : Type*} [Field F] (hasV hasB hasG : Bool) (v β γ ζ : F)
    (T : Tensor4 F[X]) : Tensor4 F :=
  evalTensor ζ (condSliceM hasV hasB hasG v β γ T)

private theorem condSliceM_eq_comm {F : Type*} [Field F] (hasV hasB hasG : Bool) (v β γ : F)
    (T : Tensor4 F[X]) :
    condSliceM hasV hasB hasG v β γ T =
      (if hasB then sliceB (C β) else id)
        ((if hasG then sliceG (C γ) else id)
          ((if hasV then sliceV (C v) else id) T)) := by
  cases hasV <;> cases hasB <;> cases hasG <;>
    simp only [condSliceM, ↓reduceIte, id_eq, Bool.false_eq_true]
  · rw [sliceV_sliceG_comm]
  · rw [sliceV_sliceB_comm]
  · rw [sliceV_sliceB_comm, sliceV_sliceG_comm]

private theorem modTensor_condSliceM {F : Type*} [Field F] {V : F[X]} (hV : V.Monic)
    (hasV hasB hasG : Bool) (v β γ : F) (T : Tensor4 F[X]) :
    modTensor V (condSliceM hasV hasB hasG v β γ T) =
      condSliceM hasV hasB hasG v β γ (modTensor V T) := by
  cases hasV <;> cases hasB <;> cases hasG <;>
    simp [condSliceM, modTensor_sliceV hV, modTensor_sliceB hV, modTensor_sliceG hV]

private theorem condSliceS_eq_scalar {F : Type*} [Field F] (hasV hasB hasG : Bool) (v β γ ζ : F)
    (T : Tensor4 F[X]) :
    condSliceS hasV hasB hasG v β γ ζ T =
      (if hasB then sliceB β else id)
        ((if hasV then sliceV v else id)
          ((if hasG then sliceG γ else id) (evalTensor ζ T))) := by
  cases hasV <;> cases hasB <;> cases hasG <;>
    simp only [condSliceS, condSliceM, ↓reduceIte, id_eq, Bool.false_eq_true,
      evalTensor_sliceV, evalTensor_sliceB, evalTensor_sliceG]
  · rw [sliceV_sliceB_comm]
  · rw [sliceV_sliceB_comm]

private theorem condSliceS_eq_v_last {F : Type*} [Field F] (hasV hasB hasG : Bool) (v β γ ζ : F)
    (T : Tensor4 F[X]) :
    condSliceS hasV hasB hasG v β γ ζ T =
      (if hasV then sliceV v else id)
        ((if hasB then sliceB β else id)
          ((if hasG then sliceG γ else id) (evalTensor ζ T))) := by
  rw [condSliceS_eq_scalar]
  cases hasV <;> cases hasB <;> cases hasG <;> simp [sliceV_sliceB_comm]

private theorem condSliceM_eq_g_last {F : Type*} [Field F] (hasV hasB hasG : Bool) (v β γ : F)
    (T : Tensor4 F[X]) :
    condSliceM hasV hasB hasG v β γ T =
      (if hasG then sliceG (C γ) else id)
        ((if hasB then sliceB (C β) else id)
          ((if hasV then sliceV (C v) else id) T)) := by
  rw [condSliceM_eq_comm]
  cases hasB <;> cases hasG <;> simp [sliceB_sliceG_comm]

private structure GoodCacheState {q : ℕ} [Fact (Nat.Prime q)] (d : ℕ) (ω : ZMod q)
    (t : Fin (d + 2) → ZMod q) (β γ v ζ : ZMod q) (Tmod Tsub : Tensor4 (ZMod q)[X])
    (fP h₁P h₂P : (ZMod q)[X]) (hasB hasG hasV hasZ : Bool) : Prop where
  diffB : hasB = true → hasG = false →
    (diffBG (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t
      (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
      (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val))).map (evalRingHom β) ≠ 0
  diffG : hasG = true → hasB = false →
    (diffBG (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t
      (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
      (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val))).eval₂ (RingHom.id _) (C γ) ≠ 0
  diffBG_eval : hasB = true → hasG = true →
    plookupEvalLHS (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t β γ ≠
      plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
        (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val))) β γ
  nonzeroM : hasZ = false → condSliceM hasV hasB hasG v β γ Tmod ≠ 0
  nonzeroS : hasZ = true → condSliceS hasV hasB hasG v β γ ζ Tsub ≠ 0

private theorem goodCacheStep_beta_nonzeroM {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    (hqt : 2 * d + 2 < q) {ω : ZMod q} (hω : IsPrimitiveRoot ω (d + 2))
    {t : Fin (d + 2) → ZMod q} {tP fP h₁P h₂P zP qP : (ZMod q)[X]}
    (htPeval : ∀ k : Fin (d + 2), tP.eval (ω ^ k.val) = t k)
    (hviol : ∃ i : Fin (d + 1), fP.eval (ω ^ i.val) ∉ Set.range t)
    {p f h1 h2 z qc : List Bool} {csF0 csH10 csH20 : List ℕ}
    {aqB aqG aqV aqZ : PlookupFSAlgQuery}
    {rB rG rV rZ : ℕ} {tl : FSCacheWord}
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl aqB (rB : ZMod q))
    (hsameB : sameFH1H2 q aqB aqZ) (hsameV : sameFH1H2Z q aqV aqZ)
    (hf : algPolyF aqZ = fP) (hh1 : algPolyH1 aqZ = h₁P) (hh2 : algPolyH2 aqZ = h₂P)
    (hz : algPolyZ aqZ = zP)
    (hlG : tl.lookup (.gamma p f h1 h2) = none ∨
      tl.lookup (.gamma p f h1 h2) = some (aqG, rG))
    (hlV : tl.lookup (.v p f h1 h2 z) = none ∨
      tl.lookup (.v p f h1 h2 z) = some (aqV, rV))
    (haqB : aqB = PlookupFSAlgQuery.beta p f h1 h2 csF0 csH10 csH20)
    (hdiffB : (tl.lookup (.gamma p f h1 h2)).isSome = false →
      (diffBG (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t
        (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
        (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val))).map (evalRingHom (rB : ZMod q)) ≠ 0)
    (hdiffBG : (tl.lookup (.gamma p f h1 h2)).isSome = true →
      plookupEvalLHS (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t (rB : ZMod q) (rG : ZMod q) ≠
        plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
          (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val))) (rB : ZMod q) (rG : ZMod q))
    (hih : GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      false (tl.lookup (.gamma p f h1 h2)).isSome
      (tl.lookup (.v p f h1 h2 z)).isSome (tl.lookup (.zeta p f h1 h2 z qc)).isSome)
    (hnz : (tl.lookup (.zeta p f h1 h2 z qc)).isSome = false) :
    condSliceM (tl.lookup (.v p f h1 h2 z)).isSome true (tl.lookup (.gamma p f h1 h2)).isSome
      (rV : ZMod q) (rB : ZMod q) (rG : ZMod q) (aggModTensor d ω fP tP h₁P h₂P zP) ≠ 0 := by
  subst haqB
  have htEq : (fun k : Fin (d + 2) => tP.eval (ω ^ k.val)) = t := funext htPeval
  have hagg := aggModTensor_slice_ne_zero (fP := fP) (tP := tP) (h₁P := h₁P) (h₂P := h₂P)
    (zP := zP) (by simpa [ZMod.card] using hqt) hω (by simpa only [htEq] using hviol)
  rw [htEq] at hagg
  rcases hlV with hvnone | hvsome
  · rw [hvnone, condSliceM_eq_comm]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, id_eq]
    cases hg : (tl.lookup (.gamma p f h1 h2)).isSome
    · simpa only [Bool.false_eq_true, ↓reduceIte, id_eq] using hagg.2.1 (rB : ZMod q) (hdiffB hg)
    · simpa only [↓reduceIte] using hagg.2.2.2 (rB : ZMod q) (rG : ZMod q) (hdiffBG hg)
  · have hmemV : (.v p f h1 h2 z, (aqV, rV)) ∈ tl := List.mem_of_lookup_eq_some hvsome
    obtain ⟨hsfV, hsh1V, hsh2V⟩ := hsameV.1
    obtain ⟨hsfB, hsh1B, hsh2B⟩ := hsameB
    have hTmod : fsAggModOf d ω tP aqV = aggModTensor d ω fP tP h₁P h₂P zP := by
      simp [fsAggModOf, hsfV, hsh1V, hsh2V, hsameV.2, hf, hh1, hh2, hz]
    have hm := hih.nonzeroM hnz
    rw [condSliceM_eq_comm] at hm
    have hT1 : (match (repCache q tl).lookup (.gamma p f h1 h2) with
        | some γ => sliceG (C γ) (sliceV (C (rV : ZMod q)) (fsAggModOf d ω tP aqV))
        | none => sliceV (C (rV : ZMod q)) (fsAggModOf d ω tP aqV)) ≠ 0 := by
      rw [hTmod]
      rcases hlG with hG | hG <;> simpa [lookup_repCache, hG, hvsome] using hm
    have hnot : sliceB (C (rB : ZMod q))
        (match (repCache q tl).lookup (.gamma p f h1 h2) with
          | some γ => sliceG (C γ) (sliceV (C (rV : ZMod q)) (fsAggModOf d ω tP aqV))
          | none => sliceV (C (rV : ZMod q)) (fsAggModOf d ω tP aqV)) ≠ 0 := fun h0 =>
      hnobad (Or.inr (Or.inr ⟨(.v p f h1 h2 z, aqV, rV), hmemV, rfl, rfl, rfl, rfl,
        ⟨(hsfB.trans hf).trans (hsfV.trans hf).symm,
          (hsh1B.trans hh1).trans (hsh1V.trans hh1).symm,
          (hsh2B.trans hh2).trans (hsh2V.trans hh2).symm⟩, hT1, h0⟩))
    rw [condSliceM_eq_comm]
    rw [hTmod] at hnot
    rcases hlG with hG | hG <;> simpa [lookup_repCache, hG, hvsome] using hnot

private theorem goodCacheStep_beta_nonzeroS {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    {ω : ZMod q} {t : Fin (d + 2) → ZMod q} {tP fP h₁P h₂P zP qP : (ZMod q)[X]}
    {p f h1 h2 z qc : List Bool} {csF0 csH10 csH20 : List ℕ}
    {aqB aqG aqV aqZ : PlookupFSAlgQuery}
    {rB rG rV rZ : ℕ} {tl : FSCacheWord}
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl aqB (rB : ZMod q))
    (hsameB : sameFH1H2 q aqB aqZ)
    (hf : algPolyF aqZ = fP) (hh1 : algPolyH1 aqZ = h₁P) (hh2 : algPolyH2 aqZ = h₂P)
    (hz : algPolyZ aqZ = zP) (hq : algPolyQ aqZ = qP)
    (hlG : tl.lookup (.gamma p f h1 h2) = none ∨
      tl.lookup (.gamma p f h1 h2) = some (aqG, rG))
    (hlV : tl.lookup (.v p f h1 h2 z) = none ∨
      tl.lookup (.v p f h1 h2 z) = some (aqV, rV))
    (hlZ : tl.lookup (.zeta p f h1 h2 z qc) = none ∨
      tl.lookup (.zeta p f h1 h2 z qc) = some (aqZ, rZ))
    (haqB : aqB = PlookupFSAlgQuery.beta p f h1 h2 csF0 csH10 csH20)
    (hih : GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      false (tl.lookup (.gamma p f h1 h2)).isSome
      (tl.lookup (.v p f h1 h2 z)).isSome (tl.lookup (.zeta p f h1 h2 z qc)).isSome)
    (hsz : (tl.lookup (.zeta p f h1 h2 z qc)).isSome = true) :
    condSliceS (tl.lookup (.v p f h1 h2 z)).isSome true (tl.lookup (.gamma p f h1 h2)).isSome
      (rV : ZMod q) (rB : ZMod q) (rG : ZMod q) (rZ : ZMod q)
      (aggSubTensor d ω fP tP h₁P h₂P zP qP) ≠ 0 := by
  subst haqB
  rcases hlZ with hznone | hzsome
  · simp [hznone] at hsz
  · have hmemZ : (.zeta p f h1 h2 z qc, (aqZ, rZ)) ∈ tl := List.mem_of_lookup_eq_some hzsome
    have hs := hih.nonzeroS hsz
    rw [condSliceS_eq_scalar] at hs
    have hTsub : fsAggSubOf d ω tP aqZ = aggSubTensor d ω fP tP h₁P h₂P zP qP := by
      simp [fsAggSubOf, hf, hh1, hh2, hz, hq]
    have hT2 : (match (repCache q tl).lookup (.v p f h1 h2 z) with
        | some v => sliceV v (match (repCache q tl).lookup (.gamma p f h1 h2) with
            | some γ => sliceG γ (evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ))
            | none => evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ))
        | none => match (repCache q tl).lookup (.gamma p f h1 h2) with
            | some γ => sliceG γ (evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ))
            | none => evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ)) ≠
        (0 : Tensor4 (ZMod q)) := by
      rw [hTsub]
      rcases hlG with hG | hG <;> rcases hlV with hV | hV <;>
        simpa [lookup_repCache, hG, hV] using hs
    have hnot : sliceB (rB : ZMod q) _ ≠ 0 := fun h0 => hnobad
      (Or.inr (Or.inr ⟨(.zeta p f h1 h2 z qc, aqZ, rZ), hmemZ,
        rfl, rfl, rfl, rfl, hsameB, hT2, h0⟩))
    rw [condSliceS_eq_scalar]
    rw [hTsub] at hnot
    rcases hlG with hG | hG <;> rcases hlV with hV | hV <;>
      simpa [lookup_repCache, hG, hV] using hnot

private theorem goodCacheStep_beta {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    (hqt : 2 * d + 2 < q) {ω : ZMod q} (hω : IsPrimitiveRoot ω (d + 2))
    {t : Fin (d + 2) → ZMod q} {tP fP h₁P h₂P zP qP : (ZMod q)[X]}
    (htPeval : ∀ k : Fin (d + 2), tP.eval (ω ^ k.val) = t k)
    (hviol : ∃ i : Fin (d + 1), fP.eval (ω ^ i.val) ∉ Set.range t)
    {p f h1 h2 z qc : List Bool} {aqB aqG aqV aqZ : PlookupFSAlgQuery}
    {rB rG rV rZ : ℕ} {tl : FSCacheWord}
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl aqB (rB : ZMod q))
    (hsameB : sameFH1H2 q aqB aqZ) (hsameV : sameFH1H2Z q aqV aqZ)
    (hf : algPolyF aqZ = fP) (hh1 : algPolyH1 aqZ = h₁P) (hh2 : algPolyH2 aqZ = h₂P)
    (hz : algPolyZ aqZ = zP) (hq : algPolyQ aqZ = qP)
    (hlG : tl.lookup (.gamma p f h1 h2) = none ∨
      tl.lookup (.gamma p f h1 h2) = some (aqG, rG))
    (hlV : tl.lookup (.v p f h1 h2 z) = none ∨
      tl.lookup (.v p f h1 h2 z) = some (aqV, rV))
    (hlZ : tl.lookup (.zeta p f h1 h2 z qc) = none ∨
      tl.lookup (.zeta p f h1 h2 z qc) = some (aqZ, rZ))
    (haqB : aqB.toFSQuery = .beta p f h1 h2)
    (hih : GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      false (tl.lookup (.gamma p f h1 h2)).isSome
      (tl.lookup (.v p f h1 h2 z)).isSome (tl.lookup (.zeta p f h1 h2 z qc)).isSome) :
    GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      true (tl.lookup (.gamma p f h1 h2)).isSome
      (tl.lookup (.v p f h1 h2 z)).isSome (tl.lookup (.zeta p f h1 h2 z qc)).isSome := by
  have hdne : diffBG (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t
      (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
      (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val)) ≠ 0 := diffBG_ne_zero hviol _ _
  cases aqB with
  | beta p0 f0 h10 h20 csF0 csH10 csH20 =>
      obtain ⟨hp0, hf0, hh10, hh20⟩ := PlookupFSQuery.beta.inj haqB
      subst p0 f0 h10 h20
      have ⟨hsfB, hsh1B, hsh2B⟩ := hsameB
      have hsf : algPolyF (.beta p f h1 h2 csF0 csH10 csH20) = fP := hsfB.trans hf
      have hsh1 : algPolyH1 (.beta p f h1 h2 csF0 csH10 csH20) = h₁P := hsh1B.trans hh1
      have hsh2 : algPolyH2 (.beta p f h1 h2 csF0 csH10 csH20) = h₂P := hsh2B.trans hh2
      have hbadF : hasBadF d ω t (.beta p f h1 h2 csF0 csH10 csH20) := by
        simpa [hasBadF, hsf] using hviol
      have hdiffB : (tl.lookup (.gamma p f h1 h2)).isSome = false →
          (diffBG (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t
            (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
            (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val))).map (evalRingHom (rB : ZMod q)) ≠ 0 := by
        intro _ h0
        exact hnobad (Or.inl ⟨hbadF, (by simpa [badDiffBG, hsf, hsh1, hsh2] using hdne),
          (by simpa [badDiffBG, hsf, hsh1, hsh2] using h0)⟩)
      have hdiffBG : (tl.lookup (.gamma p f h1 h2)).isSome = true →
          plookupEvalLHS (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t
              (rB : ZMod q) (rG : ZMod q) ≠
            plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
              (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val))) (rB : ZMod q) (rG : ZMod q) := by
        intro hg heq
        rcases hlG with hnone | hsome
        · simp [hnone] at hg
        · exact hnobad (Or.inr (Or.inl ⟨hbadF,
            (by simpa [hsome, badDiffBG, hsf, hsh1, hsh2] using And.intro (hih.diffG hg rfl) heq)⟩))
      exact ⟨fun _ hg => hdiffB hg, (fun _ h => nomatch h), fun _ hg => hdiffBG hg,
        fun hnz => goodCacheStep_beta_nonzeroM hqt hω htPeval hviol hnobad
          hsameB hsameV hf hh1 hh2 hz hlG hlV rfl hdiffB hdiffBG hih hnz,
        fun hsz => goodCacheStep_beta_nonzeroS hnobad hsameB
          hf hh1 hh2 hz hq hlG hlV hlZ rfl hih hsz⟩
  | gamma _ _ _ _ _ _ _ => cases haqB
  | v _ _ _ _ _ _ _ _ _ => cases haqB
  | zeta _ _ _ _ _ _ _ _ _ _ _ => cases haqB

private theorem goodCacheStep_gamma_nonzeroM {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    (hqt : 2 * d + 2 < q) {ω : ZMod q} (hω : IsPrimitiveRoot ω (d + 2))
    {t : Fin (d + 2) → ZMod q} {tP fP h₁P h₂P zP qP : (ZMod q)[X]}
    (htPeval : ∀ k : Fin (d + 2), tP.eval (ω ^ k.val) = t k)
    (hviol : ∃ i : Fin (d + 1), fP.eval (ω ^ i.val) ∉ Set.range t)
    {p f h1 h2 z qc : List Bool} {csF0 csH10 csH20 : List ℕ}
    {aqB aqG aqV aqZ : PlookupFSAlgQuery}
    {rB rG rV rZ : ℕ} {tl : FSCacheWord}
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl aqG (rG : ZMod q))
    (hsameG : sameFH1H2 q aqG aqZ) (hsameV : sameFH1H2Z q aqV aqZ)
    (hf : algPolyF aqZ = fP) (hh1 : algPolyH1 aqZ = h₁P) (hh2 : algPolyH2 aqZ = h₂P)
    (hz : algPolyZ aqZ = zP)
    (hlB : tl.lookup (.beta p f h1 h2) = none ∨
      tl.lookup (.beta p f h1 h2) = some (aqB, rB))
    (hlV : tl.lookup (.v p f h1 h2 z) = none ∨
      tl.lookup (.v p f h1 h2 z) = some (aqV, rV))
    (haqG : aqG = PlookupFSAlgQuery.gamma p f h1 h2 csF0 csH10 csH20)
    (hdiffG : (tl.lookup (.beta p f h1 h2)).isSome = false →
      (diffBG (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t
        (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
        (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val))).eval₂ (RingHom.id _) (C (rG : ZMod q)) ≠ 0)
    (hdiffBG : (tl.lookup (.beta p f h1 h2)).isSome = true →
      plookupEvalLHS (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t (rB : ZMod q) (rG : ZMod q) ≠
        plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
          (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val))) (rB : ZMod q) (rG : ZMod q))
    (hih : GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      (tl.lookup (.beta p f h1 h2)).isSome false
      (tl.lookup (.v p f h1 h2 z)).isSome (tl.lookup (.zeta p f h1 h2 z qc)).isSome)
    (hnz : (tl.lookup (.zeta p f h1 h2 z qc)).isSome = false) :
    condSliceM (tl.lookup (.v p f h1 h2 z)).isSome (tl.lookup (.beta p f h1 h2)).isSome true
      (rV : ZMod q) (rB : ZMod q) (rG : ZMod q) (aggModTensor d ω fP tP h₁P h₂P zP) ≠ 0 := by
  subst haqG
  have htEq : (fun k : Fin (d + 2) => tP.eval (ω ^ k.val)) = t := funext htPeval
  have hagg := aggModTensor_slice_ne_zero (fP := fP) (tP := tP) (h₁P := h₁P) (h₂P := h₂P)
    (zP := zP) (by simpa [ZMod.card] using hqt) hω (by simpa only [htEq] using hviol)
  rw [htEq] at hagg
  rcases hlV with hvnone | hvsome
  · rw [hvnone, condSliceM_eq_g_last]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, id_eq]
    cases hb : (tl.lookup (.beta p f h1 h2)).isSome
    · simpa only [Bool.false_eq_true, ↓reduceIte, id_eq] using hagg.2.2.1 (rG : ZMod q) (hdiffG hb)
    · simp only [↓reduceIte]
      rw [← sliceB_sliceG_comm]
      exact hagg.2.2.2 (rB : ZMod q) (rG : ZMod q) (hdiffBG hb)
  · have hmemV : (.v p f h1 h2 z, (aqV, rV)) ∈ tl := List.mem_of_lookup_eq_some hvsome
    obtain ⟨hsfV, hsh1V, hsh2V⟩ := hsameV.1
    obtain ⟨hsfG, hsh1G, hsh2G⟩ := hsameG
    have hTmod : fsAggModOf d ω tP aqV = aggModTensor d ω fP tP h₁P h₂P zP := by
      simp [fsAggModOf, hsfV, hsh1V, hsh2V, hsameV.2, hf, hh1, hh2, hz]
    have hm := hih.nonzeroM hnz
    rw [condSliceM_eq_comm] at hm
    have hT1 : (match (repCache q tl).lookup (.beta p f h1 h2) with
        | some β => sliceB (C β) (sliceV (C (rV : ZMod q)) (fsAggModOf d ω tP aqV))
        | none => sliceV (C (rV : ZMod q)) (fsAggModOf d ω tP aqV)) ≠ 0 := by
      rw [hTmod]
      rcases hlB with hB | hB <;> simpa [lookup_repCache, hB, hvsome] using hm
    have hnot : sliceG (C (rG : ZMod q)) _ ≠ 0 := fun h0 => hnobad
      (Or.inr (Or.inr ⟨(.v p f h1 h2 z, aqV, rV), hmemV, rfl, rfl, rfl, rfl,
        ⟨(hsfG.trans hf).trans (hsfV.trans hf).symm,
          (hsh1G.trans hh1).trans (hsh1V.trans hh1).symm,
          (hsh2G.trans hh2).trans (hsh2V.trans hh2).symm⟩, hT1, h0⟩))
    rw [condSliceM_eq_g_last]
    rw [hTmod] at hnot
    rcases hlB with hB | hB <;> simpa [lookup_repCache, hB, hvsome] using hnot

private theorem goodCacheStep_gamma_nonzeroS {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    {ω : ZMod q} {t : Fin (d + 2) → ZMod q} {tP fP h₁P h₂P zP qP : (ZMod q)[X]}
    {p f h1 h2 z qc : List Bool} {csF0 csH10 csH20 : List ℕ}
    {aqB aqG aqV aqZ : PlookupFSAlgQuery}
    {rB rG rV rZ : ℕ} {tl : FSCacheWord}
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl aqG (rG : ZMod q))
    (hsameG : sameFH1H2 q aqG aqZ)
    (hf : algPolyF aqZ = fP) (hh1 : algPolyH1 aqZ = h₁P) (hh2 : algPolyH2 aqZ = h₂P)
    (hz : algPolyZ aqZ = zP) (hq : algPolyQ aqZ = qP)
    (hlB : tl.lookup (.beta p f h1 h2) = none ∨
      tl.lookup (.beta p f h1 h2) = some (aqB, rB))
    (hlV : tl.lookup (.v p f h1 h2 z) = none ∨
      tl.lookup (.v p f h1 h2 z) = some (aqV, rV))
    (hlZ : tl.lookup (.zeta p f h1 h2 z qc) = none ∨
      tl.lookup (.zeta p f h1 h2 z qc) = some (aqZ, rZ))
    (haqG : aqG = PlookupFSAlgQuery.gamma p f h1 h2 csF0 csH10 csH20)
    (hih : GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      (tl.lookup (.beta p f h1 h2)).isSome false
      (tl.lookup (.v p f h1 h2 z)).isSome (tl.lookup (.zeta p f h1 h2 z qc)).isSome)
    (hsz : (tl.lookup (.zeta p f h1 h2 z qc)).isSome = true) :
    condSliceS (tl.lookup (.v p f h1 h2 z)).isSome (tl.lookup (.beta p f h1 h2)).isSome true
      (rV : ZMod q) (rB : ZMod q) (rG : ZMod q) (rZ : ZMod q)
      (aggSubTensor d ω fP tP h₁P h₂P zP qP) ≠ 0 := by
  subst haqG
  rcases hlZ with hznone | hzsome
  · simp [hznone] at hsz
  · have hmemZ : (.zeta p f h1 h2 z qc, (aqZ, rZ)) ∈ tl := List.mem_of_lookup_eq_some hzsome
    have hTsub : fsAggSubOf d ω tP aqZ = aggSubTensor d ω fP tP h₁P h₂P zP qP := by
      simp [fsAggSubOf, hf, hh1, hh2, hz, hq]
    have hs := hih.nonzeroS hsz
    rw [condSliceS_eq_scalar] at hs
    have hs' : (if (tl.lookup (.v p f h1 h2 z)).isSome then sliceV (rV : ZMod q) else id)
        ((if (tl.lookup (.beta p f h1 h2)).isSome then sliceB (rB : ZMod q) else id)
          (evalTensor (rZ : ZMod q) (aggSubTensor d ω fP tP h₁P h₂P zP qP))) ≠ 0 := by
      cases hb : (tl.lookup (.beta p f h1 h2)).isSome <;>
        cases hv : (tl.lookup (.v p f h1 h2 z)).isSome <;>
        simpa [hb, hv, sliceV_sliceB_comm] using hs
    have hT2 : (match (repCache q tl).lookup (.v p f h1 h2 z) with
        | some v => sliceV v (match (repCache q tl).lookup (.beta p f h1 h2) with
            | some β => sliceB β (evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ))
            | none => evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ))
        | none => match (repCache q tl).lookup (.beta p f h1 h2) with
            | some β => sliceB β (evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ))
            | none => evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ)) ≠
        (0 : Tensor4 (ZMod q)) := by
      rw [hTsub]
      rcases hlB with hB | hB <;> rcases hlV with hV | hV <;>
        simpa [lookup_repCache, hB, hV] using hs'
    have hnot : sliceG (rG : ZMod q) _ ≠ 0 := fun h0 => hnobad
      (Or.inr (Or.inr ⟨(.zeta p f h1 h2 z qc, aqZ, rZ), hmemZ,
        rfl, rfl, rfl, rfl, hsameG, hT2, h0⟩))
    rw [condSliceS_eq_scalar]
    rw [hTsub] at hnot
    have hfin : sliceG (rG : ZMod q)
        ((if (tl.lookup (.v p f h1 h2 z)).isSome then sliceV (rV : ZMod q) else id)
          ((if (tl.lookup (.beta p f h1 h2)).isSome then sliceB (rB : ZMod q) else id)
            (evalTensor (rZ : ZMod q) (aggSubTensor d ω fP tP h₁P h₂P zP qP)))) ≠ 0 := by
      rcases hlB with hB | hB <;> rcases hlV with hV | hV <;>
        simpa [lookup_repCache, hB, hV] using hnot
    cases hb : (tl.lookup (.beta p f h1 h2)).isSome <;>
      cases hv : (tl.lookup (.v p f h1 h2 z)).isSome
    · simpa [hb, hv] using hfin
    · simpa [hb, hv, sliceV_sliceG_comm] using hfin
    · simpa [hb, hv, sliceB_sliceG_comm] using hfin
    · simpa [hb, hv, sliceB_sliceG_comm, sliceV_sliceG_comm, sliceV_sliceB_comm] using hfin

private theorem goodCacheStep_gamma {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    (hqt : 2 * d + 2 < q) {ω : ZMod q} (hω : IsPrimitiveRoot ω (d + 2))
    {t : Fin (d + 2) → ZMod q} {tP fP h₁P h₂P zP qP : (ZMod q)[X]}
    (htPeval : ∀ k : Fin (d + 2), tP.eval (ω ^ k.val) = t k)
    (hviol : ∃ i : Fin (d + 1), fP.eval (ω ^ i.val) ∉ Set.range t)
    {p f h1 h2 z qc : List Bool} {aqB aqG aqV aqZ : PlookupFSAlgQuery}
    {rB rG rV rZ : ℕ} {tl : FSCacheWord}
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl aqG (rG : ZMod q))
    (hsameG : sameFH1H2 q aqG aqZ) (hsameV : sameFH1H2Z q aqV aqZ)
    (hf : algPolyF aqZ = fP) (hh1 : algPolyH1 aqZ = h₁P) (hh2 : algPolyH2 aqZ = h₂P)
    (hz : algPolyZ aqZ = zP) (hq : algPolyQ aqZ = qP)
    (hlB : tl.lookup (.beta p f h1 h2) = none ∨
      tl.lookup (.beta p f h1 h2) = some (aqB, rB))
    (hlV : tl.lookup (.v p f h1 h2 z) = none ∨
      tl.lookup (.v p f h1 h2 z) = some (aqV, rV))
    (hlZ : tl.lookup (.zeta p f h1 h2 z qc) = none ∨
      tl.lookup (.zeta p f h1 h2 z qc) = some (aqZ, rZ))
    (haqG : aqG.toFSQuery = .gamma p f h1 h2)
    (hih : GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      (tl.lookup (.beta p f h1 h2)).isSome false
      (tl.lookup (.v p f h1 h2 z)).isSome (tl.lookup (.zeta p f h1 h2 z qc)).isSome) :
    GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      (tl.lookup (.beta p f h1 h2)).isSome true
      (tl.lookup (.v p f h1 h2 z)).isSome (tl.lookup (.zeta p f h1 h2 z qc)).isSome := by
  have hdne : diffBG (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t
      (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
      (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val)) ≠ 0 := diffBG_ne_zero hviol _ _
  cases aqG with
  | gamma p0 f0 h10 h20 csF0 csH10 csH20 =>
      obtain ⟨hp0, hf0, hh10, hh20⟩ := PlookupFSQuery.gamma.inj haqG
      subst p0 f0 h10 h20
      have ⟨hsfG, hsh1G, hsh2G⟩ := hsameG
      have hsf : algPolyF (.gamma p f h1 h2 csF0 csH10 csH20) = fP := hsfG.trans hf
      have hsh1 : algPolyH1 (.gamma p f h1 h2 csF0 csH10 csH20) = h₁P := hsh1G.trans hh1
      have hsh2 : algPolyH2 (.gamma p f h1 h2 csF0 csH10 csH20) = h₂P := hsh2G.trans hh2
      have hbadF : hasBadF d ω t (.gamma p f h1 h2 csF0 csH10 csH20) := by
        simpa [hasBadF, hsf] using hviol
      have hdiffG : (tl.lookup (.beta p f h1 h2)).isSome = false →
          (diffBG (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t
            (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
            (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val))).eval₂
              (RingHom.id _) (C (rG : ZMod q)) ≠ 0 := by
        intro _ h0
        exact hnobad (Or.inl ⟨hbadF, (by simpa [badDiffBG, hsf, hsh1, hsh2] using hdne),
          (by simpa [badDiffBG, hsf, hsh1, hsh2] using h0)⟩)
      have hdiffBG : (tl.lookup (.beta p f h1 h2)).isSome = true →
          plookupEvalLHS (fun i : Fin (d + 1) => fP.eval (ω ^ i.val)) t
              (rB : ZMod q) (rG : ZMod q) ≠
            plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => h₁P.eval (ω ^ k.val))
              (fun k : Fin (d + 2) => h₂P.eval (ω ^ k.val))) (rB : ZMod q) (rG : ZMod q) := by
        intro hb heq
        rcases hlB with hnone | hsome
        · simp [hnone] at hb
        · exact hnobad (Or.inr (Or.inl ⟨hbadF,
            (by simpa [hsome, badDiffBG, hsf, hsh1, hsh2] using And.intro (hih.diffB hb rfl) heq)⟩))
      exact ⟨(fun _ h => nomatch h), fun _ hb => hdiffG hb, fun hb _ => hdiffBG hb,
        fun hnz => goodCacheStep_gamma_nonzeroM hqt hω htPeval hviol hnobad
          hsameG hsameV hf hh1 hh2 hz hlB hlV rfl hdiffG hdiffBG hih hnz,
        fun hsz => goodCacheStep_gamma_nonzeroS hnobad hsameG
          hf hh1 hh2 hz hq hlB hlV hlZ rfl hih hsz⟩
  | beta _ _ _ _ _ _ _ => cases haqG
  | v _ _ _ _ _ _ _ _ _ => cases haqG
  | zeta _ _ _ _ _ _ _ _ _ _ _ => cases haqG

private theorem goodCacheStep_v {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    {ω : ZMod q} {t : Fin (d + 2) → ZMod q} {tP fP h₁P h₂P zP qP : (ZMod q)[X]}
    {p f h1 h2 z qc : List Bool} {aqV aqZ : PlookupFSAlgQuery}
    {rB rG rV rZ : ℕ} {tl : FSCacheWord}
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl aqV (rV : ZMod q))
    (hsameV : sameFH1H2Z q aqV aqZ)
    (hf : algPolyF aqZ = fP) (hh1 : algPolyH1 aqZ = h₁P) (hh2 : algPolyH2 aqZ = h₂P)
    (hz : algPolyZ aqZ = zP) (hq : algPolyQ aqZ = qP)
    (hlB : tl.lookup (.beta p f h1 h2) = none ∨
      ∃ aqB, tl.lookup (.beta p f h1 h2) = some (aqB, rB))
    (hlG : tl.lookup (.gamma p f h1 h2) = none ∨
      ∃ aqG, tl.lookup (.gamma p f h1 h2) = some (aqG, rG))
    (hlZ : tl.lookup (.zeta p f h1 h2 z qc) = none ∨
      tl.lookup (.zeta p f h1 h2 z qc) = some (aqZ, rZ))
    (haqV : aqV.toFSQuery = .v p f h1 h2 z)
    (hih : GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      (tl.lookup (.beta p f h1 h2)).isSome (tl.lookup (.gamma p f h1 h2)).isSome
      false (tl.lookup (.zeta p f h1 h2 z qc)).isSome) :
    GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      (tl.lookup (.beta p f h1 h2)).isSome (tl.lookup (.gamma p f h1 h2)).isSome
      true (tl.lookup (.zeta p f h1 h2 z qc)).isSome := by
  cases aqV with
  | v p0 f0 h10 h20 z0 csF0 csH10 csH20 csZ0 =>
      obtain ⟨hp0, hf0, hh10, hh20, hz0⟩ := PlookupFSQuery.v.inj haqV
      subst p0 f0 h10 h20 z0
      obtain ⟨hsfV, hsh1V, hsh2V⟩ := hsameV.1
      have hTmod : fsAggModOf d ω tP (.v p f h1 h2 z csF0 csH10 csH20 csZ0) =
          aggModTensor d ω fP tP h₁P h₂P zP := by
        simp [fsAggModOf, hsfV, hsh1V, hsh2V, hsameV.2, hf, hh1, hh2, hz]
      refine ⟨hih.diffB, hih.diffG, hih.diffBG_eval, ?_, ?_⟩
      · intro hnz
        have hm := hih.nonzeroM hnz
        have hM : sliceBGPoly tl p f h1 h2
            (fsAggModOf d ω tP (.v p f h1 h2 z csF0 csH10 csH20 csZ0)) ≠ 0 := by
          rw [hTmod]
          rcases hlB with hB | ⟨_, hB⟩ <;> rcases hlG with hG | ⟨_, hG⟩ <;>
            simpa [condSliceM, sliceBGPoly, lookup_repCache, hB, hG] using hm
        have hnot : sliceV (C (rV : ZMod q))
            (sliceBGPoly tl p f h1 h2
              (fsAggModOf d ω tP (.v p f h1 h2 z csF0 csH10 csH20 csZ0))) ≠ 0 :=
          fun h0 => hnobad (Or.inl ⟨hM, h0⟩)
        rw [hTmod] at hnot
        rcases hlB with hB | ⟨_, hB⟩ <;> rcases hlG with hG | ⟨_, hG⟩ <;>
          simpa [condSliceM, sliceBGPoly, lookup_repCache, hB, hG] using hnot
      · intro hsz
        rcases hlZ with hznone | hzsome
        · simp [hznone] at hsz
        · have hmemZ : (.zeta p f h1 h2 z qc, (aqZ, rZ)) ∈ tl := List.mem_of_lookup_eq_some hzsome
          have hs := hih.nonzeroS hsz
          rw [condSliceS_eq_v_last] at hs
          have hTsub : fsAggSubOf d ω tP aqZ = aggSubTensor d ω fP tP h₁P h₂P zP qP := by
            simp [fsAggSubOf, hf, hh1, hh2, hz, hq]
          have hT1 : sliceBGScalar tl p f h1 h2
              (evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ)) ≠ 0 := by
            rw [hTsub]
            rcases hlB with hB | ⟨_, hB⟩ <;> rcases hlG with hG | ⟨_, hG⟩ <;>
              simpa [sliceBGScalar, lookup_repCache, hB, hG] using hs
          have hnot : sliceV (rV : ZMod q) _ ≠ 0 := fun h0 => hnobad (Or.inr
            ⟨(.zeta p f h1 h2 z qc, aqZ, rZ), hmemZ, rfl, rfl, rfl, rfl, rfl, hsameV, hT1, h0⟩)
          rw [condSliceS_eq_v_last]
          rw [hTsub] at hnot
          rcases hlB with hB | ⟨_, hB⟩ <;> rcases hlG with hG | ⟨_, hG⟩ <;>
            simpa [sliceBGScalar, lookup_repCache, hB, hG] using hnot
  | beta _ _ _ _ _ _ _ => cases haqV
  | gamma _ _ _ _ _ _ _ => cases haqV
  | zeta _ _ _ _ _ _ _ _ _ _ _ => cases haqV

private theorem goodCacheStep_zeta {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    (hdle : d + 1 ≤ tSrs) {ω : ZMod q} {t : Fin (d + 2) → ZMod q}
    {tP fP h₁P h₂P zP qP : (ZMod q)[X]}
    {p f h1 h2 z qc : List Bool} {aqZ : PlookupFSAlgQuery}
    {rB rG rV rZ : ℕ} {tl : FSCacheWord}
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl aqZ (rZ : ZMod q))
    (hdegZ : algDegLE tSrs aqZ)
    (hf : algPolyF aqZ = fP) (hh1 : algPolyH1 aqZ = h₁P) (hh2 : algPolyH2 aqZ = h₂P)
    (hz : algPolyZ aqZ = zP) (hq : algPolyQ aqZ = qP)
    (hlB : tl.lookup (.beta p f h1 h2) = none ∨
      ∃ aqB, tl.lookup (.beta p f h1 h2) = some (aqB, rB))
    (hlG : tl.lookup (.gamma p f h1 h2) = none ∨
      ∃ aqG, tl.lookup (.gamma p f h1 h2) = some (aqG, rG))
    (hlV : tl.lookup (.v p f h1 h2 z) = none ∨
      ∃ aqV, tl.lookup (.v p f h1 h2 z) = some (aqV, rV))
    (haqZ : aqZ.toFSQuery = .zeta p f h1 h2 z qc)
    (hih : GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      (tl.lookup (.beta p f h1 h2)).isSome (tl.lookup (.gamma p f h1 h2)).isSome
      (tl.lookup (.v p f h1 h2 z)).isSome false) :
    GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
      (aggModTensor d ω fP tP h₁P h₂P zP) (aggSubTensor d ω fP tP h₁P h₂P zP qP) fP h₁P h₂P
      (tl.lookup (.beta p f h1 h2)).isSome (tl.lookup (.gamma p f h1 h2)).isSome
      (tl.lookup (.v p f h1 h2 z)).isSome true := by
  cases aqZ with
  | zeta p0 f0 h10 h20 z0 qc0 csF0 csH10 csH20 csZ0 csQ0 =>
      obtain ⟨hp0, hf0, hh10, hh20, hz0, hqc0⟩ := PlookupFSQuery.zeta.inj haqZ
      subst p0 f0 h10 h20 z0 qc0
      refine ⟨hih.diffB, hih.diffG, hih.diffBG_eval, (fun h => nomatch h), ?_⟩
      intro _
      have hm := hih.nonzeroM rfl
      have hmon : (X ^ (d + 2) - (1 : (ZMod q)[X])).Monic := by
        rw [← C_1]
        exact monic_X_pow_sub_C 1 (by omega)
      let P := sliceVBGPoly tl p f h1 h2 z
        (fsAggSubOf d ω tP (.zeta p f h1 h2 z qc csF0 csH10 csH20 csZ0 csQ0))
      have hPeq : P = condSliceM (tl.lookup (.v p f h1 h2 z)).isSome
          (tl.lookup (.beta p f h1 h2)).isSome (tl.lookup (.gamma p f h1 h2)).isSome
          (rV : ZMod q) (rB : ZMod q) (rG : ZMod q) (aggSubTensor d ω fP tP h₁P h₂P zP qP) := by
        have hTsub : fsAggSubOf d ω tP (.zeta p f h1 h2 z qc csF0 csH10 csH20 csZ0 csQ0) =
            aggSubTensor d ω fP tP h₁P h₂P zP qP := by
          simp [fsAggSubOf, hf, hh1, hh2, hz, hq]
        dsimp only [P, sliceVBGPoly, sliceBGPoly]
        rw [hTsub]
        rcases hlB with hB | ⟨_, hB⟩ <;> rcases hlG with hG | ⟨_, hG⟩ <;>
          rcases hlV with hV | ⟨_, hV⟩ <;>
          simp [condSliceM, lookup_repCache, hB, hG, hV]
      have hmod : modTensor (X ^ (d + 2) - 1) P ≠ 0 := by
        rw [hPeq, modTensor_condSliceM hmon, modTensor_aggSubTensor]
        exact hm
      have hnot : evalTensor (rZ : ZMod q) P ≠ 0 := fun h0 =>
        hnobad ⟨hdegZ, hdle, hmod, h0⟩
      simpa [condSliceS, hPeq] using hnot
  | beta _ _ _ _ _ _ _ => cases haqZ
  | gamma _ _ _ _ _ _ _ => cases haqZ
  | v _ _ _ _ _ _ _ _ _ => cases haqZ

private theorem lookup_cons_ne {K V : Type*} [BEq K] [LawfulBEq K] {k k' : K} {v' : V}
    {tl : List (K × V)} (hne : k ≠ k') : ((k, v') :: tl).lookup k' = tl.lookup k' := by
  simp [List.lookup_cons, beq_false_of_ne hne.symm]

private theorem lookup_cons_self_isSome {K V : Type*} [BEq K] [LawfulBEq K] (k : K) (v' : V)
    (tl : List (K × V)) : (((k, v') :: tl).lookup k).isSome = true := by
  simp

private theorem lookup_sub_nodup {K V : Type*} [BEq K] [LawfulBEq K] {c₄ tl : List (K × V)}
    (hc4 : (c₄.map Prod.fst).Nodup) (hsub : ∀ e ∈ tl, e ∈ c₄) {k k0 : K} {v v0 : V}
    (hself : (k, v) ∈ c₄) (hm0 : (k0, v0) ∈ c₄) :
    (tl.lookup k0 = none ∨ tl.lookup k0 = some v0) ∧ (k = k0 → v = v0) := by
  have heq : ∀ x, (k0, x) ∈ c₄ → x = v0 := fun x hx => Option.some.inj
    (((List.lookup_eq_some_iff_mem hc4).mpr hx).symm.trans
      ((List.lookup_eq_some_iff_mem hc4).mpr hm0))
  refine ⟨?_, fun hk => heq v (hk ▸ hself)⟩
  cases hlu : tl.lookup k0 with
  | none => exact Or.inl rfl
  | some x => exact Or.inr (congrArg some (heq x (hsub _ (List.mem_of_lookup_eq_some hlu))))

private theorem goodCache_nonzero_at {q tSrs d : ℕ} [Fact (Nat.Prime q)]
    (hqt : 2 * d + 2 < q) (hdle : d + 1 ≤ tSrs) {ω : ZMod q} (hω : IsPrimitiveRoot ω (d + 2))
    {t : Fin (d + 2) → ZMod q} {tP : (ZMod q)[X]}
    (htPeval : ∀ k : Fin (d + 2), tP.eval (ω ^ k.val) = t k)
    {p f h1 h2 z qc : List Bool} {aqB aqG aqV aqZ : PlookupFSAlgQuery}
    {rB rG rV rZ : ℕ} {c₄ : FSCacheWord}
    (hc4 : (c₄.map Prod.fst).Nodup)
    (hkey4 : ∀ k aq r, (k, (aq, r)) ∈ c₄ → k = aq.toFSQuery ∧ algDegLE tSrs aq)
    (hmemB : (PlookupFSQuery.beta p f h1 h2, (aqB, rB)) ∈ c₄)
    (hmemG : (PlookupFSQuery.gamma p f h1 h2, (aqG, rG)) ∈ c₄)
    (hmemV : (PlookupFSQuery.v p f h1 h2 z, (aqV, rV)) ∈ c₄)
    (hmemZ : (PlookupFSQuery.zeta p f h1 h2 z qc, (aqZ, rZ)) ∈ c₄)
    (hsameB : sameFH1H2 q aqB aqZ) (hsameG : sameFH1H2 q aqG aqZ) (hsameV : sameFH1H2Z q aqV aqZ)
    (hviol : hasBadF d ω t aqZ) :
    ∀ {c : FSCacheWord}, (c.map Prod.fst).Nodup → (∀ e ∈ c, e ∈ c₄) →
      ¬ BadCache tSrs d ω t tP c →
      GoodCacheState d ω t (rB : ZMod q) (rG : ZMod q) (rV : ZMod q) (rZ : ZMod q)
        (fsAggModOf d ω tP aqZ) (fsAggSubOf d ω tP aqZ)
        (algPolyF aqZ) (algPolyH1 aqZ) (algPolyH2 aqZ)
        (c.lookup (.beta p f h1 h2)).isSome (c.lookup (.gamma p f h1 h2)).isSome
        (c.lookup (.v p f h1 h2 z)).isSome (c.lookup (.zeta p f h1 h2 z qc)).isSome
  | [], _, _, _ => by
      have htEq : (fun k : Fin (d + 2) => tP.eval (ω ^ k.val)) = t := funext htPeval
      have hagg := aggModTensor_slice_ne_zero (fP := algPolyF aqZ) (tP := tP)
        (h₁P := algPolyH1 aqZ) (h₂P := algPolyH2 aqZ) (zP := algPolyZ aqZ)
        (by simpa [ZMod.card] using hqt) hω (by simpa only [hasBadF, htEq] using hviol)
      exact ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
        fun _ => by simpa [condSliceM, fsAggModOf] using hagg.1, (fun h => nomatch h)⟩
  | (k, (aq, r)) :: tl, hnod, hsub, hgood => by
      obtain ⟨hna, htlNod⟩ := List.nodup_cons.mp hnod
      have hsubTl : ∀ e ∈ tl, e ∈ c₄ := fun e he => hsub e (List.mem_cons_of_mem _ he)
      have hih := goodCache_nonzero_at hqt hdle hω htPeval hc4 hkey4 hmemB hmemG hmemV hmemZ
        hsameB hsameG hsameV hviol (c := tl) htlNod hsubTl fun h => hgood (Or.inr h)
      dsimp only [fsAggModOf, fsAggSubOf] at hih ⊢
      have hnobad : ¬ BadInsertion tSrs d ω t tP tl aq (r : ZMod q) := fun h => hgood (Or.inl h)
      have hself : (k, (aq, r)) ∈ c₄ := hsub _ List.mem_cons_self
      obtain ⟨hlB, hEB⟩ := lookup_sub_nodup hc4 hsubTl hself hmemB
      obtain ⟨hlG, hEG⟩ := lookup_sub_nodup hc4 hsubTl hself hmemG
      obtain ⟨hlV, hEV⟩ := lookup_sub_nodup hc4 hsubTl hself hmemV
      obtain ⟨hlZ, hEZ⟩ := lookup_sub_nodup hc4 hsubTl hself hmemZ
      have htlNone : ∀ k0, k = k0 → (tl.lookup k0).isSome = false := fun k0 hk0 => by
        rw [List.lookup_eq_none_iff.mpr fun q0 hq0 =>
          bne_iff_ne.mpr fun h => hna (List.mem_map.mpr ⟨q0, hq0, h.symm.trans hk0.symm⟩)]
        rfl
      by_cases hkB : k = .beta p f h1 h2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hEB hkB)
        rw [htlNone _ hkB] at hih
        rw [hkB, lookup_cons_self_isSome, lookup_cons_ne (by simp), lookup_cons_ne (by simp),
          lookup_cons_ne (by simp)]
        exact goodCacheStep_beta hqt hω htPeval hviol hnobad hsameB hsameV rfl rfl rfl rfl rfl
          hlG hlV hlZ ((hkey4 _ _ _ hself).1.symm.trans hkB) hih
      · by_cases hkG : k = .gamma p f h1 h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hEG hkG)
          rw [htlNone _ hkG] at hih
          rw [hkG, lookup_cons_ne (by simp), lookup_cons_self_isSome, lookup_cons_ne (by simp),
            lookup_cons_ne (by simp)]
          exact goodCacheStep_gamma hqt hω htPeval hviol hnobad hsameG hsameV rfl rfl rfl rfl rfl
            hlB hlV hlZ ((hkey4 _ _ _ hself).1.symm.trans hkG) hih
        · by_cases hkV : k = .v p f h1 h2 z
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hEV hkV)
            rw [htlNone _ hkV] at hih
            rw [hkV, lookup_cons_ne (by simp), lookup_cons_ne (by simp), lookup_cons_self_isSome,
              lookup_cons_ne (by simp)]
            exact goodCacheStep_v hnobad hsameV rfl rfl rfl rfl rfl
              (hlB.imp id fun h => ⟨aqB, h⟩) (hlG.imp id fun h => ⟨aqG, h⟩) hlZ
              ((hkey4 _ _ _ hself).1.symm.trans hkV) hih
          · by_cases hkZ : k = .zeta p f h1 h2 z qc
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hEZ hkZ)
              rw [htlNone _ hkZ] at hih
              rw [hkZ, lookup_cons_ne (by simp), lookup_cons_ne (by simp), lookup_cons_ne (by simp),
                lookup_cons_self_isSome]
              exact goodCacheStep_zeta hdle hnobad (hkey4 _ _ _ hself).2 rfl rfl rfl rfl rfl
                (hlB.imp id fun h => ⟨aqB, h⟩) (hlG.imp id fun h => ⟨aqG, h⟩)
                (hlV.imp id fun h => ⟨aqV, h⟩) ((hkey4 _ _ _ hself).1.symm.trans hkZ) hih
            · simpa only [lookup_cons_ne hkB, lookup_cons_ne hkG, lookup_cons_ne hkV,
                lookup_cons_ne hkZ] using hih

private theorem same_polys_of_findDisagreeingRep_none {q tSrs : ℕ} [Fact (Nat.Prime q)]
    (hle : tSrs + 1 ≤ q) (algPrf : PlookupFSAlgProof) (c₄ : FSCacheWord)
    (hnone : findDisagreeingRep q (tSrs + 1) algPrf c₄ = none) :
    ∀ {comm : List Bool} {cs₁ cs₂ : List ℕ},
      (comm, cs₁) ∈ allFSCommitPairs algPrf c₄ →
      (comm, cs₂) ∈ allFSCommitPairs algPrf c₄ →
      cs₁.length ≤ tSrs + 1 → cs₂.length ≤ tSrs + 1 →
      ofNatCoeffList q cs₁ = ofNatCoeffList q cs₂ := by
  intro comm cs₁ cs₂ hp1 hp2 hl1 hl2
  have hfn := List.find?_eq_none.mp hnone ((comm, cs₁), (comm, cs₂))
    (List.mem_flatMap.mpr ⟨(comm, cs₁), hp1, List.mem_map.mpr ⟨(comm, cs₂), hp2, rfl⟩⟩)
  have hpc : pairConflictPoint q (tSrs + 1) (comm, cs₁) (comm, cs₂) = none := by
    cases h : pairConflictPoint q (tSrs + 1) (comm, cs₁) (comm, cs₂)
    · rfl
    · simp [h] at hfn
  exact eq_of_pairConflictPoint_none hle comm hl1 hl2 hpc

private theorem sameFH1H2_of_mem_findDisagreeingRep_none {q tSrs : ℕ} [Fact (Nat.Prime q)]
    (hle : tSrs + 1 ≤ q) (algPrf : PlookupFSAlgProof) (c₄ : FSCacheWord) (pubBytes : List Bool)
    (hrep : algPrf.coeffsF.length ≤ tSrs + 1 ∧ algPrf.coeffsH₁.length ≤ tSrs + 1 ∧
      algPrf.coeffsH₂.length ≤ tSrs + 1 ∧ algPrf.coeffsZ.length ≤ tSrs + 1 ∧
      algPrf.coeffsQ.length ≤ tSrs + 1)
    (hc4 : ∀ k aq r, (k, (aq, r)) ∈ c₄ → k = aq.toFSQuery ∧ algDegLE tSrs aq)
    (hnone : findDisagreeingRep q (tSrs + 1) algPrf c₄ = none)
    {aq : PlookupFSAlgQuery} {k : PlookupFSQuery} {r : ℕ} (hm : (k, (aq, r)) ∈ c₄)
    (hk : k = .beta pubBytes algPrf.proof.commF algPrf.proof.commH₁ algPrf.proof.commH₂ ∨
      k = .gamma pubBytes algPrf.proof.commF algPrf.proof.commH₁ algPrf.proof.commH₂ ∨
      k = .v pubBytes algPrf.proof.commF algPrf.proof.commH₁ algPrf.proof.commH₂
        algPrf.proof.commZ ∨
      k = .zeta pubBytes algPrf.proof.commF algPrf.proof.commH₁ algPrf.proof.commH₂
        algPrf.proof.commZ algPrf.proof.commQ) :
    sameFH1H2 q aq (PlookupFSAlgQuery.zeta pubBytes algPrf.proof.commF algPrf.proof.commH₁
      algPrf.proof.commH₂ algPrf.proof.commZ algPrf.proof.commQ algPrf.coeffsF algPrf.coeffsH₁
      algPrf.coeffsH₂ algPrf.coeffsZ algPrf.coeffsQ) := by
  obtain ⟨hF, hH1, hH2, _, _⟩ := hrep
  obtain ⟨hkaq, hda⟩ := hc4 k aq r hm
  have hsame := fun {comm : List Bool} {cs₁ cs₂ : List ℕ} =>
    @same_polys_of_findDisagreeingRep_none q tSrs _ hle algPrf c₄ hnone comm cs₁ cs₂
  have haP : ∀ p ∈ aq.commitPairs, p ∈ allFSCommitPairs algPrf c₄ := fun p hp =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨(k, aq, r), hm, hp⟩)
  have hprF : (algPrf.proof.commF, algPrf.coeffsF) ∈ allFSCommitPairs algPrf c₄ :=
    List.mem_append_left _ (by simp [PlookupFSAlgProof.commitPairs])
  have hprH1 : (algPrf.proof.commH₁, algPrf.coeffsH₁) ∈ allFSCommitPairs algPrf c₄ :=
    List.mem_append_left _ (by simp [PlookupFSAlgProof.commitPairs])
  have hprH2 : (algPrf.proof.commH₂, algPrf.coeffsH₂) ∈ allFSCommitPairs algPrf c₄ :=
    List.mem_append_left _ (by simp [PlookupFSAlgProof.commitPairs])
  cases aq with
  | beta p' f' h1' h2' cF cH1 cH2 =>
      obtain ⟨h1d, h2d, h3d⟩ := hda
      rcases hk with h | h | h | h <;> rw [hkaq] at h
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := PlookupFSQuery.beta.inj h
        exact ⟨hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprF h1d hF,
          hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprH1 h2d hH1,
          hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprH2 h3d hH2⟩
      · cases h
      · cases h
      · cases h
  | gamma p' f' h1' h2' cF cH1 cH2 =>
      obtain ⟨h1d, h2d, h3d⟩ := hda
      rcases hk with h | h | h | h <;> rw [hkaq] at h
      · cases h
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := PlookupFSQuery.gamma.inj h
        exact ⟨hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprF h1d hF,
          hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprH1 h2d hH1,
          hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprH2 h3d hH2⟩
      · cases h
      · cases h
  | v p' f' h1' h2' z' cF cH1 cH2 cZ =>
      obtain ⟨h1d, h2d, h3d, _⟩ := hda
      rcases hk with h | h | h | h <;> rw [hkaq] at h
      · cases h
      · cases h
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := PlookupFSQuery.v.inj h
        exact ⟨hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprF h1d hF,
          hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprH1 h2d hH1,
          hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprH2 h3d hH2⟩
      · cases h
  | zeta p' f' h1' h2' z' q' cF cH1 cH2 cZ cQ =>
      obtain ⟨h1d, h2d, h3d, _, _⟩ := hda
      rcases hk with h | h | h | h <;> rw [hkaq] at h
      · cases h
      · cases h
      · cases h
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := PlookupFSQuery.zeta.inj h
        exact ⟨hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprF h1d hF,
          hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprH1 h2d hH1,
          hsame (haP _ (by simp [PlookupFSAlgQuery.commitPairs])) hprH2 h3d hH2⟩

private theorem sameZ_sameQ_of_findDisagreeingRep_none {q tSrs : ℕ} [Fact (Nat.Prime q)]
    (hle : tSrs + 1 ≤ q) (algPrf : PlookupFSAlgProof) (c₄ : FSCacheWord) (pubBytes : List Bool)
    (hrep : algPrf.coeffsF.length ≤ tSrs + 1 ∧ algPrf.coeffsH₁.length ≤ tSrs + 1 ∧
      algPrf.coeffsH₂.length ≤ tSrs + 1 ∧ algPrf.coeffsZ.length ≤ tSrs + 1 ∧
      algPrf.coeffsQ.length ≤ tSrs + 1)
    (hc4 : ∀ k aq r, (k, (aq, r)) ∈ c₄ → k = aq.toFSQuery ∧ algDegLE tSrs aq)
    (hnone : findDisagreeingRep q (tSrs + 1) algPrf c₄ = none)
    {aqV aqZ : PlookupFSAlgQuery} {rV rZ : ℕ}
    (hmV : (.v pubBytes algPrf.proof.commF algPrf.proof.commH₁ algPrf.proof.commH₂
      algPrf.proof.commZ, (aqV, rV)) ∈ c₄)
    (hmZ : (.zeta pubBytes algPrf.proof.commF algPrf.proof.commH₁ algPrf.proof.commH₂
      algPrf.proof.commZ algPrf.proof.commQ, (aqZ, rZ)) ∈ c₄) :
    algPolyZ (q := q) aqV = ofNatCoeffList q algPrf.coeffsZ ∧
      algPolyZ (q := q) aqZ = ofNatCoeffList q algPrf.coeffsZ ∧
      algPolyQ (q := q) aqZ = ofNatCoeffList q algPrf.coeffsQ := by
  obtain ⟨_, _, _, hZ, hQ⟩ := hrep
  have hsame := fun {comm : List Bool} {cs₁ cs₂ : List ℕ} =>
    @same_polys_of_findDisagreeingRep_none q tSrs _ hle algPrf c₄ hnone comm cs₁ cs₂
  obtain ⟨hkV, hdV⟩ := hc4 _ aqV rV hmV
  obtain ⟨hkZ, hdZ⟩ := hc4 _ aqZ rZ hmZ
  have hprZ : (algPrf.proof.commZ, algPrf.coeffsZ) ∈ allFSCommitPairs algPrf c₄ :=
    List.mem_append_left _ (by simp [PlookupFSAlgProof.commitPairs])
  have hprQ : (algPrf.proof.commQ, algPrf.coeffsQ) ∈ allFSCommitPairs algPrf c₄ :=
    List.mem_append_left _ (by simp [PlookupFSAlgProof.commitPairs])
  have hvZ : algPolyZ (q := q) aqV = ofNatCoeffList q algPrf.coeffsZ := by
    cases aqV with
    | v p' f' h1' h2' z' cF cH1 cH2 cZ =>
        obtain ⟨_, _, _, hdZ'⟩ := hdV
        simp only [PlookupFSAlgQuery.toFSQuery] at hkV
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := PlookupFSQuery.v.inj hkV.symm
        exact hsame (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(_, _, rV), hmV,
          by simp [PlookupFSAlgQuery.commitPairs]⟩)) hprZ hdZ' hZ
    | beta _ _ _ _ _ _ _ => simp [PlookupFSAlgQuery.toFSQuery] at hkV
    | gamma _ _ _ _ _ _ _ => simp [PlookupFSAlgQuery.toFSQuery] at hkV
    | zeta _ _ _ _ _ _ _ _ _ _ _ => simp [PlookupFSAlgQuery.toFSQuery] at hkV
  have hzZQ : algPolyZ (q := q) aqZ = ofNatCoeffList q algPrf.coeffsZ ∧
      algPolyQ (q := q) aqZ = ofNatCoeffList q algPrf.coeffsQ := by
    cases aqZ with
    | zeta p' f' h1' h2' z' q' cF cH1 cH2 cZ cQ =>
        obtain ⟨_, _, _, hdZ', hdQ'⟩ := hdZ
        simp only [PlookupFSAlgQuery.toFSQuery] at hkZ
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := PlookupFSQuery.zeta.inj hkZ.symm
        exact ⟨hsame (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(_, _, rZ), hmZ,
            by simp [PlookupFSAlgQuery.commitPairs]⟩)) hprZ hdZ' hZ,
          hsame (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(_, _, rZ), hmZ,
            by simp [PlookupFSAlgQuery.commitPairs]⟩)) hprQ hdQ' hQ⟩
    | beta _ _ _ _ _ _ _ => simp [PlookupFSAlgQuery.toFSQuery] at hkZ
    | gamma _ _ _ _ _ _ _ => simp [PlookupFSAlgQuery.toFSQuery] at hkZ
    | v _ _ _ _ _ _ _ _ _ => simp [PlookupFSAlgQuery.toFSQuery] at hkZ
  exact ⟨hvZ, hzZQ.1, hzZQ.2⟩

private theorem evalTensor_zero_of_plookupCheckEq {q d : ℕ} [Fact (Nat.Prime q)]
    {ω β γ v ζ : ZMod q} {fP tP h₁P h₂P zP qP : (ZMod q)[X]}
    (hchk : plookupCheckEq d ω β γ v ζ
      (plookupKZGEvals ω ζ fP tP h₁P h₂P zP qP)) :
    condSliceS true true true v β γ ζ (aggSubTensor d ω fP tP h₁P h₂P zP qP) = 0 := by
  have heval := (plookupCheckEq_honest d ω β γ v ζ fP tP h₁P h₂P zP qP).mp hchk
  have h000 : evalTensor ζ (sliceV (C v) (sliceB (C β) (sliceG (C γ)
      (aggSubTensor d ω fP tP h₁P h₂P zP qP)))) 0 0 0 = 0 := by
    rw [← evalTensor_slice_aggSubTensor]
    exact sub_eq_zero.mpr heval
  ext i a b
  have hi0 : i ≠ 0 → evalTensor ζ (sliceV (C v) (sliceB (C β) (sliceG (C γ)
      (aggSubTensor d ω fP tP h₁P h₂P zP qP)))) i a b = 0 := fun hi => by
    have : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
    simp [evalTensor, sliceV, sliceVec, this]
  have ha0 : a ≠ 0 → evalTensor ζ (sliceV (C v) (sliceB (C β) (sliceG (C γ)
      (aggSubTensor d ω fP tP h₁P h₂P zP qP)))) i a b = 0 := fun ha => by
    have : a.val ≠ 0 := fun hv => ha (Fin.ext hv)
    rw [sliceV_sliceB_comm]
    simp [evalTensor, sliceB, sliceVec, this]
  have hb0 : b ≠ 0 → evalTensor ζ (sliceV (C v) (sliceB (C β) (sliceG (C γ)
      (aggSubTensor d ω fP tP h₁P h₂P zP qP)))) i a b = 0 := fun hb => by
    have : b.val ≠ 0 := fun hv => hb (Fin.ext hv)
    rw [sliceB_sliceG_comm, sliceV_sliceG_comm]
    simp [evalTensor, sliceG, sliceVec, this]
  by_cases hi : i = 0
  · by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst hi ha hb
        simpa [condSliceS, condSliceM] using h000
      · simpa [condSliceS, condSliceM] using hb0 hb
    · simpa [condSliceS, condSliceM] using ha0 ha
  · simpa [condSliceS, condSliceM] using hi0 hi

/-- A good, valid, conflict-free random-oracle cache containing all four transcript queries cannot
yield a verifying cheating proof without triggering `buildHonestBreak`. -/
public theorem not_badCache_contradiction (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (hdesc : desc ∈ (spec.setup n).support)
    (τ : ZMod (P.G₀.order desc))
    (hqt : 2 * spec.d n + 2 < P.G₀.order desc) (hle : spec.tSrs n + 1 ≤ P.G₀.order desc)
    (algPrf : PlookupFSAlgProof) (c₄ : FSCacheWord)
    (hrep : IsValidPlookupAlgCommits P desc (spec.tSrs n)
      (P.G₀.powerTable desc (spec.tSrs n) τ) algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃)
    (hc : CacheRepsValid P desc (spec.tSrs n) (P.G₀.powerTable desc (spec.tSrs n) τ) c₄)
    (hgood : ¬ BadCache (spec.tSrs n) (spec.d n) (spec.ω n desc : ZMod (P.G₀.order desc))
      (plookupTableVec spec n desc)
      (plookupInterp (spec.d n) (spec.ω n desc : ZMod (P.G₀.order desc))
        (plookupTableVec spec n desc)) c₄)
    (hfind : findDisagreeingRep (P.G₀.order desc)
      (P.G₀.powerTable desc (spec.tSrs n) τ).length algPrf c₄ = none)
    (hkeys : let pubBytes := (encPlookupKZGPublicInput P) (fsPubInput P spec n
        ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩)
      let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes algPrf.proof
      (∃ p, c₄.lookup kβ = some p) ∧ (∃ p, c₄.lookup kγ = some p) ∧
        (∃ p, c₄.lookup kv = some p) ∧ (∃ p, c₄.lookup kζ = some p))
    (hver : plookupFSVerify P (tSrs := spec.tSrs n) τ (spec.d n) (spec.ω n desc)
      (plookupTableVec spec n desc)
      ((encPlookupKZGPublicInput P) (fsPubInput P spec n
        ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩))
      algPrf.proof (fun k => ((repCache (P.G₀.order desc) c₄).lookup k).getD 0))
    (hviol : ∃ i : Fin (spec.d n + 1),
      (ofNatCoeffList (P.G₀.order desc) algPrf.coeffsF).eval
        ((spec.ω n desc : ZMod (P.G₀.order desc)) ^ (i : ℕ)) ∉
          Set.range (plookupTableVec spec n desc))
    (hnobrk : ¬ IsEncodedPlookupKZGTranscriptBreak P desc (spec.tSrs n) τ
      (buildHonestBreak P spec n
        ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
        algPrf c₄)) : False := by
  let q := P.G₀.order desc
  have : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  let ω : ZMod q := spec.ω n desc
  let t := plookupTableVec spec n desc
  let tP := plookupInterp (spec.d n) ω t
  let pubBytes := (encPlookupKZGPublicInput P) (fsPubInput P spec n
    ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩)
  dsimp only [plookupFSChallengeQueries] at hkeys
  obtain ⟨⟨⟨aqB, rB⟩, hlB⟩, ⟨⟨aqG, rG⟩, hlG⟩, ⟨⟨aqV, rV⟩, hlV⟩, ⟨⟨aqZ, rZ⟩, hlZ⟩⟩ := hkeys
  rw [P.G₀.length_powerTable] at hfind
  have hc4 : ∀ k aq r, (k, (aq, r)) ∈ c₄ → k = aq.toFSQuery ∧ algDegLE (spec.tSrs n) aq :=
    fun k aq r hm => ⟨(hc.2 k aq r hm).1,
      (isValidAlgQueryWord_spec P desc (spec.tSrs n) _ (hc.2 k aq r hm).2.1).2⟩
  have hrepLen := And.intro hrep.1.1 (And.intro hrep.2.1.1
    (And.intro hrep.2.2.1.1 (And.intro hrep.2.2.2.1.1 hrep.2.2.2.2.1)))
  have hB0 := sameFH1H2_of_mem_findDisagreeingRep_none hle algPrf c₄ pubBytes hrepLen hc4 hfind
    (List.mem_of_lookup_eq_some hlB) (Or.inl rfl)
  have hG0 := sameFH1H2_of_mem_findDisagreeingRep_none hle algPrf c₄ pubBytes hrepLen hc4 hfind
    (List.mem_of_lookup_eq_some hlG) (Or.inr (Or.inl rfl))
  have hV0 := sameFH1H2_of_mem_findDisagreeingRep_none hle algPrf c₄ pubBytes hrepLen hc4 hfind
    (List.mem_of_lookup_eq_some hlV) (Or.inr (Or.inr (Or.inl rfl)))
  have hZ0 := sameFH1H2_of_mem_findDisagreeingRep_none hle algPrf c₄ pubBytes hrepLen hc4 hfind
    (List.mem_of_lookup_eq_some hlZ) (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨hvZ, hzZ, hqZ⟩ := sameZ_sameQ_of_findDisagreeingRep_none hle algPrf c₄ pubBytes hrepLen
    hc4 hfind (List.mem_of_lookup_eq_some hlV) (List.mem_of_lookup_eq_some hlZ)
  have hviolZ : hasBadF (spec.d n) ω t aqZ := by
    dsimp only [hasBadF, ω, t]
    rw [hZ0.1]
    exact hviol
  have hgc := goodCache_nonzero_at hqt (spec.d_le_tSrs n) (spec.isPrimitiveRoot_ω n desc hdesc)
    (fun k => eval_plookupInterp (spec.isPrimitiveRoot_ω n desc hdesc) t k)
    (p := pubBytes) (f := algPrf.proof.commF) (h1 := algPrf.proof.commH₁)
    (h2 := algPrf.proof.commH₂) (z := algPrf.proof.commZ) (qc := algPrf.proof.commQ)
    hc.1 hc4 (List.mem_of_lookup_eq_some hlB) (List.mem_of_lookup_eq_some hlG)
    (List.mem_of_lookup_eq_some hlV) (List.mem_of_lookup_eq_some hlZ)
    ⟨hB0.1.trans hZ0.1.symm, hB0.2.1.trans hZ0.2.1.symm, hB0.2.2.trans hZ0.2.2.symm⟩
    ⟨hG0.1.trans hZ0.1.symm, hG0.2.1.trans hZ0.2.1.symm, hG0.2.2.trans hZ0.2.2.symm⟩
    ⟨⟨hV0.1.trans hZ0.1.symm, hV0.2.1.trans hZ0.2.1.symm, hV0.2.2.trans hZ0.2.2.symm⟩,
      hvZ.trans hzZ.symm⟩ hviolZ hc.1 (fun _ h => h) hgood
  have hnzS := hgc.nonzeroS (hlZ ▸ rfl)
  have hchk := plookupCheckEq_of_not_honestBreak P spec n desc hdesc τ algPrf c₄ hrep hc hver hnobrk
  have hro : ∀ {k aq r}, c₄.lookup k = some (aq, r) →
      ((repCache q c₄).lookup k).getD 0 = (r : ZMod q) := fun h => by simp [lookup_repCache, h]
  dsimp only [plookupFSChallengeQueries] at hchk
  rw [hro hlB, hro hlG, hro hlV, hro hlZ] at hchk
  have hsubEq : fsAggSubOf (spec.d n) ω tP aqZ = aggSubTensor (spec.d n) ω
      (ofNatCoeffList q algPrf.coeffsF) tP (ofNatCoeffList q algPrf.coeffsH₁)
      (ofNatCoeffList q algPrf.coeffsH₂) (ofNatCoeffList q algPrf.coeffsZ)
      (ofNatCoeffList q algPrf.coeffsQ) := by
    simp only [fsAggSubOf, hZ0.1, hZ0.2.1, hZ0.2.2, hzZ, hqZ]
    rfl
  dsimp only [pubBytes] at hnzS
  rw [hlB, hlG, hlV] at hnzS
  exact hnzS (hsubEq ▸ evalTensor_zero_of_plookupCheckEq hchk)

end SoundnessInROM

end Cslib.Crypto.Protocols.Plookup
