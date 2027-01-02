/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.BavcCompleteness
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.SoundnessBounds
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Algebra
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Grinding
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete `vole-mole-rs` VOLEitH Transcript Binding, Opening Canonicality, and Algebra

This module formalizes the deterministic transcript-binding, opening-canonicality, and algebraic
layers needed for strong simulation extractability (`StrongSimExtWin`, closing part of
https://github.com/cslib-community/cslib-frontier/issues/24661) of the concrete FAEST v3
VOLE-in-the-Head (`VoleVitH`) construction in `vole-mole-rs` (commit `653e0e88`,
`src/voleith/{mod,bavc,vole,kos,qs,params}.rs`).

## Main definitions

* `VoleVitHProof`, `BAVCLeafTable`, `copathNodesList`, `bavcOpenPaddingOk`, `copathSeedMap`,
  `bavcReconstructLeafSeeds`, `bavcReconstructLeafDigests`: 9-field wire layout and OneTree BAVC
  canonical reconstruction with trailing zero-padding (`bavc.rs:244`).
* `H09Input`, `H10Input`, `H11Input`, `VoleVitHTranscriptOracles`, `voleVitHH09Query`,
  `voleVitHH10Query`, `voleVitHH11Query`, `voleVitHVerifyDet`, `VoleVitHCollisionOn`: concrete
  `H_01`/`H_04`/`H_08`/`H_09`/`H_10`/`H_11` transcript chain and localized collision disjunction.
* `VithQsKey`, `vithQsWeight`, `vithQsLeadCoeff`, `vithQsFullReply`, `vithQsBatchPoly`,
  `vithQsVerifierCheck`, `vithJoinVec`, `vithChalBits`, `vithChalField`, `decodeNonGrinding`,
  `vithNonGrindingToField`, `vithVerifierTreeRows`, `vithTreeU`, `vithReconstructQWit`:
  QuickSilver batched constraint algebra and multi-tree small-VOLE reconstruction.

## Main results

* `decodeAllChallenge_injective`, `exists_tree_ne_of_decodeAllChallenge_ne`: injectivity of
  grinding-checked challenge decoding (`mod.rs:461`).
* `bavc_opening_eq_or_twoBlockCollision`, `bavc_diff_delta_exposes_hidden_leaf`: exact OneTree
  opening injectivity up to localized 2-block collisions and hidden-leaf exposure across distinct
  challenges.
* `voleVitH_h11_match_eq_or_collision`: full statement-and-proof uniqueness on matched `H_11`
  queries under injective `Relation::hash_instance`.
* `strongSE_fails_without_openPaddingCheck`, `strongSE_fails_without_ctr_binding`,
  `strongSE_fails_without_grinding_zero_check`: load-bearing necessity witnesses for `bavc.rs:244`,
  `mod.rs:526`, and `mod.rs:461`, plus `em128f_exists_acceptedChallenge`.
* `toOuterMeasure_vithQsLeadCoeff_eq_zero_le`, `vithQsVerifierCheck_eq_iff_eval_eq_qsPolySum`,
  `vithReconstructQWit_add_eq`: QuickSilver batched soundness algebra and multi-tree small-VOLE
  difference identity for `StrongSimExtract`.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], BAVC, small-VOLE,
  and QuickSilver transcript specifications.
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026],
  `src/voleith/{mod,bavc,vole,kos,qs,params}.rs` (audited at commit `653e0e88`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleVitH

open Finset Cslib Cslib.Crypto.FAEST Cslib.Crypto.Protocols.VOLE Cslib.Probability
open scoped BigOperators ENNReal Polynomial

/-! ### 1. Concrete 9-Field `VoleVitHProof` and Decoded Challenge Injectivity -/

section ProofAndChallenge

/-- Concrete 9-field FAEST v3 VOLEitH proof structure matching `vole-mole-rs/src/voleith/params.rs`
(`Layout::new`): inter-tree `corrections`, CRT `cmult`, KOS `voleCheck`, witness `witCorr` (`d`),
QuickSilver `qsProof`, BAVC `open` split into `tau` hidden leaf digests (`openHidden`) and
fixed-capacity `T_open` sibling seed slots (`openSeeds`), raw `lambda`-bit `delta`, `ivPre`, and
32-bit grinding counter `ctr`. -/
@[ext]
structure VoleVitHProof (p : FaestBavcParams)
    (CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre : Type) where
  /-- Inter-tree small-VOLE corrections (`proof[off_corrections .. off_cmult]`). -/
  corrections : CorrVec
  /-- CRT multiplication-gate mask corrections (`proof[off_cmult .. off_vole_check]`). -/
  cmult : CMult
  /-- KOS VOLE consistency proof `u_tilde` (`proof[off_vole_check .. off_correction]`). -/
  voleCheck : VoleChk
  /-- Witness correction `d = u ^ w` (`proof[off_correction .. off_qs_proof]`). -/
  witCorr : WitCorr
  /-- QuickSilver degree-`(D - 1)` proof (`proof[off_qs_proof .. off_open]`). -/
  qsProof : QSPrf
  /-- Hidden-leaf commitment digests (`open[0 .. tau * 32]`). -/
  openHidden : Fin p.tau → LeafDig
  /-- Fixed-capacity OneTree co-path sibling seed slots (`open[tau * 32 .. OPEN_BYTES]`). -/
  openSeeds : Fin p.tOpen → Seed
  /-- Raw `lambda`-bit grinding challenge `delta` (`proof[off_delta .. off_iv_pre]`). -/
  delta : BitString p.lambdaBits
  /-- Pre-IV randomness (`proof[off_iv_pre .. off_ctr]`). -/
  ivPre : IVPre
  /-- 32-bit little-endian grinding counter (`proof[off_ctr .. proof_bytes]`). -/
  ctr : BitString 32
  deriving DecidableEq

/-- Per-tree leaf table indexed by `(i : Fin p.tau, j : Fin (2 ^ p.treeDepth i))`. -/
abbrev BAVCLeafTable (p : FaestBavcParams) (α : Type) : Type :=
  ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → α

private theorem exists_block_of_lt_nonGrindingBits (p : ChallengeParams) {k : ℕ}
    (hk : k < p.nonGrindingBits) :
    ∃ (i : Fin p.repetitions) (j : Fin (p.blockWidth i.val)),
      p.blockOffset i.val + j.val = k := by
  have hex : ∃ n ≤ p.repetitions, k < p.blockOffset n :=
    ⟨p.repetitions, le_rfl, p.blockOffset_repetitions.symm ▸ hk⟩
  let m := Nat.find hex
  have hm_spec : m ≤ p.repetitions ∧ k < p.blockOffset m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hlt := hm_spec.2
    rw [hm0, p.blockOffset_zero] at hlt
    omega
  have hprev : ¬ k < p.blockOffset (m - 1) := by
    intro hlt
    have hfind := Nat.find_min hex (show m - 1 < m by omega)
    exact hfind ⟨by omega, hlt⟩
  have hsucc : p.blockOffset m = p.blockOffset (m - 1) + p.blockWidth (m - 1) := by
    have h1 : (m - 1) + 1 = m := by omega
    simpa only [h1] using p.blockOffset_succ (i := m - 1)
  refine ⟨⟨m - 1, by omega⟩, ⟨k - p.blockOffset (m - 1), ?_⟩, ?_⟩
  · dsimp only
    omega
  · dsimp only
    omega

/-- **Injectivity of `decodeAllChallenge`**: because `grindingAccepted` forces all `w_grind`
trailing bits to `false` and `challengeBlock` partitions all `n_Delta = lambda - w_grind` prefix
bits, two accepting challenges with identical decoded tree indices are equal bit-for-bit. -/
theorem decodeAllChallenge_injective (p : ChallengeParams)
    {d₁ d₂ : BitString p.securityBits}
    {i₁ i₂ : ∀ i : Fin p.repetitions, Fin (2 ^ p.blockWidth i.val)}
    (h₁ : decodeAllChallenge p d₁ = some i₁) (h₂ : decodeAllChallenge p d₂ = some i₂)
    (heq : i₁ = i₂) : d₁ = d₂ := by
  have hg₁ : grindingAccepted p d₁ = true := by
    simpa only [h₁, Option.isSome_some] using (decodeAllChallenge_isSome_iff p d₁).symm
  have hg₂ : grindingAccepted p d₂ = true := by
    simpa only [h₂, Option.isSome_some] using (decodeAllChallenge_isSome_iff p d₂).symm
  have hi₁ := Option.some.inj (h₁.symm.trans (decodeAllChallenge_eq_some p d₁ hg₁))
  have hi₂ := Option.some.inj (h₂.symm.trans (decodeAllChallenge_eq_some p d₂ hg₂))
  funext k
  by_cases hlt : k.val < p.nonGrindingBits
  · obtain ⟨i, j, hidx⟩ := exists_block_of_lt_nonGrindingBits p hlt
    have hblk : challengeBlock p d₁ i = challengeBlock p d₂ i :=
      (BitString.equivFin (p.blockWidth i.val)).injective <| by
        simpa only [hi₁, hi₂] using congrFun heq i
    have hj := congrFun hblk j
    simp only [challengeBlock_apply] at hj
    have hfin : (⟨p.blockOffset i.val + j.val, by
        have hp := p.blockOffset_add_width_le i.isLt
        have hng : p.nonGrindingBits ≤ p.securityBits := Nat.sub_le _ _
        omega⟩ : Fin p.securityBits) = k := Fin.ext hidx
    simpa only [hfin] using hj
  · have hgrind := p.grindingBits_le
    have hk_lt := k.isLt
    have hjlt : k.val - p.nonGrindingBits < p.grindingBits := by
      simp only [ChallengeParams.nonGrindingBits] at *
      omega
    have hfin : (⟨p.nonGrindingBits + (k.val - p.nonGrindingBits), by
        simp only [ChallengeParams.nonGrindingBits] at *
        omega⟩ : Fin p.securityBits) = k :=
      Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hlt))
    have hb₁ := (grindingAccepted_eq_true_iff p d₁).mp hg₁ ⟨k.val - p.nonGrindingBits, hjlt⟩
    have hb₂ := (grindingAccepted_eq_true_iff p d₂).mp hg₂ ⟨k.val - p.nonGrindingBits, hjlt⟩
    rw [hfin] at hb₁ hb₂
    exact hb₁.trans hb₂.symm

/-- Contrapositive of `decodeAllChallenge_injective`: distinct accepting `delta_1 ≠ delta_2`
differ in at least one tree index `i : Fin p.tau`. -/
theorem exists_tree_ne_of_decodeAllChallenge_ne (p : FaestBavcParams)
    {d₁ d₂ : BitString p.lambdaBits}
    {i₁ i₂ : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)}
    (hne : d₁ ≠ d₂)
    (h₁ : decodeAllChallenge p.chal d₁ = some i₁)
    (h₂ : decodeAllChallenge p.chal d₂ = some i₂) :
    ∃ i : Fin p.tau, i₁ i ≠ i₂ i := by
  by_contra hall
  push Not at hall
  exact hne (decodeAllChallenge_injective p.chal h₁ h₂ (funext hall))

end ProofAndChallenge

/-! ### 2. Canonical OneTree BAVC Opening Packing and Subtree Injectivity -/

section BavcCanonicality

/-- Canonical ordered list of OneTree co-path sibling nodes in `copathSiblings p.totalLeavesL M`,
ordered by decreasing node index (matching `bavc::verify`'s reverse scan in `bavc.rs:231-243`). -/
@[expose] def copathNodesList (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    List (Fin (2 * p.totalLeavesL - 1)) :=
  (List.finRange (2 * p.totalLeavesL - 1)).reverse.filter fun x =>
    decide (x ∈ copathSiblings p.totalLeavesL
      (markedSet p.totalLeavesL (challengedLeafSet p iDelta)))

/-- `copathNodesList` has no duplicate nodes. -/
theorem copathNodesList_nodup (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    (copathNodesList p iDelta).Nodup :=
  (List.nodup_reverse.mpr (List.nodup_finRange _)).filter _

/-- Exact membership characterization for `copathNodesList`. -/
@[simp, scoped grind =]
theorem mem_copathNodesList_iff (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (x : Fin (2 * p.totalLeavesL - 1)) :
    x ∈ copathNodesList p iDelta ↔
      x ∈ copathSiblings p.totalLeavesL
        (markedSet p.totalLeavesL (challengedLeafSet p iDelta)) := by
  simp [copathNodesList]

/-- `copathNodesList` length equals the exact co-path sibling cardinality. -/
@[simp, scoped grind =]
theorem copathNodesList_length_eq (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    (copathNodesList p iDelta).length =
      (copathSiblings p.totalLeavesL
        (markedSet p.totalLeavesL (challengedLeafSet p iDelta))).card := by
  rw [← List.toFinset_card_of_nodup (copathNodesList_nodup p iDelta)]
  congr 1
  ext x
  simp [mem_copathNodesList_iff]

/-- Exact model of `bavc::verify`'s capacity and trailing-zero-padding check (`bavc.rs:235-246`):
the co-path sibling count `S` satisfies `S ≤ T_open` and every unused slot `k ≥ S` in `openSeeds`
equals `zeroSeed`. -/
@[expose] def bavcOpenPaddingOk {Seed : Type} [DecidableEq Seed]
    (zeroSeed : Seed) (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (openSeeds : Fin p.tOpen → Seed) : Bool :=
  tOpenAccepted p iDelta &&
    decide (∀ k : Fin p.tOpen, (copathNodesList p iDelta).length ≤ k.val →
      openSeeds k = zeroSeed)

/-- Propositional unfolding of `bavcOpenPaddingOk = true`. -/
@[simp, scoped grind =]
theorem bavcOpenPaddingOk_eq_true_iff {Seed : Type} [DecidableEq Seed]
    (zeroSeed : Seed) (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (openSeeds : Fin p.tOpen → Seed) :
    bavcOpenPaddingOk zeroSeed p iDelta openSeeds = true ↔
      (copathNodesList p iDelta).length ≤ p.tOpen ∧
      ∀ k : Fin p.tOpen, (copathNodesList p iDelta).length ≤ k.val →
        openSeeds k = zeroSeed := by
  simp only [bavcOpenPaddingOk, Bool.and_eq_true, tOpenAccepted, decide_eq_true_eq,
    copathNodesList_length_eq]

/-- Map a fixed-capacity `openSeeds : Fin p.tOpen → Seed` array onto OneTree node indices via
`copathNodesList` (returning `zeroSeed` off the co-path). -/
@[expose] def copathSeedMap {Seed : Type} (zeroSeed : Seed) (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (openSeeds : Fin p.tOpen → Seed)
    (node : Fin (2 * p.totalLeavesL - 1)) : Seed :=
  let nodes := copathNodesList p iDelta
  let idx := nodes.idxOf node
  if h : idx < nodes.length ∧ idx < p.tOpen then
    openSeeds ⟨idx, h.2⟩
  else
    zeroSeed

/-- On every co-path index `k < (copathNodesList p iDelta).length` (under `S ≤ T_open`),
`copathSeedMap` reads slot `k` of `openSeeds`. -/
@[scoped grind =]
theorem copathSeedMap_getElem {Seed : Type} (zeroSeed : Seed) (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (openSeeds : Fin p.tOpen → Seed)
    (hcap : (copathNodesList p iDelta).length ≤ p.tOpen)
    (k : ℕ) (hk : k < (copathNodesList p iDelta).length) :
    copathSeedMap zeroSeed p iDelta openSeeds ((copathNodesList p iDelta)[k]'hk) =
      openSeeds ⟨k, lt_of_lt_of_le hk hcap⟩ := by
  have hmem : (copathNodesList p iDelta)[k]'hk ∈ copathNodesList p iDelta := List.getElem_mem hk
  have hlt := List.idxOf_lt_length_of_mem hmem
  have hidx : (copathNodesList p iDelta).idxOf ((copathNodesList p iDelta)[k]'hk) = k :=
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (copathNodesList_nodup p iDelta))
      (a₁ := ⟨_, hlt⟩) (a₂ := ⟨k, hk⟩) (List.getElem_idxOf hlt))
  simp only [copathSeedMap, hidx, hk, lt_of_lt_of_le hk hcap, and_self, ↓reduceDIte]

/-- Reconstructed BAVC leaf seeds (`zeroSeed` at challenged leaves, `reconstructOneTreeSeed` at
every non-challenged leaf). -/
@[expose] def bavcReconstructLeafSeeds {Seed : Type} (zeroSeed : Seed) (p : FaestBavcParams)
    (expand : Seed → ℕ → Seed × Seed)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (openSeeds : Fin p.tOpen → Seed) : BAVCLeafTable p Seed := fun i j =>
  if j = iDelta i then zeroSeed
  else
    reconstructOneTreeSeed expand
      (markedSet p.totalLeavesL (challengedLeafSet p iDelta))
      (copathSeedMap zeroSeed p iDelta openSeeds)
      (posInTreeFin p i j)

/-- Reconstructed BAVC leaf digests (`openHidden i` at challenged leaves, `leafHash i` of the
reconstructed leaf seed at every non-challenged leaf), modeling `vc.hashed` in `bavc.rs:248-257`. -/
@[expose] def bavcReconstructLeafDigests {Seed LeafDig : Type} (zeroSeed : Seed)
    (p : FaestBavcParams)
    (expand : Seed → ℕ → Seed × Seed) (leafHash : Fin p.tau → Seed → LeafDig)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (openHidden : Fin p.tau → LeafDig) (openSeeds : Fin p.tOpen → Seed) :
    BAVCLeafTable p LeafDig := fun i j =>
  if j = iDelta i then openHidden i
  else leafHash i (bavcReconstructLeafSeeds zeroSeed p expand iDelta openSeeds i j)

private theorem oneTree_leaf_surjective (p : FaestBavcParams)
    (x : Fin (2 * p.totalLeavesL - 1)) (hx : p.totalLeavesL - 1 ≤ x.val) :
    ∃ (i : Fin p.tau) (j : Fin (2 ^ p.treeDepth i.val)), posInTreeFin p i j = x := by
  let S : Finset (Fin (2 * p.totalLeavesL - 1)) :=
    Finset.univ.filter fun y => p.totalLeavesL - 1 ≤ y.val
  let img : Finset (Fin (2 * p.totalLeavesL - 1)) :=
    Finset.univ.image fun q : Σ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) =>
      posInTreeFin p q.1 q.2
  have hsub : img ⊆ S := by
    intro y hy
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (posInTree_bounds p i j).1⟩
  have hcard_img : img.card = p.totalLeavesL := by
    rw [Finset.card_image_of_injective _ fun q₁ q₂ h =>
      posInTree_injective p (congrArg Fin.val h), Finset.card_univ, Fintype.card_sigma]
    simpa only [Fintype.card_fin] using sum_treeLeaves_eq_totalLeavesL p
  have hcard_S : S.card = p.totalLeavesL := by
    have hL := p.totalLeavesL_pos
    refine (Finset.card_bij (fun (y : Fin (2 * p.totalLeavesL - 1)) _ =>
        (⟨y.val - (p.totalLeavesL - 1), by omega⟩ : Fin p.totalLeavesL))
      (fun _ _ => Finset.mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ heq => Fin.ext <| by
        have h1 := (Finset.mem_filter.mp hy₁).2
        have h2 := (Finset.mem_filter.mp hy₂).2
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega)
      (fun k _ => ⟨⟨p.totalLeavesL - 1 + k.val, by
          have := k.isLt
          omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only
          omega⟩,
        Fin.ext (by
          dsimp only
          omega)⟩)).trans (by simp)
  have heq : img = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hx_mem : x ∈ img := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  obtain ⟨⟨i, j⟩, _, hij⟩ := Finset.mem_image.mp hx_mem
  exact ⟨i, j, hij⟩

private theorem reconstructOneTreeSeed_child_eq {Seed : Type*} {L : ℕ}
    (expand : Seed → ℕ → Seed × Seed) {S M : Finset (Fin (2 * L - 1))}
    (hM : IsMarkedClosure L S M) (c : Fin (2 * L - 1) → Seed)
    {u : Fin (2 * L - 1)} (hu : u.val < L - 1) (hum : u ∉ M) :
    let l : Fin (2 * L - 1) := ⟨2 * u.val + 1, by omega⟩
    let r : Fin (2 * L - 1) := ⟨2 * u.val + 2, by omega⟩
    l ∉ M ∧ r ∉ M ∧
      (reconstructOneTreeSeed expand M c l, reconstructOneTreeSeed expand M c r) =
        expand (reconstructOneTreeSeed expand M c u) u.val := by
  intro l r
  have hlr : l ∉ M ∧ r ∉ M := by
    have hiff := hM.internalMem u hu
    constructor <;> intro hm <;> exact hum (hiff.mpr (by tauto))
  have hpl : oneTreeParent l = u := Fin.ext <| by
    simp only [oneTreeParent_val, l]
    omega
  have hpr : oneTreeParent r = u := Fin.ext <| by
    simp only [oneTreeParent_val, r]
    omega
  refine ⟨hlr.1, hlr.2, Prod.ext ?_ ?_⟩
  · have hl0 : l.val ≠ 0 := by
      dsimp only [l]
      omega
    have hlpar : (l.val % 2 == 1) = true := by
      dsimp only [l]
      simp only [beq_iff_eq]
      omega
    rw [reconstructOneTreeSeed]
    simp only [hl0, hpl, hum, hlpar, ↓reduceIte]
  · have hr0 : r.val ≠ 0 := by
      dsimp only [r]
      omega
    have hrpar : (r.val % 2 == 1) = false := by
      dsimp only [r]
      simp only [beq_eq_false_iff_ne]
      omega
    conv_lhs => unfold reconstructOneTreeSeed
    simp only [hr0, hpr, hum, hrpar, Bool.false_eq_true, ↓reduceIte]

private theorem exists_unmarked_leaf_seed_ne_or_expandCollision {Seed : Type*} {L : ℕ}
    (expand : Seed → ℕ → Seed × Seed) {S M : Finset (Fin (2 * L - 1))}
    (hM : IsMarkedClosure L S M) (c₁ c₂ : Fin (2 * L - 1) → Seed) :
    ∀ k (u : Fin (2 * L - 1)), 2 * L - 1 - u.val = k → u ∉ M →
      reconstructOneTreeSeed expand M c₁ u ≠ reconstructOneTreeSeed expand M c₂ u →
      (∃ v : Fin (2 * L - 1), v.val < L - 1 ∧ v ∉ M ∧
        reconstructOneTreeSeed expand M c₁ v ≠ reconstructOneTreeSeed expand M c₂ v ∧
        expand (reconstructOneTreeSeed expand M c₁ v) v.val =
          expand (reconstructOneTreeSeed expand M c₂ v) v.val) ∨
      (∃ leaf : Fin (2 * L - 1), L - 1 ≤ leaf.val ∧ leaf ∉ M ∧
        reconstructOneTreeSeed expand M c₁ leaf ≠ reconstructOneTreeSeed expand M c₂ leaf) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hk hum hne
    by_cases hu : u.val < L - 1
    · obtain ⟨hlm, hrm, hpair₁⟩ := reconstructOneTreeSeed_child_eq expand hM c₁ hu hum
      obtain ⟨_, _, hpair₂⟩ := reconstructOneTreeSeed_child_eq expand hM c₂ hu hum
      by_cases hexp :
          expand (reconstructOneTreeSeed expand M c₁ u) u.val =
          expand (reconstructOneTreeSeed expand M c₂ u) u.val
      · exact Or.inl ⟨u, hu, hum, hne, hexp⟩
      · have hpne :
            (reconstructOneTreeSeed expand M c₁ ⟨2 * u.val + 1, by omega⟩,
             reconstructOneTreeSeed expand M c₁ ⟨2 * u.val + 2, by omega⟩) ≠
            (reconstructOneTreeSeed expand M c₂ ⟨2 * u.val + 1, by omega⟩,
             reconstructOneTreeSeed expand M c₂ ⟨2 * u.val + 2, by omega⟩) := by
          rwa [hpair₁, hpair₂]
        by_cases hl :
            reconstructOneTreeSeed expand M c₁ ⟨2 * u.val + 1, by omega⟩ =
            reconstructOneTreeSeed expand M c₂ ⟨2 * u.val + 1, by omega⟩
        · have hr :
              reconstructOneTreeSeed expand M c₁ ⟨2 * u.val + 2, by omega⟩ ≠
              reconstructOneTreeSeed expand M c₂ ⟨2 * u.val + 2, by omega⟩ :=
            fun hr => hpne (Prod.ext hl hr)
          exact ih (2 * L - 1 - (2 * u.val + 2)) (by omega) ⟨2 * u.val + 2, by omega⟩ rfl hrm hr
        · exact ih (2 * L - 1 - (2 * u.val + 1)) (by omega) ⟨2 * u.val + 1, by omega⟩ rfl hlm hl
    · exact Or.inr ⟨u, Nat.not_lt.mp hu, hum, hne⟩

/-- **Exact OneTree BAVC opening injectivity (up to localized 2-block collisions)**: for fixed
`(p, iDelta)`, two canonically zero-padded openings `(openHidden_1, openSeeds_1)` and
`(openHidden_2, openSeeds_2)` yielding identical reconstructed leaf-digest tables either are
bit-for-bit identical across all `tau` hidden hashes and all `T_open` sibling slots, or witness an
explicit 2-block collision on their actual reconstructed unmarked node seeds or non-hidden leaf
seeds. -/
theorem bavc_opening_eq_or_twoBlockCollision {Seed LeafDig : Type} [DecidableEq Seed]
    (zeroSeed : Seed) (p : FaestBavcParams)
    (expand : Seed → ℕ → Seed × Seed) (leafHash : Fin p.tau → Seed → LeafDig)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    {openHidden₁ openHidden₂ : Fin p.tau → LeafDig}
    {openSeeds₁ openSeeds₂ : Fin p.tOpen → Seed}
    (hpad₁ : bavcOpenPaddingOk zeroSeed p iDelta openSeeds₁ = true)
    (hpad₂ : bavcOpenPaddingOk zeroSeed p iDelta openSeeds₂ = true)
    (hdig : bavcReconstructLeafDigests zeroSeed p expand leafHash iDelta openHidden₁ openSeeds₁ =
            bavcReconstructLeafDigests zeroSeed p expand leafHash iDelta openHidden₂ openSeeds₂) :
    (openHidden₁ = openHidden₂ ∧ openSeeds₁ = openSeeds₂) ∨
    (∃ u : Fin (2 * p.totalLeavesL - 1), u.val < p.totalLeavesL - 1 ∧
      u ∉ markedSet p.totalLeavesL (challengedLeafSet p iDelta) ∧
      let M := markedSet p.totalLeavesL (challengedLeafSet p iDelta)
      let s₁ := reconstructOneTreeSeed expand M (copathSeedMap zeroSeed p iDelta openSeeds₁) u
      let s₂ := reconstructOneTreeSeed expand M (copathSeedMap zeroSeed p iDelta openSeeds₂) u
      s₁ ≠ s₂ ∧ expand s₁ u.val = expand s₂ u.val) ∨
    (∃ (i : Fin p.tau) (j : Fin (2 ^ p.treeDepth i.val)), j ≠ iDelta i ∧
      let s₁ := bavcReconstructLeafSeeds zeroSeed p expand iDelta openSeeds₁ i j
      let s₂ := bavcReconstructLeafSeeds zeroSeed p expand iDelta openSeeds₂ i j
      s₁ ≠ s₂ ∧ leafHash i s₁ = leafHash i s₂) := by
  have hhid : openHidden₁ = openHidden₂ := funext fun i => by
    have hi := congrFun (congrFun hdig i) (iDelta i)
    simpa only [bavcReconstructLeafDigests, ↓reduceIte] using hi
  by_cases hseeds : openSeeds₁ = openSeeds₂
  · exact Or.inl ⟨hhid, hseeds⟩
  · right
    have hcap₁ : (copathNodesList p iDelta).length ≤ p.tOpen := by grind
    have hpad1_zero : ∀ k : Fin p.tOpen,
        (copathNodesList p iDelta).length ≤ k.val → openSeeds₁ k = zeroSeed := by grind
    have hpad2_zero : ∀ k : Fin p.tOpen,
        (copathNodesList p iDelta).length ≤ k.val → openSeeds₂ k = zeroSeed := by grind
    have ⟨k, hk_ne⟩ : ∃ k : Fin p.tOpen, openSeeds₁ k ≠ openSeeds₂ k := by
      by_contra hall
      push Not at hall
      exact hseeds (funext hall)
    have hk_lt : k.val < (copathNodesList p iDelta).length := by
      by_contra hge
      exact hk_ne ((hpad1_zero k (by omega)).trans (hpad2_zero k (by omega)).symm)
    let M := markedSet p.totalLeavesL (challengedLeafSet p iDelta)
    let u := (copathNodesList p iDelta)[k.val]'hk_lt
    have hu_mem : u ∈ copathSiblings p.totalLeavesL M := by
      have : u ∈ copathNodesList p iDelta := List.getElem_mem hk_lt
      grind
    obtain ⟨hu0, hum, hpm⟩ := (Finset.mem_filter.mp hu_mem).2
    have hrec_eq (os : Fin p.tOpen → Seed) :
        reconstructOneTreeSeed expand M (copathSeedMap zeroSeed p iDelta os) u = os k := by
      conv_lhs => rw [reconstructOneTreeSeed]
      have hne0 : u.val ≠ 0 := by omega
      simp only [hne0, hpm, ↓reduceIte, u]
      have hget : copathSeedMap zeroSeed p iDelta os ((copathNodesList p iDelta)[k.val]'hk_lt) =
          os ⟨k.val, lt_of_lt_of_le hk_lt hcap₁⟩ := by grind
      simpa only [Fin.eta] using hget
    have hrec_ne :
        reconstructOneTreeSeed expand M (copathSeedMap zeroSeed p iDelta openSeeds₁) u ≠
        reconstructOneTreeSeed expand M (copathSeedMap zeroSeed p iDelta openSeeds₂) u := by
      rwa [hrec_eq openSeeds₁, hrec_eq openSeeds₂]
    have hcl := isMarkedClosure_markedSet (challengedLeafSet_leaves p iDelta)
    rcases exists_unmarked_leaf_seed_ne_or_expandCollision expand hcl _ _ _ u rfl hum hrec_ne with
      hexp | ⟨leaf, hleaf_ge, hleaf_unm, hleaf_ne⟩
    · exact Or.inl hexp
    · right
      obtain ⟨i, j, rfl⟩ := oneTree_leaf_surjective p leaf hleaf_ge
      have hji : j ≠ iDelta i := by
        intro hj
        subst hj
        exact hleaf_unm ((hcl.leafMem _ hleaf_ge).mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      have hd := congrFun (congrFun hdig i) j
      simp only [bavcReconstructLeafDigests, hji, ↓reduceIte] at hd
      refine ⟨i, j, hji, ?_, hd⟩
      simpa only [bavcReconstructLeafSeeds, hji, ↓reduceIte] using hleaf_ne

/-- **Hidden-leaf exposure across distinct accepting challenges**: if two openings under distinct
accepting challenges `d_1 ≠ d_2` yield identical leaf-digest tables, then at some tree `i` where
`i_1 i ≠ i_2 i`, the second opening's reconstructed leaf seed at `(i, i_1 i)` hashes to the first
opening's hidden-leaf digest `openHidden_1 i`. -/
theorem bavc_diff_delta_exposes_hidden_leaf {Seed LeafDig : Type}
    (zeroSeed : Seed) (p : FaestBavcParams)
    (expand₁ expand₂ : Seed → ℕ → Seed × Seed)
    (leafHash₁ leafHash₂ : Fin p.tau → Seed → LeafDig)
    {d₁ d₂ : BitString p.lambdaBits}
    {i₁ i₂ : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)}
    (hne : d₁ ≠ d₂)
    (hdec₁ : decodeAllChallenge p.chal d₁ = some i₁)
    (hdec₂ : decodeAllChallenge p.chal d₂ = some i₂)
    (openHidden₁ openHidden₂ : Fin p.tau → LeafDig)
    (openSeeds₁ openSeeds₂ : Fin p.tOpen → Seed)
    (hdig : bavcReconstructLeafDigests zeroSeed p expand₁ leafHash₁ i₁ openHidden₁ openSeeds₁ =
            bavcReconstructLeafDigests zeroSeed p expand₂ leafHash₂ i₂ openHidden₂ openSeeds₂) :
    ∃ i : Fin p.tau, i₁ i ≠ i₂ i ∧
      leafHash₂ i (bavcReconstructLeafSeeds zeroSeed p expand₂ i₂ openSeeds₂ i (i₁ i)) =
        openHidden₁ i := by
  obtain ⟨i, hi⟩ := exists_tree_ne_of_decodeAllChallenge_ne p hne hdec₁ hdec₂
  have hcell := congrFun (congrFun hdig i) (i₁ i)
  simp only [bavcReconstructLeafDigests, ↓reduceIte, hi] at hcell
  exact ⟨i, hi, hcell.symm⟩

end BavcCanonicality

/-! ### 3. Full `H_08..H_11` Transcript Chain Uniqueness Dichotomy -/

section TranscriptChain

/-- Typed input to `H_09` (`hash_chal1` in `vole-mole-rs/src/voleith/mod.rs:209-227`). -/
@[ext]
structure H09Input (MuDig CheckDig CorrVec CMult IVPre : Type) where
  /-- Instance digest `mu = H_08(encodeStmt x)`. -/
  mu : MuDig
  /-- BAVC commitment root `check = H_01(leafDigs)`. -/
  check : CheckDig
  /-- Inter-tree small-VOLE corrections. -/
  corrections : CorrVec
  /-- CRT multiplication-gate corrections. -/
  cmult : CMult
  /-- Pre-IV randomness `iv_pre`. -/
  ivPre : IVPre
  deriving DecidableEq

/-- Typed input to `H_10` (`kos::receiver` + `finish_chal2` in `mod.rs:499-510`). -/
@[ext]
structure H10Input (Chal1 VoleChk HqDig WitCorr : Type) where
  /-- First challenge `chal1`. -/
  chal1 : Chal1
  /-- KOS check proof `u_tilde`. -/
  voleCheck : VoleChk
  /-- Reconstructed KOS check tag `hq` (`v_tilde`). -/
  hq : HqDig
  /-- Witness correction `d`. -/
  witCorr : WitCorr
  deriving DecidableEq

/-- Typed input to `H_11` (`verify_commit` in `mod.rs:525-528`). -/
@[ext]
structure H11Input (Chal2 QSChk QSPrf : Type) where
  /-- Second challenge `chal2`. -/
  chal2 : Chal2
  /-- Reconstructed QuickSilver check `qs_check` (`A'_0`). -/
  qsCheck : QSChk
  /-- QuickSilver proof `A_1..A_{D-1}`. -/
  qsProof : QSPrf
  /-- 32-bit grinding counter `ctr`. -/
  ctr : BitString 32
  deriving DecidableEq

/-- Deterministic oracle and reconstruction bundle for the `vole-mole-rs` `VoleVitH` verifier. -/
structure VoleVitHTranscriptOracles (p : FaestBavcParams)
    (Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre : Type) where
  /-- Canonical zero seed used to check unused BAVC opening slots (`bavc.rs:244`). -/
  zeroSeed : Seed
  /-- Statement encoder (`Relation::hash_instance`). -/
  encodeStmt : Stmt → EncStmt
  /-- Statement digest oracle `H_08`. -/
  h08 : EncStmt → MuDig
  /-- IV derivation oracle `H_04`. -/
  h04 : IVPre × MuDig → IV
  /-- OneTree 2-block internal-node expansion under `iv`. -/
  expandNode : IV → Seed → ℕ → Seed × Seed
  /-- OneTree 2-block leaf commitment hash under `iv` and tree index. -/
  leafHash : IV → Fin p.tau → Seed → LeafDig
  /-- BAVC commitment root hash `H_01`. -/
  h01 : BAVCLeafTable p LeafDig → CheckDig
  /-- First challenge oracle `H_09`. -/
  h09 : H09Input MuDig CheckDig CorrVec CMult IVPre → Chal1
  /-- KOS receiver tag computation (`kos::receiver`). -/
  kosTag : Chal1 → IV → BitString p.lambdaBits → BAVCLeafTable p Seed →
    CorrVec → CMult → VoleChk → HqDig
  /-- Second challenge oracle `H_10`. -/
  h10 : H10Input Chal1 VoleChk HqDig WitCorr → Chal2
  /-- QuickSilver verifier check (`qs::Verifier::verify`). -/
  qsCheck : Stmt → Chal2 → IV → BitString p.lambdaBits → BAVCLeafTable p Seed →
    CorrVec → CMult → WitCorr → QSPrf → QSChk
  /-- Final grinding challenge oracle `H_11`. -/
  h11 : H11Input Chal2 QSChk QSPrf → BitString p.lambdaBits

/-- Deterministic `H_09` input computed by the `VoleVitH` verifier on `(x, prf, iDelta)`. -/
@[expose] def voleVitHH09Query {p : FaestBavcParams}
    {Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre : Type}
    (O : VoleVitHTranscriptOracles p Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre)
    (x : Stmt) (prf : VoleVitHProof p CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    H09Input MuDig CheckDig CorrVec CMult IVPre :=
  let mu := O.h08 (O.encodeStmt x)
  let iv := O.h04 (prf.ivPre, mu)
  let digs := bavcReconstructLeafDigests O.zeroSeed p (O.expandNode iv) (O.leafHash iv)
    iDelta prf.openHidden prf.openSeeds
  ⟨mu, O.h01 digs, prf.corrections, prf.cmult, prf.ivPre⟩

/-- Deterministic `H_10` input computed by the `VoleVitH` verifier on `(x, prf, iDelta)`. -/
@[expose] def voleVitHH10Query {p : FaestBavcParams}
    {Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre : Type}
    (O : VoleVitHTranscriptOracles p Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre)
    (x : Stmt) (prf : VoleVitHProof p CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    H10Input Chal1 VoleChk HqDig WitCorr :=
  let mu := O.h08 (O.encodeStmt x)
  let iv := O.h04 (prf.ivPre, mu)
  let seeds := bavcReconstructLeafSeeds O.zeroSeed p (O.expandNode iv) iDelta prf.openSeeds
  let chal1 := O.h09 (voleVitHH09Query O x prf iDelta)
  let hq := O.kosTag chal1 iv prf.delta seeds prf.corrections prf.cmult prf.voleCheck
  ⟨chal1, prf.voleCheck, hq, prf.witCorr⟩

/-- Deterministic `H_11` query computed by the `VoleVitH` verifier on `(x, prf)` when `delta`
decodes via `decodeAllChallenge`. -/
@[expose] def voleVitHH11Query {p : FaestBavcParams}
    {Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre : Type}
    (O : VoleVitHTranscriptOracles p Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre)
    (x : Stmt) (prf : VoleVitHProof p CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    H11Input Chal2 QSChk QSPrf :=
  let mu := O.h08 (O.encodeStmt x)
  let iv := O.h04 (prf.ivPre, mu)
  let seeds := bavcReconstructLeafSeeds O.zeroSeed p (O.expandNode iv) iDelta prf.openSeeds
  let chal2 := O.h10 (voleVitHH10Query O x prf iDelta)
  let qsChk := O.qsCheck x chal2 iv prf.delta seeds prf.corrections prf.cmult prf.witCorr
    prf.qsProof
  ⟨chal2, qsChk, prf.qsProof, prf.ctr⟩

/-- Exact deterministic `vole-mole-rs` `VoleVitH` verifier (`vole_reconstruct` + `verify_commit`):
checks `decodeAllChallenge`, `bavcOpenPaddingOk`, and `H_11(q11) == prf.delta`. -/
@[expose] def voleVitHVerifyDet {p : FaestBavcParams}
    {Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre : Type}
    [DecidableEq Seed]
    (O : VoleVitHTranscriptOracles p Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre)
    (x : Stmt) (prf : VoleVitHProof p CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre) :
    Bool :=
  match decodeAllChallenge p.chal prf.delta with
  | none => false
  | some iDelta =>
    bavcOpenPaddingOk O.zeroSeed p iDelta prf.openSeeds &&
      decide (O.h11 (voleVitHH11Query O x prf iDelta) = prf.delta)

/-- Localized disjunction of all concrete hash and 2-block cipher collisions on the actual oracle
queries evaluated by `(x_1, prf_1, i_1)` and `(x_2, prf_2, i_2)` when their `H_11` inputs match. -/
@[expose] def VoleVitHCollisionOn {p : FaestBavcParams}
    {Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre : Type}
    (O : VoleVitHTranscriptOracles p Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre)
    (x₁ : Stmt) (prf₁ : VoleVitHProof p CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre)
    (i₁ : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (x₂ : Stmt) (prf₂ : VoleVitHProof p CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre)
    (i₂ : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) : Prop :=
  let q10₁ := voleVitHH10Query O x₁ prf₁ i₁
  let q10₂ := voleVitHH10Query O x₂ prf₂ i₂
  let q09₁ := voleVitHH09Query O x₁ prf₁ i₁
  let q09₂ := voleVitHH09Query O x₂ prf₂ i₂
  let iv₁ := O.h04 (prf₁.ivPre, O.h08 (O.encodeStmt x₁))
  let iv₂ := O.h04 (prf₂.ivPre, O.h08 (O.encodeStmt x₂))
  let digs₁ := bavcReconstructLeafDigests O.zeroSeed p (O.expandNode iv₁) (O.leafHash iv₁)
    i₁ prf₁.openHidden prf₁.openSeeds
  let digs₂ := bavcReconstructLeafDigests O.zeroSeed p (O.expandNode iv₂) (O.leafHash iv₂)
    i₂ prf₂.openHidden prf₂.openSeeds
  (q10₁ ≠ q10₂ ∧ O.h10 q10₁ = O.h10 q10₂) ∨
  (q09₁ ≠ q09₂ ∧ O.h09 q09₁ = O.h09 q09₂) ∨
  (O.encodeStmt x₁ ≠ O.encodeStmt x₂ ∧ O.h08 (O.encodeStmt x₁) = O.h08 (O.encodeStmt x₂)) ∨
  (digs₁ ≠ digs₂ ∧ O.h01 digs₁ = O.h01 digs₂) ∨
  (iv₁ = iv₂ ∧ i₁ = i₂ ∧
    ∃ u : Fin (2 * p.totalLeavesL - 1), u.val < p.totalLeavesL - 1 ∧
      u ∉ markedSet p.totalLeavesL (challengedLeafSet p i₁) ∧
      let M := markedSet p.totalLeavesL (challengedLeafSet p i₁)
      let s₁ := reconstructOneTreeSeed (O.expandNode iv₁) M
        (copathSeedMap O.zeroSeed p i₁ prf₁.openSeeds) u
      let s₂ := reconstructOneTreeSeed (O.expandNode iv₁) M
        (copathSeedMap O.zeroSeed p i₁ prf₂.openSeeds) u
      s₁ ≠ s₂ ∧ O.expandNode iv₁ s₁ u.val = O.expandNode iv₁ s₂ u.val) ∨
  (iv₁ = iv₂ ∧ i₁ = i₂ ∧
    ∃ (i : Fin p.tau) (j : Fin (2 ^ p.treeDepth i.val)), j ≠ i₁ i ∧
      let s₁ := bavcReconstructLeafSeeds O.zeroSeed p (O.expandNode iv₁) i₁ prf₁.openSeeds i j
      let s₂ := bavcReconstructLeafSeeds O.zeroSeed p (O.expandNode iv₁) i₁ prf₂.openSeeds i j
      s₁ ≠ s₂ ∧ O.leafHash iv₁ i s₁ = O.leafHash iv₁ i s₂)

/-- **Full `H_08..H_11` statement-and-proof uniqueness dichotomy**: under injective instance
encoding (`Relation::hash_instance`), whenever two verifying `(x_1, prf_1)` and `(x_2, prf_2)`
produce identical `H_11` inputs, either `(x_1, prf_1) = (x_2, prf_2)` across the statement and all
9 proof fields, or `VoleVitHCollisionOn O x_1 prf_1 i_1 x_2 prf_2 i_2` holds on their actual
queried oracle inputs. -/
theorem voleVitH_h11_match_eq_or_collision {p : FaestBavcParams}
    {Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre : Type}
    [DecidableEq Seed]
    (O : VoleVitHTranscriptOracles p Stmt EncStmt MuDig IV CheckDig Chal1 Chal2 HqDig QSChk
      CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre)
    (henc : Function.Injective O.encodeStmt)
    {x₁ x₂ : Stmt}
    {prf₁ prf₂ : VoleVitHProof p CorrVec CMult VoleChk WitCorr QSPrf Seed LeafDig IVPre}
    {i₁ i₂ : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)}
    (hdec₁ : decodeAllChallenge p.chal prf₁.delta = some i₁)
    (hdec₂ : decodeAllChallenge p.chal prf₂.delta = some i₂)
    (hver₁ : voleVitHVerifyDet O x₁ prf₁ = true)
    (hver₂ : voleVitHVerifyDet O x₂ prf₂ = true)
    (hq11 : voleVitHH11Query O x₁ prf₁ i₁ = voleVitHH11Query O x₂ prf₂ i₂) :
    (x₁ = x₂ ∧ prf₁ = prf₂) ∨ VoleVitHCollisionOn O x₁ prf₁ i₁ x₂ prf₂ i₂ := by
  simp only [voleVitHVerifyDet, hdec₁, hdec₂, Bool.and_eq_true, decide_eq_true_eq] at hver₁ hver₂
  obtain ⟨hpad₁, hdel₁⟩ := hver₁
  obtain ⟨hpad₂, hdel₂⟩ := hver₂
  have hdelta : prf₁.delta = prf₂.delta := hdel₁.symm.trans ((congrArg O.h11 hq11).trans hdel₂)
  have hi_eq : i₁ = i₂ := Option.some.inj (hdec₁.symm.trans (hdelta ▸ hdec₂))
  subst hi_eq
  have hchal2 : (voleVitHH11Query O x₁ prf₁ i₁).chal2 = (voleVitHH11Query O x₂ prf₂ i₁).chal2 :=
    congrArg H11Input.chal2 hq11
  have hqs : prf₁.qsProof = prf₂.qsProof := congrArg H11Input.qsProof hq11
  have hctr : prf₁.ctr = prf₂.ctr := congrArg H11Input.ctr hq11
  set q09₁ := voleVitHH09Query O x₁ prf₁ i₁
  set q09₂ := voleVitHH09Query O x₂ prf₂ i₁
  set q10₁ := voleVitHH10Query O x₁ prf₁ i₁
  set q10₂ := voleVitHH10Query O x₂ prf₂ i₁
  by_cases hq10 : q10₁ = q10₂
  · have hchal1 : O.h09 q09₁ = O.h09 q09₂ := congrArg H10Input.chal1 hq10
    have hvchk : prf₁.voleCheck = prf₂.voleCheck := congrArg H10Input.voleCheck hq10
    have hwit : prf₁.witCorr = prf₂.witCorr := congrArg H10Input.witCorr hq10
    by_cases hq09 : q09₁ = q09₂
    · have hmu : O.h08 (O.encodeStmt x₁) = O.h08 (O.encodeStmt x₂) := congrArg H09Input.mu hq09
      have hchk : q09₁.check = q09₂.check := congrArg H09Input.check hq09
      have hcorrs : prf₁.corrections = prf₂.corrections := congrArg H09Input.corrections hq09
      have hcm : prf₁.cmult = prf₂.cmult := congrArg H09Input.cmult hq09
      have hivPre : prf₁.ivPre = prf₂.ivPre := congrArg H09Input.ivPre hq09
      by_cases hstmt : O.encodeStmt x₁ = O.encodeStmt x₂
      · have hx : x₁ = x₂ := henc hstmt
        set iv₁ := O.h04 (prf₁.ivPre, O.h08 (O.encodeStmt x₁))
        set iv₂ := O.h04 (prf₂.ivPre, O.h08 (O.encodeStmt x₂))
        have hiv : iv₁ = iv₂ := by simp only [iv₁, iv₂, hivPre, hmu]
        set digs₁ := bavcReconstructLeafDigests O.zeroSeed p (O.expandNode iv₁) (O.leafHash iv₁)
          i₁ prf₁.openHidden prf₁.openSeeds
        set digs₂ := bavcReconstructLeafDigests O.zeroSeed p (O.expandNode iv₂) (O.leafHash iv₂)
          i₁ prf₂.openHidden prf₂.openSeeds
        by_cases hdigs : digs₁ = digs₂
        · have hdigs' :
              bavcReconstructLeafDigests O.zeroSeed p (O.expandNode iv₁) (O.leafHash iv₁)
                i₁ prf₁.openHidden prf₁.openSeeds =
              bavcReconstructLeafDigests O.zeroSeed p (O.expandNode iv₁) (O.leafHash iv₁)
                i₁ prf₂.openHidden prf₂.openSeeds := by
            simpa only [digs₁, digs₂, hiv] using hdigs
          rcases bavc_opening_eq_or_twoBlockCollision O.zeroSeed p (O.expandNode iv₁)
              (O.leafHash iv₁) i₁ hpad₁ hpad₂ hdigs' with
            ⟨hhid, hseeds⟩ | hexp | hleaf
          · exact Or.inl ⟨hx, VoleVitHProof.ext hcorrs hcm hvchk hwit hqs hhid hseeds
              hdelta hivPre hctr⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hiv, rfl, hexp⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hiv, rfl, hleaf⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdigs, hchk⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hstmt, hmu⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨hq09, hchal1⟩))
  · exact Or.inr (Or.inl ⟨hq10, hchal2⟩)

end TranscriptChain

/-! ### 4. Load-Bearing Necessity Counterexamples for `StrongSimExtWin` -/

section NecessityCounterexamples

private def zeroEm128fIDelta :
    ∀ i : Fin em128fBavcParams.tau, Fin (2 ^ em128fBavcParams.treeDepth i.val) :=
  fun _ => ⟨0, Nat.two_pow_pos _⟩

private theorem decodeAllChallenge_zeroEm128fDelta :
    decodeAllChallenge em128fBavcParams.chal (fun _ => false) = some zeroEm128fIDelta := by
  have hgrind : grindingAccepted em128fBavcParams.chal (fun _ => false) = true := by
    rw [grindingAccepted_eq_true_iff]
    intro j
    rfl
  rw [decodeAllChallenge_eq_some em128fBavcParams.chal (fun _ => false) hgrind]
  congr 1
  funext i
  apply Fin.ext
  change (BitString.equivFin (em128fBavcParams.chal.blockWidth i.val) (fun _ => false)).val = 0
  have h0 : (BitString.equivFin (em128fBavcParams.chal.blockWidth i.val)).symm
      ⟨0, Nat.two_pow_pos _⟩ = fun _ => false := by
    funext j
    simp [BitString.equivFin_symm_apply]
  rw [← h0, Equiv.apply_symm_apply]

private theorem copathNodesList_zeroEm128f_lt_tOpen :
    (copathNodesList em128fBavcParams zeroEm128fIDelta).length < em128fBavcParams.tOpen := by
  let M := markedSet em128fBavcParams.totalLeavesL
    (challengedLeafSet em128fBavcParams zeroEm128fIDelta)
  let inBand : ℕ → Prop := fun v =>
    v < 72 ∨ (143 ≤ v ∧ v < 145) ∨ (287 ≤ v ∧ v < 290) ∨
      (575 ≤ v ∧ v < 580) ∨ (1151 ≤ v ∧ v < 1160) ∨ (2303 ≤ v ∧ v < 2320)
  have hL : em128fBavcParams.totalLeavesL = 2304 := by decide
  have hcl := isMarkedClosure_markedSet (challengedLeafSet_leaves em128fBavcParams zeroEm128fIDelta)
  have hmem_band : ∀ k (u : Fin (2 * em128fBavcParams.totalLeavesL - 1)),
      2 * em128fBavcParams.totalLeavesL - 1 - u.val = k → u ∈ M → inBand u.val := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro u hk hu
      by_cases hint : u.val < em128fBavcParams.totalLeavesL - 1
      · rcases (hcl.internalMem u hint).mp hu with hl | hr
        · have hb := ih (2 * em128fBavcParams.totalLeavesL - 1 - (2 * u.val + 1)) (by omega)
            ⟨2 * u.val + 1, by omega⟩ rfl hl
          dsimp only [inBand] at hb ⊢
          omega
        · have hb := ih (2 * em128fBavcParams.totalLeavesL - 1 - (2 * u.val + 2)) (by omega)
            ⟨2 * u.val + 2, by omega⟩ rfl hr
          dsimp only [inBand] at hb ⊢
          omega
      · have hleaf := (hcl.leafMem u (Nat.not_lt.mp hint)).mp hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hleaf
        have hpos : (posInTreeFin em128fBavcParams i (zeroEm128fIDelta i)).val = 2303 + i.val := by
          have hld : em128fBavcParams.largeDepth = 8 := rfl
          simp [posInTreeFin, posInTree, zeroEm128fIDelta, hL, hld]
        have hi : i.val < 17 := i.isLt
        dsimp only [inBand]
        omega
  let B : Finset ℕ :=
    Finset.Ico 0 72 ∪ Finset.Ico 143 145 ∪ Finset.Ico 287 290 ∪
      Finset.Ico 575 580 ∪ Finset.Ico 1151 1160
  have hsub : (M.filter fun x => x.val < em128fBavcParams.totalLeavesL - 1).image Fin.val ⊆ B := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hum, hult⟩ := Finset.mem_filter.mp hu
    have hb := hmem_band _ u rfl hum
    simp only [B, Finset.mem_union, Finset.mem_Ico]
    dsimp only [inBand] at hb
    omega
  have hBcard : B.card ≤ 91 := by
    have hle : B.card ≤ (Finset.Ico 0 72).card + (Finset.Ico 143 145).card +
        (Finset.Ico 287 290).card + (Finset.Ico 575 580).card + (Finset.Ico 1151 1160).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add
          (Finset.card_union_le _ _) le_rfl)) le_rfl)) le_rfl)
    simpa only [Nat.card_Ico] using hle
  have hJ : (M.filter fun x => x.val < em128fBavcParams.totalLeavesL - 1).card ≤ 91 := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    exact (Finset.card_le_card hsub).trans hBcard
  have hid := card_copathSiblings_add_tau_eq em128fBavcParams zeroEm128fIDelta
  rw [copathNodesList_length_eq, em128fBavcParams_tOpen]
  dsimp only [M] at hJ
  have htau : em128fBavcParams.tau = 17 := rfl
  omega

/-- **Necessity of the `bavc.rs:244` zero-padding check**: on `FAEST-EM-128f`, if a verifier checks
`decodeAllChallenge`, `tOpenAccepted`, the full `bavcReconstructLeafDigests` table, `delta`, and
`ctr`, omitting ONLY the trailing-zero check in `bavcOpenPaddingOk`, then flipping the last unused
slot (`104`) of `openSeeds` on a simulated proof at `delta = 0` (where `|copath| < 105 = T_open`)
preserves every reconstructed leaf digest and produces a distinct accepting proof `(false, pi')`
winning `StrongSimExtWin`, even when `WeakSimExtWin` is unwinnable. -/
theorem strongSE_fails_without_openPaddingCheck :
    let ProofT := VoleVitHProof em128fBavcParams Unit Unit Unit Unit Unit Bool Bool Unit
    let rel : Bool → Bool → Prop := fun x w => x = w
    let expand : Bool → ℕ → Bool × Bool := fun s _ => (s, s)
    let leafHash : Fin em128fBavcParams.tau → Bool → Bool := fun _ s => s
    let zeroDelta : BitString em128fBavcParams.lambdaBits := fun _ => false
    let zeroCtr : BitString 32 := fun _ => false
    let pi0 : ProofT := ⟨(), (), (), (), (), fun _ => false, fun _ => false, zeroDelta, (), zeroCtr⟩
    let targetDigs : BAVCLeafTable em128fBavcParams Bool := fun _ _ => false
    let verifyNoPad : Bool → ProofT → Bool := fun x pi =>
      match decodeAllChallenge em128fBavcParams.chal pi.delta with
      | none => false
      | some iDelta =>
        tOpenAccepted em128fBavcParams iDelta && !x &&
          decide (bavcReconstructLeafDigests false em128fBavcParams expand leafHash iDelta
            pi.openHidden pi.openSeeds = targetDigs) &&
          decide (pi.delta = zeroDelta) && decide (pi.ctr = zeroCtr)
    let ext : Bool → ProofT → Option Bool := fun _ _ => none
    let qSimPairs : List (Bool × ProofT) := [(false, pi0)]
    (verifyNoPad false pi0 = true) ∧
    (∀ outputs, ¬ WeakSimExtWin rel verifyNoPad ext (qSimPairs.map Prod.fst) outputs) ∧
    (∃ pi', pi' ≠ pi0 ∧ StrongSimExtWin rel verifyNoPad ext qSimPairs [(false, pi')]) := by
  intro ProofT rel expand leafHash zeroDelta zeroCtr pi0 targetDigs verifyNoPad ext qSimPairs
  have hlt := copathNodesList_zeroEm128f_lt_tOpen
  have htacc : tOpenAccepted em128fBavcParams zeroEm128fIDelta = true := by
    simp only [tOpenAccepted, decide_eq_true_eq, ← copathNodesList_length_eq]
    omega
  have hrec0 : ∀ α : Fin (2 * em128fBavcParams.totalLeavesL - 1),
      reconstructOneTreeSeed expand
        (markedSet em128fBavcParams.totalLeavesL
          (challengedLeafSet em128fBavcParams zeroEm128fIDelta))
        (copathSeedMap false em128fBavcParams zeroEm128fIDelta (fun _ => false)) α = false := by
    intro α₀
    refine (measure Fin.val).wf.induction
      (C := fun α => reconstructOneTreeSeed expand _ _ α = false) α₀ fun α ih => ?_
    rw [reconstructOneTreeSeed]
    by_cases h0 : α.val = 0
    · simp only [h0, ↓reduceIte, copathSeedMap]
      split_ifs <;> rfl
    · by_cases hpm : oneTreeParent α ∈ markedSet em128fBavcParams.totalLeavesL
          (challengedLeafSet em128fBavcParams zeroEm128fIDelta)
      · simp only [h0, hpm, ↓reduceIte, copathSeedMap]
        split_ifs <;> rfl
      · have hp : (oneTreeParent α).val < α.val := by
          rw [oneTreeParent_val]
          omega
        simp only [h0, hpm, ↓reduceIte, ih (oneTreeParent α) hp, expand]
        split_ifs <;> rfl
  have hdig0 : bavcReconstructLeafDigests false em128fBavcParams expand leafHash zeroEm128fIDelta
      pi0.openHidden pi0.openSeeds = targetDigs := by
    funext i j
    simp only [bavcReconstructLeafDigests, bavcReconstructLeafSeeds, leafHash, pi0, targetDigs]
    split_ifs
    · rfl
    · exact hrec0 _
  have hver0 : verifyNoPad false pi0 = true := by
    simp only [verifyNoPad, pi0, zeroDelta, decodeAllChallenge_zeroEm128fDelta, htacc,
      Bool.not_false, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, and_true, true_and]
    exact hdig0
  refine ⟨hver0, ?_, ?_⟩
  · rintro outputs ⟨⟨x, pi⟩, _, hv, hfresh, _⟩
    cases x with
    | false => exact hfresh (by simp [qSimPairs])
    | true =>
      dsimp only [verifyNoPad] at hv
      cases hdec : decodeAllChallenge em128fBavcParams.chal pi.delta <;> simp [hdec] at hv
  · let lastSlot : Fin em128fBavcParams.tOpen := ⟨104, by decide⟩
    let pi1 : ProofT :=
      ⟨(), (), (), (), (), fun _ => false, fun k => decide (k = lastSlot), zeroDelta, (), zeroCtr⟩
    have hne : pi1 ≠ pi0 := fun h => by
      have hk := congrFun (congrArg VoleVitHProof.openSeeds h) lastSlot
      simp only [pi1, pi0] at hk
      exact Bool.noConfusion (hk : true = false)
    have hcop_agree : ∀ x ∈ copathSiblings em128fBavcParams.totalLeavesL
        (markedSet em128fBavcParams.totalLeavesL
          (challengedLeafSet em128fBavcParams zeroEm128fIDelta)),
        copathSeedMap false em128fBavcParams zeroEm128fIDelta pi1.openSeeds x =
        copathSeedMap false em128fBavcParams zeroEm128fIDelta pi0.openSeeds x := by
      intro x hx
      have hx_mem : x ∈ copathNodesList em128fBavcParams zeroEm128fIDelta := by grind
      have hidx_lt : (copathNodesList em128fBavcParams zeroEm128fIDelta).idxOf x <
          (copathNodesList em128fBavcParams zeroEm128fIDelta).length :=
        List.idxOf_lt_length_of_mem hx_mem
      have hlt_open : (copathNodesList em128fBavcParams zeroEm128fIDelta).idxOf x <
          em128fBavcParams.tOpen := lt_trans hidx_lt hlt
      simp only [copathSeedMap, hidx_lt, hlt_open, and_self, ↓reduceDIte, pi1, pi0]
      simp only [decide_eq_false_iff_not, Fin.ext_iff, lastSlot]
      have h105 : em128fBavcParams.tOpen = 105 := rfl
      omega
    have hdig1 : bavcReconstructLeafDigests false em128fBavcParams expand leafHash zeroEm128fIDelta
        pi1.openHidden pi1.openSeeds = targetDigs := by
      rw [← hdig0]
      funext i j
      simp only [bavcReconstructLeafDigests, bavcReconstructLeafSeeds, pi1, pi0]
      split_ifs with hji
      · rfl
      · simp only [leafHash]
        exact reconstructOneTreeSeed_eq_of_copath_agree expand
          (fun _ => root_mem_of_isMarkedClosure
            (isMarkedClosure_markedSet (challengedLeafSet_leaves em128fBavcParams zeroEm128fIDelta))
            (challengedLeafSet_nonempty em128fBavcParams zeroEm128fIDelta))
          _ _ hcop_agree _ (posInTreeFin_not_mem_markedSet em128fBavcParams zeroEm128fIDelta hji)
    refine ⟨pi1, hne, (false, pi1), by simp, ?_, ?_, ?_⟩
    · simp only [verifyNoPad, pi1, zeroDelta, decodeAllChallenge_zeroEm128fDelta, htacc,
        Bool.not_false, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, and_true, true_and]
      exact hdig1
    · simp [qSimPairs, hne]
    · rintro ⟨w, hw, _⟩
      simp [ext] at hw

/-- **Necessity of hashing `ctr` into `H_11` (`mod.rs:526`)**: if a verifier omits `ctr` from the
final challenge check, flipping bit `0` of `ctr` on a canonically padded simulated proof yields a
distinct accepting proof winning `StrongSimExtWin`, while `WeakSimExtWin` remains unwinnable. -/
theorem strongSE_fails_without_ctr_binding :
    let ProofT := VoleVitHProof em128fBavcParams Unit Unit Unit Unit Unit Bool Unit Unit
    let rel : Bool → Bool → Prop := fun x w => x = w
    let zeroDelta : BitString em128fBavcParams.lambdaBits := fun _ => false
    let zeroCtr : BitString 32 := fun _ => false
    let pi0 : ProofT := ⟨(), (), (), (), (), fun _ => (), fun _ => false, zeroDelta, (), zeroCtr⟩
    let verifyNoCtr : Bool → ProofT → Bool := fun x pi =>
      match decodeAllChallenge em128fBavcParams.chal pi.delta with
      | none => false
      | some iDelta =>
        bavcOpenPaddingOk false em128fBavcParams iDelta pi.openSeeds && !x &&
          decide (pi.delta = zeroDelta)
    let ext : Bool → ProofT → Option Bool := fun _ _ => none
    let qSimPairs : List (Bool × ProofT) := [(false, pi0)]
    (verifyNoCtr false pi0 = true) ∧
    (∀ outputs, ¬ WeakSimExtWin rel verifyNoCtr ext (qSimPairs.map Prod.fst) outputs) ∧
    (∃ pi', pi' ≠ pi0 ∧ StrongSimExtWin rel verifyNoCtr ext qSimPairs [(false, pi')]) := by
  intro ProofT rel zeroDelta zeroCtr pi0 verifyNoCtr ext qSimPairs
  have hlt := copathNodesList_zeroEm128f_lt_tOpen
  have hpad :
      bavcOpenPaddingOk false em128fBavcParams zeroEm128fIDelta (fun _ => false) = true := by
    rw [bavcOpenPaddingOk_eq_true_iff]
    exact ⟨Nat.le_of_lt hlt, fun _ _ => rfl⟩
  have hver0 : verifyNoCtr false pi0 = true := by
    simp only [verifyNoCtr, pi0, zeroDelta, decodeAllChallenge_zeroEm128fDelta, Bool.not_false,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, and_true]
    exact hpad
  refine ⟨hver0, ?_, ?_⟩
  · rintro outputs ⟨⟨x, pi⟩, _, hv, hfresh, _⟩
    cases x with
    | false => exact hfresh (by simp [qSimPairs])
    | true =>
      dsimp only [verifyNoCtr] at hv
      cases hdec : decodeAllChallenge em128fBavcParams.chal pi.delta <;> simp [hdec] at hv
  · let ctr1 : BitString 32 := fun j => decide (j.val = 0)
    let pi1 : ProofT := ⟨(), (), (), (), (), fun _ => (), fun _ => false, zeroDelta, (), ctr1⟩
    have hne : pi1 ≠ pi0 := fun h => by
      have hc := congrFun (congrArg VoleVitHProof.ctr h) ⟨0, by decide⟩
      simp [pi1, pi0, ctr1, zeroCtr] at hc
    refine ⟨pi1, hne, (false, pi1), by simp, ?_, ?_, ?_⟩
    · simp only [verifyNoCtr, pi1, zeroDelta, decodeAllChallenge_zeroEm128fDelta, Bool.not_false,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, and_true]
      exact hpad
    · simp [qSimPairs, hne]
    · rintro ⟨w, hw, _⟩
      simp [ext] at hw

/-- **Necessity of the grinding-suffix zero check (`mod.rs:461`)**: if a verifier reads only the
`n_Delta = 120` decoded bits of `delta` (ignoring the `w_grind = 8` top grinding bits), flipping
bit `120` of `delta` yields a distinct accepting proof winning `StrongSimExtWin`, while
`WeakSimExtWin` remains unwinnable. -/
theorem strongSE_fails_without_grinding_zero_check :
    let ProofT := VoleVitHProof em128fBavcParams Unit Unit Unit Unit Unit Bool Unit Unit
    let rel : Bool → Bool → Prop := fun x w => x = w
    let zeroDelta : BitString em128fBavcParams.lambdaBits := fun _ => false
    let zeroCtr : BitString 32 := fun _ => false
    let pi0 : ProofT := ⟨(), (), (), (), (), fun _ => (), fun _ => false, zeroDelta, (), zeroCtr⟩
    let verifyNoGrind : Bool → ProofT → Bool := fun x pi =>
      !x && decide (∀ i : Fin em128fBavcParams.tau,
        challengeBlock em128fBavcParams.chal pi.delta i = fun _ => false) &&
        decide (pi.openSeeds = fun _ => false) && decide (pi.ctr = zeroCtr)
    let ext : Bool → ProofT → Option Bool := fun _ _ => none
    let qSimPairs : List (Bool × ProofT) := [(false, pi0)]
    (verifyNoGrind false pi0 = true) ∧
    (∀ outputs, ¬ WeakSimExtWin rel verifyNoGrind ext (qSimPairs.map Prod.fst) outputs) ∧
    (∃ pi', pi' ≠ pi0 ∧ StrongSimExtWin rel verifyNoGrind ext qSimPairs [(false, pi')]) := by
  intro ProofT rel zeroDelta zeroCtr pi0 verifyNoGrind ext qSimPairs
  have hver0 : verifyNoGrind false pi0 = true := by
    simp only [verifyNoGrind, pi0, zeroDelta, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq, and_true]
    intro i
    funext j
    rfl
  refine ⟨hver0, ?_, ?_⟩
  · rintro outputs ⟨⟨x, pi⟩, _, hv, hfresh, _⟩
    cases x with
    | false => exact hfresh (by simp [qSimPairs])
    | true => simp [verifyNoGrind] at hv
  · let delta1 : BitString em128fBavcParams.lambdaBits := fun k => decide (k.val = 120)
    let pi1 : ProofT := ⟨(), (), (), (), (), fun _ => (), fun _ => false, delta1, (), zeroCtr⟩
    have hne : pi1 ≠ pi0 := fun h => by
      have hd := congrFun (congrArg VoleVitHProof.delta h) ⟨120, by decide⟩
      simp [pi1, pi0, delta1, zeroDelta] at hd
    have hblks : ∀ i : Fin em128fBavcParams.tau,
        challengeBlock em128fBavcParams.chal delta1 i = fun _ => false := by
      intro i
      funext j
      have hlt : em128fBavcParams.chal.blockOffset i.val + j.val < 120 := by
        have hle := em128fBavcParams.chal.blockOffset_add_width_le i.isLt
        have hj := j.isLt
        change em128fBavcParams.chal.blockOffset i.val + em128fBavcParams.chal.blockWidth i.val ≤
          120 at hle
        omega
      simp only [challengeBlock_apply, delta1, decide_eq_false_iff_not]
      omega
    refine ⟨pi1, hne, (false, pi1), by simp, ?_, ?_, ?_⟩
    · simp only [verifyNoGrind, pi1, Bool.not_false, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq, and_true]
      exact hblks
    · simp [qSimPairs, hne]
    · rintro ⟨w, hw, _⟩
      simp [ext] at hw

/-- `FAEST-EM-128f` admits an accepted grinding challenge with `tOpenAccepted = true`
(witnessed concretely by `delta = 0`, whose co-path has `< 105 = T_open` sibling nodes). -/
theorem em128f_exists_acceptedChallenge :
    ∃ (d : BitString em128fBavcParams.lambdaBits)
      (iDelta : ∀ i : Fin em128fBavcParams.tau, Fin (2 ^ em128fBavcParams.treeDepth i.val)),
      decodeAllChallenge em128fBavcParams.chal d = some iDelta ∧
      tOpenAccepted em128fBavcParams iDelta = true := by
  refine ⟨fun _ => false, zeroEm128fIDelta, decodeAllChallenge_zeroEm128fDelta, ?_⟩
  have hlt := copathNodesList_zeroEm128f_lt_tOpen
  simp only [tOpenAccepted, decide_eq_true_eq, ← copathNodesList_length_eq]
  omega

end NecessityCounterexamples

/-! ### 5. QuickSilver Challenge Key, Leading-Coefficient Bound, and Batched Check Algebra -/

section QuickSilverCheck

/-- Four-field QuickSilver challenge `(hc_0, hc_1, k_0, k_1)` matching `qs.rs`. -/
@[ext]
structure VithQsKey (F K64 : Type) where
  /-- Primary full-field batching multiplier `hc_0 ∈ F`. -/
  hc0 : F
  /-- Secondary full-field batching multiplier `hc_1 ∈ F`. -/
  hc1 : F
  /-- Primary full-field polynomial-hash key `k_0 ∈ F`. -/
  k0 : F
  /-- Secondary 64-bit polynomial-hash key `k_1 ∈ K64`. -/
  k1 : K64
  deriving DecidableEq

/-- Canonical product equivalence grouping `(hc_0, k_0)` and `(hc_1, k_1)`. -/
@[expose] def vithQsKeyEquiv (F K64 : Type) : VithQsKey F K64 ≃ (F × F) × (F × K64) where
  toFun k := ((k.hc0, k.k0), (k.hc1, k.k1))
  invFun := fun ((hc0, k0), (hc1, k1)) => ⟨hc0, hc1, k0, k1⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ((_, _), (_, _)) => rfl

instance instFintypeVithQsKey (F K64 : Type) [Fintype F] [Fintype K64] :
    Fintype (VithQsKey F K64) := Fintype.ofEquiv _ (vithQsKeyEquiv F K64).symm

instance instNonemptyVithQsKey (F K64 : Type) [Nonempty F] [Nonempty K64] :
    Nonempty (VithQsKey F K64) :=
  ⟨⟨Classical.arbitrary F, Classical.arbitrary F, Classical.arbitrary F, Classical.arbitrary K64⟩⟩

/-- Constraint batching weight for constraint `r : Fin M` under `key : VithQsKey F K64`. -/
@[expose] def vithQsWeight {F K64 : Type} [Field F] (emb64 : K64 ↪ F)
    (key : VithQsKey F K64) (M : ℕ) (r : Fin M) : F :=
  key.hc0 * key.k0 ^ (M - 1 - r.val) + key.hc1 * (emb64 key.k1) ^ (M - 1 - r.val)

/-- Combined batched leading coefficient `∑ r, vithQsWeight emb64 key M r * e r`. -/
@[expose] def vithQsLeadCoeff {F K64 : Type} [Field F] (emb64 : K64 ↪ F)
    (key : VithQsKey F K64) {M : ℕ} (e : Fin M → F) : F :=
  ∑ r : Fin M, vithQsWeight emb64 key M r * e r

/-- Exact Horner-hash identity for `vithQsLeadCoeff`. -/
theorem vithQsLeadCoeff_eq {F K64 : Type} [Field F] (emb64 : K64 ↪ F)
    (key : VithQsKey F K64) {M : ℕ} (e : Fin M → F) :
    vithQsLeadCoeff emb64 key e =
      key.hc0 * coeffPolyHash key.k0 e + key.hc1 * coeffPolyHash (emb64 key.k1) e := by
  have hrev (k : F) : ∑ r : Fin M, k ^ (M - 1 - r.val) * e r = coeffPolyHash k e := by
    rw [coeffPolyHash_eq_polynomialHash_rev, polynomialHash, ← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun r _ => by
      simp only [Fin.revPerm_apply, Function.comp_apply, Fin.val_rev, mul_comm]
      have := r.isLt
      congr 2
      omega
  simp only [vithQsLeadCoeff, vithQsWeight, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, hrev]

/-- **Batched QuickSilver leading-coefficient vanishing bound over `VithQsKey F K64`**:
for any nonzero `e : Fin M → F`, uniform `key ← VithQsKey F K64` gives
`vithQsLeadCoeff emb64 key e = 0` with probability at most `M / |F|`. -/
theorem toOuterMeasure_vithQsLeadCoeff_eq_zero_le {F K64 : Type} [Field F] [Fintype F]
    [Fintype K64] [Nonempty K64] (emb64 : K64 ↪ F) {M : ℕ} {e : Fin M → F} (he : e ≠ 0) :
    ((PMF.uniformOfFintype (VithQsKey F K64)).toOuterMeasure
        {key | vithQsLeadCoeff emb64 key e = 0}).toReal ≤
      (M : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hprod :
      (PMF.uniformOfFintype (VithQsKey F K64)).map (vithQsKeyEquiv F K64) =
      (PMF.uniformOfFintype (F × K64)).bind fun q =>
        (PMF.uniformOfFintype (F × F)).map fun p => (p, q) := by
    rw [PMF.uniformOfFintype_map_equiv]
    ext ⟨p, q⟩
    have hsum : ∀ a : F × K64,
        (∑ a₁ : F × F, if p = a₁ ∧ q = a then
            ((Fintype.card F : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞))⁻¹ else 0) =
          if q = a then ((Fintype.card F : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞))⁻¹ else 0 := fun a => by
      by_cases hqa : q = a <;> simp [hqa]
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
      Fintype.card_prod, Nat.cast_mul, Prod.mk.injEq, hsum, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inl (by finiteness)), mul_comm]
  have hpre :
      {key : VithQsKey F K64 | vithQsLeadCoeff emb64 key e = 0} =
      (vithQsKeyEquiv F K64) ⁻¹'
        {pq | pq.1.1 * coeffPolyHash pq.1.2 e + pq.2.1 * coeffPolyHash (emb64 pq.2.2) e = 0} := by
    ext key
    simp [vithQsLeadCoeff_eq, vithQsKeyEquiv]
  have hle :
      (PMF.uniformOfFintype (VithQsKey F K64)).toOuterMeasure
          {key | vithQsLeadCoeff emb64 key e = 0} ≤
        ENNReal.ofReal ((M : ℝ) / (Fintype.card F : ℝ)) := by
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hprod, PMF.toOuterMeasure_bind_apply]
    have hinner (q : F × K64) :
        ((PMF.uniformOfFintype (F × F)).map fun p => (p, q)).toOuterMeasure
            {pq | pq.1.1 * coeffPolyHash pq.1.2 e + pq.2.1 * coeffPolyHash (emb64 pq.2.2) e = 0} ≤
          ENNReal.ofReal ((M : ℝ) / (Fintype.card F : ℝ)) := by
      rw [PMF.toOuterMeasure_map_apply]
      exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)).mpr
        (toOuterMeasure_vithQsLeadingCoeff_eq_zero_le he (q.1 * coeffPolyHash (emb64 q.2) e))
    refine (tsum_le_tsum fun q => mul_le_mul_of_nonneg_left (hinner q) zero_le).trans_eq ?_
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  ennreal_to_real at hle
  exact hle

/-- Full `Fin D` QuickSilver reply assembled from `c0` and `D - 1` higher terms `hi`. -/
@[expose] def vithQsFullReply {F : Type} (D : ℕ) (c0 : F) (hi : Fin (D - 1) → F) : Fin D → F :=
  fun j => if hj : j.val = 0 then c0 else hi ⟨j.val - 1, by omega⟩

private theorem qsPolySum_vithQsFullReply {F : Type} [Field F] {D : ℕ} (hD : 1 ≤ D)
    (c0 : F) (hi : Fin (D - 1) → F) (z : F) :
    qsPolySum D (vithQsFullReply D c0 hi) z = c0 + ∑ k : Fin (D - 1), hi k * z ^ (k.val + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hD
  rw [qsPolySum, Fin.sum_univ_succ]
  simp only [vithQsFullReply, Fin.val_zero, ↓reduceDIte, pow_zero, mul_one, Fin.val_succ,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  rfl

/-- Batched homogenized degree-`≤ D` QuickSilver polynomial across all `M` constraints `C`. -/
@[expose] noncomputable def vithQsBatchPoly {F K64 : Type} [Field F] {n M : ℕ} (D : ℕ)
    (C : Fin M → MvPolynomial (Fin n) F) (emb64 : K64 ↪ F) (chal2 : VithQsKey F K64)
    (w v : Fin n → F) : Polynomial F :=
  ∑ r : Fin M, Polynomial.C (vithQsWeight emb64 chal2 M r) * qsHomogPoly D (C r) w v

/-- Degree bound `natDegree ≤ D` for `vithQsBatchPoly`. -/
theorem natDegree_vithQsBatchPoly_le {F K64 : Type} [Field F] {n M D : ℕ}
    {C : Fin M → MvPolynomial (Fin n) F} (hdeg : ∀ r, (C r).totalDegree ≤ D)
    (emb64 : K64 ↪ F) (chal2 : VithQsKey F K64) (w v : Fin n → F) :
    (vithQsBatchPoly D C emb64 chal2 w v).natDegree ≤ D :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ =>
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_qsHomogPoly_le (hdeg r) w v)

/-- Degree-`D` coefficient of `vithQsBatchPoly` equals `vithQsLeadCoeff` on `eval w (C r)`. -/
theorem coeff_vithQsBatchPoly_eq {F K64 : Type} [Field F] {n M D : ℕ}
    {C : Fin M → MvPolynomial (Fin n) F} (hdeg : ∀ r, (C r).totalDegree ≤ D)
    (emb64 : K64 ↪ F) (chal2 : VithQsKey F K64) (w v : Fin n → F) :
    (vithQsBatchPoly D C emb64 chal2 w v).coeff D =
      vithQsLeadCoeff emb64 chal2 (fun r => MvPolynomial.eval w (C r)) := by
  rw [vithQsBatchPoly, vithQsLeadCoeff, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun r _ => by
    rw [Polynomial.coeff_C_mul, coeff_qsHomogPoly_eq_eval (hdeg r) w v]

/-- Evaluation of `vithQsBatchPoly` at `z` matches the batched homogenized verifier value. -/
theorem eval_vithQsBatchPoly_eq {F K64 : Type} [Field F] {n M : ℕ} (D : ℕ)
    (C : Fin M → MvPolynomial (Fin n) F) (emb64 : K64 ↪ F) (chal2 : VithQsKey F K64)
    (w v : Fin n → F) (z : F) :
    (vithQsBatchPoly D C emb64 chal2 w v).eval z =
      ∑ r : Fin M, vithQsWeight emb64 chal2 M r *
        qsHomogVerifierValue D (C r) z (fun j => w j * z + v j) := by
  rw [vithQsBatchPoly, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun r _ => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_qsHomogPoly]

/-- Exact `vole-mole-rs` QuickSilver verifier check value `A'_0` (`qs.rs:414-427`). -/
@[expose] noncomputable def vithQsVerifierCheck {F K64 : Type} [Field F] [CharP F 2] {n M : ℕ}
    (D : ℕ) (C : Fin M → MvPolynomial (Fin n) F) (emb64 : K64 ↪ F) (chal2 : VithQsKey F K64)
    (z : F) (qWit : Fin n → F) (qMask : Fin (D - 1) → F)
    (witCorr : Fin n → ZMod 2) (qsProof : Fin (D - 1) → F) : F :=
  (∑ r : Fin M, vithQsWeight emb64 chal2 M r *
    qsHomogVerifierValue D (C r) z (fun j => qWit j + zmod2ToField (witCorr j) * z)) +
    qsMaskValue D qMask z + ∑ k : Fin (D - 1), qsProof k * z ^ (k.val + 1)

/-- **Affine-line reduction of the QuickSilver verifier check** over characteristic 2 (`1 ≤ D`). -/
theorem vithQsVerifierCheck_eq_iff_eval_eq_qsPolySum {F K64 : Type} [Field F] [CharP F 2]
    {n M D : ℕ} (hD : 1 ≤ D) (C : Fin M → MvPolynomial (Fin n) F) (emb64 : K64 ↪ F)
    (chal2 : VithQsKey F K64) (z : F) (qWit s_w v_w : Fin n → F)
    (qMask s_m v_m : Fin (D - 1) → F) (witCorr : Fin n → ZMod 2)
    (qsProof : Fin (D - 1) → F) (qsChk : F)
    (hqw : ∀ j, qWit j = s_w j * z + v_w j) (hqm : ∀ k, qMask k = s_m k * z + v_m k) :
    vithQsVerifierCheck D C emb64 chal2 z qWit qMask witCorr qsProof = qsChk ↔
      (vithQsBatchPoly D C emb64 chal2 (fun j => s_w j + zmod2ToField (witCorr j)) v_w).eval z =
        qsPolySum D (fun j => vithQsFullReply D qsChk qsProof j + qsMaskCoeff D s_m v_m j) z := by
  have hadj : (fun j => qWit j + zmod2ToField (witCorr j) * z) =
      (fun j => (s_w j + zmod2ToField (witCorr j)) * z + v_w j) := funext fun j => by
    rw [hqw j]
    ring
  have hmask : qsMaskValue D qMask z = qsPolySum D (qsMaskCoeff D s_m v_m) z :=
    (qsPolySum_qsMaskCoeff_eq_qsMaskValue D s_m v_m qMask z hqm).symm
  have hsum : qsPolySum D (fun j => vithQsFullReply D qsChk qsProof j + qsMaskCoeff D s_m v_m j) z =
      qsChk + ∑ k : Fin (D - 1), qsProof k * z ^ (k.val + 1) +
        qsPolySum D (qsMaskCoeff D s_m v_m) z := by
    rw [← qsPolySum_vithQsFullReply hD qsChk qsProof z]
    simp only [qsPolySum, add_mul, Finset.sum_add_distrib]
  rw [vithQsVerifierCheck, hadj, ← eval_vithQsBatchPoly_eq, hmask, hsum]
  set P := (vithQsBatchPoly D C emb64 chal2 (fun j => s_w j + zmod2ToField (witCorr j)) v_w).eval z
  set Mv := qsPolySum D (qsMaskCoeff D s_m v_m) z
  set Hi := ∑ k : Fin (D - 1), qsProof k * z ^ (k.val + 1)
  have h2 : ∀ a : F, a + a = 0 := CharTwo.add_self_eq_zero
  constructor <;> intro h
  · calc P = P + ((Mv + Hi) + (Mv + Hi)) := by rw [h2, add_zero]
      _ = (P + Mv + Hi) + (Hi + Mv) := by ring
      _ = qsChk + Hi + Mv := by
        rw [h]
        ring
  · calc P + Mv + Hi = (qsChk + Hi + Mv) + Mv + Hi := by rw [h]
      _ = qsChk + ((Hi + Hi) + (Mv + Mv)) := by ring
      _ = qsChk := by rw [h2, h2, add_zero, add_zero]

end QuickSilverCheck

/-! ### 6. Multi-Tree Small-VOLE Reconstruction and Challenge Embedding -/

section SmallVoleAndChallenge

/-- Join `a : Fin n → F` and `b : Fin k → F` into `Fin (n + k) → F`. -/
@[expose] def vithJoinVec {F : Type} {n k : ℕ} (a : Fin n → F) (b : Fin k → F) :
    Fin (n + k) → F := fun idx =>
  if h : idx.val < n then a ⟨idx.val, h⟩ else b ⟨idx.val - n, by omega⟩

/-- Left projection of `vithJoinVec`. -/
@[simp, scoped grind =]
theorem vithJoinVec_castAdd {F : Type} {n k : ℕ} (a : Fin n → F) (b : Fin k → F) (j : Fin n) :
    vithJoinVec a b (Fin.castAdd k j) = a j := by simp [vithJoinVec, j.isLt]

/-- Right projection of `vithJoinVec`. -/
@[simp, scoped grind =]
theorem vithJoinVec_natAdd {F : Type} {n k : ℕ} (a : Fin n → F) (b : Fin k → F) (j : Fin k) :
    vithJoinVec a b (Fin.natAdd n j) = b j := by
  simp [vithJoinVec, show ¬ n + j.val < n by omega]

/-- Bit-vector representation in `ZMod 2` of a decoded multi-tree challenge `iDelta`. -/
@[expose] def vithChalBits (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    ∀ i : Fin p.tau, Fin (p.treeDepth i.val) → ZMod 2 :=
  fun i lvl =>
    BitString.bitEquiv.symm ((BitString.equivFin (p.treeDepth i.val)).symm (iDelta i) lvl)

/-- Field challenge `z = W(vithChalBits p iDelta) ∈ F`. -/
@[expose] def vithChalField {F : Type} [Field F] [Module (ZMod 2) F] (p : FaestBavcParams)
    (W : (∀ i : Fin p.tau, Fin (p.treeDepth i.val) → ZMod 2) →ₗ[ZMod 2] F)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) : F :=
  W (vithChalBits p iDelta)

/-- `vithChalField` is injective whenever `W` is injective. -/
theorem vithChalField_injective {F : Type} [Field F] [Module (ZMod 2) F] (p : FaestBavcParams)
    {W : (∀ i : Fin p.tau, Fin (p.treeDepth i.val) → ZMod 2) →ₗ[ZMod 2] F}
    (hWinj : Function.Injective W) : Function.Injective (vithChalField p W) := fun _ _ h =>
  funext fun i => (BitString.equivFin (p.treeDepth i.val)).symm.injective (funext fun lvl =>
    BitString.bitEquiv.symm.injective (congrFun (congrFun (hWinj h) i) lvl))

/-- Decode a raw `n_Delta`-bit non-grinding prefix into a multi-tree decoded challenge `iDelta`. -/
@[expose] def decodeNonGrinding (p : FaestBavcParams) (b : BitString p.nDelta) :
    ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) :=
  fun i => BitString.equivFin (p.treeDepth i.val) fun lvl =>
    b ⟨p.chal.blockOffset i.val + lvl.val, by
      have hp := p.chal.blockOffset_add_width_le i.isLt
      have hl := lvl.isLt
      dsimp only [FaestBavcParams.treeDepth, FaestBavcParams.nDelta] at hl ⊢
      omega⟩

/-- Consistency between `decodeNonGrinding` and `grindingAcceptedEquiv`. -/
theorem decodeNonGrinding_grindingAcceptedEquiv (p : FaestBavcParams)
    (d : BitString p.lambdaBits) (hgrind : grindingAccepted p.chal d = true)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (hdec : decodeAllChallenge p.chal d = some iDelta) :
    decodeNonGrinding p (grindingAcceptedEquiv p.chal ⟨d, hgrind⟩) = iDelta := by
  have hi := Option.some.inj (hdec.symm.trans (decodeAllChallenge_eq_some p.chal d hgrind))
  funext i
  rw [hi]
  exact congrArg (BitString.equivFin (p.treeDepth i.val)) (funext fun lvl => rfl)

/-- Injective embedding `BitString p.nDelta ↪ F` agreeing with `vithChalField`. -/
@[expose] def vithNonGrindingToField {F : Type} [Field F] [Module (ZMod 2) F]
    (p : FaestBavcParams)
    (W : (∀ i : Fin p.tau, Fin (p.treeDepth i.val) → ZMod 2) →ₗ[ZMod 2] F)
    (hWinj : Function.Injective W) : BitString p.nDelta ↪ F where
  toFun b := vithChalField p W (decodeNonGrinding p b)
  inj' b₁ b₂ heq := by
    have hdec := vithChalField_injective p hWinj heq
    let c₁ := (grindingAcceptedEquiv p.chal).symm b₁
    let c₂ := (grindingAcceptedEquiv p.chal).symm b₂
    have h1 := decodeNonGrinding_grindingAcceptedEquiv p c₁.val c₁.property _
      (decodeAllChallenge_eq_some p.chal _ c₁.property)
    have h2 := decodeNonGrinding_grindingAcceptedEquiv p c₂.val c₂.property _
      (decodeAllChallenge_eq_some p.chal _ c₂.property)
    rw [show grindingAcceptedEquiv p.chal c₁ = b₁ from Equiv.apply_symm_apply _ b₁] at h1
    rw [show grindingAcceptedEquiv p.chal c₂ = b₂ from Equiv.apply_symm_apply _ b₂] at h2
    have hdeq := decodeAllChallenge_injective p.chal
      (decodeAllChallenge_eq_some p.chal _ c₁.property)
      (decodeAllChallenge_eq_some p.chal _ c₂.property)
      (h1.symm.trans (hdec.trans h2))
    exact (grindingAcceptedEquiv p.chal).symm.injective (Subtype.ext hdeq)

/-- Per-tree verifier expanded rows (`FAEST.verifierRows` applied to `expandWit ∘ leafSeeds i`). -/
@[expose] def vithVerifierTreeRows {Block : Type} {n : ℕ} (p : FaestBavcParams)
    (expandWit : Block → BitString n) (leafSeeds : BAVCLeafTable p Block)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) (i : Fin p.tau) :
    Fin (2 ^ p.treeDepth i.val) → BitString n :=
  verifierRows (fun j => expandWit (leafSeeds i j)) (iDelta i)

/-- Per-tree binary `u` vector computed from a leaf-seed table (`convertExpandedRows.u`). -/
@[expose] def vithTreeU {Block : Type} {n : ℕ} (p : FaestBavcParams)
    (expandWit : Block → BitString n) (rows : BAVCLeafTable p Block)
    (i : Fin p.tau) (j : Fin n) : ZMod 2 :=
  BitString.bitEquiv.symm
    ((convertExpandedRows (p.treeDepth i.val) (fun idx => expandWit (rows i idx))).u j)

/-- Concrete multi-tree small-VOLE witness tag reconstruction `Q_wit ∈ F^n`. -/
@[expose] def vithReconstructQWit {F Block : Type} [Field F] [Module (ZMod 2) F] {n : ℕ}
    (p : FaestBavcParams)
    (W : (∀ i : Fin p.tau, Fin (p.treeDepth i.val) → ZMod 2) →ₗ[ZMod 2] F)
    (expandWit : Block → BitString n) (leafSeeds : BAVCLeafTable p Block)
    (corrs : Fin p.tau → Fin n → ZMod 2)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) : Fin n → F :=
  fun j => W fun i lvl =>
    BitString.bitEquiv.symm
      ((convertExpandedRows (p.treeDepth i.val)
        (vithVerifierTreeRows p expandWit leafSeeds iDelta i)).columns lvl j) +
    corrs i j * vithChalBits p iDelta i lvl

/-- Non-hidden leaf congruence for `vithVerifierTreeRows`. -/
theorem vithVerifierTreeRows_congr {Block : Type} {n : ℕ} (p : FaestBavcParams)
    (expandWit : Block → BitString n) {s₁ s₂ : BAVCLeafTable p Block}
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (hagree : ∀ i j, j ≠ iDelta i → s₁ i j = s₂ i j) (i : Fin p.tau) :
    vithVerifierTreeRows p expandWit s₁ iDelta i =
      vithVerifierTreeRows p expandWit s₂ iDelta i := by
  funext k
  simp only [vithVerifierTreeRows, verifierRows]
  split_ifs with hk
  · rfl
  · refine congrArg expandWit (hagree i (xorIndex k (iDelta i)) fun heq => hk ?_)
    apply Fin.ext
    have hval : k.val ^^^ (iDelta i).val = (iDelta i).val := congrArg Fin.val heq
    calc k.val = (k.val ^^^ (iDelta i).val) ^^^ (iDelta i).val := by simp [Nat.xor_assoc]
      _ = 0 := by rw [hval, Nat.xor_self]

/-- **Multi-tree small-VOLE difference identity** feeding `extract_binary_smallVole_of_bitness`. -/
theorem vithReconstructQWit_add_eq {F Block : Type} [Field F] [Module (ZMod 2) F]
    {n : ℕ} (p : FaestBavcParams)
    (W : (∀ i : Fin p.tau, Fin (p.treeDepth i.val) → ZMod 2) →ₗ[ZMod 2] F)
    (expandWit : Block → BitString n) (rows leafSeeds₁ leafSeeds₂ : BAVCLeafTable p Block)
    (corrs : Fin p.tau → Fin n → ZMod 2)
    (iDelta₁ iDelta₂ : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (h₁ : ∀ i j, j ≠ iDelta₁ i → leafSeeds₁ i j = rows i j)
    (h₂ : ∀ i j, j ≠ iDelta₂ i → leafSeeds₂ i j = rows i j) (j : Fin n) :
    vithReconstructQWit p W expandWit leafSeeds₁ corrs iDelta₁ j +
        vithReconstructQWit p W expandWit leafSeeds₂ corrs iDelta₂ j =
      W (fun i =>
        (vithTreeU p expandWit rows i j + corrs i j) •
          (vithChalBits p iDelta₁ i + vithChalBits p iDelta₂ i)) := by
  rw [vithReconstructQWit, vithReconstructQWit, ← W.map_add]
  congr 1
  funext i lvl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [vithVerifierTreeRows_congr p expandWit iDelta₁ h₁ i,
    vithVerifierTreeRows_congr p expandWit iDelta₂ h₂ i]
  have hc₁ := congrFun (convertExpandedRows_correlation (fun idx => expandWit (rows i idx))
    (iDelta₁ i) lvl) j
  have hc₂ := congrFun (convertExpandedRows_correlation (fun idx => expandWit (rows i idx))
    (iDelta₂ i) lvl) j
  simp only [Pi.add_apply, vithVerifierTreeRows] at hc₁ hc₂ ⊢
  rw [hc₁, hc₂, map_add, map_add, map_mul, map_mul]
  change (BitString.bitEquiv.symm _ +
      vithChalBits p iDelta₁ i lvl * vithTreeU p expandWit rows i j +
      corrs i j * vithChalBits p iDelta₁ i lvl) +
    (BitString.bitEquiv.symm _ +
      vithChalBits p iDelta₂ i lvl * vithTreeU p expandWit rows i j +
      corrs i j * vithChalBits p iDelta₂ i lvl) =
    (vithTreeU p expandWit rows i j + corrs i j) *
      (vithChalBits p iDelta₁ i lvl + vithChalBits p iDelta₂ i lvl)
  have h2z : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  set v := BitString.bitEquiv.symm
    ((convertExpandedRows (p.treeDepth i.val) (fun idx => expandWit (rows i idx))).columns lvl j)
  calc (v + vithChalBits p iDelta₁ i lvl * vithTreeU p expandWit rows i j +
          corrs i j * vithChalBits p iDelta₁ i lvl) +
        (v + vithChalBits p iDelta₂ i lvl * vithTreeU p expandWit rows i j +
          corrs i j * vithChalBits p iDelta₂ i lvl)
      = (v + v) + (vithTreeU p expandWit rows i j + corrs i j) *
          (vithChalBits p iDelta₁ i lvl + vithChalBits p iDelta₂ i lvl) := by ring
    _ = (vithTreeU p expandWit rows i j + corrs i j) *
          (vithChalBits p iDelta₁ i lvl + vithChalBits p iDelta₂ i lvl) := by rw [h2z, zero_add]

end SmallVoleAndChallenge

end Cslib.Crypto.AnonymousToken.VoleVitH
