/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.Challenge
public import CslibFrontier.Crypto.Protocols.FAEST.Conversion
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Crypto.Protocols.FAEST.VoleHash
import Mathlib.Tactic.Ring

/-!
# Multi-Tree FAEST v2.0 BAVC, OneTree Co-Path Counting, and BAVC-to-VOLE Conversion

Formalizes the multi-tree FAEST v2.0 Batched All-but-One Vector Commitment (BAVC) in OneTree
representation, its parameter arithmetic (`n_Δ = λ - w`, `τ` trees, `T_open` sibling cap, and
serialized signature byte length), OneTree co-path counting (`|copath| + 2 * τ = |M| + 1`),
co-path localization and seed-reconstruction completeness, and honest / arbitrary-correction
multi-tree BAVC-to-VOLE correlation preservation (extending
`Cslib.Crypto.FAEST.conversionCorrelation_valid`). Deterministic sequential-fold collision
extraction and OneTree opening consistency live in
`CslibFrontier.Crypto.Protocols.FAEST.BavcEquivocation`.

These modules are intermediate deterministic and algebraic building blocks toward #4987;
computational PRG/RO hiding, concrete AES/QuickSilver circuits, and full FAEST signature
reductions remain open under #4987.

## Main definitions

* `Cslib.Crypto.FAEST.FaestBavcParams`, `Cslib.Crypto.FAEST.FaestBavcParams.Valid`: FAEST v2.0
  multi-tree parameter record (`n_Δ = λ - w`, `L`, `T_open`, `ellHatBits ≤ 8192`, wire byte size).
* `Cslib.Crypto.FAEST.faest128sParams`, `Cslib.Crypto.FAEST.faest256sParams`: FAEST-128s
  (`λ=128, τ=11, w=7, L=22528, T_open=102, 4506 B`) and FAEST-256s
  (`λ=256, τ=22, w=6, L=61440, T_open=245, 20696 B`) parameter records.
* `Cslib.Crypto.FAEST.posInTree`, `Cslib.Crypto.FAEST.posInTreeFin`: OneTree leaf placement into
  `[L - 1, 2 * L - 1)`.
* `Cslib.Crypto.FAEST.IsMarkedClosure`, `Cslib.Crypto.FAEST.markOneTree`,
  `Cslib.Crypto.FAEST.markedSet`, `Cslib.Crypto.FAEST.copathSiblings`,
  `Cslib.Crypto.FAEST.challengedLeafSet`, `Cslib.Crypto.FAEST.tOpenAccepted`: OneTree
  ancestor-marking, co-path sibling set, and `T_open` acceptance predicate.
* `Cslib.Crypto.FAEST.oneTreeSeed`, `Cslib.Crypto.FAEST.reconstructOneTreeSeed`: OneTree seed
  expansion and verifier reconstruction from co-path siblings.
* `Cslib.Crypto.FAEST.multiTreeU0`, `Cslib.Crypto.FAEST.multiTreeCorrection`,
  `Cslib.Crypto.FAEST.effectiveWitnessRow`, `Cslib.Crypto.FAEST.multiTreeVerifierColMalicious`,
  `Cslib.Crypto.FAEST.multiTreeMaliciousCorrelation`,
  `Cslib.Crypto.FAEST.multiTreeConversionCorrelation`, `Cslib.Crypto.FAEST.grindingTailCorrelation`:
  multi-tree BAVC-to-VOLE conversion for arbitrary and honest correction strings `c_i`.

## Main results

* `Cslib.Crypto.FAEST.sum_treeDepth_eq_nDelta`, `Cslib.Crypto.FAEST.sum_treeLeaves_eq_totalLeavesL`:
  challenge bit-width (`∑ d_i = λ - w`) and total leaf count (`∑ 2^{d_i} = L`) identities.
* `Cslib.Crypto.FAEST.posInTree_bounds`, `Cslib.Crypto.FAEST.posInTree_injective`: disjoint leaf
  embedding of all `τ` trees into `[L - 1, 2L - 1)`.
* `Cslib.Crypto.FAEST.card_copathSiblings_eq`, `Cslib.Crypto.FAEST.tOpenAccepted_iff_nh_le`:
  OneTree co-path size identity `|copath| + 2 * τ = |M| + 1` and `T_open` threshold check.
* `Cslib.Crypto.FAEST.reconstructOneTreeSeed_eq_of_copath_agree`,
  `Cslib.Crypto.FAEST.reconstructOneTreeSeed_eq_oneTreeSeed`: OneTree co-path localization and
  completeness at every unmarked node.
* `Cslib.Crypto.FAEST.multiTreeMaliciousCorrelation_valid`,
  `Cslib.Crypto.FAEST.multiTreeMalicious_consistent_iff`,
  `Cslib.Crypto.FAEST.multiTreeConversionCorrelation_valid`,
  `Cslib.Crypto.FAEST.multiTreeVole_from_decodeAllChall3_valid`: multi-tree BAVC-to-VOLE
  `VOLECorrelation.Valid` preservation under arbitrary and honest correction strings.

## References

* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST] (locator not verified).
* `CslibFrontier.Crypto.Protocols.FAEST.Challenge`,
  `CslibFrontier.Crypto.Protocols.FAEST.Conversion`.
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Crypto.Protocols.VOLE

/-! ### 1. Multi-Tree FAEST v2.0 Parameters and Exact `n_Δ = λ - w` Arithmetic -/

/-- Full FAEST v2.0 multi-tree BAVC parameter record wrapping `ChallengeParams`. -/
structure FaestBavcParams where
  /-- Core challenge-splitting parameters `(λ, τ, w)` enforcing `n_Δ = λ - w`. -/
  chal : ChallengeParams
  /-- Maximum allowed OneTree co-path sibling count `T_open`. -/
  tOpen : ℕ
  /-- Circuit witness length `ell` in bits. -/
  ell : ℕ
  /-- Whether Even-Mansour (`comSize = 2λ/8`) or standard AES (`3λ/8`) mode is active. -/
  isEm : Bool := false
  /-- Locked serialized signature/proof length in bytes. -/
  proofBytes : ℕ

namespace FaestBavcParams

/-- Computational security parameter `λ` in bits. -/
@[expose] def lambdaBits (p : FaestBavcParams) : ℕ := p.chal.securityBits

/-- Number of VOLE / BAVC repetitions `τ`. -/
@[expose] def tau (p : FaestBavcParams) : ℕ := p.chal.repetitions

/-- Grinding zero-bit count `w`. -/
@[expose] def wGrind (p : FaestBavcParams) : ℕ := p.chal.grindingBits

/-- Exact non-grinding challenge width `n_Δ = λ - w`. -/
@[expose] def nDelta (p : FaestBavcParams) : ℕ := p.chal.nonGrindingBits

/-- Number of larger trees `τ₁ = n_Δ mod τ`. -/
@[expose] def tau1 (p : FaestBavcParams) : ℕ := p.chal.largeCount

/-- Number of smaller trees `τ₀ = τ - τ₁`. -/
@[expose] def tau0 (p : FaestBavcParams) : ℕ := p.chal.smallCount

/-- Depth `k = floor(n_Δ / τ) + 1` of the first `τ₁` larger trees. -/
@[expose] def largeDepth (p : FaestBavcParams) : ℕ := p.chal.largeWidth

/-- Depth `d_i` of tree `i` (`k` for `i < τ₁`, `k - 1` otherwise). -/
@[expose] def treeDepth (p : FaestBavcParams) (i : ℕ) : ℕ := p.chal.blockWidth i

/-- Leaf count `N_i = 2 ^ d_i` of tree `i`. -/
@[expose] def treeLeaves (p : FaestBavcParams) (i : ℕ) : ℕ := 2 ^ p.treeDepth i

/-- Total OneTree leaf count `L = τ₁ · 2^k + τ₀ · 2^{k-1}`. -/
@[expose] def totalLeavesL (p : FaestBavcParams) : ℕ :=
  p.tau1 * 2 ^ p.largeDepth + p.tau0 * 2 ^ (p.largeDepth - 1)

/-- Security parameter in bytes `λ / 8`. -/
@[expose] def lambdaBytes (p : FaestBavcParams) : ℕ := p.lambdaBits / 8

/-- Per-leaf commitment size in bytes (`2λ/8` for EM, `3λ/8` for standard FAEST). -/
@[expose] def comBytes (p : FaestBavcParams) : ℕ :=
  if p.isEm then 2 * p.lambdaBytes else 3 * p.lambdaBytes

/-- Extended VOLE row width in bytes: `ell / 8 + 3 * (λ / 8) + 2`. -/
@[expose] def ellHatBytes (p : FaestBavcParams) : ℕ :=
  p.ell / 8 + 3 * p.lambdaBytes + 2

/-- Extended VOLE row width `ellHat` in bits. -/
@[expose] def ellHatBits (p : FaestBavcParams) : ℕ := 8 * p.ellHatBytes

/-- BAVC decommitment length in bytes: `comBytes * τ + T_open * (λ / 8)`. -/
@[expose] def decomBytes (p : FaestBavcParams) : ℕ :=
  p.comBytes * p.tau + p.tOpen * p.lambdaBytes

/-- Expected FAEST v2.0 wire signature byte length (including `16`-byte salt/iv and `4`-byte
grinding counter). -/
@[expose] def expectedSigBytes (p : FaestBavcParams) : ℕ :=
  (p.tau - 1) * p.ellHatBytes + (p.lambdaBytes + 2) + p.ell / 8 +
    2 * p.lambdaBytes + p.decomBytes + p.lambdaBytes + 16 + 4

/-- Complete parameter validity predicate (byte alignment, `T_open`, `lHat ≤ 2^13`, exact wire
length). -/
@[expose] def Valid (p : FaestBavcParams) : Prop :=
  p.lambdaBits % 8 = 0 ∧ p.ell % 8 = 0 ∧ 1 ≤ p.tOpen ∧
    p.ellHatBits ≤ maxVoleHashBits ∧ p.proofBytes = p.expectedSigBytes

/-- Every `FaestBavcParams` has at least one total leaf (`1 ≤ L`). -/
theorem totalLeavesL_pos (p : FaestBavcParams) : 1 ≤ p.totalLeavesL := by
  unfold totalLeavesL tau0 tau1
  have hpos : 0 < p.chal.repetitions := p.chal.repetitions_pos
  have hsum := p.chal.smallCount_add_largeCount
  have hpow1 : 1 ≤ 2 ^ p.largeDepth := Nat.one_le_two_pow
  have hpow0 : 1 ≤ 2 ^ (p.largeDepth - 1) := Nat.one_le_two_pow
  by_cases h1 : p.chal.largeCount = 0
  · have hmul := Nat.mul_le_mul (show 1 ≤ p.chal.smallCount by omega) hpow0
    omega
  · have hmul := Nat.mul_le_mul (show 1 ≤ p.chal.largeCount by omega) hpow1
    omega

end FaestBavcParams

/-- Sum of `blockWidth` over the first `n` indices equals `blockOffset n`. -/
theorem sum_treeDepth_prefix (p : FaestBavcParams) (n : ℕ) :
    ∑ i : Fin n, p.treeDepth i.val = p.chal.blockOffset n := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, ChallengeParams.blockOffset_zero]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ChallengeParams.blockOffset_succ]
    rfl

/-- **Exact challenge bit-width identity**: the `τ` tree depths sum to exactly `n_Δ = λ - w`. -/
theorem sum_treeDepth_eq_nDelta (p : FaestBavcParams) :
    ∑ i : Fin p.tau, p.treeDepth i.val = p.nDelta := by
  rw [sum_treeDepth_prefix]
  exact p.chal.blockOffset_repetitions

/-- **Exact total leaf-count identity**: `∑_{i < τ} 2 ^ d_i = L = τ₁ · 2^k + τ₀ · 2^{k-1}`. -/
theorem sum_treeLeaves_eq_totalLeavesL (p : FaestBavcParams) :
    ∑ i : Fin p.tau, p.treeLeaves i.val = p.totalLeavesL := by
  have hrew : ∑ i : Fin p.tau, p.treeLeaves i.val =
      ∑ i : Fin p.tau,
        if i.val < p.tau1 then 2 ^ p.largeDepth else 2 ^ (p.largeDepth - 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [FaestBavcParams.treeLeaves, FaestBavcParams.treeDepth, ChallengeParams.blockWidth,
      FaestBavcParams.tau1, FaestBavcParams.largeDepth]
    by_cases h : i.val < p.chal.largeCount <;> simp only [h, ↓reduceIte]
  rw [hrew, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hle : p.tau1 ≤ p.tau := p.chal.largeCount_le
  have hc1 : (Finset.univ.filter fun i : Fin p.tau => i.val < p.tau1).card = p.tau1 := by
    have hbij : (Finset.univ.filter fun i : Fin p.tau => i.val < p.tau1).card =
        (Finset.univ : Finset (Fin p.tau1)).card :=
      Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hc2 : (Finset.univ.filter fun i : Fin p.tau => ¬ i.val < p.tau1).card = p.tau0 := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin p.tau))) (p := fun i : Fin p.tau => i.val < p.tau1)
    rw [hc1, Finset.card_univ, Fintype.card_fin] at hadd
    unfold FaestBavcParams.tau0 ChallengeParams.smallCount
    change (Finset.univ.filter fun i : Fin p.tau => ¬ i.val < p.tau1).card = p.tau - p.tau1
    omega
  rw [hc1, hc2]
  rfl

/-- Locked FAEST-128s v2.0 parameter set (`λ=128, τ=11, w=7, L=22528, T_open=102, 4506 B`). -/
@[expose] def faest128sParams : FaestBavcParams :=
  { chal := { securityBits := 128, repetitions := 11, grindingBits := 7,
              grindingBits_le := by omega, repetitions_pos := by omega, repetitions_le := by omega }
    tOpen := 102, ell := 1280, isEm := false, proofBytes := 4506 }

/-- Locked FAEST-256s v2.0 parameter set (`λ=256, τ=22, w=6, L=61440, T_open=245, 20696 B`). -/
@[expose] def faest256sParams : FaestBavcParams :=
  { chal := { securityBits := 256, repetitions := 22, grindingBits := 6,
              grindingBits_le := by omega, repetitions_pos := by omega, repetitions_le := by omega }
    tOpen := 245, ell := 3104, isEm := false, proofBytes := 20696 }

-- Concrete positive and negative parameter checks for FAEST-128s and FAEST-256s.
private example :
    faest128sParams.Valid ∧
    faest128sParams.nDelta = 121 ∧ faest128sParams.totalLeavesL = 22528 ∧
    faest128sParams.expectedSigBytes = 4506 ∧ faest128sParams.ellHatBits = 1680 ∧
    faest256sParams.Valid ∧
    faest256sParams.nDelta = 250 ∧ faest256sParams.totalLeavesL = 61440 ∧
    faest256sParams.expectedSigBytes = 20696 ∧ faest256sParams.ellHatBits = 3888 := by
  unfold FaestBavcParams.Valid
  decide

private example :
    let p1 : FaestBavcParams :=
      { faest128sParams with
        chal := { securityBits := 128, repetitions := 11, grindingBits := 10,
                  grindingBits_le := by omega, repetitions_pos := by omega,
                  repetitions_le := by omega } }
    let p2 : FaestBavcParams :=
      { faest256sParams with
        chal := { securityBits := 256, repetitions := 22, grindingBits := 10,
                  grindingBits_le := by omega, repetitions_pos := by omega,
                  repetitions_le := by omega } }
    ¬ ({ faest256sParams with tOpen := 246 }).Valid ∧
    ({ faest256sParams with tOpen := 246 }).expectedSigBytes = 20728 ∧
    p1.totalLeavesL = 19456 ∧ p2.totalLeavesL = 53248 := by
  refine ⟨fun h => ?_, by decide, by decide, by decide⟩
  rcases h with ⟨_, _, _, _, hbytes⟩
  change (20696 : ℕ) = 20728 at hbytes
  omega

/-! ### 2. OneTree Leaf Placement (`posInTree`), Marking, and Co-Path Counting -/

/-- OneTree leaf placement mapping tree `i < τ` and leaf `j < 2 ^ d_i` into the leaf band
`[L - 1, 2 * L - 1)`. -/
@[expose] def posInTree (p : FaestBavcParams) (i : Fin p.tau)
    (j : Fin (2 ^ p.treeDepth i.val)) : ℕ :=
  let half := 2 ^ (p.largeDepth - 1)
  if j.val < half then
    (p.totalLeavesL - 1) + p.tau * j.val + i.val
  else
    (p.totalLeavesL - 1) + p.tau * half + p.tau1 * (j.val - half) + i.val

private theorem mul_add_lt_mul {a b c d : ℕ} (hb : b < c) (hd : d < a) :
    a * b + d < a * c := by
  have hstep := Nat.mul_le_mul_left a (show b + 1 ≤ c by omega)
  rw [Nat.mul_succ] at hstep
  omega

private theorem eq_of_mul_add_eq {a b₁ b₂ c₁ c₂ : ℕ} (hc₁ : c₁ < a) (hc₂ : c₂ < a)
    (h : a * b₁ + c₁ = a * b₂ + c₂) : b₁ = b₂ ∧ c₁ = c₂ := by
  have ha : 0 < a := by omega
  have hdiv := congrArg (· / a) h
  have hmod := congrArg (· % a) h
  rw [Nat.mul_add_div ha, Nat.mul_add_div ha, Nat.div_eq_of_lt hc₁, Nat.div_eq_of_lt hc₂,
    Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hmod
  exact ⟨hdiv, hmod⟩

private theorem two_pow_largeDepth_eq (p : FaestBavcParams) :
    2 ^ p.largeDepth = 2 * 2 ^ (p.largeDepth - 1) := by
  have hk : 1 ≤ p.largeDepth := p.chal.largeWidth_pos
  have hsucc : p.largeDepth = (p.largeDepth - 1) + 1 := by omega
  conv_lhs => rw [hsucc, Nat.pow_succ, Nat.mul_comm]

private theorem largeIndex_of_ge_half (p : FaestBavcParams) (i : Fin p.tau)
    (j : Fin (2 ^ p.treeDepth i.val)) (hge : ¬ j.val < 2 ^ (p.largeDepth - 1)) :
    i.val < p.tau1 := by
  by_contra h
  have hd : p.treeDepth i.val = p.largeDepth - 1 := by
    unfold FaestBavcParams.treeDepth ChallengeParams.blockWidth
    simp only [FaestBavcParams.tau1, FaestBavcParams.largeDepth] at h ⊢
    simp only [h, ↓reduceIte]
  exact hge (Nat.lt_of_lt_of_eq j.isLt (congrArg (2 ^ ·) hd))

/-- Every `posInTree p i j` lies strictly inside the OneTree leaf band `[L - 1, 2 * L - 1)`. -/
theorem posInTree_bounds (p : FaestBavcParams) (i : Fin p.tau)
    (j : Fin (2 ^ p.treeDepth i.val)) :
    p.totalLeavesL - 1 ≤ posInTree p i j ∧ posInTree p i j < 2 * p.totalLeavesL - 1 := by
  have hL : 1 ≤ p.totalLeavesL := p.totalLeavesL_pos
  have htot : p.tau * 2 ^ (p.largeDepth - 1) +
      p.tau1 * 2 ^ (p.largeDepth - 1) = p.totalLeavesL := by
    have hsum : p.tau0 + p.tau1 = p.tau := p.chal.smallCount_add_largeCount
    unfold FaestBavcParams.totalLeavesL
    rw [two_pow_largeDepth_eq, ← hsum]
    ring
  unfold posInTree
  dsimp only
  split_ifs with hlt
  · have h1 := mul_add_lt_mul hlt i.isLt
    omega
  · have hi1 : i.val < p.tau1 := largeIndex_of_ge_half p i j hlt
    have hd : p.treeDepth i.val = p.largeDepth := by
      unfold FaestBavcParams.treeDepth ChallengeParams.blockWidth
      simp only [FaestBavcParams.tau1, FaestBavcParams.largeDepth] at hi1 ⊢
      simp only [hi1, ↓reduceIte]
    have hj : j.val < 2 ^ p.largeDepth := Nat.lt_of_lt_of_eq j.isLt (congrArg (2 ^ ·) hd)
    have h2 := mul_add_lt_mul (show j.val - 2 ^ (p.largeDepth - 1) < 2 ^ (p.largeDepth - 1) by
      have := two_pow_largeDepth_eq p
      omega) hi1
    omega

/-- Typed OneTree leaf index in `Fin (2 * L - 1)` produced by `posInTree`. -/
@[expose] def posInTreeFin (p : FaestBavcParams) (i : Fin p.tau)
    (j : Fin (2 ^ p.treeDepth i.val)) : Fin (2 * p.totalLeavesL - 1) :=
  ⟨posInTree p i j, (posInTree_bounds p i j).2⟩

/-- **Injectivity of `posInTree`**: distinct `(i₁, j₁) ≠ (i₂, j₂)` map to distinct OneTree leaf
indices in `Fin (2 * L - 1)`. -/
theorem posInTree_injective (p : FaestBavcParams) :
    Function.Injective (fun q : Σ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) =>
      posInTree p q.1 q.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  unfold posInTree at heq
  dsimp only at heq
  split_ifs at heq with h1 h2 h2
  · obtain ⟨hj, hi⟩ := eq_of_mul_add_eq (b₁ := j₁.val) (b₂ := j₂.val) i₁.isLt i₂.isLt (by omega)
    have hfi : i₁ = i₂ := Fin.ext hi
    subst hfi
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
  · exfalso
    have := mul_add_lt_mul h1 i₁.isLt
    omega
  · exfalso
    have := mul_add_lt_mul h2 i₂.isLt
    omega
  · have hi1 := largeIndex_of_ge_half p i₁ j₁ h1
    have hi2 := largeIndex_of_ge_half p i₂ j₂ h2
    obtain ⟨hj, hi⟩ := eq_of_mul_add_eq (b₁ := j₁.val - 2 ^ (p.largeDepth - 1))
      (b₂ := j₂.val - 2 ^ (p.largeDepth - 1)) hi1 hi2 (by omega)
    have hfi : i₁ = i₂ := Fin.ext hi
    subst hfi
    have hjeq : j₁.val = j₂.val := by omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hjeq))

/-- Heap parent index `(α - 1) / 2` of a non-root OneTree node `α > 0`. -/
@[expose] def oneTreeParent {L : ℕ} (α : Fin (2 * L - 1)) : Fin (2 * L - 1) :=
  ⟨(α.val - 1) / 2, by
    have h := α.isLt
    omega⟩

@[simp] theorem oneTreeParent_val {L : ℕ} (α : Fin (2 * L - 1)) :
    (oneTreeParent α).val = (α.val - 1) / 2 := rfl

/-- Bottom-up marking predicate characterizing the exact ancestor closure `M` of a leaf set `S`
in a `2 * L - 1`-node OneTree. -/
structure IsMarkedClosure (L : ℕ) (S M : Finset (Fin (2 * L - 1))) : Prop where
  /-- Every target node in `S` is a leaf (`L - 1 ≤ x`). -/
  leavesOnly : ∀ x ∈ S, L - 1 ≤ x.val
  /-- A leaf is marked iff it belongs to `S`. -/
  leafMem : ∀ x : Fin (2 * L - 1), L - 1 ≤ x.val → (x ∈ M ↔ x ∈ S)
  /-- An internal node `x < L - 1` is marked iff its left or right child is marked. -/
  internalMem : ∀ x : Fin (2 * L - 1), (hx : x.val < L - 1) →
    (x ∈ M ↔
      (⟨2 * x.val + 1, by omega⟩ : Fin (2 * L - 1)) ∈ M ∨
      (⟨2 * x.val + 2, by omega⟩ : Fin (2 * L - 1)) ∈ M)

/-- Bottom-up computable marking function on a `2 * L - 1`-node OneTree. -/
@[expose] def markOneTree (L : ℕ) (S : Finset (Fin (2 * L - 1))) (x : Fin (2 * L - 1)) : Bool :=
  if h : x.val < L - 1 then
    markOneTree L S ⟨2 * x.val + 1, by omega⟩ || markOneTree L S ⟨2 * x.val + 2, by omega⟩
  else
    decide (x ∈ S)
termination_by 2 * L - 1 - x.val

/-- Marked node set induced by `markOneTree L S`. -/
@[expose] def markedSet (L : ℕ) (S : Finset (Fin (2 * L - 1))) : Finset (Fin (2 * L - 1)) :=
  Finset.univ.filter fun x => markOneTree L S x = true

/-- `markedSet L S` satisfies `IsMarkedClosure L S` whenever all elements of `S` are leaves. -/
theorem isMarkedClosure_markedSet {L : ℕ} {S : Finset (Fin (2 * L - 1))}
    (hS : ∀ x ∈ S, L - 1 ≤ x.val) :
    IsMarkedClosure L S (markedSet L S) where
  leavesOnly := hS
  leafMem x hx := by
    simp only [markedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [markOneTree]
    have hnot : ¬ x.val < L - 1 := by omega
    simp only [hnot, ↓reduceDIte, decide_eq_true_eq]
  internalMem x hx := by
    simp only [markedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    conv_lhs => rw [markOneTree]
    simp only [hx, ↓reduceDIte, Bool.or_eq_true]

/-- Co-path sibling set: all non-root unmarked nodes whose parent is marked. -/
@[expose] def copathSiblings (L : ℕ) (M : Finset (Fin (2 * L - 1))) : Finset (Fin (2 * L - 1)) :=
  Finset.univ.filter fun x => 0 < x.val ∧ x ∉ M ∧ oneTreeParent x ∈ M

private theorem parent_mem_of_mem_isMarkedClosure {L : ℕ}
    {S M : Finset (Fin (2 * L - 1))} (hM : IsMarkedClosure L S M)
    {x : Fin (2 * L - 1)} (hx0 : 0 < x.val) (hxm : x ∈ M) :
    oneTreeParent x ∈ M := by
  have hp_lt : (oneTreeParent x).val < L - 1 := by
    have hxi := x.isLt
    rw [oneTreeParent_val]
    omega
  rw [hM.internalMem (oneTreeParent x) hp_lt]
  by_cases hpar : x.val % 2 = 1
  · left
    exact Eq.mp (congrArg (· ∈ M) (Fin.ext (by
      dsimp only [oneTreeParent]
      omega) : x = ⟨2 * (oneTreeParent x).val + 1, by omega⟩)) hxm
  · right
    exact Eq.mp (congrArg (· ∈ M) (Fin.ext (by
      dsimp only [oneTreeParent]
      omega) : x = ⟨2 * (oneTreeParent x).val + 2, by omega⟩)) hxm

/-- The root `0` belongs to any marked ancestor closure `M` of a nonempty leaf set `S`. -/
theorem root_mem_of_isMarkedClosure {L : ℕ}
    {S M : Finset (Fin (2 * L - 1))} (hM : IsMarkedClosure L S M) (hne : S.Nonempty) :
    (⟨0, by
      have := hne.choose.isLt
      omega⟩ : Fin (2 * L - 1)) ∈ M := by
  have hs_lt := hne.choose.isLt
  have hup : ∀ (k : ℕ) (x : Fin (2 * L - 1)), x.val ≤ k → x ∈ M →
      (⟨0, by omega⟩ : Fin (2 * L - 1)) ∈ M := by
    intro k
    induction k with
    | zero =>
      intro x hx hxm
      exact (Fin.ext (Nat.le_zero.mp hx) : x = ⟨0, by omega⟩) ▸ hxm
    | succ m ih =>
      intro x hx hxm
      by_cases hx0 : x.val = 0
      · exact (Fin.ext hx0 : x = ⟨0, by omega⟩) ▸ hxm
      · exact ih (oneTreeParent x) (by
          rw [oneTreeParent_val]
          omega)
          (parent_mem_of_mem_isMarkedClosure hM (Nat.pos_of_ne_zero hx0) hxm)
  obtain ⟨s, hs⟩ := hne
  exact hup s.val s le_rfl ((hM.leafMem s (hM.leavesOnly s hs)).mpr hs)

/-- **Exact OneTree co-path sibling counting identity**:
for any nonempty set of marked leaves `S` and ancestor closure `M`,
`copathSiblings.card + 2 * S.card = M.card + 1` (equivalently `|copath| = nh - 2τ + 1`). -/
theorem card_copathSiblings_eq {L : ℕ}
    {S M : Finset (Fin (2 * L - 1))} (hM : IsMarkedClosure L S M) (hne : S.Nonempty) :
    (copathSiblings L M).card + 2 * S.card = M.card + 1 := by
  have hs_lt := hne.choose.isLt
  let I : Finset (Fin (2 * L - 1)) := M.filter fun p => p.val < L - 1
  let C : Finset (Fin (2 * L - 1)) :=
    Finset.univ.filter fun x => 0 < x.val ∧ oneTreeParent x ∈ M
  have hC_card : 2 * I.card = C.card := by
    let f (bp : Bool × Fin (2 * L - 1)) (h : bp.2.val < L - 1) : Fin (2 * L - 1) :=
      ⟨2 * bp.2.val + if bp.1 then 1 else 2, by split_ifs <;> omega⟩
    calc 2 * I.card = ((Finset.univ : Finset Bool) ×ˢ I).card := by
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]
      _ = C.card := Finset.card_bij
        (fun bp hbp => f bp (Finset.mem_filter.mp (Finset.mem_product.mp hbp).2).2)
        (fun bp hbp => by
          obtain ⟨hpm, hlt⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hbp).2
          have hpar : oneTreeParent (f bp hlt) = bp.2 := Fin.ext (by
            dsimp only [f, oneTreeParent]
            split_ifs <;> omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [f]
            split_ifs <;> omega, hpar.symm ▸ hpm⟩)
        (fun bp₁ _ bp₂ _ heq => by
          have hv := congrArg Fin.val heq
          cases b₁ : bp₁.1 <;> cases b₂ : bp₂.1 <;>
            simp only [f, b₁, b₂, Bool.false_eq_true, ↓reduceIte] at hv <;>
            first | omega | exact Prod.ext (b₁.trans b₂.symm) (Fin.ext (by omega)))
        (fun x hx => by
          obtain ⟨_, hx0, hpm⟩ := Finset.mem_filter.mp hx
          have hxi := x.isLt
          refine ⟨(decide (x.val % 2 = 1), oneTreeParent x), Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hpm, by
              rw [oneTreeParent_val]
              omega⟩⟩, Fin.ext ?_⟩
          by_cases hodd : x.val % 2 = 1 <;>
            simp only [f, hodd, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
              oneTreeParent_val] <;> omega)
  have hC_split : (M.filter fun x => 0 < x.val).card + (copathSiblings L M).card = C.card := by
    simpa only [
      show C.filter (· ∈ M) = M.filter fun x => 0 < x.val from Finset.ext fun x => by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨hx0, _⟩, hxm⟩ => ⟨hxm, hx0⟩,
          fun ⟨hxm, hx0⟩ => ⟨⟨hx0, parent_mem_of_mem_isMarkedClosure hM hx0 hxm⟩, hxm⟩⟩,
      show C.filter (· ∉ M) = copathSiblings L M from Finset.ext fun x => by
        simp only [C, copathSiblings, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨hx0, hpm⟩, hxnm⟩ => ⟨hx0, hxnm, hpm⟩,
          fun ⟨hx0, hxnm, hpm⟩ => ⟨⟨hx0, hpm⟩, hxnm⟩⟩] using
      Finset.card_filter_add_card_filter_not (s := C) (p := (· ∈ M))
  have hM0 : (M.filter fun x => 0 < x.val).card + 1 = M.card := by
    have hr : (⟨0, by omega⟩ : Fin (2 * L - 1)) ∈ M := root_mem_of_isMarkedClosure hM hne
    simpa only [show M.erase ⟨0, by omega⟩ = M.filter fun x => 0 < x.val from Finset.ext fun x => by
      simp only [Finset.mem_erase, Finset.mem_filter, ne_eq, Fin.ext_iff]
      exact ⟨fun ⟨h0, hxm⟩ => ⟨hxm, Nat.pos_of_ne_zero h0⟩,
        fun ⟨hxm, hx0⟩ => ⟨Nat.ne_of_gt hx0, hxm⟩⟩] using Finset.card_erase_add_one hr
  have hMsplit : I.card + S.card = M.card := by
    simpa only [show (M.filter fun x => ¬ x.val < L - 1) = S from Finset.ext fun x => by
      simp only [Finset.mem_filter, Nat.not_lt]
      exact ⟨fun ⟨hxm, hx⟩ => (hM.leafMem x hx).mp hxm,
        fun hx => ⟨(hM.leafMem x (hM.leavesOnly x hx)).mpr hx, hM.leavesOnly x hx⟩⟩] using
      Finset.card_filter_add_card_filter_not (s := M) (p := fun x => x.val < L - 1)
  omega

/-- Target leaf set `S(iDelta) ⊆ Fin (2 * L - 1)` of a decoded `DecodeAllChall3` vector. -/
@[expose] def challengedLeafSet (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    Finset (Fin (2 * p.totalLeavesL - 1)) :=
  Finset.univ.image fun i : Fin p.tau => posInTreeFin p i (iDelta i)

/-- Every element of `challengedLeafSet` lies in the OneTree leaf band `[L - 1, 2L - 1)`. -/
theorem challengedLeafSet_leaves (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    ∀ x ∈ challengedLeafSet p iDelta, p.totalLeavesL - 1 ≤ x.val := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact (posInTree_bounds p i (iDelta i)).1

/-- Exact cardinality of `challengedLeafSet` is `τ` (all `τ` trees have disjoint leaves). -/
theorem card_challengedLeafSet (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    (challengedLeafSet p iDelta).card = p.tau := by
  unfold challengedLeafSet
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fin]
  · intro i₁ i₂ heq
    have hval : posInTree p i₁ (iDelta i₁) = posInTree p i₂ (iDelta i₂) := congrArg Fin.val heq
    have hsig := posInTree_injective p (a₁ := ⟨i₁, iDelta i₁⟩) (a₂ := ⟨i₂, iDelta i₂⟩) hval
    exact congrArg Sigma.fst hsig

/-- `challengedLeafSet` is always nonempty (`0 < τ`). -/
theorem challengedLeafSet_nonempty (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    (challengedLeafSet p iDelta).Nonempty :=
  Finset.card_pos.mp (by rw [card_challengedLeafSet]; exact p.chal.repetitions_pos)

/-- `T_open` sibling-cap acceptance predicate for a decoded challenge `iDelta`. -/
@[expose] def tOpenAccepted (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) : Bool :=
  decide ((copathSiblings p.totalLeavesL
    (markedSet p.totalLeavesL (challengedLeafSet p iDelta))).card ≤ p.tOpen)

/-- Exact equivalence between `tOpenAccepted = true` and `nh - 2τ + 1 ≤ T_open`. -/
theorem tOpenAccepted_iff_nh_le (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    let M := markedSet p.totalLeavesL (challengedLeafSet p iDelta)
    tOpenAccepted p iDelta = true ↔ M.card + 1 ≤ p.tOpen + 2 * p.tau := by
  intro M
  have hid := card_copathSiblings_eq
    (isMarkedClosure_markedSet (challengedLeafSet_leaves p iDelta))
    (challengedLeafSet_nonempty p iDelta)
  rw [card_challengedLeafSet] at hid
  unfold tOpenAccepted
  simp only [decide_eq_true_eq]
  dsimp only [M] at *
  omega

/-! ### 3. OneTree Seed Expansion, Co-Path Localization, and Reconstruction Completeness -/

/-- Honest top-down OneTree PRG seed at node `α : Fin (2 * L - 1)` from `rootSeed`. -/
@[expose] def oneTreeSeed {Seed : Type} {L : ℕ} (expand : Seed → ℕ → Seed × Seed)
    (rootSeed : Seed) (α : Fin (2 * L - 1)) : Seed :=
  if α.val = 0 then rootSeed
  else
    let p : Fin (2 * L - 1) := oneTreeParent α
    let pair := expand (oneTreeSeed expand rootSeed p) p.val
    if α.val % 2 == 1 then pair.1 else pair.2
termination_by α.val
decreasing_by
  rw [oneTreeParent_val]
  omega

/-- Verifier OneTree seed reconstruction from co-path seeds `copathVal` for any unmarked node `α`.
-/
@[expose] def reconstructOneTreeSeed {Seed : Type} {L : ℕ} (expand : Seed → ℕ → Seed × Seed)
    (M : Finset (Fin (2 * L - 1))) (copathVal : Fin (2 * L - 1) → Seed)
    (α : Fin (2 * L - 1)) : Seed :=
  if α.val = 0 then copathVal α
  else if oneTreeParent α ∈ M then copathVal α
  else
    let p : Fin (2 * L - 1) := oneTreeParent α
    let pair := expand (reconstructOneTreeSeed expand M copathVal p) p.val
    if α.val % 2 == 1 then pair.1 else pair.2
termination_by α.val
decreasing_by
  rw [oneTreeParent_val]
  omega

/-- **OneTree co-path localization**: for any nonempty leaf subset `S` and ancestor closure `M`,
`reconstructOneTreeSeed` at every unmarked node `α ∉ M` depends only on `copathVal` at
`copathSiblings L M` (and is independent of values at marked/challenged nodes in `M`). -/
theorem reconstructOneTreeSeed_eq_of_copath_agree {Seed : Type} {L : ℕ}
    (expand : Seed → ℕ → Seed × Seed)
    {S M : Finset (Fin (2 * L - 1))} (hM : IsMarkedClosure L S M) (hne : S.Nonempty)
    (c₁ c₂ : Fin (2 * L - 1) → Seed)
    (hcop : ∀ x ∈ copathSiblings L M, c₁ x = c₂ x) :
    ∀ α : Fin (2 * L - 1), α ∉ M →
      reconstructOneTreeSeed expand M c₁ α = reconstructOneTreeSeed expand M c₂ α := by
  have hroot := root_mem_of_isMarkedClosure hM hne
  have hstrong : ∀ (n : ℕ) (α : Fin (2 * L - 1)), α.val ≤ n → α ∉ M →
      reconstructOneTreeSeed expand M c₁ α = reconstructOneTreeSeed expand M c₂ α := by
    intro n
    induction n with
    | zero =>
      intro α hle hnm
      exfalso
      exact hnm ((Fin.ext (Nat.le_zero.mp hle) : α = ⟨0, by
        have := α.isLt
        omega⟩) ▸ hroot)
    | succ m ih =>
      intro α hle hnm
      by_cases h0 : α.val = 0
      · exfalso
        exact hnm ((Fin.ext h0 : α = ⟨0, by
          have := α.isLt
          omega⟩) ▸ hroot)
      · rw [reconstructOneTreeSeed, reconstructOneTreeSeed]
        simp only [h0, ↓reduceIte]
        by_cases hpm : oneTreeParent α ∈ M
        · simp only [hpm, ↓reduceIte]
          exact hcop α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hnm, hpm⟩)
        · simp only [hpm, ↓reduceIte]
          rw [ih (oneTreeParent α) (by
            rw [oneTreeParent_val]
            omega) hpm]
  intro α hnm
  exact hstrong α.val α le_rfl hnm

/-- **OneTree BAVC seed-reconstruction completeness**: whenever `copathVal` agrees with
`oneTreeSeed` on every node in `copathSiblings L M`, `reconstructOneTreeSeed` recovers the exact
`oneTreeSeed` at every unmarked node `α ∉ M` (in particular every non-challenged leaf). -/
theorem reconstructOneTreeSeed_eq_oneTreeSeed {Seed : Type} {L : ℕ}
    (expand : Seed → ℕ → Seed × Seed) (rootSeed : Seed)
    {S M : Finset (Fin (2 * L - 1))} (hM : IsMarkedClosure L S M) (hne : S.Nonempty)
    (copathVal : Fin (2 * L - 1) → Seed)
    (hcop : ∀ x ∈ copathSiblings L M, copathVal x = oneTreeSeed expand rootSeed x) :
    ∀ α : Fin (2 * L - 1), α ∉ M →
      reconstructOneTreeSeed expand M copathVal α = oneTreeSeed expand rootSeed α := by
  have hself : ∀ (n : ℕ) (α : Fin (2 * L - 1)), α.val ≤ n →
      reconstructOneTreeSeed expand M (oneTreeSeed expand rootSeed) α =
        oneTreeSeed expand rootSeed α := by
    intro n
    induction n with
    | zero =>
      intro α hle
      rw [reconstructOneTreeSeed]
      simp only [Nat.le_zero.mp hle, ↓reduceIte]
    | succ m ih =>
      intro α hle
      by_cases h0 : α.val = 0
      · rw [reconstructOneTreeSeed]
        simp only [h0, ↓reduceIte]
      · rw [reconstructOneTreeSeed]
        simp only [h0, ↓reduceIte]
        by_cases hpm : oneTreeParent α ∈ M
        · simp only [hpm, ↓reduceIte]
        · simp only [hpm, ↓reduceIte]
          conv_rhs => rw [oneTreeSeed]
          simp only [h0, ↓reduceIte]
          rw [ih (oneTreeParent α) (by
            rw [oneTreeParent_val]
            omega)]
  intro α hnm
  exact (reconstructOneTreeSeed_eq_of_copath_agree expand hM hne copathVal
    (oneTreeSeed expand rootSeed) hcop α hnm).trans (hself α.val α le_rfl)

/-! ### 4. Multi-Tree BAVC-to-VOLE Conversion (Arbitrary and Honest `c_i`) -/

/-- Global prover witness vector `u₀` extracted from tree `0`. -/
@[expose] def multiTreeU0 (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen) :
    BitString outLen :=
  (convertExpandedRows (p.treeDepth 0) (rows ⟨0, p.chal.repetitions_pos⟩)).u

/-- Honest prover VOLE correction string `c_i = u₀ ⊕ u_i` for repetition `i < τ`. -/
@[expose] def multiTreeCorrection (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (i : Fin p.tau) : BitString outLen :=
  multiTreeU0 p rows + (convertExpandedRows (p.treeDepth i.val) (rows i)).u

/-- At tree `i = 0`, the honest correction string `c_0 = u₀ ⊕ u₀` is identically zero. -/
theorem multiTreeCorrection_zero (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen) :
    multiTreeCorrection p rows ⟨0, p.chal.repetitions_pos⟩ = 0 := by
  funext k
  simp only [multiTreeCorrection, multiTreeU0, Pi.add_apply, Pi.zero_apply]
  cases (convertExpandedRows (p.treeDepth 0) (rows ⟨0, p.chal.repetitions_pos⟩)).u k <;> rfl

/-- Effective witness row induced by tree `i` under arbitrary prover-chosen correction string
`c i : BitString outLen`: `u_eff i = u_i ⊕ c_i`. -/
@[expose] def effectiveWitnessRow (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) (i : Fin p.tau) : BitString outLen :=
  (convertExpandedRows (p.treeDepth i.val) (rows i)).u + c i

/-- Multi-tree verifier adjusted VOLE column under arbitrary prover-chosen correction strings
`c : Fin τ → BitString outLen`: `q_{i,j} = qtmp_{i,j} ⊕ δ_{i,j} · c_i`. -/
@[expose] def multiTreeVerifierColMalicious (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) (i : Fin p.tau)
    (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) : BitString outLen :=
  (convertExpandedRows (p.treeDepth i.val) (verifierRows (rows i) delta)).columns j +
    fun k => (BitString.equivFin (p.treeDepth i.val)).symm delta j * c i k

/-- Arbitrary-correction VOLE correlation for repetition `i < τ` and level `j < d_i`, relating
verifier column `q_{i,j}` to effective witness `u_i ⊕ c_i`. -/
@[expose] def multiTreeMaliciousCorrelation (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) (i : Fin p.tau)
    (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) :
    VOLECorrelation Bool outLen where
  u := effectiveWitnessRow p rows c i
  v := (convertExpandedRows (p.treeDepth i.val) (rows i)).columns j
  delta := (BitString.equivFin (p.treeDepth i.val)).symm delta j
  w := multiTreeVerifierColMalicious p rows c i delta j

/-- **Arbitrary-correction BAVC-to-VOLE algebraic identity**: for any correction vector
`c : Fin τ → BitString outLen`, `q_{i,j} = (u_i ⊕ c_i) · δ_{i,j} ⊕ v_{i,j}` holds unconditionally.
-/
theorem multiTreeMaliciousCorrelation_valid (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) (i : Fin p.tau)
    (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) :
    (multiTreeMaliciousCorrelation p rows c i delta j).Valid := by
  intro k
  have hsingle := congrFun (convertExpandedRows_correlation (rows i) delta j) k
  simp only [multiTreeMaliciousCorrelation, multiTreeVerifierColMalicious, effectiveWitnessRow,
    Pi.add_apply] at hsingle ⊢
  rw [hsingle]
  cases (convertExpandedRows (p.treeDepth i.val) (rows i)).columns j k <;>
  cases (BitString.equivFin (p.treeDepth i.val)).symm delta j <;>
  cases c i k <;>
  cases (convertExpandedRows (p.treeDepth i.val) (rows i)).u k <;> rfl

/-- All `τ` trees induce the same effective witness `u₀ = multiTreeU0 p rows` under arbitrary `c`
if and only if `c` equals the honest correction vector `multiTreeCorrection p rows`. -/
theorem multiTreeMalicious_consistent_iff (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) :
    (∀ i : Fin p.tau, effectiveWitnessRow p rows c i = multiTreeU0 p rows) ↔
      (∀ i : Fin p.tau, c i = multiTreeCorrection p rows i) := by
  constructor
  · intro heff i
    have h0 := heff i
    dsimp only [effectiveWitnessRow] at h0
    dsimp only [multiTreeCorrection]
    have hadd := congrArg ((convertExpandedRows (p.treeDepth i.val) (rows i)).u + ·) h0
    rw [BitString.add_cancel_left, add_comm] at hadd
    exact hadd
  · intro hc i
    dsimp only [effectiveWitnessRow]
    rw [hc i]
    dsimp only [multiTreeCorrection]
    rw [add_comm (multiTreeU0 p rows)]
    exact BitString.add_cancel_left _ _

/-- Honest multi-tree verifier adjusted VOLE column `q_{i, j} = qtmp_{i, j} ⊕ δ_{i, j} · c_i`. -/
@[expose] def multiTreeVerifierCol (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (i : Fin p.tau) (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) :
    BitString outLen :=
  multiTreeVerifierColMalicious p rows (multiTreeCorrection p rows) i delta j

/-- Honest multi-tree VOLE correlation for repetition `i < τ` and tree level `j < d_i`, sharing
the common prover vector `u₀` across all `τ` trees. -/
@[expose] def multiTreeConversionCorrelation (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (i : Fin p.tau) (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) :
    VOLECorrelation Bool outLen where
  u := multiTreeU0 p rows
  v := (convertExpandedRows (p.treeDepth i.val) (rows i)).columns j
  delta := (BitString.equivFin (p.treeDepth i.val)).symm delta j
  w := multiTreeVerifierCol p rows i delta j

/-- **Multi-tree BAVC-to-VOLE correlation preservation**: for every repetition `i : Fin τ` and
level `j : Fin d_i`, the honest correction-adjusted verifier column satisfies
`VOLECorrelation.Valid` against the shared global vector `u₀`. -/
theorem multiTreeConversionCorrelation_valid (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (i : Fin p.tau) (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) :
    (multiTreeConversionCorrelation p rows i delta j).Valid := by
  have heff : effectiveWitnessRow p rows (multiTreeCorrection p rows) i = multiTreeU0 p rows :=
    (multiTreeMalicious_consistent_iff p rows (multiTreeCorrection p rows)).mpr (fun _ => rfl) i
  have hval := multiTreeMaliciousCorrelation_valid p rows (multiTreeCorrection p rows) i delta j
  simpa only [multiTreeMaliciousCorrelation, multiTreeConversionCorrelation, multiTreeVerifierCol,
    heff] using hval

/-- Zero-padded grinding-tail VOLE row for `r ∈ [n_Δ, λ)`. -/
@[expose] def grindingTailCorrelation {outLen : ℕ} (u : BitString outLen) (deltaBit : Bool) :
    VOLECorrelation Bool outLen :=
  { u := u, v := 0, delta := deltaBit, w := 0 }

/-- **Full `decodeAllChallenge` + multi-tree BAVC-to-VOLE consistency**: for any challenge
`chall3 : BitString λ` with `decodeAllChallenge p.chal chall3 = some iDelta`:
1. Every tree `i : Fin τ` and level `j : Fin d_i` uses the exact challenge bit
   `chall3[blockOffset i + j]` and satisfies `VOLECorrelation.Valid` against `u₀`.
2. Every grinding-tail position `r ∈ [n_Δ, λ)` has `chall3 r = false` and satisfies
   `VOLECorrelation.Valid` on the zero-padded tail row. -/
theorem multiTreeVole_from_decodeAllChall3_valid (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (chall3 : BitString p.lambdaBits)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (hdec : decodeAllChallenge p.chal chall3 = some iDelta) :
    (∀ (i : Fin p.tau) (j : Fin (p.treeDepth i.val)),
      (multiTreeConversionCorrelation p rows i (iDelta i) j).Valid ∧
      (multiTreeConversionCorrelation p rows i (iDelta i) j).delta =
        chall3 ⟨p.chal.blockOffset i.val + j.val, by
          have hp := p.chal.blockOffset_add_width_le i.isLt
          have hn : p.chal.nonGrindingBits ≤ p.chal.securityBits := Nat.sub_le _ _
          have hj := j.isLt
          dsimp only [FaestBavcParams.treeDepth] at hj
          dsimp only [FaestBavcParams.lambdaBits]
          omega⟩) ∧
    (∀ g : Fin p.wGrind,
      let idx : Fin p.lambdaBits := ⟨p.nDelta + g.val, by
        have hg := g.isLt
        have hle := p.chal.grindingBits_le
        dsimp only [FaestBavcParams.nDelta, FaestBavcParams.lambdaBits,
          FaestBavcParams.wGrind, ChallengeParams.nonGrindingBits] at hg ⊢
        omega⟩
      chall3 idx = false ∧ (grindingTailCorrelation (multiTreeU0 p rows) (chall3 idx)).Valid) := by
  have hgrind : grindingAccepted p.chal chall3 = true := by
    have his := decodeAllChallenge_isSome_iff p.chal chall3
    rw [hdec] at his
    exact his.symm
  have hiDelta : iDelta = fun i =>
      BitString.equivFin (p.chal.blockWidth i.val) (challengeBlock p.chal chall3 i) := by
    have hsome := decodeAllChallenge_eq_some p.chal chall3 hgrind
    rw [hdec] at hsome
    exact Option.some.inj hsome
  constructor
  · intro i j
    refine ⟨multiTreeConversionCorrelation_valid p rows i (iDelta i) j, ?_⟩
    dsimp only [multiTreeConversionCorrelation]
    rw [hiDelta]
    change (BitString.equivFin (p.chal.blockWidth i.val)).symm
      (BitString.equivFin (p.chal.blockWidth i.val) (challengeBlock p.chal chall3 i)) j = _
    rw [Equiv.symm_apply_apply]
    exact challengeBlock_apply p.chal chall3 i j
  · intro g
    have hbit : chall3 ⟨p.nDelta + g.val, by
      have hg := g.isLt
      have hle := p.chal.grindingBits_le
      dsimp only [FaestBavcParams.nDelta, FaestBavcParams.lambdaBits,
        FaestBavcParams.wGrind, ChallengeParams.nonGrindingBits] at hg ⊢
      omega⟩ = false :=
      (grindingAccepted_eq_true_iff p.chal chall3).mp hgrind g
    refine ⟨hbit, fun k => ?_⟩
    dsimp only [grindingTailCorrelation]
    rw [hbit]
    cases multiTreeU0 p rows k <;> rfl

-- Concrete `L = 4` OneTree witness: `S = {3, 6}`, ancestor closure `M = {0, 1, 2, 3, 6}`,
-- `copathSiblings = {4, 5}`, and `|copath| + 2 * |S| = 2 + 4 = 5 + 1 = |M| + 1`.
private example :
    let S : Finset (Fin (2 * 4 - 1)) := {⟨3, by decide⟩, ⟨6, by decide⟩}
    let M : Finset (Fin (2 * 4 - 1)) :=
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩}
    IsMarkedClosure 4 S M ∧
    (copathSiblings 4 M).card = 2 ∧
    (copathSiblings 4 M).card + 2 * S.card = M.card + 1 := by
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

end Cslib.Crypto.FAEST
