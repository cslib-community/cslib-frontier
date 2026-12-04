/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Naor–Shamir Visual Cryptography

This module formalizes Moni Naor and Adi Shamir's `(2, n)` and `(k, k)` visual secret sharing
constructions ([NaorShamir1994], 14-page author's copy: Definition 2.1, §3, and §4.2), where
shares are Boolean transparency grids sampled by randomly permuting the columns of two `n × m`
basis matrices `S0` (white pixel) and `S1` (black pixel), and reconstruction proceeds purely by
bitwise OR stacking of transparencies (`stackRow`, `stackWeight`) without computation:

1. **General model (`VisualScheme`, `IsThresholdVisualScheme`):**
   - `VisualScheme.shareDist b` applies a uniform random column permutation `π : Equiv.Perm (Fin m)`
     to `S0` (`b = false`) or `S1` (`b = true`).
   - `stackWeight Q (permuteCols M π) = stackWeight Q M` (`stackWeight_permuteCols`), so contrast
     bounds `(h, l)` with `l < h` hold deterministically for every share permutation
     (`IsThresholdVisualScheme.thresholdDecode_eq`).
   - `visualSecurity_of_colPerm`: exhibiting a single column permutation `σ` that sends `S0` to `S1`
     on the rows of `U` implies identical marginal `PMF` share distributions on `U` for `false`
     and `true`.
2. **Verified `(2, n)` family (`twoNScheme`, including `(2, 2)` at `n = 2`):**
   `m = n` subpixels with contrast `l = 1 < h = 2` (relative contrast `1 / n`, and `1 / 2` for
   `(2, 2)`) for every `2 ≤ n` (`twoNScheme_isThreshold`).
3. **Verified `(k, k)` Naor–Shamir family (`kkScheme` for `k = k' + 1`):**
   `m = 2 ^ k'` subpixels whose columns encode even-weight (`S0`) vs odd-weight (`S1`) subsets of
   `Fin (k' + 1)`, achieving contrast `l = 2 ^ k' - 1 < h = 2 ^ k'` and perfect security against
   every proper subset `U` (`kkScheme_isThreshold`).

## Scope

This module formalizes single-pixel `(k, n)` basis-matrix visual cryptography with contrast `(h, l)`
and perfect `PMF` security on forbidden row subsets. Unlike
`Cslib.Crypto.Protocols.SecretSharing.AccessScheme` (which reconstructs an exact element of `Key`
via an active decoder), visual cryptography restricts decoding to monotone Boolean OR-stacking
followed by visual weight thresholding (`l < h`). General monotone access structures beyond `(2, n)`
and `(k, k)`, multi-pixel image composition, and adaptive/cheating extensions are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.VisualScheme`: basis-matrix pair `(S0, S1)`.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.permuteCols`,
  `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.VisualScheme.shareDist`: column permutation
  and randomized share distribution.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.stackRow`,
  `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.stackWeight`: OR-superposition and its
  Hamming weight.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.IsThresholdVisualScheme`: `(k, l, h)`
  threshold contrast and perfect visual security predicate (`[NaorShamir1994]`, Definition 2.1).
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.twoNScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.kkScheme`: canonical `(2, n)` and `(k, k)`
  constructions (`[NaorShamir1994]`, §3 and §4.2).

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.stackWeight_permuteCols`: permutation
  invariance of OR-stacked Hamming weight.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.IsThresholdVisualScheme.thresholdDecode_eq`:
  deterministic threshold recovery for any qualified coalition and share permutation.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.visualSecurity_of_colPerm`: column-permutation
  witness lemma for perfect visual security.
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.twoNScheme_isThreshold`: `(2, n)` (`2 ≤ n`,
  including `(2, 2)`) visual cryptography scheme (`[NaorShamir1994]`, §3, registered in the
  results inventory).
* `Cslib.Crypto.Protocols.SecretSharing.VisualCrypto.kkScheme_isThreshold`: `(k' + 1, k' + 1)`
  visual cryptography scheme (`[NaorShamir1994]`, §4.2, Lemma 4.2, registered in the results
  inventory).

## References

* [M. Naor, A. Shamir, *Visual Cryptography*][NaorShamir1994], Definition 2.1, §3, and §4.2
  (Construction 2 and Lemma 4.2; 14-page author's copy, LNCS 950 pagination unverified).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.VisualCrypto

open Cslib.Probability

/-- A visual cryptography basis-matrix pair `S0` (white) and `S1` (black) for `n` participants
and pixel expansion `m`. -/
structure VisualScheme (n m : ℕ) where
  /-- Basis matrix of subpixels for a white (`false`) pixel. -/
  S0 : Matrix (Fin n) (Fin m) Bool
  /-- Basis matrix of subpixels for a black (`true`) pixel. -/
  S1 : Matrix (Fin n) (Fin m) Bool

/-- Permute the columns of a Boolean transparency matrix `M` by `π : Equiv.Perm (Fin m)`. -/
@[expose]
def permuteCols {n m : ℕ} (M : Matrix (Fin n) (Fin m) Bool) (π : Equiv.Perm (Fin m)) :
    Matrix (Fin n) (Fin m) Bool :=
  fun i j => M i (π j)

/-- The randomized share-matrix distribution of `C` on pixel `b : Bool`, obtained by applying a
uniformly random column permutation to `S0` (`false`) or `S1` (`true`). -/
noncomputable def VisualScheme.shareDist {n m : ℕ} (C : VisualScheme n m) (b : Bool) :
    PMF (Matrix (Fin n) (Fin m) Bool) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
    (fun π => permuteCols (if b then C.S1 else C.S0) π)

/-- Superimpose (OR-stack) the transparencies of coalition `Q` at subpixel column `j`. -/
@[expose]
def stackRow {n m : ℕ} (Q : Finset (Fin n)) (M : Matrix (Fin n) (Fin m) Bool) (j : Fin m) :
    Bool :=
  decide (∃ i ∈ Q, M i j = true)

/-- The Hamming weight (number of black subpixels) of the OR-superposition of coalition `Q`. -/
@[expose]
def stackWeight {n m : ℕ} (Q : Finset (Fin n)) (M : Matrix (Fin n) (Fin m) Bool) : ℕ :=
  (Finset.univ.filter (fun j => stackRow Q M j = true)).card

/-- Specification of a `(k, n)` threshold visual cryptography scheme ([NaorShamir1994],
Definition 2.1, 14-page author's copy): `h` corresponds to the paper's black threshold `d`, and `l`
corresponds to `d - α * m` (conditions 1–2 are `white_le` and `black_ge`, condition 3 is
`secure`). Accepted deviations from Definition 2.1: (a) basis collections are fixed to all column
permutations of `S0` and `S1`; (b) `white_le` and `black_ge` quantify over all coalitions `Q` with
`k ≤ Q.card` rather than `Q.card = k`; (c) equal sub-collection frequencies are formalized via
`PMF.map` under uniform column permutations. Intended for `k ≤ n` (when `n < k`, `white_le` and
`black_ge` hold vacuously because `Q.card ≤ n < k`). -/
structure IsThresholdVisualScheme {n m : ℕ} (C : VisualScheme n m) (k l h : ℕ) : Prop where
  /-- Strict visual contrast gap between white (`≤ l`) and black (`≥ h`) pixels. -/
  contrast_lt : l < h
  /-- Every qualified coalition stacking `S0` has at most `l` black subpixels. -/
  white_le : ∀ Q : Finset (Fin n), k ≤ Q.card → stackWeight Q C.S0 ≤ l
  /-- Every qualified coalition stacking `S1` has at least `h` black subpixels. -/
  black_ge : ∀ Q : Finset (Fin n), k ≤ Q.card → h ≤ stackWeight Q C.S1
  /-- Every forbidden coalition sees the exact same `PMF` share distribution for `false` and
  `true`. -/
  secure : ∀ U : Finset (Fin n), U.card < k →
    (C.shareDist false).map (fun M (u : U) => M u.val) =
      (C.shareDist true).map (fun M (u : U) => M u.val)

/-- Column permutations preserve the stacked Hamming weight of any coalition `Q`. -/
theorem stackWeight_permuteCols {n m : ℕ} (Q : Finset (Fin n)) (M : Matrix (Fin n) (Fin m) Bool)
    (π : Equiv.Perm (Fin m)) :
    stackWeight Q (permuteCols M π) = stackWeight Q M := by
  unfold stackWeight
  refine Finset.card_bijective π π.bijective fun j => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rfl

/-- Thresholding the stacked weight at `h` recovers the encrypted bit `b` deterministically for
every qualified coalition `Q` and every share permutation `π`. -/
theorem IsThresholdVisualScheme.thresholdDecode_eq {n m k l h : ℕ} {C : VisualScheme n m}
    (hC : IsThresholdVisualScheme C k l h) {Q : Finset (Fin n)} (hQ : k ≤ Q.card) (b : Bool)
    (π : Equiv.Perm (Fin m)) :
    decide (h ≤ stackWeight Q (permuteCols (if b then C.S1 else C.S0) π)) = b := by
  cases b
  · have hlt : stackWeight Q (permuteCols C.S0 π) < h := by
      rw [stackWeight_permuteCols]
      exact lt_of_le_of_lt (hC.white_le Q hQ) hC.contrast_lt
    simp [not_le.mpr hlt]
  · rw [stackWeight_permuteCols]
    simp [hC.black_ge Q hQ]

/-- **Column-permutation security lemma:** if a permutation `σ : Equiv.Perm (Fin m)` aligns the
rows of `U` in `C.S0` with those in `C.S1`, then `C` has identical marginal `PMF` share
distributions on `U` for `false` and `true`. -/
theorem visualSecurity_of_colPerm {n m : ℕ} {C : VisualScheme n m} {U : Finset (Fin n)}
    (σ : Equiv.Perm (Fin m)) (hσ : ∀ (u : U) (j : Fin m), C.S0 u.val (σ j) = C.S1 u.val j) :
    (C.shareDist false).map (fun M (u : U) => M u.val) =
      (C.shareDist true).map (fun M (u : U) => M u.val) := by
  calc (C.shareDist false).map (fun M (u : U) => M u.val)
      = (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
          (fun π (u : U) => permuteCols C.S0 π u.val) := by
            rw [VisualScheme.shareDist, PMF.map_comp]
            rfl
    _ = ((PMF.uniformOfFintype (Equiv.Perm (Fin m))).map (Equiv.mulLeft σ)).map
          (fun π (u : U) => permuteCols C.S0 π u.val) := by
            rw [PMF.uniformOfFintype_map_equiv]
    _ = (C.shareDist true).map (fun M (u : U) => M u.val) := by
            rw [VisualScheme.shareDist, PMF.map_comp, PMF.map_comp]
            congr 1
            funext π u j
            exact hσ u (π j)

section TwoOfN

/-- The canonical `(2, n)` visual cryptography scheme ([NaorShamir1994], §3, 14-page author's
copy; `m = n`, specializing to `(2, 2)` when `n = 2`): `S0` places `true` in column `0` of every
row, while `S1` is the identity matrix. -/
@[expose]
def twoNScheme (n : ℕ) : VisualScheme n n where
  S0 := fun _ j => decide (j.val = 0)
  S1 := fun i j => decide (i.val = j.val)

/-- Formalizes [NaorShamir1994], §3 (14-page author's copy; registered in the results
inventory): for every `n ≥ 2`, `twoNScheme n` is a `(2, n)` threshold visual cryptography scheme
with `l = 1 < h = 2` (relative contrast `1 / n`, and `1 / 2` for `(2, 2)`). -/
theorem twoNScheme_isThreshold {n : ℕ} (hn : 2 ≤ n) :
    IsThresholdVisualScheme (twoNScheme n) 2 1 2 where
  contrast_lt := by decide
  white_le := by
    intro Q _
    have hsub : Finset.univ.filter (fun j : Fin n => stackRow Q (twoNScheme n).S0 j = true) ⊆
        {⟨0, lt_of_lt_of_le (by decide) hn⟩} := by
      intro j hj
      obtain ⟨_, hi_eq⟩ := Finset.mem_filter.mp hj
      obtain ⟨_, _, hi⟩ := of_decide_eq_true hi_eq
      rw [Finset.mem_singleton]
      exact Fin.ext (of_decide_eq_true hi)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  black_ge := by
    intro Q hQ
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hQ)
    have hsub : {i₁, i₂} ⊆
        Finset.univ.filter (fun j : Fin n => stackRow Q (twoNScheme n).S1 j = true) := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj₂
      · exact decide_eq_true ⟨j, hi₁, by simp [twoNScheme]⟩
      · rw [Finset.mem_singleton.mp hj₂]
        exact decide_eq_true ⟨i₂, hi₂, by simp [twoNScheme]⟩
    have hcard : ({i₁, i₂} : Finset (Fin n)).card = 2 := Finset.card_pair hne
    exact hcard.symm.trans_le (Finset.card_le_card hsub)
  secure := by
    intro U hU
    by_cases hne : U.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hU_eq : U = {i₀} := by
        ext i
        refine ⟨fun hi => ?_, fun hi => (Finset.mem_singleton.mp hi) ▸ hi₀⟩
        by_contra hneq
        have hneq' : i ≠ i₀ := fun h => hneq (h ▸ Finset.mem_singleton_self _)
        have hlt : 1 < U.card := Finset.one_lt_card.mpr ⟨i, hi, i₀, hi₀, hneq'⟩
        omega
      let zeroCol : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
      refine visualSecurity_of_colPerm (Equiv.swap zeroCol i₀) fun u j => ?_
      have hu : u.val = i₀ := Finset.mem_singleton.mp (hU_eq ▸ u.property)
      rw [hu]
      simp only [twoNScheme, decide_eq_decide]
      constructor
      · intro h0
        have hswap : Equiv.swap zeroCol i₀ j = zeroCol := Fin.ext h0
        have hj : j = i₀ :=
          (Equiv.swap zeroCol i₀).injective (hswap.trans (Equiv.swap_apply_right zeroCol i₀).symm)
        exact congrArg Fin.val hj.symm
      · intro hij
        have hj : j = i₀ := Fin.ext hij.symm
        rw [hj, Equiv.swap_apply_right]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine visualSecurity_of_colPerm (Equiv.refl (Fin n)) fun u _ => ?_
      exact False.elim (Finset.notMem_empty u.val (hne ▸ u.property))

end TwoOfN

section KOfK

/-- The canonical `(k, k)` Naor–Shamir visual cryptography scheme ([NaorShamir1994], §4.2,
Construction 2, 14-page author's copy) for `k = k' + 1` participants with pixel expansion
`m = 2 ^ k'` (`r = 2 ^ k'!` permutations): columns of `S0` (resp. `S1`) encode all even-weight
(resp. odd-weight) binary vectors of length `k' + 1`. -/
@[expose]
def kkScheme (k' : ℕ) : VisualScheme (k' + 1) (2 ^ k') :=
  let parity (j : Fin (2 ^ k')) : Bool :=
    decide ((Finset.univ.filter (fun r : Fin k' => j.val.testBit r.val = true)).card % 2 = 1)
  { S0 := fun i j => if _ : i.val < k' then j.val.testBit i.val else parity j
    S1 := fun i j => if _ : i.val < k' then j.val.testBit i.val else !(parity j) }

/-- Parity of the first `k'` bits of column index `j : Fin (2 ^ k')`. -/
private def colParity {k' : ℕ} (j : Fin (2 ^ k')) : Bool :=
  (kkScheme k').S0 (Fin.last k') j

private lemma colParity_eq {k' : ℕ} (j : Fin (2 ^ k')) :
    colParity j =
      decide
        ((Finset.univ.filter (fun r : Fin k' => j.val.testBit r.val = true)).card % 2 = 1) := by
  simp [colParity, kkScheme]

private def flipCol {k' : ℕ} (r₀ : Fin k') (j : Fin (2 ^ k')) : Fin (2 ^ k') :=
  (BitVec.ofFin j ^^^ ((1#k') <<< r₀.val)).toFin

private lemma flipCol_involutive {k' : ℕ} (r₀ : Fin k') : Function.Involutive (flipCol r₀) := by
  intro j
  unfold flipCol
  rw [BitVec.ofFin_toFin, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.toFin_ofFin]

private def flipColPerm {k' : ℕ} (r₀ : Fin k') : Equiv.Perm (Fin (2 ^ k')) :=
  (flipCol_involutive r₀).toPerm

private lemma flipCol_testBit {k' : ℕ} (r₀ r : Fin k') (j : Fin (2 ^ k')) :
    (flipCol r₀ j).val.testBit r.val =
      if r = r₀ then !(j.val.testBit r.val) else j.val.testBit r.val := by
  rw [← BitVec.getLsbD_ofFin (flipCol r₀ j) r.val, ← BitVec.getLsbD_ofFin j r.val]
  rw [flipCol, BitVec.ofFin_toFin, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  have hlt : r.val < k' := r.isLt
  have hkpos : 0 < k' := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  by_cases hrr₀ : r = r₀
  · subst hrr₀
    simp [hlt, hkpos]
  · have hne : r.val ≠ r₀.val := fun h => hrr₀ (Fin.ext h)
    by_cases hlt' : r.val < r₀.val
    · simp [hrr₀, hlt, hlt']
    · have hsub : r.val - r₀.val ≠ 0 := by omega
      simp [hrr₀, hlt, hlt', hsub]

private lemma colParity_flipCol {k' : ℕ} (r₀ : Fin k') (j : Fin (2 ^ k')) :
    colParity (flipCol r₀ j) = !(colParity j) := by
  rw [colParity_eq, colParity_eq]
  let S : Finset (Fin k') :=
    Finset.univ.filter (fun r : Fin k' => j.val.testBit r.val = true)
  let S' : Finset (Fin k') :=
    Finset.univ.filter (fun r : Fin k' => (flipCol r₀ j).val.testBit r.val = true)
  change decide (S'.card % 2 = 1) = !(decide (S.card % 2 = 1))
  have hmod : (S'.card % 2 = 1) ↔ ¬ (S.card % 2 = 1) := by
    by_cases hr₀ : r₀ ∈ S
    · have hS' : S' = S.erase r₀ := by
        ext r
        rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
        by_cases hrr₀ : r = r₀
        · subst hrr₀
          have hb : j.val.testBit r.val = true := (Finset.mem_filter.mp hr₀).right
          have hflip := flipCol_testBit r r j
          simp only [↓reduceIte, hb] at hflip
          simp [hflip]
        · have hflip := flipCol_testBit r₀ r j
          simp only [hrr₀, ↓reduceIte] at hflip
          simp [hflip, hrr₀]
      have hcard : S'.card = S.card - 1 := hS' ▸ Finset.card_erase_of_mem hr₀
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r₀, hr₀⟩
      omega
    · have hS' : S' = insert r₀ S := by
        ext r
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
        by_cases hrr₀ : r = r₀
        · subst hrr₀
          have hb : j.val.testBit r.val = false := by
            by_contra hnt
            have htrue : j.val.testBit r.val = true := Bool.eq_true_of_not_eq_false hnt
            exact hr₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩)
          have hflip := flipCol_testBit r r j
          simp only [↓reduceIte, hb] at hflip
          simp [hflip]
        · have hflip := flipCol_testBit r₀ r j
          simp only [hrr₀, ↓reduceIte] at hflip
          simp [hflip, hrr₀]
      have hcard : S'.card = S.card + 1 := hS' ▸ Finset.card_insert_of_notMem hr₀
      omega
  rw [decide_eq_decide.mpr hmod, decide_not]

/-- Formalizes [NaorShamir1994], §4.2, Lemma 4.2 (14-page author's copy; `m = 2 ^ k'`,
`α = 1 / 2 ^ k'`, `k = k' + 1`; registered in the results inventory): for every `k' : ℕ`,
`kkScheme k'` is a `(k' + 1, k' + 1)` threshold visual cryptography scheme with
`l = 2 ^ k' - 1 < h = 2 ^ k'` and perfect security on every proper subset `U` (`U.card < k' + 1`).
-/
theorem kkScheme_isThreshold (k' : ℕ) :
    IsThresholdVisualScheme (kkScheme k') (k' + 1) (2 ^ k' - 1) (2 ^ k') where
  contrast_lt := Nat.sub_lt (Nat.two_pow_pos k') Nat.one_pos
  white_le := by
    intro Q _
    have hpos : 0 < 2 ^ k' := Nat.two_pow_pos k'
    let zeroCol : Fin (2 ^ k') := ⟨0, hpos⟩
    have h0_false : ∀ i : Fin (k' + 1), (kkScheme k').S0 i zeroCol = false := by
      intro i
      have hbits : ∀ r : ℕ, zeroCol.val.testBit r = false := by
        intro r
        change Nat.testBit 0 r = false
        simp
      dsimp only [kkScheme]
      split_ifs with hi
      · exact hbits i.val
      · have hfilter :
            Finset.univ.filter (fun r : Fin k' => zeroCol.val.testBit r.val = true) = ∅ := by
          ext r
          simp [hbits r.val]
        simp [hfilter]
    have hsub : Finset.univ.filter (fun j : Fin (2 ^ k') =>
        stackRow Q (kkScheme k').S0 j = true) ⊆ Finset.univ.erase zeroCol := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0
      subst h0
      obtain ⟨i, _, hi⟩ := of_decide_eq_true hj.right
      rw [h0_false i] at hi
      exact Bool.false_ne_true hi
    have hcard : (Finset.univ.erase zeroCol).card = 2 ^ k' - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    exact (Finset.card_le_card hsub).trans_eq hcard
  black_ge := by
    intro Q hQ
    have hQuniv : Q = Finset.univ := Finset.eq_univ_of_card Q (by
      have hle : Fintype.card (Fin (k' + 1)) ≤ Q.card := by simpa using hQ
      exact le_antisymm (Finset.card_le_univ Q) hle)
    have hall : ∀ j : Fin (2 ^ k'), stackRow Q (kkScheme k').S1 j = true := by
      intro j
      rw [hQuniv]
      refine decide_eq_true ?_
      by_cases hex : ∃ r : Fin k', j.val.testBit r.val = true
      · obtain ⟨r, hr⟩ := hex
        refine ⟨r.castSucc, Finset.mem_univ _, ?_⟩
        dsimp only [kkScheme]
        simp [r.isLt, hr]
      · refine ⟨Fin.last k', Finset.mem_univ _, ?_⟩
        dsimp only [kkScheme]
        have hfilter :
            Finset.univ.filter (fun r : Fin k' => j.val.testBit r.val = true) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun h => hex ⟨r, h⟩
        simp [hfilter]
    have hfilt :
        Finset.univ.filter (fun j : Fin (2 ^ k') => stackRow Q (kkScheme k').S1 j = true) =
          Finset.univ := by
      ext j
      simp [hall j]
    rw [stackWeight, hfilt, Finset.card_fin]
  secure := by
    intro U hU
    have hex : ∃ miss : Fin (k' + 1), miss ∉ U := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin (k' + 1))) ⊆ U := fun x _ => hall x
      have hcard : k' + 1 ≤ U.card := by simpa using Finset.card_le_card hsub
      omega
    obtain ⟨miss, hmiss⟩ := hex
    by_cases hlt : miss.val < k'
    · let r₀ : Fin k' := ⟨miss.val, hlt⟩
      refine visualSecurity_of_colPerm (flipColPerm r₀) fun u j => ?_
      have hune : u.val ≠ miss := fun h => hmiss (h ▸ u.property)
      have hflip : (flipColPerm r₀) j = flipCol r₀ j := rfl
      rw [hflip]
      dsimp only [kkScheme]
      by_cases hu : u.val.val < k'
      · let r : Fin k' := ⟨u.val.val, hu⟩
        have hne_r : r ≠ r₀ := fun h => hune (Fin.ext (congrArg (Fin.val (n := k')) h))
        have hget := flipCol_testBit r₀ r j
        simp only [hne_r, ↓reduceIte] at hget
        simp only [hu, ↓reduceDIte]
        exact hget
      · simp only [hu, ↓reduceDIte]
        rw [← colParity_eq, ← colParity_eq]
        exact colParity_flipCol r₀ j
    · have hmiss_last : miss = Fin.last k' := Fin.ext (by
        simp only [Fin.val_last]
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp miss.isLt) (Nat.le_of_not_lt hlt))
      refine visualSecurity_of_colPerm (Equiv.refl (Fin (2 ^ k'))) fun u j => ?_
      have hune : u.val ≠ Fin.last k' := fun h => hmiss (hmiss_last ▸ h ▸ u.property)
      have hu : u.val.val < k' := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.val.isLt)
        (fun h => hune (Fin.ext h))
      dsimp only [kkScheme]
      simp [hu]

end KOfK

end Cslib.Crypto.Protocols.SecretSharing.VisualCrypto
