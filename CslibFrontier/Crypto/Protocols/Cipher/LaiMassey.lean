/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Uniform

/-!
# The Lai–Massey block cipher structure and orthomorphism hardening

Formalizes the algebraic block cipher structure of Lai and Massey (EUROCRYPT 1991) and its
orthomorphism-hardened variant studied by Vaudenay (FSE 1999) over an additive commutative group
`G`.

Without an orthomorphism, each round `lmRound f ⟨L, R⟩ = ⟨L + f (L - R), R + f (L - R)⟩` is
invertible for every (not necessarily invertible) round function `f : G → G`, but leaves the block
difference `L - R` strictly invariant across any number of rounds (`lmCipher_diff`). Composing the
left half with an orthomorphism `σ : G → G`—a bijection for which `x ↦ σ x - x` is also bijective
(`IsOrthomorphism σ`)—preserves multi-round invertibility while making the 1-round output
difference uniformly distributed when the round output `f (L - R)` is uniform
(`map_lmOrthoRound_diff_uniform`). On odd `ZMod q` (including every prime `q ≠ 2`), `x ↦ 2 * x` is
an orthomorphism (`isOrthomorphism_twoMul`), whereas no finite group with `∑ x : G, x ≠ 0` (in
particular `ZMod 2`) admits any orthomorphism (`no_orthomorphism_zmod2`).

## Main definitions

* `Cslib.Crypto.Protocols.Cipher.LaiMassey.Block`: two-half cipher state `(left, right)` in `G`.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmRound`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmRoundInv`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmRoundEquiv`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmCipher`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmCipherInv`: plain Lai–Massey round, inverse, bundled
  permutation, and multi-round cipher/decipher over `List (G → G)`.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.IsOrthomorphism`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoRound`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoRoundInv`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoRoundEquiv`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoCipher`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoCipherInv`: orthomorphism predicate and
  orthomorphism-hardened Lai–Massey rounds and multi-round cipher/decipher.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.twoMulEquiv`: multiplication-by-2 permutation of
  `ZMod q` for odd `q`.

## Main results

* `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmRound_diff`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmCipher_diff`: difference invariance `L - R` across
  arbitrarily many plain Lai–Massey rounds for arbitrary round functions `fs`.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmRoundInv_lmRound`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmRound_lmRoundInv`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmCipherInv_lmCipher`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmCipher_lmCipherInv`: multi-round invertibility of the
  plain Lai–Massey cipher without invertibility of round functions.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoRoundInv_lmOrthoRound`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoRound_lmOrthoRoundInv`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoCipherInv_lmOrthoCipher`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoCipher_lmOrthoCipherInv`: single-round and
  multi-round invertibility of orthomorphism-hardened Lai–Massey whenever `σInv` inverts `σ`.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.map_lmOrthoRound_diff_uniform`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.map_lmRound_diff_eq_pure`: exact 1-round difference
  uniformity under an orthomorphism versus point-mass difference invariance without one.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.isOrthomorphism_twoMul`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.isOrthomorphism_twoMul_of_prime`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.no_orthomorphism_of_sum_ne_zero`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.no_orthomorphism_zmod2`: positive construction
  `x ↦ 2 * x` for odd `q` (and prime `q ≠ 2`) and complete impossibility over groups with nonzero
  element sum, including `ZMod 2`.

## Scope

Algebraic invertibility, the multi-round plain difference-invariant distinguisher, exact 1-round
orthomorphism-hardened difference uniformity (`PMF`), and `ZMod q` orthomorphism
existence/impossibility over `[AddCommGroup G]`. Multi-round adaptive PRP/SPRP security bounds
(such as Vaudenay's 3/4-round decorrelation or H-coefficient proofs), concrete IDEA round functions,
and key-schedule expansions are out of scope.

## References

* X. Lai and J. L. Massey, *A Proposal for a New Block Encryption Standard*, EUROCRYPT 1990/1991.
* S. Vaudenay, *On the Lai–Massey Scheme*, FSE 1999.
-/

public section

namespace Cslib.Crypto.Protocols.Cipher.LaiMassey

open Cslib.Probability

/-- Two-half state `(left, right) ∈ G × G` for a Lai–Massey block cipher. -/
@[ext]
structure Block (G : Type*) where
  /-- Left block half. -/
  left : G
  /-- Right block half. -/
  right : G

/-- Computable decidable equality for `Block G`, exposed for cross-module `decide` tests. -/
instance instDecidableEqBlock {G : Type*} [DecidableEq G] : DecidableEq (Block G)
  | ⟨l₁, r₁⟩, ⟨l₂, r₂⟩ =>
    if hl : l₁ = l₂ then
      if hr : r₁ = r₂ then isTrue (by subst hl hr; rfl)
      else isFalse fun h => hr (congrArg Block.right h)
    else isFalse fun h => hl (congrArg Block.left h)

section Ciphers

variable {G : Type*} [AddCommGroup G]

/-- Orthomorphism predicate (Vaudenay, FSE 1999): both `σ` and `x ↦ σ x - x` are bijective. -/
@[expose] def IsOrthomorphism (σ : G → G) : Prop :=
  Function.Bijective σ ∧ Function.Bijective (fun x => σ x - x)

/-- Single orthomorphism-hardened Lai–Massey round: add `f (L - R)` to both halves and apply
`σ` to the updated left half. -/
@[expose] def lmOrthoRound (σ : G → G) (f : G → G) (b : Block G) : Block G :=
  ⟨σ (b.left + f (b.left - b.right)), b.right + f (b.left - b.right)⟩

/-- Inverse of a single orthomorphism-hardened Lai–Massey round using left-half inverse `σInv`. -/
@[expose] def lmOrthoRoundInv (σInv : G → G) (f : G → G) (b : Block G) : Block G :=
  ⟨σInv b.left - f (σInv b.left - b.right), b.right - f (σInv b.left - b.right)⟩

/-- Single plain Lai–Massey round `⟨L + f (L - R), R + f (L - R)⟩`. -/
@[expose] def lmRound (f : G → G) (b : Block G) : Block G :=
  ⟨b.left + f (b.left - b.right), b.right + f (b.left - b.right)⟩

/-- Inverse of a single plain Lai–Massey round `⟨L' - f (L' - R'), R' - f (L' - R')⟩`. -/
@[expose] def lmRoundInv (f : G → G) (b : Block G) : Block G :=
  ⟨b.left - f (b.left - b.right), b.right - f (b.left - b.right)⟩

/-- Multi-round orthomorphism-hardened Lai–Massey encryption applying `fs` left-to-right. -/
@[expose] def lmOrthoCipher (σ : G → G) (fs : List (G → G)) (b : Block G) : Block G :=
  fs.foldl (fun acc f => lmOrthoRound σ f acc) b

/-- Multi-round orthomorphism-hardened Lai–Massey decryption applying `fs` in reverse order. -/
@[expose] def lmOrthoCipherInv (σInv : G → G) (fs : List (G → G)) (b : Block G) : Block G :=
  fs.foldr (fun f acc => lmOrthoRoundInv σInv f acc) b

/-- Multi-round plain Lai–Massey encryption applying round functions `fs` left-to-right. -/
@[expose] def lmCipher (fs : List (G → G)) (b : Block G) : Block G :=
  fs.foldl (fun acc f => lmRound f acc) b

/-- Multi-round plain Lai–Massey decryption applying inverse rounds in reverse order. -/
@[expose] def lmCipherInv (fs : List (G → G)) (b : Block G) : Block G :=
  fs.foldr (fun f acc => lmRoundInv f acc) b

/-- One orthomorphism-hardened round is left-inverted by `lmOrthoRoundInv σInv f` whenever
`σInv` is a left inverse of `σ`, without requiring invertibility of `f`. -/
theorem lmOrthoRoundInv_lmOrthoRound {σ σInv : G → G} (hinv : Function.LeftInverse σInv σ)
    (f : G → G) (b : Block G) :
    lmOrthoRoundInv σInv f (lmOrthoRound σ f b) = b := by
  rcases b with ⟨l, r⟩
  simp only [lmOrthoRound, lmOrthoRoundInv, hinv (l + f (l - r))]
  have hdiff : l + f (l - r) - (r + f (l - r)) = l - r := by abel
  rw [hdiff]
  ext <;> dsimp only <;> abel

/-- One orthomorphism-hardened round is right-inverted by `lmOrthoRoundInv σInv f` whenever
`σInv` is a right inverse of `σ`, without requiring invertibility of `f`. -/
theorem lmOrthoRound_lmOrthoRoundInv {σ σInv : G → G} (hinv : Function.RightInverse σInv σ)
    (f : G → G) (b : Block G) :
    lmOrthoRound σ f (lmOrthoRoundInv σInv f b) = b := by
  rcases b with ⟨l, r⟩
  simp only [lmOrthoRound, lmOrthoRoundInv]
  have hdiff : (σInv l - f (σInv l - r)) - (r - f (σInv l - r)) = σInv l - r := by abel
  rw [hdiff]
  have hl : σInv l - f (σInv l - r) + f (σInv l - r) = σInv l := by abel
  have hr : r - f (σInv l - r) + f (σInv l - r) = r := by abel
  rw [hl, hr, hinv l]

/-- Single orthomorphism-hardened Lai–Massey round bundled as an equivalence. -/
@[expose] def lmOrthoRoundEquiv (σ : Equiv.Perm G) (f : G → G) : Equiv.Perm (Block G) where
  toFun := lmOrthoRound σ f
  invFun := lmOrthoRoundInv σ.symm f
  left_inv := lmOrthoRoundInv_lmOrthoRound σ.left_inv f
  right_inv := lmOrthoRound_lmOrthoRoundInv σ.right_inv f

/-- Multi-round orthomorphism-hardened decryption inverts encryption whenever `σInv` left-inverts
`σ`. -/
theorem lmOrthoCipherInv_lmOrthoCipher {σ σInv : G → G} (hinv : Function.LeftInverse σInv σ)
    (fs : List (G → G)) (b : Block G) :
    lmOrthoCipherInv σInv fs (lmOrthoCipher σ fs b) = b := by
  induction fs generalizing b with
  | nil => rfl
  | cons f rest ih =>
    change lmOrthoRoundInv σInv f
      (lmOrthoCipherInv σInv rest (lmOrthoCipher σ rest (lmOrthoRound σ f b))) = b
    rw [ih (lmOrthoRound σ f b), lmOrthoRoundInv_lmOrthoRound hinv f b]

/-- Multi-round orthomorphism-hardened encryption inverts decryption whenever `σInv` right-inverts
`σ`. -/
theorem lmOrthoCipher_lmOrthoCipherInv {σ σInv : G → G} (hinv : Function.RightInverse σInv σ)
    (fs : List (G → G)) (b : Block G) :
    lmOrthoCipher σ fs (lmOrthoCipherInv σInv fs b) = b := by
  induction fs generalizing b with
  | nil => rfl
  | cons f rest ih =>
    change lmOrthoCipher σ rest
      (lmOrthoRound σ f (lmOrthoRoundInv σInv f (lmOrthoCipherInv σInv rest b))) = b
    rw [lmOrthoRound_lmOrthoRoundInv hinv f _, ih b]

/-- A plain Lai–Massey round preserves the difference `left - right` for any `f : G → G`. -/
theorem lmRound_diff (f : G → G) (b : Block G) :
    (lmRound f b).left - (lmRound f b).right = b.left - b.right := by
  simp only [lmRound]
  abel

/-- `lmRoundInv f` left-inverts `lmRound f` for every `f : G → G`. -/
theorem lmRoundInv_lmRound (f : G → G) (b : Block G) :
    lmRoundInv f (lmRound f b) = b :=
  lmOrthoRoundInv_lmOrthoRound (σ := id) (σInv := id) (fun _ => rfl) f b

/-- `lmRound f` left-inverts `lmRoundInv f` for every `f : G → G`. -/
theorem lmRound_lmRoundInv (f : G → G) (b : Block G) :
    lmRound f (lmRoundInv f b) = b :=
  lmOrthoRound_lmOrthoRoundInv (σ := id) (σInv := id) (fun _ => rfl) f b

/-- Single plain Lai–Massey round bundled as a permutation `Equiv.Perm (Block G)`. -/
@[expose] def lmRoundEquiv (f : G → G) : Equiv.Perm (Block G) where
  toFun := lmRound f
  invFun := lmRoundInv f
  left_inv := lmRoundInv_lmRound f
  right_inv := lmRound_lmRoundInv f

/-- Multi-round plain Lai–Massey decryption inverts encryption for arbitrary round functions. -/
theorem lmCipherInv_lmCipher (fs : List (G → G)) (b : Block G) :
    lmCipherInv fs (lmCipher fs b) = b :=
  lmOrthoCipherInv_lmOrthoCipher (σ := id) (σInv := id) (fun _ => rfl) fs b

/-- Multi-round plain Lai–Massey encryption inverts decryption for arbitrary round functions. -/
theorem lmCipher_lmCipherInv (fs : List (G → G)) (b : Block G) :
    lmCipher fs (lmCipherInv fs b) = b :=
  lmOrthoCipher_lmOrthoCipherInv (σ := id) (σInv := id) (fun _ => rfl) fs b

/-- Difference-invariant distinguisher for plain Lai–Massey: across every list of round functions
`fs`, `(lmCipher fs b).left - (lmCipher fs b).right = b.left - b.right`. -/
theorem lmCipher_diff (fs : List (G → G)) (b : Block G) :
    (lmCipher fs b).left - (lmCipher fs b).right = b.left - b.right := by
  induction fs generalizing b with
  | nil => rfl
  | cons f rest ih =>
    change (lmCipher rest (lmRound f b)).left - (lmCipher rest (lmRound f b)).right =
      b.left - b.right
    rw [ih (lmRound f b), lmRound_diff]

end Ciphers

section UniformAndZMod

/-- Under any orthomorphism `σ : G → G`, drawing a uniform round output `t : G` makes the
1-round output difference `(lmOrthoRound σ (fun _ => t) b).left - (lmOrthoRound σ (fun _ => t)
b).right` exactly uniform over `G`, breaking the plain difference invariant. -/
theorem map_lmOrthoRound_diff_uniform {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {σ : G → G} (hσ : IsOrthomorphism σ) (b : Block G) :
    (PMF.uniformOfFintype G).map
        (fun t => (lmOrthoRound σ (fun _ => t) b).left -
          (lmOrthoRound σ (fun _ => t) b).right) =
      PMF.uniformOfFintype G := by
  have heq : (fun t => (lmOrthoRound σ (fun _ => t) b).left -
        (lmOrthoRound σ (fun _ => t) b).right) =
      (Equiv.addLeft b.left).trans
        ((Equiv.ofBijective (fun x => σ x - x) hσ.right).trans
          (Equiv.addRight (b.left - b.right))) := by
    funext t
    change σ (b.left + t) - (b.right + t) =
      (σ (b.left + t) - (b.left + t)) + (b.left - b.right)
    abel
  rw [heq]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv _

/-- Without an orthomorphism (`lmRound`), drawing a uniform round output `t : G` keeps the 1-round
difference deterministically fixed at `b.left - b.right` (point mass `PMF.pure`). -/
theorem map_lmRound_diff_eq_pure {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (b : Block G) :
    (PMF.uniformOfFintype G).map
        (fun t => (lmRound (fun _ => t) b).left - (lmRound (fun _ => t) b).right) =
      PMF.pure (b.left - b.right) := by
  simp only [lmRound_diff]
  exact PMF.map_const _ _

private theorem zmod_half_mul_two {q : ℕ} (hq : Odd q) :
    (((q + 1) / 2 : ℕ) : ZMod q) * 2 = 1 := by
  rcases hq with ⟨k, rfl⟩
  have hk : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  calc
    (((2 * k + 1 + 1) / 2 : ℕ) : ZMod (2 * k + 1)) * 2
      = ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2 := by rw [hk]
    _ = ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) + 1 := by push_cast; ring
    _ = 1 := by rw [ZMod.natCast_self, zero_add]

/-- Multiplication by `2` bundled as a permutation on `ZMod q` whenever `q` is odd. -/
@[expose] def twoMulEquiv {q : ℕ} (hq : Odd q) : Equiv.Perm (ZMod q) where
  toFun x := 2 * x
  invFun x := (((q + 1) / 2 : ℕ) : ZMod q) * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, zmod_half_mul_two hq, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, mul_comm 2 (((q + 1) / 2 : ℕ) : ZMod q), zmod_half_mul_two hq, one_mul]

/-- Over `ZMod q` with odd `q`, `x ↦ 2 * x` is an orthomorphism. -/
theorem isOrthomorphism_twoMul {q : ℕ} (hq : Odd q) :
    IsOrthomorphism (fun x : ZMod q => 2 * x) := by
  refine ⟨?_, ?_⟩
  · change Function.Bijective (twoMulEquiv hq)
    exact (twoMulEquiv hq).bijective
  · have hid : (fun x : ZMod q => 2 * x - x) = id := by
      funext x
      simp only [id_eq]
      ring
    rw [hid]
    exact Function.bijective_id

/-- Over `ZMod q` for any prime `q ≠ 2`, `x ↦ 2 * x` is an orthomorphism. -/
theorem isOrthomorphism_twoMul_of_prime {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2) :
    IsOrthomorphism (fun x : ZMod q => 2 * x) :=
  isOrthomorphism_twoMul (Nat.odd_iff.mpr ((hq.eq_two_or_odd).resolve_left hq2))

/-- No finite additive commutative group whose elements have nonzero sum (`∑ x : G, x ≠ 0`)
admits an orthomorphism. -/
theorem no_orthomorphism_of_sum_ne_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (hsum : ∑ x : G, x ≠ 0) :
    ¬ ∃ σ : G → G, IsOrthomorphism σ := by
  rintro ⟨σ, hσ⟩
  have h1 : ∑ x : G, σ x = ∑ x : G, x :=
    Fintype.sum_bijective σ hσ.left _ _ fun _ => rfl
  have h2 : ∑ x : G, (σ x - x) = ∑ x : G, x :=
    Fintype.sum_bijective (fun x => σ x - x) hσ.right _ _ fun _ => rfl
  have h3 : ∑ x : G, (σ x - x) = 0 := by
    rw [Finset.sum_sub_distrib, h1, sub_self]
  exact hsum (h2.symm.trans h3)

/-- Over `ZMod 2`, no orthomorphism exists at all (linear or nonlinear). -/
theorem no_orthomorphism_zmod2 : ¬ ∃ σ : ZMod 2 → ZMod 2, IsOrthomorphism σ :=
  no_orthomorphism_of_sum_ne_zero (by decide)

end UniformAndZMod

end Cslib.Crypto.Protocols.Cipher.LaiMassey
