/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-!
# The Lai–Massey block cipher structure and orthomorphism hardening

Formalizes a standalone algebraic and idealized `PMF` core for the block cipher structure of Lai
and Massey (EUROCRYPT 1990) and an all-round orthomorphism-hardened variant inspired by Vaudenay
(ASIACRYPT 1999) over an additive commutative group `G`.

Without an orthomorphism (`σ = id`), each round
`lmRound f ⟨L, R⟩ = ⟨L + f (L - R), R + f (L - R)⟩` is invertible for every (not necessarily
invertible) round function `f : G → G`, but leaves the block difference `L - R` strictly invariant
across any number of rounds (`lmCipher_diff`). Composing the left half with `σ : G → G` yields
`lmOrthoRound σ` and the all-round cipher `lmOrthoCipher σ` (which applies `σ` on every round,
whereas Vaudenay's specification omits `σ` on the final round). Invertibility uses only left/right
invertibility of `σ`, while 1-round output-difference uniformity under a uniform additive round
increment `t` (`map_lmOrthoRound_diff_uniform`) requires only `Function.Bijective (fun x => σ x -
x)`. An `IsOrthomorphism σ` requires both `σ` and `x ↦ σ x - x` to be bijective. On odd `ZMod q`,
`x ↦ 2 * x` is an orthomorphism (`isOrthomorphism_twoMul`), whereas no finite group with
`∑ x : G, x ≠ 0` (such as `ZMod 2` or `ZMod 4`) admits any orthomorphism
(`no_orthomorphism_of_sum_ne_zero`).

## Scope

* Lai and Massey (EUROCRYPT 1990) and Vaudenay (ASIACRYPT 1999) are mentioned only as background
  context and were not consulted at source: no primary-source theorem, section, page, or LNCS
  volume locators are claimed, and no tracking issue or `CslibFrontierResults/` entry is
  registered.
* Formalizes a standalone algebraic and idealized `PMF` core over `[AddCommGroup G]`: multi-round
  algebraic invertibility (`lmOrthoCipherInv_lmOrthoCipher`, `lmOrthoCipher_lmOrthoCipherInv`),
  the plain difference invariant (`lmCipher_diff`), 1-round difference uniformity for a uniform
  increment `t` (`map_lmOrthoRound_diff_uniform`), and `ZMod q` orthomorphism existence and
  impossibility. Multi-round adaptive PRP/SPRP security bounds, asymptotic complexity, concrete
  IDEA round functions, and key schedules are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.Cipher.LaiMassey.Block`: two-half cipher state `(left, right)` in `G`.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.IsOrthomorphism`: predicate requiring bijectivity of
  both `σ` and `x ↦ σ x - x`.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoRound`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoRoundInv`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoRoundEquiv`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoCipher`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoCipherInv`: all-round orthomorphism-hardened
  Lai–Massey round, inverse, bundled permutation, and multi-round cipher/decipher over
  `List (G → G)`.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmRound`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmCipher`: abbreviations for the plain (`σ = id`)
  Lai–Massey round and multi-round cipher.

## Main results

* `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoRoundInv_lmOrthoRound`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoRound_lmOrthoRoundInv`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoCipherInv_lmOrthoCipher`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmOrthoCipher_lmOrthoCipherInv`: single-round and
  multi-round invertibility whenever `σInv` inverts `σ`, without invertibility of round functions
  (specializing to `lmRound` / `lmCipher` at `σ = σInv = id`).
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmRound_diff`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.lmCipher_diff`: difference invariance `L - R` across
  arbitrarily many plain (`σ = id`) rounds for arbitrary round functions `fs`.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.map_lmOrthoRound_diff_uniform`: exact 1-round
  difference uniformity under a uniform additive increment `t` whenever `x ↦ σ x - x` is
  bijective.
* `Cslib.Crypto.Protocols.Cipher.LaiMassey.isOrthomorphism_twoMul`,
  `Cslib.Crypto.Protocols.Cipher.LaiMassey.no_orthomorphism_of_sum_ne_zero`: positive
  construction `x ↦ 2 * x` for odd `q` and impossibility over finite groups with nonzero element
  sum.

## References

* X. Lai and J. L. Massey, *A Proposal for a New Block Encryption Standard*, EUROCRYPT 1990.
* S. Vaudenay, *On the Lai–Massey Scheme*, ASIACRYPT 1999.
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

/-- Orthomorphism predicate (Vaudenay, ASIACRYPT 1999): both `σ` and `x ↦ σ x - x` are
bijective. -/
@[expose] def IsOrthomorphism (σ : G → G) : Prop :=
  Function.Bijective σ ∧ Function.Bijective (fun x => σ x - x)

/-- Single orthomorphism-hardened Lai–Massey round: add `f (L - R)` to both halves and apply
`σ` to the updated left half. -/
@[expose] def lmOrthoRound (σ : G → G) (f : G → G) (b : Block G) : Block G :=
  ⟨σ (b.left + f (b.left - b.right)), b.right + f (b.left - b.right)⟩

/-- Inverse of a single orthomorphism-hardened Lai–Massey round using left-half inverse `σInv`. -/
@[expose] def lmOrthoRoundInv (σInv : G → G) (f : G → G) (b : Block G) : Block G :=
  ⟨σInv b.left - f (σInv b.left - b.right), b.right - f (σInv b.left - b.right)⟩

/-- Single plain Lai–Massey round (`σ = id`), `⟨L + f (L - R), R + f (L - R)⟩`. -/
abbrev lmRound (f : G → G) (b : Block G) : Block G :=
  lmOrthoRound id f b

/-- Multi-round orthomorphism-hardened Lai–Massey encryption applying `fs` left-to-right (all-round
variant applying `σ` on every round, including the final round). -/
@[expose] def lmOrthoCipher (σ : G → G) (fs : List (G → G)) (b : Block G) : Block G :=
  fs.foldl (fun acc f => lmOrthoRound σ f acc) b

/-- Multi-round orthomorphism-hardened Lai–Massey decryption applying `fs` in reverse order. -/
@[expose] def lmOrthoCipherInv (σInv : G → G) (fs : List (G → G)) (b : Block G) : Block G :=
  fs.foldr (fun f acc => lmOrthoRoundInv σInv f acc) b

/-- Multi-round plain Lai–Massey encryption (`σ = id`) applying round functions `fs`
left-to-right. -/
abbrev lmCipher (fs : List (G → G)) (b : Block G) : Block G :=
  lmOrthoCipher id fs b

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

/-- A plain (`σ = id`) Lai–Massey round preserves the difference `left - right` for any
`f : G → G`. -/
theorem lmRound_diff (f : G → G) (b : Block G) :
    (lmRound f b).left - (lmRound f b).right = b.left - b.right := by
  simp only [lmRound, lmOrthoRound, id_eq]
  abel

/-- Difference invariant for plain (`σ = id`) Lai–Massey: across every list of round functions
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

/-- For a single `lmOrthoRound` with a uniform additive increment `t`, the 1-round output
difference `(lmOrthoRound σ (fun _ => t) b).left - (lmOrthoRound σ (fun _ => t) b).right` is
uniform over `G` whenever `x ↦ σ x - x` is bijective. Bijectivity of `σ` itself is only needed for
round invertibility, not 1-round output-difference uniformity. -/
theorem map_lmOrthoRound_diff_uniform {G : Type*} [AddCommGroup G] [Fintype G]
    {σ : G → G} (hσ : Function.Bijective (fun x => σ x - x)) (b : Block G) :
    (PMF.uniformOfFintype G).map
        (fun t => (lmOrthoRound σ (fun _ => t) b).left -
          (lmOrthoRound σ (fun _ => t) b).right) =
      PMF.uniformOfFintype G := by
  have heq : (fun t => (lmOrthoRound σ (fun _ => t) b).left -
        (lmOrthoRound σ (fun _ => t) b).right) =
      (Equiv.addLeft b.left).trans
        ((Equiv.ofBijective (fun x => σ x - x) hσ).trans
          (Equiv.addRight (b.left - b.right))) := by
    funext t
    change σ (b.left + t) - (b.right + t) =
      (σ (b.left + t) - (b.left + t)) + (b.left - b.right)
    abel
  rw [heq]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv _

/-- Over `ZMod q` with odd `q`, `x ↦ 2 * x` is an orthomorphism. -/
theorem isOrthomorphism_twoMul {q : ℕ} (hq : Odd q) :
    IsOrthomorphism (fun x : ZMod q => 2 * x) := by
  refine ⟨?_, ?_⟩
  · simpa [ZMod.coe_unitOfCoprime] using
      Units.mulLeft_bijective (ZMod.unitOfCoprime 2 hq.coprime_two_left)
  · have hid : (fun x : ZMod q => 2 * x - x) = id := funext fun x => by
      simp only [two_mul, add_sub_cancel_right, id_eq]
    rw [hid]
    exact Function.bijective_id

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

end UniformAndZMod

end Cslib.Crypto.Protocols.Cipher.LaiMassey
