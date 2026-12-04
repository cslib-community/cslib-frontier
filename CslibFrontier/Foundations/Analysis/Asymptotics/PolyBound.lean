/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Uniform polynomial bounds with a variable base

For a family of instances `i : ι` with a size parameter `s i ≥ 2`, `Cslib.PolyBound s f` says
that `f i ≤ s i ^ k` for one exponent `k` and every `i`. Requiring the base to be at least `2`
lets constants, sums and products be absorbed into a larger exponent, so the bounds form a
calculus: constants and functions below `s` are bounded, and bounds are closed under `+`, `*`,
fixed powers, sums and products over a fixed finite index set, sums of polynomially many
polynomially bounded terms, substitution, `Nat.log` and `Nat.clog`, and `2 ^ Nat.clog 2`.
Products of polynomially many factors are not covered: `2 ^ n` is one and is not bounded.
Several size parameters of one instance (a short and a long scale, say) are compared by
`Cslib.PolyBound.grow` and `Cslib.PolyBound.comp`.

`Turing.MultiTapeTM.PolyBounded size u`, which bounds `u` by a polynomially bounded function
of `size`, is the same notion: it holds exactly when `PolyBound (fun a => size a + 2) u`, since
`c * (n + 1) ^ d ≤ (n + 2) ^ (c + d)` and `(n + 2) ^ k ≤ 2 ^ k * (n + 1) ^ k`. In particular, for
`f : ℕ → ℕ`, `Cslib.PolynomiallyBounded f` holds exactly when `PolyBound (· + 2) f`. The base
`s i + 2` is not built in here because the callers' sizes are themselves at least `2`, and a
fixed exponent of `s i` is the form their bounds take.

## Main definitions

* `Cslib.PolyBound`: `f` is bounded by a fixed power of a base `s ≥ 2`.

## Main results

* `Cslib.PolyBound.of_le_mul_pow`: a constant factor is absorbed into the exponent.
* `Cslib.PolyBound.sum_of_card`: a sum of polynomially many polynomially bounded terms.
* `Cslib.PolyBound.comp`: substitution of a polynomially bounded size.
* `Cslib.PolyBound.two_pow_clog`: rounding up to a power of two.

## References

* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, modules
  `OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact` (`Phase.Poly`) and
  `OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Cardinality` (`Rounds.SphereScale.Poly`, the
  case `s d = d + 2`)
-/

public section

/-- Two powers of a base `n ≥ 2` add up to at most the next power above both. -/
theorem Nat.pow_add_pow_le_pow_max_add_one {n : ℕ} (hn : 2 ≤ n) (i j : ℕ) :
    n ^ i + n ^ j ≤ n ^ (max i j + 1) := by
  have hi := Nat.pow_le_pow_right (by omega : 0 < n) (le_max_left i j)
  have hj := Nat.pow_le_pow_right (by omega : 0 < n) (le_max_right i j)
  rw [pow_succ]
  exact (Nat.add_le_add hi hj).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hn)

namespace Cslib

/-- `PolyBound s f`: the base `s` is at least `2` everywhere, and `f` is bounded by one fixed
power of it, `f i ≤ s i ^ k` for every `i`. -/
structure PolyBound {ι : Type*} (s f : ι → ℕ) : Prop where
  /-- The base is at least `2` everywhere. -/
  two_le : ∀ i, 2 ≤ s i
  /-- One exponent bounds `f` by a power of the base everywhere. -/
  exists_le_pow : ∃ k : ℕ, ∀ i, f i ≤ s i ^ k

namespace PolyBound

variable {ι κ : Type*} {s t f g : ι → ℕ}

theorem const (hs : ∀ i, 2 ≤ s i) (n : ℕ) : PolyBound s fun _ => n :=
  ⟨hs, n, fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hs i) n)⟩

theorem of_le (hs : ∀ i, 2 ≤ s i) (hf : ∀ i, f i ≤ s i) : PolyBound s f :=
  ⟨hs, 1, by simpa using hf⟩

theorem mono (h : PolyBound s f) (hg : ∀ i, g i ≤ f i) : PolyBound s g :=
  let ⟨k, hk⟩ := h.exists_le_pow
  ⟨h.two_le, k, fun i => (hg i).trans (hk i)⟩

/-- A bound for one base is a bound for any larger base. -/
theorem grow (h : PolyBound s f) (ht : ∀ i, s i ≤ t i) : PolyBound t f :=
  let ⟨k, hk⟩ := h.exists_le_pow
  ⟨fun i => (h.two_le i).trans (ht i), k,
    fun i => (hk i).trans (Nat.pow_le_pow_left (ht i) k)⟩

theorem add (hf : PolyBound s f) (hg : PolyBound s g) : PolyBound s fun i => f i + g i :=
  let ⟨j, hj⟩ := hf.exists_le_pow
  let ⟨k, hk⟩ := hg.exists_le_pow
  ⟨hf.two_le, max j k + 1, fun i => (Nat.add_le_add (hj i) (hk i)).trans
    (Nat.pow_add_pow_le_pow_max_add_one (hf.two_le i) j k)⟩

theorem mul (hf : PolyBound s f) (hg : PolyBound s g) : PolyBound s fun i => f i * g i :=
  let ⟨j, hj⟩ := hf.exists_le_pow
  let ⟨k, hk⟩ := hg.exists_le_pow
  ⟨hf.two_le, j + k, fun i => (Nat.mul_le_mul (hj i) (hk i)).trans_eq (pow_add ..).symm⟩

theorem pow (h : PolyBound s f) (n : ℕ) : PolyBound s fun i => f i ^ n :=
  let ⟨k, hk⟩ := h.exists_le_pow
  ⟨h.two_le, k * n, fun i => (Nat.pow_le_pow_left (hk i) n).trans_eq (pow_mul ..).symm⟩

/-- **Absorbing constants.** A bound `c * s i ^ k` with a constant `c` is a polynomial bound. -/
theorem of_le_mul_pow (hs : ∀ i, 2 ≤ s i) (c k : ℕ) (hf : ∀ i, f i ≤ c * s i ^ k) :
    PolyBound s f :=
  ((const hs c).mul ((of_le hs fun _ => le_rfl).pow k)).mono hf

/-- A sum over a fixed finite index set of polynomially bounded functions. -/
theorem sum (hs : ∀ i, 2 ≤ s i) (T : Finset κ) {g : κ → ι → ℕ}
    (hg : ∀ j ∈ T, PolyBound s (g j)) : PolyBound s fun i => ∑ j ∈ T, g j i := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using const hs 0
  | insert j T hj ih =>
    simpa only [Finset.sum_insert hj] using
      (hg j (Finset.mem_insert_self j T)).add (ih fun l hl => hg l (Finset.mem_insert_of_mem hl))

/-- A product over a fixed finite index set of polynomially bounded functions. -/
theorem prod (hs : ∀ i, 2 ≤ s i) (T : Finset κ) {g : κ → ι → ℕ}
    (hg : ∀ j ∈ T, PolyBound s (g j)) : PolyBound s fun i => ∏ j ∈ T, g j i := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using const hs 1
  | insert j T hj ih =>
    simpa only [Finset.prod_insert hj] using
      (hg j (Finset.mem_insert_self j T)).mul (ih fun l hl => hg l (Finset.mem_insert_of_mem hl))

/-- **Sums of polynomially many terms.** If the number of terms is polynomially bounded and every
term is below a polynomially bounded `b`, so is the sum. -/
theorem sum_of_card {T : ι → Finset κ} {g : ι → κ → ℕ} {b : ι → ℕ}
    (hT : PolyBound s fun i => (T i).card) (hb : PolyBound s b)
    (hg : ∀ i, ∀ j ∈ T i, g i j ≤ b i) : PolyBound s fun i => ∑ j ∈ T i, g i j :=
  (hT.mul hb).mono fun i => by
    simpa using Finset.sum_le_card_nsmul (T i) (g i) (b i) (hg i)

/-- **Substitution.** If `g` is polynomially bounded in the base `t` on `κ`, and `t ∘ e` is
polynomially bounded in `s`, then `g ∘ e` is polynomially bounded in `s`. -/
theorem comp {t g : κ → ℕ} {e : ι → κ} (hg : PolyBound t g)
    (he : PolyBound s fun i => t (e i)) : PolyBound s fun i => g (e i) :=
  let ⟨k, hk⟩ := hg.exists_le_pow
  (he.pow k).mono fun i => hk (e i)

theorem log (b : ℕ) (h : PolyBound s f) : PolyBound s fun i => Nat.log b (f i) :=
  h.mono fun _ => Nat.log_le_self b _

theorem clog (b : ℕ) (h : PolyBound s f) : PolyBound s fun i => Nat.clog b (f i) := by
  refine h.mono fun i => ?_
  rcases Nat.lt_or_ge 1 b with hb | hb
  · exact (Nat.clog_le_iff_le_pow hb).mpr (Nat.lt_pow_self hb).le
  · simp [Nat.clog_of_left_le_one hb]

theorem of_two_pow (h : PolyBound s fun i => 2 ^ f i) : PolyBound s f :=
  h.mono fun _ => Nat.lt_two_pow_self.le

theorem two_pow_add (hf : PolyBound s fun i => 2 ^ f i) (hg : PolyBound s fun i => 2 ^ g i) :
    PolyBound s fun i => 2 ^ (f i + g i) := by
  simpa only [pow_add] using hf.mul hg

/-- **Rounding up to a power of two.** `2 ^ Nat.clog 2 n ≤ 2 * n + 1`, so rounding a
polynomially bounded function up to a power of two keeps it polynomially bounded. -/
theorem two_pow_clog (h : PolyBound s f) : PolyBound s fun i => 2 ^ Nat.clog 2 (f i) := by
  refine (((const h.two_le 2).mul h).add (const h.two_le 1)).mono fun i => ?_
  rcases Nat.lt_or_ge 1 (f i) with hf | hf
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.clog_pos (by decide : 1 < 2) hf).ne'
    have := Nat.pow_pred_clog_lt_self 2 hf
    rw [hc, Nat.pred_eq_sub_one, Nat.add_one_sub_one] at this
    rw [hc, pow_succ]
    omega
  · simp [Nat.clog_of_right_le_one hf]

end PolyBound

end Cslib
