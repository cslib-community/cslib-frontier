/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: local-only (filter specifications are a CSLib-frontier notion)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.FilterCapacity

/-!
# A generic minimum-order checker for low-pass specifications

A **low-pass specification** (`Complex.LowPassSpec`) gives, as rationals, a passband edge `ω_p`, a
stopband edge `ω_s` (both angular frequencies, in the unit of the transfer function's variable), a
passband ripple `r` and a stopband attenuation `a` in decibels. A real-rational transfer function
`P / Q` **satisfies** it (`Complex.LowPassSpec.Satisfies`) if, for some reference level `c > 0`,
its squared gain `G` has no pole on either band, lies in `[c / 10 ^ (r / 10), c]` on `[0, ω_p]`
and is at most `c / 10 ^ (a / 10)` on `[ω_s, ∞)` (`Complex.MeetsGainSpec`). The reference level is
existential, so a specification read relative to the passband maximum and one read relative to
any other level are both covered.

**The checker.** `Complex.minOrderCheck spec n cert` is a Boolean function of rational data. It
checks two rational enclosures of the decibel levels, `10 ^ (r / 10) ≤ 1 + e2` and
`a2 ≤ 10 ^ (a / 10)` (as `10 ^ r.num ≤ (1 + e2) ^ (10 r.den)` and `a2 ^ (10 a.den) ≤ 10 ^ a.num`),
and the filter certificate `Complex.filterCertOk` for the band edges and `e2`, `a2`. Its soundness,
`Complex.LowPassSpec.not_satisfies_of_minOrderCheck`, says that if it returns `true`, then no
`P / Q` with `deg P ≤ n` and `deg Q ≤ n` satisfies `spec`. A minimum-order claim for a concrete
specification is then one `decide +kernel` call; a certificate that is not tight enough makes the
checker return `false`, which proves nothing. An untrusted script chooses the certificate.

This is the "generic minimum-order checker" of #10482, milestone 6. Its intended client is the
`[[minimal]]` claim of the specification language of #10797, which states that every circuit
meeting the listed assertions has at least `n` reactive elements; that needs, besides this
checker, the bound of the degree of a circuit's transfer function by its number of reactive
elements (#10482, milestone 5), which is not here.

## Main definitions

* `Complex.LowPassSpec`, `Complex.LowPassSpec.Satisfies`: the specification and its meaning.
* `Complex.MinOrderCert`, `Complex.minOrderCheck`: the certificate and the check.

## Main results

* `Complex.MeetsGainSpec.mono`: a gain specification implies any weaker one (a smaller passband,
  a smaller stopband, a larger passband ratio, a smaller stopband ratio).
* `Complex.LowPassSpec.not_satisfies_of_minOrderCheck`: soundness of the checker.
-/

@[expose] public section

open Polynomial

namespace Complex

/-- A gain specification implies every weaker one: with a passband `[0, wp'] ⊆ [0, wp]`, a stopband
`[ws', ∞) ⊆ [ws, ∞)`, a passband ratio `L' ≥ L` and a stopband ratio `0 < M' ≤ M`. -/
theorem MeetsGainSpec.mono {P Q : ℝ[X]} {wp ws L M c wp' ws' L' M' : ℝ}
    (h : MeetsGainSpec P Q wp ws L M c) (hwp : wp' ≤ wp) (hws : ws ≤ ws') (hc : 0 ≤ c)
    (hL : 0 < L) (hLL : L ≤ L') (hM : 0 < M') (hMM : M' ≤ M) :
    MeetsGainSpec P Q wp' ws' L' M' c where
  pass ω hω := by
    obtain ⟨h0, h1, h2⟩ := h.pass ω ⟨hω.1, hω.2.trans hwp⟩
    exact ⟨h0, (div_le_div_of_nonneg_left hc hL hLL).trans h1, h2⟩
  stop ω hω := by
    obtain ⟨h0, h1⟩ := h.stop ω (Set.mem_Ici.mpr (hws.trans hω))
    exact ⟨h0, h1.trans (div_le_div_of_nonneg_left hc hM hMM)⟩

/-- A **low-pass specification** with rational data: passband `[0, passEdge]`, stopband
`[stopEdge, ∞)` (angular frequencies, in the unit of the transfer function's variable), passband
ripple `ripple` and stopband attenuation `atten`, both in decibels. -/
structure LowPassSpec where
  /-- The passband edge `ω_p`. -/
  passEdge : ℚ
  /-- The stopband edge `ω_s`. -/
  stopEdge : ℚ
  /-- The passband ripple, in dB. -/
  ripple : ℚ
  /-- The stopband attenuation, in dB. -/
  atten : ℚ
deriving Repr

/-- `P / Q` **satisfies** the low-pass specification if, for some reference level `c > 0`, it has
no pole on either band, its squared gain lies in `[c / 10 ^ (ripple / 10), c]` on the passband and
is at most `c / 10 ^ (atten / 10)` on the stopband. -/
def LowPassSpec.Satisfies (spec : LowPassSpec) (P Q : ℝ[X]) : Prop :=
  ∃ c > 0, MeetsGainSpec P Q spec.passEdge spec.stopEdge (10 ^ ((spec.ripple : ℝ) / 10))
    (10 ^ ((spec.atten : ℝ) / 10)) c

/-- A **minimum-order certificate**: an upper bound `e2` on the passband ratio minus one, a lower
bound `a2` on the stopband ratio, and the Landen certificate of `filterCertOk`. -/
structure MinOrderCert where
  /-- An upper bound on `10 ^ (ripple / 10) - 1`. -/
  e2 : ℚ
  /-- A lower bound on `10 ^ (atten / 10)`. -/
  a2 : ℚ
  /-- The Landen certificate for the two rings of the specification. -/
  landen : LandenCert
deriving Repr

/-- `10 ^ (x / 10) ≤ q`, checked on the numerator and the denominator of `x`:
`0 ≤ x`, `0 ≤ q` and `10 ^ x.num ≤ q ^ (10 * x.den)`. -/
def dbLeOk (x q : ℚ) : Bool :=
  decide (0 ≤ x) && decide (0 ≤ q) && decide ((10 : ℚ) ^ x.num.toNat ≤ q ^ (10 * x.den))

/-- `q ≤ 10 ^ (x / 10)`, checked as `0 ≤ x`, `0 ≤ q` and `q ^ (10 * x.den) ≤ 10 ^ x.num`. -/
def dbGeOk (x q : ℚ) : Bool :=
  decide (0 ≤ x) && decide (0 ≤ q) && decide (q ^ (10 * x.den) ≤ (10 : ℚ) ^ x.num.toNat)

/-- **The minimum-order check.** It checks the decibel enclosures `10 ^ (ripple / 10) ≤ 1 + e2`
and `a2 ≤ 10 ^ (atten / 10)` and the filter certificate refuting degree `n` for the band edges and
the ratios `1 + e2` and `a2`. -/
def minOrderCheck (spec : LowPassSpec) (n : ℕ) (cert : MinOrderCert) : Bool :=
  dbLeOk spec.ripple (1 + cert.e2) && dbGeOk spec.atten cert.a2 &&
    filterCertOk spec.passEdge spec.stopEdge cert.e2 cert.a2 n cert.landen

/-- A decibel ratio `10 ^ (x / 10)` with `0 ≤ x` rational, as the power `10 ^ (m / k)` with natural
`m = x.num` and `k = 10 x.den`. -/
theorem rpow_div_ten_eq {x : ℚ} (hx : 0 ≤ x) :
    (10 : ℝ) ^ ((x : ℝ) / 10) = 10 ^ (((x.num.toNat : ℕ) : ℝ) / ((10 * x.den : ℕ) : ℝ)) := by
  have h : ((x.num.toNat : ℕ) : ℝ) = x.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  rw [h, Rat.cast_def]
  push_cast
  rw [div_div, mul_comm (x.den : ℝ)]

/-- **Soundness of the minimum-order check.** If `minOrderCheck spec n cert` holds, then no
real-rational `P / Q` with `deg P ≤ n` and `deg Q ≤ n` satisfies `spec`. -/
theorem LowPassSpec.not_satisfies_of_minOrderCheck {spec : LowPassSpec} {n : ℕ}
    {cert : MinOrderCert} (hcheck : minOrderCheck spec n cert = true) {P Q : ℝ[X]}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n) : ¬ spec.Satisfies P Q := by
  rintro ⟨c, hc, hs⟩
  simp only [minOrderCheck, dbLeOk, dbGeOk, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨hr, he⟩, hrp⟩, ⟨ha, ha2⟩, hap⟩, hf⟩ := hcheck
  have hL : (10 : ℝ) ^ ((spec.ripple : ℝ) / 10) ≤ 1 + cert.e2 := by
    rw [rpow_div_ten_eq hr]
    have := Real.rpow_div_le_of_pow_le (x := 10) (q := ((1 + cert.e2 : ℚ) : ℝ))
      (m := spec.ripple.num.toNat) (n := 10 * spec.ripple.den) (by norm_num)
      (by exact_mod_cast he) (Nat.mul_ne_zero (by norm_num) spec.ripple.den_nz)
      (by exact_mod_cast hrp)
    rwa [Rat.cast_add, Rat.cast_one] at this
  have hM : (cert.a2 : ℝ) ≤ 10 ^ ((spec.atten : ℝ) / 10) := by
    rw [rpow_div_ten_eq ha]
    exact Real.le_rpow_div_of_pow_le (m := spec.atten.num.toNat) (n := 10 * spec.atten.den)
      (by norm_num) (by exact_mod_cast ha2)
      (Nat.mul_ne_zero (by norm_num) spec.atten.den_nz) (by exact_mod_cast hap)
  have := lt_max_natDegree_of_filterCertOk hf hs hc (by positivity) hL hM
  exact absurd (max_le hP hQ) (not_le.mpr this)

end Complex
