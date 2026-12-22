/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.DyadicRecovery
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import Mathlib.Analysis.Normed.Group.AddCircle
import CslibFrontier.Algorithms.Quantum.OrderToFactor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime

/-!
# From a phase estimate to a factor

The classical post-processing of Shor's algorithm ([Shor][Shor1997], §5). A phase estimate `φ`
within `2^-(m + 2)` of `s / r` on the circle, with `s` coprime to the order `r` of `x` modulo `N`
and `2 ⌈log₂ N⌉ ≤ m + 2`, lies in the cell of `s / r` at the scale `2 ^ (2 ⌈log₂ N⌉)` of
`Cslib.ForMathlib.Rat.recoverDyadic N` or in one of its two neighbours, cyclically. The
continued-fraction recovery from that cell returns `s / r` itself, of denominator `r`, and for even
`r` with `x ^ (r / 2) ≠ -1`, `gcd (x ^ (r / 2) mod N - 1, N)` is a proper divisor of `N`
(`Cslib.Quantum.one_lt_gcd_pow_half_sub_one`). `Cslib.Quantum.orderFactor` tries the three cells
and returns the first candidate strictly between `1` and `N`, so a wrong cell never produces a wrong
answer (`Cslib.Quantum.orderFactor_proper`). It is computable in polynomial time
(`Cslib.Quantum.orderFactor_polyTime`).

**Scope.** Part of step 5c of the Shor plan (issue 20506). Shor recovers `r` by continued fractions
from a QFT outcome; here the phase comes from Kitaev's estimate, and the order itself is never
output, only the divisor it yields.

## Main definitions

* `Cslib.Quantum.orderFactor`: the divisor from a phase estimate.

## Main results

* `Cslib.Quantum.orderFactor_proper`: the post-processing succeeds on a close phase estimate.
* `Cslib.Quantum.orderFactor_polyTime`: the post-processing is polynomial-time.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5
-/

public section

namespace Cslib.Quantum

open Turing.MultiTapeTM Cslib.ForMathlib.Rat

/-- The distance of `x` to the nearest integer: the norm of `x` on the unit circle. -/
local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-- The number of cells of `recoverDyadic N`: `2 ^ (2 ⌈log₂ N⌉)`. -/
private def recoveryScale (N : ℕ) : ℕ := 2 ^ (2 * Nat.clog 2 N)

/-- The divisor candidate from cell `c`: if a fraction `j / r'` of denominator at most `N` lies in
the cell, `gcd (x ^ (r' / 2) mod N - 1, N)`, else `1`. -/
private def cellDivisor (N x c : ℕ) : ℕ :=
  ((recoverDyadic N c).map fun q => Nat.gcd (powMod N x (q.den / 2) - 1) N).getD 1

/-- The cell of `recoverDyadic N` containing the fractional part of `φ`, shifted by `d`. -/
private def phaseCell (N : ℕ) (φ : ℚ) (d : ℕ) : ℕ :=
  ((⌊Int.fract φ * recoveryScale N⌋).toNat + d) % recoveryScale N

/-- `g` is a proper divisor candidate of `N`: `1 < g < N`. -/
private def isProperGcd (N g : ℕ) : Bool := decide (1 < g ∧ g < N)

/-- The first proper candidate among `g₀, g₁, g₂`, else `1`. -/
private def firstProper (N g₀ g₁ g₂ : ℕ) : ℕ :=
  if isProperGcd N g₀ then g₀ else if isProperGcd N g₁ then g₁
  else if isProperGcd N g₂ then g₂ else 1

/-- **Shor's classical post-processing.** From a phase estimate `φ` for a base `x` modulo `N`,
recover candidate orders `r'` from the cell of `φ` (at the scale of
`Cslib.ForMathlib.Rat.recoverDyadic N`) and its two neighbours, and return the first
`gcd (x ^ (r' / 2) mod N - 1, N)` strictly between `1` and `N`, else `1`. -/
def orderFactor (N x : ℕ) (φ : ℚ) : ℕ :=
  firstProper N (cellDivisor N x (phaseCell N φ 0)) (cellDivisor N x (phaseCell N φ 1))
    (cellDivisor N x (phaseCell N φ (recoveryScale N - 1)))

private theorem cellDivisor_dvd (N x c : ℕ) : cellDivisor N x c ∣ N := by
  unfold cellDivisor
  cases recoverDyadic N c
  · exact one_dvd N
  · exact Nat.gcd_dvd_right _ _

/-- The output always divides `N`. -/
private theorem orderFactor_dvd (N x : ℕ) (φ : ℚ) : orderFactor N x φ ∣ N := by
  unfold orderFactor firstProper
  split_ifs <;> first | exact cellDivisor_dvd _ _ _ | exact one_dvd N

/-- Two cell indices in `[0, M)` whose difference is within `1` of a multiple of `M` differ by `0`,
`1` or `M - 1` modulo `M`. -/
private theorem exists_shift {M : ℕ} (hM : 2 ≤ M) {a b n : ℤ} (ha0 : 0 ≤ a) (haM : a < M)
    (hb0 : 0 ≤ b) (hbM : b < M) (h1 : b - a + n * M ≤ 1) (h2 : -1 ≤ b - a + n * M) :
    ∃ d, (d = 0 ∨ d = 1 ∨ d = M - 1) ∧ (a.toNat + d) % M = b.toNat := by
  have hM' : (2 : ℤ) ≤ M := by exact_mod_cast hM
  have hn : -1 ≤ n ∧ n ≤ 1 := by
    constructor <;> nlinarith
  have key (d : ℕ) (h : a.toNat + d = b.toNat ∨ a.toNat + d = b.toNat + M) :
      (a.toNat + d) % M = b.toNat := by
    have hbM' : b.toNat < M := by omega
    rcases h with h | h
    · rw [h, Nat.mod_eq_of_lt hbM']
    · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hbM']
  rcases (show n = -1 ∨ n = 0 ∨ n = 1 by omega) with rfl | rfl | rfl
  · exact ⟨M - 1, Or.inr (Or.inr rfl), key _ (by omega)⟩
  · rcases (show b = a ∨ b = a + 1 ∨ b + 1 = a by omega) with h | h | h
    · exact ⟨0, Or.inl rfl, key _ (by omega)⟩
    · exact ⟨1, Or.inr (Or.inl rfl), key _ (by omega)⟩
    · exact ⟨M - 1, Or.inr (Or.inr rfl), key _ (by omega)⟩
  · exact ⟨1, Or.inr (Or.inl rfl), key _ (by omega)⟩

private theorem two_le_recoveryScale {N : ℕ} (hN : 1 < N) : 2 ≤ recoveryScale N := by
  have := Nat.clog_pos (b := 2) (by norm_num) hN
  calc 2 = 2 ^ 1 := rfl
    _ ≤ recoveryScale N := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- If `φ` is within `1 / M` of `t ∈ [0, 1)` modulo `1`, the cell `⌊t M⌋` of `t` is the cell of
`φ` or one of its two neighbours. -/
private theorem exists_phaseCell_eq_floor {N : ℕ} (hN : 1 < N) {t φ : ℚ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hφ : |(φ - t) - round (φ - t)| ≤ 1 / recoveryScale N) :
    ∃ d, (d = 0 ∨ d = 1 ∨ d = recoveryScale N - 1) ∧
      ((phaseCell N φ d : ℕ) : ℚ) = ⌊t * recoveryScale N⌋ := by
  have hM := two_le_recoveryScale hN
  set M := recoveryScale N with hMdef
  have hMq : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  set n : ℤ := round (φ - t) - ⌊φ⌋
  have hf : φ - t - round (φ - t) = Int.fract φ - t - n := by
    simp only [n, Int.fract]
    push_cast
    ring
  rw [hf, abs_le] at hφ
  have hu1 : -1 ≤ Int.fract φ * M - t * M - n * M := by
    have := mul_le_mul_of_nonneg_right hφ.1 hMq.le
    rw [neg_mul, one_div, inv_mul_cancel₀ hMq.ne'] at this
    linarith
  have hu2 : Int.fract φ * M - t * M - n * M ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hφ.2 hMq.le
    rw [one_div, inv_mul_cancel₀ hMq.ne'] at this
    linarith
  set a := ⌊Int.fract φ * M⌋
  set b := ⌊t * M⌋
  have ha1 := Int.floor_le (Int.fract φ * M)
  have ha2 := Int.lt_floor_add_one (Int.fract φ * M)
  have hb1 := Int.floor_le (t * M)
  have hb2 := Int.lt_floor_add_one (t * M)
  have ha0 : 0 ≤ a := Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg φ) hMq.le)
  have haM : a < M := Int.floor_lt.mpr (by
    push_cast
    nlinarith [Int.fract_lt_one φ])
  have hb0 : 0 ≤ b := Int.floor_nonneg.mpr (mul_nonneg ht0 hMq.le)
  have hbM : b < M := Int.floor_lt.mpr (by
    push_cast
    nlinarith)
  have h1 : b - a + n * M ≤ 1 := by
    have : ((b - a + n * M : ℤ) : ℚ) < 2 := by
      push_cast
      linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast this)
  have h2 : -1 ≤ b - a + n * M := by
    have : (-2 : ℚ) < ((b - a + n * M : ℤ) : ℚ) := by
      push_cast
      linarith
    exact Int.lt_iff_add_one_le.mp (by exact_mod_cast this)
  obtain ⟨d, hd, hcell⟩ := exists_shift hM ha0 haM hb0 hbM h1 h2
  refine ⟨d, hd, ?_⟩
  rw [phaseCell, ← hMdef, hcell]
  exact_mod_cast Int.toNat_of_nonneg hb0

/-- If the phase `φ` is within `1 / M` of `s / r` modulo `1`, the reduced fraction `s / r` is
recovered from the cell of `φ` or one of its two neighbours. -/
private theorem exists_recoverDyadic_phaseCell {N r s : ℕ} (hN : 1 < N) (hrN : r ≤ N)
    (hs : s < r) (hcop : Nat.Coprime s r) {φ : ℚ}
    (hφ : |(φ - s / r) - round (φ - s / r)| ≤ 1 / recoveryScale N) :
    ∃ d, (d = 0 ∨ d = 1 ∨ d = recoveryScale N - 1) ∧
      recoverDyadic N (phaseCell N φ d) = some ((s : ℚ) / r) := by
  have hMq : (0 : ℚ) < recoveryScale N := by
    exact_mod_cast (show 0 < recoveryScale N by have := two_le_recoveryScale hN; omega)
  have hr0 : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨d, hd, hk⟩ := exists_phaseCell_eq_floor hN (by positivity)
    ((div_lt_one hr0).mpr (by exact_mod_cast hs)) hφ
  refine ⟨d, hd, ?_⟩
  have hpow : (2 : ℚ) ^ (2 * Nat.clog 2 N) = recoveryScale N := by
    simp [recoveryScale]
  apply recoverDyadic_eq_some
  · have := Rat.den_div_eq_of_coprime (a := s) (b := r) (by exact_mod_cast hr0)
      (by simpa using hcop)
    push_cast at this
    have hden : ((s : ℚ) / r).den = r := by exact_mod_cast this
    rw [hden]
    exact hrN
  · rw [hk, hpow, div_le_iff₀ hMq]
    exact Int.floor_le _
  · rw [hk, hpow, lt_div_iff₀ hMq]
    exact Int.lt_floor_add_one _

/-- If one of the three candidates is a proper divisor, so is the output. -/
private theorem isProperGcd_orderFactor {N x d : ℕ} {φ : ℚ}
    (hd : d = 0 ∨ d = 1 ∨ d = recoveryScale N - 1)
    (h : isProperGcd N (cellDivisor N x (phaseCell N φ d)) = true) :
    isProperGcd N (orderFactor N x φ) = true := by
  unfold orderFactor firstProper
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · rcases hd with rfl | rfl | rfl <;> simp_all

/-- **Shor's post-processing succeeds.** Let `x` have order `r` modulo `N > 1`, with `r` even and
`x ^ (r / 2) ≠ -1`. If the phase estimate `φ` is within `2^-(m + 2)` of `s / r` on the circle, for
some `s < r` coprime to `r`, and `2 ⌈log₂ N⌉ ≤ m + 2`, then `orderFactor N x φ` is a divisor of
`N` strictly between `1` and `N`. -/
theorem orderFactor_proper {N x r s m : ℕ} (hN : 1 < N) (hr : orderOf (x : ZMod N) = r)
    (he : Even r) (hne : (x : ZMod N) ^ (r / 2) ≠ -1) (hs : s < r) (hcop : Nat.Coprime s r)
    (hm : 2 * Nat.clog 2 N ≤ m + 2) {φ : ℚ} (hφ : ‖(φ : ℝ) - s / r‖ₒ ≤ 1 / 2 ^ (m + 2)) :
    1 < orderFactor N x φ ∧ orderFactor N x φ < N ∧ orderFactor N x φ ∣ N := by
  have : NeZero N := ⟨by omega⟩
  have hfin : IsOfFinOrder (x : ZMod N) := orderOf_pos_iff.mp (by omega)
  set u := hfin.isUnit.unit
  have hu : (u : ZMod N) = x := hfin.isUnit.unit_spec
  have hur : orderOf u = r := by rw [← orderOf_units, hu, hr]
  have hrN : r ≤ N := by
    rw [← hur]
    exact (orderOf_le_card_univ).trans (by
      rw [ZMod.card_units_eq_totient]
      exact Nat.totient_le N)
  -- The closeness on the circle as a rational inequality.
  have hφq : |(φ - s / r) - round (φ - s / r)| ≤ 1 / recoveryScale N := by
    have hcast : ((φ - s / r : ℚ) : ℝ) = (φ : ℝ) - s / r := by push_cast; rfl
    rw [← hcast, UnitAddCircle.norm_eq, Rat.round_cast] at hφ
    have hle : (1 : ℚ) / 2 ^ (m + 2) ≤ 1 / recoveryScale N := by
      rw [recoveryScale]
      push_cast
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hm)
    have h3 : ((|(φ - s / r) - round (φ - s / r)| : ℚ) : ℝ) ≤ ((1 / 2 ^ (m + 2) : ℚ) : ℝ) := by
      push_cast at hφ ⊢
      exact hφ
    exact (Rat.cast_le.mp h3).trans hle
  obtain ⟨d, hd, hrec⟩ := exists_recoverDyadic_phaseCell hN hrN hs hcop hφq
  have hden : ((s : ℚ) / r).den = r := by
    have := Rat.den_div_eq_of_coprime (a := s) (b := r) (by exact_mod_cast (show 0 < r by omega))
      (by simpa using hcop)
    push_cast at this
    exact_mod_cast this
  have hval : powMod N x (r / 2) = ((u ^ (r / 2) : (ZMod N)ˣ) : ZMod N).val := by
    rw [Units.val_pow_eq_pow_val, hu, ← Nat.cast_pow, ZMod.val_natCast,
      powMod_of_ne_zero (NeZero.ne N)]
  have hcell : cellDivisor N x (phaseCell N φ d) =
      Nat.gcd (((u ^ (orderOf u / 2) : (ZMod N)ˣ) : ZMod N).val - 1) N := by
    rw [cellDivisor, hrec, Option.map_some, Option.getD_some, hden, hval, hur]
  have hne' : u ^ (orderOf u / 2) ≠ -1 := fun h => hne (by
    rw [← hu, hur.symm, ← Units.val_pow_eq_pow_val, h, Units.val_neg, Units.val_one])
  have hgood := one_lt_gcd_pow_half_sub_one (hur ▸ he) hne'
  have hprop : isProperGcd N (cellDivisor N x (phaseCell N φ d)) = true := by
    rw [hcell, isProperGcd, decide_eq_true_eq]
    exact hgood
  have := isProperGcd_orderFactor hd hprop
  rw [isProperGcd, decide_eq_true_eq] at this
  exact ⟨this.1, this.2, orderFactor_dvd N x φ⟩

/-! ### Polynomial time -/

private theorem recoveryScale_polyTime : ComputableInPolyTime recoveryScale encNat encNat := by
  unfold recoveryScale
  polytime

private theorem phaseCell_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℚ) × ℕ => phaseCell p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encRat) encNat) encNat := by
  have hfl : ∀ q : ℚ, ⌊q⌋ = Rat.floor q := fun _ => rfl
  unfold phaseCell recoveryScale Int.fract
  simp only [hfl]
  polytime

private theorem cellDivisor_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => cellDivisor p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) encNat := by
  have hpm := @computableInPolyTime_powMod
  unfold cellDivisor
  polytime

private theorem firstProper_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => firstProper p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encNat (encProd encNat (encProd encNat encNat))) encNat := by
  unfold firstProper isProperGcd
  polytime

/-- **The post-processing is polynomial-time**, from `N` and `x` in binary and the phase estimate
as a binary rational. -/
@[fun_prop]
theorem orderFactor_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => orderFactor p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encRat) encNat := by
  have hN : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => p.1.1)
      (encProd (encProd encNat encNat) encRat) encNat := by
    polytime
  have hcell {d : (ℕ × ℕ) × ℚ → ℕ}
      (hd : ComputableInPolyTime d (encProd (encProd encNat encNat) encRat) encNat) :
      ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℚ => cellDivisor p.1.1 p.1.2 (phaseCell p.1.1 p.2 (d p)))
        (encProd (encProd encNat encNat) encRat) encNat :=
    cellDivisor_polyTime.comp ((hN.prod (by polytime)).prod
      (phaseCell_polyTime.comp ((hN.prod (by polytime)).prod hd)))
  exact firstProper_polyTime.comp (hN.prod ((hcell (by polytime)).prod ((hcell (by polytime)).prod
    (hcell ((by polytime : ComputableInPolyTime (fun n : ℕ => n - 1) encNat encNat).comp
      (recoveryScale_polyTime.comp hN))))))

end Cslib.Quantum

end
