/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Arithmetic Asymptotics of the Recursive Goldwasser–Micali Wire Bound

Arithmetic asymptotic step toward #12909 (after [KushilevitzOstrovsky1997], Section 3.2): analyzes
the numeric wire-length bound `gmRecursiveWireBound d s B` for a polynomially bounded prime
bit-length `B n` along hypercube dimension `d = 2 * m` and side length
`recursiveSide m a n = (n + 1) ^ (2 * m * a + 1)`. Constructing a growing `SingleServerCPIRFamily`
that achieves simultaneous asymptotic privacy, honest-party efficiency, and `O(N ^ (1 / m))`
communication is tracked under #12909.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.recursiveSide`: the polynomial side length
  `(n + 1) ^ (2 * m * a + 1)` of the asymptotic recursive wire-bound schedule.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveWireBound_isBigO`: arithmetic
  `O(N ^ (1 / m))` bound on `gmRecursiveWireBound` for `B n ≤ C * (n + 1) ^ a` and
  `N = recursiveSide m a n ^ (2 * m)`.
* `Cslib.Crypto.Protocols.PIR.Computational.eventually_gmRecursiveWireBound_lt`: the numeric wire
  bound is eventually strictly less than `N = recursiveSide m a n ^ (2 * m)`.

## References

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373, Section 3.2 (exact internal theorem numbering not verified against proceedings PDF).
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

/-- Side length used by the asymptotic recursive wire-bound schedule:
`(n + 1) ^ (2 * m * a + 1)`. -/
@[expose] def recursiveSide (m a n : ℕ) : ℕ := (n + 1) ^ (2 * m * a + 1)

private theorem natCast_pow_two_mul_rpow_inv {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    (((s ^ (2 * m) : ℕ) : ℝ)) ^ (1 / (m : ℝ)) = ((s ^ 2 : ℕ) : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  rw [one_div, Nat.cast_pow, pow_mul, ← Nat.cast_pow]
  exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hm0

private theorem affine_le_mul_pow {x B C a e c₁ c₀ : ℕ} (hx1 : 1 ≤ x) (hB : B ≤ C * x ^ a)
    (hae : a ≤ e) : c₁ * B + c₀ ≤ (c₁ * C + c₀) * x ^ e := by
  have hxa : x ^ a ≤ x ^ e := Nat.pow_le_pow_right hx1 hae
  have h1e : 1 ≤ x ^ e := le_trans (Nat.one_le_pow _ _ hx1) hxa
  calc c₁ * B + c₀ ≤ c₁ * (C * x ^ e) + c₀ * x ^ e := by
        gcongr
        · exact le_trans hB (Nat.mul_le_mul_left _ hxa)
        · exact Nat.le_mul_of_pos_right _ h1e
    _ = (c₁ * C + c₀) * x ^ e := by ring

private theorem two_mul_pow_le {x B C a d : ℕ} (hB : B ≤ C * x ^ a) :
    (2 * B) ^ d ≤ (2 * C) ^ d * x ^ (a * d) :=
  calc (2 * B) ^ d ≤ (2 * (C * x ^ a)) ^ d := Nat.pow_le_pow_left (by omega) _
    _ = (2 * C) ^ d * x ^ (a * d) := by rw [pow_mul x]; ring

private theorem gmRecursiveWireBound_le_mul_sq {m a C : ℕ} (hm : 1 ≤ m) {B : ℕ → ℕ}
    (hB : ∀ n, B n ≤ C * (n + 1) ^ a) (n : ℕ) :
    gmRecursiveWireBound (2 * m) (recursiveSide m a n) (B n) ≤
      ((12 * C + 3) + 2 * m * (4 * C + 1) + (2 * C) ^ (2 * m)) * recursiveSide m a n ^ 2 := by
  have hx1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hak : a ≤ 2 * m * a + 1 := by nlinarith
  have hsq : recursiveSide m a n ^ 2 = (n + 1) ^ (2 * m * a + 1) * (n + 1) ^ (2 * m * a + 1) := by
    rw [recursiveSide, sq]
  have h1 := affine_le_mul_pow (c₁ := 12) (c₀ := 3) hx1 (hB n) (e := 2 * m * a + 1) hak
  have h2 := affine_le_mul_pow (c₁ := 4) (c₀ := 1) hx1 (hB n) (e := 2 * m * a + 1) hak
  have h3 := two_mul_pow_le (d := 2 * m) (hB n)
  have hxe : (n + 1) ^ (a * (2 * m)) ≤ (n + 1) ^ (2 * m * a + 1) :=
    Nat.pow_le_pow_right hx1 (by rw [mul_comm a]; omega)
  have h1e : 1 ≤ (n + 1) ^ (2 * m * a + 1) := Nat.one_le_pow _ _ hx1
  rw [hsq, gmRecursiveWireBound, recursiveSide]
  set y := (n + 1) ^ (2 * m * a + 1)
  have h3' : (2 * B n) ^ (2 * m) ≤ (2 * C) ^ (2 * m) * (y * y) :=
    le_trans h3 (Nat.mul_le_mul_left _ (le_trans hxe (Nat.le_mul_of_pos_right _ h1e)))
  have h1' : 12 * B n + 3 ≤ (12 * C + 3) * (y * y) :=
    le_trans h1 (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h1e))
  have h2' : 2 * m * y * (4 * B n + 1) ≤ 2 * m * (4 * C + 1) * (y * y) :=
    calc 2 * m * y * (4 * B n + 1) ≤ 2 * m * y * ((4 * C + 1) * y) := Nat.mul_le_mul_left _ h2
      _ = 2 * m * (4 * C + 1) * (y * y) := by ring
  calc 12 * B n + 3 + 2 * m * y * (4 * B n + 1) + (2 * B n) ^ (2 * m)
      ≤ (12 * C + 3) * (y * y) + 2 * m * (4 * C + 1) * (y * y) +
          (2 * C) ^ (2 * m) * (y * y) := by gcongr
    _ = _ := by ring

/-- Arithmetic `O(N ^ (1 / m))` bound on `gmRecursiveWireBound` (step toward
[KushilevitzOstrovsky1997], Section 3.2, tracked under #12909): with dimension `2 * m`, side length
`recursiveSide m a n`, and prime bit-length `B n ≤ C * (n + 1) ^ a`, the numeric wire bound is
`O(N ^ (1 / m))` in `N = recursiveSide m a n ^ (2 * m)`. -/
theorem gmRecursiveWireBound_isBigO {m a C : ℕ} (hm : 1 ≤ m) {B : ℕ → ℕ}
    (hB : ∀ n, B n ≤ C * (n + 1) ^ a) :
    (fun n => (gmRecursiveWireBound (2 * m) (recursiveSide m a n) (B n) : ℝ)) =O[Filter.atTop]
      (fun n => (((recursiveSide m a n ^ (2 * m) : ℕ) : ℝ)) ^ (1 / (m : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound
    (((12 * C + 3) + 2 * m * (4 * C + 1) + (2 * C) ^ (2 * m) : ℕ) : ℝ) ?_
  refine Filter.Eventually.of_forall fun n => ?_
  rw [natCast_pow_two_mul_rpow_inv hm, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), ← Nat.cast_mul]
  exact_mod_cast gmRecursiveWireBound_le_mul_sq hm hB n

/-- Eventual strict sublinearity of the numeric wire bound `gmRecursiveWireBound` (step toward
[KushilevitzOstrovsky1997], Section 3.2, tracked under #12909): with dimension `2 * m`, side length
`recursiveSide m a n`, and prime bit-length `B n ≤ C * (n + 1) ^ a`, the wire bound is eventually
strictly less than `recursiveSide m a n ^ (2 * m)`. -/
theorem eventually_gmRecursiveWireBound_lt {m a C : ℕ} (hm : 1 ≤ m) {B : ℕ → ℕ}
    (hB : ∀ n, B n ≤ C * (n + 1) ^ a) :
    ∀ᶠ n in Filter.atTop,
      gmRecursiveWireBound (2 * m) (recursiveSide m a n) (B n) <
        recursiveSide m a n ^ (2 * m) := by
  refine Filter.eventually_atTop.2
    ⟨(12 * C + 3) + 2 * m * (4 * C + 1) + (2 * C) ^ (2 * m), fun n hn => ?_⟩
  refine gmRecursiveWireBound_lt_pow (by omega) ?_
  have hx1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hae : a ≤ 2 * m * a := by nlinarith
  have h1 := affine_le_mul_pow (c₁ := 12) (c₀ := 3) hx1 (hB n) hae
  have h2 := affine_le_mul_pow (c₁ := 4) (c₀ := 1) hx1 (hB n) hae
  have h3 := two_mul_pow_le (d := 2 * m) (hB n)
  rw [show a * (2 * m) = 2 * m * a by ring] at h3
  have hlow : (n + 1) ^ (2 * m * a) * (n + 1) ≤ recursiveSide m a n ^ (2 * m - 1) := by
    rw [← pow_succ]
    exact Nat.le_self_pow (by omega) _
  have hpos : 0 < (n + 1) ^ (2 * m * a) := Nat.pow_pos hx1
  set y := (n + 1) ^ (2 * m * a)
  have h2' : 2 * m * (4 * B n + 1) ≤ 2 * m * ((4 * C + 1) * y) := Nat.mul_le_mul_left _ h2
  have hmain : ((12 * C + 3) + 2 * m * (4 * C + 1) + (2 * C) ^ (2 * m)) * y < y * (n + 1) := by
    rw [mul_comm y]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
  calc (12 * B n + 3) + 2 * m * (4 * B n + 1) + (2 * B n) ^ (2 * m)
      ≤ ((12 * C + 3) + 2 * m * (4 * C + 1) + (2 * C) ^ (2 * m)) * y := by
        have : 2 * m * ((4 * C + 1) * y) = 2 * m * (4 * C + 1) * y := by ring
        rw [Nat.add_mul, Nat.add_mul]
        omega
    _ < y * (n + 1) := hmain
    _ ≤ _ := hlow

end Cslib.Crypto.Protocols.PIR.Computational
