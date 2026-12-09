/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TopDown
public import CslibFrontier.Computability.Communication.TopDown.Correlation
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Purely top-down near-agreement and correlation lower bounds for unbounded fan-in circuits

This module lifts the purely top-down communication lower bounds of
`CslibFrontier.Computability.Communication.TopDown.Correlation` to unbounded fan-in Boolean
circuits (`Cslib.Circuits.Boolean.Unbounded`), extending [Korten2026] from worst-case constant-depth
lower bounds (`CslibFrontier.Computability.Circuit.Boolean.TopDown`) to **near-agreement** and
**correlation decay** — with **zero switching lemma**, measuring agreement via the canonical
`Cslib.Circuits.Frontier.agreement`:

* **Relationship to switching-lemma bounds already on `main`:**
  - For *worst-case* parity, `CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp`
    (`two_pow_le_size_of_computes_parity_of_depthWith_le`) already dominates the `Θ(√(log n))`
    super-constant-depth worst-case regime in the exact same circuit model.
  - For *near-agreement and correlation against parity*,
    `CslibFrontier.Computability.Circuit.Boolean.Unbounded.ParityCorrelation` already proves
    strictly sharper switching-lemma bounds in the exact same circuit model:
    `abs_dens_agree_parity_sub_half_le_of_depthWith_le` (`|Pr - 1/2| ≤ C.size / 2 ^ (s + 1)`
    when `17 * s * (16 * s + 1) ^ (d - 1) ≤ n`),
    `abs_expect_signVal_mul_parity_le_add_of_depthWith_le` (constant `ε ≈ 1 / 300` vs
    `2 ^ (-23) * 194 ^ (-(d - 1))` here),
    `abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le` (`2 * C.size / 2 ^ (n ^ (1 / d) / 17)`),
    and `eventually_abs_expect_signVal_mul_parity_le_of_polySize` (`2 ^ (-n ^ (1 / d) / 34)`).
    Accordingly, all seven circuit-level parity theorems below are **purely top-down re-proofs**
    (zero switching lemma) that give weaker quantitative bounds than `Unbounded.ParityCorrelation`.
  - The genuinely non-dominated results of this module are the **near-majority** bounds
    (`two_rpow_lt_add_size_of_near_strictMajority`, `two_rpow_lt_add_size_of_near_majority`, and
    their super-constant-depth counterparts, improving on `Smolensky.MajorityCorrelation`'s
    `1 / (2 d)` and `AverageSensitivity`'s `1 / (2 (d - 1))` exponents) and the
    **protocol-level** theorems in `Communication.TopDown.Correlation`.

1. **Purely top-down near-agreement and correlation lower bounds at constant depth:**
   - **High-agreement hardness with exponent `1 / (d - 1)`:** for every depth `d ≥ 2`,
     any depth-`d` unbounded fan-in circuit agreeing with `parity n` on at least `127 / 128` of
     inputs has `n + C.size > 2 ^ (ε n ^ (1 / (d - 1)))` (`two_rpow_lt_add_size_of_near_parity`,
     a top-down re-proof of a weaker constant than
     `Unbounded.ParityCorrelation.abs_expect_signVal_mul_parity_le_add_of_depthWith_le`).
     The same `1 / (d - 1)` exponent holds for circuits agreeing with `strictMajority n` or
     `majority n` on at least `1 - 1 / (80 * (n + 1))` of inputs
     (`two_rpow_lt_add_size_of_near_strictMajority`, `two_rpow_lt_add_size_of_near_majority`).
   - **Polynomially small correlation decay against parity (top-down re-proof):** combining the
     purely top-down `127 / 128` lower bound with the protocol-level Impagliazzo hard-core lemma
     [Impagliazzo1995] and Yao's XOR lemma [Yao1982] yields, for every depth `d` and every
     `0 < β < 1 / (2 * (d + 1))`, that every circuit of AND/OR depth at most `d` with
     `n + C.size ≤ 2 ^ (n ^ β)` satisfies
     `|agreement {x | parity n x = true} {x | evalBit C x = true} - 1 / 2| ≤ n ^ (-β)` for all
     large `n` (`abs_agreement_parity_sub_half_le_rpow`, strictly weaker than
     `Unbounded.ParityCorrelation.abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le` and
     `eventually_abs_expect_signVal_mul_parity_le_of_polySize`, which give exponential decay
     `2 ^ (-Ω(n ^ (1 / d)))`; note also that the depth-0 circuit `x ↦ x 0` already has
     `Θ(1 / √n)` correlation with `majority n`, so `o(1 / √n)` correlation decay is impossible for
     majority).
2. **Purely top-down super-constant depth near-agreement and correlation bounds
   (`d(n) = Θ(√(log n))`):**
   - Tracking the exact triangular mirror-set product `194 ^ (d * (d - 1) / 2)` from
     `Communication.TopDown.Adversary` yields explicit finite-`n` and super-quasipolynomial
     near-agreement lower bounds at the diverging depth schedule
     `topDownDepthSchedule n = ⌊√(log₂ n) / 4⌋₊` (`tendsto_topDownDepthSchedule_atTop`):
     for all `n ≥ 2 ^ 100`, every circuit of AND/OR depth at most `topDownDepthSchedule n + 1`
     agreeing with `parity n` on `≥ 127 / 128` of inputs (or with `majority n` on
     `≥ 1 - 1 / (80 * (n + 1))` of inputs) satisfies
     `n + C.size > 2 ^ (2 ^ √(log₂ n) - 3)` (respectively `2 ^ (2 ^ √(log₂ n) - deficit - 1)`),
     ruling out both polynomial and quasipolynomial circuit size at super-constant depth
     (`two_rpow_logb_pow_lt_add_size_of_near_parity_superConstDepth`,
     `pow_lt_size_of_near_parity_superConstDepth`,
     `pow_lt_size_of_near_majority_superConstDepth`).
   - At `topDownCorrDepthSchedule n = ⌊√(log₂ n) / 8⌋₊`, every quasipolynomial-size circuit
     has super-polylogarithmically small correlation with `parity n`:
     `|agreement {x | parity n x = true} {x | evalBit C x = true} - 1 / 2| ≤ 2 ^ (-√(log₂ n) / 4)`
     (`abs_agreement_parity_sub_half_le_superConstDepth`).
   - *Note on depth scaling:* Korten's mirror-set recursion (`k_{i+1} = 194 k_i`,
     `p_{i+1} = 32768 k_i p_i`) intrinsically produces the factor `194 ^ (d * (d - 1) / 2) =
     2 ^ (Θ(d ^ 2))`, so the purely top-down adversary reaches super-constant depth
     `d(n) = Θ(√(log n))` (whereas bottom-up switching lemmas reach `d(n) = o(log n / log log n)`
     by avoiding the `c ^ (d ^ 2)` factor).

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.evalBit`: the single-output Boolean function computed by a
  1-output unbounded fan-in circuit.
* `Cslib.Circuits.Boolean.Unbounded.topDownDepthSchedule`: the super-constant depth schedule
  `⌊√(log₂ n) / 4⌋₊`.
* `Cslib.Circuits.Boolean.Unbounded.topDownCorrDepthSchedule`: the super-constant correlation
  depth schedule `⌊√(log₂ n) / 8⌋₊`.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.exists_kwRoundProtocol_evalBit`: every depth-`d` circuit
  gives a `d`-round KW protocol for `evalBit C` over its wires.
* `Cslib.Circuits.Boolean.Unbounded.agreement_parity_lt_of_depthWith_le`,
  `Cslib.Circuits.Boolean.Unbounded.two_rpow_lt_add_size_of_near_parity`: purely top-down
  `127 / 128` hardness for parity with exact `1 / (d - 1)` exponent.
* `Cslib.Circuits.Boolean.Unbounded.agreement_strictMajority_lt_of_depthWith_le`,
  `Cslib.Circuits.Boolean.Unbounded.agreement_majority_lt_of_depthWith_le`,
  `Cslib.Circuits.Boolean.Unbounded.two_rpow_lt_add_size_of_near_strictMajority`,
  `Cslib.Circuits.Boolean.Unbounded.two_rpow_lt_add_size_of_near_majority`: purely top-down
  error-tolerant hardness for strict majority and majority with exact `1 / (d - 1)` exponent.
* `Cslib.Circuits.Boolean.Unbounded.abs_agreement_parity_sub_half_le_of_depthWith_le`,
  `Cslib.Circuits.Boolean.Unbounded.abs_agreement_parity_sub_half_le_rpow`,
  `Cslib.Circuits.Boolean.Unbounded.abs_agreement_parity_sub_half_le_of_size_le_pow`:
  purely top-down polynomially small correlation decay against parity for subexponential-size
  depth-`d` circuits.
* `Cslib.Circuits.Boolean.Unbounded.tendsto_topDownDepthSchedule_atTop`,
  `Cslib.Circuits.Boolean.Unbounded.tendsto_topDownCorrDepthSchedule_atTop`,
  `Cslib.Circuits.Boolean.Unbounded.two_rpow_lt_add_size_of_near_parity_superConstDepth`,
  `Cslib.Circuits.Boolean.Unbounded.two_rpow_logb_pow_lt_add_size_of_near_parity_superConstDepth`,
  `Cslib.Circuits.Boolean.Unbounded.pow_lt_size_of_near_parity_superConstDepth`,
  `Cslib.Circuits.Boolean.Unbounded.two_rpow_lt_add_size_of_near_majority_superConstDepth`,
  `Cslib.Circuits.Boolean.Unbounded.pow_lt_size_of_near_majority_superConstDepth`,
  `Cslib.Circuits.Boolean.Unbounded.abs_agreement_parity_sub_half_le_superConstDepth`:
  purely top-down super-constant depth near-agreement and correlation lower bounds.

## References

* [O. Korten, *Top-Down Lower Bounds for All Depths*][Korten2026]
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
* [A. C. Yao, *Theory and applications of trapdoor functions*][Yao1982]
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.Circuits.Frontier Cslib.Communication Filter Asymptotics

/-! ### Section 1: Circuit-to-protocol bridge -/

/-- The Boolean function computed by a single-output unbounded fan-in circuit. -/
@[expose] def evalBit {n : ℕ} (C : Circuit signature n 1) : BooleanFunction n :=
  fun x => C.eval interpretation x 0

/-- Every circuit computes `evalBit C` as a single-output function. -/
private theorem computes_evalBit {n : ℕ} (C : Circuit signature n 1) :
    C.Computes interpretation (single (evalBit C)) := fun x =>
  funext fun j => by
    rw [Subsingleton.elim j 0]
    rfl

/-- Every circuit of AND/OR depth at most `d` on `n ≥ 1` inputs yields a `d`-round KW protocol for
`evalBit C` whose message alphabet is its wires `Wire n C.size`. -/
theorem exists_kwRoundProtocol_evalBit {n d : ℕ} (C : Circuit signature n 1) (i₀ : Fin n)
    (hd : C.depthWith andOrCost ≤ d) :
    ∃ P : KWRoundProtocol (Fin n) (Wire n C.size) d, P.SolvesKW (evalBit C) :=
  exists_roundProtocol_of_computes (computes_evalBit C) i₀ hd

/-- The wire alphabet of a circuit on `n ≥ 1` inputs is nonempty. -/
private theorem wire_nonempty {n g : ℕ} (hn : 0 < n) : Nonempty (Wire n g) :=
  ⟨.input ⟨0, hn⟩⟩

/-! ### Elementary growth and logarithmic inequalities -/

private theorem logb_ge_of_two_pow_le {k n : ℕ} (hn : 2 ^ k ≤ n) :
    (k : ℝ) ≤ Real.logb 2 n := by
  have hpow : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn
  have hE : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  exact hE ▸ Real.logb_le_logb_of_le one_lt_two (by positivity) hpow

private theorem logb_two_mul_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (2 * ((n : ℝ) + 1)) ≤ Real.logb 2 n + 2 := by
  have hnpos : (0 : ℝ) < n := by positivity
  have h4n : 2 * ((n : ℝ) + 1) ≤ 4 * (n : ℝ) := by cast_linarith
  calc Real.logb 2 (2 * ((n : ℝ) + 1))
      ≤ Real.logb 2 (4 * (n : ℝ)) := Real.logb_le_logb_of_le one_lt_two (by positivity) h4n
    _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) + Real.logb 2 n := by
        rw [Real.logb_mul (by norm_num) hnpos.ne']
        norm_num
    _ = Real.logb 2 n + 2 := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        ring

private theorem add_pow_le_pow_add_two {n k : ℕ} (hn : 2 ≤ n) :
    n + n ^ k ≤ n ^ (k + 2) := by
  calc n + n ^ k ≤ 2 * n ^ (k + 1) := by
        have h1 : n ≤ n ^ (k + 1) := by
          simpa using Nat.pow_le_pow_right (zero_lt_two.trans_le hn) (Nat.le_add_left 1 k)
        have h2 : n ^ k ≤ n ^ (k + 1) :=
          Nat.pow_le_pow_right (zero_lt_two.trans_le hn) (Nat.le_succ k)
        omega
    _ ≤ n * n ^ (k + 1) := Nat.mul_le_mul_right _ hn
    _ = n ^ (k + 2) := by ring

private theorem one_le_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log n := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at hhalf
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hhalf hpos.le).trans_eq (inv_mul_cancel₀ hpos.ne')
    linarith
  have hexp1 : Real.exp 1 ≤ 4 := by
    have he1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    rw [he1]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (hexp1.trans (by exact_mod_cast hn))

private theorem div_two_mul_le_natDiv {n r : ℕ} (hr : 0 < r) (h2r : 2 * r ≤ n) :
    (n : ℝ) / (2 * r) ≤ ((n / r : ℕ) : ℝ) := by
  have hmod := Nat.div_add_mod n r
  have hlt : n % r < r := Nat.mod_lt n hr
  have h1 : 1 ≤ n / r := Nat.div_pos (by omega) hr
  have hnat : n ≤ 2 * r * (n / r) := by nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
  exact_mod_cast (mul_comm (n / r) (2 * r) ▸ hnat)

private theorem two_pow_add_self_add_le {T : ℕ} {B x : ℝ} (hB : 0 ≤ B)
    (hx : x ≤ (2 : ℝ) ^ B) :
    (2 : ℝ) ^ T + T + x ≤ (2 : ℝ) ^ ((T : ℝ) + B + 2) := by
  have h1 : (2 : ℝ) ^ T ≤ (2 : ℝ) ^ ((T : ℝ) + B) := by
    rw [← Real.rpow_natCast (2 : ℝ) T]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_add_of_nonneg_right hB)
  have h2 : (T : ℝ) ≤ (2 : ℝ) ^ T := by exact_mod_cast Nat.lt_two_pow_self.le
  have h3 : x ≤ (2 : ℝ) ^ ((T : ℝ) + B) :=
    hx.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_add_of_nonneg_left (by positivity)))
  have h4 : (2 : ℝ) ^ ((T : ℝ) + B + 2) = 4 * (2 : ℝ) ^ ((T : ℝ) + B) := by
    rw [Real.rpow_add two_pos]
    norm_num
    ring
  linarith

private theorem one_le_hardCore_T_rpow {b e : ℝ} (hb : 0 < b) :
    1 ≤ 3 * (b ^ (-e) / 2) ^ 2 * (1 / 128) ^ 2 * ⌈(65536 : ℝ) * b ^ (2 * e)⌉₊ := by
  have hrp : (b ^ (-e)) ^ 2 * b ^ (2 * e) = 1 := by
    rw [← Real.rpow_natCast (b ^ (-e)) 2, ← Real.rpow_mul hb.le, ← Real.rpow_add hb,
      show -e * (2 : ℕ) + 2 * e = 0 by push_cast; ring, Real.rpow_zero]
  have hprod : 3 * (b ^ (-e) / 2) ^ 2 * (1 / 128) ^ 2 * ((65536 : ℝ) * b ^ (2 * e)) = 3 := by
    calc 3 * (b ^ (-e) / 2) ^ 2 * (1 / 128) ^ 2 * ((65536 : ℝ) * b ^ (2 * e))
        = 3 * ((b ^ (-e)) ^ 2 * b ^ (2 * e)) := by ring
      _ = 3 := by rw [hrp, mul_one]
  have hle := mul_le_mul_of_nonneg_left (Nat.le_ceil ((65536 : ℝ) * b ^ (2 * e)))
    (by positivity : 0 ≤ 3 * (b ^ (-e) / 2) ^ 2 * (1 / 128) ^ 2)
  linarith

private theorem pow_127_div_128_le_rpow_div_two {b e : ℝ} {r : ℕ} (hb : 0 < b)
    (hr : 128 * (e * Real.log b + Real.log 2) ≤ r) :
    (127 / 128 : ℝ) ^ r ≤ b ^ (-e) / 2 := by
  have h1 : (127 / 128 : ℝ) ^ r ≤ Real.exp (-(r : ℝ) / 128) := by
    have hstep : (127 / 128 : ℝ) ≤ Real.exp (-(1 / 128 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 128 : ℝ))]
    calc (127 / 128 : ℝ) ^ r
        ≤ (Real.exp (-(1 / 128 : ℝ))) ^ r := pow_le_pow_left₀ (by norm_num) hstep r
      _ = Real.exp ((r : ℝ) * (-(1 / 128 : ℝ))) := (Real.exp_natCast_mul r _).symm
      _ = Real.exp (-(r : ℝ) / 128) := by ring_nf
  have h3 : Real.exp (-(e * Real.log b + Real.log 2)) = b ^ (-e) / 2 := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos,
      show -(e * Real.log b) = Real.log b * (-e) by ring, ← Real.rpow_def_of_pos hb]
    ring
  exact h1.trans ((Real.exp_le_exp.mpr (by linarith)).trans_eq h3)

private theorem pow_194_tri_le_two_rpow (a b : ℕ) :
    (194 : ℝ) ^ (a * b / 2) ≤ (2 : ℝ) ^ (4 * (a : ℝ) * (b : ℝ)) := by
  have h1 : (194 : ℝ) ^ (a * b / 2) ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (a * b / 2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [← pow_mul] at h1
  have h1' : (194 : ℝ) ^ (a * b / 2) ≤ (2 : ℝ) ^ ((8 * (a * b / 2) : ℕ) : ℝ) := by
    rwa [Real.rpow_natCast]
  refine h1'.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have hnat : 8 * (a * b / 2) ≤ 4 * (a * b) := by omega
  have hcast : ((8 * (a * b / 2) : ℕ) : ℝ) ≤ ((4 * (a * b) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  have heq : ((4 * (a * b) : ℕ) : ℝ) = 4 * (a : ℝ) * (b : ℝ) := by
    push_cast
    ring
  linarith

private theorem two_mul_sq_add_131_le_two_rpow {s : ℝ} (hs : 10 ≤ s) :
    2 * s ^ 2 + 131 ≤ (2 : ℝ) ^ s := by
  have hfl : (10 : ℕ) ≤ ⌊s⌋₊ := Nat.le_floor hs
  have hle : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le (by positivity)
  have hlt : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
  have hnat : ∀ k : ℕ, 10 ≤ k → 2 * (k + 1) ^ 2 + 131 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep : 2 * (k + 2) ^ 2 + 131 ≤ 2 * (2 * (k + 1) ^ 2 + 131) := by nlinarith only
      calc 2 * (k + 2) ^ 2 + 131 ≤ 2 * (2 * (k + 1) ^ 2 + 131) := hstep
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']
  have hcast : 2 * ((⌊s⌋₊ : ℝ) + 1) ^ 2 + 131 ≤ (2 : ℝ) ^ (⌊s⌋₊ : ℕ) := by
    exact_mod_cast hnat ⌊s⌋₊ hfl
  have hpow_le : (2 : ℝ) ^ (⌊s⌋₊ : ℕ) ≤ (2 : ℝ) ^ s := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hle
  nlinarith

/-! ### Section 2: Purely top-down finite-`n` and constant-depth high-agreement bounds -/

/-- Finite-`n` purely top-down `127 / 128` agreement bound for parity against unbounded circuits. -/
theorem agreement_parity_lt_of_depthWith_le {n d : ℕ} (hn : 0 < n)
    {C : Circuit signature n 1} (hCd : C.depthWith andOrCost ≤ d + 1)
    {m : ℝ} (hm : 0 ≤ m) (hsize : (n : ℝ) + C.size ≤ (2 : ℝ) ^ m)
    (hbudget : 128 * (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + 3)) ^ d ≤ (n : ℝ)) :
    agreement {x | parity n x = true} {x | evalBit C x = true} < 127 / 128 := by
  obtain ⟨P, hP⟩ := exists_kwRoundProtocol_evalBit C ⟨0, hn⟩ hCd
  have hM : (Fintype.card (Wire n C.size) : ℝ) ≤ (2 : ℝ) ^ m := by simpa using hsize
  exact P.agreement_parity_lt_of_triangular hP hM hm hbudget

/-- Finite-`n` purely top-down agreement bound for strict majority against unbounded circuits. -/
theorem agreement_strictMajority_lt_of_depthWith_le {n d : ℕ} (hn : 0 < n)
    {C : Circuit signature n 1} (hCd : C.depthWith andOrCost ≤ d + 1)
    {m : ℝ} (hm : 0 ≤ m) (hsize : (n : ℝ) + C.size ≤ (2 : ℝ) ^ m)
    (hbudget : 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
      (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d ≤ (n : ℝ)) :
    agreement {x | strictMajority n x = true} {x | evalBit C x = true} <
      1 - 1 / (80 * ((n : ℝ) + 1)) := by
  obtain ⟨P, hP⟩ := exists_kwRoundProtocol_evalBit C ⟨0, hn⟩ hCd
  have hM : (Fintype.card (Wire n C.size) : ℝ) ≤ (2 : ℝ) ^ m := by simpa using hsize
  exact P.agreement_strictMajority_lt_of_triangular hP hM hm hbudget

/-- Finite-`n` purely top-down agreement bound for majority against unbounded circuits. -/
theorem agreement_majority_lt_of_depthWith_le {n d : ℕ} (hn : 0 < n)
    {C : Circuit signature n 1} (hCd : C.depthWith andOrCost ≤ d + 1)
    {m : ℝ} (hm : 0 ≤ m) (hsize : (n : ℝ) + C.size ≤ (2 : ℝ) ^ m)
    (hbudget : 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
      (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d ≤ (n : ℝ)) :
    agreement {x | majority n x = true} {x | evalBit C x = true} <
      1 - 1 / (80 * ((n : ℝ) + 1)) := by
  obtain ⟨P, hP⟩ := exists_kwRoundProtocol_evalBit C ⟨0, hn⟩ hCd
  have hM : (Fintype.card (Wire n C.size) : ℝ) ≤ (2 : ℝ) ^ m := by simpa using hsize
  exact P.agreement_majority_lt_of_triangular hP hM hm hbudget

/-- Helper: turning a power-law cost bound into a triangular budget bound. -/
private theorem triangular_budget_of_cost {n d : ℕ} (hd : 0 < d) {A m k : ℝ}
    (hA : 1 ≤ A) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hcost : m ≤ (n : ℝ) ^ ((d : ℝ)⁻¹) / (2 * A * 32768 * (194 : ℝ) ^ d))
    (hkcost : k ≤ (n : ℝ) ^ ((d : ℝ)⁻¹) / (2 * A * 32768 * (194 : ℝ) ^ d)) :
    A * (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + k)) ^ d ≤ (n : ℝ) := by
  let C : ℝ := 32768 * (194 : ℝ) ^ d
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hApos : 0 < A := by linarith
  have hsum : m + k ≤ (n : ℝ) ^ ((d : ℝ)⁻¹) / (A * C) := by
    calc m + k
        ≤ (n : ℝ) ^ ((d : ℝ)⁻¹) / (2 * A * C) + (n : ℝ) ^ ((d : ℝ)⁻¹) / (2 * A * C) := by
            have heq : 2 * A * 32768 * (194 : ℝ) ^ d = 2 * A * C := by dsimp [C]; ring
            rw [← heq]
            exact add_le_add hcost hkcost
      _ = (n : ℝ) ^ ((d : ℝ)⁻¹) / (A * C) := by ring
  have hstep : A * (C * (m + k)) ≤ (n : ℝ) ^ ((d : ℝ)⁻¹) := by
    have hmul := (le_div_iff₀' (mul_pos hApos hCpos)).mp hsum
    linarith
  have htri_le : d * (d - 1) / 2 ≤ d * d := by
    calc d * (d - 1) / 2 ≤ d * (d - 1) := Nat.div_le_self _ _
      _ ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
  have h194_le : (194 : ℝ) ^ (d * (d - 1) / 2) ≤ ((194 : ℝ) ^ d) ^ d := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) htri_le
  have hAd : A ≤ A ^ d := le_self_pow₀ hA hd.ne'
  calc A * (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + k)) ^ d
      ≤ A ^ d * ((194 : ℝ) ^ d) ^ d * (32768 * (m + k)) ^ d := by gcongr
    _ = (A * (C * (m + k))) ^ d := by
        dsimp only [C]
        rw [← mul_pow, ← mul_pow]
        congr 1; ring
    _ ≤ ((n : ℝ) ^ ((d : ℝ)⁻¹)) ^ d := by gcongr
    _ = (n : ℝ) := Real.rpow_inv_natCast_pow (by positivity) hd.ne'

/-- **Purely top-down re-proof (zero switching lemma) of `1 / (d - 1)` high-agreement hardness for
parity**: for every depth `d ≥ 2`, there is `ε > 0` (`2 ^ (-23) * 194 ^ (-(d - 1))`) such that for
all large `n`, every circuit of AND/OR depth at most `d` agreeing with `parity n` on at least
`127 / 128` of inputs has `n + C.size > 2 ^ (ε * n ^ (1 / (d - 1)))`.

Note: `Unbounded.ParityCorrelation.abs_expect_signVal_mul_parity_le_add_of_depthWith_le` already
implies a sharper constant (`ε ≈ 1 / 300`) in the same circuit model via the switching lemma. -/
theorem two_rpow_lt_add_size_of_near_parity {d : ℕ} (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ d →
      127 / 128 ≤ agreement {x | parity n x = true} {x | evalBit C x = true} →
      (2 : ℝ) ^ (ε * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) < n + C.size := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hd' : 0 < d' := by omega
  let ε : ℝ := 1 / (2 * 128 * 32768 * (194 : ℝ) ^ d')
  have hε : 0 < ε := by dsimp [ε]; positivity
  let N : ℕ := max 1 (⌈(3 / ε) ^ d'⌉₊)
  refine ⟨ε, hε, N, fun n hn C hCd hagree => ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_left hn)
  have hge : (3 / ε) ^ d' ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have h3le : (3 : ℝ) ≤ ε * (n : ℝ) ^ ((d' : ℝ)⁻¹) := by
    have hr := Real.rpow_le_rpow (by positivity) hge (by positivity : (0 : ℝ) ≤ (d' : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) hd'.ne'] at hr
    exact (div_le_iff₀ hε).mp hr |>.trans_eq (mul_comm _ _)
  by_contra hle
  push Not at hle
  have hm : 0 ≤ ε * (n : ℝ) ^ ((d' : ℝ)⁻¹) := by positivity
  have hbud : 128 * (194 : ℝ) ^ (d' * (d' - 1) / 2) *
      (32768 * (ε * (n : ℝ) ^ ((d' : ℝ)⁻¹) + 3)) ^ d' ≤ (n : ℝ) := by
    refine triangular_budget_of_cost hd' (by norm_num : (1 : ℝ) ≤ 128) hm (by norm_num) ?_ ?_
    · dsimp only [ε]; rw [one_div_mul_eq_div]
    · calc (3 : ℝ) ≤ ε * (n : ℝ) ^ ((d' : ℝ)⁻¹) := h3le
        _ = (n : ℝ) ^ ((d' : ℝ)⁻¹) / (2 * 128 * 32768 * (194 : ℝ) ^ d') := by
            dsimp only [ε]; rw [one_div_mul_eq_div]
  have hlt := agreement_parity_lt_of_depthWith_le hn1 hCd hm
    (by simpa only [Nat.succ_sub_one] using hle) hbud
  linarith

/-- Helper: `strictMajorityDeficitBound n + 1` is eventually below `c * n ^ r` for `r, c > 0`. -/
private theorem strictMajorityDeficitBound_add_one_eventually_le {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → strictMajorityDeficitBound n + 1 ≤ c * (n : ℝ) ^ r := by
  have hlog := isLittleO_log_rpow_atTop hr
  have hs := (Real.isLittleO_const_log_atTop (c := (131 : ℝ)).trans hlog).add
    (hlog.const_mul_left (Real.log 2)⁻¹)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually (hs.def hc))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hbound := hN n (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hbound
  have hlogb : Real.logb 2 (2 * ((n : ℝ) + 1)) ≤ 2 + (Real.log 2)⁻¹ * Real.log n := by
    have h := logb_two_mul_add_one_le (show 1 ≤ n by omega)
    have hlog2 : Real.logb 2 (n : ℝ) = (Real.log 2)⁻¹ * Real.log n := by
      rw [Real.logb, div_eq_mul_inv, mul_comm]
    linarith
  rw [strictMajorityDeficitBound]
  linarith

/-- Shared constant-depth `1 / (d - 1)` near-agreement lift for `strictMajority` and `majority`. -/
private theorem two_rpow_lt_add_size_of_near_majority_aux {f : ∀ n, BooleanFunction n}
    (hf : ∀ {n d : ℕ}, 0 < n → ∀ {C : Circuit signature n 1}, C.depthWith andOrCost ≤ d + 1 →
      ∀ {m : ℝ}, 0 ≤ m → (n : ℝ) + C.size ≤ (2 : ℝ) ^ m →
        72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
          (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d ≤ (n : ℝ) →
        agreement {x | f n x = true} {x | evalBit C x = true} < 1 - 1 / (80 * ((n : ℝ) + 1)))
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ d →
      1 - 1 / (80 * ((n : ℝ) + 1)) ≤ agreement {x | f n x = true} {x | evalBit C x = true} →
      (2 : ℝ) ^ (ε * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) < n + C.size := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hd' : 0 < d' := by omega
  let ε : ℝ := 1 / (2 * 72 * 32768 * (194 : ℝ) ^ d')
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN⟩ := strictMajorityDeficitBound_add_one_eventually_le
    (show (0 : ℝ) < (d' : ℝ)⁻¹ by positivity) hε
  refine ⟨ε, hε, max N 1, fun n hn C hCd hagree => ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn)
  by_contra hle
  push Not at hle
  have hm : 0 ≤ ε * (n : ℝ) ^ ((d' : ℝ)⁻¹) := by positivity
  have hbud : 72 * (194 : ℝ) ^ (d' * (d' - 1) / 2) *
      (32768 * (ε * (n : ℝ) ^ ((d' : ℝ)⁻¹) + (strictMajorityDeficitBound n + 1))) ^ d' ≤
      (n : ℝ) := by
    have hdef : 0 ≤ strictMajorityDeficitBound n + 1 := by
      have hlog : 0 ≤ Real.logb 2 (2 * ((n : ℝ) + 1)) :=
        Real.logb_nonneg one_lt_two
          (one_le_mul_of_one_le_of_one_le one_le_two (le_add_of_nonneg_left (Nat.cast_nonneg n)))
      rw [strictMajorityDeficitBound]
      linarith
    refine triangular_budget_of_cost hd' (by norm_num : (1 : ℝ) ≤ 72) hm hdef ?_ ?_
    · dsimp only [ε]; rw [one_div_mul_eq_div]
    · calc strictMajorityDeficitBound n + 1
          ≤ ε * (n : ℝ) ^ ((d' : ℝ)⁻¹) := hN n (le_of_max_le_left hn)
        _ = (n : ℝ) ^ ((d' : ℝ)⁻¹) / (2 * 72 * 32768 * (194 : ℝ) ^ d') := by
            dsimp only [ε]; rw [one_div_mul_eq_div]
  have hlt := hf hn1 hCd hm (by simpa only [Nat.succ_sub_one] using hle) hbud
  linarith

/-- **Purely top-down `1 / (d - 1)` error-tolerant lower bound for strict majority**: for every
depth `d ≥ 2`, there is `ε > 0` such that for all large `n`, any circuit of AND/OR depth at most
`d` agreeing with `strictMajority n` on at least `1 - 1 / (80 * (n + 1))` of inputs has
`n + C.size > 2 ^ (ε * n ^ (1 / (d - 1)))`. -/
theorem two_rpow_lt_add_size_of_near_strictMajority {d : ℕ} (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ d →
      1 - 1 / (80 * ((n : ℝ) + 1)) ≤
        agreement {x | strictMajority n x = true} {x | evalBit C x = true} →
      (2 : ℝ) ^ (ε * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) < n + C.size :=
  two_rpow_lt_add_size_of_near_majority_aux agreement_strictMajority_lt_of_depthWith_le hd

/-- **Purely top-down `1 / (d - 1)` error-tolerant lower bound for majority**: the bound of
`two_rpow_lt_add_size_of_near_strictMajority` holds for `majority n`. -/
theorem two_rpow_lt_add_size_of_near_majority {d : ℕ} (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ d →
      1 - 1 / (80 * ((n : ℝ) + 1)) ≤
        agreement {x | majority n x = true} {x | evalBit C x = true} →
      (2 : ℝ) ^ (ε * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) < n + C.size :=
  two_rpow_lt_add_size_of_near_majority_aux agreement_majority_lt_of_depthWith_le hd

/-! ### Section 3: Purely top-down correlation decay against parity (zero switching lemma) -/

/-- **Finite-`n` purely top-down correlation bound for unbounded circuits against parity**: lifts
`RoundProtocol.abs_agreement_parity_sub_half_le` directly to any depth-`d` circuit. -/
theorem abs_agreement_parity_sub_half_le_of_depthWith_le {n d r T : ℕ}
    (hn : 0 < n) (hr : 0 < r) {C : Circuit signature n 1} (hCd : C.depthWith andOrCost ≤ d)
    {mBits ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hT : 1 ≤ 3 * ε₀ ^ 2 * (1 / 128) ^ 2 * T)
    (hM : (2 : ℝ) ^ T + T + (n + C.size) ≤ (2 : ℝ) ^ mBits)
    (hbudget : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) ≤
      ((n / r : ℕ) : ℝ)) :
    |agreement {x | parity n x = true} {x | evalBit C x = true} - 1 / 2| ≤
      ε₀ + (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r := by
  have : Nonempty (Wire n C.size) := wire_nonempty hn
  obtain ⟨P, hP⟩ := exists_kwRoundProtocol_evalBit C ⟨0, hn⟩ hCd
  have hM' : (2 : ℝ) ^ T + T + (Fintype.card (Wire n C.size) : ℝ) ≤ (2 : ℝ) ^ mBits := by
    simpa [add_assoc] using hM
  exact P.abs_agreement_parity_sub_half_le hr hP hε₀ hT hM' hbudget

private theorem abs_agreement_parity_sub_half_le_two_mul {n d r T : ℕ}
    (hn : 0 < n) (hr : 0 < r) {C : Circuit signature n 1} (hCd : C.depthWith andOrCost ≤ d)
    {mBits ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hT : 1 ≤ 3 * ε₀ ^ 2 * (1 / 128) ^ 2 * T)
    (hM : (2 : ℝ) ^ T + T + (n + C.size) ≤ (2 : ℝ) ^ mBits)
    (hbudget : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) ≤
      ((n / r : ℕ) : ℝ))
    (hpow : (127 / 128 : ℝ) ^ r ≤ ε₀) :
    |agreement {x | parity n x = true} {x | evalBit C x = true} - 1 / 2| ≤ 2 * ε₀ := by
  have hmain := abs_agreement_parity_sub_half_le_of_depthWith_le hn hr hCd hε₀ hT hM hbudget
  have htail : (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r ≤ ε₀ := by
    calc (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r
        ≤ 1 * (127 / 128 : ℝ) ^ r := by gcongr; linarith
      _ = (127 / 128 : ℝ) ^ r := one_mul _
      _ ≤ ε₀ := hpow
  linarith

/-- **Purely top-down re-proof (zero switching lemma) of polynomially small parity correlation decay
for subexponential-size depth-`d` circuits**: for every depth `d` and every
`0 < β < 1 / (2 * (d + 1))`, for all sufficiently large `n`, every unbounded fan-in circuit of
AND/OR depth at most `d` with `n + C.size ≤ 2 ^ (n ^ β)` has
`|agreement {x | parity n x = true} {x | evalBit C x = true} - 1 / 2| ≤ n ^ (-β)`.

Note: `Unbounded.ParityCorrelation.abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le` already
implies exponentially smaller bias `≤ C.size / 2 ^ (n ^ (1 / d) / 17)` in the same circuit model
via the switching lemma. -/
theorem abs_agreement_parity_sub_half_le_rpow (d : ℕ) {β : ℝ} (hβ : 0 < β)
    (hβlt : 2 * ((d + 1 : ℕ) : ℝ) * β < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ d → (n : ℝ) + C.size ≤ (2 : ℝ) ^ ((n : ℝ) ^ β) →
      |agreement {x | parity n x = true} {x | evalBit C x = true} - 1 / 2| ≤
        (n : ℝ) ^ (-β) := by
  have hγ : 0 < 1 - 2 * ((d + 1 : ℕ) : ℝ) * β := by linarith
  have hβ1 : β < 1 := by
    have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
    nlinarith
  let K : ℝ := 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * 65550 : ℝ) ^ (d + 1)
  let c : ℝ := 1 / (1024 * K)
  have hKpos : 0 < K := by positivity
  have hc : 0 < c := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <| tendsto_natCast_atTop_atTop.eventually <|
    (isLittleO_log_rpow_atTop hγ).def hc
  refine ⟨max N₀ 16, fun n hn C hCd hsize => ?_⟩
  have hn16 : 16 ≤ n := le_of_max_le_right hn
  have hn1 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlog_ge1 : 1 ≤ Real.log n := one_le_log_of_four_le (by omega)
  let T : ℕ := ⌈(65536 : ℝ) * (n : ℝ) ^ (2 * β)⌉₊
  let r : ℕ := ⌈128 * (Real.log n + 1)⌉₊
  have hr_ge : 128 * (Real.log n + 1) ≤ r := Nat.le_ceil _
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => by
    have : (128 : ℝ) * (Real.log n + 1) ≤ 0 := by simpa [h] using hr_ge
    linarith
  have hr_le : (r : ℝ) ≤ 257 * Real.log n := by
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 128 * (Real.log n + 1) by positivity)]
  let mBits : ℝ := (T : ℝ) + (n : ℝ) ^ β + 2
  have hmBits_le : mBits + 3 ≤ 65550 * (n : ℝ) ^ (2 * β) := by
    have hT_lt : (T : ℝ) ≤ 65536 * (n : ℝ) ^ (2 * β) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * β) := Real.one_le_rpow (by linarith) (by positivity)
    have hpowβ : (n : ℝ) ^ β ≤ (n : ℝ) ^ (2 * β) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    dsimp only [mBits]
    linarith
  have hlog_bd : Real.log n ≤ c * (n : ℝ) ^ (1 - 2 * ((d + 1 : ℕ) : ℝ) * β) := by
    have h := hN₀ n (le_of_max_le_left hn)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg (by positivity)] at h
    exact h
  have hK_le : K * (n : ℝ) ^ (2 * ((d + 1 : ℕ) : ℝ) * β) * (2 * r) ≤ n := by
    have hsplit : (n : ℝ) ^ (2 * ((d + 1 : ℕ) : ℝ) * β) *
        (n : ℝ) ^ (1 - 2 * ((d + 1 : ℕ) : ℝ) * β) = n := by
      rw [← Real.rpow_add hnpos]
      norm_num
    have hkc : 514 * K * c ≤ 1 := by
      dsimp only [c]
      field_simp
      norm_num
    calc K * (n : ℝ) ^ (2 * ((d + 1 : ℕ) : ℝ) * β) * (2 * r)
        ≤ K * (n : ℝ) ^ (2 * ((d + 1 : ℕ) : ℝ) * β) * (514 * Real.log n) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ K * (n : ℝ) ^ (2 * ((d + 1 : ℕ) : ℝ) * β) *
            (514 * (c * (n : ℝ) ^ (1 - 2 * ((d + 1 : ℕ) : ℝ) * β))) := by gcongr
      _ = (514 * K * c) * ((n : ℝ) ^ (2 * ((d + 1 : ℕ) : ℝ) * β) *
            (n : ℝ) ^ (1 - 2 * ((d + 1 : ℕ) : ℝ) * β)) := by ring
      _ ≤ 1 * n := by rw [hsplit]; gcongr
      _ = n := one_mul _
  have h2r : 2 * r ≤ n := by
    have hK1 : (1 : ℝ) ≤ K := by
      dsimp only [K]
      nlinarith [one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (194 : ℝ) ^ ((d + 1) * d / 2))
        (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (32768 * 65550 : ℝ) ^ (d + 1))]
    have h1 : (1 : ℝ) ≤ K * (n : ℝ) ^ (2 * ((d + 1 : ℕ) : ℝ) * β) :=
      one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_rpow (by linarith) (by positivity))
    exact_mod_cast (show (2 * r : ℝ) ≤ n by nlinarith)
  have hbudget : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) ≤
      ((n / r : ℕ) : ℝ) := by
    have hpow_eq : ((n : ℝ) ^ (2 * β)) ^ (d + 1) = (n : ℝ) ^ (2 * ((d + 1 : ℕ) : ℝ) * β) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (2 * β)) (d + 1), ← Real.rpow_mul hnpos.le]
      congr 1
      ring
    have hlhs : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) ≤
        K * (n : ℝ) ^ (2 * ((d + 1 : ℕ) : ℝ) * β) :=
      calc 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1)
          ≤ 128 * (194 : ℝ) ^ ((d + 1) * d / 2) *
              (32768 * (65550 * (n : ℝ) ^ (2 * β))) ^ (d + 1) := by gcongr
        _ = K * ((n : ℝ) ^ (2 * β)) ^ (d + 1) := by
            dsimp only [K]
            rw [show (32768 : ℝ) * (65550 * (n : ℝ) ^ (2 * β)) =
              (32768 * 65550) * (n : ℝ) ^ (2 * β) by ring, mul_pow]
            ring
        _ = K * (n : ℝ) ^ (2 * ((d + 1 : ℕ) : ℝ) * β) := by rw [hpow_eq]
    exact hlhs.trans (((le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mpr hK_le).trans
      (div_two_mul_le_natDiv hr_pos h2r))
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp two_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hpow_le := pow_127_div_128_le_rpow_div_two (b := (n : ℝ)) (e := β) (r := r) hnpos
    (by nlinarith [hr_ge, hβ1, hlog_ge1, hlog2])
  have hres := abs_agreement_parity_sub_half_le_two_mul hn1 hr_pos hCd (by positivity)
    (one_le_hardCore_T_rpow hnpos) (two_pow_add_self_add_le (by positivity) hsize) hbudget hpow_le
  linarith

/-- **Purely top-down re-proof (zero switching lemma) of polynomial-size `AC⁰` parity correlation
decay**: for every depth `d` and polynomial degree `k`, for all sufficiently large `n`, every
unbounded fan-in circuit of AND/OR depth at most `d` and size at most `n ^ k` has
`|agreement {x | parity n x = true} {x | evalBit C x = true} - 1 / 2| ≤
  n ^ (-1 / (3 * (d + 1)))`.

Note: `Unbounded.ParityCorrelation.eventually_abs_expect_signVal_mul_parity_le_of_polySize` already
implies exponentially smaller correlation `≤ 2 ^ (-n ^ (1 / d) / 34)` in the same circuit model via
the switching lemma. -/
theorem abs_agreement_parity_sub_half_le_of_size_le_pow (d k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ d → C.size ≤ n ^ k →
      |agreement {x | parity n x = true} {x | evalBit C x = true} - 1 / 2| ≤
        (n : ℝ) ^ (-(1 / (3 * ((d + 1 : ℕ) : ℝ)))) := by
  let β : ℝ := 1 / (3 * ((d + 1 : ℕ) : ℝ))
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβlt : 2 * ((d + 1 : ℕ) : ℝ) * β < 1 := by
    dsimp only [β]
    have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    field_simp
    norm_num
  obtain ⟨N₁, hN₁⟩ := abs_agreement_parity_sub_half_le_rpow d hβ hβlt
  have hD : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp <| tendsto_natCast_atTop_atTop.eventually <|
    (isLittleO_log_rpow_atTop hβ).def (div_pos (Real.log_pos one_lt_two) hD)
  refine ⟨max (max N₁ N₂) 2, fun n hn C hCd hCsize => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hlog : ((k + 2 : ℕ) : ℝ) * Real.log n ≤ Real.log 2 * (n : ℝ) ^ β := by
    have h := (le_abs_self _).trans (hN₂ n (le_of_max_le_right (le_of_max_le_left hn)))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnpos.le _), div_mul_eq_mul_div,
      le_div_iff₀ hD] at h
    linarith
  have hsize : (n : ℝ) + C.size ≤ (2 : ℝ) ^ ((n : ℝ) ^ β) := by
    calc (n : ℝ) + C.size ≤ (n : ℝ) + n ^ k := by gcongr; exact_mod_cast hCsize
      _ ≤ ((n ^ (k + 2) : ℕ) : ℝ) := mod_cast add_pow_le_pow_add_two hn2
      _ = Real.exp (((k + 2 : ℕ) : ℝ) * Real.log n) := by
          rw [Real.exp_natCast_mul, Real.exp_log hnpos]
          norm_cast
      _ ≤ Real.exp (Real.log 2 * (n : ℝ) ^ β) := Real.exp_le_exp.2 hlog
      _ = (2 : ℝ) ^ ((n : ℝ) ^ β) := (Real.rpow_def_of_pos two_pos _).symm
  exact hN₁ n (le_of_max_le_left (le_of_max_le_left hn)) C hCd hsize

/-! ### Section 4: Purely top-down super-constant depth lower bounds (`d(n) = Θ(√(log n))`) -/

/-- The purely top-down super-constant depth schedule `⌊√(log₂ n) / 4⌋₊`. -/
@[expose] noncomputable def topDownDepthSchedule (n : ℕ) : ℕ :=
  ⌊Real.sqrt (Real.logb 2 n) / 4⌋₊

/-- The purely top-down super-constant correlation depth schedule `⌊√(log₂ n) / 8⌋₊`. -/
@[expose] noncomputable def topDownCorrDepthSchedule (n : ℕ) : ℕ :=
  ⌊Real.sqrt (Real.logb 2 n) / 8⌋₊

private theorem tendsto_floor_sqrt_logb_div_atTop {c : ℕ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ⌊Real.sqrt (Real.logb 2 n) / (c : ℝ)⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ (c ^ 2 * (b + 1) ^ 2), fun n hn => ?_⟩
  have hlog : ((c ^ 2 * (b + 1) ^ 2 : ℕ) : ℝ) ≤ Real.logb 2 n := logb_ge_of_two_pow_le hn
  have hsq : ((c : ℝ) * ((b + 1 : ℕ) : ℝ)) ^ 2 ≤ Real.logb 2 n := by
    have heq : ((c ^ 2 * (b + 1) ^ 2 : ℕ) : ℝ) = ((c : ℝ) * ((b + 1 : ℕ) : ℝ)) ^ 2 := by
      push_cast
      ring
    linarith
  have hsqrt : (c : ℝ) * ((b + 1 : ℕ) : ℝ) ≤ Real.sqrt (Real.logb 2 n) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (c : ℝ) * ((b + 1 : ℕ) : ℝ))]
    exact Real.sqrt_le_sqrt hsq
  have hdiv : (b : ℝ) ≤ Real.sqrt (Real.logb 2 n) / (c : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hc_pos : (0 : ℝ) < c := by positivity
    nlinarith [show (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) by cast_linarith]
  exact Nat.le_floor hdiv

/-- `topDownDepthSchedule n` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_topDownDepthSchedule_atTop :
    Tendsto topDownDepthSchedule atTop atTop := by
  unfold topDownDepthSchedule
  simpa only [Nat.cast_ofNat] using tendsto_floor_sqrt_logb_div_atTop (c := 4) (by decide)

/-- `topDownCorrDepthSchedule n` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_topDownCorrDepthSchedule_atTop :
    Tendsto topDownCorrDepthSchedule atTop atTop := by
  unfold topDownCorrDepthSchedule
  simpa only [Nat.cast_ofNat] using tendsto_floor_sqrt_logb_div_atTop (c := 8) (by decide)

/-- Key finite-`n` triangular budget lemma at super-constant depth `d = topDownDepthSchedule n`:
for every `n ≥ 2 ^ 100` and every `M ≤ 2 ^ √(log₂ n)`,
`128 * 194 ^ (d * (d - 1) / 2) * (32768 * M) ^ d ≤ n`. -/
private theorem triangular_budget_superConstDepth {n : ℕ} (hn : 2 ^ 100 ≤ n) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : M ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n)) :
    128 * (194 : ℝ) ^ (topDownDepthSchedule n * (topDownDepthSchedule n - 1) / 2) *
      (32768 * M) ^ topDownDepthSchedule n ≤ (n : ℝ) := by
  set L := Real.logb 2 n
  set s := Real.sqrt L
  set d := topDownDepthSchedule n
  have hnpos : (0 : ℝ) < n := by
    have h1 : 1 ≤ 2 ^ 100 := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast (show 0 < n by omega)
  have hL100 : (100 : ℝ) ≤ L := by simpa using logb_ge_of_two_pow_le hn
  have hs10 : (10 : ℝ) ≤ s := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : s ^ 2 = L := Real.sq_sqrt (by linarith)
  have hd_le : (d : ℝ) ≤ s / 4 := Nat.floor_le (by positivity)
  have h194 : (194 : ℝ) ^ (d * (d - 1) / 2) ≤ (2 : ℝ) ^ (L / 4) := by
    refine (pow_194_tri_le_two_rpow d (d - 1)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have hsub : ((d - 1 : ℕ) : ℝ) ≤ d := Nat.cast_le.mpr (Nat.sub_le d 1)
    nlinarith [hs2]
  have h32768 : (32768 : ℝ) ^ d ≤ (2 : ℝ) ^ (15 * s / 4) := by
    rw [show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    cast_linarith
  have hMd : M ^ d ≤ (2 : ℝ) ^ (L / 4) := by
    calc M ^ d ≤ ((2 : ℝ) ^ s) ^ d := pow_le_pow_left₀ hM0 hM d
      _ = (2 : ℝ) ^ (s * (d : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ s) d, ← Real.rpow_mul zero_le_two]
      _ ≤ (2 : ℝ) ^ (L / 4) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hs2])
  have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) := by norm_num
  have hexp : 7 + L / 4 + 15 * s / 4 + L / 4 ≤ L := by nlinarith [hs2, hs10]
  calc 128 * (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * M) ^ d
      = 128 * (194 : ℝ) ^ (d * (d - 1) / 2) * ((32768 : ℝ) ^ d * M ^ d) := by rw [mul_pow]
    _ ≤ (2 : ℝ) ^ (7 : ℝ) * (2 : ℝ) ^ (L / 4) * ((2 : ℝ) ^ (15 * s / 4) * (2 : ℝ) ^ (L / 4)) := by
        rw [h128]
        gcongr
    _ = (2 : ℝ) ^ (7 + L / 4 + 15 * s / 4 + L / 4) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring
    _ ≤ (2 : ℝ) ^ L := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    _ = (n : ℝ) := Real.rpow_logb two_pos (by norm_num) hnpos

/-- **Purely top-down re-proof (zero switching lemma) of an explicit finite-`n` super-constant depth
lower bound for near-parity**: for all `n ≥ 2 ^ 100`, every circuit of AND/OR depth at most
`topDownDepthSchedule n + 1` agreeing with `parity n` on at least `127 / 128` of inputs has
`n + C.size > 2 ^ (2 ^ √(log₂ n) - 3)`.

Note: `Unbounded.ParityCorrelation.abs_dens_agree_parity_sub_half_le_of_depthWith_le` already
implies a sharper bound (`C.size ≥ (63 / 64) * 2 ^ ⌈2 ^ √(log₂ n)⌉` for all `n ≥ 2 ^ 100`, and up
to `s = 2 ^ 29` at `n = 2 ^ 100`) in the same circuit model via the switching lemma. -/
theorem two_rpow_lt_add_size_of_near_parity_superConstDepth {n : ℕ} (hn : 2 ^ 100 ≤ n)
    {C : Circuit signature n 1} (hCd : C.depthWith andOrCost ≤ topDownDepthSchedule n + 1)
    (hagree : 127 / 128 ≤ agreement {x | parity n x = true} {x | evalBit C x = true}) :
    (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - 3) < n + C.size := by
  have hn1 : 0 < n := lt_of_lt_of_le (Nat.one_le_pow _ _ (by decide)) hn
  have hL : (100 : ℝ) ≤ Real.logb 2 n := by simpa using logb_ge_of_two_pow_le hn
  have hs10 : (10 : ℝ) ≤ Real.sqrt (Real.logb 2 n) := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hm0 : 0 ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - 3 := by
    have h2 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    norm_num at h2
    linarith
  by_contra hle
  push Not at hle
  have hbud := triangular_budget_superConstDepth hn
    (M := ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - 3) + 3) (by linarith) (by linarith)
  have hlt := agreement_parity_lt_of_depthWith_le hn1 hCd hm0 hle hbud
  linarith

/-- **Explicit finite-`n` super-constant depth lower bound for near-majority**: for all
`n ≥ 2 ^ 100`, every circuit of AND/OR depth at most `topDownDepthSchedule n + 1` agreeing with
`majority n` on at least `1 - 1 / (80 * (n + 1))` of inputs has
`n + C.size > 2 ^ (2 ^ √(log₂ n) - strictMajorityDeficitBound n - 1)`. -/
theorem two_rpow_lt_add_size_of_near_majority_superConstDepth {n : ℕ} (hn : 2 ^ 100 ≤ n)
    {C : Circuit signature n 1} (hCd : C.depthWith andOrCost ≤ topDownDepthSchedule n + 1)
    (hagree : 1 - 1 / (80 * ((n : ℝ) + 1)) ≤
      agreement {x | majority n x = true} {x | evalBit C x = true}) :
    (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - (strictMajorityDeficitBound n + 1)) <
      n + C.size := by
  have hn1 : 0 < n := lt_of_lt_of_le (Nat.one_le_pow _ _ (by decide)) hn
  have hL100 : (100 : ℝ) ≤ Real.logb 2 n := by simpa using logb_ge_of_two_pow_le hn
  have hs10 : (10 : ℝ) ≤ Real.sqrt (Real.logb 2 n) := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdef_le : strictMajorityDeficitBound n + 1 ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) := by
    have hlog_bd := logb_two_mul_add_one_le hn1
    have hs2 : Real.sqrt (Real.logb 2 n) ^ 2 = Real.logb 2 n := Real.sq_sqrt (by linarith)
    have h2s := two_mul_sq_add_131_le_two_rpow hs10
    rw [strictMajorityDeficitBound]
    nlinarith
  have hm0 : 0 ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - (strictMajorityDeficitBound n + 1) := by
    linarith
  by_contra hle
  push Not at hle
  have hMnn : 0 ≤ ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - (strictMajorityDeficitBound n + 1)) +
      (strictMajorityDeficitBound n + 1) := by
    rw [sub_add_cancel]
    positivity
  have hbud128 := triangular_budget_superConstDepth hn
    (M := ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - (strictMajorityDeficitBound n + 1)) +
      (strictMajorityDeficitBound n + 1)) hMnn (by rw [sub_add_cancel])
  have hbud72 : 72 * (194 : ℝ) ^ (topDownDepthSchedule n * (topDownDepthSchedule n - 1) / 2) *
      (32768 * (((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - (strictMajorityDeficitBound n + 1)) +
        (strictMajorityDeficitBound n + 1))) ^ topDownDepthSchedule n ≤ (n : ℝ) := by
    have hpow_nn : 0 ≤ (32768 * (((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) -
        (strictMajorityDeficitBound n + 1)) + (strictMajorityDeficitBound n + 1))) ^
        topDownDepthSchedule n := pow_nonneg (mul_nonneg (by norm_num) hMnn) _
    calc 72 * (194 : ℝ) ^ (topDownDepthSchedule n * (topDownDepthSchedule n - 1) / 2) *
          (32768 * (((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - (strictMajorityDeficitBound n + 1)) +
            (strictMajorityDeficitBound n + 1))) ^ topDownDepthSchedule n
        ≤ 128 * (194 : ℝ) ^ (topDownDepthSchedule n * (topDownDepthSchedule n - 1) / 2) *
          (32768 * (((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - (strictMajorityDeficitBound n + 1)) +
            (strictMajorityDeficitBound n + 1))) ^ topDownDepthSchedule n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hpow_nn
      _ ≤ (n : ℝ) := hbud128
  have hlt := agreement_majority_lt_of_depthWith_le hn1 hCd hm0 hle hbud72
  linarith

/-- Helper: `2 ^ √(log₂ n)` eventually dominates every polynomial `(log₂ n) ^ k + C`. -/
private theorem eventually_logb_pow_add_le_two_rpow_sqrt_logb (k : ℕ) (C : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Real.logb 2 n) ^ k + C ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let m : ℕ := 2 * k + 1
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  let α : ℝ := 1 / (m : ℝ)
  have hα : 0 < α := by dsimp [α]; positivity
  have hlog := (isLittleO_log_rpow_atTop hα).def
    (show (0 : ℝ) < Real.log 2 / 2 by positivity)
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp hlog
  let B : ℝ := max (max B₁ (2 * max C 1)) 2
  have hBpos : 0 < B := lt_of_lt_of_le two_pos (le_max_right _ _)
  let E : ℕ := ⌈(Real.logb 2 B) ^ 2⌉₊ + 1
  refine ⟨2 ^ E, fun n hn => ?_⟩
  have hlog_ge : (E : ℝ) ≤ Real.logb 2 n := logb_ge_of_two_pow_le hn
  have hL0 : 0 ≤ Real.logb 2 n := le_trans (Nat.cast_nonneg E) hlog_ge
  set s := Real.sqrt (Real.logb 2 n)
  have hlogB0 : 0 ≤ Real.logb 2 B :=
    Real.logb_nonneg one_lt_two (le_trans one_le_two (le_max_right _ _))
  have hs_ge : Real.logb 2 B ≤ s := by
    rw [← Real.sqrt_sq hlogB0]
    refine Real.sqrt_le_sqrt ((Nat.le_ceil _).trans ?_)
    have hE : (⌈(Real.logb 2 B) ^ 2⌉₊ : ℝ) ≤ (E : ℝ) := by
      dsimp only [E]
      cast_linarith
    exact hE.trans hlog_ge
  set x : ℝ := (2 : ℝ) ^ s
  have hx_ge_B : B ≤ x := by
    have hB_eq : (2 : ℝ) ^ Real.logb 2 B = B := Real.rpow_logb two_pos (by norm_num) hBpos
    rw [← hB_eq]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hs_ge
  have hx1 : 1 ≤ x := le_trans (by norm_num : (1 : ℝ) ≤ 2) ((le_max_right _ _).trans hx_ge_B)
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlogx : Real.log x = Real.log 2 * s := by
    dsimp only [x]
    rw [Real.log_rpow two_pos, mul_comm]
  have h1 := hB₁ x ((le_max_left _ _).trans ((le_max_left _ _).trans hx_ge_B))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
    abs_of_nonneg (Real.rpow_nonneg hxpos.le _), hlogx] at h1
  have hs_le : s ≤ (1 / 2) * x ^ α := by
    have hmul : Real.log 2 * s ≤ Real.log 2 * ((1 / 2) * x ^ α) := by linarith
    exact le_of_mul_le_mul_left hmul hlog2pos
  have hpow_le : (Real.logb 2 n) ^ k ≤ (1 / 2) * x := by
    have hs2 : s ^ 2 = Real.logb 2 n := Real.sq_sqrt hL0
    have hpow2k : s ^ (2 * k) ≤ ((1 / 2) * x ^ α) ^ (2 * k) :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_le (2 * k)
    have hhalf_le : ((1 / 2 : ℝ) ^ (2 * k)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hxpow : (x ^ α) ^ (2 * k) ≤ x := by
      rw [← Real.rpow_natCast (x ^ α) (2 * k), ← Real.rpow_mul hxpos.le]
      calc x ^ (α * (2 * k : ℕ))
          ≤ x ^ (1 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
            dsimp only [α, m]
            rw [one_div_mul_eq_div, div_le_one (by positivity)]
            cast_linarith
        _ = x := Real.rpow_one x
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero]
      have hx2 : 2 ≤ x := (le_max_right _ _).trans hx_ge_B
      linarith
    · have hhalf2 : ((1 / 2 : ℝ) ^ (2 * k)) ≤ 1 / 2 := by
        have hk1 : 1 ≤ 2 * k := by omega
        calc (1 / 2 : ℝ) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
          _ = 1 / 2 := pow_one _
      calc (Real.logb 2 n) ^ k = (s ^ 2) ^ k := by rw [hs2]
        _ = s ^ (2 * k) := (pow_mul s 2 k).symm
        _ ≤ ((1 / 2) * x ^ α) ^ (2 * k) := hpow2k
        _ = (1 / 2 : ℝ) ^ (2 * k) * (x ^ α) ^ (2 * k) := mul_pow _ _ _
        _ ≤ (1 / 2) * x := mul_le_mul hhalf2 hxpow (by positivity) (by norm_num)
  have hC_le : C ≤ (1 / 2) * x := by
    have h2C : 2 * max C 1 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx_ge_B
    linarith [le_max_left C 1]
  linarith

/-- **Purely top-down re-proof (zero switching lemma) of super-quasipolynomial near-parity hardness
at super-constant depth `topDownDepthSchedule n + 1`**: for every `k : ℕ`, for all large `n`, every
circuit of AND/OR depth at most `topDownDepthSchedule n + 1` agreeing with `parity n` on at least
`127 / 128` of inputs satisfies `2 ^ ((log₂ n) ^ k) < n + C.size`.

Note: implied with a sharper exponent by
`Unbounded.ParityCorrelation.abs_dens_agree_parity_sub_half_le_of_depthWith_le` via the switching
lemma. -/
theorem two_rpow_logb_pow_lt_add_size_of_near_parity_superConstDepth (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ topDownDepthSchedule n + 1 →
      127 / 128 ≤ agreement {x | parity n x = true} {x | evalBit C x = true} →
      (2 : ℝ) ^ ((Real.logb 2 n) ^ k) < n + C.size := by
  obtain ⟨N₀, hN₀⟩ := eventually_logb_pow_add_le_two_rpow_sqrt_logb k 3
  refine ⟨max N₀ (2 ^ 100), fun n hn C hCd hagree => ?_⟩
  have h1 := two_rpow_lt_add_size_of_near_parity_superConstDepth (le_of_max_le_right hn) hCd hagree
  have h2 := hN₀ n (le_of_max_le_left hn)
  have h3 : (2 : ℝ) ^ ((Real.logb 2 n) ^ k) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - 3) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  exact lt_of_le_of_lt h3 h1

/-- **Purely top-down re-proof (zero switching lemma) of superpolynomial near-parity hardness at
super-constant depth `topDownDepthSchedule n + 1`**: for every `k : ℕ`, for all large `n`, every
circuit of AND/OR depth at most `topDownDepthSchedule n + 1` agreeing with `parity n` on
`≥ 127 / 128` of inputs has strictly more than `n ^ k` gates.

Note: implied with a sharper exponent by
`Unbounded.ParityCorrelation.abs_dens_agree_parity_sub_half_le_of_depthWith_le` via the switching
lemma. -/
theorem pow_lt_size_of_near_parity_superConstDepth (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ topDownDepthSchedule n + 1 →
      127 / 128 ≤ agreement {x | parity n x = true} {x | evalBit C x = true} →
      n ^ k < C.size := by
  obtain ⟨N₀, hN₀⟩ := two_rpow_logb_pow_lt_add_size_of_near_parity_superConstDepth 2
  refine ⟨max N₀ (2 ^ (k + 2)), fun n hn C hCd hagree => ?_⟩
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ (0 + 2))
    (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (le_of_max_le_right hn))
  have hnpos : (0 : ℝ) < n := by positivity
  have hlog_ge : ((k + 2 : ℕ) : ℝ) ≤ Real.logb 2 n :=
    logb_ge_of_two_pow_le (le_of_max_le_right hn)
  have hbound : (n : ℝ) + n ^ k ≤ (2 : ℝ) ^ ((Real.logb 2 n) ^ 2) := by
    calc (n : ℝ) + n ^ k ≤ ((n ^ (k + 2) : ℕ) : ℝ) := mod_cast add_pow_le_pow_add_two hn2
      _ = ((2 : ℝ) ^ Real.logb 2 n) ^ (k + 2) := by
          rw [Real.rpow_logb two_pos (by norm_num) hnpos]
          norm_cast
      _ = (2 : ℝ) ^ (Real.logb 2 n * ((k + 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ Real.logb 2 n) (k + 2), ← Real.rpow_mul zero_le_two]
      _ ≤ (2 : ℝ) ^ ((Real.logb 2 n) ^ 2) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left hlog_ge (by linarith)
  have hlt := hN₀ n (le_of_max_le_left hn) C hCd hagree
  exact_mod_cast show (n : ℝ) ^ k < C.size by linarith

/-- **Superpolynomial lower bound for near-majority at super-constant depth
`topDownDepthSchedule n + 1`**: for every `k : ℕ`, for all large `n`, every circuit of AND/OR
depth at most `topDownDepthSchedule n + 1` agreeing with `majority n` on at least
`1 - 1 / (80 * (n + 1))` of inputs has strictly more than `n ^ k` gates. -/
theorem pow_lt_size_of_near_majority_superConstDepth (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ topDownDepthSchedule n + 1 →
      1 - 1 / (80 * ((n : ℝ) + 1)) ≤
        agreement {x | majority n x = true} {x | evalBit C x = true} →
      n ^ k < C.size := by
  obtain ⟨N₀, hN₀⟩ := eventually_logb_pow_add_le_two_rpow_sqrt_logb 2 132
  refine ⟨max (max N₀ (2 ^ 100)) (2 ^ (k + 3)), fun n hn C hCd hagree => ?_⟩
  have hn100 : 2 ^ 100 ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 100) hn100
  have hnpos : (0 : ℝ) < n := by positivity
  have hlog_ge : ((k + 3 : ℕ) : ℝ) ≤ Real.logb 2 n :=
    logb_ge_of_two_pow_le (le_of_max_le_right hn)
  have hdef_le : strictMajorityDeficitBound n + 1 ≤ Real.logb 2 n + 131 := by
    have hlog_bd := logb_two_mul_add_one_le (by omega : 1 ≤ n)
    rw [strictMajorityDeficitBound]
    linarith
  have hexp_le : Real.logb 2 n * ((k + 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - (strictMajorityDeficitBound n + 1) := by
    have hq := hN₀ n (le_of_max_le_left (le_of_max_le_left hn))
    have hL2 : Real.logb 2 n * ((k + 2 : ℕ) : ℝ) + Real.logb 2 n ≤ (Real.logb 2 n) ^ 2 := by
      rw [sq]
      have h1 : Real.logb 2 n * (((k + 2 : ℕ) : ℝ) + 1) ≤ Real.logb 2 n * Real.logb 2 n :=
        mul_le_mul_of_nonneg_left (by cast_linarith) (by linarith)
      linarith
    linarith
  have hbound : (n : ℝ) + n ^ k ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) - (strictMajorityDeficitBound n + 1)) := by
    calc (n : ℝ) + n ^ k ≤ ((n ^ (k + 2) : ℕ) : ℝ) := mod_cast add_pow_le_pow_add_two hn2
      _ = ((2 : ℝ) ^ Real.logb 2 n) ^ (k + 2) := by
          rw [Real.rpow_logb two_pos (by norm_num) hnpos]
          norm_cast
      _ = (2 : ℝ) ^ (Real.logb 2 n * ((k + 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ Real.logb 2 n) (k + 2), ← Real.rpow_mul zero_le_two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
  have hlt := two_rpow_lt_add_size_of_near_majority_superConstDepth hn100 hCd hagree
  exact_mod_cast show (n : ℝ) ^ k < C.size by linarith

/-- **Purely top-down re-proof (zero switching lemma) of super-constant depth parity correlation
decay**: at the diverging depth schedule `topDownCorrDepthSchedule n = ⌊√(log₂ n) / 8⌋₊`, for every
quasipolynomial exponent `k`, for all sufficiently large `n`, every circuit of AND/OR depth at most
`topDownCorrDepthSchedule n` with `n + C.size ≤ 2 ^ ((log₂ n) ^ k)` has
`|agreement {x | parity n x = true} {x | evalBit C x = true} - 1 / 2| ≤ 2 ^ (-√(log₂ n) / 4)`.

Note: `Unbounded.ParityCorrelation.abs_dens_agree_parity_sub_half_le_of_depthWith_le` already
implies exponentially smaller bias (`≤ C.size / 2 ^ (s + 1)`) at this depth via the switching
lemma. -/
theorem abs_agreement_parity_sub_half_le_superConstDepth (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ topDownCorrDepthSchedule n →
      (n : ℝ) + C.size ≤ (2 : ℝ) ^ ((Real.logb 2 n) ^ k) →
      |agreement {x | parity n x = true} {x | evalBit C x = true} - 1 / 2| ≤
        (2 : ℝ) ^ (-Real.sqrt (Real.logb 2 n) / 4) := by
  obtain ⟨N₁, hN₁⟩ := eventually_logb_pow_add_le_two_rpow_sqrt_logb k 0
  refine ⟨max N₁ (2 ^ 1600), fun n hn C hCd hsize => ?_⟩
  have hn1600 : 2 ^ 1600 ≤ n := le_of_max_le_right hn
  have hn1 : 0 < n := lt_of_lt_of_le (Nat.one_le_pow _ _ (by decide)) hn1600
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set L := Real.logb 2 n
  set s := Real.sqrt L
  set d := topDownCorrDepthSchedule n
  have hL1600 : (1600 : ℝ) ≤ L := by simpa using logb_ge_of_two_pow_le hn1600
  have hs40 : (40 : ℝ) ≤ s := by
    rw [show (40 : ℝ) = Real.sqrt (40 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : s ^ 2 = L := Real.sq_sqrt (by linarith)
  have hd_le : (d : ℝ) ≤ s / 8 := Nat.floor_le (by positivity)
  let T : ℕ := ⌈(65536 : ℝ) * (2 : ℝ) ^ (2 * (s / 4))⌉₊
  have hT_eq : (2 : ℝ) ^ (2 * (s / 4)) = (2 : ℝ) ^ (s / 2) := by
    congr 1
    ring
  let r : ℕ := ⌈32 * s + 128⌉₊
  have hr_ge : 32 * s + 128 ≤ r := Nat.le_ceil _
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => by
    have : (32 : ℝ) * s + 128 ≤ 0 := by simpa [h] using hr_ge
    linarith
  have hr_le : (r : ℝ) ≤ 36 * s := by
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 * s + 128 by positivity)]
  let mBits : ℝ := (T : ℝ) + L ^ k + 2
  have hmBits_le : mBits + 3 ≤ (2 : ℝ) ^ (s + 17) := by
    have hT_lt : (T : ℝ) ≤ 65536 * (2 : ℝ) ^ (s / 2) + 1 := by
      dsimp only [T]
      rw [← hT_eq]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hLk : L ^ k ≤ (2 : ℝ) ^ s := by linarith [hN₁ n (le_of_max_le_left hn)]
    have h2s2 : (2 : ℝ) ^ (s / 2) ≤ (2 : ℝ) ^ s :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ s := Real.one_le_rpow one_le_two (by linarith)
    have h217 : (2 : ℝ) ^ (s + 17) = 131072 * (2 : ℝ) ^ s := by
      rw [Real.rpow_add two_pos]
      norm_num
      ring
    dsimp only [mBits]
    linarith
  have h2r_le : (2 * r : ℝ) ≤ (2 : ℝ) ^ s := by
    nlinarith [two_mul_sq_add_131_le_two_rpow (by linarith : (10 : ℝ) ≤ s)]
  have h2r : 2 * r ≤ n := by
    have h2s_le : (2 : ℝ) ^ s ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)).trans_eq
        (Real.rpow_logb two_pos (by norm_num) hnpos)
    exact_mod_cast h2r_le.trans h2s_le
  have hbudget : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) ≤
      ((n / r : ℕ) : ℝ) := by
    have h194 : (194 : ℝ) ^ ((d + 1) * d / 2) ≤ (2 : ℝ) ^ (4 * ((d : ℝ) + 1) * (d : ℝ)) := by
      simpa using pow_194_tri_le_two_rpow (d + 1) d
    have h32m : (32768 * (mBits + 3)) ^ (d + 1) ≤ (2 : ℝ) ^ ((s + 32) * ((d : ℝ) + 1)) := by
      have hbase : 32768 * (mBits + 3) ≤ (2 : ℝ) ^ (s + 32) := by
        calc 32768 * (mBits + 3) ≤ 32768 * (2 : ℝ) ^ (s + 17) := by gcongr
          _ = (2 : ℝ) ^ (15 : ℝ) * (2 : ℝ) ^ (s + 17) := by norm_num
          _ = (2 : ℝ) ^ (s + 32) := by
              rw [← Real.rpow_add two_pos]
              congr 1
              ring
      calc (32768 * (mBits + 3)) ^ (d + 1)
          ≤ ((2 : ℝ) ^ (s + 32)) ^ (d + 1) := pow_le_pow_left₀ (by positivity) hbase _
        _ = (2 : ℝ) ^ ((s + 32) * ((d : ℝ) + 1)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (s + 32)) (d + 1), ← Real.rpow_mul zero_le_two]
            push_cast
            rfl
    have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) := by norm_num
    have hexp : 7 + 4 * ((d : ℝ) + 1) * (d : ℝ) + (s + 32) * ((d : ℝ) + 1) + s ≤ L := by
      nlinarith [hs2, hs40]
    have hprod_le : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) *
        (2 * r) ≤ (n : ℝ) := by
      calc 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) * (2 * r)
          ≤ (2 : ℝ) ^ (7 : ℝ) * (2 : ℝ) ^ (4 * ((d : ℝ) + 1) * (d : ℝ)) *
              (2 : ℝ) ^ ((s + 32) * ((d : ℝ) + 1)) * (2 : ℝ) ^ s := by
              rw [h128]
              gcongr
        _ = (2 : ℝ) ^ (7 + 4 * ((d : ℝ) + 1) * (d : ℝ) + (s + 32) * ((d : ℝ) + 1) + s) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        _ ≤ (2 : ℝ) ^ L := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = (n : ℝ) := Real.rpow_logb two_pos (by norm_num) hnpos
    exact ((le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mpr hprod_le).trans
      (div_two_mul_le_natDiv hr_pos h2r)
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp two_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hpow_le := pow_127_div_128_le_rpow_div_two (b := (2 : ℝ)) (e := s / 4) (r := r) two_pos
    (by nlinarith [hr_ge, hlog2, hs40])
  have hres := abs_agreement_parity_sub_half_le_two_mul hn1 hr_pos hCd (by positivity)
    (one_le_hardCore_T_rpow (b := (2 : ℝ)) (e := s / 4) two_pos)
    (two_pow_add_self_add_le (by positivity) hsize) hbudget hpow_le
  have heq : 2 * ((2 : ℝ) ^ (-(s / 4)) / 2) = (2 : ℝ) ^ (-s / 4) := by
    rw [show -(s / 4) = -s / 4 by ring]
    ring
  linarith

end Cslib.Circuits.Boolean.Unbounded
