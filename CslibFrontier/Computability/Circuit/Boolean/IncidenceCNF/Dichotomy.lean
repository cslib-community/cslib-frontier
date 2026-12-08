/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Unconditional
public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The exponential bound for the incidence-graph 2-CNF from either case of ports

Theorem 1 of the manuscript of #8623 [Anonymous, Theorem 1][Anonymous2026MonotoneCNF] is a proof by
cases on whether the characteristic admits ports, a spectral property of
[OpenAI2026HamiltonianPermanent, Section 2.2]. Each case contributes one bound, here taken as a
hypothesis about an infinite field `K`:

* `Cslib.Circuits.IncidenceCNF.PortsHCBound`, adapted from
  [OpenAI2026HamiltonianPermanent, Theorem 12.2] (used in the manuscript's Proposition 9): circuits
  computing `HC_m` over `K` need more than `2 ^ (m ^ ε)` nodes;
* `Cslib.Circuits.NoPortsCutBound`, the bound of [Anonymous, Proposition 13]: a list of `L`
  balanced cuts writing every Vandermonde minor table over `K` has
  `log (2 L) = Ω(√d / log (2 d) ^ (5 / 4))`.

Either bound suffices (`Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bound`): for some
`δ > 0`, every syntactically multilinear circuit over a field `F ⊆ K` computing the multilinear
representative of the incidence-graph 2-CNF on `N = n + n (n - 1) / 2` bits has at least
`2 ^ (N ^ δ)` gates, for every large `n`. In the ports case a circuit with `s` gates gives one with
`25 (N + s) + 2` nodes for `HC_m`, `m = ⌊√n / 8⌋`
(`Cslib.Circuits.IncidenceCNF.computedWithin_hc_of_P`). In the other case it gives a list of at most
`2 s + 1` cuts serving every Vandermonde minor table on `d ≈ n / 2` bits
(`Cslib.Circuits.IncidenceCNF.exists_vandermondeCutRepresentable`).
In the ports case every `δ < ε / 4` works (`Cslib.Circuits.IncidenceCNF.rpow_le_size_of_hcBound`),
where the manuscript gets `ε / 2` by projecting sparse Hamiltonian cycle polynomials instead of
`HC_m`, which sits on `O(m²)` vertices here. In the no-ports case `δ = 1 / 12` works, and the cut
bound also gives the sharper `log s = Ω(N ^ (1 / 4) / (log N) ^ (5 / 4))`
(`Cslib.Circuits.IncidenceCNF.exists_mul_sqrt_le_of_noPortsCutBound`).

This is not Theorem 1 or Corollaries 2 and 3: the two bounds are steps of the proof of Theorem 1
that are not formalized here (their proofs remain open under #8623), adapted from the papers as
hypotheses. Theorem 12.2 bounds border complexity
uniformly over the fields of a characteristic that admits ports, and Proposition 13 is proved for an
uncountable algebraically closed field of characteristic two without ports; the case split on
ports is left to the layer that proves the two bounds.

## Main definitions

* `Cslib.Circuits.IncidenceCNF.PortsHCBound`: the bound of the ports case.

## Main results

* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bound`: the `2 ^ (N ^ δ)` bound from either
  case bound (a step of Theorem 1, not Theorem 1).
* `Cslib.Circuits.IncidenceCNF.rpow_le_size_of_hcBound`: the ports case, for every `δ < ε / 4`.
* `Cslib.Circuits.IncidenceCNF.exists_mul_sqrt_le_of_noPortsCutBound`: the sharper bound
  `log s = Ω(N ^ (1 / 4) / (log N) ^ (5 / 4))` from the cut bound.
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_isDeterministicDecomposable_of_bound`: the
  same step for deterministic decomposable circuits (a step of Corollary 2, not Corollary 2).
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_wireCount_of_isReadOnce_of_bound`: the same step for
  read-once parity branching programs over a field of characteristic two (a step of Corollary 3, not
  Corollary 3).
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_of_charTwo_of_bound`: in characteristic two, with the
  case bounds over a chosen infinite extension field, circuits and read-once parity branching
  programs (a step of Theorem 1 and Corollary 3, not those results).

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Theorem 1, Corollaries 2 and 3, Proposition 9 and
  Proposition 13][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 2.2 and
  Theorem 12.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open Filter Real

/-- **The Hamiltonian cycle bound**, adapted from [OpenAI2026HamiltonianPermanent, Theorem 12.2],
which proves it for border complexity, uniformly over the fields of a characteristic that admits
ports: for some `ε > 0`, every arithmetic circuit computing `HC_m` over `K` has more than
`2 ^ (m ^ ε)` nodes, for every large `m`. -/
@[expose] def PortsHCBound (K : Type) [Field K] : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ s : ℕ,
    Arithmetic.ComputedWithin ((Arithmetic.hcFamily K).poly m) s → (2 : ℝ) ^ ((m : ℝ) ^ ε) < s

/-! ### Asymptotics -/

/-- `C n ^ β + D ≤ n ^ γ` for every large `n`, when `0 < β < γ`: the constant `D` is at most
`|D| n ^ β`, and `(C + |D|) n ^ β ≤ n ^ γ` by `Cslib.eventually_mul_rpow_le_rpow`. -/
private theorem eventually_const_mul_rpow_add_le {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ) (C D : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ β + D ≤ (n : ℝ) ^ γ := by
  filter_upwards [eventually_mul_rpow_le_rpow hβγ (C + |D|), eventually_ge_atTop 1] with n hn hn1
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hx1 : 1 ≤ (n : ℝ) ^ β := one_le_rpow h1 hβ.le
  have := mul_le_mul_of_nonneg_left hx1 (abs_nonneg D)
  nlinarith [le_abs_self D]

/-- For `m = ⌊√n / 8⌋`, every large `n` has `m₀ ≤ m`, `2 ≤ m`, `64 m² ≤ n` and `√n / 16 ≤ m`. -/
theorem eventually_floor_sqrt (m₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, m₀ ≤ ⌊(n : ℝ) ^ (1 / 2 : ℝ) / 8⌋₊ ∧ 2 ≤ ⌊(n : ℝ) ^ (1 / 2 : ℝ) / 8⌋₊ ∧
      64 * ⌊(n : ℝ) ^ (1 / 2 : ℝ) / 8⌋₊ ^ 2 ≤ n ∧
        (n : ℝ) ^ (1 / 2 : ℝ) / 16 ≤ ⌊(n : ℝ) ^ (1 / 2 : ℝ) / 8⌋₊ := by
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (16 * m₀ + 32)] with n hn
  simp only [Function.comp_apply] at hn
  set x := (n : ℝ) ^ (1 / 2 : ℝ)
  have hsq : (n : ℝ) = x ^ 2 := by rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hm : (⌊x / 8⌋₊ : ℝ) ≤ x / 8 := Nat.floor_le (by positivity)
  have hm' : x / 8 < ⌊x / 8⌋₊ + 1 := Nat.lt_floor_add_one _
  refine ⟨by exact_mod_cast (by linarith : (m₀ : ℝ) ≤ ⌊x / 8⌋₊),
    by exact_mod_cast (by linarith : (2 : ℝ) ≤ ⌊x / 8⌋₊),
    by exact_mod_cast (by nlinarith : (64 * ⌊x / 8⌋₊ ^ 2 : ℝ) ≤ n), by linarith⟩

/-- `log (2 d) ^ (5 / 4) (d ^ (1 / 3) log 2) < c √d` for every large `d`. -/
private theorem eventually_log_rpow_mul_lt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop,
      log (2 * d) ^ (5 / 4 : ℝ) * ((d : ℝ) ^ (1 / 3 : ℝ) * log 2) < c * √(d : ℝ) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (5 / 4 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 6)).comp_tendsto
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos)).bound
      (by positivity : 0 < c / (2 * (2 : ℝ) ^ (1 / 6 : ℝ)))
  filter_upwards [h, eventually_ge_atTop 1] with d hd hd1
  have hpos : (0 : ℝ) < d := by positivity
  have hl : 0 ≤ log (2 * d) ^ (5 / 4 : ℝ) :=
    rpow_nonneg (log_nonneg (by cast_linarith [hd1])) _
  dsimp only [Function.comp_apply] at hd
  rw [Real.norm_of_nonneg hl,
    Real.norm_of_nonneg (rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * d) _),
    mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hpos.le] at hd
  have hbd : log (2 * d) ^ (5 / 4 : ℝ) ≤ c / 2 * (d : ℝ) ^ (1 / 6 : ℝ) := by
    refine hd.trans_eq ?_; field_simp
  have hlog2 : log 2 < 1 := by
    linarith [log_lt_sub_one_of_pos two_pos (by norm_num : (2 : ℝ) ≠ 1)]
  calc log (2 * d) ^ (5 / 4 : ℝ) * ((d : ℝ) ^ (1 / 3 : ℝ) * log 2)
      ≤ log (2 * d) ^ (5 / 4 : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) hlog2.le
    _ ≤ c / 2 * (d : ℝ) ^ (1 / 6 : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ) := by gcongr
    _ = c / 2 * √(d : ℝ) := by rw [mul_assoc, ← rpow_add hpos, sqrt_eq_rpow]; norm_num
    _ < c * √(d : ℝ) := by nlinarith [sqrt_pos.mpr hpos]

/-- `2 log n ≤ n ^ r` for every large `n`. -/
private theorem eventually_two_mul_log_le {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, 2 * log n ≤ (n : ℝ) ^ r := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop hr).bound (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 1] with n hn hn1
  rw [Real.norm_of_nonneg (log_nonneg (by exact_mod_cast hn1)),
    Real.norm_of_nonneg (by positivity)] at hn
  linarith

/-- The inputs of the 2-CNF are at most `n²`. -/
theorem add_choose_two_le_sq (n : ℕ) : n + n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  rcases n with _ | n
  · simp
  · have h : (n + 1) * (n + 1 - 1) / 2 ≤ (n + 1) * n := by
      simpa using Nat.div_le_self ((n + 1) * n) 2
    nlinarith

/-- `25 (N + s) + 2 ≤ 27 n² (s + 1)` for `n ≥ 1`. -/
private theorem size_le_mul (n s : ℕ) (hn : 1 ≤ n) :
    25 * ((n : ℝ) + n.choose 2 + s) + 2 ≤ 27 * (n : ℝ) ^ 2 * (s + 1) := by
  have hN : (n : ℝ) + n.choose 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast add_choose_two_le_sq n
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  nlinarith

/-- A lower bound `κ n ^ γ log 2 ≤ log (27 n² (s + 1))` gives `2 ^ (N ^ δ) ≤ s` for every large `n`
when `2 δ < γ`, where `N = n + n (n - 1) / 2 ≤ n²`. -/
theorem eventually_rpow_le_of_log {κ γ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hδγ : 2 * δ < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, κ * (n : ℝ) ^ γ * log 2 ≤ log (27 * (n : ℝ) ^ 2 * (s + 1)) →
      (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ s := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_const_mul_rpow_add_le (by positivity : 0 < 2 * δ) hδγ
      ((log 2 + 1) / (κ * log 2)) (log 54 / (κ * log 2)),
      eventually_two_mul_log_le (by positivity : 0 < 2 * δ), eventually_ge_atTop 1]
    with n hC hlog hn1 s hs
  have hN : ((n + n.choose 2 : ℕ) : ℝ) ^ δ ≤ (n : ℝ) ^ (2 * δ) :=
    (rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast add_choose_two_le_sq n : ((n + n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2)
      hδ.le).trans_eq <| by
      rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity), log_pow] at hs
  push_cast at hs
  have h54 : log 54 = log 2 + log 27 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have hκl : 0 < κ * log 2 := mul_pos hκ hl
  have hC' := mul_le_mul_of_nonneg_left hC hκl.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hκl.ne', mul_div_cancel₀ _ hκl.ne'] at hC'
  set X := ((n + n.choose 2 : ℕ) : ℝ) ^ δ
  have hX : (1 : ℝ) ≤ (2 : ℝ) ^ X := one_le_rpow (by norm_num) (by positivity)
  have h2 : (2 : ℝ) ^ (X + 1) ≤ s + 1 :=
    (log_le_log_iff (by positivity) (by positivity)).mp <| by
      rw [log_rpow (by norm_num)]; nlinarith
  rw [rpow_add (by norm_num), rpow_one] at h2
  linarith

/-! ### The two cases -/

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- **The ports bound for the incidence-graph 2-CNF**, from a Hamiltonian cycle bound over an
infinite field `K` with exponent `ε` (as in `PortsHCBound`): for every `δ < ε / 4` and every large
`n`, every arithmetic circuit over a subfield `F` of `K` computing the multilinear representative of
the 2-CNF on `N = n + n (n - 1) / 2` bits has at least `2 ^ (N ^ δ)` gates. A circuit with `s` gates
gives one with `25 (N + s) + 2` nodes for `HC_m`, `m = ⌊√n / 8⌋ ≥ √n / 16`, so `m ^ ε` is at least
a constant times `N ^ (ε / 4)`. The manuscript gets `ε / 2` by projecting sparse Hamiltonian cycle
polynomials instead. -/
theorem rpow_le_size_of_hcBound [Infinite K] {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ m : ℕ in atTop, ∀ s : ℕ,
      Arithmetic.ComputedWithin ((Arithmetic.hcFamily K).poly m) s → (2 : ℝ) ^ ((m : ℝ) ^ ε) < s)
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε / 4) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
      A.ComputesMultilinear (fn n) → (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp h
  filter_upwards [eventually_floor_sqrt m₀, eventually_ge_atTop 1,
    eventually_rpow_le_of_log (κ := (1 / 16 : ℝ) ^ ε) (γ := ε / 2) (by positivity) hδ
      (by linarith)] with n ⟨hmm₀, hm2, hm4, hmn⟩ hn1 hconv A hA
  set m := ⌊(n : ℝ) ^ (1 / 2 : ℝ) / 8⌋₊
  refine hconv A.size ?_
  -- A circuit for `HC_m` over `K`.
  have hK : Arithmetic.ComputedWithin (P (Fin n) K) (n + n.choose 2 + A.size) := by
    have := (computedWithin_P_of_computesMultilinear hA).map (algebraMap F K)
    rwa [map_P] at this
  let g : HC.HCV m ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ((card_HCV_le (by omega)).trans hm4))
  have hlt : (2 : ℝ) ^ ((m : ℝ) ^ ε) < ((25 * (n + n.choose 2 + A.size) + 2 : ℕ) : ℝ) :=
    hm₀ m hmm₀ _ (computedWithin_hc_of_P hm2 g hK)
  push_cast at hlt
  -- `(1 / 16) ^ ε n ^ (ε / 2) ≤ m ^ ε`.
  have hpow : (1 / 16 : ℝ) ^ ε * (n : ℝ) ^ (ε / 2) ≤ (m : ℝ) ^ ε := by
    calc (1 / 16 : ℝ) ^ ε * (n : ℝ) ^ (ε / 2) = ((n : ℝ) ^ (1 / 2 : ℝ) / 16) ^ ε := by
          rw [div_eq_mul_one_div ((n : ℝ) ^ (1 / 2 : ℝ)), mul_rpow (by positivity) (by norm_num),
            ← rpow_mul (Nat.cast_nonneg n)]
          ring_nf
      _ ≤ (m : ℝ) ^ ε := rpow_le_rpow (by positivity) hmn hε.le
  have hle := (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hpow).trans_lt
    (hlt.trans_le (size_le_mul n A.size hn1))
  have := log_lt_log (by positivity) hle
  rw [log_rpow (by norm_num)] at this
  exact this.le

/-- **The no-ports bound for the incidence-graph 2-CNF**, from the cut bound over an infinite field
`K` (adapted from [Anonymous, Proposition 13][Anonymous2026MonotoneCNF]): for some `c > 0` and every
large `n`, every syntactically multilinear circuit over a subfield `F` of `K` with `s` gates
computing the multilinear representative of the 2-CNF on `n` vertices has
`c √n ≤ log (2 n) ^ (5 / 4) log (4 s + 2)`. On `N = n + n (n - 1) / 2` inputs this is
`log s = Ω(N ^ (1 / 4) / (log N) ^ (5 / 4))`, the bound of the manuscript's no-ports case with
`d = Θ(n)` columns. -/
theorem exists_mul_sqrt_le_of_noPortsCutBound (h : NoPortsCutBound K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        c * √(n : ℝ) ≤ log (2 * n) ^ (5 / 4 : ℝ) * log (4 * A.size + 2) := by
  obtain ⟨hinf, c, hc, hbound⟩ := h
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hbound.and (eventually_ge_atTop 4))
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * d₀ + 16)] with n hn A hA hf
  set d := 2 * ((n - 1) / 4)
  obtain ⟨hcut, hd4⟩ := hd₀ d (by omega)
  have h3 := Nat.le_ceilDiv_mul (a := d) (b := 3) (by norm_num)
  have h3' := Nat.ceilDiv_mul_lt (a := d) (b := 3) (by norm_num)
  let g : VdmV d ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by rw [card_vdmV]; omega))
  obtain ⟨L, hL, hrep⟩ := exists_vandermondeCutRepresentable (K := K) (inputEquiv n) A hA hf g
    (a := d ⌈/⌉ 3) (b := d - d ⌈/⌉ 3) (by omega) (by omega) (by omega) (by omega)
  have hcd := hcut (even_two_mul _) L hrep
  have hL0 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with rfl | hL0
    · simp only [Nat.cast_zero, mul_zero, log_zero] at hcd
      have : 0 < √(d : ℝ) := sqrt_pos.mpr (by cast_linarith [hd4])
      nlinarith
    · exact hL0
  have hsqrt : √(n : ℝ) / 2 ≤ √(d : ℝ) := by
    have := sqrt_le_sqrt (show (n : ℝ) / 4 ≤ d by cast_linarith [show n ≤ 4 * d by omega])
    rwa [sqrt_div' _ (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq two_pos.le]] at this
  have hlogL : 0 ≤ log (2 * L) := log_nonneg (by cast_linarith [hL0])
  have hlog : log (2 * d) ^ (5 / 4 : ℝ) ≤ log (2 * n) ^ (5 / 4 : ℝ) :=
    rpow_le_rpow (log_nonneg (by cast_linarith [hd4]))
      (log_le_log (by cast_linarith [hd4]) (by cast_linarith [show d ≤ n by omega])) (by norm_num)
  have h2L : log (2 * L) ≤ log (4 * A.size + 2) :=
    log_le_log (by cast_linarith [hL0]) (by cast_linarith [hL])
  calc c / 2 * √(n : ℝ) = c * (√(n : ℝ) / 2) := by ring
    _ ≤ c * √(d : ℝ) := by gcongr
    _ ≤ log (2 * d) ^ (5 / 4 : ℝ) * log (2 * L) := hcd
    _ ≤ log (2 * n) ^ (5 / 4 : ℝ) * log (4 * A.size + 2) := by
        gcongr; exact rpow_nonneg (log_nonneg (by cast_linarith [hd4, show d ≤ n by omega])) _

/-- In the no-ports case, every large `n` has `n ^ (1 / 3) log 2 ≤ log (27 n² (s + 1))` for every
syntactically multilinear circuit with `s` gates computing the multilinear representative of the
2-CNF. -/
private theorem eventually_log_of_noPorts (h : NoPortsCutBound K) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        (n : ℝ) ^ (1 / 3 : ℝ) * log 2 ≤ log (27 * (n : ℝ) ^ 2 * (A.size + 1)) := by
  obtain ⟨c, hc, hb⟩ := exists_mul_sqrt_le_of_noPortsCutBound (F := F) h
  filter_upwards [hb, eventually_log_rpow_mul_lt hc, eventually_ge_atTop 1]
    with n hn hlt hn1 A hA hf
  have hlogpos : 0 < log (2 * n) ^ (5 / 4 : ℝ) :=
    rpow_pos_of_pos (log_pos (by cast_linarith [hn1])) _
  have hbig : (n : ℝ) ^ (1 / 3 : ℝ) * log 2 < log (4 * A.size + 2) := by
    by_contra! hcon
    linarith [hn A hA hf, mul_le_mul_of_nonneg_left hcon hlogpos.le]
  exact hbig.le.trans <| log_le_log (by positivity) <| by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn1)
    cast_nlinarith

/-! ### The main theorem -/

/-- **The exponential bound from either case of ports.** This is not Theorem 1 of
[Anonymous][Anonymous2026MonotoneCNF]: it assumes, for an infinite field `K`, the Hamiltonian cycle
bound of the ports case (`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or the cut bound of the
no-ports case (`Cslib.Circuits.NoPortsCutBound`), both adapted from the papers, steps of its proof
whose proofs remain open under #8623. From either, for some `δ > 0` and every large `n`, every
syntactically multilinear arithmetic circuit over a subfield `F` of `K` computing the multilinear
representative of the incidence-graph 2-CNF on `N = n + n (n - 1) / 2` bits has at least
`2 ^ (N ^ δ)` gates. -/
theorem exists_rpow_le_size_of_bound (F K : Type) [Field F] [Field K] [Algebra F K] [Infinite K]
    (h : PortsHCBound K ∨ NoPortsCutBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size := by
  rcases h with ⟨ε, hε, hb⟩ | hn
  · exact ⟨ε / 8, by positivity, (rpow_le_size_of_hcBound (F := F) hε hb (by positivity)
      (by linarith)).mono fun n hn A _ hf => hn A hf⟩
  · refine ⟨1 / 12, by norm_num, ?_⟩
    filter_upwards [eventually_log_of_noPorts (F := F) hn,
      eventually_rpow_le_of_log (κ := 1) one_pos (by norm_num : (0 : ℝ) < 1 / 12)
        (by norm_num : 2 * (1 / 12 : ℝ) < 1 / 3)]
      with n h1 h2 A hA hf
    exact h2 A.size (by rw [one_mul]; exact h1 A hA hf)

/-- A `2 ^ (N ^ δ)` bound for syntactically multilinear circuits over `K` computing the 2-CNF gives
the bound `2 ^ (N ^ δ) ≤ 4 s` for deterministic decomposable circuits with `s` gates computing
it. -/
theorem rpow_le_size_of_isDeterministicDecomposable_of_rpow_le (K : Type) [Field K] {δ : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature K) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Circuit Boolean.signature (n + n.choose 2) 1,
      c.IsDeterministicDecomposable → (∀ z, c.eval Boolean.interpretation z 0 = fn n z) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 4 * c.size := by
  refine h.mono fun n hn c hc hf => ?_
  obtain ⟨A, hA, hAf, hs⟩ := hc.exists_syntacticallyMultilinear (R := K)
  rw [show (fun z => c.eval Boolean.interpretation z 0) = fn n from funext hf] at hAf
  exact (hn A hA hAf).trans (by exact_mod_cast hs)

/-- **Deterministic decomposable circuits, from either case bound.** This is not Corollary 2 of
[Anonymous][Anonymous2026MonotoneCNF]: it assumes, for an infinite field `K`, the Hamiltonian cycle
bound of the ports case (`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or the cut bound of the
no-ports case (`Cslib.Circuits.NoPortsCutBound`), steps of the proof of Theorem 1 whose proofs
remain open under #8623. From either, for some `δ > 0` and every large `n`, a deterministic
decomposable circuit computing the 2-CNF on `N = n + n (n - 1) / 2` bits has at least
`2 ^ (N ^ δ) / 4` gates. -/
theorem exists_rpow_le_size_of_isDeterministicDecomposable_of_bound (K : Type) [Field K]
    [Infinite K] (h : PortsHCBound K ∨ NoPortsCutBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ c : Circuit Boolean.signature (n + n.choose 2) 1,
      c.IsDeterministicDecomposable → (∀ z, c.eval Boolean.interpretation z 0 = fn n z) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 4 * c.size := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size_of_bound K K h
  exact ⟨δ, hδ, rpow_le_size_of_isDeterministicDecomposable_of_rpow_le K h⟩

/-- **Read-once parity branching programs, from either case bound.** This is not Corollary 3 of
[Anonymous][Anonymous2026MonotoneCNF]: it assumes, for an infinite field `K` of characteristic two,
the Hamiltonian cycle bound of the ports case (`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or the
cut bound of the no-ports case (`Cslib.Circuits.NoPortsCutBound`), steps of the proof of Theorem 1
whose proofs remain open under #8623. From either, for some `δ > 0` and every large `n`, a syntactic
read-once parity branching program computing the 2-CNF on `N = n + n (n - 1) / 2` bits with `w`
wires has `2 ^ (N ^ δ) ≤ 2 + 5 w`. -/
theorem exists_rpow_le_wireCount_of_isReadOnce_of_bound (K : Type) [Field K] [Infinite K]
    [CharP K 2] (h : PortsHCBound K ∨ NoPortsCutBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ}
      (B : BranchingPrograms.NBP (Fin (n + n.choose 2)) Bool k), B.IsReadOnce →
        (∀ z, B.AcceptsParity z ↔ fn n z = true) →
          (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 2 + 5 * B.wireCount := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size_of_bound K K h
  refine ⟨δ, hδ, h.mono fun n hn k B hB hf => ?_⟩
  obtain ⟨A, hA, hAf, hs⟩ := B.exists_syntacticallyMultilinear (R := K) hB
  rw [show (fun z => decide (B.AcceptsParity z)) = fn n from
    funext fun z => by
      by_cases ha : B.AcceptsParity z
      · rw [decide_eq_true ha, (hf z).mp ha]
      · rw [decide_eq_false ha]
        exact ((Bool.not_eq_true _).mp fun h' => ha ((hf z).mpr h')).symm] at hAf
  exact (hn A hA hAf).trans (by exact_mod_cast hs)

/-- **Characteristic two, from either case bound.** This is not Theorem 1 or Corollary 3 of
[Anonymous][Anonymous2026MonotoneCNF]: over a field `F` of characteristic two, it assumes the
Hamiltonian cycle bound of the ports case (`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or the cut
bound of the no-ports case (`Cslib.Circuits.NoPortsCutBound`) over a chosen infinite extension field
`K` of `F`, steps of the proof of Theorem 1 whose proofs remain open under #8623. Proposition 13 is
posed over an uncountable algebraically closed field of characteristic two, which is one choice of
`K`; the algebraic closure of `F` is another, countable when `F` is finite. From either, for some
`δ > 0` and every large `n`, with `N = n + n (n - 1) / 2`:
* every syntactically multilinear arithmetic circuit over `F` computing the multilinear
  representative of the 2-CNF has at least `2 ^ (N ^ δ)` gates (a step of Theorem 1);
* every syntactic read-once parity branching program computing the 2-CNF with `w` wires has
  `2 ^ (N ^ δ) ≤ 2 + 5 w` (a step of Corollary 3). -/
theorem exists_rpow_le_of_charTwo_of_bound (F K : Type) [Field F] [CharP F 2] [Field K]
    [Algebra F K] [Infinite K] (h : PortsHCBound K ∨ NoPortsCutBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (∀ A : Circuit (arithSignature F) (n + n.choose 2) 1, A.IsSyntacticallyMultilinear →
        A.ComputesMultilinear (fn n) →
          (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size) ∧
      ∀ {k : ℕ} (B : BranchingPrograms.NBP (Fin (n + n.choose 2)) Bool k), B.IsReadOnce →
        (∀ z, B.AcceptsParity z ↔ fn n z = true) →
          (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 2 + 5 * B.wireCount := by
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_rpow_le_size_of_bound F K h
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_rpow_le_wireCount_of_isReadOnce_of_bound K h
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with n hn₁ hn₂ hn
  have hN : (1 : ℝ) ≤ ((n + n.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ n + n.choose 2)
  have hmono (δ : ℝ) (hδ : min δ₁ δ₂ ≤ δ) :
      (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ min δ₁ δ₂) ≤
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (rpow_le_rpow_of_exponent_le hN hδ)
  exact ⟨fun A hA hf => (hmono δ₁ (min_le_left _ _)).trans (hn₁ A hA hf),
    fun B hB hf => (hmono δ₂ (min_le_right _ _)).trans (hn₂ B hB hf)⟩

end Cslib.Circuits.IncidenceCNF
