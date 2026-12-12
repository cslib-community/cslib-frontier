/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `import all` reads the fixtures of these test modules (the half adder, the LC filter and its
-- certified gain, the noise netlist and the reference board), which they keep private.
import all CslibFrontierTests.DualRail
import all CslibFrontierTests.L1GainCertificate
import all CslibFrontierTests.SupplyFilterTraces
import all CslibFrontierTests.NoiseFloor
import all CslibFrontierTests.Crypto.CtrDrbgSampledNoise
import CslibFrontier.Languages.Digital.DualRailDeclared

/-!
# A declared dual-rail AES core on the reference board

The client of `Cslib.Digital.DeclaredDualRail.sum_sq_output_sub_le`: a declared dual-rail
implementation of the AES core of the CTR_DRBG reference design (issue #10769), whose supply
current reaches the attacker's tap through the LC supply filter of
`CslibFrontierTests.L1GainCertificate` (certified gain `ε = 0.005 + 33479/65536 ≈ 0.51585 Ω` from
load current to rail voltage), on the reference board of
`CslibFrontierTests.CtrDrbgSampledNoise` (certified noise floor `σ²_min = 7.5 · 10⁻⁶ V²` at
`2 MS/s`, so the per-trace signal may be up to `a² = 5 · 10⁻⁶ V²`).

## The numbers

With `d` samples per trace, the condition is `d (ε · pairs · ΔC · V · P)² ≤ 5 · 10⁻⁶`. For `d = 2`
samples per AES call, this is `pairs · ΔC · V · P ≤ √(2.5 · 10⁻⁶) / ε ≈ 3.07 mA`; at `V = 1.2 V`
and a triangular pulse at `25 MHz` (`P = 2 / 40 ns = 5 · 10⁷ s⁻¹`), `pairs · ΔC ≤ 51 pF`. The
client takes at most `4096` rail pairs with every load capacitance in a box of width at most
`12 fF`: the per-trace signal is then at most `4.63 · 10⁻⁶ V²` (`aes_signal_le`).

## What is declared

The record `Cslib.Digital.DeclaredDualRail` (pair count, capacitances, glitch-freedom, exactly one
rail per pair), the solutions of the filter driven by the core's current, the trace model of the
reference board, and that the tap of the noise netlist is the rail of the LC filter (the two
netlists are certified separately). For a WDDL netlist the exactly-one-rail hypothesis is a
theorem (`Cslib.Digital.DualRailNetlist.toDeclared`); the example at the end applies it to the
half adder of `CslibFrontierTests.DualRail` and recovers the `0.24 µA` of
`CslibFrontierTests.SupplyFilterTraces`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DualRailReferenceBoard

open Set Matrix Cslib Cslib.Digital Cslib.CtrDrbg Cslib.Electrical CslibFrontierTests.NoiseFloor
  CslibFrontierTests.L1GainCertificate CslibFrontierTests.SupplyFilterTraces
  CslibFrontierTests.CtrDrbgSampledNoise

variable {β : Type*}

/-- **The client's numbers.** At most `4096` pairs, load capacitances in a box of width at most
`12 fF`, `V ≤ 1.2 V` and overlap bound `P ≤ 5 · 10⁷ s⁻¹`: two samples through the LC filter carry
at most `2 (ε I)² ≤ 5 · 10⁻⁶ V²`. -/
theorem aes_signal_le (R : DeclaredDualRail β) {Cmin Cmax : ℝ}
    (hC : ∀ j b, Cmin ≤ R.C j b ∧ R.C j b ≤ Cmax) (hpairs : R.pairs ≤ 4096)
    (hΔ : Cmax - Cmin ≤ 12 / 10 ^ 15) (hV : R.V ≤ 6 / 5) (hP : R.P ≤ 5 * 10 ^ 7) :
    ((2 : ℕ) : ℝ) * ((1 / 200 + 33479 / 65536) * (R.pairs * (Cmax - Cmin) * R.V * R.P)) ^ 2 ≤
      5 / 10 ^ 6 := by
  have hP0 : 0 ≤ R.P := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (R.overlap_le 0)
  have hn : 0 ≤ (R.pairs : ℝ) * (Cmax - Cmin) ∧
      (R.pairs : ℝ) * (Cmax - Cmin) ≤ 4096 * (12 / 10 ^ 15) := by
    rcases Nat.eq_zero_or_pos R.pairs with h | h
    · rw [h]
      norm_num
    · have h0 := hC ⟨0, h⟩ true
      have h1 : (R.pairs : ℝ) ≤ 4096 := by exact_mod_cast hpairs
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (by linarith),
        mul_le_mul h1 hΔ (by linarith) (by norm_num)⟩
  have hX : R.pairs * (Cmax - Cmin) * R.V * R.P ≤ 4096 * (12 / 10 ^ 15) * (6 / 5) * (5 * 10 ^ 7) :=
    mul_le_mul (mul_le_mul hn.2 hV R.V_nonneg (by norm_num)) hP hP0 (by norm_num)
  have hX0 : 0 ≤ R.pairs * (Cmax - Cmin) * R.V * R.P :=
    mul_nonneg (mul_nonneg hn.1 R.V_nonneg) hP0
  calc _ ≤ ((2 : ℕ) : ℝ) * ((1 / 200 + 33479 / 65536) *
        (4096 * (12 / 10 ^ 15) * (6 / 5) * (5 * 10 ^ 7))) ^ 2 := by gcongr
    _ ≤ 5 / 10 ^ 6 := by norm_num

/-- **A declared dual-rail AES core on the reference board.** CTR_DRBG with a `2^128`-element
block and `2^40` requests on the board of `reference_board`. The supply current of each AES call
`(j, i, y)` is that of a declared dual-rail implementation with at most `4096` rail pairs, load
capacitances in a box of width at most `12 fF`, `V ≤ 1.2 V` and overlap bound `P ≤ 5 · 10⁷ s⁻¹`;
it drives the LC filter `lcG` from a common state, and the mean trace of the call is the filter's
rail voltage at two sample times `τ j i k ≥ 0`. With any measurable quantizer and any adversary
with at most `2^80` cipher queries, the next output is `2^-44`-close to a uniform block. -/
theorem dualRail_reference_board {Block : Type} [Fintype Block] [DecidableEq Block]
    [Nonempty Block] (hB : Fintype.card Block = 2 ^ 128) {O γ : Type} [MeasurableSpace O]
    [Countable O] [DiscreteMeasurableSpace O] (c : Counter Block)
    (R : DeclaredDualRail (Fin (2 ^ 40) × Fin 4 × Call Block)) {Cmin Cmax : ℝ}
    (hC : ∀ j b, Cmin ≤ R.C j b ∧ R.C j b ≤ Cmax) (hpairs : R.pairs ≤ 4096)
    (hΔ : Cmax - Cmin ≤ 12 / 10 ^ 15) (hV : R.V ≤ 6 / 5) (hP : R.P ≤ 5 * 10 ^ 7)
    {u : Fin (2 ^ 40) → Fin 4 → Call Block → ℝ → Fin 1 → ℝ}
    {x : Fin (2 ^ 40) → Fin 4 → Call Block → ℝ → Fin 2 → ℝ}
    (hx : ∀ j i y, lcG.toSystem.IsSolutionOn (u j i y) (x j i y) (Ici 0))
    (hu : ∀ j i y, ContinuousOn (u j i y) (Ici 0)) (h₀ : ∀ j i y y', x j i y 0 = x j i y' 0)
    (hR : ∀ j i y s, 0 ≤ s → u j i y s 0 = R.current (j, i, y) s)
    {τ : Fin (2 ^ 40) → Fin 4 → Fin 2 → ℝ} (hτ : ∀ j i k, 0 ≤ τ j i k)
    {T I A : Fin (2 ^ 40 * 4) → ℝ} (hT : ∀ t, 273 ≤ T t) (hI : ∀ t, 1 / 10000 ≤ |I t|)
    (hA : ∀ t, A t ∈ Icc 90 110) {K : Fin (2 ^ 40 * 4) → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ t, WienerKhinchin (portPSD
      (fun k s => noise.acResponse noiseParsed.parsed.probes
        (ParamNetlist.pt s fun _ => (A t : ℂ)) 0 k)
      (fun k _ => (sources k).psd (T t) (I t))) 2000000 (K t))
    {Q : (Fin (2 ^ 40 * 4) → Fin 2 → ℝ) → O} (hQ : Measurable Q)
    (Adv : View (2 ^ 40) Block O → Block →
      ProbOracleComp (IdealCipher.Spec (Block × Block) Block) γ)
    (hAdv : ∀ v ch, (Adv v ch).IsQueryBounded (2 ^ 80)) :
    Probability.CloseTo
      (nextOutput c (2 ^ 40) (corrLeak c (fun j i y k => (lcG.toSystem.C *ᵥ x j i y (τ j i k) +
        lcG.toSystem.D *ᵥ u j i y (τ j i k)) 0) K Q) Adv true)
      (nextOutput c (2 ^ 40) (corrLeak c (fun j i y k => (lcG.toSystem.C *ᵥ x j i y (τ j i k) +
        lcG.toSystem.D *ᵥ u j i y (τ j i k)) 0) K Q) Adv false)
      (ENNReal.ofReal (2⁻¹ ^ 44)) :=
  reference_board hB c hT hI hA hK (fun j i y y' =>
    (R.sum_sq_output_sub_le (hx j i y) (hx j i y') (hu j i y) (hu j i y') (h₀ j i y y')
      (fun _ _ j' h => absurd (Fin.fin_one_eq_zero j') h) (hR j i y) (hR j i y') hC 0 lc_l1.1
      lc_gain_le (hτ j i)).trans (aes_signal_le R hC hpairs hΔ hV hP)) hQ Adv hAdv

/-- The WDDL half adder as a declared dual-rail implementation, at `100 MHz` on a `1 V` rail with
the triangular pulse of width `10 ns`. -/
noncomputable def adderDecl (C : ℕ → ℝ) (K : ℕ) : DeclaredDualRail DualRail.halfAdder.ValidRun :=
  DualRail.halfAdder.toDeclared DualRail.halfAdder_isWDDL C zero_le_one (trianglePulse (1 / 10 ^ 8))
    (1 / 10 ^ 8) K (sum_abs_trianglePulse_le (by norm_num) K)

/-- Through `toDeclared`, the half adder's data-dependent current is at most `0.24 µA`, as in
`CslibFrontierTests.SupplyFilterTraces.adderCurrent_sub_le`. -/
example {C : ℕ → ℝ} (hC : ∀ w, 9 / 10 ^ 16 ≤ C w ∧ C w ≤ 11 / 10 ^ 16) (K : ℕ)
    (r r' : DualRail.halfAdder.ValidRun) (t : ℝ) :
    |(adderDecl C K).current r t - (adderDecl C K).current r' t| ≤ 3 / 12500000 := by
  refine ((adderDecl C K).abs_current_sub_le (Cmin := 9 / 10 ^ 16)
    (Cmax := 11 / 10 ^ 16) (fun j b => ?_) r r' t).trans_eq ?_
  · cases b
    · exact hC _
    · exact hC _
  · simp only [adderDecl, DualRailNetlist.toDeclared,
      show DualRail.halfAdder.pairs.length = 6 from rfl]
    norm_num

end CslibFrontierTests.DualRailReferenceBoard
