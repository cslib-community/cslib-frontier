/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `import all` reads the fixtures of these test modules (the WDDL CTR_DRBG netlist, the LC filter
-- and its certified gain, the noise netlist and the reference board), which they keep private.
import all CslibFrontierTests.CtrDrbg8.Netlist
import all CslibFrontierTests.L1GainCertificate
import all CslibFrontierTests.SupplyFilterTraces
import all CslibFrontierTests.NoiseFloor
import all CslibFrontierTests.Crypto.CtrDrbgSampledNoise
import CslibFrontier.Languages.Digital.DualRailDeclared
import CslibFrontier.Foundations.Data.List.Blocks

/-! # The dual-rail CTR_DRBG core on the reference board

The kernel-checked WDDL netlist `CslibFrontierTests.CtrDrbg8.ctrDrbg8` of the 8-bit serial
AES-256 CTR_DRBG core (`tools/hw/ctr-drbg8/`, for the iCE40 HX8K) has 3431 rail pairs: 13 input
pairs (with the precharge pair), 1055 register pairs (signals `26` to `2135`) and 2363 gate
pairs, of which 1055 are the precharge gating of the register outputs. Through
`Cslib.Digital.DualRailNetlist.toDeclared` it is a declared dual-rail implementation, with the
following current model, all of it declared:

* the 2376 pairs that precharge (inputs, gating and logic) draw `C w * V` on the rail that rises,
  with every load capacitance in a box of width `ΔC = Cmax - Cmin`;
* the raw register outputs do not precharge in the hardware (the gating hides them from the
  logic): they are not counted as rails of the record (`modelC` sets their capacitance to `0`)
  but as a residual charge per cycle in `[0, 2 · 1055 · C_reg · V]`, at most two toggles per
  register pair and cycle, each at most `C_reg * V`
  (`Cslib.Digital.DeclaredDualRail.abs_current_add_sub_le_sum`);
* a `1.2 V` rail and a cycle of `100 ns` (precharge and evaluation, the timing of the placed and
  routed netlist), every cycle's charge drawn with the triangular pulse of width `100 ns`
  (`P = 2 · 10⁷ s⁻¹`).

The supply current drives the LC filter of `CslibFrontierTests.L1GainCertificate`
(`ε ≈ 0.51585 Ω`) on the reference board of `CslibFrontierTests.CtrDrbgSampledNoise`
(`a² ≤ 5 · 10⁻⁶ V²` per trace). An AES call takes 512 cycles, `51.2 µs`, so a trace at `2 MS/s`
has 103 samples.

## The thresholds

The per-trace bound is `103 (ε (2376 ΔC + 2110 C_reg) V P)² ≤ 5 · 10⁻⁶`, which holds when
`2376 ΔC + 2110 C_reg ≤ 17 pF` (`core_signal_le`): for example `ΔC ≤ 3.5 fF` per pair and
`C_reg ≤ 4 fF` per raw register rail (`8.32 + 8.44 = 16.76 pF`). Under this combined condition
the next output of the reference design is `2^-44`-close to uniform (`ctrDrbg8_reference_board`).
The same holds for any bound `M` on the record's mismatch sum with `M + 2110 C_reg ≤ 17 pF`
(`ctrDrbg8_reference_board_of_mismatch_le`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CtrDrbg8ReferenceBoard

open Set Matrix Finset Cslib Cslib.Digital Cslib.CtrDrbg Cslib.Electrical
  CslibFrontierTests.NoiseFloor CslibFrontierTests.L1GainCertificate
  CslibFrontierTests.SupplyFilterTraces CslibFrontierTests.CtrDrbgSampledNoise
  CslibFrontierTests.CtrDrbg8

/-- The load capacitances of the model: `C w` on the rails that precharge, `0` on the raw
register outputs (signals `26` to `2135`), whose charge is the declared residual instead. -/
noncomputable def modelC (C : ℕ → ℝ) (w : ℕ) : ℝ := if 26 ≤ w ∧ w < 2136 then 0 else C w

/-- The core as a declared dual-rail implementation: capacitances `modelC C`, a `1.2 V` rail,
`K` cycles of `100 ns` with the triangular pulse of width `100 ns`. -/
noncomputable def coreDecl (C : ℕ → ℝ) (K : ℕ) :
    DeclaredDualRail ctrDrbg8.canonicalDualRail.ValidRun :=
  ctrDrbg8.canonicalDualRail.toDeclared ctrDrbg8_isWDDL (modelC C) (by norm_num : (0 : ℝ) ≤ 6 / 5)
    (trianglePulse (1 / 10 ^ 7)) (1 / 10 ^ 7) K (sum_abs_trianglePulse_le (by norm_num) K)

/-- The core has `3431` rail pairs. -/
theorem coreDecl_pairs (C : ℕ → ℝ) (K : ℕ) : (coreDecl C K).pairs = 3431 := by
  simp [coreDecl, DualRailNetlist.toDeclared, Netlist.canonicalDualRail, canonicalPairs,
    ctrDrbg8_signalCount]

/-- A sum over `n ≥ 1068` pairs that is `0` on the register pairs `13` to `1067` and `Δ`
elsewhere is `(n - 1055) Δ`. -/
theorem sum_range_ite {n : ℕ} (hn : 1068 ≤ n) (Δ : ℝ) :
    ∑ j ∈ range n, (if 13 ≤ j ∧ j < 1068 then 0 else Δ) = (n - 1055 : ℕ) * Δ := by
  rw [← sum_range_add_sum_Ico _ (by omega : 13 ≤ n),
    ← sum_Ico_consecutive _ (by omega : 13 ≤ 1068) hn,
    sum_congr rfl (g := fun _ => Δ) (fun j hj => ite_eq_right (by simp at hj; omega)),
    sum_congr rfl (g := fun _ => (0 : ℝ)) (fun j hj => ite_eq_left (by simp at hj; omega)),
    sum_congr rfl (g := fun _ => Δ) (fun j hj => ite_eq_right (by simp at hj; omega))]
  simp only [sum_const, card_range, Nat.card_Ico, nsmul_eq_mul]
  rw [show n - 1055 = 13 + (n - 1068) by omega]
  push_cast
  ring

/-- **The mismatch of the pairs that precharge**: with every load capacitance in `[Cmin, Cmax]`,
the record's pairs contribute at most `2376 (Cmax - Cmin)`. -/
theorem sum_abs_C_sub_le {C : ℕ → ℝ} {Cmin Cmax : ℝ} (hC : ∀ w, Cmin ≤ C w ∧ C w ≤ Cmax)
    (K : ℕ) : ∑ j, |(coreDecl C K).C j true - (coreDecl C K).C j false| ≤
      2376 * (Cmax - Cmin) := by
  rw [coreDecl, DualRailNetlist.sum_abs_toDeclared_C]
  simp only [Netlist.canonicalDualRail, ctrDrbg8_signalCount, canonicalPairs, List.map_map,
    Function.comp_def]
  rw [List.sum_map_range_eq_sum_range]
  refine (sum_le_sum fun k _ => (?_ : _ ≤ if 13 ≤ k ∧ k < 1068 then 0 else Cmax - Cmin)).trans
    ((sum_range_ite (n := 3431) (by norm_num) _).trans (by norm_num)).le
  simp only [modelC]
  split_ifs with h1 h2 h3 h3 <;> try omega
  · simp
  · rw [abs_sub_le_iff]; constructor <;> linarith [hC (2 * k), hC (2 * k + 1)]

/-- **The client's numbers**: with `2376 (Cmax - Cmin) + 2110 C_reg ≤ 17 pF`, 103 samples
through the LC filter carry at most `5 · 10⁻⁶ V²`. -/
theorem core_signal_le {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ 17 / 10 ^ 12) :
    ((103 : ℕ) : ℝ) * ((1 / 200 + 33479 / 65536) * (X * (6 / 5) * (2 / (1 / 10 ^ 7)))) ^ 2 ≤
      5 / 10 ^ 6 := by
  calc _ ≤ ((103 : ℕ) : ℝ) * ((1 / 200 + 33479 / 65536) *
        (17 / 10 ^ 12 * (6 / 5) * (2 / (1 / 10 ^ 7)))) ^ 2 := by gcongr
    _ ≤ 5 / 10 ^ 6 := by norm_num

/-- **The core on the reference board, from any bound on the record's mismatch.** As
`ctrDrbg8_reference_board`, with the capacitance box replaced by a bound `M` on the mismatch sum
of the record (`hmis`): if `M + 2110 C_reg ≤ 17 pF`, the next output is `2^-44`-close to a uniform
block. The clients bound `M` from a capacitance box (`ctrDrbg8_reference_board`) or from routing
signatures (`CslibFrontierTests.CtrDrbg8RoutingBoard`). -/
theorem ctrDrbg8_reference_board_of_mismatch_le {Block : Type} [Fintype Block] [DecidableEq Block]
    [Nonempty Block] (hB : Fintype.card Block = 2 ^ 128) {O γ : Type} [MeasurableSpace O]
    [Countable O] [DiscreteMeasurableSpace O] (c : Counter Block) {C : ℕ → ℝ} {M Creg : ℝ}
    (hM : 0 ≤ M) (hCreg : 0 ≤ Creg) (hΔ : M + 2110 * Creg ≤ 17 / 10 ^ 12) (K : ℕ)
    (hmis : ∑ j, |(coreDecl C K).C j true - (coreDecl C K).C j false| ≤ M)
    (run : Fin (2 ^ 40) → Fin 4 → Call Block → ctrDrbg8.canonicalDualRail.ValidRun)
    {res : Fin (2 ^ 40) → Fin 4 → Call Block → ℕ → ℝ}
    (hres : ∀ j i y k, 0 ≤ res j i y k ∧ res j i y k ≤ 2110 * Creg * (6 / 5))
    {u : Fin (2 ^ 40) → Fin 4 → Call Block → ℝ → Fin 1 → ℝ}
    {x : Fin (2 ^ 40) → Fin 4 → Call Block → ℝ → Fin 2 → ℝ}
    (hx : ∀ j i y, lcG.toSystem.IsSolutionOn (u j i y) (x j i y) (Ici 0))
    (hu : ∀ j i y, ContinuousOn (u j i y) (Ici 0)) (h₀ : ∀ j i y y', x j i y 0 = x j i y' 0)
    (hR : ∀ j i y s, 0 ≤ s → u j i y s 0 = (coreDecl C K).current (run j i y) s +
      pulseTrain (res j i y) (coreDecl C K).pulse (coreDecl C K).T (coreDecl C K).K s)
    {τ : Fin (2 ^ 40) → Fin 4 → Fin 103 → ℝ} (hτ : ∀ j i k, 0 ≤ τ j i k)
    {T I A : Fin (2 ^ 40 * 4) → ℝ} (hT : ∀ t, 273 ≤ T t) (hI : ∀ t, 1 / 10000 ≤ |I t|)
    (hA : ∀ t, A t ∈ Set.Icc 90 110) {Kc : Fin (2 ^ 40 * 4) → Matrix (Fin 103) (Fin 103) ℝ}
    (hK : ∀ t, WienerKhinchin (portPSD
      (fun k s => noise.acResponse noiseParsed.parsed.probes
        (ParamNetlist.pt s fun _ => (A t : ℂ)) 0 k)
      (fun k _ => (sources k).psd (T t) (I t))) 2000000 (Kc t))
    {Q : (Fin (2 ^ 40 * 4) → Fin 103 → ℝ) → O} (hQ : Measurable Q)
    (Adv : View (2 ^ 40) Block O → Block →
      ProbOracleComp (IdealCipher.Spec (Block × Block) Block) γ)
    (hAdv : ∀ v ch, (Adv v ch).IsQueryBounded (2 ^ 80)) :
    Probability.CloseTo
      (nextOutput c (2 ^ 40) (corrLeak c (fun j i y k => (lcG.toSystem.C *ᵥ x j i y (τ j i k) +
        lcG.toSystem.D *ᵥ u j i y (τ j i k)) 0) Kc Q) Adv true)
      (nextOutput c (2 ^ 40) (corrLeak c (fun j i y k => (lcG.toSystem.C *ᵥ x j i y (τ j i k) +
        lcG.toSystem.D *ᵥ u j i y (τ j i k)) 0) Kc Q) Adv false)
      (ENNReal.ofReal (2⁻¹ ^ 44)) := by
  refine reference_board hB c hT hI hA hK (fun j i y y' => ?_) hQ Adv hAdv
  have hcur (s : ℝ) (hs : 0 ≤ s) : |u j i y s 0 - u j i y' s 0| ≤
      (M + 2110 * Creg) * (6 / 5) * (2 / (1 / 10 ^ 7)) := by
    rw [hR j i y s hs, hR j i y' s hs]
    refine ((coreDecl C K).abs_current_add_sub_le_sum (hres j i y) (hres j i y') _ _ s).trans ?_
    have hV : (coreDecl C K).V = 6 / 5 := rfl
    have hP : (coreDecl C K).P = 2 / (1 / 10 ^ 7) := rfl
    rw [hV, hP]
    gcongr
    linarith
  exact (sum_sq_output_sub_le_of_abs_sub_le (hx j i y) (hx j i y') (hu j i y) (hu j i y')
    (h₀ j i y y') (fun _ _ j' h => absurd (Fin.fin_one_eq_zero j') h) hcur 0 lc_l1.1 lc_gain_le
    (hτ j i)).trans (core_signal_le (by positivity) hΔ)

/-- **The dual-rail CTR_DRBG core on the reference board.** CTR_DRBG with a `2^128`-element block
and `2^40` requests on the board of `reference_board`. Each AES call `(j, i, y)` is a valid run
`run j i y` of the kernel-checked WDDL netlist of the core; its supply current is the declared
current of the pairs that precharge plus a residual `res j i y` of the raw register outputs, at
most `2 · 1055 · C_reg · 1.2 V` per cycle; it drives the LC filter `lcG` from a common state, and
the mean trace of the call is the filter's rail voltage at 103 sample times `τ j i k ≥ 0`. If
`2376 (Cmax - Cmin) + 2110 C_reg ≤ 17 pF`, then with any measurable quantizer and any adversary
with at most `2^80` cipher queries, the next output is `2^-44`-close to a uniform block. -/
theorem ctrDrbg8_reference_board {Block : Type} [Fintype Block] [DecidableEq Block]
    [Nonempty Block] (hB : Fintype.card Block = 2 ^ 128) {O γ : Type} [MeasurableSpace O]
    [Countable O] [DiscreteMeasurableSpace O] (c : Counter Block) {C : ℕ → ℝ} {Cmin Cmax Creg : ℝ}
    (hC : ∀ w, Cmin ≤ C w ∧ C w ≤ Cmax) (hCreg : 0 ≤ Creg)
    (hΔ : 2376 * (Cmax - Cmin) + 2110 * Creg ≤ 17 / 10 ^ 12) (K : ℕ)
    (run : Fin (2 ^ 40) → Fin 4 → Call Block → ctrDrbg8.canonicalDualRail.ValidRun)
    {res : Fin (2 ^ 40) → Fin 4 → Call Block → ℕ → ℝ}
    (hres : ∀ j i y k, 0 ≤ res j i y k ∧ res j i y k ≤ 2110 * Creg * (6 / 5))
    {u : Fin (2 ^ 40) → Fin 4 → Call Block → ℝ → Fin 1 → ℝ}
    {x : Fin (2 ^ 40) → Fin 4 → Call Block → ℝ → Fin 2 → ℝ}
    (hx : ∀ j i y, lcG.toSystem.IsSolutionOn (u j i y) (x j i y) (Ici 0))
    (hu : ∀ j i y, ContinuousOn (u j i y) (Ici 0)) (h₀ : ∀ j i y y', x j i y 0 = x j i y' 0)
    (hR : ∀ j i y s, 0 ≤ s → u j i y s 0 = (coreDecl C K).current (run j i y) s +
      pulseTrain (res j i y) (coreDecl C K).pulse (coreDecl C K).T (coreDecl C K).K s)
    {τ : Fin (2 ^ 40) → Fin 4 → Fin 103 → ℝ} (hτ : ∀ j i k, 0 ≤ τ j i k)
    {T I A : Fin (2 ^ 40 * 4) → ℝ} (hT : ∀ t, 273 ≤ T t) (hI : ∀ t, 1 / 10000 ≤ |I t|)
    (hA : ∀ t, A t ∈ Set.Icc 90 110) {Kc : Fin (2 ^ 40 * 4) → Matrix (Fin 103) (Fin 103) ℝ}
    (hK : ∀ t, WienerKhinchin (portPSD
      (fun k s => noise.acResponse noiseParsed.parsed.probes
        (ParamNetlist.pt s fun _ => (A t : ℂ)) 0 k)
      (fun k _ => (sources k).psd (T t) (I t))) 2000000 (Kc t))
    {Q : (Fin (2 ^ 40 * 4) → Fin 103 → ℝ) → O} (hQ : Measurable Q)
    (Adv : View (2 ^ 40) Block O → Block →
      ProbOracleComp (IdealCipher.Spec (Block × Block) Block) γ)
    (hAdv : ∀ v ch, (Adv v ch).IsQueryBounded (2 ^ 80)) :
    Probability.CloseTo
      (nextOutput c (2 ^ 40) (corrLeak c (fun j i y k => (lcG.toSystem.C *ᵥ x j i y (τ j i k) +
        lcG.toSystem.D *ᵥ u j i y (τ j i k)) 0) Kc Q) Adv true)
      (nextOutput c (2 ^ 40) (corrLeak c (fun j i y k => (lcG.toSystem.C *ᵥ x j i y (τ j i k) +
        lcG.toSystem.D *ᵥ u j i y (τ j i k)) 0) Kc Q) Adv false)
      (ENNReal.ofReal (2⁻¹ ^ 44)) := by
  exact ctrDrbg8_reference_board_of_mismatch_le hB c (by linarith [hC 0]) hCreg hΔ K
    (sum_abs_C_sub_le hC K) run hres hx hu h₀ hR hτ hT hI hA hK hQ Adv hAdv

end CslibFrontierTests.CtrDrbg8ReferenceBoard
