/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordWidth

/-!
# Diagonal inputs at the border reservation

A single fixed verifier and a polynomial allowance for static tables determine
a threshold independent of the prime. Beyond that threshold an effective
graph column yields a seed and graph advice for every target. The public
advice writes install the entire description in initially blank memory.

## Main results

* `eventually_border_diagonalVerifier_inputs` gives the seed disagreement and
  word bounds for the same advice and the actual reservation.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 17 and 19][OpenAI2026HamiltonianPermanent]
-/

public noncomputable section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary

open Cslib.ForMathlib.FiniteField.Laurent

open WordRAM WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler Jobs
open CartierRow RecordWords Filter Real
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal.Signed

attribute [local instance] degreeIndexFintype

/-- A polynomial allowance for the extra words gives a polynomial total budget. -/
theorem polynomiallyBounded_diagonalVerifierBudget (length : ℕ) {extra : ℕ → ℕ}
    (hExtra : PolynomiallyBounded extra) :
    PolynomiallyBounded (diagonalVerifierBudget length extra) := by
  unfold diagonalVerifierBudget
  fun_prop

/-- The signed disagreement at a specified seed of the actual column. -/
abbrev diagonalSeedDisagreement {q : ℕ} [Fact q.Prime] {k : Type} [Field k] [Finite k] [CharP k q]
    [Algebra (ZMod q) k] {n s h a R : ℕ}
    (B : Module.Basis (Fin a) (ZMod q) k) (param : Param (n * 2) s n ≃ Fin h)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) k) (u : ℕ)
    (seed : Index (Param (n * 2) s n) (Fin a)
      (4 * (Fintype.card (Fin R) * (2 * n - 1) + (∑ i, (g i).totalDegree) + 2))) : Prop :=
  let S := ∑ i, (g i).totalDegree
  let G := polynomialAmbient (∏ i, g i)
  let L := Fintype.card (Fin R) * (2 * n - 1)
  let H := 4 * (L + S + 2)
  let J := Index (Param (n * 2) s n) (Fin a) H
  let w := Nat.clog 2 (max (2 * H + 1) a)
  ∃ (hH : 2 * H < 2 ^ w) (ha : a ≤ 2 ^ w) (hL : L < 2 ^ w),
    ∀ {A : J → Type} [∀ i, Fintype (A i)]
      (word : (i : J) → A i → Fin R → Fin n → Bool), ∃ j : J,
      (signedContraction (word j) : ZMod q) ≠
        (Nat.card (BinaryProcessorColumn param (Equiv.refl _) w hH ha hL word
          (fun m => MatrixEntryChoices B u S H G (ambientExponent m)) seed j) : ZMod q)

/-- The signed column at the actual reservation (R) supplies the distinguished
seed in the normalized fixed input. The verifier is fixed before the input length.
The prime may be chosen afterwards, subject to the common bit budget. The graph's
chronological advice writes initialize the public description from zero. The bounds
and the order of the writes refer to the same graph advice and seed. -/
theorem eventually_border_diagonalVerifier_inputs {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (hρ : ρ ≤ 1)
    {r : ℕ} (program : List (Instruction .exact r)) (extra : ℕ → ℕ)
    (hExtra : PolynomiallyBounded extra) :
    ∀ᶠ n : ℕ in atTop,
      let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let V := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
      let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
      let M := s + n + V
      let h := counterSpan (n * 2) s n
      let param := counterIndex (n * 2) s n
      4096 ≤ n ∧ r ≤ V ∧ 40 ≤ V ∧
      (∀ pc : ℕ, let f := fields program[pc]?
        Fits V f.first ∧ Fits V f.second ∧ Fits V f.third) ∧
      (∀ {p₀ : ℕ} [Fact p₀.Prime], Nat.clog 2 p₀ ≤ columnPrimeBits M →
      HasEffectiveGraphColumn.{0} (Fin R) param p₀ →
      let F := graphAdviceField p₀ (n * 2) s n
      let B := Module.finBasis (ZMod p₀) F
      let a := Module.finrank (ZMod p₀) F
      ∃ e : GraphEvaluatorAdvice (Param (n * 2) s n) F,
        let g := e.equations
        let S := ∑ i, (g i).totalDegree
        let L := Fintype.card (Fin R) * (2 * n - 1)
        let H := 4 * (L + S + 2)
        ∃ (u : ℕ) (seed : Index (Param (n * 2) s n) (Fin a) H),
          p₀ ^ u ≤ Nat.card F * max 1 ((2 * n + 1) ^ (h + 1) * ((h + 2) * H + S)) ∧
          diagonalSeedDisagreement B param g u seed ∧
          S ≤ h * (2 * n) ∧ Nat.card F ≤ p₀ * max (graphDisplacementFieldBudget (n * 2) s n) 1 ∧
          a ≤ columnGridWidth M ∧
          (graphColumnAdviceWords B e).length ≤ columnAdviceBudget M ∧
          2 * H < 2 ^ V ∧ a ≤ 2 ^ V ∧ L < 2 ^ V ∧
          ∀ words : List (Fin (2 ^ V)), words.length ≤ extra M →
            let store := diagonalStore n R s L program words param seed B e
            store.program.length + store.advice.length + store.fixed.length ≤
              diagonalVerifierBudget program.length extra M ∧
            ∀ target : Index (Param (n * 2) s n) (Fin a) H,
              let input := description store param target
              ∃ advice : List (Fin (2 ^ (V + 1)) × Fin (2 ^ V)),
                advice.length = input.length ∧
                program.length + advice.length ≤ diagonalVerifierBudget program.length extra M ∧
                10 * advice.length ≤ R ∧
                (∀ i ∈ advice, Fits V i.1.val) ∧
                (∀ x ∈ input, Fits V x) ∧
                advice.map (·.1.val) = List.range advice.length ∧
                advice.map (·.2.val) = input ∧
                Probe.adviceMemory advice = fun i => input[i]?.getD 0) := by
  let budget := diagonalVerifierBudget program.length extra
  let space (m : ℕ) :=
    m + (columnParameterBudget m * (2 * m) + columnGridWidth m) + budget m
  let threshold := 4096 + 2 ^ r + maxOperand program
  have hBudget : PolynomiallyBounded budget :=
    polynomiallyBounded_diagonalVerifierBudget program.length hExtra
  have hSpace : PolynomiallyBounded space := by
    fun_prop
  filter_upwards [eventually_border_resource_le hσ hσρ
    (polynomiallyBounded_border_wordWidth hρ) hSpace 10,
    eventually_ge_atTop threshold] with n hResource hnThreshold
  let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let V := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
  let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
  let M := s + n + V
  let X := n * R
  let param := counterIndex (n * 2) s n
  let h := counterSpan (n * 2) s n
  have hResource : 10 * space M ≤ R := by simpa [R, V, s, M] using hResource
  have hn : 4096 ≤ n := (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hnThreshold)
  have hnM : n ≤ M := by dsimp only [M]; omega
  have hsM : s ≤ M := by dsimp only [M]; omega
  have hRM : M ≤ R := by unfold space at hResource; omega
  have hnX : n ≤ X := Nat.le_mul_of_pos_right n (by dsimp only [R]; positivity)
  have hRX : R ≤ X := Nat.le_mul_of_pos_left R (by omega)
  have hX := hn.trans hnX
  obtain ⟨hWord, _, _, hBits⟩ := NativeVerifier.border_word_estimates
    (n := n) (R := R) ((by decide : 4 ≤ 4096).trans hX)
  have hXL := Nat.le_self_pow (by decide : 2 ≠ 0) (n * R)
  have hRoom : Fits V (32 * X) := hBits.of_le (by omega)
  have hXfit : Fits V X := hRoom.of_le (by omega)
  have hRfit : Fits V R := hXfit.of_le hRX
  have hOp : Fits V (maxOperand program) :=
    hXfit.of_le ((Nat.le_add_left ..).trans (hnThreshold.trans hnX))
  have hFields := fields_fit_of_maxOperand hOp
  have hr : r ≤ V := by
    have hi : 2 ^ r ≤ n := (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans hnThreshold)
    exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (hXfit.of_le (hi.trans hnX)).le
  refine ⟨hn, hr, hWord, hFields, ?_⟩
  intro p₀ _ hprime eff
  obtain ⟨e, he, hDegree, hGrid, hDim, hAdvice⟩ :=
    eff.exists_signedColumnAdvice (by omega) hnM hsM
      ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hprime)
  let F := graphAdviceField p₀ (n * 2) s n
  let B := Module.finBasis (ZMod p₀) F
  let a := Module.finrank (ZMod p₀) F
  let g := e.equations
  let S := ∑ i, (g i).totalDegree
  let L := Fintype.card (Fin R) * (2 * n - 1)
  let H := 4 * (L + S + 2)
  have hParam : h ≤ columnParameterBudget M :=
    (counterSpan_eq_card (n * 2) s n).le.trans (card_signedColumnParam_le hnM hsM)
  have hS : S ≤ R := by
    change S ≤ h * (2 * n) at hDegree
    have h := Nat.mul_le_mul hParam (Nat.mul_le_mul_left 2 hnM)
    unfold space at hResource
    omega
  have ha : a ≤ R := by
    change a ≤ columnGridWidth M at hDim
    unfold space at hResource
    omega
  have hL : L ≤ 2 * X := by
    unfold L X
    rw [Fintype.card_fin]
    nlinarith [Nat.sub_le (2 * n) 1]
  have hH : 2 * H ≤ 32 * X := by unfold H; omega
  have hHfit := hRoom.of_le hH
  have haFit := hRfit.of_le ha
  have hLfit : Fits V L := hRoom.of_le (by omega)
  obtain ⟨u, hu, seed, hH₀, ha₀, hL₀, hDisagree⟩ := he
  refine ⟨e, u, seed, hu, ⟨hH₀, ha₀, hL₀, hDisagree⟩, hDegree, hGrid, hDim, hAdvice,
    hHfit, haFit.le, hLfit, fun words hwords => ?_⟩
  have hAll : 10 * budget M ≤ R := by unfold space at hResource; omega
  have hSizes : ∀ x ∈ [n, R, s, a, L], Fits V x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl) <;>
      exact hRoom.of_le (by dsimp only [M] at hRM; omega)
  exact diagonalStore_inputs (v := V) program extra words param seed B e hwords hParam hAdvice hAll
    hSizes hOp hHfit

end Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary
