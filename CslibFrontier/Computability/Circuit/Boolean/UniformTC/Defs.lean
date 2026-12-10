/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth

/-!
# Definitions of `L`-uniform `AC`, `AC[q]`, and `TC` circuit hierarchies

Lightweight definition module for `LUniformPolylogDepth`, `LUniformAC`, `LUniformAC0`,
`LUniformACAll`, `LUniformACMod`, `LUniformAC0Mod`, `LUniformACModAll`, `LUniformTC`,
`LUniformTC0`, and `LUniformTCAll` together with their equivalence with
`LogspaceUniformDepthClass`, monotonicity, and nonuniform inclusion lemmas.

## Main definitions

* `Cslib.Circuits.Boolean.LUniformPolylogDepth`: `L`-uniform polylogarithmic-depth circuits over an
  arbitrary encoded Boolean basis.
* `Cslib.Circuits.Boolean.LUniformAC`, `LUniformAC0`, `LUniformACAll`: `L`-uniform `ACⁱ`, `AC⁰`,
  and `AC`.
* `Cslib.Circuits.Boolean.LUniformACMod`, `LUniformAC0Mod`, `LUniformACModAll`: `L`-uniform
  `ACⁱ[q]`, `AC⁰[q]`, and `AC[q]`.
* `Cslib.Circuits.Boolean.LUniformTC`, `LUniformTC0`, `LUniformTCAll`: `L`-uniform `TCⁱ`, `TC⁰`,
  and `TC`.

## Main results

* `Cslib.Circuits.Boolean.LUniformPolylogDepth_eq_LogspaceUniformDepthClass`,
  `LUniformPolylogDepth_deMorgan`, `LUniformAC_eq_LogspaceUniformAC`: equivalence with
  `LogspaceUniformDepthClass`, `LogspaceUniformNC`, and `LogspaceUniformAC`.
* `Cslib.Circuits.Boolean.LUniformPolylogDepth.of_logSpace`: polynomial gate count follows
  automatically from logspace uniformity.
* `Cslib.Circuits.Boolean.LUniformPolylogDepth_mono_exponent`,
  `LUniformPolylogDepth_subset_PolylogDepth`, and the monotonicity and nonuniform inclusion lemmas
  for `LUniformAC`, `LUniformACMod`, and `LUniformTC`.

## References

* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

/-- **`L`-uniform polylogarithmic-depth circuits over `(I, encOp)`**: languages over `Bool` decided
by a family of single-output circuits of polynomial size and depth `O((⌊log₂ n⌋ + 1) ^ i)` whose
binary description `1^n ↦ ⟨n, C n⟩` (from `encUnary` to `Circuit.encCircuit encOp 1`) is
computable in deterministic logarithmic space [Vollmer, Chapter 4][Vollmer1999],
[Arora and Barak, Section 6.7][AroraBarak09]. -/
@[expose] def LUniformPolylogDepth {σ : Signature} (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit σ n 1) (c : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n 1))
      encUnary (Circuit.encCircuit encOp 1) ∧
    ∀ n, (C n).Computes I (single (L.slice n)) ∧
      (C n).depth ≤ c * (Nat.log 2 n + 1) ^ i ∧ (C n).size ≤ s n}

/-- `LUniformPolylogDepth` coincides with `LogspaceUniformDepthClass` for polylogarithmic depth
`fun n => (Nat.log 2 n + 1) ^ i`, since polynomial gate count follows automatically from
logspace uniformity. -/
theorem LUniformPolylogDepth_eq_LogspaceUniformDepthClass {σ : Signature}
    (I : Interpretation σ Bool) (encOp : σ.Op ↪ List Bool) (i : ℕ) :
    LUniformPolylogDepth I encOp i =
      LogspaceUniformDepthClass I encOp fun n => (Nat.log 2 n + 1) ^ i := by
  ext L
  constructor
  · rintro ⟨C, c, _, _, hgen, hC⟩
    exact ⟨C, hgen, c, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩
  · rintro ⟨C, hgen, c, hC⟩
    exact ⟨C, c, fun n => (C n).size, hgen.polynomiallyBounded_size, hgen,
      fun n => ⟨(hC n).1, (hC n).2, le_rfl⟩⟩

/-- Over the De Morgan basis, `LUniformPolylogDepth` coincides with `LogspaceUniformNC`. -/
theorem LUniformPolylogDepth_deMorgan (i : ℕ) :
    LUniformPolylogDepth interpretation encOp i = LogspaceUniformNC i :=
  LUniformPolylogDepth_eq_LogspaceUniformDepthClass interpretation encOp i

/-- Polynomial gate count follows automatically from logspace uniformity via
`ComputableInLogSpace.polyBounded_length` and `Circuit.size_le_length_encCircuit`. -/
theorem LUniformPolylogDepth.of_logSpace {σ : Signature} {I : Interpretation σ Bool}
    {encOp : σ.Op ↪ List Bool} {i : ℕ} {L : Language Bool}
    (C : ∀ n, Circuit σ n 1) (c : ℕ)
    (hgen : ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n 1))
      encUnary (Circuit.encCircuit encOp 1))
    (hC : ∀ n, (C n).Computes I (single (L.slice n)) ∧
      (C n).depth ≤ c * (Nat.log 2 n + 1) ^ i) :
    L ∈ LUniformPolylogDepth I encOp i :=
  ⟨C, c, fun n => (C n).size, Circuit.IsLogspaceUniform.polynomiallyBounded_size hgen, hgen,
    fun n => ⟨(hC n).1, (hC n).2, le_rfl⟩⟩

/-- `LUniformPolylogDepth` is monotone in the depth exponent. -/
theorem LUniformPolylogDepth_mono_exponent {σ : Signature} {I : Interpretation σ Bool}
    {encOp : σ.Op ↪ List Bool} {i j : ℕ} (hij : i ≤ j) :
    LUniformPolylogDepth I encOp i ⊆ LUniformPolylogDepth I encOp j := by
  rintro L ⟨C, c, s, hs, hgen, hC⟩
  exact ⟨C, c, s, hs, hgen, fun n => ⟨(hC n).1,
    (hC n).2.1.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) hij)), (hC n).2.2⟩⟩

/-- Every `L`-uniform polylogarithmic-depth language lies in the corresponding nonuniform class. -/
theorem LUniformPolylogDepth_subset_PolylogDepth {σ : Signature} (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) (i : ℕ) :
    LUniformPolylogDepth I encOp i ⊆ PolylogDepth I i := by
  rintro L ⟨C, c, s, hs, -, hC⟩
  exact ⟨c, s, hs, fun n => ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2⟩⟩

/-- **`L`-uniform `ACⁱ`**: languages over `Bool` decided by an `L`-uniform family of
polynomial-size, `O((⌊log₂ n⌋ + 1) ^ i)`-depth unbounded-fan-in `AND`/`OR`/`NOT` circuits
(`Unbounded.encCircuit 1`). -/
@[expose] def LUniformAC (i : ℕ) : Set (Language Bool) :=
  LUniformPolylogDepth Unbounded.interpretation Unbounded.encOp i

/-- `LUniformAC` coincides with `LogspaceUniformAC`. -/
theorem LUniformAC_eq_LogspaceUniformAC (i : ℕ) : LUniformAC i = LogspaceUniformAC i :=
  LUniformPolylogDepth_eq_LogspaceUniformDepthClass Unbounded.interpretation Unbounded.encOp i

/-- **`L`-uniform `AC⁰`**: `L`-uniform constant-depth unbounded-fan-in circuits. -/
@[expose] def LUniformAC0 : Set (Language Bool) :=
  LUniformAC 0

/-- **`L`-uniform `AC`**: the union `⋃ i, LUniformAC i`. -/
@[expose] def LUniformACAll : Set (Language Bool) :=
  ⋃ i : ℕ, LUniformAC i

/-- **`L`-uniform `ACⁱ[q]`**: languages over `Bool` decided by an `L`-uniform family of
polynomial-size, `O((⌊log₂ n⌋ + 1) ^ i)`-depth unbounded-fan-in circuits with `MOD_q` gates
(`Unbounded.encExtCircuit 1`). (Note: moduli `q = 0` and `q = 1` are degenerate under `modGate q`;
the intended modular-counting regime is `q ≥ 2`.) -/
@[expose] def LUniformACMod (q i : ℕ) : Set (Language Bool) :=
  LUniformPolylogDepth (Unbounded.extInterpretation (modGate q)) Unbounded.encExtOp i

/-- **`L`-uniform `AC⁰[q]`**: `L`-uniform constant-depth circuits with `MOD_q` gates. -/
@[expose] def LUniformAC0Mod (q : ℕ) : Set (Language Bool) :=
  LUniformACMod q 0

/-- **`L`-uniform `AC[q]`**: the union `⋃ i, LUniformACMod q i`. -/
@[expose] def LUniformACModAll (q : ℕ) : Set (Language Bool) :=
  ⋃ i : ℕ, LUniformACMod q i

/-- **`L`-uniform `TCⁱ`**: languages over `Bool` decided by an `L`-uniform family of
polynomial-size, `O((⌊log₂ n⌋ + 1) ^ i)`-depth unbounded-fan-in circuits with majority gates
(`Unbounded.encExtCircuit 1`) [Vollmer, Chapter 4][Vollmer1999]. -/
@[expose] def LUniformTC (i : ℕ) : Set (Language Bool) :=
  LUniformPolylogDepth (Unbounded.extInterpretation majority) Unbounded.encExtOp i

/-- **`L`-uniform `TC⁰`**: `L`-uniform constant-depth majority circuits. -/
@[expose] def LUniformTC0 : Set (Language Bool) :=
  LUniformTC 0

/-- **`L`-uniform `TC`**: the union `⋃ i, LUniformTC i`. -/
@[expose] def LUniformTCAll : Set (Language Bool) :=
  ⋃ i : ℕ, LUniformTC i

/-- Membership characterization for `LUniformACAll`. -/
theorem mem_LUniformACAll {L : Language Bool} : L ∈ LUniformACAll ↔ ∃ i, L ∈ LUniformAC i :=
  Set.mem_iUnion

/-- Membership characterization for `LUniformACModAll`. -/
theorem mem_LUniformACModAll {q : ℕ} {L : Language Bool} :
    L ∈ LUniformACModAll q ↔ ∃ i, L ∈ LUniformACMod q i :=
  Set.mem_iUnion

/-- Membership characterization for `LUniformTCAll`. -/
theorem mem_LUniformTCAll {L : Language Bool} : L ∈ LUniformTCAll ↔ ∃ i, L ∈ LUniformTC i :=
  Set.mem_iUnion

/-- `LUniformAC` is monotone in the depth exponent. -/
theorem LUniformAC_mono {i j : ℕ} (hij : i ≤ j) : LUniformAC i ⊆ LUniformAC j :=
  LUniformPolylogDepth_mono_exponent hij

/-- `LUniformACMod q` is monotone in the depth exponent. -/
theorem LUniformACMod_mono (q : ℕ) {i j : ℕ} (hij : i ≤ j) :
    LUniformACMod q i ⊆ LUniformACMod q j :=
  LUniformPolylogDepth_mono_exponent hij

/-- `LUniformTC` is monotone in the depth exponent. -/
theorem LUniformTC_mono {i j : ℕ} (hij : i ≤ j) : LUniformTC i ⊆ LUniformTC j :=
  LUniformPolylogDepth_mono_exponent hij

/-- **`L`-uniform `ACⁱ ⊆ ACⁱ`**. -/
theorem LUniformAC_subset_AC (i : ℕ) : LUniformAC i ⊆ AC i :=
  LUniformPolylogDepth_subset_PolylogDepth _ _ i

/-- **`L`-uniform `AC⁰ ⊆ AC⁰`**. -/
theorem LUniformAC0_subset_AC0 : LUniformAC0 ⊆ AC0 :=
  AC_zero ▸ LUniformAC_subset_AC 0

/-- **`L`-uniform `ACⁱ[q] ⊆ ACⁱ[q]`**. -/
theorem LUniformACMod_subset_ACMod (q i : ℕ) : LUniformACMod q i ⊆ ACMod q i :=
  LUniformPolylogDepth_subset_PolylogDepth _ _ i

/-- **`L`-uniform `AC⁰[q] ⊆ AC⁰[q]`**. -/
theorem LUniformAC0Mod_subset_AC0Mod (q : ℕ) : LUniformAC0Mod q ⊆ AC0Mod q :=
  ACMod_zero q ▸ LUniformACMod_subset_ACMod q 0

/-- **`L`-uniform `TCⁱ ⊆ TCⁱ`**. -/
theorem LUniformTC_subset_TC (i : ℕ) : LUniformTC i ⊆ TC i :=
  LUniformPolylogDepth_subset_PolylogDepth _ _ i

/-- **`L`-uniform `TC⁰ ⊆ TC⁰`**. -/
theorem LUniformTC0_subset_TC0 : LUniformTC0 ⊆ TC0 :=
  TC_zero ▸ LUniformTC_subset_TC 0

end Cslib.Circuits.Boolean
