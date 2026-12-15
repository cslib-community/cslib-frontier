/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedReads
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# The exposure test as a counter program with calls

A row of correction kind keeps a port from `x` to `y` only if it is *exposed*
(`PortSystem.Exposed`): `x` is in the source mask, and the stream prefixes through place
`precision` of the first signal of the clamped row at `y` (`encodedEntry`) and of its padded rank
(`encodedRank`), scaled by `2 ^ e` with `e = c + 4 + margin + 3`, pass the correction thresholds
`3 θ / 8 < entry` and `rank < θ / 200`.

Here the test is a procedure of a counter program with calls (`Turing.CounterProgram.WithCalls`),
from a procedure for the mask and digit procedures
(`Turing.CounterProgram.WithCalls.Digits.DigitProc`) for the two streams at the cursor in the
global registers. It asks the digits at the places `0, …, K` and folds their codes `d + 6` into
the integer prefix shifted by `6 * (2 ^ (K + 1) - 1)`, so that every register stays a natural
number below `12 * 2 ^ (K + 1)`; the thresholds become comparisons of these integers with
constants, since the concrete threshold is `θ = 1 / 2048`. The procedure keeps six registers of
`O(K)` bits while a call waits, so its budget exceeds that of the mask and of the digits by
`exposedCost K = O(K)`.

## Main definitions

* `Matrix.HierarchyParams.H4RankEnvironment.ExposedIdx`: the numbers of the procedures it calls.
* `Matrix.HierarchyParams.H4RankEnvironment.exposedBody`: the body of the test.

## Main results

* `Matrix.HierarchyParams.H4RankEnvironment.exposedBody_triple`: the body returns whether the
  mask holds and the two streams pass the correction test; with the streams of `encodedEntry`
  and `encodedRank` and `e = c + 4 + margin + 3` this is `PortSystem.Exposed`.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing Turing.CounterProgram.WithCalls
  Turing.CounterProgram.WithCalls.Digits Matrix.FourthRootHierarchyParams MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### Prefixes of codes -/

/-- The integer prefix of the codes `c` through place `k - 1`, by doubling. -/
private def codePrefix (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * codePrefix c k + c k

/-- The shift `6 * (2 ^ (K + 1) - 1)` of the prefix of the codes `d + 6` of digits through place
`K` from their integer prefix. -/
abbrev codeShift (K : ℕ) : ℕ := 6 * (2 ^ (K + 1) - 1)

private theorem codeShift_succ (K : ℕ) : codeShift (K + 1) = 2 * codeShift K + 6 := by
  have := Nat.one_le_two_pow (n := K + 1)
  simp only [codeShift, pow_succ]
  omega

/-- The prefix of the codes of a signed-digit stream is its integer prefix shifted by
`codeShift K`. -/
private theorem codePrefix_eq {x : ℕ → ℤ} (hx : IsSignedStream x) (K : ℕ) :
    (codePrefix (fun j => code (x j)) (K + 1) : ℤ) = intPrefix x K + codeShift K := by
  induction K with
  | zero => simp [codePrefix, intPrefix_zero, code_cast (hx 0), codeShift]
  | succ K ih =>
    rw [codePrefix, Nat.cast_add, Nat.cast_mul, ih, intPrefix_succ, code_cast (hx _),
      codeShift_succ]
    push_cast
    ring

private theorem codePrefix_le {c : ℕ → ℕ} (hc : ∀ j, c j ≤ 12) (k : ℕ) :
    codePrefix c k + 12 ≤ 12 * 2 ^ k := by
  induction k with
  | zero => simp [codePrefix]
  | succ k ih => rw [codePrefix, pow_succ]; have := hc k; omega


/-- The correction test on stream prefixes scaled by `2 ^ e`, from the prefixes of their codes. -/
private theorem admits_iff {e K A B : ℕ} {x y : ℕ → ℤ}
    (hA : (A : ℤ) = intPrefix x K + codeShift K) (hB : (B : ℤ) = intPrefix y K + codeShift K) :
    RowAccessClass.correction.Admits concreteParams.θ ((2 : ℝ) ^ e * streamPrefix x K)
        ((2 : ℝ) ^ e * streamPrefix y K) ↔
      3 * 2 ^ K + 16384 * 2 ^ e * codeShift K < 16384 * 2 ^ e * A ∧
        409600 * 2 ^ e * B < 2 ^ K + 409600 * 2 ^ e * codeShift K := by
  have hθ : concreteParams.θ = 1 / 2048 := by
    rw [concreteParams, concrete_θ]
    norm_num
  have hT : (0 : ℝ) < 2 ^ K := by positivity
  have hA' : (intPrefix x K : ℝ) = (A : ℝ) - (codeShift K : ℝ) := by
    have : (intPrefix x K : ℤ) = (A : ℤ) - (codeShift K : ℤ) := by rw [hA]; ring
    exact_mod_cast this
  have hB' : (intPrefix y K : ℝ) = (B : ℝ) - (codeShift K : ℝ) := by
    have : (intPrefix y K : ℤ) = (B : ℤ) - (codeShift K : ℤ) := by rw [hB]; ring
    exact_mod_cast this
  simp only [RowAccessClass.Admits, RowAccessClass.entryThreshold, RowAccessClass.rankThreshold,
    hθ, streamPrefix_eq_intPrefix_div, hA', hB']
  have e₁ : (3 * (1 / 2048) / 8 : ℝ) < 2 ^ e * ((A - codeShift K) / 2 ^ K) ↔
      ((3 * 2 ^ K + 16384 * 2 ^ e * codeShift K : ℕ) : ℝ) < ((16384 * 2 ^ e * A : ℕ) : ℝ) := by
    rw [show (2 : ℝ) ^ e * ((A - codeShift K) / 2 ^ K) = 2 ^ e * (A - codeShift K) / 2 ^ K by ring,
      lt_div_iff₀ hT]
    push_cast
    constructor <;> intro h <;> nlinarith
  have e₂ : (2 : ℝ) ^ e * ((B - codeShift K) / 2 ^ K) < 1 / 2048 / 200 ↔
      ((409600 * 2 ^ e * B : ℕ) : ℝ) < ((2 ^ K + 409600 * 2 ^ e * codeShift K : ℕ) : ℝ) := by
    rw [show (2 : ℝ) ^ e * ((B - codeShift K) / 2 ^ K) = 2 ^ e * (B - codeShift K) / 2 ^ K by ring,
      div_lt_iff₀ hT]
    push_cast
    constructor <;> intro h <;> nlinarith
  rw [e₁, e₂, Nat.cast_lt, Nat.cast_lt]

/-! ### The procedure -/

/-- The numbers of the procedures that the exposure test calls: the mask at the cursor, and the
digit procedures of the first signal at the endpoint and of the padded rank. -/
structure ExposedIdx where
  /-- The source mask at the cursor, with value `1` or `0`. -/
  mask : ℕ
  /-- The digits of the first signal. -/
  entry : ℕ
  /-- The digits of the padded rank. -/
  rank : ℕ

/-- Fold the codes of the digits of `d` at the places `0, …, K` into local register `1`, with the
place in local register `4` and the code in local register `5`. -/
@[expose] def prefixLoop (pl d K : ℕ) : Stmt :=
  .seq (.assign 1 (.const 0)) (.forRange 4 (.const (K + 1))
    (.seq (.store pl (.reg 4)) (.seq (.call 5 d [])
      (.assign 1 (.add (.mul (.const 2) (.reg 1)) (.reg 5))))))

/-- The exposure test with scale exponent `e` and precision `K`: the mask (local register `3`),
then the prefix of the codes of the first signal (moved to local register `2`) and of the padded
rank (local register `1`), the place register back at `0`, and the two comparisons. -/
@[expose] def exposedBody (a : ExposedIdx) (pl e K : ℕ) : Stmt :=
  .seq (.assign 5 (.const 0)) <| .seq (.call 3 a.mask []) <|
  .ite (.reg 3) (.const 1) (.assign 0 (.const 0)) <|
  .seq (prefixLoop pl a.entry K) <| .seq (.assign 2 (.reg 1)) <| .seq (prefixLoop pl a.rank K) <|
  .seq (.store pl (.const 0)) <|
  .ite (.const (3 * 2 ^ K + 16384 * 2 ^ e * codeShift K)) (.mul (.const (16384 * 2 ^ e)) (.reg 2))
    (.ite (.mul (.const (409600 * 2 ^ e)) (.reg 1)) (.const (2 ^ K + 409600 * 2 ^ e * codeShift K))
      (.assign 0 (.const 1)) (.assign 0 (.const 0)))
    (.assign 0 (.const 0))

/-- The bound of the registers of the test. -/
private abbrev bnd (K : ℕ) : ℕ := 12 * 2 ^ (K + 1) + K + 1

/-- The cost of a waiting frame of the test: six registers up to `12 * 2 ^ (K + 1) + K + 1`, plus
one. -/
abbrev exposedCost (K : ℕ) : ℕ := 6 * (2 * (encNat (12 * 2 ^ (K + 1) + K + 1)).length + 1) + 1

variable {P : CounterProgram.WithCalls} {w : List Bool} {W G : ℕ}

private theorem fits6 {K : ℕ} (hW : 6 * (2 * (encNat (bnd K)).length + 1) ≤ W) {g : List ℕ}
    (hg : width g ≤ G) {a₀ a₁ a₂ a₃ a₄ a₅ : ℕ} (h₀ : a₀ ≤ bnd K) (h₁ : a₁ ≤ bnd K)
    (h₂ : a₂ ≤ bnd K) (h₃ : a₃ ≤ bnd K) (h₄ : a₄ ≤ bnd K) (h₅ : a₅ ≤ bnd K) :
    Fits W G (g, [a₀, a₁, a₂, a₃, a₄, a₅]) :=
  ⟨hg, (width_le_of_le (N := bnd K) (by simp [*]) (by simp)).trans hW⟩

/-- The prefix loop folds the codes of the digits at the places `0, …, K` into local register `1`
and ends at the place `K`. -/
private theorem prefixLoop_triple {pl d K D b : ℕ} {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ}
    (hd : DigitProc P w W G pl d Ok x K D b) {g : List ℕ} (hg : Ok g)
    (hx : IsSignedStream (x g)) (hG : ∀ j ≤ K, width (CounterProgram.write g pl j) ≤ G)
    (hW : 6 * (2 * (encNat (bnd K)).length + 1) ≤ W) {j₀ a₀ a₁ a₂ a₃ a₄ a₅ : ℕ} (hj₀ : j₀ ≤ K)
    (h₀ : a₀ ≤ bnd K) (h₁ : a₁ ≤ bnd K) (h₂ : a₂ ≤ bnd K) (h₃ : a₃ ≤ bnd K) (h₄ : a₄ ≤ bnd K)
    (h₅ : a₅ ≤ bnd K) :
    P.Triple w W G (exposedCost K + (D * K + b))
      (· = (CounterProgram.write g pl j₀, [a₀, a₁, a₂, a₃, a₄, a₅])) (prefixLoop pl d K)
      (· = (CounterProgram.write g pl K, [a₀, codePrefix (fun j => code (x g j)) (K + 1), a₂, a₃,
        K + 1, code (x g K)])) := by
  set c : ℕ → ℕ := fun j => code (x g j)
  have hc : ∀ j, c j ≤ 12 := fun j => code_le (hx j)
  have hcp : ∀ k ≤ K + 1, codePrefix c k ≤ bnd K := fun k hk => by
    have := codePrefix_le hc k
    have : 2 ^ k ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) hk
    simp only [bnd]
    omega
  have hcost : exposedCost K = 6 * (2 * (encNat (bnd K)).length + 1) + 1 := rfl
  have hkb : ∀ k ≤ K + 1, k ≤ bnd K := fun k hk => by
    have : 0 ≤ 12 * 2 ^ (K + 1) := Nat.zero_le _
    simp only [bnd]
    omega
  have hcb : ∀ j, c j ≤ bnd K := fun j => (hc j).trans (by
    have := Nat.one_le_two_pow (n := K + 1)
    simp only [bnd]
    omega)
  have hF : ∀ j ≤ K, ∀ u₁ u₄ u₅, u₁ ≤ bnd K → u₄ ≤ bnd K → u₅ ≤ bnd K →
      Fits W G (CounterProgram.write g pl j, [a₀, u₁, a₂, a₃, u₄, u₅]) :=
    fun j hj _ _ _ h₁ h₄ h₅ => fits6 hW (hG j hj) h₀ h₁ h₂ h₃ h₄ h₅
  let I : ℕ → List ℕ × List ℕ → Prop := fun k y => k ≤ K + 1 ∧
    y = (CounterProgram.write g pl (if k = 0 then j₀ else k - 1),
      [a₀, codePrefix c k, a₂, a₃, k, if k = 0 then a₅ else c (k - 1)])
  have hI : ∀ k y, I k y → Fits W G y := by
    rintro k _ ⟨hk, rfl⟩
    refine hF _ ?_ _ _ _ (hcp k hk) (hkb k hk) ?_
    · split <;> omega
    · split
      · exact h₅
      · exact hcb _
  refine .seq (mid := (· = (CounterProgram.write g pl j₀, [a₀, 0, a₂, a₃, a₄, a₅])))
    (.assign fun _ _ e => ?_) ((Triple.forRange (I := I) (m := K + 1) ?_
      (fun k y hy => ⟨rfl, hI k y hy⟩) ?_).conseq (fun _ h => h) ?_)
  · cases e
    exact ⟨hF _ hj₀ _ _ _ h₁ h₄ h₅, hF _ hj₀ _ _ _ (Nat.zero_le _) h₄ h₅,
      by simp [CounterProgram.write]⟩
  · rintro _ _ ⟨⟩
    have h0 : I 0 (CounterProgram.write g pl j₀, [a₀, 0, a₂, a₃, 0, a₅]) :=
      ⟨by omega, by simp [codePrefix]⟩
    exact ⟨hF _ hj₀ _ _ _ (Nat.zero_le _) h₄ h₅, hI _ _ h0,
      by simpa [CounterProgram.write] using h0⟩
  · rintro k hk _ ⟨⟨-, rfl⟩, -⟩
    obtain ⟨j, hj, hjK⟩ : ∃ j, j = (if k = 0 then j₀ else k - 1) ∧ j ≤ K :=
      ⟨_, rfl, by split <;> omega⟩
    obtain ⟨v, hv, hvb⟩ : ∃ v, v = (if k = 0 then a₅ else c (k - 1)) ∧ v ≤ bnd K :=
      ⟨_, rfl, by split <;> first | exact h₅ | exact hcb _⟩
    rw [← hj, ← hv]
    have hk' : k ≤ K := by omega
    have hst : P.Runs w W G (.store pl (.reg 4))
        (CounterProgram.write g pl j, [a₀, codePrefix c k, a₂, a₃, k, v])
        (exposedCost K + (D * K + b))
        (CounterProgram.write g pl k, [a₀, codePrefix c k, a₂, a₃, k, v]) := by
      have := Runs.store (P := P) (w := w) (n := exposedCost K + (D * K + b)) (j := pl)
        (e := .reg 4) (g := CounterProgram.write g pl j)
        (r := [a₀, codePrefix c k, a₂, a₃, k, v])
        (hF _ hjK _ _ _ (hcp k (by omega)) (hkb k (by omega)) hvb)
        (by
          simpa [Digits.write_write, List.getD_cons_succ, List.getD_cons_zero] using
            hF _ hk' _ _ _ (hcp k (by omega)) (hkb k (by omega)) hvb)
      simpa [Digits.write_write, List.getD_cons_succ, List.getD_cons_zero] using this
    have hcall := hd.runs_call (i := 5) (r := [a₀, codePrefix c k, a₂, a₃, k, v])
      (n := exposedCost K + (D * K + b)) hg hk'
      (hF _ hk' _ _ _ (hcp k (by omega)) (hkb k (by omega)) hvb)
      (by
        simpa [CounterProgram.write] using
          hF _ hk' _ _ _ (hcp k (by omega)) (hkb k (by omega)) (hcb k))
      (by
        have := width_le_of_le (N := bnd K) (W := 6 * (2 * (encNat (bnd K)).length + 1))
          (r := [a₀, codePrefix c k, a₂, a₃, k, v])
          (by simp [h₀, h₂, h₃, hvb, hcp k (by omega), hkb k (by omega)]) (by simp)
        have : D * k ≤ D * K := Nat.mul_le_mul_left _ hk'
        omega)
    simp only [CounterProgram.write, List.headD_cons, List.tail_cons] at hcall
    have hnext : 2 * codePrefix c k + c k = codePrefix c (k + 1) := rfl
    have hck : code (x g k) = c k := rfl
    refine ⟨_, .seq hst (.seq hcall (.assign ?_ ?_)), ?_, ?_, ?_⟩
    · exact hF _ hk' _ _ _ (hcp k (by omega)) (hkb k (by omega)) (hcb k)
    · simpa [CounterProgram.write, hnext, hck, List.getD_cons_succ, List.getD_cons_zero] using
        hF _ hk' _ _ _ (hcp (k + 1) (by omega)) (hkb k (by omega)) (hcb k)
    · simp [CounterProgram.write, List.getD_cons_succ, List.getD_cons_zero]
    · simpa [CounterProgram.write, hnext, hck, List.getD_cons_succ, List.getD_cons_zero] using
        hF _ hk' _ _ _ (hcp (k + 1) (by omega)) (hkb (k + 1) (by omega)) (hcb k)
    · refine ⟨by omega, ?_⟩
      simp [CounterProgram.write, hnext, hck, List.getD_cons_succ, List.getD_cons_zero]
  · rintro _ ⟨-, rfl⟩
    simp [c]

open Classical in
/-- **The exposure test.** If the body at `self` is `exposedBody a pl e K`, the procedure at
`a.mask` returns the bit `X g` and keeps the global registers, and `a.entry`, `a.rank` answer the
digits of the signed-digit streams `xE g`, `xR g` at the places up to `K`, then from the place
`0` the procedure returns `1` exactly if `X g` holds and the prefixes through place `K` of the
two streams, scaled by `2 ^ e`, pass the correction test, and keeps the global registers. Its
budget is `exposedCost K` more than that of the mask and of the digits at the place `K`. -/
theorem exposedBody_triple {self pl e K D b nX : ℕ} {a : ExposedIdx} {Ok : List ℕ → Prop}
    {X : List ℕ → Bool} {xE xR : List ℕ → ℕ → ℤ} (hb : P.body self = exposedBody a pl e K)
    (hX : ∀ g, Ok g → P.Triple w W G nX (· = (CounterProgram.write g pl 0, [])) (P.body a.mask)
      fun y => y.1 = CounterProgram.write g pl 0 ∧ y.2.getD 0 0 = (X g).toNat)
    (hE : DigitProc P w W G pl a.entry Ok xE K D b) (hR : DigitProc P w W G pl a.rank Ok xR K D b)
    (hxE : ∀ g, Ok g → IsSignedStream (xE g)) (hxR : ∀ g, Ok g → IsSignedStream (xR g))
    (hG : ∀ g, Ok g → ∀ j ≤ K, width (CounterProgram.write g pl j) ≤ G)
    (hW : 6 * (2 * (encNat (12 * 2 ^ (K + 1) + K + 1)).length + 1) ≤ W) {g : List ℕ}
    (hg : Ok g) :
    P.Triple w W G (exposedCost K + max nX (D * K + b)) (· = (CounterProgram.write g pl 0, []))
      (P.body self) fun y => y.1 = CounterProgram.write g pl 0 ∧
        y.2.getD 0 0 = (X g && decide (RowAccessClass.correction.Admits concreteParams.θ
          ((2 : ℝ) ^ e * streamPrefix (xE g) K) ((2 : ℝ) ^ e * streamPrefix (xR g) K))).toNat := by
  rintro _ rfl
  rw [hb]
  have hcost : exposedCost K = 6 * (2 * (encNat (bnd K)).length + 1) + 1 := rfl
  have hB1 : 1 ≤ bnd K := by simp only [bnd]; omega
  have hKb : K + 1 ≤ bnd K := by simp only [bnd]; omega
  have h12 : 12 ≤ bnd K := by have := Nat.one_le_two_pow (n := K + 1); simp only [bnd]; omega
  set n := exposedCost K + max nX (D * K + b)
  have hF : ∀ j ≤ K, ∀ u₀ u₁ u₂ u₃ u₄ u₅, u₀ ≤ bnd K → u₁ ≤ bnd K → u₂ ≤ bnd K → u₃ ≤ bnd K →
      u₄ ≤ bnd K → u₅ ≤ bnd K →
      Fits W G (CounterProgram.write g pl j, [u₀, u₁, u₂, u₃, u₄, u₅]) :=
    fun j hj _ _ _ _ _ _ h₀ h₁ h₂ h₃ h₄ h₅ => fits6 hW (hG g hg j hj) h₀ h₁ h₂ h₃ h₄ h₅
  have z := Nat.zero_le (bnd K)
  -- the first two statements
  have r₁ : P.Runs w W G (.assign 5 (.const 0)) (CounterProgram.write g pl 0, []) n
      (CounterProgram.write g pl 0, [0, 0, 0, 0, 0, 0]) :=
    .assign ⟨hG g hg 0 (Nat.zero_le _), by simp⟩ (hF 0 (Nat.zero_le _) _ _ _ _ _ _ z z z z z z)
  obtain ⟨⟨gm, rm⟩, hrm, rfl, hmv⟩ := hX g hg _ rfl
  have hm : (X g).toNat ≤ bnd K := (Bool.toNat_le _).trans hB1
  have r₂ : P.Runs w W G (.call 3 a.mask []) (CounterProgram.write g pl 0, [0, 0, 0, 0, 0, 0]) n
      (CounterProgram.write g pl 0, [0, 0, 0, (X g).toNat, 0, 0]) := by
    have hf := hF 0 (Nat.zero_le _) _ _ _ _ _ _ z z z hm z z
    have := Runs.call (i := 3) (args := []) (n := n)
      (hF 0 (Nat.zero_le _) _ _ _ _ _ _ z z z z z z) hrm
      (by simpa [CounterProgram.write, hmv] using hf) (by simp [n]; omega)
    simpa [CounterProgram.write, hmv] using this
  cases hXg : X g
  · -- the mask fails
    have r₃ : P.Runs w W G (.assign 0 (.const 0)) (CounterProgram.write g pl 0, [0, 0, 0, 0, 0, 0])
        n (CounterProgram.write g pl 0, [0, 0, 0, 0, 0, 0]) :=
      .assign (hF 0 (Nat.zero_le _) _ _ _ _ _ _ z z z z z z)
        (hF 0 (Nat.zero_le _) _ _ _ _ _ _ z z z z z z)
    simp only [hXg, Bool.toNat_false] at r₂
    exact ⟨_, .seq r₁ (.seq r₂ (.ite_lt (by simp [List.getD_cons_succ, List.getD_cons_zero]) r₃)),
      rfl, by simp [List.getD_cons_zero]⟩
  · simp only [hXg, Bool.toNat_true] at r₂
    -- the two prefixes
    set A := codePrefix (fun j => code (xE g j)) (K + 1)
    set B := codePrefix (fun j => code (xR g j)) (K + 1)
    have hAb : A ≤ bnd K := by
      have := codePrefix_le (fun j => code_le (hxE g hg j)) (K + 1)
      simp only [bnd]; omega
    have hBb : B ≤ bnd K := by
      have := codePrefix_le (fun j => code_le (hxR g hg j)) (K + 1)
      simp only [bnd]; omega
    have hcE := (code_le (hxE g hg K)).trans h12
    have hcR := (code_le (hxR g hg K)).trans h12
    obtain ⟨y₁, p₁, rfl⟩ := prefixLoop_triple hE hg (hxE g hg) (hG g hg) hW (Nat.zero_le K)
      z z z hB1 z z _ rfl
    obtain ⟨y₂, p₂, rfl⟩ := prefixLoop_triple hR hg (hxR g hg) (hG g hg) hW le_rfl
      z hAb hAb hB1 hKb hcE _ rfl
    have r₄ : P.Runs w W G (.assign 2 (.reg 1))
        (CounterProgram.write g pl K, [0, A, 0, 1, K + 1, code (xE g K)]) n
        (CounterProgram.write g pl K, [0, A, A, 1, K + 1, code (xE g K)]) :=
      .assign (hF K le_rfl _ _ _ _ _ _ z hAb z hB1 hKb hcE)
        (hF K le_rfl _ _ _ _ _ _ z hAb hAb hB1 hKb hcE)
    have r₅ : P.Runs w W G (.store pl (.const 0))
        (CounterProgram.write g pl K, [0, B, A, 1, K + 1, code (xR g K)]) n
        (CounterProgram.write g pl 0, [0, B, A, 1, K + 1, code (xR g K)]) := by
      have := Runs.store (P := P) (w := w) (n := n) (j := pl) (e := .const 0)
        (hF K le_rfl _ _ _ _ _ _ z hBb hAb hB1 hKb hcR)
        (by simpa [Digits.write_write] using hF 0 (Nat.zero_le _) _ _ _ _ _ _ z hBb hAb hB1 hKb hcR)
      simpa [Digits.write_write] using this
    have hmono : exposedCost K + (D * K + b) ≤ n := Nat.add_le_add_left (le_max_right _ _) _
    have hadm := admits_iff (e := e) (K := K) (A := A) (B := B) (x := xE g) (y := xR g)
      (codePrefix_eq (hxE g hg) K) (codePrefix_eq (hxR g hg) K)
    have hfin : ∀ v ≤ 1, P.Runs w W G (.assign 0 (.const v))
        (CounterProgram.write g pl 0, [0, B, A, 1, K + 1, code (xR g K)]) n
        (CounterProgram.write g pl 0, [v, B, A, 1, K + 1, code (xR g K)]) := fun v hv =>
      .assign (hF 0 (Nat.zero_le _) _ _ _ _ _ _ z hBb hAb hB1 hKb hcR)
        (hF 0 (Nat.zero_le _) _ _ _ _ _ _ (hv.trans hB1) hBb hAb hB1 hKb hcR)
    have hrest : ∀ v ≤ 1, ∀ s : Stmt,
        P.Runs w W G s (CounterProgram.write g pl 0, [0, B, A, 1, K + 1, code (xR g K)]) n
          (CounterProgram.write g pl 0, [v, B, A, 1, K + 1, code (xR g K)]) →
        P.Runs w W G (.seq (prefixLoop pl a.entry K) <| .seq (.assign 2 (.reg 1)) <|
            .seq (prefixLoop pl a.rank K) <| .seq (.store pl (.const 0)) s)
          (CounterProgram.write g pl 0, [0, 0, 0, 1, 0, 0]) n
          (CounterProgram.write g pl 0, [v, B, A, 1, K + 1, code (xR g K)]) :=
      fun _ _ _ hs => .seq (p₁.mono hmono) (.seq r₄ (.seq (p₂.mono hmono) (.seq r₅ hs)))
    have hdec : ∀ v ≤ 1, v = (decide (RowAccessClass.correction.Admits concreteParams.θ
        ((2 : ℝ) ^ e * streamPrefix (xE g) K) ((2 : ℝ) ^ e * streamPrefix (xR g) K))).toNat →
        P.Runs w W G (exposedBody a pl e K) (CounterProgram.write g pl 0, []) n
          (CounterProgram.write g pl 0, [v, B, A, 1, K + 1, code (xR g K)]) →
        ∃ y, P.Runs w W G (exposedBody a pl e K) (CounterProgram.write g pl 0, []) n y ∧
          y.1 = CounterProgram.write g pl 0 ∧ y.2.getD 0 0 = (true && decide
            (RowAccessClass.correction.Admits concreteParams.θ
              ((2 : ℝ) ^ e * streamPrefix (xE g) K)
              ((2 : ℝ) ^ e * streamPrefix (xR g) K))).toNat :=
      fun v _ hv hr => ⟨_, hr, rfl, by simp [List.getD_cons_zero, hv]⟩
    have hstart : ∀ v ≤ 1, P.Runs w W G (.ite (.const (3 * 2 ^ K + 16384 * 2 ^ e * codeShift K))
          (.mul (.const (16384 * 2 ^ e)) (.reg 2))
          (.ite (.mul (.const (409600 * 2 ^ e)) (.reg 1))
            (.const (2 ^ K + 409600 * 2 ^ e * codeShift K))
            (.assign 0 (.const 1)) (.assign 0 (.const 0)))
          (.assign 0 (.const 0)))
          (CounterProgram.write g pl 0, [0, B, A, 1, K + 1, code (xR g K)]) n
          (CounterProgram.write g pl 0, [v, B, A, 1, K + 1, code (xR g K)]) →
        P.Runs w W G (exposedBody a pl e K) (CounterProgram.write g pl 0, []) n
          (CounterProgram.write g pl 0, [v, B, A, 1, K + 1, code (xR g K)]) :=
      fun v hv hs => .seq r₁ (.seq r₂ (.ite_ge (by simp [List.getD_cons_succ,
        List.getD_cons_zero]) (hrest v hv _ hs)))
    have ev2 : ((CounterProgram.Expr.reg 2).eval [0, B, A, 1, K + 1, code (xR g K)]) = A := rfl
    have ev1 : ((CounterProgram.Expr.reg 1).eval [0, B, A, 1, K + 1, code (xR g K)]) = B := rfl
    by_cases h1 : 3 * 2 ^ K + 16384 * 2 ^ e * codeShift K < 16384 * 2 ^ e * A
    · by_cases h2 : 409600 * 2 ^ e * B < 2 ^ K + 409600 * 2 ^ e * codeShift K
      · refine hdec 1 le_rfl ?_ (hstart 1 le_rfl (.ite_lt (by simpa [ev2] using h1)
          (.ite_lt (by simpa [ev1] using h2) (hfin 1 le_rfl))))
        simp [hadm.2 ⟨h1, h2⟩]
      · refine hdec 0 (Nat.zero_le _) ?_ (hstart 0 (Nat.zero_le _)
          (.ite_lt (by simpa [ev2] using h1)
            (.ite_ge (by simpa [ev1] using not_lt.1 h2) (hfin 0 (Nat.zero_le _)))))
        simp [hadm, h2]
    · refine hdec 0 (Nat.zero_le _) ?_ (hstart 0 (Nat.zero_le _)
        (.ite_ge (by simpa [ev2] using not_lt.1 h1) (hfin 0 (Nat.zero_le _))))
      simp [hadm, h1]

end Matrix.HierarchyParams.H4RankEnvironment
