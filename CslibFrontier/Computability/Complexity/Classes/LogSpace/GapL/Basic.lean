/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Counting.GapSubring
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Counting
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.SharpLAdd
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.SharpLMul
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Hoza
import Mathlib.Tactic.Linarith

/-!
# Definitions and algebraic closure of `GapL`, `C=L`, `coC=L`, and `PL`

Defines the logarithmic-space gap, exact-counting, and unbounded-error probabilistic complexity
classes over native counting (`Turing.MultiTapeCTM`) and fair-coin (`Turing.MultiTapePTM`)
machines, together with ring closure of `GapL`, Boolean closures of `C=L`, and the polynomial-clock
and `BPL ⊆ PL` properties of `PL` [AllenderOgihara1996], [FennerFortnowKurtz1994], [Gill1977].

## Main definitions

* `Cslib.Complexity.GapL`: differences `f₁ - f₂ : α → ℤ` of two `#L` functions.
* `Cslib.Complexity.GapL.subring`: `GapL` as a subring of `α → ℤ`.
* `Cslib.Complexity.CeqL`, `Cslib.Complexity.coCeqL`: exact logspace counting `C_=L` and its
  complement class `coC_=L`.
* `Cslib.Complexity.PL`: unbounded-error probabilistic logarithmic space on all-branches-halting
  `MultiTapePTM` (`PL(poly)`, #474).

## Main results

* `Cslib.Complexity.SharpL.indicator_mem_of_mem_NL`: `{0, 1}` indicators of `NL` languages lie in
  `#L` (via Hoza's `NL = UL`).
* `Cslib.Complexity.GapL.zero_mem`, `GapL.one_mem`, `GapL.natCast_mem`, `GapL.neg_mem`,
  `GapL.add_mem`, `GapL.mul_mem`, `GapL.sub_mem`, `GapL.intCast_mem`.
* `Cslib.Complexity.mem_CeqL_iff_exists_SharpL`, `mem_coCeqL_iff_exists_GapL`, `union_mem_CeqL`,
  `inter_mem_CeqL`, `NL_subset_CeqL`.
* `Cslib.Complexity.BPL_subset_PL`, `exists_polyClock_of_mem_PL`.

## Implementation notes

* `GapL.subring` is instantiated directly from `Cslib.Complexity.gapSubring` applied to
  `SharpL.subsemiring`, so all ring closure theorems delegate to `Subring` operations.
* `PL` follows the all-branches-halting `MultiTapePTM` convention shared with `BPL` (#474),
  accepting by strict majority (`2 ^ t < 2 * M.acceptCoins (enc a) t`, ties reject). Because every
  branch halts in logarithmic space, `exists_polyClock_of_mem_PL` upgrades any `PL` witness to a
  uniform polynomial clock `polyClock d |enc a|`.

## References

* [E. Allender, M. Ogihara, *Relationships among PL, #L, and the determinant*, RAIRO Theoretical
  Informatics and Applications 30(1):1–21, 1996][AllenderOgihara1996]
* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-definable counting classes*, JCSS 48(1):116–148,
  1994][FennerFortnowKurtz1994]
* [J. Gill, *Computational complexity of probabilistic Turing machines*, SIAM J. Comput.
  6(4):675–695, 1977][Gill1977]
-/

public section

namespace Cslib.Complexity

open _root_.Turing

variable {α : Type}

/-! ### `NL` indicators in `#L` -/

open Classical in
/-- Every `NL` language has its `{0, 1}` indicator function in `SharpL` (via Hoza's `NL = UL`). -/
theorem SharpL.indicator_mem_of_mem_NL {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ NL enc) :
    (fun a => if a ∈ A then 1 else 0) ∈ SharpL enc := by
  obtain ⟨f, hf, hle, hiff⟩ := NL_subset_UL hA
  have heq : (fun a => if a ∈ A then 1 else 0) = f := funext fun a => by
    by_cases ha : a ∈ A
    · have h1 := (hiff a).1 ha
      have h2 := hle a
      simp only [ha, ↓reduceIte]
      omega
    · have h1 : ¬ 0 < f a := mt (hiff a).2 ha
      simp only [ha, ↓reduceIte]
      omega
  rwa [heq]

/-! ### `GapL = #L - #L` and ring closure -/

/-- **`GapL`**: integer-valued functions expressible as the difference `f₁ - f₂` of two `#L`
functions [AllenderOgihara1996], [FennerFortnowKurtz1994]. -/
@[expose] def GapL (enc : α ↪ List Bool) : Set (α → ℤ) :=
  {g | ∃ f₁ ∈ SharpL enc, ∃ f₂ ∈ SharpL enc, ∀ a, g a = (f₁ a : ℤ) - (f₂ a : ℤ)}

namespace GapL

variable {enc : α ↪ List Bool}

/-- The difference of two `#L` functions lies in `GapL`. -/
theorem natCast_sub_natCast_mem {f₁ f₂ : α → ℕ} (hf₁ : f₁ ∈ SharpL enc) (hf₂ : f₂ ∈ SharpL enc) :
    (fun a => (f₁ a : ℤ) - (f₂ a : ℤ)) ∈ GapL enc :=
  ⟨f₁, hf₁, f₂, hf₂, fun _ => rfl⟩

/-- Every `#L` function cast to `ℤ` lies in `GapL`. -/
theorem natCast_mem {f : α → ℕ} (hf : f ∈ SharpL enc) : (fun a => (f a : ℤ)) ∈ GapL enc :=
  ⟨f, hf, 0, SharpL.zero_mem, fun a => by simp only [Pi.zero_apply, Nat.cast_zero, sub_zero]⟩

/-- `GapL` as a subring of the functions to `ℤ`. -/
@[expose] def subring (enc : α ↪ List Bool) : Subring (α → ℤ) :=
  gapSubring (SharpL.subsemiring enc)

@[simp]
theorem coe_subring : (subring enc : Set (α → ℤ)) = GapL enc :=
  rfl

@[simp]
theorem mem_subring {g : α → ℤ} : g ∈ subring enc ↔ g ∈ GapL enc :=
  Iff.rfl

/-- `0 ∈ GapL`. -/
theorem zero_mem : (0 : α → ℤ) ∈ GapL enc := (subring enc).zero_mem

/-- `1 ∈ GapL`. -/
theorem one_mem : (1 : α → ℤ) ∈ GapL enc := (subring enc).one_mem

/-- `GapL` is closed under negation. -/
theorem neg_mem {g : α → ℤ} (hg : g ∈ GapL enc) : (-g) ∈ GapL enc :=
  (subring enc).neg_mem hg

/-- `GapL` is closed under addition. -/
theorem add_mem {g₁ g₂ : α → ℤ} (hg₁ : g₁ ∈ GapL enc) (hg₂ : g₂ ∈ GapL enc) :
    (g₁ + g₂) ∈ GapL enc :=
  (subring enc).add_mem hg₁ hg₂

/-- `GapL` is closed under multiplication. -/
theorem mul_mem {g₁ g₂ : α → ℤ} (hg₁ : g₁ ∈ GapL enc) (hg₂ : g₂ ∈ GapL enc) :
    (g₁ * g₂) ∈ GapL enc :=
  (subring enc).mul_mem hg₁ hg₂

/-- `GapL` is closed under subtraction. -/
theorem sub_mem {g₁ g₂ : α → ℤ} (hg₁ : g₁ ∈ GapL enc) (hg₂ : g₂ ∈ GapL enc) :
    (g₁ - g₂) ∈ GapL enc :=
  (subring enc).sub_mem hg₁ hg₂

/-- Every constant integer function belongs to `GapL`. -/
theorem intCast_mem (m : ℤ) : (m : α → ℤ) ∈ GapL enc :=
  _root_.intCast_mem (subring enc) m

end GapL

/-! ### `C=L` (`CeqL`) and `coC=L` -/

section CeqLSection

variable {enc : α ↪ List Bool} {A B : Set α}

/-- **`C=L`** (`CeqL`): languages that are zero sets of `GapL` functions
[AllenderOgihara1996], [FennerFortnowKurtz1994]. -/
@[expose] def CeqL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ g a = 0}

/-- A language is in `C=L` iff membership is equality of two `#L` counts. -/
theorem mem_CeqL_iff_exists_SharpL :
    A ∈ CeqL enc ↔ ∃ f₁ ∈ SharpL enc, ∃ f₂ ∈ SharpL enc, ∀ a, a ∈ A ↔ f₁ a = f₂ a :=
  ⟨fun ⟨_, ⟨f₁, hf₁, f₂, hf₂, hg⟩, hA⟩ =>
    ⟨f₁, hf₁, f₂, hf₂, fun a => by simpa [hg a, sub_eq_zero] using hA a⟩,
   fun ⟨f₁, hf₁, f₂, hf₂, hA⟩ =>
    ⟨_, GapL.natCast_sub_natCast_mem hf₁ hf₂, fun a => by simpa [sub_eq_zero] using hA a⟩⟩

/-- The complement class **`coC=L`**. -/
@[expose] def coCeqL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Aᶜ ∈ CeqL enc}

/-- `coC=L` consists of the nonzero sets of `GapL` functions. -/
theorem mem_coCeqL_iff_exists_GapL :
    A ∈ coCeqL enc ↔ ∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ g a ≠ 0 := by
  constructor
  · rintro ⟨g, hg, hA⟩
    refine ⟨g, hg, fun a => ?_⟩
    have h := hA a
    simp only [Set.mem_compl_iff] at h
    tauto
  · rintro ⟨g, hg, hA⟩
    refine ⟨g, hg, fun a => ?_⟩
    have h := hA a
    simp only [Set.mem_compl_iff, ne_eq] at h ⊢
    tauto

/-- `C=L` is closed under union (product of `GapL` witnesses). -/
theorem union_mem_CeqL (hA : A ∈ CeqL enc) (hB : B ∈ CeqL enc) : A ∪ B ∈ CeqL enc := by
  obtain ⟨f, hf, hA⟩ := hA
  obtain ⟨g, hg, hB⟩ := hB
  exact ⟨f * g, GapL.mul_mem hf hg, fun a => by simp [hA a, hB a]⟩

/-- `C=L` is closed under intersection (sum of squares of `GapL` witnesses). -/
theorem inter_mem_CeqL (hA : A ∈ CeqL enc) (hB : B ∈ CeqL enc) : A ∩ B ∈ CeqL enc := by
  obtain ⟨f, hf, hA⟩ := hA
  obtain ⟨g, hg, hB⟩ := hB
  refine ⟨f * f + g * g, GapL.add_mem (GapL.mul_mem hf hf) (GapL.mul_mem hg hg), fun a => ?_⟩
  simp only [Set.mem_inter_iff, hA a, hB a, Pi.add_apply, Pi.mul_apply,
    mul_self_add_mul_self_eq_zero]

/-- **`NL ⊆ C=L`**: by Immerman–Szelepcsényi (`NL = coNL`) and Hoza (`NL = UL`), `Aᶜ` has a
`{0, 1}` indicator in `#L`, which vanishes precisely on `A`. -/
theorem NL_subset_CeqL : NL enc ⊆ CeqL enc := by
  intro A hA
  refine ⟨_, GapL.natCast_mem (SharpL.indicator_mem_of_mem_NL (compl_mem_NL hA)), fun a => ?_⟩
  by_cases ha : a ∈ A <;> simp [ha]

end CeqLSection

/-! ### Native unbounded-error probabilistic logspace (`PL`) -/

section PLMachine

variable {enc : α ↪ List Bool} {A : Set α}

/-- **Unbounded-error probabilistic logarithmic space (`PL`)** [Gill1977],
[AllenderOgihara1996]: languages decided by a fair-coin logarithmic-space machine
(`Turing.MultiTapePTM`, following the all-branches-halting model of #474 shared with
`Cslib.Complexity.BPL`) with strict-majority acceptance (`2 ^ t < 2 * M.acceptCoins (enc a) t`,
ties reject, matching `Cslib.Complexity.PP`).

Because every branch halts within logarithmic space, every `PL` machine automatically admits a
polynomial clock (`exists_polyClock_of_mem_PL`); this definition therefore corresponds to the
polynomial-time-bounded class `PL(poly)` rather than Gill's unbounded-time almost-surely-halting
model, and the equivalence `PL = PL(poly)` is not formalized here. -/
@[expose] def PL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
    ∀ a, M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧
        (a ∈ A ↔ 2 ^ t < 2 * M.acceptCoins (enc a) t)}

/-- **`BPL ⊆ PL`**: every bounded-error probabilistic logspace machine decides its language by
strict majority on the same machine and clock. -/
theorem BPL_subset_PL : BPL enc ⊆ PL enc := by
  rintro A ⟨k, State, hfin, M, c, hM⟩
  refine ⟨k, State, hfin, M, c, fun a => ⟨(hM a).1, ?_⟩⟩
  obtain ⟨t, ht, hmem, hnot⟩ := (hM a).2
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  refine ⟨t, ht, fun ha => ?_, fun hgt => ?_⟩
  · have h := hmem ha
    omega
  · by_contra hna
    have h := hnot hna
    omega

/-- **`PL` has a polynomial clock**: a `PL` machine satisfies `MultiTapePTM.RunsInLogSpace` and
decides by strict majority at `polyClock d (enc a).length`. -/
theorem exists_polyClock_of_mem_PL (h : A ∈ PL enc) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c d : ℕ),
      M.RunsInLogSpace enc c d ∧ ∀ a,
        a ∈ A ↔ 2 ^ polyClock d (enc a).length <
          2 * M.acceptCoins (enc a) (polyClock d (enc a).length) := by
  obtain ⟨k, State, hfin, M, c, hM⟩ := h
  obtain ⟨d, hd⟩ := M.exists_runsInLogSpace (fun a => (hM a).1) fun a =>
    (hM a).2.imp fun _ ht => ht.1
  refine ⟨k, State, hfin, M, c, d, hd, fun a => ?_⟩
  obtain ⟨-, t, ht, hiff⟩ := hM a
  have hT := hd.runsInTime a
  have hscale : 2 ^ t < 2 * M.acceptCoins (enc a) t ↔
      2 ^ polyClock d (enc a).length <
        2 * M.acceptCoins (enc a) (polyClock d (enc a).length) := by
    have hmul := M.acceptCoins_mul_two_pow ht hT
    have hpos1 : 0 < 2 ^ t := Nat.two_pow_pos t
    have hpos2 : 0 < 2 ^ polyClock d (enc a).length := Nat.two_pow_pos _
    constructor <;> intro h <;> nlinarith
  exact hiff.trans hscale

end PLMachine

end Cslib.Complexity
