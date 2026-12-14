/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.BoundedPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

/-!
# Nonuniform advice operators and polynomial-time advice regimes

This module defines the general encoding-indexed advice operators
`Cslib.Complexity.WithAdvice` (`C / length`) and `Cslib.Complexity.WithPolyAdvice` (`C / poly`),
reusable across encoding-indexed complexity classes such as `P`, `NP`, `BPP`, `L`, and `NL`,
together with the bit-language specialization `Cslib.Complexity.PWithAdvice` and the
input-length-clocked counterpart `Cslib.Complexity.PWithInputClockedAdvice`.

## Pair-input vs. input-length-clocked time semantics

`WithAdvice C enc length` follows the Karp–Lipton [KarpLipton1980] and Goldreich Definition 3.5
[Goldreich2007DraftR2] pair-input convention: a problem `A : Set α` lies in
`WithAdvice C enc length` when there exist an arbitrary (not necessarily computable) advice family
`advice : ℕ → List Bool` of exact length `(advice n).length = length n` and a pair problem
`B ∈ C (encProd encBits enc)` such that `a ∈ A ↔ (advice (enc a).length, a) ∈ B`.

Because `encProd encBits enc (advice (enc a).length, a) = delimit (advice (enc a).length) ++ enc a`
has length `2 * length (enc a).length + 1 + (enc a).length`, the underlying class `C` measures
its resource bound in `|enc a| + length |enc a|`. The two regimes behave as follows:

* **Polynomially bounded advice (`PolynomiallyBounded length`):** `poly(|enc a| + length |enc a|) =
  poly(|enc a|)` (and `log(|enc a| + length |enc a|) = O(log |enc a|)`). For `P`, pair-input
  `WithAdvice P enc length` coincides **identically** with strict input-length-clocked polynomial
  time `PWithInputClockedAdvice enc length` (`WithAdvice_P_eq_PWithInputClockedAdvice`,
  `PWithAdvice_eq_PWithInputClockedAdvice`). This covers `P/1`, `P/k`, `P/O(log n)`, `P/n`,
  and `P/poly` (`WithPolyAdvice P`).
* **Superpolynomial advice (e.g., `length n = 2 ^ n`):** Pair-input `WithAdvice P enc length`
  grants time polynomial in `|enc a| + length |enc a|` (not `poly(|enc a|)`), which is the
  complete-pair convention under which `PWithAdvice (fun n => 2 ^ n) = Set.univ` and the
  exact-advice hierarchy `PWithAdvice (fun n => 2 ^ n - 1) ⊂ PWithAdvice (fun n => 2 ^ n)` hold
  (see `CslibFrontier.Computability.Complexity.Classes.Advice.Hierarchy`). By contrast, on a
  sequential multi-tape Turing machine, clocking strictly in `poly(|enc a|)`
  (`PWithInputClockedAdvice enc length`) prevents reading beyond a `poly(|enc a|)`-bit prefix of
  the advice: `PWithInputClockedAdvice enc length` always collapses inside `WithPolyAdvice P enc`
  (`PWithInputClockedAdvice_subset_WithPolyAdvice`), equals `WithPolyAdvice P enc` whenever
  `length` eventually dominates every polynomial
  (`PWithInputClockedAdvice_eq_WithPolyAdvice_of_superpoly`), and admits zero dummy-advice
  inflation (`mem_P_of_PWithInputClockedAdvice_zeroAdvice`).

This module has no circuit or probabilistic-machine dependency.

## Main definitions

* `Cslib.Complexity.WithAdvice`: general `enc`-indexed exact-length advice operator `C / length`.
* `Cslib.Complexity.WithPolyAdvice`: general `enc`-indexed polynomial advice operator `C / poly`.
* `Cslib.Complexity.PWithAdvice`: polynomial time on bit languages with exact advice length
  (`WithAdvice P encBits`).
* `Cslib.Complexity.PWithInputClockedAdvice`: polynomial time with exact advice length clocked
  strictly in `poly(|enc a|)`.

## Main results

* Generic operator API: `Cslib.Complexity.mem_WithAdvice_iff`,
  `Cslib.Complexity.mem_WithPolyAdvice_iff`,
  `Cslib.Complexity.mem_WithPolyAdvice_iff_exists_mem_WithAdvice`,
  `Cslib.Complexity.WithAdvice_subset_WithPolyAdvice`, `Cslib.Complexity.WithAdvice.mono_class`,
  `Cslib.Complexity.WithPolyAdvice.mono_class`, `Cslib.Complexity.compl_mem_WithAdvice`,
  `Cslib.Complexity.compl_mem_WithPolyAdvice`, `Cslib.Complexity.subset_WithAdvice`,
  `Cslib.Complexity.subset_WithPolyAdvice`, `Cslib.Complexity.WithAdvice_zero_eq`,
  `Cslib.Complexity.WithAdvice.mono_of_pullback`.
* `P` specialization: `Cslib.Complexity.P_subset_WithAdvice`,
  `Cslib.Complexity.WithAdvice_P_zero_eq`, `Cslib.Complexity.P_subset_WithPolyAdvice`,
  `Cslib.Complexity.compl_mem_WithAdvice_P`, `Cslib.Complexity.compl_mem_WithPolyAdvice_P`,
  `Cslib.Complexity.WithAdvice_P_mono`, `Cslib.Complexity.P_subset_PWithAdvice`,
  `Cslib.Complexity.PWithAdvice_zero_eq_P`, `Cslib.Complexity.PWithAdvice.mono`.
* Input-clocked time-semantics bridge:
  `Cslib.Complexity.PWithInputClockedAdvice_subset_WithAdvice`,
  `Cslib.Complexity.WithAdvice_P_eq_PWithInputClockedAdvice`,
  `Cslib.Complexity.PWithAdvice_eq_PWithInputClockedAdvice`,
  `Cslib.Complexity.P_subset_PWithInputClockedAdvice`,
  `Cslib.Complexity.PWithInputClockedAdvice_zero_eq_P`,
  `Cslib.Complexity.PWithInputClockedAdvice_subset_WithPolyAdvice`,
  `Cslib.Complexity.PWithInputClockedAdvice_eq_WithPolyAdvice_of_superpoly`,
  `Cslib.Complexity.mem_P_of_PWithInputClockedAdvice_zeroAdvice`.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Jan. 2007 draft,
  Definition 3.5][Goldreich2007DraftR2]
* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM

/-! ### 1. General encoding-indexed advice operators (`WithAdvice` and `WithPolyAdvice`) -/

section Generic

universe u

/-- Exact-length nonuniform advice operator `C / length` (Karp–Lipton / Goldreich pair-input
convention): a problem `A : Set α` lies in `WithAdvice C enc length` when there exist an arbitrary
advice family `advice : ℕ → List Bool` with `(advice n).length = length n` and a pair problem
`B ∈ C (encProd encBits enc)` such that `a ∈ A ↔ (advice (enc a).length, a) ∈ B`.

Because `B` is evaluated on `encProd encBits enc (advice (enc a).length, a)`, the underlying class
`C` measures its resource bound in `|enc a| + length |enc a|`. For `PolynomiallyBounded length`
and `C = P`, this agrees identically with strict `poly(|enc a|)` clocking
(`WithAdvice_P_eq_PWithInputClockedAdvice`). -/
@[expose] def WithAdvice {α : Type u}
    (C : (List Bool × α ↪ List Bool) → Set (Set (List Bool × α)))
    (enc : α ↪ List Bool) (length : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ advice : ℕ → List Bool, (∀ n, (advice n).length = length n) ∧
    ∃ B ∈ C (encProd encBits enc), ∀ a, a ∈ A ↔ (advice (enc a).length, a) ∈ B}

/-- Nonuniform polynomial advice operator `C / poly`: a problem `A : Set α` lies in
`WithPolyAdvice C enc` when there exist an advice family `advice : ℕ → List Bool` of polynomially
bounded length and a pair problem `B ∈ C (encProd encBits enc)` such that
`a ∈ A ↔ (advice (enc a).length, a) ∈ B`. -/
@[expose] def WithPolyAdvice {α : Type u}
    (C : (List Bool × α ↪ List Bool) → Set (Set (List Bool × α)))
    (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ advice : ℕ → List Bool, PolynomiallyBounded (fun n => (advice n).length) ∧
    ∃ B ∈ C (encProd encBits enc), ∀ a, a ∈ A ↔ (advice (enc a).length, a) ∈ B}

variable {α : Type u}
  {C D : (List Bool × α ↪ List Bool) → Set (Set (List Bool × α))}
  {enc : α ↪ List Bool} {length : ℕ → ℕ} {A : Set α}

/-- Unfolding membership in `WithAdvice C enc length`. -/
theorem mem_WithAdvice_iff :
    A ∈ WithAdvice C enc length ↔
      ∃ advice : ℕ → List Bool, (∀ n, (advice n).length = length n) ∧
        ∃ B ∈ C (encProd encBits enc), ∀ a, a ∈ A ↔ (advice (enc a).length, a) ∈ B :=
  Iff.rfl

/-- Unfolding membership in `WithPolyAdvice C enc`. -/
theorem mem_WithPolyAdvice_iff :
    A ∈ WithPolyAdvice C enc ↔
      ∃ advice : ℕ → List Bool, PolynomiallyBounded (fun n => (advice n).length) ∧
        ∃ B ∈ C (encProd encBits enc), ∀ a, a ∈ A ↔ (advice (enc a).length, a) ∈ B :=
  Iff.rfl

/-- `C / poly` is the union of `C / length` over all polynomially bounded exact advice schedules. -/
theorem mem_WithPolyAdvice_iff_exists_mem_WithAdvice :
    A ∈ WithPolyAdvice C enc ↔
      ∃ length : ℕ → ℕ, PolynomiallyBounded length ∧ A ∈ WithAdvice C enc length :=
  ⟨fun ⟨advice, hpoly, B, hB, hA⟩ =>
      ⟨fun n => (advice n).length, hpoly, advice, fun _ => rfl, B, hB, hA⟩,
    fun ⟨_, hpoly, advice, hlen, B, hB, hA⟩ =>
      ⟨advice, by simpa only [hlen] using hpoly, B, hB, hA⟩⟩

/-- Every exact polynomially bounded advice schedule lies in `WithPolyAdvice`. -/
theorem WithAdvice_subset_WithPolyAdvice (hpoly : PolynomiallyBounded length) :
    WithAdvice C enc length ⊆ WithPolyAdvice C enc :=
  fun _ hA => mem_WithPolyAdvice_iff_exists_mem_WithAdvice.mpr ⟨length, hpoly, hA⟩

/-- `WithAdvice` is monotone in the underlying complexity class. -/
theorem WithAdvice.mono_class (hCD : C (encProd encBits enc) ⊆ D (encProd encBits enc)) :
    WithAdvice C enc length ⊆ WithAdvice D enc length := by
  rintro A ⟨advice, hlen, B, hB, hA⟩
  exact ⟨advice, hlen, B, hCD hB, hA⟩

/-- `WithPolyAdvice` is monotone in the underlying complexity class. -/
theorem WithPolyAdvice.mono_class (hCD : C (encProd encBits enc) ⊆ D (encProd encBits enc)) :
    WithPolyAdvice C enc ⊆ WithPolyAdvice D enc := by
  rintro A ⟨advice, hpoly, B, hB, hA⟩
  exact ⟨advice, hpoly, B, hCD hB, hA⟩

/-- Complement closure lifts from `C (encProd encBits enc)` to `WithAdvice C enc length`. -/
theorem compl_mem_WithAdvice (hcompl : ∀ B ∈ C (encProd encBits enc), Bᶜ ∈ C (encProd encBits enc))
    (hA : A ∈ WithAdvice C enc length) : Aᶜ ∈ WithAdvice C enc length := by
  obtain ⟨advice, hlen, B, hB, hmem⟩ := hA
  exact ⟨advice, hlen, Bᶜ, hcompl B hB, fun a => not_congr (hmem a)⟩

/-- Complement closure lifts from `C (encProd encBits enc)` to `WithPolyAdvice C enc`. -/
theorem compl_mem_WithPolyAdvice
    (hcompl : ∀ B ∈ C (encProd encBits enc), Bᶜ ∈ C (encProd encBits enc))
    (hA : A ∈ WithPolyAdvice C enc) : Aᶜ ∈ WithPolyAdvice C enc := by
  obtain ⟨advice, hpoly, B, hB, hmem⟩ := hA
  exact ⟨advice, hpoly, Bᶜ, hcompl B hB, fun a => not_congr (hmem a)⟩

/-- Any class closed under ignoring a framed advice component (`Prod.snd ⁻¹' ·`) embeds into
`WithAdvice C enc length` for every advice length `length`. -/
theorem subset_WithAdvice {C : ∀ {β : Type u}, (β ↪ List Bool) → Set (Set β)}
    (length : ℕ → ℕ)
    (hsnd : ∀ A ∈ C enc, Prod.snd ⁻¹' A ∈ C (encProd encBits enc)) :
    C enc ⊆ WithAdvice C enc length := fun _ hA =>
  ⟨fun n => List.replicate (length n) false, fun _ => List.length_replicate,
    Prod.snd ⁻¹' _, hsnd _ hA, fun _ => Iff.rfl⟩

/-- Any class closed under ignoring a framed advice component embeds into `WithPolyAdvice C enc`. -/
theorem subset_WithPolyAdvice {C : ∀ {β : Type u}, (β ↪ List Bool) → Set (Set β)}
    (hsnd : ∀ A ∈ C enc, Prod.snd ⁻¹' A ∈ C (encProd encBits enc)) :
    C enc ⊆ WithPolyAdvice C enc :=
  (subset_WithAdvice (fun _ => 0) hsnd).trans
    (WithAdvice_subset_WithPolyAdvice (PolynomiallyBounded.const 0))

/-- Zero advice recovers `C enc` whenever `C` is closed under ignoring advice (`Prod.snd ⁻¹' ·`)
and pairing with the empty advice string (`(fun a => ([], a)) ⁻¹' ·`). -/
theorem WithAdvice_zero_eq {C : ∀ {β : Type u}, (β ↪ List Bool) → Set (Set β)}
    (hsnd : ∀ A ∈ C enc, Prod.snd ⁻¹' A ∈ C (encProd encBits enc))
    (hnil : ∀ B ∈ C (encProd encBits enc), (fun a => (([] : List Bool), a)) ⁻¹' B ∈ C enc) :
    WithAdvice C enc (fun _ => 0) = C enc := by
  refine Set.Subset.antisymm ?_ (subset_WithAdvice (fun _ => 0) hsnd)
  rintro A ⟨advice, hlen, B, hB, hA⟩
  have heq : A = (fun a => (([] : List Bool), a)) ⁻¹' B := by
    ext a
    have hempty : advice (enc a).length = [] := List.length_eq_zero_iff.mp (hlen (enc a).length)
    simpa only [Set.mem_preimage, hempty] using hA a
  exact heq ▸ hnil B hB

/-- General monotonicity `WithAdvice C enc f ⊆ WithAdvice C enc g` (`f ≤ g`) whenever
`C (encProd encBits enc)` is closed under truncating the advice coordinate to `f (enc a).length`. -/
theorem WithAdvice.mono_of_pullback {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n)
    (hpull : ∀ B ∈ C (encProd encBits enc),
      (fun p : List Bool × α => (p.1.take (f (enc p.2).length), p.2)) ⁻¹' B ∈
        C (encProd encBits enc)) :
    WithAdvice C enc f ⊆ WithAdvice C enc g := by
  rintro A ⟨adv, hlen, B, hB, hmem⟩
  refine ⟨fun n => adv n ++ List.replicate (g n - f n) false, fun n => ?_,
    (fun p : List Bool × α => (p.1.take (f (enc p.2).length), p.2)) ⁻¹' B, hpull B hB,
    fun a => ?_⟩
  · simp only [List.length_append, hlen n, List.length_replicate]
    have := hfg n
    omega
  · simp only [Set.mem_preimage]
    rw [List.take_append_of_le_length (by rw [hlen]), List.take_of_length_le (by rw [hlen])]
    exact hmem a

end Generic

/-! ### 2. Polynomial time with advice (`WithAdvice P` and `PWithAdvice`) -/

/-- Polynomial time with an arbitrary advice family of exact length `length n` bits at length `n`
on bit languages (`WithAdvice P encBits length`). The decider reads the framed advice/input pair;
the advice family need not be computable. -/
@[expose] def PWithAdvice (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  WithAdvice P encBits length

/-- `PWithAdvice length` is `WithAdvice P encBits length`. -/
theorem PWithAdvice_eq_WithAdvice (length : ℕ → ℕ) :
    PWithAdvice length = WithAdvice P encBits length :=
  rfl

section PAdviceAPI

universe u

/-- A polynomial-time decider on any encoding `enc` may ignore advice of any specified length. -/
theorem P_subset_WithAdvice {α : Type} (enc : α ↪ List Bool) (length : ℕ → ℕ) :
    P enc ⊆ WithAdvice P enc length :=
  subset_WithAdvice length fun _ ⟨v, hv, hvA⟩ =>
    ⟨fun p => v p.2, hv.comp (ComputableInPolyTime.snd encBits enc), fun p => hvA p.2⟩

/-- Zero advice recovers ordinary polynomial time `P enc` for every encoding `enc`. -/
@[simp, scoped grind =] theorem WithAdvice_P_zero_eq {α : Type} (enc : α ↪ List Bool) :
    WithAdvice P enc (fun _ => 0) = P enc :=
  WithAdvice_zero_eq
    (fun _ ⟨v, hv, hvA⟩ =>
      ⟨fun p => v p.2, hv.comp (ComputableInPolyTime.snd encBits enc), fun p => hvA p.2⟩)
    (fun _ ⟨v, hv, hvB⟩ =>
      ⟨fun a => v ([], a),
        hv.comp ((ComputableInPolyTime.const ([] : List Bool)).prod ComputableInPolyTime.id'),
        fun a => hvB ([], a)⟩)

/-- `P enc ⊆ WithPolyAdvice P enc` for every encoding `enc`. -/
theorem P_subset_WithPolyAdvice {α : Type} (enc : α ↪ List Bool) :
    P enc ⊆ WithPolyAdvice P enc :=
  (P_subset_WithAdvice enc (fun _ => 0)).trans
    (WithAdvice_subset_WithPolyAdvice (PolynomiallyBounded.const 0))

/-- `WithAdvice P enc length` is closed under complement. -/
theorem compl_mem_WithAdvice_P {α : Type u} {enc : α ↪ List Bool} {length : ℕ → ℕ} {A : Set α}
    (h : A ∈ WithAdvice P enc length) : Aᶜ ∈ WithAdvice P enc length :=
  compl_mem_WithAdvice (fun _ hB => compl_mem_P hB) h

/-- `WithPolyAdvice P enc` is closed under complement. -/
theorem compl_mem_WithPolyAdvice_P {α : Type u} {enc : α ↪ List Bool} {A : Set α}
    (h : A ∈ WithPolyAdvice P enc) : Aᶜ ∈ WithPolyAdvice P enc :=
  compl_mem_WithPolyAdvice (fun _ hB => compl_mem_P hB) h

/-- Monotonicity of `WithAdvice P enc` when the smaller advice length is computable in polynomial
time from the encoded input length in unary: pad with `false` bits and truncate back to
`f (enc a).length` before running the original decider. -/
theorem WithAdvice_P_mono {α : Type} (enc : α ↪ List Bool) {f g : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) (hfg : ∀ n, f n ≤ g n) :
    WithAdvice P enc f ⊆ WithAdvice P enc g :=
  WithAdvice.mono_of_pullback hfg fun _ ⟨v, hv, hvB⟩ =>
    ⟨fun p => v (p.1.take (f (enc p.2).length), p.2), by polytime, fun _ => hvB _⟩

/-- A polynomial-time decider on bit languages may ignore advice of any specified length. -/
theorem P_subset_PWithAdvice (length : ℕ → ℕ) : P encBits ⊆ PWithAdvice length :=
  P_subset_WithAdvice encBits length

/-- Zero advice is exactly ordinary polynomial time on bit languages. -/
@[simp, scoped grind =] theorem PWithAdvice_zero_eq_P : PWithAdvice (fun _ => 0) = P encBits :=
  WithAdvice_P_zero_eq encBits

/-- Monotonicity in the advice length when the smaller advice length is computable in polynomial
time from the input length in unary: pad each advice string with `false` bits and truncate back to
`f x.length` before running the original decider. -/
theorem PWithAdvice.mono {f g : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) (hfg : ∀ n, f n ≤ g n) :
    PWithAdvice f ⊆ PWithAdvice g :=
  WithAdvice_P_mono encBits hf hfg

end PAdviceAPI

/-! ### 3. Input-length-clocked polynomial-time advice and exact regime bridge -/

section InputClocked

/-- Deterministic prefix locality for `MultiTapeTM`: two configurations whose inputs agree on the
first `m` symbols (`m ≤ input₁.length`, `m ≤ input₂.length`) and whose input heads satisfy
`inputPos.val + fuel ≤ m + 1` stay synchronized for `fuel` steps (in particular, producing the
same `state` and `output`). -/
private theorem tm_runFrom_eq_of_prefix_agree {k : ℕ} {Symbol State : Type*}
    (tm : MultiTapeTM k Symbol State) {input₁ input₂ : List Symbol} {m : ℕ}
    (hm₁ : m ≤ input₁.length) (hm₂ : m ≤ input₂.length)
    (hagree : ∀ j < m, input₁[j]? = input₂[j]?) (fuel : ℕ)
    (cfg₁ : Cfg k Symbol State input₁) (cfg₂ : Cfg k Symbol State input₂)
    (hstate : cfg₁.state = cfg₂.state)
    (hpos : cfg₁.inputPos.val = cfg₂.inputPos.val)
    (hwork : cfg₁.workTapes = cfg₂.workTapes)
    (hworkPos : cfg₁.workTapePos = cfg₂.workTapePos)
    (hout : cfg₁.output = cfg₂.output)
    (hbound : cfg₁.inputPos.val + fuel ≤ m + 1) :
    (tm.runFrom cfg₁ fuel).state = (tm.runFrom cfg₂ fuel).state ∧
      (tm.runFrom cfg₁ fuel).output = (tm.runFrom cfg₂ fuel).output := by
  induction fuel generalizing cfg₁ cfg₂ with
  | zero => exact ⟨hstate, hout⟩
  | succ fuel ih =>
    simp only [MultiTapeTM.runFrom, Function.iterate_succ_apply]
    cases hs₁ : cfg₁.state with
    | none =>
      have hs₂ : cfg₂.state = none := hstate ▸ hs₁
      rw [MultiTapeTM.step_of_halt hs₁, MultiTapeTM.step_of_halt hs₂]
      exact ih cfg₁ cfg₂ hstate hpos hwork hworkPos hout (by omega)
    | some state =>
      have hs₂ : cfg₂.state = some state := hstate ▸ hs₁
      have hsym : cfg₁.inputSymbol = cfg₂.inputSymbol := by
        rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, ← hpos, inputAt, inputAt]
        split_ifs
        · rfl
        · exact hagree _ (by omega)
      have hworkSym : cfg₁.workTapeSymbols = cfg₂.workTapeSymbols :=
        funext fun _ => by simp [Cfg.workTapeSymbols, hwork, hworkPos]
      rw [MultiTapeTM.step_of_state hs₁, MultiTapeTM.step_of_state hs₂, hsym, hworkSym]
      set act := tm.tr state cfg₂.inputSymbol cfg₂.workTapeSymbols
      have hmove₁ := val_moveInputPos_eq cfg₁.inputPos act.inputTape
      have hmove₂ := val_moveInputPos_eq cfg₂.inputPos act.inputTape
      have hcast : (act.inputTape.cast : ℤ) = -1 ∨ (act.inputTape.cast : ℤ) = 0 ∨
          (act.inputTape.cast : ℤ) = 1 := by
        rcases act.inputTape with _ | _ | _ <;> simp [SignType.cast]
      exact ih (act.apply cfg₁) (act.apply cfg₂) rfl
        (by simp only [Action.apply_inputPos]; omega)
        (funext fun _ => by simp [Action.apply_workTapes, hwork, hworkPos])
        (funext fun _ => by simp [Action.apply_workTapePos, hworkPos])
        (by simp [Action.apply_output, hout])
        (by simp only [Action.apply_inputPos]; omega)

/-- A deterministic `MultiTapeTM` run of `fuel` steps on `u ++ v` produces the exact same output as
on `u ++ v.take m` whenever `fuel ≤ m`. -/
private theorem tm_output_runFrom_append_take_of_le {k : ℕ} {Symbol State : Type*}
    (tm : MultiTapeTM k Symbol State) {fuel m : ℕ} (hm : fuel ≤ m) (u v : List Symbol) :
    (tm.runFrom (tm.initCfg (u ++ v.take m)) fuel).output =
      (tm.runFrom (tm.initCfg (u ++ v)) fuel).output := by
  rcases le_or_gt v.length m with hlen | hlen
  · rw [List.take_of_length_le hlen]
  · have htake : (u ++ v).take (u.length + m) = u ++ v.take m := by
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    have hlen₁ : u.length + m ≤ (u ++ v.take m).length := by
      simp [List.length_take_of_le hlen.le]
    have hlen₂ : u.length + m ≤ (u ++ v).length := by
      simp only [List.length_append]; omega
    exact (tm_runFrom_eq_of_prefix_agree tm hlen₁ hlen₂
      (fun j hj => by rw [← htake, List.getElem?_take_of_lt hj]) fuel
      (tm.initCfg (u ++ v.take m)) (tm.initCfg (u ++ v))
      rfl (by simp [MultiTapeNTM.initCfg, Cfg.init]) rfl rfl rfl
      (by simp [MultiTapeNTM.initCfg, Cfg.init]; omega)).2

/-- Prefix locality for a function `v : α × List Bool → Bool` computed on `encProd enc encBits`
within time `t (enc p.1).length`: whenever `t (enc a).length ≤ m`,
`v (a, raw.take m) = v (a, raw)`. -/
private theorem inputClocked_eq_take_of_le {α : Type*} {enc : α ↪ List Bool}
    {v : α × List Bool → Bool} {t s : ℕ → ℕ}
    (hv : ComputableInTimeAndSpace v (encProd enc encBits) encBool
      (fun p => t (enc p.1).length) (fun p => s (enc p.1).length))
    (a : α) (raw : List Bool) {m : ℕ} (hm : t (enc a).length ≤ m) :
    v (a, raw.take m) = v (a, raw) := by
  obtain ⟨k, State, _, tm, htm⟩ := hv
  have h1 := (htm (a, raw.take m)).runFrom_of_le (le_refl (t (enc a).length))
  have h2 := (htm (a, raw)).runFrom_of_le (le_refl (t (enc a).length))
  have hout : (tm.runFrom (tm.initCfg (encProd enc encBits (a, raw.take m)))
        (t (enc a).length)).output =
      (tm.runFrom (tm.initCfg (encProd enc encBits (a, raw)))
        (t (enc a).length)).output :=
    tm_output_runFrom_append_take_of_le tm hm (delimit (enc a)) raw
  rw [h1.2, h2.2] at hout
  exact encBool.injective hout

/-- Any function `v : α × List Bool → Bool` computed on `encProd enc encBits` in time and space
polynomially bounded in `(enc p.1).length` is
`ComputableInPolyTime v (encProd enc encBits) encBool`. -/
private theorem computableInPolyTime_of_inputClocked {α : Type*} {enc : α ↪ List Bool}
    {v : α × List Bool → Bool} {t s : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hv : ComputableInTimeAndSpace v (encProd enc encBits) encBool
      (fun p => t (enc p.1).length) (fun p => s (enc p.1).length)) :
    ComputableInPolyTime v (encProd enc encBits) encBool := by
  obtain ⟨ct, dt, ht_le⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs, ds, hs_le⟩ := polynomiallyBounded_iff_le.mp hs
  refine ⟨fun n => ct * (n + 1) ^ dt, fun n => cs * (n + 1) ^ ds, by fun_prop, by fun_prop,
    hv.mono (fun p => ?_) (fun p => ?_)⟩
  · exact (ht_le (enc p.1).length).trans <|
      Nat.mul_le_mul_left ct (Nat.pow_le_pow_left
        (Nat.add_le_add_right (length_le_encProd_left enc encBits p) 1) dt)
  · exact (hs_le (enc p.1).length).trans <|
      Nat.mul_le_mul_left cs (Nat.pow_le_pow_left
        (Nat.add_le_add_right (length_le_encProd_left enc encBits p) 1) ds)

/-- Input-length-clocked polynomial time with exact advice length `length : ℕ → ℕ`: a problem
`A : Set α` lies in `PWithInputClockedAdvice enc length` when there exist an arbitrary advice
family `advice : ℕ → List Bool` of exact length `length n` and a deterministic decider
`v : α × List Bool → Bool` computed on the input-first encoding
`encProd enc encBits (a, raw) = delimit (enc a) ++ raw` in time and space bounded by polynomials
in `(enc a).length` alone (completely independent of `raw.length` and `length (enc a).length`),
such that `a ∈ A ↔ v (a, advice (enc a).length) = true`.

For `PolynomiallyBounded length`, this coincides with `WithAdvice P enc length`
(`WithAdvice_P_eq_PWithInputClockedAdvice`). For superpolynomial `length`, sequential prefix
locality collapses `PWithInputClockedAdvice enc length` into `WithPolyAdvice P enc`
(`PWithInputClockedAdvice_subset_WithPolyAdvice`,
`PWithInputClockedAdvice_eq_WithPolyAdvice_of_superpoly`). -/
@[expose] def PWithInputClockedAdvice {α : Type*} (enc : α ↪ List Bool) (length : ℕ → ℕ) :
    Set (Set α) :=
  {A | ∃ advice : ℕ → List Bool, (∀ n, (advice n).length = length n) ∧
    ∃ (v : α × List Bool → Bool) (t s : ℕ → ℕ),
      PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      ComputableInTimeAndSpace v (encProd enc encBits) encBool
        (fun p => t (enc p.1).length) (fun p => s (enc p.1).length) ∧
      ∀ a, a ∈ A ↔ v (a, advice (enc a).length) = true}

/-- Input-length-clocked polynomial-time advice is unconditionally contained in pair-input
`WithAdvice P`, for every advice length function `length : ℕ → ℕ`. -/
theorem PWithInputClockedAdvice_subset_WithAdvice {α : Type} (enc : α ↪ List Bool)
    (length : ℕ → ℕ) :
    PWithInputClockedAdvice enc length ⊆ WithAdvice P enc length := by
  rintro A ⟨adv, hadv, v, t, s, ht, hs, hv, hA⟩
  have hv_pt : ComputableInPolyTime v (encProd enc encBits) encBool :=
    computableInPolyTime_of_inputClocked ht hs hv
  have hswap : ComputableInPolyTime (fun p : List Bool × α => (p.2, p.1))
      (encProd encBits enc) (encProd enc encBits) :=
    (ComputableInPolyTime.snd encBits enc).prod (ComputableInPolyTime.fst encBits enc)
  exact ⟨adv, hadv, {p | v (p.2, p.1) = true}, ⟨fun p => v (p.2, p.1), hv_pt.comp hswap,
    fun _ => Iff.rfl⟩, hA⟩

/-- **Exact equivalence in the polynomial-advice regime:** whenever `PolynomiallyBounded length`,
pair-input `WithAdvice P enc length` (clocked in `poly(|enc a| + length |enc a|)`) coincides
identically with strict input-length-clocked `PWithInputClockedAdvice enc length` (clocked in
`poly(|enc a|)`). -/
theorem WithAdvice_P_eq_PWithInputClockedAdvice {α : Type} (enc : α ↪ List Bool)
    {length : ℕ → ℕ} (hlen : PolynomiallyBounded length) :
    WithAdvice P enc length = PWithInputClockedAdvice enc length := by
  refine Set.Subset.antisymm ?_ (PWithInputClockedAdvice_subset_WithAdvice enc length)
  rintro A ⟨adv, hadv, B, ⟨v, hv, hvB⟩, hA⟩
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hlen
  let cap : α → ℕ := fun a => c * ((enc a).length + 1) ^ d
  have hcap : ComputableInPolyTime cap enc encUnary := by polytime [cap]
  let v' : α × List Bool → Bool := fun p => v (p.2.take (cap p.1 + 1), p.1)
  have hv' : ComputableInPolyTime v' (encProd enc encBits) encBool := by polytime [v']
  obtain ⟨k, State, hfin, tm, t, s, ht, hs, htm⟩ :=
    computableInTimeAndSpace_boundedPrefix hcap hv' fun a raw => by
      simp only [v', List.take_take, Nat.min_self]
  refine ⟨adv, hadv, v', t, s, ht, hs, ⟨k, State, hfin, tm, htm⟩, fun a => ?_⟩
  have htake : (adv (enc a).length).take (cap a + 1) = adv (enc a).length :=
    List.take_of_length_le <| by
      rw [hadv (enc a).length]
      exact (hcd (enc a).length).trans (Nat.le_succ _)
  simpa only [v', htake, ← hvB] using hA a

/-- **Bit-language specialization of the polynomial-advice regime equivalence:** for every
`PolynomiallyBounded length`, `PWithAdvice length` coincides identically with
`PWithInputClockedAdvice encBits length`. -/
theorem PWithAdvice_eq_PWithInputClockedAdvice {length : ℕ → ℕ}
    (hlen : PolynomiallyBounded length) :
    PWithAdvice length = PWithInputClockedAdvice encBits length :=
  WithAdvice_P_eq_PWithInputClockedAdvice encBits hlen

/-- Every problem in `P enc` belongs to `PWithInputClockedAdvice enc length` for every
(even superpolynomial) `length : ℕ → ℕ`. -/
theorem P_subset_PWithInputClockedAdvice {α : Type} (enc : α ↪ List Bool) (length : ℕ → ℕ) :
    P enc ⊆ PWithInputClockedAdvice enc length := by
  rintro A ⟨v, hv, hvA⟩
  let v' : α × List Bool → Bool := fun p => v p.1
  have hv' : ComputableInPolyTime v' (encProd enc encBits) encBool :=
    hv.comp (ComputableInPolyTime.fst enc encBits)
  obtain ⟨k, State, hfin, tm, t, s, ht, hs, htm⟩ :=
    computableInTimeAndSpace_boundedPrefix (cap := fun _ : α => 0) (.const 0) hv' fun _ _ => rfl
  exact ⟨fun n => List.replicate (length n) false, fun _ => List.length_replicate,
    v', t, s, ht, hs, ⟨k, State, hfin, tm, htm⟩, hvA⟩

/-- Zero input-length-clocked advice recovers `P enc`. -/
@[simp, scoped grind =] theorem PWithInputClockedAdvice_zero_eq_P {α : Type} (enc : α ↪ List Bool) :
    PWithInputClockedAdvice enc (fun _ => 0) = P enc := by
  rw [← WithAdvice_P_eq_PWithInputClockedAdvice enc (PolynomiallyBounded.const 0),
    WithAdvice_P_zero_eq]

/-- **Sequential prefix collapse:** for *every* `length : ℕ → ℕ` (including superpolynomial
schedules such as `2 ^ n`), an input-length-clocked sequential multi-tape TM can inspect at most
a `poly(|enc a|)`-bit prefix of the advice, so `PWithInputClockedAdvice enc length` always lies
inside `WithPolyAdvice P enc`. -/
theorem PWithInputClockedAdvice_subset_WithPolyAdvice {α : Type} (enc : α ↪ List Bool)
    (length : ℕ → ℕ) :
    PWithInputClockedAdvice enc length ⊆ WithPolyAdvice P enc := by
  rintro A ⟨adv, -, v, t, s, ht, hs, hv, hA⟩
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp ht
  have hv_pt : ComputableInPolyTime v (encProd enc encBits) encBool :=
    computableInPolyTime_of_inputClocked ht hs hv
  have hswap : ComputableInPolyTime (fun p : List Bool × α => (p.2, p.1))
      (encProd encBits enc) (encProd enc encBits) :=
    (ComputableInPolyTime.snd encBits enc).prod (ComputableInPolyTime.fst encBits enc)
  refine ⟨fun n => (adv n).take (c * (n + 1) ^ d), ?_,
    {p | v (p.2, p.1) = true}, ⟨fun p => v (p.2, p.1), hv_pt.comp hswap, fun _ => Iff.rfl⟩,
    fun a => ?_⟩
  · exact PolynomiallyBounded.mono_of_le (g := fun n => c * (n + 1) ^ d) (by fun_prop) fun n =>
      List.length_take_le _ _
  · simpa only [Set.mem_ofPred_eq, inputClocked_eq_take_of_le hv a (adv (enc a).length)
      (hcd (enc a).length)] using hA a

/-- **Exact superpolynomial collapse:** whenever `length` eventually dominates every polynomial,
sequential input-length-clocked advice `PWithInputClockedAdvice enc length` equals
`WithPolyAdvice P enc` (`P/poly` on `enc`). -/
theorem PWithInputClockedAdvice_eq_WithPolyAdvice_of_superpoly {α : Type} (enc : α ↪ List Bool)
    {length : ℕ → ℕ}
    (hsuper : ∀ p : ℕ → ℕ, PolynomiallyBounded p → ∃ N, ∀ n ≥ N, p n ≤ length n) :
    PWithInputClockedAdvice enc length = WithPolyAdvice P enc := by
  refine Set.Subset.antisymm (PWithInputClockedAdvice_subset_WithPolyAdvice enc length) ?_
  rintro A ⟨adv, hadv_poly, B, ⟨v, hv, hvB⟩, hA⟩
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hadv_poly
  let capFun : ℕ → ℕ := fun n => 2 * (c * (n + 1) ^ d) + 1
  obtain ⟨N, hN⟩ := hsuper capFun (by dsimp only [capFun]; fun_prop)
  have hF_fin : ({a : α | (enc a).length < N ∧ a ∈ A}).Finite := by
    have hwords : ({w : List Bool | w.length < N}).Finite := by
      have hsub : {w : List Bool | w.length < N} =
          ⋃ k ∈ {k : ℕ | k < N}, {w : List Bool | w.length = k} := by
        ext w; simp
      rw [hsub]
      exact (Set.finite_lt_nat N).biUnion fun k _ => List.finite_length_eq Bool k
    exact (hwords.preimage_embedding enc).subset fun _ ha => ha.1
  obtain ⟨fF, hfF, hfF_spec⟩ := hF_fin.mem_P (enc := enc)
  let cap : α → ℕ := fun a => capFun (enc a).length
  have hcap : ComputableInPolyTime cap enc encUnary := by polytime [cap, capFun]
  let v' : α × List Bool → Bool := fun p =>
    if (enc p.1).length < N then fF p.1 else v (undelimit (p.2.take (cap p.1 + 1)), p.1)
  have hv' : ComputableInPolyTime v' (encProd enc encBits) encBool := by
    have hlt : ComputableInPolyTime (fun p : α × List Bool => decide ((enc p.1).length < N))
        (encProd enc encBits) encBool := by polytime
    have hfF' : ComputableInPolyTime (fun p : α × List Bool => fF p.1)
        (encProd enc encBits) encBool :=
      hfF.comp (ComputableInPolyTime.fst enc encBits)
    have hmain : ComputableInPolyTime
        (fun p : α × List Bool => v (undelimit (p.2.take (cap p.1 + 1)), p.1))
        (encProd enc encBits) encBool := by polytime
    have hite := hlt.ite' hfF' hmain
    simpa only [v', decide_eq_true_eq] using hite
  obtain ⟨k, State, hfin, tm, t, s, ht, hs, htm⟩ :=
    computableInTimeAndSpace_boundedPrefix hcap hv' fun a raw => by
      simp only [v', List.take_take, Nat.min_self]
  let adv' : ℕ → List Bool := fun n =>
    if N ≤ n then
      delimit (adv n) ++ List.replicate (length n - (delimit (adv n)).length) false
    else List.replicate (length n) false
  refine ⟨adv', fun n => ?_, v', t, s, ht, hs, ⟨k, State, hfin, tm, htm⟩, fun a => ?_⟩
  · dsimp only [adv']
    split_ifs with hn
    · have hdelim : (delimit (adv n)).length ≤ length n := by
        rw [length_delimit]
        exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hcd n)) 1).trans (hN n hn)
      simp only [List.length_append, List.length_replicate]
      omega
    · exact List.length_replicate
  · dsimp only [v']
    by_cases hlt : (enc a).length < N
    · simp only [↓reduceIte, ← hfF_spec a, Set.mem_ofPred_eq, hlt, true_and]
    · have hge : N ≤ (enc a).length := Nat.le_of_not_lt hlt
      have hdelim_le : (delimit (adv (enc a).length)).length ≤ cap a + 1 := by
        rw [length_delimit]
        dsimp only [cap, capFun]
        have := hcd (enc a).length
        omega
      have hadv_eq : adv' (enc a).length =
          delimit (adv (enc a).length) ++
            List.replicate (length (enc a).length - (delimit (adv (enc a).length)).length) false :=
        ite_eq_left hge
      have htake : (adv' (enc a).length).take (cap a + 1) =
          delimit (adv (enc a).length) ++
            (List.replicate (length (enc a).length - (delimit (adv (enc a).length)).length)
              false).take (cap a + 1 - (delimit (adv (enc a).length)).length) := by
        rw [hadv_eq, List.take_append, List.take_of_length_le hdelim_le]
      simp only [hlt, ↓reduceIte, htake, undelimit_delimit_append, ← hvB]
      exact hA a

/-- **No superpolynomial dummy-advice inflation for `PWithInputClockedAdvice`:** if a problem
`A : Set α` is decided by an input-length-clocked polynomial-time advice decider using
zero-information all-`false` advice of any superpolynomial length `length`, then `A ∈ P enc`. -/
theorem mem_P_of_PWithInputClockedAdvice_zeroAdvice {α : Type} {enc : α ↪ List Bool}
    {length : ℕ → ℕ} {A : Set α}
    (hsuper : ∀ p : ℕ → ℕ, PolynomiallyBounded p → ∃ N, ∀ n ≥ N, p n ≤ length n)
    (v : α × List Bool → Bool) (t s : ℕ → ℕ)
    (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hv : ComputableInTimeAndSpace v (encProd enc encBits) encBool
      (fun p => t (enc p.1).length) (fun p => s (enc p.1).length))
    (hA : ∀ a, a ∈ A ↔ v (a, List.replicate (length (enc a).length) false) = true) :
    A ∈ P enc := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp ht
  let B : ℕ → ℕ := fun n => c * (n + 1) ^ d
  obtain ⟨N, hN⟩ := hsuper B (by dsimp only [B]; fun_prop)
  have hF_fin : ({a : α | (enc a).length < N ∧ a ∈ A}).Finite := by
    have hwords : ({w : List Bool | w.length < N}).Finite := by
      have hsub : {w : List Bool | w.length < N} =
          ⋃ k ∈ {k : ℕ | k < N}, {w : List Bool | w.length = k} := by
        ext w; simp
      rw [hsub]
      exact (Set.finite_lt_nat N).biUnion fun k _ => List.finite_length_eq Bool k
    exact (hwords.preimage_embedding enc).subset fun _ ha => ha.1
  obtain ⟨fF, hfF, hfF_spec⟩ := hF_fin.mem_P (enc := enc)
  have hv_pt : ComputableInPolyTime v (encProd enc encBits) encBool :=
    computableInPolyTime_of_inputClocked ht hs hv
  let dec : α → Bool := fun a =>
    if (enc a).length < N then fF a else v (a, List.replicate (B (enc a).length) false)
  have hdec : ComputableInPolyTime dec enc encBool := by
    have hlt : ComputableInPolyTime (fun a : α => decide ((enc a).length < N)) enc encBool := by
      polytime
    have hmain : ComputableInPolyTime
        (fun a : α => v (a, List.replicate (B (enc a).length) false)) enc encBool := by
      polytime [B]
    have hite := hlt.ite' hfF hmain
    simpa only [dec, decide_eq_true_eq] using hite
  refine ⟨dec, hdec, fun a => ?_⟩
  dsimp only [dec]
  by_cases hlt : (enc a).length < N
  · simp only [↓reduceIte, ← hfF_spec a, Set.mem_ofPred_eq, hlt, true_and]
  · have hge : B (enc a).length ≤ length (enc a).length := hN _ (Nat.le_of_not_lt hlt)
    have htake : (List.replicate (length (enc a).length) false).take (B (enc a).length) =
        List.replicate (B (enc a).length) false := by
      rw [List.take_replicate, Nat.min_eq_left hge]
    simp only [hlt, ↓reduceIte]
    rw [← htake, inputClocked_eq_take_of_le hv a _ (hcd (enc a).length)]
    exact hA a

end InputClocked

end Cslib.Complexity
