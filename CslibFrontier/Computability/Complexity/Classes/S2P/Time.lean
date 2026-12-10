/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.O2P
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo

import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Time-bounded symmetric and oblivious alternation (`S₂TIME`, `O₂TIME`)

This module mirrors `Cslib.Complexity.SigmaTwoTIME` for symmetric alternation (`S₂TIME`) and
oblivious symmetric alternation (`O₂TIME`), and defines the linear-exponential classes `S₂E` and
`O₂E` [Canetti1996], [ChakaravarthyRoy2006], [Li2024], [GajulapalliLiVolkovich2024].

A problem `A` lies in `S2TIME enc t` (respectively `O2TIME enc t`) when a verifier `V`, computable
within linear time and space on the encoded triples `(a, (y, z))`, decides membership for every
certificate length `L ≥ c * t |enc a| + c` via irrefutable YES/NO witnesses `y, z` of length `L`
(depending only on `|enc a|` and `L` in the oblivious class `O2TIME`).

## Main definitions

* `Cslib.Complexity.S2TIME`, `Cslib.Complexity.O2TIME`: time-bounded symmetric and oblivious
  alternation.
* `Cslib.Complexity.S2E`, `Cslib.Complexity.O2E`: linear-exponential symmetric and oblivious
  alternation.

## Main results

* `Cslib.Complexity.mem_S2TIME_of_time_le`, `Cslib.Complexity.mem_O2TIME_of_time_le`: clocking a
  verifier whose time bound is linear once certificates are long enough.
* `Cslib.Complexity.S2TIME_mono`, `Cslib.Complexity.O2TIME_mono`,
  `Cslib.Complexity.O2TIME_subset_S2TIME`, `Cslib.Complexity.S2TIME_subset_SigmaTwoTIME`,
  `Cslib.Complexity.compl_mem_S2TIME_iff`, `Cslib.Complexity.compl_mem_O2TIME_iff`: monotonicity,
  basic inclusions, and complement closure.
* `Cslib.Complexity.mem_S2P_iff_exists_mem_S2TIME`,
  `Cslib.Complexity.mem_O2P_iff_exists_mem_O2TIME`: `S₂P = ⋃ₖ S₂TIME(n ^ k)` and
  `O₂P = ⋃ₖ O₂TIME(n ^ k)`.
* `Cslib.Complexity.O2E_eq_S2E`: `O₂E = S₂E` on bitstrings by packing all `2 ^ n` witnesses at
  input length `n` into a single oblivious witness.
* `Cslib.Complexity.O2TIME_subset_SIZE_sq`: quadratic tableau simulation step
  `O₂TIME(t) ⊆ SIZE(O((t(n) + n + 1) ^ 2))` (weaker than the `O(t log t)` circuit bound of
  [GajulapalliLiVolkovich2024]).

## References

* [R. Canetti, *More on BPP and the polynomial-time hierarchy*][Canetti1996]
* [V. T. Chakaravarthy and S. Roy, *Oblivious Symmetric Alternation*][ChakaravarthyRoy2006]
* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
* [K. Gajulapalli, Z. Li, and I. Volkovich, *Oblivious Complexity Classes Revisited: Lower Bounds
  and Hierarchies*][GajulapalliLiVolkovich2024]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean _root_.Turing _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- Encoding of a padded bit-string pair `(x, N)` (with `N` in unary) paired with two bit-string
certificate blocks `(y, z)`. -/
private abbrev encPaddedCertTriple : (List Bool × ℕ) × (List Bool × List Bool) ↪ List Bool :=
  encProd (encProd encBits encUnary) (encProd encBits encBits)

/-- **Time-bounded symmetric alternation `S₂TIME(t)`**: problems `A` with a verifier `V`,
computable within linear time and space on encoded triples `(a, (y, z))`, and a constant `c` such
that for every certificate length `L ≥ c * t |enc a| + c`, members admit an irrefutable YES
witness `y` of length `L` and non-members admit an irrefutable NO witness `z` of length `L`. -/
@[expose] def S2TIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (V : α × (List Bool × List Bool) → Bool) (c : ℕ),
    ComputableInO V (encCertTriple enc) encBool
      (fun x => (encCertTriple enc x).length)
      (fun x => (encCertTriple enc x).length) ∧
    ∀ a L, c * t (enc a).length + c ≤ L →
      (a ∈ A → ∃ y : List Bool, y.length = L ∧
        ∀ z : List Bool, z.length = L → V (a, (y, z)) = true) ∧
      (a ∉ A → ∃ z : List Bool, z.length = L ∧
        ∀ y : List Bool, y.length = L → V (a, (y, z)) = false)}

/-- **Time-bounded oblivious symmetric alternation `O₂TIME(t)`**: problems `A` with a linear-time
verifier `V` and constant `c` such that for every input length `n` and every certificate length
`L ≥ c * t n + c`, there exist oblivious witnesses `y, z` of length `L` depending only on `n` and
`L` that decide every instance `a` with `|enc a| = n` [GajulapalliLiVolkovich2024]. -/
@[expose] def O2TIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (V : α × (List Bool × List Bool) → Bool) (c : ℕ),
    ComputableInO V (encCertTriple enc) encBool
      (fun x => (encCertTriple enc x).length)
      (fun x => (encCertTriple enc x).length) ∧
    ∀ n L, c * t n + c ≤ L → ∃ y z : List Bool, y.length = L ∧ z.length = L ∧
      ∀ a, (enc a).length = n →
        (a ∈ A → ∀ z' : List Bool, z'.length = L → V (a, (y, z')) = true) ∧
        (a ∉ A → ∀ y' : List Bool, y'.length = L → V (a, (y', z)) = false)}

/-- Linear-exponential symmetric alternation `S₂E = ⋃_c S₂TIME(2 ^ (c * n))` [Li2024]. -/
@[expose] def S2E (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, S2TIME enc (fun n => 2 ^ (c * n))

/-- Linear-exponential oblivious symmetric alternation `O₂E = ⋃_c O₂TIME(2 ^ (c * n))` [Li2024]. -/
@[expose] def O2E (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, O2TIME enc (fun n => 2 ^ (c * n))

/-! ### Clocking, monotonicity, inclusions, and complement closure -/

/-- Membership in `S₂TIME` from a verifier that is linear once the certificates are long enough. -/
theorem mem_S2TIME_of_time_le {A : Set α} {t : ℕ → ℕ}
    {V : α × (List Bool × List Bool) → Bool} {T S : α × (List Bool × List Bool) → ℕ} {c K : ℕ}
    (hV : ComputableInO V (encCertTriple enc) encBool T S)
    (hT : ∀ a L, c * t (enc a).length + c ≤ L → ∀ y z : List Bool, y.length = L →
      z.length = L →
        T (a, (y, z)) ≤ K * (encCertTriple enc (a, (y, z))).length + K)
    (hA : ∀ a L, c * t (enc a).length + c ≤ L →
      (a ∈ A → ∃ y : List Bool, y.length = L ∧
        ∀ z : List Bool, z.length = L → V (a, (y, z)) = true) ∧
      (a ∉ A → ∃ z : List Bool, z.length = L ∧
        ∀ y : List Bool, y.length = L → V (a, (y, z)) = false)) :
    A ∈ S2TIME enc t := by
  obtain ⟨g, hg, hgV⟩ := hV.exists_linear_eq_of_time_le K
  refine ⟨g, c, hg, fun a L hL => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨y, hy, hVy⟩ := (hA a L hL).1 ha
    exact ⟨y, hy, fun z hz => (hgV _ (hT a L hL y z hy hz)).trans (hVy z hz)⟩
  · obtain ⟨z, hz, hVz⟩ := (hA a L hL).2 ha
    exact ⟨z, hz, fun y hy => (hgV _ (hT a L hL y z hy hz)).trans (hVz y hy)⟩

/-- Membership in `O₂TIME` from a verifier that is linear once the certificates are long enough. -/
theorem mem_O2TIME_of_time_le {A : Set α} {t : ℕ → ℕ}
    {V : α × (List Bool × List Bool) → Bool} {T S : α × (List Bool × List Bool) → ℕ} {c K : ℕ}
    (hV : ComputableInO V (encCertTriple enc) encBool T S)
    (hT : ∀ a L, c * t (enc a).length + c ≤ L → ∀ y z : List Bool, y.length = L →
      z.length = L →
        T (a, (y, z)) ≤ K * (encCertTriple enc (a, (y, z))).length + K)
    (hA : ∀ n L, c * t n + c ≤ L → ∃ y z : List Bool, y.length = L ∧ z.length = L ∧
      ∀ a, (enc a).length = n →
        (a ∈ A → ∀ z' : List Bool, z'.length = L → V (a, (y, z')) = true) ∧
        (a ∉ A → ∀ y' : List Bool, y'.length = L → V (a, (y', z)) = false)) :
    A ∈ O2TIME enc t := by
  obtain ⟨g, hg, hgV⟩ := hV.exists_linear_eq_of_time_le K
  refine ⟨g, c, hg, fun n L hL => ?_⟩
  obtain ⟨y, z, hy, hz, hspec⟩ := hA n L hL
  refine ⟨y, z, hy, hz, fun a ha => ⟨fun hmem z' hz' => ?_, fun hnot y' hy' => ?_⟩⟩
  · exact (hgV _ (hT a L (ha ▸ hL) y z' hy hz')).trans ((hspec a ha).1 hmem z' hz')
  · exact (hgV _ (hT a L (ha ▸ hL) y' z hy' hz)).trans ((hspec a ha).2 hnot y' hy')

/-- `S₂TIME` depends on the time bound only up to a multiplicative and additive constant. -/
theorem S2TIME_mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : S2TIME enc t₁ ⊆ S2TIME enc t₂ := by
  rintro A ⟨V, c, hV, hA⟩
  refine ⟨V, c * C + c, hV, fun a L hL => hA a L ?_⟩
  have := Nat.mul_le_mul_left c (h (enc a).length)
  rw [Nat.mul_add, ← Nat.mul_assoc] at this
  rw [Nat.add_mul] at hL
  omega

/-- `S₂TIME` is monotone in the time bound. -/
theorem S2TIME_mono {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    S2TIME enc t₁ ⊆ S2TIME enc t₂ :=
  S2TIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- `O₂TIME` depends on the time bound only up to a multiplicative and additive constant. -/
theorem O2TIME_mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : O2TIME enc t₁ ⊆ O2TIME enc t₂ := by
  rintro A ⟨V, c, hV, hA⟩
  refine ⟨V, c * C + c, hV, fun n L hL => hA n L ?_⟩
  have := Nat.mul_le_mul_left c (h n)
  rw [Nat.mul_add, ← Nat.mul_assoc] at this
  rw [Nat.add_mul] at hL
  omega

/-- `O₂TIME` is monotone in the time bound. -/
theorem O2TIME_mono {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    O2TIME enc t₁ ⊆ O2TIME enc t₂ :=
  O2TIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- **`O₂TIME(t) ⊆ S₂TIME(t)`**. -/
theorem O2TIME_subset_S2TIME {t : ℕ → ℕ} : O2TIME enc t ⊆ S2TIME enc t := by
  rintro A ⟨V, c, hV, hA⟩
  refine ⟨V, c, hV, fun a L hL => ?_⟩
  obtain ⟨y, z, hy, hz, hspec⟩ := hA (enc a).length L hL
  exact ⟨fun ha => ⟨y, hy, (hspec a rfl).1 ha⟩, fun ha => ⟨z, hz, (hspec a rfl).2 ha⟩⟩

/-- **`S₂TIME(t) ⊆ Σ₂TIME(t)`**. -/
theorem S2TIME_subset_SigmaTwoTIME {t : ℕ → ℕ} : S2TIME enc t ⊆ SigmaTwoTIME enc t := by
  rintro A ⟨V, c, hV, hA⟩
  refine mem_SigmaTwoTIME_iff.2 ⟨V, c, hV, fun a L hL => ⟨(hA a L hL).1, fun ⟨y, hy, hVy⟩ => ?_⟩⟩
  by_contra ha
  obtain ⟨z, hz, hVz⟩ := (hA a L hL).2 ha
  exact Bool.false_ne_true ((hVz y hy).symm.trans (hVy z hz))

private theorem computableInO_swapBlocks :
    ComputableInO (fun x : α × (List Bool × List Bool) => (x.1, (x.2.2, x.2.1)))
      (encCertTriple enc) (encCertTriple enc)
      (fun x => (encCertTriple enc x).length) (fun x => (encCertTriple enc x).length) := by
  have hpair := ComputableInO.snd enc (encProd encBits encBits)
  have hy := (ComputableInO.fst encBits encBits).comp_linear hpair
  have hz := (ComputableInO.snd encBits encBits).comp_linear hpair
  exact ((ComputableInO.fst enc (encProd encBits encBits)).prod (hz.prod hy)).mono 4
    (fun _ => by dsimp only [encCertTriple]; omega)
    (fun _ => by dsimp only [encCertTriple]; omega)

private theorem compl_mem_S2TIME {A : Set α} {t : ℕ → ℕ} (hA : A ∈ S2TIME enc t) :
    Aᶜ ∈ S2TIME enc t := by
  obtain ⟨V, c, hV, hS⟩ := hA
  refine ⟨fun x => !V (x.1, (x.2.2, x.2.1)), c,
    (hV.comp_linear computableInO_swapBlocks).not', fun a L hL => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨z, hz, hVz⟩ := (hS a L hL).2 ha
    exact ⟨z, hz, fun y hy => by simp [hVz y hy]⟩
  · rw [Set.mem_compl_iff, not_not] at ha
    obtain ⟨y, hy, hVy⟩ := (hS a L hL).1 ha
    exact ⟨y, hy, fun z hz => by simp [hVy z hz]⟩

/-- `S₂TIME(t)` is closed under complement. -/
theorem compl_mem_S2TIME_iff {A : Set α} {t : ℕ → ℕ} : Aᶜ ∈ S2TIME enc t ↔ A ∈ S2TIME enc t :=
  ⟨fun h => by simpa only [compl_compl] using compl_mem_S2TIME h, compl_mem_S2TIME⟩

private theorem compl_mem_O2TIME {A : Set α} {t : ℕ → ℕ} (hA : A ∈ O2TIME enc t) :
    Aᶜ ∈ O2TIME enc t := by
  obtain ⟨V, c, hV, hO⟩ := hA
  refine ⟨fun x => !V (x.1, (x.2.2, x.2.1)), c,
    (hV.comp_linear computableInO_swapBlocks).not', fun n L hL => ?_⟩
  obtain ⟨y, z, hy, hz, hspec⟩ := hO n L hL
  refine ⟨z, y, hz, hy, fun a ha => ⟨fun hmem y' hy' => ?_, fun hnot z' hz' => ?_⟩⟩
  · simp [(hspec a ha).2 hmem y' hy']
  · rw [Set.mem_compl_iff, not_not] at hnot
    simp [(hspec a ha).1 hnot z' hz']

/-- `O₂TIME(t)` is closed under complement. -/
theorem compl_mem_O2TIME_iff {A : Set α} {t : ℕ → ℕ} : Aᶜ ∈ O2TIME enc t ↔ A ∈ O2TIME enc t :=
  ⟨fun h => by simpa only [compl_compl] using compl_mem_O2TIME h, compl_mem_O2TIME⟩

/-! ### Polynomial-time unions: `S₂P = ⋃ₖ S₂TIME(n ^ k)` and `O₂P = ⋃ₖ O₂TIME(n ^ k)` -/

private theorem computableInPolyTime_splitCert {V : α × (List Bool × List Bool) → Bool}
    (hV : ComputableInO V (encCertTriple enc) encBool
      (fun x => (encCertTriple enc x).length) (fun x => (encCertTriple enc x).length))
    (p : Polynomial ℕ) :
    ComputableInPolyTime (fun x : α × List Bool =>
      V (x.1, (x.2.take (p.eval (enc x.1).length), x.2.drop (p.eval (enc x.1).length))))
      (encProd enc encBits) encBool := by
  have hVp : ComputableInPolyTime V (encCertTriple enc) encBool :=
    hV.computableInPolyTime .self .self
  polytime

/-- **`S₂P = ⋃ₖ S₂TIME(n ^ k)`**. -/
theorem mem_S2P_iff_exists_mem_S2TIME {A : Set α} :
    A ∈ S2P enc ↔ ∃ k, A ∈ S2TIME enc (· ^ k) := by
  constructor
  · rintro ⟨p₁, p₂, V, hV, hS⟩
    obtain ⟨c₀, d₀, _, _, hVcut, hlen, htime⟩ := exists_cutBlocks_computableInO (p₁ := p₁)
      (p₂ := p₂) hV
    refine ⟨d₀, mem_S2TIME_of_time_le (c := c₀ * 2 ^ d₀) (K := 8) hVcut htime fun a L hL => ?_⟩
    have hsum := hlen (enc a).length L hL
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨y₀, hy₀, hVy₀⟩ := (hS a).1 ha
      refine ⟨y₀ ++ List.replicate (L - y₀.length) false, ?_, fun z hz => ?_⟩
      · rw [List.length_append, List.length_replicate]
        omega
      · dsimp only
        rw [List.take_left' hy₀]
        exact hVy₀ _ (by rw [List.length_take, hz, Nat.min_eq_left (by omega)])
    · obtain ⟨z₀, hz₀, hVz₀⟩ := (hS a).2 ha
      refine ⟨z₀ ++ List.replicate (L - z₀.length) false, ?_, fun y hy => ?_⟩
      · rw [List.length_append, List.length_replicate]
        omega
      · dsimp only
        rw [List.take_left' hz₀]
        exact hVz₀ _ (by rw [List.length_take, hy, Nat.min_eq_left (by omega)])
  · rintro ⟨k, V, c, hV, hS⟩
    let p : Polynomial ℕ := Polynomial.C c * Polynomial.X ^ k + Polynomial.C c
    refine ⟨p, p, _, computableInPolyTime_splitCert hV p, fun a => ?_⟩
    obtain ⟨h1, h2⟩ := hS a (p.eval (enc a).length) (by simp [p])
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨y, hy, hVy⟩ := h1 ha
      refine ⟨y, hy, fun z hz => ?_⟩
      dsimp only
      rw [List.take_left' hy, List.drop_left' hy]
      exact hVy z hz
    · obtain ⟨z, hz, hVz⟩ := h2 ha
      refine ⟨z, hz, fun y hy => ?_⟩
      dsimp only
      rw [List.take_left' hy, List.drop_left' hy]
      exact hVz y hy

/-- **`O₂P = ⋃ₖ O₂TIME(n ^ k)`**. -/
theorem mem_O2P_iff_exists_mem_O2TIME {A : Set α} :
    A ∈ O2P enc ↔ ∃ k, A ∈ O2TIME enc (· ^ k) := by
  constructor
  · rintro ⟨p₁, p₂, V, hV, hO⟩
    obtain ⟨c₀, d₀, _, _, hVcut, hlen, htime⟩ := exists_cutBlocks_computableInO (p₁ := p₁)
      (p₂ := p₂) hV
    refine ⟨d₀, mem_O2TIME_of_time_le (c := c₀ * 2 ^ d₀) (K := 8) hVcut htime fun n L hL => ?_⟩
    have hsum := hlen n L hL
    obtain ⟨y₀, z₀, hy₀, hz₀, hspec⟩ := hO n
    refine ⟨y₀ ++ List.replicate (L - y₀.length) false, z₀ ++ List.replicate (L - z₀.length) false,
      by rw [List.length_append, List.length_replicate]; omega,
      by rw [List.length_append, List.length_replicate]; omega,
      fun a ha => ⟨fun hmem z' hz' => ?_, fun hnot y' hy' => ?_⟩⟩
    · dsimp only
      rw [ha, List.take_left' hy₀]
      exact (hspec a ha).1 hmem _ (by rw [List.length_take, hz', Nat.min_eq_left (by omega)])
    · dsimp only
      rw [ha, List.take_left' hz₀]
      exact (hspec a ha).2 hnot _ (by rw [List.length_take, hy', Nat.min_eq_left (by omega)])
  · rintro ⟨k, V, c, hV, hO⟩
    let p : Polynomial ℕ := Polynomial.C c * Polynomial.X ^ k + Polynomial.C c
    refine ⟨p, p, _, computableInPolyTime_splitCert hV p, fun n => ?_⟩
    obtain ⟨y, z, hy, hz, hspec⟩ := hO n (p.eval n) (by simp [p])
    refine ⟨y, z, hy, hz, fun a ha => ⟨fun hmem z' hz' => ?_, fun hnot y' hy' => ?_⟩⟩
    · dsimp only
      rw [ha, List.take_left' hy, List.drop_left' hy]
      exact (hspec a ha).1 hmem z' hz'
    · dsimp only
      rw [ha, List.take_left' hy', List.drop_left' hy']
      exact (hspec a ha).2 hnot y' hy'

/-! ### Padded-verifier bridge to `O₂TIME` -/

/-- Arithmetic domination bound absorbing all polynomial-in-`2 ^ m` clock terms of the padded
`O₂TIME` verifier into a single `C_tot * ((n + 1) ^ dν + (n + 1) ^ D * 2 ^ (D * m))` envelope. -/
private theorem padded_clock_arith_le {cν dν cW dW cW_eval dW_eval cV dV n m w : ℕ}
    (hw : w ≤ cW_eval * (n + 2 ^ m + 1) ^ dW_eval) :
    let D := max (max (dW + 2) (dW_eval + 2)) ((dW_eval + 1) * dV + 2)
    let C_poly := cV * (5 + 3 * cW_eval) ^ dV * 4 ^ ((dW_eval + 1) * dV) +
      cW * 4 ^ dW + cW_eval * 2 ^ dW_eval + 1
    let C_tot := 16 * (cν + C_poly + 4)
    4 * cν * (n + 1) ^ dν + 4 * ((m + 1) * 2 ^ m) + 4 * (cW * (2 * n + 1 + 2 ^ m + 1) ^ dW) +
      4 * w + cV * (4 * n + 2 * 2 ^ m + 3 * w + 6) ^ dV ≤
      C_tot * ((n + 1) ^ dν + (n + 1) ^ D * 2 ^ (D * m)) := by
  intro D C_poly C_tot
  set P := (n + 1) * 2 ^ m
  set B := (n + 1) ^ D * 2 ^ (D * m)
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos m)
  have hpow_le (k : ℕ) (hk : k ≤ D) : P ^ k ≤ B := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm m k]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos n) hk)
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right m hk))
  have hsum : n + 2 ^ m + 1 ≤ 2 * P := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : n + 1 ≤ P := Nat.le_mul_of_pos_right _ h1
    have h3 : 2 ^ m ≤ P := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    omega
  have hw_le : w ≤ cW_eval * 2 ^ dW_eval * P ^ dW_eval :=
    hw.trans ((Nat.mul_le_mul_left cW_eval (Nat.pow_le_pow_left hsum dW_eval)).trans
      (by rw [mul_pow, mul_assoc]))
  have h1 : (m + 1) * 2 ^ m ≤ B := by
    have hm2 : (m + 1) * 2 ^ m ≤ 2 ^ (2 * m) := by
      rw [Nat.two_mul, pow_add]; exact Nat.mul_le_mul_right _ m.lt_two_pow_self
    exact (hm2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right m (by omega)))).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos n)))
  have h2 : cW * (2 * n + 1 + 2 ^ m + 1) ^ dW ≤ cW * 4 ^ dW * B := by
    have ha : 2 * n + 1 + 2 ^ m + 1 ≤ 4 * P := by have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    calc cW * (2 * n + 1 + 2 ^ m + 1) ^ dW ≤ cW * (4 * P) ^ dW :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha dW)
      _ = cW * 4 ^ dW * P ^ dW := by rw [mul_pow]; ring
      _ ≤ cW * 4 ^ dW * B := Nat.mul_le_mul_left _ (hpow_le dW (by omega))
  have h3 : w ≤ cW_eval * 2 ^ dW_eval * B :=
    hw_le.trans (Nat.mul_le_mul_left _ (hpow_le dW_eval (by omega)))
  have h4 : cV * (4 * n + 2 * 2 ^ m + 3 * w + 6) ^ dV ≤
      cV * (5 + 3 * cW_eval) ^ dV * 4 ^ ((dW_eval + 1) * dV) * B := by
    have h4P : 4 * P ≤ 4 ^ (dW_eval + 1) * P ^ (dW_eval + 1) :=
      Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) 4)
        (Nat.le_self_pow (Nat.succ_ne_zero _) P)
    have h24 : 2 ^ dW_eval * P ^ dW_eval ≤ 4 ^ (dW_eval + 1) * P ^ (dW_eval + 1) :=
      Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) dW_eval).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))
        (Nat.pow_le_pow_right hP1 (Nat.le_succ _))
    have hw' : w ≤ cW_eval * (4 ^ (dW_eval + 1) * P ^ (dW_eval + 1)) :=
      hw_le.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h24)
    have hbase : 4 * n + 2 * 2 ^ m + 3 * w + 6 ≤
        (5 + 3 * cW_eval) * (4 ^ (dW_eval + 1) * P ^ (dW_eval + 1)) := by
      have : 4 * n + 2 * 2 ^ m + 6 ≤ 5 * (4 * P) := by omega
      nlinarith
    calc cV * (4 * n + 2 * 2 ^ m + 3 * w + 6) ^ dV
        ≤ cV * ((5 + 3 * cW_eval) * (4 ^ (dW_eval + 1) * P ^ (dW_eval + 1))) ^ dV :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase dV)
      _ = cV * (5 + 3 * cW_eval) ^ dV * 4 ^ ((dW_eval + 1) * dV) * P ^ ((dW_eval + 1) * dV) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ cV * (5 + 3 * cW_eval) ^ dV * 4 ^ ((dW_eval + 1) * dV) * B :=
          Nat.mul_le_mul_left _ (hpow_le _ (by omega))
  have hC_sum : 4 * ((m + 1) * 2 ^ m) + 4 * (cW * (2 * n + 1 + 2 ^ m + 1) ^ dW) + 4 * w +
      cV * (4 * n + 2 * 2 ^ m + 3 * w + 6) ^ dV ≤ (4 + 4 * C_poly) * B := by
    have h1' : 4 * ((m + 1) * 2 ^ m) ≤ 4 * B := Nat.mul_le_mul_left 4 h1
    have h2' : 4 * (cW * (2 * n + 1 + 2 ^ m + 1) ^ dW) ≤ 4 * (cW * 4 ^ dW * B) :=
      Nat.mul_le_mul_left 4 h2
    have h3' : 4 * w ≤ 4 * (cW_eval * 2 ^ dW_eval * B) := Nat.mul_le_mul_left 4 h3
    have hsum_eq : (4 + 4 * C_poly) * B =
        4 * B + 4 * (cV * (5 + 3 * cW_eval) ^ dV * 4 ^ ((dW_eval + 1) * dV) * B) +
          4 * (cW * 4 ^ dW * B) + 4 * (cW_eval * 2 ^ dW_eval * B) + 4 * B := by
      dsimp only [C_poly]; ring
    omega
  have htot_eq : C_tot * ((n + 1) ^ dν + B) =
      16 * cν * (n + 1) ^ dν + 16 * cν * B + 16 * C_poly * (n + 1) ^ dν +
        16 * C_poly * B + 64 * (n + 1) ^ dν + 64 * B := by
    dsimp only [C_tot]; ring
  have ha : 4 * cν * (n + 1) ^ dν ≤ 16 * cν * (n + 1) ^ dν :=
    Nat.mul_le_mul_right _ (by omega)
  have hb : (4 + 4 * C_poly) * B ≤ 64 * B + 16 * C_poly * B :=
    (Nat.mul_le_mul_right B (by omega : 4 + 4 * C_poly ≤ 64 + 16 * C_poly)).trans_eq (by ring)
  omega

/-- **Padded polynomial-time oblivious verifier to `O₂TIME`**: given a fixed polynomial-time
core verifier `V_core ((x, N), (y, z))` with witness length `W(|x| + N)`, there is a single
exponent `D` (depending **only** on `W` and `V_core`) such that instantiating `N = 2 ^ ν |x|` for
any polynomial-time unary exponent function `ν` places the decided language in
`O₂TIME((n + 1) ^ d_poly + (n + 1) ^ D * 2 ^ (D * ν n))`. -/
private theorem exists_padded_O2TIME_exp
    {W : Polynomial ℕ} {V_core : (List Bool × ℕ) × (List Bool × List Bool) → Bool}
    (hV : ComputableInPolyTime V_core encPaddedCertTriple encBool) :
    ∃ D : ℕ, ∀ {A : Set (List Bool)} {ν : ℕ → ℕ},
      ComputableInPolyTime ν encUnary encUnary →
      (∀ n, ∃ y z : List Bool, y.length = W.eval (n + 2 ^ ν n) ∧ z.length = W.eval (n + 2 ^ ν n) ∧
        ∀ x : List Bool, x.length = n →
          (x ∈ A → ∀ z' : List Bool, z'.length = W.eval (n + 2 ^ ν n) →
            V_core ((x, 2 ^ ν n), (y, z')) = true) ∧
          (x ∉ A → ∀ y' : List Bool, y'.length = W.eval (n + 2 ^ ν n) →
            V_core ((x, 2 ^ ν n), (y', z)) = false)) →
      ∃ d_poly : ℕ,
        A ∈ O2TIME encBits (fun n => (n + 1) ^ d_poly + (n + 1) ^ D * 2 ^ (D * ν n)) := by
  obtain ⟨TV, _, hTV, -, hVO⟩ := hV.exists_computableInO
  obtain ⟨cV, dV, hcV⟩ := hTV.exists_le
  have hW_poly : ComputableInPolyTime (fun q : ℕ × ℕ => W.eval (q.1 + q.2))
      (encProd encUnary encUnary) encUnary := by fun_prop
  obtain ⟨TW, _, hTW, -, hWO⟩ := hW_poly.exists_computableInO
  obtain ⟨cW, dW, hcW⟩ := hTW.exists_le
  obtain ⟨cW_eval, dW_eval, hW_eval⟩ :=
    Cslib.polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval W)
  let D : ℕ := max (max (dW + 2) (dW_eval + 2)) ((dW_eval + 1) * dV + 2)
  refine ⟨D, fun {A} {ν} hν hO => ?_⟩
  obtain ⟨Tν, _, hTν, -, hνO⟩ := hν.exists_computableInO
  obtain ⟨cν, dν, hcν⟩ := hTν.exists_le
  let encT := encCertTriple encBits
  have hx : ComputableInO (fun p : List Bool × (List Bool × List Bool) => p.1)
      encT encBits (fun p => (encT p).length) (fun p => (encT p).length) :=
    ComputableInO.fst encBits (encProd encBits encBits)
  have hn : ComputableInO (fun p : List Bool × (List Bool × List Bool) => p.1.length)
      encT encUnary (fun p => (encT p).length) (fun p => (encT p).length) :=
    ComputableInO.lengthUnary.comp_linear hx
  have hN := ComputableInO.unary_two_pow.comp (hνO.comp hn)
  have hW := hWO.comp (hn.prod hN)
  have hy_cut := (ComputableInO.of_linear ComputableInDegree.bitsTake).comp
    (((ComputableInO.fst encBits encBits).comp_linear
      (ComputableInO.snd encBits (encProd encBits encBits))).prod hW)
  have hz_cut := (ComputableInO.of_linear ComputableInDegree.bitsTake).comp
    (((ComputableInO.snd encBits encBits).comp_linear
      (ComputableInO.snd encBits (encProd encBits encBits))).prod hW)
  have hrun := hVO.comp ((hx.prod hN).prod (hy_cut.prod hz_cut))
  let C_poly : ℕ := cV * (5 + 3 * cW_eval) ^ dV * 4 ^ ((dW_eval + 1) * dV) +
    cW * 4 ^ dW + cW_eval * 2 ^ dW_eval + 1
  let C_tot : ℕ := 16 * (cν + C_poly + 4)
  have hba_at (m : ℕ) :=
    padded_clock_arith_le (cν := cν) (dν := dν) (cW := cW) (dW := dW) (cV := cV) (dV := dV)
      (hW_eval (m + 2 ^ ν m))
  refine ⟨dν, mem_O2TIME_of_time_le (c := C_tot) (K := 16) hrun
    (fun a L hL y z hy hz => ?_) (fun n L hL => ?_)⟩
  · rw [encBits_apply] at hL
    have hba := hba_at a.length
    dsimp only at hba
    change _ ≤ C_tot * ((a.length + 1) ^ dν + (a.length + 1) ^ D * 2 ^ (D * ν a.length)) at hba
    have hW_le_L : W.eval (a.length + 2 ^ ν a.length) ≤ L := by omega
    have hTνa : Tν a.length ≤ cν * (a.length + 1) ^ dν := by
      simpa only [encUnary_apply, List.length_replicate] using hcν a.length
    have hTWa : TW (a.length, 2 ^ ν a.length) ≤
        cW * (2 * a.length + 1 + 2 ^ ν a.length + 1) ^ dW := by
      simpa only [length_encProd, encUnary_apply, List.length_replicate] using
        hcW (a.length, 2 ^ ν a.length)
    have hpre : (encPaddedCertTriple ((a, 2 ^ ν a.length),
        (y.take (W.eval (a.length + 2 ^ ν a.length)),
          z.take (W.eval (a.length + 2 ^ ν a.length))))).length + 1 ≤
        4 * a.length + 2 * 2 ^ ν a.length + 3 * W.eval (a.length + 2 ^ ν a.length) + 6 := by
      enc_len [encPaddedCertTriple, List.length_take]
    have hTVa' : TV ((a, 2 ^ ν a.length),
        (y.take (W.eval (a.length + 2 ^ ν a.length)),
          z.take (W.eval (a.length + 2 ^ ν a.length)))) ≤
        cV * (4 * a.length + 2 * 2 ^ ν a.length +
          3 * W.eval (a.length + 2 ^ ν a.length) + 6) ^ dV :=
      (hcV _).trans (Nat.mul_le_mul_left cV (Nat.pow_le_pow_left hpre dV))
    have h4cν : 4 * (cν * (a.length + 1) ^ dν) = 4 * cν * (a.length + 1) ^ dν := by ring
    enc_len [Function.comp_apply, encT, encCertTriple, hx, hn, hN, hW, hy_cut, hz_cut, hy, hz]
      at hTVa' ⊢
  · have hba := hba_at n
    dsimp only at hba
    have hW_le_L : W.eval (n + 2 ^ ν n) ≤ L := by
      change _ ≤ C_tot * ((n + 1) ^ dν + (n + 1) ^ D * 2 ^ (D * ν n)) at hba
      omega
    obtain ⟨y₀, z₀, hy₀, hz₀, hspec⟩ := hO n
    refine ⟨y₀ ++ List.replicate (L - y₀.length) false, z₀ ++ List.replicate (L - z₀.length) false,
      by rw [List.length_append, List.length_replicate]; omega,
      by rw [List.length_append, List.length_replicate]; omega,
      fun a ha => ⟨fun hmem z' hz' => ?_, fun hnot y' hy' => ?_⟩⟩
    · rw [encBits_apply] at ha; dsimp only [Function.comp_apply]; rw [ha, List.take_left' hy₀]
      exact (hspec a ha).1 hmem _ (by rw [List.length_take, hz', Nat.min_eq_left hW_le_L])
    · rw [encBits_apply] at ha; dsimp only [Function.comp_apply]; rw [ha, List.take_left' hz₀]
      exact (hspec a ha).2 hnot _ (by rw [List.length_take, hy', Nat.min_eq_left hW_le_L])

/-! ### `O₂E = S₂E` -/

/-- **`O₂E = S₂E` on bitstrings** [Li2024]: at input length `n`, packing all `2 ^ n` witnesses of
length `L₀ = c * 2 ^ (k * n) + c` into a single oblivious witness of length `2 ^ n * L₀` places
every `S₂E` language in `O₂E`. -/
theorem O2E_eq_S2E : O2E encBits = S2E encBits := by
  refine Set.Subset.antisymm (Set.iUnion_mono fun _ => O2TIME_subset_S2TIME) ?_
  rintro A hA
  rw [S2E, Set.mem_iUnion] at hA
  obtain ⟨k, V, c, hV, hS⟩ := hA
  let W : Polynomial ℕ := Polynomial.C (2 * c + 1) * Polynomial.X ^ 2 + Polynomial.C c
  let V_core : (List Bool × ℕ) × (List Bool × List Bool) → Bool := fun p =>
    let L₀ := c * p.1.2 + c
    let idx := BitString.boundedBinaryValue p.1.2 p.1.1
    V (p.1.1, (BitString.listRow L₀ idx p.2.1, BitString.listRow L₀ idx p.2.2))
  have hV_core : ComputableInPolyTime V_core encPaddedCertTriple encBool := by
    have hVp : ComputableInPolyTime V (encCertTriple encBits) encBool :=
      hV.computableInPolyTime .self .self
    have hidx : ComputableInPolyTime (fun p : (List Bool × ℕ) × (List Bool × List Bool) =>
        BitString.boundedBinaryValue p.1.2 p.1.1) encPaddedCertTriple encUnary :=
      ComputableInPolyTime.bitsBoundedBinaryValueWithInput (by polytime) (by polytime)
    have hrowY : ComputableInPolyTime (fun p : (List Bool × ℕ) × (List Bool × List Bool) =>
        BitString.listRow (c * p.1.2 + c) (BitString.boundedBinaryValue p.1.2 p.1.1) p.2.1)
        encPaddedCertTriple encBits :=
      ComputableInPolyTime.bitsRowWithInput (by polytime) hidx (by polytime)
    have hrowZ : ComputableInPolyTime (fun p : (List Bool × ℕ) × (List Bool × List Bool) =>
        BitString.listRow (c * p.1.2 + c) (BitString.boundedBinaryValue p.1.2 p.1.1) p.2.2)
        encPaddedCertTriple encBits :=
      ComputableInPolyTime.bitsRowWithInput (by polytime) hidx (by polytime)
    polytime
  obtain ⟨D, hD⟩ := exists_padded_O2TIME_exp (W := W) hV_core
  let ν : ℕ → ℕ := fun n => (k + 1) * n
  obtain ⟨d_poly, hAO⟩ := hD (A := A) (ν := ν) (by dsimp only [ν]; polytime) fun n => by
    set N := 2 ^ ν n; set L₀ := c * N + c
    have h2n : 2 ^ n ≤ N := Nat.pow_le_pow_right (by norm_num) (by dsimp [ν]; nlinarith)
    have hL₀_ge : c * 2 ^ (k * n) + c ≤ L₀ :=
      Nat.add_le_add_right (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_right (by norm_num) (by dsimp [ν]; nlinarith))) c
    have hNL₀_le_W : N * L₀ ≤ W.eval (n + N) := by
      simp only [W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, L₀]
      have hN1 : 1 ≤ N := Nat.one_le_two_pow
      have hNsq : N * N ≤ (n + N) ^ 2 := by
        rw [← pow_two]; exact Nat.pow_le_pow_left (Nat.le_add_left N n) 2
      have hNle : N ≤ N * N := Nat.le_mul_self N
      nlinarith
    obtain ⟨Y, hYlen, hY⟩ := exists_packed_binary_witness (P := (· ∈ A))
      (R := fun u y => ∀ z : List Bool, z.length = L₀ → V (u, (y, z)) = true)
      h2n le_rfl hNL₀_le_W fun u hu hmem =>
        (hS u L₀ (by rwa [encBits_apply, hu])).1 hmem
    obtain ⟨Z, hZlen, hZ⟩ := exists_packed_binary_witness (P := (· ∉ A))
      (R := fun u z => ∀ y : List Bool, y.length = L₀ → V (u, (y, z)) = false)
      h2n le_rfl hNL₀_le_W fun u hu hnot =>
        (hS u L₀ (by rwa [encBits_apply, hu])).2 hnot
    refine ⟨Y, Z, hYlen, hZlen, fun x hx => ?_⟩
    have hbdd : BitString.boundedBinaryValue N x = BitString.binaryValue x := by
      rw [BitString.boundedBinaryValue_eq,
        Nat.min_eq_right ((hx ▸ BitString.binaryValue_lt_two_pow x).trans_le h2n).le]
    refine ⟨fun hmem z' _ => ?_, fun hnot y' _ => ?_⟩
    · dsimp only [V_core]; rw [hbdd]
      simpa only [List.take_of_length_le (BitString.length_listRow L₀ _ Y).le] using
        hY x hx hmem (BitString.listRow L₀ (BitString.binaryValue x) z')
          (BitString.length_listRow _ _ _)
    · dsimp only [V_core]; rw [hbdd]
      simpa only [List.take_of_length_le (BitString.length_listRow L₀ _ Z).le] using
        hZ x hx hnot (BitString.listRow L₀ (BitString.binaryValue x) y')
          (BitString.length_listRow _ _ _)
  rw [O2E, Set.mem_iUnion]
  let E : ℕ := d_poly + D + D * (k + 1) + 1
  refine ⟨E, O2TIME_mono_of_le_mul_add (C := 2) (fun n => ?_) hAO⟩
  have hn2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h1 : (n + 1) ^ d_poly ≤ 2 ^ (E * n) :=
    (Nat.pow_le_pow_left hn2 d_poly).trans (by
      rw [← pow_mul, Nat.mul_comm]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right n (by omega)))
  have h2 : (n + 1) ^ D * 2 ^ (D * ν n) ≤ 2 ^ (E * n) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn2 D)).trans (by
      dsimp only [ν]; rw [← pow_mul, ← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have hmul : n * D + D * ((k + 1) * n) = (D + D * (k + 1)) * n := by ring
      rw [hmul]; exact Nat.mul_le_mul_right n (by omega))
  omega

/-! ### Nonuniform circuit upper bound for `O₂TIME(t)` -/

/-- The substitution wiring `x : Fin n → Bool` into `delimit (List.ofFn x) ++ tail`, obtained by
specializing `frameWiring` on the constant tail bits. -/
private def frameTailWiring (n : ℕ) (tail : List Bool)
    (j : Fin (2 * n + 1 + tail.length)) : Fin n ⊕ Bool :=
  match frameWiring n tail.length j with
  | .inl i => Fin.addCases Sum.inl (fun k => .inr tail[k.val]) i
  | .inr b => .inr b

private theorem ofFn_substitute_frameTailWiring {n : ℕ} (tail : List Bool) (x : Fin n → Bool) :
    List.ofFn (substitute (frameTailWiring n tail) x) = delimit (List.ofFn x) ++ tail := by
  have hsub : substitute (frameTailWiring n tail) x =
      substitute (frameWiring n tail.length) (Fin.append x fun k => tail[k.val]) := by
    funext j
    simp only [substitute, frameTailWiring]
    cases frameWiring n tail.length j with
    | inr b => rfl
    | inl i =>
      refine Fin.addCases (fun a => ?_) (fun k => ?_) i
      · simp [Fin.append_left]
      · simp [Fin.append_right]
  rw [hsub, ofFn_substitute_frameWiring, List.ofFn_getElem]

/-- **Quadratic tableau simulation step `O₂TIME(t) ⊆ SIZE(O((t(n) + n + 1) ^ 2))`**: hardwiring
the oblivious witnesses `(y_n, z_n)` of length `L = c * t n + c` into the quadratic-size circuits
simulating the linear-time verifier gives circuits of size `O((t n + n + 1) ^ 2)`. This is a
quadratic simulation step rather than the sharper `O(t log t)` circuit-size bound of
[GajulapalliLiVolkovich2024]. -/
theorem O2TIME_subset_SIZE_sq {t : ℕ → ℕ} {A : Language Bool}
    (hA : (A : Set (List Bool)) ∈ O2TIME encBits t) :
    ∃ C : ℕ, A ∈ SIZE (fun n => C * (t n + n + 1) ^ 2) := by
  obtain ⟨V, c, hV, hO⟩ := hA
  obtain ⟨cV, hcV, -⟩ := hV
  have hts : ComputableInTimeAndSpaceOfLength V (encCertTriple encBits) encBool
      (fun m => cV * (m + 1)) (fun m => cV * (m + 1)) := hcV
  obtain ⟨M, CM, hVM, hCM⟩ := exists_complexity_slice_le_of_computableInTime hts
  let C : ℕ := CM * ((cV + 1) * (3 * c + 5)) ^ 2 + 2
  refine ⟨C, fun n => ?_⟩
  set L := c * t n + c
  obtain ⟨y, z, hy, hz, hspec⟩ := hO n L le_rfl
  set tail := encProd encBits encBits (y, z)
  have htail_len : tail.length = 2 * L + 1 + L := by
    simp only [tail, length_encProd, encBits_apply, hy, hz]
  have hslice : A.slice n = fun x =>
      M.slice (2 * n + 1 + tail.length) (substitute (frameTailWiring n tail) x) := by
    funext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff,
      ofFn_substitute_frameTailWiring]
    have hVM' := hVM (List.ofFn x, (y, z))
    rw [encCertTriple, encProd_apply, encBits_apply] at hVM'
    rw [← hVM']
    constructor
    · intro hx
      exact (hspec (List.ofFn x) (by simp)).1 hx z hz
    · intro htrue
      by_contra hnot
      exact Bool.false_ne_true (((hspec (List.ofFn x) (by simp)).2 hnot y hy).symm.trans htrue)
  have hcomp : complexity interpretation (single (A.slice n)) ≤
      complexity interpretation (single (M.slice (2 * n + 1 + tail.length))) + 2 := by
    rw [hslice]
    exact complexity_substitute_le (frameTailWiring n tail) (M.slice (2 * n + 1 + tail.length))
  have hMle := hCM (2 * n + 1 + tail.length)
  have hN_le : (2 * n + 1 + tail.length) + cV * ((2 * n + 1 + tail.length) + 1) + 1 ≤
      (cV + 1) * (3 * c + 5) * (t n + n + 1) := by
    rw [htail_len]
    have h1 : 2 * n + 1 + (2 * L + 1 + L) + 1 ≤ (3 * c + 5) * (t n + n + 1) := by
      dsimp only [L]; nlinarith
    have h2 : (2 * n + 1 + (2 * L + 1 + L)) + cV * ((2 * n + 1 + (2 * L + 1 + L)) + 1) + 1 ≤
        (cV + 1) * (2 * n + 1 + (2 * L + 1 + L) + 1) := by nlinarith
    exact h2.trans (by
      calc (cV + 1) * (2 * n + 1 + (2 * L + 1 + L) + 1)
          ≤ (cV + 1) * ((3 * c + 5) * (t n + n + 1)) := Nat.mul_le_mul_left _ h1
        _ = (cV + 1) * (3 * c + 5) * (t n + n + 1) := by ring)
  have hsq : ((2 * n + 1 + tail.length) + cV * ((2 * n + 1 + tail.length) + 1) + 1) ^ 2 ≤
      ((cV + 1) * (3 * c + 5)) ^ 2 * (t n + n + 1) ^ 2 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hN_le 2
  have hpos : 1 ≤ (t n + n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  calc complexity interpretation (single (A.slice n))
      ≤ CM * ((2 * n + 1 + tail.length) + cV * ((2 * n + 1 + tail.length) + 1) + 1) ^ 2 + 2 :=
        hcomp.trans (Nat.add_le_add_right hMle 2)
    _ ≤ CM * (((cV + 1) * (3 * c + 5)) ^ 2 * (t n + n + 1) ^ 2) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left CM hsq) 2
    _ ≤ C * (t n + n + 1) ^ 2 := by
        dsimp only [C]
        nlinarith

end Cslib.Complexity
