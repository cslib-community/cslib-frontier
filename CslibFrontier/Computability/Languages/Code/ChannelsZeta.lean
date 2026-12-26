/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsDeletion

/-!
# Channels on bi-infinite messages

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §3] define a channel as a binary
relation on the instances of all word schemata (Definition 3.1, p. 522), and `(γ, η)`-correcting
codes for `η ∈ {*, ω, -ω, ≤ω, ≤-ω, ζ, ≤ζ}` (Definition 4.1, p. 531). The module Channels models
channels on instances of finite and right-infinite word schemata. This file adds the part of a
channel on instances of bi-infinite word schemata, which is all that Definition 4.1 uses for
`η = ζ`: by condition `𝒫₀` (p. 523) a P-channel turns bi-infinite inputs into bi-infinite
outputs.

An instance `[y, n]` of a bi-infinite word schema `y : ℤ → α` is the map `i ↦ y (i - n)` on `ℤ`
(p. 517), so the instances of bi-infinite word schemata are exactly the maps `ℤ → α`.

## Main definitions

* `ZetaChannel α`: a channel on instances of bi-infinite word schemata (Definition 3.1).
* `ZetaChannel.outputs`: the possible outputs `⟨y⟩_γ` on a bi-infinite word schema `y` (p. 522).
* `zetaMessages K`: the ζ-messages over `K`, the bi-infinite word schemata with a factorization
  over `K` (p. 525).
* `ZetaChannel.IsZetaCorrecting`: `(γ, ζ)`-correcting codes (Definition 4.1(b) for `η = ζ`).
* `ZetaChannel.deletion m l`: the deletion channel `δ(m, l)` (module ChannelsDeletion) on
  bi-infinite words: it deletes the letters at a set of positions of which any `l` consecutive
  ones contain at most `m`, and it may deliver the output at any time.

## Main results

* `ZetaChannel.outputs_eq_of_shift`: shifting the input does not change the outputs.
* `ZetaChannel.mem_outputs_deletion`: the outputs of `δ(m, l)` on `y` are the words obtained
  from `y` by deleting the letters at a windowed set of positions, read without a time shift.
  Example 4.1(3) for `η = ζ` is proved in module ChannelsDeletionExamples.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §§2–4.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*}

/-- A channel over `α` [JurgensenKonstantinidis1997, Definition 3.1], restricted to instances of
bi-infinite word schemata: `γ y' y` means that upon input `y` the channel could output `y'`. The
instance `[y, n]` of a bi-infinite word schema `y` is the map `i ↦ y (i - n)`. -/
abbrev ZetaChannel (α : Type*) := (ℤ → α) → (ℤ → α) → Prop

/-- The ζ-messages over `K` [JurgensenKonstantinidis1997, p. 525]: the bi-infinite word schemata
with a factorization over `K`. The source takes one fixed word schema `S(w)` for every
bi-infinite word `w`; here every word schema of `w` is a ζ-message. -/
def zetaMessages [Inhabited α] (K : Set (List α)) : Set (ℤ → α) :=
  {y | (zetaFactorizations K y).Nonempty}

namespace ZetaChannel

variable (γ : ZetaChannel α)

/-- The possible outputs `⟨y⟩_γ` of `γ` on a bi-infinite word schema `y`
[JurgensenKonstantinidis1997, p. 522]: the word schemata `y'` such that `([y', n'] | [y, n]) ∈ γ`
for some times `n`, `n'`. -/
def outputs (y : ℤ → α) : Set (ℤ → α) :=
  {y' | ∃ n n' : ℤ, γ (fun i => y' (i - n')) (fun i => y (i - n))}

/-- The outputs of `γ` do not change when the input word schema is shifted: `y` and its shifts
have the same instances. -/
theorem outputs_eq_of_shift {u v : ℤ → α} {j : ℤ} (h : ∀ i, v i = u (j + i)) :
    γ.outputs v = γ.outputs u := by
  ext y'
  constructor
  · rintro ⟨n, n', hγ⟩
    refine ⟨n - j, n', ?_⟩
    convert hγ using 2 with i
    rw [h]
    congr 1
    omega
  · rintro ⟨n, n', hγ⟩
    refine ⟨n + j, n', ?_⟩
    convert hγ using 2 with i
    rw [h]
    congr 1
    omega

/-- [JurgensenKonstantinidis1997, Definition 4.1(b), `η = ζ`] `K` is `(γ, ζ)`-correcting: a
ζ-code such that ζ-messages that are not equivalent (not equal up to a shift of the positions)
have disjoint sets of outputs. The source requires `⟨u⟩_γ ∩ ⟨w⟩_γ = ∅` for different ζ-messages
`u`, `w` in `S(K^ζ)`, which contains one word schema per bi-infinite word; as the output sets
`⟨y⟩_γ` are closed under shifts and do not change when `y` is shifted, the two readings agree. -/
def IsZetaCorrecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsZetaCode K ∧ ∀ u ∈ zetaMessages K, ∀ w ∈ zetaMessages K, (¬∃ j : ℤ, ∀ i, u i = w (j + i)) →
    Disjoint (γ.outputs u) (γ.outputs w)

/-- The deletion channel `δ(m, l)` (`Channel.deletion`) on bi-infinite words: the output lists
the letters of the input at the positions outside a set `D`, in order, where any `l` consecutive
positions contain at most `m` positions of `D`. As in `Channel.deletion`, this formalization of
the informal description of [JurgensenKonstantinidis1997, p. 534] is our own. -/
def deletion (m l : ℕ) : ZetaChannel α :=
  fun y' y => ∃ D : Set ℤ, (∀ c : ℤ, IsWindowed m l {j : ℕ | c + j ∈ D}) ∧
    ∃ g : ℤ → ℤ, StrictMono g ∧ Set.range g = Dᶜ ∧ ∀ k, y' k = y (g k)

/-- The outputs of `δ(m, l)` on `y` are obtained by deleting the letters at a windowed set of
positions; the times of input and output play no role. -/
theorem mem_outputs_deletion {m l : ℕ} {y y' : ℤ → α} :
    y' ∈ (deletion m l).outputs y ↔ ∃ D : Set ℤ, (∀ c : ℤ, IsWindowed m l {j : ℕ | c + j ∈ D}) ∧
      ∃ g : ℤ → ℤ, StrictMono g ∧ Set.range g = Dᶜ ∧ ∀ k, y' k = y (g k) := by
  constructor
  · rintro ⟨n, n', D, hD, g, hg, hr, hy⟩
    refine ⟨(· + n) ⁻¹' D, fun c => ?_, fun k => g (k + n') - n, fun a b hab => ?_, ?_, fun k => ?_⟩
    · simpa only [Set.mem_preimage, add_right_comm] using hD (c + n)
    · simpa using hg (show a + n' < b + n' by omega)
    · ext x
      simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_preimage]
      rw [← Set.mem_compl_iff, ← hr]
      exact ⟨fun ⟨k, hk⟩ => ⟨k + n', by omega⟩, fun ⟨k, hk⟩ => ⟨k - n', by simp [hk]⟩⟩
    · simpa using hy (k + n')
  · rintro ⟨D, hD, g, hg, hr, hy⟩
    exact ⟨0, 0, D, hD, g, hg, hr, fun k => by simpa using hy k⟩

end ZetaChannel

end Cslib.Language
