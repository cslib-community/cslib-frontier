/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Nullstellensatz

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Invariant
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Polynomial calculus degree lower bound for the functional pigeonhole principle

This module proves the `⌈n / 2⌉ + 1` degree lower bound for polynomial calculus and
Nullstellensatz refutations of the algebraic functional pigeonhole principle `algFPHP m n R`
over **every nontrivial commutative ring `R`** (in particular over every field of every
characteristic, including characteristic `2`).

The theorem was originally established over all fields by Razborov [Razborov1998] via the
pigeon dance, with a streamlined proof given by Impagliazzo, Pudlák, and Sgall
[ImpagliazzoPudlakSgall1999]; this formalization generalizes the degree lower bound to every
nontrivial commutative ring. The matching tight `⌈n / 2⌉ + 1` polynomial calculus upper bound over
every commutative ring, the sharp `n + 1` Nullstellensatz degree characterization (whenever
`(n.factorial : R) ≠ 0`), and the factor-2 PC-vs-NS separation for `2 ≤ n < m` are formalized in
`CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.FunctionalPigeonholeSharp`.

## Proof overview

We apply the polynomial calculus invariant method
(`Cslib.Logic.PL.PC.IsProof.mem_of_degree_le`) to a submodule obtained in four steps:

1. **Matching projection (`toMatchingVec`).** Every monomial `μ : (Fin m × Fin n) →₀ ℕ` is mapped
   to `Finsupp.single μ.support 1` if its support is a partial matching (`IsMatching μ.support`),
   and to `0` otherwise. This `R`-linear map kills all Boolean, functionality, and hole axioms,
   sends `algPHPPigeonPoly i` to the pigeon relation `pigeonRel ∅ i`, and intertwines
   multiplication by `X v` with single-edge extension `mulEdge v`.
2. **Hole-dropping lemma (`dropHole`).** For any abelian group `M`, finite sets `S` and `H` with
   `2 * S.card + 1 ≤ H.card`, if a function `f` on matchings `S ↪ H` can be written as a sum
   `∑ i ∈ S, g_h i (erasePigeon ρ i)` on every punctured hole set `H.erase h`, then `f` can be
   written globally as `∑ i ∈ S, a i (erasePigeon ρ i)` on all of `H`. The proof is a direct
   double induction on `S.card` using only group addition and subtraction (no division).
3. **First-homology exactness (`exactnessOnBlock`).** When `2 * S.card ≤ H.card + 1`, every
   `1`-cycle `c` on matchings `S ↪ H` (i.e. `∑ i ∈ S, c i (erasePigeon σ i) = 0` for all
   matchings `σ` on `(S, H)`) is the boundary of an antisymmetric `2`-chain `w`:
   `c i ρ = ∑ j ∈ S.erase i, w i j (erasePigeon ρ j)`.
4. **Degree-drop closure (`mem_relSubmodule_of_support_card_le`).** Let `relSubmodule k` be the
   `R`-span of `pigeonRel ρ i` over all matchings `ρ` of size `< k` with `i ∉ dom ρ`. For every
   `k` with `2 * k ≤ n + 1`, any element of `relSubmodule k` whose support consists solely of
   matchings of size `< k` already lies in `relSubmodule (k - 1)`. Iterating this proves both
   `Finsupp.single ∅ 1 ∉ relSubmodule d` and closure of `fphpInvariant d` under variable
   multiplication within degree `d`.

## Main results

* `Cslib.Logic.PL.PC.not_refutableInDegree_algFPHP`: for `n ≥ 1` and `d ≤ (n + 1) / 2`,
  `algFPHP m n R` has no polynomial calculus refutation of degree at most `d`.
* `Cslib.Logic.PL.PC.ceil_half_lt_degree_of_algFPHP`: every polynomial calculus refutation of
  `algFPHP m n R` (`n ≥ 1`) has degree strictly greater than `(n + 1) / 2`.
* `Cslib.Logic.PL.NS.not_refutableInDegree_algFPHP` and
  `Cslib.Logic.PL.NS.ceil_half_lt_degree_of_algFPHP`: the corresponding Nullstellensatz degree
  lower bounds via `Cslib.Logic.PL.PC.RefutableInDegree.of_ns`.

## References

* [A. A. Razborov, *Lower Bounds for the Polynomial Calculus*, Computational Complexity
  7(4), 291–324][Razborov1998]
* [R. Impagliazzo, P. Pudlák, and J. Sgall, *Lower Bounds for the Polynomial Calculus and the
  Gröbner Basis Algorithm*, Computational Complexity 8(2), 127–144][ImpagliazzoPudlakSgall1999]
-/

open MvPolynomial

namespace Cslib.Logic.PL

namespace Algebraic

/-! ### Partial matchings as finite sets of edges -/

section MatchingCombinatorics

/-- A finite set of pigeon–hole pairs is a partial matching if no two distinct pairs share a
pigeon or a hole. -/
private def IsMatching {α β : Type*} (ρ : Finset (α × β)) : Prop :=
  ∀ p ∈ ρ, ∀ q ∈ ρ, (p.1 = q.1 ∨ p.2 = q.2) → p = q

private instance instDecidableIsMatching {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ρ : Finset (α × β)) : Decidable (IsMatching ρ) := by
  unfold IsMatching
  infer_instance

/-- The set of matched pigeons in `ρ`. -/
private def dom {α β : Type*} [DecidableEq α] (ρ : Finset (α × β)) : Finset α :=
  ρ.image Prod.fst

/-- The set of occupied holes in `ρ`. -/
private def ran {α β : Type*} [DecidableEq β] (ρ : Finset (α × β)) : Finset β :=
  ρ.image Prod.snd

/-- `ρ` is a partial matching with domain exactly `S` and range contained in `H`. -/
private def IsMatchingOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (H : Finset β) (ρ : Finset (α × β)) : Prop :=
  IsMatching ρ ∧ dom ρ = S ∧ ran ρ ⊆ H

private instance instDecidableIsMatchingOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (H : Finset β) (ρ : Finset (α × β)) :
    Decidable (IsMatchingOn S H ρ) := by
  unfold IsMatchingOn
  infer_instance

/-- Remove any edge incident to pigeon `i` from `ρ`. -/
private def erasePigeon {α β : Type*} [DecidableEq α] (ρ : Finset (α × β)) (i : α) :
    Finset (α × β) :=
  ρ.filter fun p => p.1 ≠ i

private theorem isMatching_empty {α β : Type*} : IsMatching (∅ : Finset (α × β)) := by
  intro _ hp
  cases hp

private theorem isMatching_mono {α β : Type*} {ρ₁ ρ₂ : Finset (α × β)}
    (h : IsMatching ρ₂) (hsub : ρ₁ ⊆ ρ₂) : IsMatching ρ₁ :=
  fun p hp q hq heq => h p (hsub hp) q (hsub hq) heq

private theorem isMatching_singleton {α β : Type*} (v : α × β) :
    IsMatching ({v} : Finset (α × β)) := by
  intro p hp q hq _
  simp only [Finset.mem_singleton] at hp hq
  exact hp.trans hq.symm

private theorem mem_dom_iff {α β : Type*} [DecidableEq α] {ρ : Finset (α × β)} {i : α} :
    i ∈ dom ρ ↔ ∃ j, (i, j) ∈ ρ := by
  simp only [dom, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨a, b, hmem, ha⟩ => ⟨b, ha ▸ hmem⟩, fun ⟨j, hj⟩ => ⟨i, j, hj, rfl⟩⟩

private theorem mem_ran_iff {α β : Type*} [DecidableEq β] {ρ : Finset (α × β)} {j : β} :
    j ∈ ran ρ ↔ ∃ i, (i, j) ∈ ρ := by
  simp only [ran, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨a, b, hmem, hb⟩ => ⟨a, hb ▸ hmem⟩, fun ⟨i, hi⟩ => ⟨i, j, hi, rfl⟩⟩

private theorem isMatching_insert_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ρ : Finset (α × β)} {i : α} {j : β} (hρ : IsMatching ρ) (hi : i ∉ dom ρ) :
    IsMatching (insert (i, j) ρ) ↔ j ∉ ran ρ := by
  constructor
  · intro hins hj
    obtain ⟨i', hi'⟩ := mem_ran_iff.1 hj
    have heq := hins (i, j) (Finset.mem_insert_self _ _) (i', j)
      (Finset.mem_insert_of_mem hi') (Or.inr rfl)
    have hii' : i = i' := (Prod.mk.inj heq).1
    exact hi (mem_dom_iff.2 ⟨j, hii' ▸ hi'⟩)
  · intro hj p hp q hq hor
    rcases Finset.mem_insert.1 hp with rfl | hp' <;>
    rcases Finset.mem_insert.1 hq with rfl | hq'
    · rfl
    · exfalso
      rcases q with ⟨q₁, q₂⟩
      rcases hor with h1 | h2
      · dsimp only at h1; subst h1; exact hi (mem_dom_iff.2 ⟨q₂, hq'⟩)
      · dsimp only at h2; subst h2; exact hj (mem_ran_iff.2 ⟨q₁, hq'⟩)
    · exfalso
      rcases p with ⟨p₁, p₂⟩
      rcases hor with h1 | h2
      · dsimp only at h1; subst h1; exact hi (mem_dom_iff.2 ⟨p₂, hp'⟩)
      · dsimp only at h2; subst h2; exact hj (mem_ran_iff.2 ⟨p₁, hp'⟩)
    · exact hρ p hp' q hq' hor

private theorem card_dom_eq {α β : Type*} [DecidableEq α] {ρ : Finset (α × β)}
    (hρ : IsMatching ρ) : (dom ρ).card = ρ.card :=
  Finset.card_image_of_injOn fun p hp q hq h => hρ p hp q hq (Or.inl h)

private theorem dom_insert {α β : Type*} [DecidableEq α] [DecidableEq β]
    (v : α × β) (ρ : Finset (α × β)) : dom (insert v ρ) = insert v.1 (dom ρ) :=
  Finset.image_insert _ _ _

private theorem ran_insert {α β : Type*} [DecidableEq α] [DecidableEq β]
    (v : α × β) (ρ : Finset (α × β)) : ran (insert v ρ) = insert v.2 (ran ρ) :=
  Finset.image_insert _ _ _

private theorem mem_erasePigeon {α β : Type*} [DecidableEq α] {ρ : Finset (α × β)} {i : α}
    {p : α × β} : p ∈ erasePigeon ρ i ↔ p ∈ ρ ∧ p.1 ≠ i :=
  Finset.mem_filter

private theorem erasePigeon_subset {α β : Type*} [DecidableEq α] (ρ : Finset (α × β)) (i : α) :
    erasePigeon ρ i ⊆ ρ :=
  Finset.filter_subset _ _

private theorem erasePigeon_comm {α β : Type*} [DecidableEq α] (ρ : Finset (α × β)) (i j : α) :
    erasePigeon (erasePigeon ρ i) j = erasePigeon (erasePigeon ρ j) i := by
  ext p
  simp only [mem_erasePigeon]
  tauto

private theorem dom_erasePigeon {α β : Type*} [DecidableEq α] (ρ : Finset (α × β)) (i : α) :
    dom (erasePigeon ρ i) = (dom ρ).erase i := by
  ext a
  simp only [mem_dom_iff, mem_erasePigeon, Finset.mem_erase]
  exact ⟨fun ⟨b, hmem, ha⟩ => ⟨ha, b, hmem⟩, fun ⟨ha, b, hmem⟩ => ⟨b, hmem, ha⟩⟩

private theorem ran_erasePigeon_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ρ : Finset (α × β)) (i : α) : ran (erasePigeon ρ i) ⊆ ran ρ :=
  Finset.image_subset_image (erasePigeon_subset ρ i)

private theorem erasePigeon_insert_self {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ρ : Finset (α × β)} {i : α} {j : β} (hi : i ∉ dom ρ) :
    erasePigeon (insert (i, j) ρ) i = ρ := by
  ext p
  simp only [mem_erasePigeon, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hp, hne⟩
    · exact absurd rfl hne
    · exact hp
  · intro hp
    refine ⟨Or.inr hp, fun h => hi (mem_dom_iff.2 ⟨p.2, h ▸ hp⟩)⟩

private theorem erasePigeon_insert_of_ne {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ρ : Finset (α × β)} {i i' : α} {j : β} (hne : i ≠ i') :
    erasePigeon (insert (i, j) ρ) i' = insert (i, j) (erasePigeon ρ i') := by
  ext p
  simp only [mem_erasePigeon, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hp, hne'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hp, hne'⟩
  · rintro (rfl | ⟨hp, hne'⟩)
    · exact ⟨Or.inl rfl, hne⟩
    · exact ⟨Or.inr hp, hne'⟩

private theorem insert_erasePigeon_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ρ : Finset (α × β)} {i : α} {j : β} (hρ : IsMatching ρ) (hij : (i, j) ∈ ρ) :
    insert (i, j) (erasePigeon ρ i) = ρ := by
  ext p
  simp only [Finset.mem_insert, mem_erasePigeon]
  constructor
  · rintro (rfl | ⟨hp, _⟩)
    · exact hij
    · exact hp
  · intro hp
    by_cases h1 : p.1 = i
    · exact Or.inl (hρ p hp (i, j) hij (Or.inl h1))
    · exact Or.inr ⟨hp, h1⟩

private theorem not_mem_ran_erasePigeon_of_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ρ : Finset (α × β)} {i : α} {j : β} (hρ : IsMatching ρ) (hij : (i, j) ∈ ρ) :
    j ∉ ran (erasePigeon ρ i) := by
  intro hj
  obtain ⟨i', hi'⟩ := mem_ran_iff.1 hj
  obtain ⟨hi'ρ, hne⟩ := mem_erasePigeon.1 hi'
  exact hne (Prod.mk.inj (hρ (i', j) hi'ρ (i, j) hij (Or.inr rfl))).1

private theorem isMatchingOn_erasePigeon {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {H : Finset β} {ρ : Finset (α × β)} (hρ : IsMatchingOn S H ρ) (i : α) :
    IsMatchingOn (S.erase i) H (erasePigeon ρ i) :=
  ⟨isMatching_mono hρ.1 (erasePigeon_subset ρ i),
    by rw [dom_erasePigeon, hρ.2.1],
    (ran_erasePigeon_subset ρ i).trans hρ.2.2⟩

private theorem isMatchingOn_erasePigeon_erase_hole {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {H : Finset β} {ρ : Finset (α × β)} {i : α} {h : β}
    (hρ : IsMatchingOn S H ρ) (hih : (i, h) ∈ ρ) :
    IsMatchingOn (S.erase i) (H.erase h) (erasePigeon ρ i) := by
  refine ⟨isMatching_mono hρ.1 (erasePigeon_subset ρ i),
    by rw [dom_erasePigeon, hρ.2.1], fun j hj => ?_⟩
  refine Finset.mem_erase.2 ⟨?_, hρ.2.2 (ran_erasePigeon_subset ρ i hj)⟩
  rintro rfl
  exact not_mem_ran_erasePigeon_of_mem hρ.1 hih hj

private theorem isMatchingOn_insert {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {H : Finset β} {ρ : Finset (α × β)} {i : α} {h : β}
    (hiS : i ∈ S) (hhH : h ∈ H) (hρ : IsMatchingOn (S.erase i) (H.erase h) ρ) :
    IsMatchingOn S H (insert (i, h) ρ) := by
  have hi_dom : i ∉ dom ρ := by
    rw [hρ.2.1]
    exact Finset.notMem_erase i S
  have hh_ran : h ∉ ran ρ := fun hh => (Finset.notMem_erase h H) (hρ.2.2 hh)
  refine ⟨(isMatching_insert_iff hρ.1 hi_dom).2 hh_ran, ?_, ?_⟩
  · rw [dom_insert, hρ.2.1, Finset.insert_erase hiS]
  · rw [ran_insert]
    exact Finset.insert_subset hhH (hρ.2.2.trans (Finset.erase_subset h H))

private theorem isMatchingOn_mono_holes {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {H₁ H₂ : Finset β} {ρ : Finset (α × β)}
    (hρ : IsMatchingOn S H₁ ρ) (hsub : H₁ ⊆ H₂) : IsMatchingOn S H₂ ρ :=
  ⟨hρ.1, hρ.2.1, hρ.2.2.trans hsub⟩

/-! ### Hole-dropping lemma and first-homology exactness -/

/-- **Hole-dropping lemma.** Over any abelian group `M`, if `2 * S.card + 1 ≤ H.card` and a
function `f` on matchings `S ↪ H` decomposes as `∑ i ∈ S, g_h i (erasePigeon ρ i)` on every
punctured hole set `H.erase h`, then `f` decomposes globally as `∑ i ∈ S, a i (erasePigeon ρ i)`
on all of `H`. -/
private theorem dropHole {α β M : Type*} [DecidableEq α] [DecidableEq β] [AddCommGroup M] :
    ∀ (k : ℕ) (S : Finset α) (H : Finset β) (f : Finset (α × β) → M),
      S.card = k → 2 * k + 1 ≤ H.card →
      (∀ h ∈ H, ∃ g : α → Finset (α × β) → M,
        ∀ ρ, IsMatchingOn S (H.erase h) ρ → f ρ = ∑ i ∈ S, g i (erasePigeon ρ i)) →
      ∃ a : α → Finset (α × β) → M,
        ∀ ρ, IsMatchingOn S H ρ → f ρ = ∑ i ∈ S, a i (erasePigeon ρ i)
  | 0, S, H, f, hScard, hHcard, hdecomp => by
    have hS : S = ∅ := Finset.card_eq_zero.1 hScard
    subst hS
    obtain ⟨h, hh⟩ := Finset.card_pos.1 (by omega : 0 < H.card)
    obtain ⟨g, hg⟩ := hdecomp h hh
    refine ⟨fun _ _ => 0, fun ρ hρ => ?_⟩
    have hρ0 : ρ = ∅ := by
      have hcard : ρ.card = 0 := by
        rw [← card_dom_eq hρ.1, hρ.2.1, Finset.card_empty]
      exact Finset.card_eq_zero.1 hcard
    subst hρ0
    have hρ' : IsMatchingOn ∅ (H.erase h) (∅ : Finset (α × β)) :=
      ⟨isMatching_empty, by simp [dom], by simp [ran]⟩
    simpa only [Finset.sum_empty] using hg ∅ hρ'
  | k + 1, S, H, f, hScard, hHcard, hdecomp => by
    classical
    obtain ⟨hstar, hhstar⟩ := Finset.card_pos.1 (by omega : 0 < H.card)
    let H' : Finset β := H.erase hstar
    have hH'card : H'.card = H.card - 1 := Finset.card_erase_of_mem hhstar
    obtain ⟨gstar, hgstar⟩ := hdecomp hstar hhstar
    have hsub_ex : ∀ i₀ ∈ S, ∃ b : α → Finset (α × β) → M,
        ∀ ρ', IsMatchingOn (S.erase i₀) H' ρ' →
          f (insert (i₀, hstar) ρ') - gstar i₀ ρ' =
            ∑ i ∈ S.erase i₀, b i (erasePigeon ρ' i) := by
      intro i₀ hi₀
      let fsub : Finset (α × β) → M := fun ρ' => f (insert (i₀, hstar) ρ') - gstar i₀ ρ'
      have hScard' : (S.erase i₀).card = k := by
        rw [Finset.card_erase_of_mem hi₀, hScard]
        omega
      refine dropHole k (S.erase i₀) H' fsub hScard' (by omega) fun h hh => ?_
      have hhH : h ∈ H := Finset.mem_of_mem_erase hh
      have hhne : h ≠ hstar := (Finset.mem_erase.1 hh).1
      obtain ⟨gh, hgh⟩ := hdecomp h hhH
      let H'' : Finset β := H'.erase h
      have hH''card : H''.card = H'.card - 1 := Finset.card_erase_of_mem hh
      let delta : Finset (α × β) → M := fun ρ' => gh i₀ ρ' - gstar i₀ ρ'
      have hdelta : ∃ dh : α → Finset (α × β) → M,
          ∀ ρ', IsMatchingOn (S.erase i₀) H'' ρ' →
            delta ρ' = ∑ i ∈ S.erase i₀, dh i (erasePigeon ρ' i) := by
        refine dropHole k (S.erase i₀) H'' delta hScard' (by omega) fun u hu => ?_
        have huH' : u ∈ H' := Finset.mem_of_mem_erase hu
        have huH : u ∈ H := Finset.mem_of_mem_erase huH'
        have huneh : u ≠ h := (Finset.mem_erase.1 hu).1
        have hunes : u ≠ hstar := (Finset.mem_erase.1 huH').1
        refine ⟨fun i τ => gstar i (insert (i₀, u) τ) - gh i (insert (i₀, u) τ), fun ρ' hρ' => ?_⟩
        have hsub_h : H''.erase u ⊆ (H.erase h).erase u := by
          intro x hx
          have hx1 := Finset.mem_erase.1 hx
          have hx2 := Finset.mem_erase.1 hx1.2
          have hx3 := Finset.mem_erase.1 hx2.2
          exact Finset.mem_erase.2 ⟨hx1.1, Finset.mem_erase.2 ⟨hx2.1, hx3.2⟩⟩
        have hsub_s : H''.erase u ⊆ (H.erase hstar).erase u := by
          intro x hx
          have hx1 := Finset.mem_erase.1 hx
          have hx2 := Finset.mem_erase.1 hx1.2
          exact Finset.mem_erase.2 ⟨hx1.1, hx2.2⟩
        have hins_h : IsMatchingOn S (H.erase h) (insert (i₀, u) ρ') :=
          isMatchingOn_insert hi₀ (Finset.mem_erase.2 ⟨huneh, huH⟩)
            (isMatchingOn_mono_holes hρ' hsub_h)
        have hins_s : IsMatchingOn S H' (insert (i₀, u) ρ') :=
          isMatchingOn_insert hi₀ (Finset.mem_erase.2 ⟨hunes, huH⟩)
            (isMatchingOn_mono_holes hρ' hsub_s)
        have hi₀_dom : i₀ ∉ dom ρ' := by
          rw [hρ'.2.1]
          exact Finset.notMem_erase i₀ S
        have heq1 := hgh (insert (i₀, u) ρ') hins_h
        have heq2 := hgstar (insert (i₀, u) ρ') hins_s
        rw [← Finset.add_sum_erase _ _ hi₀, erasePigeon_insert_self hi₀_dom] at heq1 heq2
        have hsum1 : ∑ i ∈ S.erase i₀, gh i (erasePigeon (insert (i₀, u) ρ') i) =
            ∑ i ∈ S.erase i₀, gh i (insert (i₀, u) (erasePigeon ρ' i)) :=
          Finset.sum_congr rfl fun i hi => by
            rw [erasePigeon_insert_of_ne (Ne.symm (Finset.mem_erase.1 hi).1)]
        have hsum2 : ∑ i ∈ S.erase i₀, gstar i (erasePigeon (insert (i₀, u) ρ') i) =
            ∑ i ∈ S.erase i₀, gstar i (insert (i₀, u) (erasePigeon ρ' i)) :=
          Finset.sum_congr rfl fun i hi => by
            rw [erasePigeon_insert_of_ne (Ne.symm (Finset.mem_erase.1 hi).1)]
        rw [hsum1] at heq1
        rw [hsum2] at heq2
        rw [Finset.sum_sub_distrib]
        have hcomb : gh i₀ ρ' + ∑ i ∈ S.erase i₀, gh i (insert (i₀, u) (erasePigeon ρ' i)) =
            gstar i₀ ρ' + ∑ i ∈ S.erase i₀, gstar i (insert (i₀, u) (erasePigeon ρ' i)) :=
          heq1.symm.trans heq2
        exact sub_eq_sub_iff_add_eq_add.2 (by
          calc
            gh i₀ ρ' + ∑ i ∈ S.erase i₀, gh i (insert (i₀, u) (erasePigeon ρ' i)) =
                gstar i₀ ρ' +
                  ∑ i ∈ S.erase i₀, gstar i (insert (i₀, u) (erasePigeon ρ' i)) := hcomb
            _ = (∑ i ∈ S.erase i₀, gstar i (insert (i₀, u) (erasePigeon ρ' i))) +
                  gstar i₀ ρ' := add_comm _ _)
      obtain ⟨dh, hdh⟩ := hdelta
      refine ⟨fun i τ => dh i τ + gh i (insert (i₀, hstar) τ), fun ρ' hρ' => ?_⟩
      have hsub_hh : H'' ⊆ (H.erase h).erase hstar := by
        intro x hx
        have hx1 := Finset.mem_erase.1 hx
        have hx2 := Finset.mem_erase.1 hx1.2
        exact Finset.mem_erase.2 ⟨hx2.1, Finset.mem_erase.2 ⟨hx1.1, hx2.2⟩⟩
      have hins : IsMatchingOn S (H.erase h) (insert (i₀, hstar) ρ') :=
        isMatchingOn_insert hi₀ (Finset.mem_erase.2 ⟨hhne.symm, hhstar⟩)
          (isMatchingOn_mono_holes hρ' hsub_hh)
      have hi₀_dom : i₀ ∉ dom ρ' := by
        rw [hρ'.2.1]
        exact Finset.notMem_erase i₀ S
      have heq := hgh (insert (i₀, hstar) ρ') hins
      rw [← Finset.add_sum_erase _ _ hi₀, erasePigeon_insert_self hi₀_dom] at heq
      have hsum : ∑ i ∈ S.erase i₀, gh i (erasePigeon (insert (i₀, hstar) ρ') i) =
          ∑ i ∈ S.erase i₀, gh i (insert (i₀, hstar) (erasePigeon ρ' i)) :=
        Finset.sum_congr rfl fun i hi => by
          rw [erasePigeon_insert_of_ne (Ne.symm (Finset.mem_erase.1 hi).1)]
      rw [hsum] at heq
      rw [Finset.sum_add_distrib, ← hdh ρ' hρ']
      change f (insert (i₀, hstar) ρ') - gstar i₀ ρ' =
        (gh i₀ ρ' - gstar i₀ ρ') + ∑ i ∈ S.erase i₀, gh i (insert (i₀, hstar) (erasePigeon ρ' i))
      rw [heq, add_sub_right_comm]
    let bFun : α → α → Finset (α × β) → M := fun i₀ =>
      if h : i₀ ∈ S then Classical.choose (hsub_ex i₀ h) else fun _ _ => 0
    have hbFun : ∀ i₀ (hi₀ : i₀ ∈ S), bFun i₀ = Classical.choose (hsub_ex i₀ hi₀) :=
      fun i₀ hi₀ => dite_eq_left hi₀
    let a : α → Finset (α × β) → M := fun i τ =>
      if hex : ∃ i₀ ∈ S, (i₀, hstar) ∈ τ then
        bFun (Classical.choose hex) i (erasePigeon τ (Classical.choose hex))
      else
        gstar i τ
    refine ⟨a, fun ρ hρ => ?_⟩
    by_cases hhit : hstar ∈ ran ρ
    · obtain ⟨i₀, hi₀ρ⟩ := mem_ran_iff.1 hhit
      have hi₀S : i₀ ∈ S := hρ.2.1 ▸ mem_dom_iff.2 ⟨hstar, hi₀ρ⟩
      let ρ' : Finset (α × β) := erasePigeon ρ i₀
      have hρ' : IsMatchingOn (S.erase i₀) H' ρ' :=
        isMatchingOn_erasePigeon_erase_hole hρ hi₀ρ
      rw [← Finset.add_sum_erase _ _ hi₀S]
      have ha₀ : a i₀ (erasePigeon ρ i₀) = gstar i₀ ρ' := by
        refine dite_eq_right ?_
        rintro ⟨i₁, _, hi₁mem⟩
        have h1 : (i₁, hstar) ∈ ρ := (mem_erasePigeon.1 hi₁mem).1
        have hne : i₁ ≠ i₀ := (mem_erasePigeon.1 hi₁mem).2
        exact hne (Prod.mk.inj (hρ.1 (i₁, hstar) h1 (i₀, hstar) hi₀ρ (Or.inr rfl))).1
      have hsum_rest : ∑ i ∈ S.erase i₀, a i (erasePigeon ρ i) =
          ∑ i ∈ S.erase i₀,
            (Classical.choose (hsub_ex i₀ hi₀S)) i (erasePigeon ρ' i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
        have hex : ∃ i₁ ∈ S, (i₁, hstar) ∈ erasePigeon ρ i :=
          ⟨i₀, hi₀S, mem_erasePigeon.2 ⟨hi₀ρ, hne.symm⟩⟩
        have hchoose : Classical.choose hex = i₀ := by
          have hmem := (Classical.choose_spec hex).2
          exact (Prod.mk.inj (hρ.1 _ (mem_erasePigeon.1 hmem).1 _ hi₀ρ (Or.inr rfl))).1
        calc
          a i (erasePigeon ρ i) =
              bFun (Classical.choose hex) i
                (erasePigeon (erasePigeon ρ i) (Classical.choose hex)) :=
            dite_eq_left hex
          _ = bFun i₀ i (erasePigeon ρ' i) := by
            rw [hchoose, erasePigeon_comm]
          _ = Classical.choose (hsub_ex i₀ hi₀S) i (erasePigeon ρ' i) := by
            rw [hbFun i₀ hi₀S]
      rw [ha₀, hsum_rest, ← Classical.choose_spec (hsub_ex i₀ hi₀S) ρ' hρ',
        insert_erasePigeon_eq hρ.1 hi₀ρ, add_sub_cancel]
    · have hρ' : IsMatchingOn S H' ρ := by
        refine ⟨hρ.1, hρ.2.1, fun j hj => Finset.mem_erase.2 ⟨?_, hρ.2.2 hj⟩⟩
        rintro rfl
        exact hhit hj
      rw [hgstar ρ hρ']
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      refine dite_eq_right ?_
      rintro ⟨i₀, _, hi₀mem⟩
      exact hhit (mem_ran_iff.2 ⟨i₀, (mem_erasePigeon.1 hi₀mem).1⟩)

/-- **First-homology exactness on a single pigeon block.** Over any abelian group `M`, when
`2 * S.card ≤ H.card + 1`, every `1`-cycle `c` on matchings `(S, H)` is the boundary of an
antisymmetric `2`-chain `w`. -/
private theorem exactnessOnBlock {α β M : Type*} [DecidableEq α] [DecidableEq β] [AddCommGroup M] :
    ∀ (k : ℕ) (S : Finset α) (H : Finset β) (c : α → Finset (α × β) → M),
      S.card = k → 0 < k → 2 * k ≤ H.card + 1 →
      (∀ σ, IsMatchingOn S H σ → ∑ i ∈ S, c i (erasePigeon σ i) = 0) →
      ∃ w : α → α → Finset (α × β) → M,
        (∀ i j τ, w i j τ = -w j i τ) ∧
        (∀ i τ, w i i τ = 0) ∧
        (∀ i ∈ S, ∀ ρ, IsMatchingOn (S.erase i) H ρ →
          c i ρ = ∑ j ∈ S.erase i, w i j (erasePigeon ρ j))
  | 0, _, _, _, _, hpos, _, _ => absurd hpos (by omega)
  | 1, S, H, c, hScard, _, hHcard, hcycle => by
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 hScard
    obtain ⟨h, hh⟩ := Finset.card_pos.1 (by omega : 0 < H.card)
    refine ⟨fun _ _ _ => 0, fun _ _ _ => by simp, fun _ _ => rfl, fun i hi ρ hρ => ?_⟩
    have hi_eq : i = i₀ := Finset.mem_singleton.1 hi
    subst hi_eq
    have hρ0 : ρ = ∅ := by
      have hcard : ρ.card = 0 := by
        rw [← card_dom_eq hρ.1, hρ.2.1]
        simp
      exact Finset.card_eq_zero.1 hcard
    subst hρ0
    have hσ : IsMatchingOn {i} H (insert (i, h) ∅) :=
      ⟨isMatching_singleton (i, h), by simp [dom], by simp [ran, hh]⟩
    have h0 := hcycle (insert (i, h) ∅) hσ
    rw [Finset.sum_singleton,
      erasePigeon_insert_self (show i ∉ dom (∅ : Finset (α × β)) by simp [dom])] at h0
    simpa only [Finset.erase_singleton, Finset.sum_empty] using h0
  | k + 2, S, H, c, hScard, _, hHcard, hcycle => by
    classical
    obtain ⟨iLast, hiLast⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    let S' : Finset α := S.erase iLast
    have hS'card : S'.card = k + 1 := by
      rw [Finset.card_erase_of_mem hiLast, hScard]
      omega
    have ha_ex : ∃ a : α → Finset (α × β) → M,
        ∀ ρ, IsMatchingOn S' H ρ → c iLast ρ = ∑ j ∈ S', a j (erasePigeon ρ j) := by
      refine dropHole (k + 1) S' H (c iLast) hS'card (by omega) fun h hh => ?_
      refine ⟨fun i τ => -c i (insert (iLast, h) τ), fun ρ hρ => ?_⟩
      have hσ : IsMatchingOn S H (insert (iLast, h) ρ) := isMatchingOn_insert hiLast hh hρ
      have h0 := hcycle (insert (iLast, h) ρ) hσ
      have hiLast_dom : iLast ∉ dom ρ := by
        rw [hρ.2.1]
        exact Finset.notMem_erase iLast S
      rw [← Finset.add_sum_erase _ _ hiLast, erasePigeon_insert_self hiLast_dom] at h0
      have hsum : ∑ i ∈ S', c i (erasePigeon (insert (iLast, h) ρ) i) =
          ∑ i ∈ S', c i (insert (iLast, h) (erasePigeon ρ i)) :=
        Finset.sum_congr rfl fun i hi => by
          rw [erasePigeon_insert_of_ne (Ne.symm (Finset.mem_erase.1 hi).1)]
      rw [hsum] at h0
      rw [Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left h0
    obtain ⟨a, ha⟩ := ha_ex
    let c' : α → Finset (α × β) → M := fun i ρ =>
      if i = iLast then 0 else c i ρ + a i (erasePigeon ρ iLast)
    have hc'_cycle : ∀ σ, IsMatchingOn S H σ → ∑ i ∈ S, c' i (erasePigeon σ i) = 0 := by
      intro σ hσ
      rw [← Finset.add_sum_erase _ _ hiLast]
      have hzero : c' iLast (erasePigeon σ iLast) = 0 := ite_eq_left rfl
      rw [hzero, zero_add]
      have hsum : ∑ i ∈ S.erase iLast, c' i (erasePigeon σ i) =
          (∑ i ∈ S.erase iLast, c i (erasePigeon σ i)) +
          ∑ i ∈ S.erase iLast, a i (erasePigeon (erasePigeon σ iLast) i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ iLast := (Finset.mem_erase.1 hi).1
        simp only [c', ite_eq_right hne, erasePigeon_comm]
      have ha_eval : ∑ i ∈ S.erase iLast, a i (erasePigeon (erasePigeon σ iLast) i) =
          c iLast (erasePigeon σ iLast) :=
        (ha (erasePigeon σ iLast) (isMatchingOn_erasePigeon hσ iLast)).symm
      rw [hsum, ha_eval, add_comm,
        Finset.add_sum_erase S (fun i => c i (erasePigeon σ i)) hiLast]
      exact hcycle σ hσ
    have hslice : ∀ h ∈ H,
        ∃ wh : α → α → Finset (α × β) → M,
          (∀ i j τ, wh i j τ = -wh j i τ) ∧
          (∀ i τ, wh i i τ = 0) ∧
          (∀ i ∈ S', ∀ ρ', IsMatchingOn (S'.erase i) (H.erase h) ρ' →
            c' i (insert (iLast, h) ρ') = ∑ j ∈ S'.erase i, wh i j (erasePigeon ρ' j)) := by
      intro h hh
      have hH'card : (H.erase h).card = H.card - 1 := Finset.card_erase_of_mem hh
      refine exactnessOnBlock (k + 1) S' (H.erase h) (fun i ρ' => c' i (insert (iLast, h) ρ'))
        hS'card (by omega) (by omega) fun σ' hσ' => ?_
      have hσ : IsMatchingOn S H (insert (iLast, h) σ') := isMatchingOn_insert hiLast hh hσ'
      have h0 := hc'_cycle (insert (iLast, h) σ') hσ
      rw [← Finset.add_sum_erase _ _ hiLast,
        show c' iLast _ = 0 from ite_eq_left rfl, zero_add] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [erasePigeon_insert_of_ne (Ne.symm (Finset.mem_erase.1 hi).1)]
    let whFun : β → α → α → Finset (α × β) → M := fun h =>
      if hh : h ∈ H then Classical.choose (hslice h hh) else fun _ _ _ => 0
    have hwhFun : ∀ h (hh : h ∈ H), whFun h = Classical.choose (hslice h hh) :=
      fun h hh => dite_eq_left hh
    let w : α → α → Finset (α × β) → M := fun i j τ =>
      if i = iLast then
        if j ∈ S' then a j τ else 0
      else if j = iLast then
        if i ∈ S' then -a i τ else 0
      else if hex : ∃ h ∈ H, (iLast, h) ∈ τ then
        whFun (Classical.choose hex) i j (erasePigeon τ iLast)
      else
        0
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i j τ
      by_cases hi : i = iLast <;> by_cases hj : j = iLast
      · rw [hi, hj]
        have hnot : iLast ∉ S' := Finset.notMem_erase iLast S
        simp only [w, ite_true, hnot, ite_false, neg_zero]
      · rw [hi]
        simp only [w, ite_true, hj, ite_false]
        split_ifs <;> simp
      · rw [hj]
        simp only [w, hi, ite_false, ite_true]
        split_ifs <;> simp
      · simp only [w, hi, hj, ite_false]
        split_ifs with hex
        · rw [hwhFun _ (Classical.choose_spec hex).1]
          exact (Classical.choose_spec
            (hslice (Classical.choose hex) (Classical.choose_spec hex).1)).1 i j _
        · simp
    · intro i τ
      by_cases hi : i = iLast
      · rw [hi]
        have hnot : iLast ∉ S' := Finset.notMem_erase iLast S
        simp only [w, ite_true, hnot, ite_false]
      · simp only [w, hi, ite_false]
        split_ifs with hex
        · rw [hwhFun _ (Classical.choose_spec hex).1]
          exact (Classical.choose_spec
            (hslice (Classical.choose hex) (Classical.choose_spec hex).1)).2.1 i _
        · rfl
    · intro i hiS ρ hρ
      by_cases hi : i = iLast
      · rcases hi with rfl
        rw [ha ρ hρ]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [w, ite_true]
        exact (ite_eq_left hj).symm
      · have hiS' : i ∈ S' := Finset.mem_erase.2 ⟨hi, hiS⟩
        have hiLast_dom : iLast ∈ dom ρ := by
          rw [hρ.2.1]
          exact Finset.mem_erase.2 ⟨Ne.symm hi, hiLast⟩
        obtain ⟨h, hhρ⟩ := mem_dom_iff.1 hiLast_dom
        have hhH : h ∈ H := hρ.2.2 (mem_ran_iff.2 ⟨iLast, hhρ⟩)
        let ρ' : Finset (α × β) := erasePigeon ρ iLast
        have hρ' : IsMatchingOn (S'.erase i) (H.erase h) ρ' := by
          have h1 := isMatchingOn_erasePigeon_erase_hole hρ hhρ
          simpa only [S', Finset.erase_right_comm] using h1
        have hiLast_mem : iLast ∈ S.erase i := Finset.mem_erase.2 ⟨Ne.symm hi, hiLast⟩
        rw [← Finset.add_sum_erase _ _ hiLast_mem]
        have htermLast : w i iLast (erasePigeon ρ iLast) = -a i ρ' := by
          simp only [w, hi, ite_false, ite_true, hiS', ρ']
        have hsum_rest : ∑ j ∈ (S.erase i).erase iLast, w i j (erasePigeon ρ j) =
            ∑ j ∈ S'.erase i,
              (Classical.choose (hslice h hhH)) i j (erasePigeon ρ' j) := by
          rw [show (S.erase i).erase iLast = S'.erase i from Finset.erase_right_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjne : j ≠ iLast := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hj)).1
          have hex : ∃ h' ∈ H, (iLast, h') ∈ erasePigeon ρ j :=
            ⟨h, hhH, mem_erasePigeon.2 ⟨hhρ, hjne.symm⟩⟩
          have hchoose : Classical.choose hex = h := by
            have hmem := (Classical.choose_spec hex).2
            exact (Prod.mk.inj (hρ.1 _ (mem_erasePigeon.1 hmem).1 _ hhρ (Or.inl rfl))).2
          calc
            w i j (erasePigeon ρ j) =
                whFun (Classical.choose hex) i j (erasePigeon (erasePigeon ρ j) iLast) := by
              simp only [w, hi, hjne, ite_false]
              exact dite_eq_left hex
            _ = whFun h i j (erasePigeon ρ' j) := by
              rw [hchoose, erasePigeon_comm]
            _ = (Classical.choose (hslice h hhH)) i j (erasePigeon ρ' j) := by
              rw [hwhFun h hhH]
        rw [htermLast, hsum_rest,
          ← (Classical.choose_spec (hslice h hhH)).2.2 i hiS' ρ' hρ',
          insert_erasePigeon_eq hρ.1 hhρ]
        simp only [c', hi, ite_false, ρ']
        abel

end MatchingCombinatorics

/-! ### Matching vector space, projection, and pigeon-relation submodules -/

section MatchingModule

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- The free `R`-module on finite sets of pigeon–hole pairs. -/
private abbrev MatchingVec (m n : ℕ) (R : Type*) [CommRing R] :=
  Finset (Fin m × Fin n) →₀ R

private noncomputable def termVec (μ : (Fin m × Fin n) →₀ ℕ) (c : R) : MatchingVec m n R :=
  if IsMatching μ.support then Finsupp.single μ.support c else 0

private theorem termVec_zero (μ : (Fin m × Fin n) →₀ ℕ) :
    termVec (R := R) μ 0 = 0 := by
  simp [termVec]

private theorem termVec_add (μ : (Fin m × Fin n) →₀ ℕ) (a b : R) :
    termVec μ (a + b) = termVec μ a + termVec μ b := by
  unfold termVec
  split_ifs <;> simp

private theorem termVec_smul (μ : (Fin m × Fin n) →₀ ℕ) (r a : R) :
    termVec μ (r * a) = r • termVec μ a := by
  unfold termVec
  split_ifs <;> simp

/-- Project a multivariate polynomial onto `MatchingVec m n R`, mapping each monomial whose
support is a partial matching to `Finsupp.single μ.support c` and all other monomials to `0`. -/
private noncomputable def toMatchingVec :
    MvPolynomial (Fin m × Fin n) R →ₗ[R] MatchingVec m n R where
  toFun p := ∑ μ ∈ p.support, termVec μ (p.coeff μ)
  map_add' p q := by
    classical
    have h1 : ∑ μ ∈ (p + q).support, termVec μ ((p + q).coeff μ) =
        ∑ μ ∈ p.support ∪ q.support, termVec μ ((p + q).coeff μ) :=
      Finset.sum_subset (support_add) fun μ _ hnot => by
        rw [notMem_support_iff.1 hnot, termVec_zero]
    have h2 : ∑ μ ∈ p.support, termVec μ (p.coeff μ) =
        ∑ μ ∈ p.support ∪ q.support, termVec μ (p.coeff μ) :=
      Finset.sum_subset Finset.subset_union_left fun μ _ hnot => by
        rw [notMem_support_iff.1 hnot, termVec_zero]
    have h3 : ∑ μ ∈ q.support, termVec μ (q.coeff μ) =
        ∑ μ ∈ p.support ∪ q.support, termVec μ (q.coeff μ) :=
      Finset.sum_subset Finset.subset_union_right fun μ _ hnot => by
        rw [notMem_support_iff.1 hnot, termVec_zero]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => by
      rw [show (p + q).coeff μ = p.coeff μ + q.coeff μ from (lcoeff R μ).map_add p q, termVec_add]
  map_smul' r p := by
    rw [RingHom.id_apply]
    have hsub : (r • p).support ⊆ p.support := fun μ hμ => by
      rw [mem_support_iff] at hμ ⊢
      intro h0
      exact hμ (by simp [h0])
    have h1 : ∑ μ ∈ (r • p).support, termVec μ ((r • p).coeff μ) =
        ∑ μ ∈ p.support, termVec μ ((r • p).coeff μ) :=
      Finset.sum_subset hsub fun μ _ hnot => by
        rw [notMem_support_iff.1 hnot, termVec_zero]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => by
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, termVec_smul]

private theorem toMatchingVec_monomial (μ : (Fin m × Fin n) →₀ ℕ) (c : R) :
    toMatchingVec (monomial μ c) =
      if IsMatching μ.support then Finsupp.single μ.support c else 0 := by
  dsimp only [toMatchingVec, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∑ s ∈ (monomial μ c).support, termVec s ((monomial μ c).coeff s) =
      ∑ s ∈ ({μ} : Finset ((Fin m × Fin n) →₀ ℕ)), termVec s ((monomial μ c).coeff s) :=
    Finset.sum_subset support_monomial_subset fun s _ hnot => by
      rw [notMem_support_iff.1 hnot, termVec_zero]
  rw [h1, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl, termVec]

private theorem toMatchingVec_one :
    toMatchingVec (1 : MvPolynomial (Fin m × Fin n) R) = Finsupp.single ∅ 1 := by
  rw [show (1 : MvPolynomial (Fin m × Fin n) R) = monomial 0 1 from rfl,
    toMatchingVec_monomial, Finsupp.support_zero, ite_eq_left isMatching_empty]

private theorem toMatchingVec_X (v : Fin m × Fin n) :
    toMatchingVec (X v : MvPolynomial (Fin m × Fin n) R) = Finsupp.single {v} 1 := by
  rw [X, toMatchingVec_monomial]
  have hsupp : (Finsupp.single v 1 : (Fin m × Fin n) →₀ ℕ).support = {v} := by
    ext w
    simp [eq_comm]
  rw [hsupp, ite_eq_left (isMatching_singleton v)]

private theorem toMatchingVec_X_mul_X (u v : Fin m × Fin n) :
    toMatchingVec (X u * X v : MvPolynomial (Fin m × Fin n) R) =
      if IsMatching ({u, v} : Finset (Fin m × Fin n)) then Finsupp.single {u, v} 1 else 0 := by
  rw [show (X u * X v : MvPolynomial (Fin m × Fin n) R) =
      monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 by
        simp only [X, monomial_mul_monomial, one_mul],
    toMatchingVec_monomial]
  have hsupp : (Finsupp.single u 1 + Finsupp.single v 1 : (Fin m × Fin n) →₀ ℕ).support =
      {u, v} := by
    ext w
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hwu : u = w <;> by_cases hwv : v = w <;> simp [hwu, hwv, eq_comm]
  rw [hsupp]

/-- Linear operator on `MatchingVec m n R` corresponding to multiplication by `X v`. -/
private noncomputable def mulEdge (v : Fin m × Fin n) :
    MatchingVec m n R →ₗ[R] MatchingVec m n R where
  toFun q := q.sum fun ρ c => if IsMatching (insert v ρ) then Finsupp.single (insert v ρ) c else 0
  map_add' p q := by
    refine Finsupp.sum_add_index' (fun ρ => ?_) (fun ρ a b => ?_)
    · split_ifs <;> simp
    · split_ifs <;> simp
  map_smul' r p := by
    rw [RingHom.id_apply, Finsupp.sum_smul_index' (fun ρ => by split_ifs <;> simp),
      Finsupp.smul_sum]
    refine Finsupp.sum_congr fun ρ _ => ?_
    split_ifs <;> simp

private theorem mulEdge_single (v : Fin m × Fin n) (ρ : Finset (Fin m × Fin n)) (c : R) :
    mulEdge v (Finsupp.single ρ c) =
      if IsMatching (insert v ρ) then Finsupp.single (insert v ρ) c else 0 := by
  dsimp only [mulEdge, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finsupp.sum_single_index (by split_ifs <;> simp)

private theorem toMatchingVec_X_mul (v : Fin m × Fin n) (p : MvPolynomial (Fin m × Fin n) R) :
    toMatchingVec (X v * p) = mulEdge v (toMatchingVec p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial μ c =>
    have hmul : X v * monomial μ c = monomial (Finsupp.single v 1 + μ) c := by
      simp only [X, monomial_mul_monomial, one_mul]
    have hsupp : (Finsupp.single v 1 + μ).support = insert v μ.support := by
      ext w
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert]
      by_cases hvw : v = w
      · subst hvw
        simp
      · simp [hvw, eq_comm]
    rw [hmul, toMatchingVec_monomial, hsupp, toMatchingVec_monomial]
    by_cases hμ : IsMatching μ.support
    · rw [ite_eq_left hμ, mulEdge_single]
    · have hnot : ¬ IsMatching (insert v μ.support) :=
        fun hins => hμ (isMatching_mono hins (Finset.subset_insert v μ.support))
      rw [ite_eq_right hnot, ite_eq_right hμ, map_zero]
  | add p q hp hq =>
    rw [mul_add, map_add, map_add, map_add, hp, hq]

/-- The image of `x_ρ * algPHPPigeonPoly i` in `MatchingVec m n R` for a partial matching `ρ`
and pigeon `i ∉ dom ρ`: `single ρ 1 - ∑ j ∉ ran ρ, single (insert (i, j) ρ) 1`. -/
private noncomputable def pigeonRel (ρ : Finset (Fin m × Fin n)) (i : Fin m) :
    MatchingVec m n R :=
  Finsupp.single ρ 1 -
    ∑ j ∈ Finset.univ.filter (· ∉ ran ρ), Finsupp.single (insert (i, j) ρ) 1

private theorem toMatchingVec_algPHPPigeonPoly (i : Fin m) :
    toMatchingVec (algPHPPigeonPoly (R := R) i) = pigeonRel (∅ : Finset (Fin m × Fin n)) i := by
  simp only [algPHPPigeonPoly, sumEqOnePoly, map_sub, toMatchingVec_one, map_sum,
    toMatchingVec_X, pigeonRel]
  congr 1
  have hfilt : (Finset.univ.filter fun j : Fin n => j ∉ ran (∅ : Finset (Fin m × Fin n))) =
      Finset.univ := by
    ext j
    simp [ran]
  rw [hfilt]
  rfl

private theorem toMatchingVec_boolAxiom (v : Fin m × Fin n) :
    toMatchingVec (boolAxiom (R := R) v) = 0 := by
  simp only [boolAxiom, sq, map_sub, toMatchingVec_X_mul_X, Finset.pair_eq_singleton,
    ite_eq_left (isMatching_singleton v), toMatchingVec_X, sub_self]

private theorem toMatchingVec_funcAxiom {i : Fin m} {j j' : Fin n} (hjj' : j < j') :
    toMatchingVec (X (i, j) * X (i, j') : MvPolynomial (Fin m × Fin n) R) = 0 := by
  rw [toMatchingVec_X_mul_X]
  refine ite_eq_right fun h => ?_
  have heq := h (i, j) (Finset.mem_insert_self _ _) (i, j')
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Or.inl rfl)
  exact hjj'.ne (Prod.mk.inj heq).2

private theorem toMatchingVec_holeAxiom {i i' : Fin m} {j : Fin n} (hii' : i < i') :
    toMatchingVec (X (i, j) * X (i', j) : MvPolynomial (Fin m × Fin n) R) = 0 := by
  rw [toMatchingVec_X_mul_X]
  refine ite_eq_right fun h => ?_
  have heq := h (i, j) (Finset.mem_insert_self _ _) (i', j)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Or.inr rfl)
  exact hii'.ne (Prod.mk.inj heq).1

private theorem mulEdge_pigeonRel (v : Fin m × Fin n) {ρ : Finset (Fin m × Fin n)} {i : Fin m}
    (hρ : IsMatching ρ) (hi : i ∉ dom ρ) :
    mulEdge v (pigeonRel (R := R) ρ i) =
      if IsMatching (insert v ρ) ∧ v.1 ≠ i then pigeonRel (insert v ρ) i else 0 := by
  rcases v with ⟨i', j'⟩
  by_cases hins : IsMatching (insert (i', j') ρ)
  · by_cases hii' : i' = i
    · subst hii'
      rw [ite_eq_right (by simp)]
      have hj' : j' ∉ ran ρ := (isMatching_insert_iff hρ hi).1 hins
      simp only [pigeonRel, map_sub, mulEdge_single, ite_eq_left hins, map_sum]
      rw [Finset.sum_eq_single j']
      · rw [Finset.insert_idem, ite_eq_left hins, sub_self]
      · intro j _ hne
        refine ite_eq_right fun hbad => ?_
        have heq := hbad (i', j') (Finset.mem_insert_self _ _) (i', j)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Or.inl rfl)
        exact hne (Prod.mk.inj heq).2.symm
      · intro hnot
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j', hj'⟩) hnot
    · rw [ite_eq_left ⟨hins, hii'⟩]
      simp only [pigeonRel, map_sub, mulEdge_single, ite_eq_left hins, map_sum]
      congr 1
      have hi_dom' : i ∉ dom (insert (i', j') ρ) := by
        rw [dom_insert, Finset.mem_insert]
        rintro (rfl | h)
        · exact hii' rfl
        · exact hi h
      calc
        ∑ j ∈ Finset.univ.filter (· ∉ ran ρ),
            (if IsMatching (insert (i', j') (insert (i, j) ρ)) then
              Finsupp.single (insert (i', j') (insert (i, j) ρ)) (1 : R) else 0)
          = ∑ j ∈ (Finset.univ.filter (· ∉ ran ρ)).filter (· ≠ j'),
              Finsupp.single (insert (i, j) (insert (i', j') ρ)) (1 : R) := by
            symm
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjρ : j ∉ ran ρ := (Finset.mem_filter.1 hj).2
            rw [Finset.insert_comm (i', j') (i, j) ρ]
            by_cases hjj' : j = j'
            · subst hjj'
              rw [ite_eq_right (by simp)]
              symm
              refine ite_eq_right fun hbad => ?_
              have heq := hbad (i, j) (Finset.mem_insert_self _ _) (i', j)
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Or.inr rfl)
              exact hii' (Prod.mk.inj heq).1.symm
            · have hj_ran' : j ∉ ran (insert (i', j') ρ) := by
                rw [ran_insert, Finset.mem_insert]
                rintro (rfl | h)
                · exact hjj' rfl
                · exact hjρ h
              have hm := (isMatching_insert_iff hins hi_dom').2 hj_ran'
              rw [ite_eq_left hjj', ite_eq_left hm]
        _ = ∑ j ∈ Finset.univ.filter (· ∉ ran (insert (i', j') ρ)),
              Finsupp.single (insert (i, j) (insert (i', j') ρ)) (1 : R) := by
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ran_insert,
              Finset.mem_insert, not_or]
            tauto
  · rw [ite_eq_right (fun h => hins h.1)]
    simp only [pigeonRel, map_sub, mulEdge_single, ite_eq_right hins,
      map_sum, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right fun hbad => ?_
    exact hins (isMatching_mono hbad (Finset.insert_subset_insert _ (Finset.subset_insert _ _)))

/-- The submodule `relSubmodule k` spanned by all pigeon relations `pigeonRel ρ i` with `ρ` a
partial matching of size strictly less than `k` and `i ∉ dom ρ`. -/
private noncomputable def relSubmodule (m n : ℕ) (R : Type*) [CommRing R] (k : ℕ) :
    Submodule R (MatchingVec m n R) :=
  Submodule.span R
    {v | ∃ (ρ : Finset (Fin m × Fin n)) (i : Fin m),
      IsMatching ρ ∧ ρ.card < k ∧ i ∉ dom ρ ∧ v = pigeonRel ρ i}

private theorem relSubmodule_zero :
    relSubmodule m n R 0 = ⊥ := by
  have hempty : {v : MatchingVec m n R | ∃ (ρ : Finset (Fin m × Fin n)) (i : Fin m),
      IsMatching ρ ∧ ρ.card < 0 ∧ i ∉ dom ρ ∧ v = pigeonRel ρ i} = ∅ := by
    ext v
    simp
  rw [relSubmodule, hempty, Submodule.span_empty]

private theorem relSubmodule_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    relSubmodule m n R k₁ ≤ relSubmodule m n R k₂ := by
  refine Submodule.span_mono ?_
  rintro v ⟨ρ, i, hρ, hcard, hi, rfl⟩
  exact ⟨ρ, i, hρ, lt_of_lt_of_le hcard h, hi, rfl⟩

private theorem pigeonRel_mem_relSubmodule {k : ℕ} {ρ : Finset (Fin m × Fin n)} {i : Fin m}
    (hρ : IsMatching ρ) (hcard : ρ.card < k) (hi : i ∉ dom ρ) :
    pigeonRel (R := R) ρ i ∈ relSubmodule m n R k :=
  Submodule.subset_span ⟨ρ, i, hρ, hcard, hi, rfl⟩

private theorem card_le_of_mem_relSubmodule {k : ℕ} {q : MatchingVec m n R}
    (hq : q ∈ relSubmodule m n R k) : ∀ σ ∈ q.support, σ.card ≤ k := by
  refine Submodule.span_induction (p := fun q _ => ∀ σ ∈ q.support, σ.card ≤ k)
    ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨ρ, i, _, hcard, _, rfl⟩ σ hσ
    rcases Finset.mem_union.1 (Finsupp.support_sub hσ) with h1 | h2
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h1)
      omega
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h2)
      have hσeq : σ = insert (i, j) ρ := Finset.mem_singleton.1 (Finsupp.support_single_subset hj)
      rw [hσeq]
      exact (Finset.card_insert_le _ _).trans (by omega)
  · intro σ hσ
    simp at hσ
  · intro x y _ _ hx hy σ hσ
    rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h1 | h2
    · exact hx σ h1
    · exact hy σ h2
  · intro r x _ hx σ hσ
    exact hx σ (Finsupp.support_smul hσ)

private theorem mulEdge_mem_relSubmodule {k : ℕ} (v : Fin m × Fin n) {q : MatchingVec m n R}
    (hq : q ∈ relSubmodule m n R k) :
    mulEdge v q ∈ relSubmodule m n R (k + 1) := by
  refine Submodule.span_induction
    (p := fun q _ => mulEdge v q ∈ relSubmodule m n R (k + 1)) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨ρ, i, hρ, hcard, hi, rfl⟩
    rw [mulEdge_pigeonRel v hρ hi]
    split_ifs with h
    · have hi' : i ∉ dom (insert v ρ) := by
        rw [dom_insert, Finset.mem_insert]
        rintro (heq | hmem)
        · exact h.2 heq.symm
        · exact hi hmem
      exact pigeonRel_mem_relSubmodule h.1 ((Finset.card_insert_le v ρ).trans_lt (by omega)) hi'
    · exact Submodule.zero_mem _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

/-! ### Degree-drop closure of `relSubmodule` -/

/-- All partial matchings with domain exactly `S` (and holes in `Fin n`). -/
private def matchingsOn (S : Finset (Fin m)) : Finset (Finset (Fin m × Fin n)) :=
  Finset.univ.filter fun ρ => IsMatchingOn S Finset.univ ρ

private theorem mem_matchingsOn {S : Finset (Fin m)} {ρ : Finset (Fin m × Fin n)} :
    ρ ∈ matchingsOn S ↔ IsMatchingOn S Finset.univ ρ := by
  simp only [matchingsOn, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every element of `relSubmodule (k + 1)` splits into an element of `relSubmodule k` plus a
block-indexed linear combination of size-`k` pigeon relations. -/
private theorem mem_relSubmodule_succ_iff {k : ℕ} {q : MatchingVec m n R} :
    q ∈ relSubmodule m n R (k + 1) ↔
      ∃ q' ∈ relSubmodule m n R k, ∃ c : Fin m → Finset (Fin m × Fin n) → R,
        q = q' + ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1),
          ∑ i ∈ S, ∑ ρ ∈ matchingsOn (S.erase i), c i ρ • pigeonRel ρ i := by
  constructor
  · intro hq
    refine Submodule.span_induction
      (p := fun q _ => ∃ q' ∈ relSubmodule m n R k, ∃ c : Fin m → Finset (Fin m × Fin n) → R,
        q = q' + ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1),
          ∑ i ∈ S, ∑ ρ ∈ matchingsOn (S.erase i), c i ρ • pigeonRel ρ i) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨ρ₀, i₀, hρ₀, hcard, hi₀, rfl⟩
      by_cases hlt : ρ₀.card < k
      · refine ⟨pigeonRel ρ₀ i₀, pigeonRel_mem_relSubmodule hρ₀ hlt hi₀, fun _ _ => 0, ?_⟩
        simp
      · have hcard_eq : ρ₀.card = k := by omega
        let S₀ : Finset (Fin m) := insert i₀ (dom ρ₀)
        have hS₀_mem : S₀ ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1) := by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_insert_of_notMem hi₀, card_dom_eq hρ₀, hcard_eq]
        have hi₀_mem : i₀ ∈ S₀ := Finset.mem_insert_self _ _
        have hρ₀_mem : ρ₀ ∈ matchingsOn (S₀.erase i₀) := by
          rw [mem_matchingsOn]
          exact ⟨hρ₀, by simp only [S₀, Finset.erase_insert hi₀], Finset.subset_univ _⟩
        refine ⟨0, Submodule.zero_mem _,
          fun i ρ => if i = i₀ ∧ ρ = ρ₀ then (1 : R) else 0, ?_⟩
        rw [zero_add, Finset.sum_eq_single S₀]
        · rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single ρ₀]
            · simp
            · intro ρ _ hne
              simp [hne]
            · intro hnot
              exact absurd hρ₀_mem hnot
          · intro i _ hne
            refine Finset.sum_eq_zero fun ρ _ => ?_
            simp [hne]
          · intro hnot
            exact absurd hi₀_mem hnot
        · intro S _ hSne
          refine Finset.sum_eq_zero fun i hiS => Finset.sum_eq_zero fun ρ hρ => ?_
          by_cases heq : i = i₀ ∧ ρ = ρ₀
          · exfalso
            obtain ⟨rfl, rfl⟩ := heq
            have hdom := (mem_matchingsOn.1 hρ).2.1
            have : S = S₀ := by
              rw [← Finset.insert_erase hiS, ← hdom]
            exact hSne this
          · simp [heq]
        · intro hnot
          exact absurd hS₀_mem hnot
    · refine ⟨0, Submodule.zero_mem _, fun _ _ => 0, ?_⟩
      simp
    · rintro x y _ _ ⟨qx, hqx, cx, rfl⟩ ⟨qy, hqy, cy, rfl⟩
      refine ⟨qx + qy, Submodule.add_mem _ hqx hqy, fun i ρ => cx i ρ + cy i ρ, ?_⟩
      simp only [add_smul, Finset.sum_add_distrib]
      abel
    · rintro r x _ ⟨qx, hqx, cx, rfl⟩
      refine ⟨r • qx, Submodule.smul_mem _ r hqx, fun i ρ => r * cx i ρ, ?_⟩
      simp only [smul_add, Finset.smul_sum, mul_smul]
  · rintro ⟨q', hq', c, rfl⟩
    refine Submodule.add_mem _ (relSubmodule_mono (Nat.le_succ k) hq') ?_
    refine Submodule.sum_mem _ fun S hS => Submodule.sum_mem _ fun i hiS =>
      Submodule.sum_mem _ fun ρ hρ => Submodule.smul_mem _ _ ?_
    have hρon := mem_matchingsOn.1 hρ
    have hScard : S.card = k + 1 := (Finset.mem_powersetCard.1 hS).2
    have hcard : ρ.card < k + 1 := by
      rw [← card_dom_eq hρon.1, hρon.2.1, Finset.card_erase_of_mem hiS, hScard]
      omega
    have hi_dom : i ∉ dom ρ := by
      rw [hρon.2.1]
      exact Finset.notMem_erase i S
    exact pigeonRel_mem_relSubmodule hρon.1 hcard hi_dom

/-- Evaluate a single size-`k` pigeon relation at a size-`(k + 1)` matching `σ`. -/
private theorem pigeonRel_apply_of_card_gt {S : Finset (Fin m)} {i : Fin m}
    {ρ σ : Finset (Fin m × Fin n)} (hiS : i ∈ S)
    (hρ : IsMatchingOn (S.erase i) Finset.univ ρ) (hσ : IsMatching σ)
    (hσcard : σ.card = S.card) :
    pigeonRel (R := R) ρ i σ =
      if dom σ = S ∧ ρ = erasePigeon σ i then -1 else 0 := by
  have hρcard : ρ.card < σ.card := by
    rw [hσcard, ← card_dom_eq hρ.1, hρ.2.1, Finset.card_erase_of_mem hiS]
    have hpos : 0 < S.card := Finset.card_pos.2 ⟨i, hiS⟩
    omega
  have hρne : ρ ≠ σ := fun h => hρcard.ne (congrArg Finset.card h)
  simp only [pigeonRel, Finsupp.sub_apply, Finsupp.single_apply, ite_eq_right hρne, zero_sub,
    Finset.sum_apply']
  by_cases hcond : dom σ = S ∧ ρ = erasePigeon σ i
  · rw [ite_eq_left hcond]
    obtain ⟨hdomσ, rfl⟩ := hcond
    have hiσ : i ∈ dom σ := hdomσ ▸ hiS
    obtain ⟨j₀, hj₀σ⟩ := mem_dom_iff.1 hiσ
    have hj₀not : j₀ ∉ ran (erasePigeon σ i) := not_mem_ran_erasePigeon_of_mem hσ hj₀σ
    rw [Finset.sum_eq_single j₀]
    · rw [insert_erasePigeon_eq hσ hj₀σ, ite_eq_left rfl]
    · intro j _ hne
      refine ite_eq_right fun hins => ?_
      have hjσ : (i, j) ∈ σ := hins ▸ Finset.mem_insert_self _ _
      exact hne (Prod.mk.inj (hσ (i, j) hjσ (i, j₀) hj₀σ (Or.inl rfl))).2
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀not⟩) hnot
  · rw [ite_eq_right hcond, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right fun hins => ?_
    have hi_dom : i ∉ dom ρ := by
      rw [hρ.2.1]
      exact Finset.notMem_erase i S
    subst hins
    refine hcond ⟨?_, (erasePigeon_insert_self hi_dom).symm⟩
    rw [dom_insert, hρ.2.1, Finset.insert_erase hiS]

/-- Evaluate a single pigeon block sum at a size-`(k + 1)` matching `σ`. -/
private theorem block_sum_apply {k : ℕ} (c : Fin m → Finset (Fin m × Fin n) → R)
    {S₀ : Finset (Fin m)} (hS₀ : S₀.card = k + 1)
    {σ : Finset (Fin m × Fin n)} (hσ : IsMatchingOn S₀ Finset.univ σ) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1),
        ∑ i ∈ S, ∑ ρ ∈ matchingsOn (S.erase i), c i ρ • pigeonRel ρ i) σ =
      -∑ i ∈ S₀, c i (erasePigeon σ i) := by
  have hσcard : σ.card = k + 1 := by
    rw [← card_dom_eq hσ.1, hσ.2.1, hS₀]
  have hS₀_mem : S₀ ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1) :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS₀⟩
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single S₀]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hiS₀ => ?_
    have her_mem : erasePigeon σ i ∈ matchingsOn (S₀.erase i) :=
      mem_matchingsOn.2 (isMatchingOn_erasePigeon hσ i)
    rw [Finset.sum_eq_single (erasePigeon σ i)]
    · rw [pigeonRel_apply_of_card_gt hiS₀ (isMatchingOn_erasePigeon hσ i) hσ.1
        (hσcard.trans hS₀.symm), ite_eq_left ⟨hσ.2.1, rfl⟩, mul_neg_one]
    · intro ρ hρ hne
      rw [pigeonRel_apply_of_card_gt hiS₀ (mem_matchingsOn.1 hρ) hσ.1 (hσcard.trans hS₀.symm),
        ite_eq_right (fun h => hne h.2), mul_zero]
    · intro hnot
      exact absurd her_mem hnot
  · intro S hS hSne
    have hScard : S.card = k + 1 := (Finset.mem_powersetCard.1 hS).2
    refine Finset.sum_eq_zero fun i hiS => Finset.sum_eq_zero fun ρ hρ => ?_
    rw [pigeonRel_apply_of_card_gt hiS (mem_matchingsOn.1 hρ) hσ.1 (hσcard.trans hScard.symm),
      ite_eq_right (fun h => hSne (hσ.2.1.symm.trans h.1).symm), mul_zero]
  · intro hnot
    exact absurd hS₀_mem hnot

/-- A size-`k` block sum whose top-degree cycle condition vanishes already lies in
`relSubmodule k` whenever `2 * (k + 1) ≤ n + 1`. -/
private theorem block_sum_mem_relSubmodule {k : ℕ} (hk : 2 * (k + 1) ≤ n + 1)
    {S : Finset (Fin m)} (hScard : S.card = k + 1)
    (c : Fin m → Finset (Fin m × Fin n) → R)
    (hcycle : ∀ σ, IsMatchingOn S Finset.univ σ → ∑ i ∈ S, c i (erasePigeon σ i) = 0) :
    (∑ i ∈ S, ∑ ρ ∈ matchingsOn (S.erase i), c i ρ • pigeonRel ρ i) ∈
      relSubmodule m n R k := by
  have hHcard : 2 * (k + 1) ≤ (Finset.univ : Finset (Fin n)).card + 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hk
  obtain ⟨w, hanti, hdiag, hcw⟩ :=
    exactnessOnBlock (k + 1) S (Finset.univ : Finset (Fin n)) c hScard (by omega) hHcard hcycle
  have htop_zero :
      (∑ i ∈ S, ∑ ρ ∈ matchingsOn (S.erase i),
        c i ρ • ∑ j ∈ Finset.univ.filter (· ∉ ran ρ),
          Finsupp.single (insert (i, j) ρ) (1 : R)) = 0 := by
    ext σ
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
    by_cases hσ : IsMatchingOn S Finset.univ σ
    · have hterm : ∀ i ∈ S,
          ∑ ρ ∈ matchingsOn (S.erase i),
            c i ρ * ∑ j ∈ Finset.univ.filter (· ∉ ran ρ),
              (Finsupp.single (insert (i, j) ρ) (1 : R)) σ = c i (erasePigeon σ i) := by
        intro i hiS
        have her_mem : erasePigeon σ i ∈ matchingsOn (S.erase i) :=
          mem_matchingsOn.2 (isMatchingOn_erasePigeon hσ i)
        rw [Finset.sum_eq_single (erasePigeon σ i)]
        · have hiσ : i ∈ dom σ := hσ.2.1 ▸ hiS
          obtain ⟨j₀, hj₀σ⟩ := mem_dom_iff.1 hiσ
          have hj₀not : j₀ ∉ ran (erasePigeon σ i) := not_mem_ran_erasePigeon_of_mem hσ.1 hj₀σ
          rw [Finset.sum_eq_single j₀]
          · rw [insert_erasePigeon_eq hσ.1 hj₀σ, Finsupp.single_eq_same, mul_one]
          · intro j _ hne
            rw [Finsupp.single_eq_of_ne]
            intro hins
            have hjσ : (i, j) ∈ σ := hins ▸ Finset.mem_insert_self _ _
            exact hne (Prod.mk.inj (hσ.1 (i, j) hjσ (i, j₀) hj₀σ (Or.inl rfl))).2
          · intro hnot
            exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀not⟩) hnot
        · intro ρ hρ hne
          have hsum0 : ∑ j ∈ Finset.univ.filter (· ∉ ran ρ),
              (Finsupp.single (insert (i, j) ρ) (1 : R)) σ = 0 := by
            refine Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne fun hins => hne ?_
            have hi_dom : i ∉ dom ρ := by
              rw [(mem_matchingsOn.1 hρ).2.1]
              exact Finset.notMem_erase i S
            exact (erasePigeon_insert_self hi_dom).symm.trans (congrArg (fun τ => erasePigeon τ i)
              hins.symm)
          rw [hsum0, mul_zero]
        · intro hnot
          exact absurd her_mem hnot
      rw [Finset.sum_congr rfl hterm]
      exact hcycle σ hσ
    · refine Finset.sum_eq_zero fun i hiS => Finset.sum_eq_zero fun ρ hρ => ?_
      have hsum0 : ∑ j ∈ Finset.univ.filter (· ∉ ran ρ),
          (Finsupp.single (insert (i, j) ρ) (1 : R)) σ = 0 := by
        refine Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne fun hins => hσ ?_
        have hρon := mem_matchingsOn.1 hρ
        have hi_dom : i ∉ dom ρ := by
          rw [hρon.2.1]
          exact Finset.notMem_erase i S
        have hj_ran : j ∉ ran ρ := (Finset.mem_filter.1 hj).2
        rw [hins]
        exact ⟨(isMatching_insert_iff hρon.1 hi_dom).2 hj_ran,
          by rw [dom_insert, hρon.2.1, Finset.insert_erase hiS], Finset.subset_univ _⟩
      rw [hsum0, mul_zero]
  have hlower :
      (∑ i ∈ S, ∑ ρ ∈ matchingsOn (S.erase i), c i ρ • pigeonRel (R := R) ρ i) =
        ∑ i ∈ S, ∑ ρ ∈ matchingsOn (S.erase i), c i ρ • Finsupp.single ρ (1 : R) := by
    simp only [pigeonRel, smul_sub, Finset.sum_sub_distrib, htop_zero, sub_zero]
  rw [hlower]
  have hexpand :
      (∑ i ∈ S, ∑ ρ ∈ matchingsOn (S.erase i), c i ρ • Finsupp.single ρ (1 : R)) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ τ ∈ matchingsOn ((S.erase i).erase j),
          w i j τ • (Finsupp.single τ (1 : R) - pigeonRel τ j) := by
    refine Finset.sum_congr rfl fun i hiS => ?_
    have h1 : (∑ ρ ∈ matchingsOn (S.erase i), c i ρ • Finsupp.single ρ (1 : R)) =
        ∑ j ∈ S.erase i, ∑ ρ ∈ matchingsOn (S.erase i),
          w i j (erasePigeon ρ j) • Finsupp.single ρ (1 : R) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [hcw i hiS ρ (mem_matchingsOn.1 hρ), Finset.sum_smul]
    rw [h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hfib : (∑ ρ ∈ matchingsOn (S.erase i),
          w i j (erasePigeon ρ j) • Finsupp.single ρ (1 : R)) =
        ∑ τ ∈ matchingsOn ((S.erase i).erase j),
          ∑ ρ ∈ (matchingsOn (S.erase i)).filter (fun ρ => erasePigeon ρ j = τ),
            w i j (erasePigeon ρ j) • Finsupp.single ρ (1 : R) :=
      (Finset.sum_fiberwise_of_maps_to
        (fun ρ hρ => mem_matchingsOn.2 (isMatchingOn_erasePigeon (mem_matchingsOn.1 hρ) j)) _).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hτon := mem_matchingsOn.1 hτ
    have hj_dom : j ∉ dom τ := by
      rw [hτon.2.1]
      exact Finset.notMem_erase j (S.erase i)
    have hrel : Finsupp.single τ (1 : R) - pigeonRel τ j =
        ∑ h ∈ Finset.univ.filter (· ∉ ran τ), Finsupp.single (insert (j, h) τ) (1 : R) := by
      simp only [pigeonRel, sub_sub_cancel]
    rw [hrel, Finset.smul_sum]
    have hhole_ex : ∀ ρ ∈ (matchingsOn (S.erase i)).filter (fun ρ => erasePigeon ρ j = τ),
        ∃ h : Fin n, (j, h) ∈ ρ := fun ρ hρ =>
      mem_dom_iff.1 ((mem_matchingsOn.1 (Finset.mem_filter.1 hρ).1).2.1 ▸ hj)
    refine Finset.sum_bij (fun ρ hρ => Classical.choose (hhole_ex ρ hρ)) ?_ ?_ ?_ ?_
    · intro ρ hρ
      have hρon := mem_matchingsOn.1 (Finset.mem_filter.1 hρ).1
      have her : erasePigeon ρ j = τ := (Finset.mem_filter.1 hρ).2
      have hspec := Classical.choose_spec (hhole_ex ρ hρ)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← her]
      exact not_mem_ran_erasePigeon_of_mem hρon.1 hspec
    · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      have hρ₁on := mem_matchingsOn.1 (Finset.mem_filter.1 hρ₁).1
      have hρ₂on := mem_matchingsOn.1 (Finset.mem_filter.1 hρ₂).1
      have her₁ : erasePigeon ρ₁ j = τ := (Finset.mem_filter.1 hρ₁).2
      have her₂ : erasePigeon ρ₂ j = τ := (Finset.mem_filter.1 hρ₂).2
      have hspec₁ := Classical.choose_spec (hhole_ex ρ₁ hρ₁)
      have hspec₂ := Classical.choose_spec (hhole_ex ρ₂ hρ₂)
      have h1' : insert (j, Classical.choose (hhole_ex ρ₁ hρ₁)) τ = ρ₁ := by
        simpa only [her₁] using insert_erasePigeon_eq hρ₁on.1 hspec₁
      have h2' : insert (j, Classical.choose (hhole_ex ρ₂ hρ₂)) τ = ρ₂ := by
        simpa only [her₂] using insert_erasePigeon_eq hρ₂on.1 hspec₂
      rw [← h1', ← h2', heq]
    · intro h hh
      have hh_ran : h ∉ ran τ := (Finset.mem_filter.1 hh).2
      let ρ := insert (j, h) τ
      have hρon : IsMatchingOn (S.erase i) Finset.univ ρ :=
        ⟨(isMatching_insert_iff hτon.1 hj_dom).2 hh_ran,
          by rw [dom_insert, hτon.2.1, Finset.insert_erase hj], Finset.subset_univ _⟩
      have hρmem : ρ ∈ (matchingsOn (S.erase i)).filter (fun ρ => erasePigeon ρ j = τ) :=
        Finset.mem_filter.2 ⟨mem_matchingsOn.2 hρon, erasePigeon_insert_self hj_dom⟩
      refine ⟨ρ, hρmem, ?_⟩
      have hspec := Classical.choose_spec (hhole_ex ρ hρmem)
      exact (Prod.mk.inj (hρon.1 _ hspec _ (Finset.mem_insert_self _ _) (Or.inl rfl))).2
    · intro ρ hρ
      have hρon := mem_matchingsOn.1 (Finset.mem_filter.1 hρ).1
      have her : erasePigeon ρ j = τ := (Finset.mem_filter.1 hρ).2
      have hspec := Classical.choose_spec (hhole_ex ρ hρ)
      have h1' : insert (j, Classical.choose (hhole_ex ρ hρ)) τ = ρ := by
        simpa only [her] using insert_erasePigeon_eq hρon.1 hspec
      rw [her, h1']
  rw [hexpand]
  simp only [smul_sub, Finset.sum_sub_distrib]
  have hcancel :
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ τ ∈ matchingsOn ((S.erase i).erase j),
        w i j τ • Finsupp.single τ (1 : R)) = 0 := by
    let F : Fin m → Fin m → MatchingVec m n R := fun i j =>
      ∑ τ ∈ matchingsOn ((S.erase i).erase j), w i j τ • Finsupp.single τ (1 : R)
    have hFanti : ∀ i j, F i j = -F j i := by
      intro i j
      simp only [F, Finset.erase_right_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ _ => by rw [hanti i j τ, neg_smul]
    have hFdiag : ∀ i, F i i = 0 := by
      intro i
      refine Finset.sum_eq_zero fun τ _ => by rw [hdiag i τ, zero_smul]
    change ∑ i ∈ S, ∑ j ∈ S.erase i, F i j = 0
    have hadd_diag : (∑ i ∈ S, ∑ j ∈ S.erase i, F i j) = ∑ i ∈ S, ∑ j ∈ S, F i j := by
      refine Finset.sum_congr rfl fun i hiS => ?_
      rw [← Finset.add_sum_erase _ _ hiS, hFdiag i, zero_add]
    rw [hadd_diag, ← Finset.sum_product']
    let ltSet := (S ×ˢ S).filter fun p => p.1 < p.2
    let gtSet := (S ×ˢ S).filter fun p => p.2 < p.1
    let eqSet := (S ×ˢ S).filter fun p => p.1 = p.2
    have hpart : (∑ p ∈ S ×ˢ S, F p.1 p.2) =
        (∑ p ∈ ltSet, F p.1 p.2) + (∑ p ∈ eqSet, F p.1 p.2) + (∑ p ∈ gtSet, F p.1 p.2) := by
      have h1 : S ×ˢ S = ltSet ∪ (eqSet ∪ gtSet) := by
        ext ⟨i, j⟩
        simp only [ltSet, eqSet, gtSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · intro h
          rcases lt_trichotomy i j with hlt | heq | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr (Or.inl ⟨h, heq⟩)
          · exact Or.inr (Or.inr ⟨h, hgt⟩)
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hd1 : Disjoint ltSet (eqSet ∪ gtSet) := by
        rw [Finset.disjoint_left]
        intro ⟨i, j⟩ h1 h2
        have hlt : i < j := (Finset.mem_filter.1 h1).2
        rcases Finset.mem_union.1 h2 with he | hg
        · exact hlt.ne (Finset.mem_filter.1 he).2
        · exact lt_asymm hlt (Finset.mem_filter.1 hg).2
      have hd2 : Disjoint eqSet gtSet := by
        rw [Finset.disjoint_left]
        intro ⟨i, j⟩ h1 h2
        exact (Finset.mem_filter.1 h2).2.ne' (Finset.mem_filter.1 h1).2
      rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
    have heq0 : ∑ p ∈ eqSet, F p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun ⟨i, j⟩ hp => by
        have hij : i = j := (Finset.mem_filter.1 hp).2
        subst hij
        exact hFdiag i
    have hgt : ∑ p ∈ gtSet, F p.1 p.2 = -∑ p ∈ ltSet, F p.1 p.2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        obtain ⟨hprod, hgt⟩ := Finset.mem_filter.1 hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.1 hprod
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj, hi⟩, hgt⟩
      · intro ⟨a, b⟩ _ ⟨c, d⟩ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro ⟨i, j⟩ hp
        obtain ⟨hprod, hlt⟩ := Finset.mem_filter.1 hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.1 hprod
        exact ⟨(j, i), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj, hi⟩, hlt⟩, rfl⟩
      · intro ⟨i, j⟩ _
        exact hFanti i j
    rw [hpart, heq0, add_zero, hgt, add_neg_cancel]
  rw [hcancel, zero_sub]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hiS =>
    Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun τ hτ => Submodule.smul_mem _ _ ?_)
  have hτon := mem_matchingsOn.1 hτ
  have hj_dom : j ∉ dom τ := by
    rw [hτon.2.1]
    exact Finset.notMem_erase j (S.erase i)
  have hpos_erase : 0 < (S.erase i).card := Finset.card_pos.2 ⟨j, hj⟩
  have hτcard : τ.card < k := by
    rw [← card_dom_eq hτon.1, hτon.2.1, Finset.card_erase_of_mem hj]
    have hSi : (S.erase i).card = k := by
      rw [Finset.card_erase_of_mem hiS, hScard]
      omega
    omega
  exact pigeonRel_mem_relSubmodule hτon.1 hτcard hj_dom

/-- **Degree-drop closure.** When `2 * (k + 1) ≤ n + 1`, any element of `relSubmodule (k + 1)`
supported only on matchings of size at most `k` already lies in `relSubmodule k`. -/
private theorem mem_relSubmodule_of_support_card_le {k : ℕ} (hk : 2 * (k + 1) ≤ n + 1)
    {q : MatchingVec m n R} (hq : q ∈ relSubmodule m n R (k + 1))
    (hcard : ∀ σ ∈ q.support, σ.card ≤ k) :
    q ∈ relSubmodule m n R k := by
  obtain ⟨q', hq', c, rfl⟩ := mem_relSubmodule_succ_iff.1 hq
  refine Submodule.add_mem _ hq' (Submodule.sum_mem _ fun S hS => ?_)
  have hScard : S.card = k + 1 := (Finset.mem_powersetCard.1 hS).2
  refine block_sum_mem_relSubmodule hk hScard c fun σ hσ => ?_
  have hσcard : σ.card = k + 1 := by
    rw [← card_dom_eq hσ.1, hσ.2.1, hScard]
  let total : MatchingVec m n R :=
    q' + ∑ S' ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1),
      ∑ i ∈ S', ∑ ρ ∈ matchingsOn (S'.erase i), c i ρ • pigeonRel (R := R) ρ i
  have hq0 : total σ = 0 := by
    by_contra hne
    have hle := hcard σ (Finsupp.mem_support_iff.2 hne)
    omega
  have hq'0 : q' σ = 0 := by
    by_contra hne
    have hle := card_le_of_mem_relSubmodule hq' σ (Finsupp.mem_support_iff.2 hne)
    omega
  dsimp only [total] at hq0
  rw [Finsupp.add_apply, hq'0, zero_add, block_sum_apply c hScard hσ, neg_eq_zero] at hq0
  exact hq0

/-- Iterated degree-drop closure: `Finsupp.single ∅ 1 ∉ relSubmodule d` whenever `2 * d ≤ n + 1`
and `R` is nontrivial. -/
private theorem single_empty_not_mem_relSubmodule [Nontrivial R] :
    ∀ {d : ℕ}, 2 * d ≤ n + 1 →
      Finsupp.single (∅ : Finset (Fin m × Fin n)) (1 : R) ∉ relSubmodule m n R d
  | 0, _, hmem => by
    rw [relSubmodule_zero, Submodule.mem_bot] at hmem
    have h10 : (1 : R) = 0 := by
      have := congrArg (fun q : MatchingVec m n R => q ∅) hmem
      simpa only [Finsupp.single_eq_same, Finsupp.zero_apply] using this
    exact one_ne_zero h10
  | d + 1, hd, hmem => by
    have hprev : Finsupp.single (∅ : Finset (Fin m × Fin n)) (1 : R) ∈ relSubmodule m n R d := by
      refine mem_relSubmodule_of_support_card_le hd hmem fun σ hσ => ?_
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)
      simp
    exact single_empty_not_mem_relSubmodule (by omega) hprev

/-! ### The PC invariant submodule for `algFPHP` -/

/-- The polynomial calculus invariant submodule for `algFPHP m n R` at degree `d`: polynomials
whose matching projection lies in `relSubmodule d`. -/
private noncomputable def fphpInvariant (m n : ℕ) (R : Type*) [CommRing R] (d : ℕ) :
    Submodule R (MvPolynomial (Fin m × Fin n) R) :=
  (relSubmodule m n R d).comap toMatchingVec

private theorem mem_fphpInvariant {d : ℕ} {p : MvPolynomial (Fin m × Fin n) R} :
    p ∈ fphpInvariant m n R d ↔ toMatchingVec p ∈ relSubmodule m n R d :=
  Iff.rfl

private theorem mem_support_of_mem_support_toMatchingVec {p : MvPolynomial (Fin m × Fin n) R}
    {σ : Finset (Fin m × Fin n)} (hσ : σ ∈ (toMatchingVec p).support) :
    ∃ μ ∈ p.support, μ.support = σ := by
  change σ ∈ (∑ μ ∈ p.support, termVec μ (p.coeff μ)).support at hσ
  obtain ⟨μ, hμ, hσμ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hσ)
  unfold termVec at hσμ
  by_cases hm : IsMatching μ.support
  · rw [ite_eq_left hm] at hσμ
    exact ⟨μ, hμ, (Finset.mem_singleton.1 (Finsupp.support_single_subset hσμ)).symm⟩
  · rw [ite_eq_right hm] at hσμ
    simp at hσμ

private theorem degree_add_one_le_totalDegree_X_mul {v : Fin m × Fin n}
    {p : MvPolynomial (Fin m × Fin n) R} {μ : (Fin m × Fin n) →₀ ℕ}
    (hμ : μ ∈ p.support) :
    (μ.sum fun _ k => k) + 1 ≤ (X v * p).totalDegree := by
  have hcoeff : (X v * p).coeff (Finsupp.single v 1 + μ) = p.coeff μ := by
    rw [X, coeff_monomial_mul']
    simp
  have hmem : Finsupp.single v 1 + μ ∈ (X v * p).support := by
    rw [mem_support_iff, hcoeff]
    exact mem_support_iff.1 hμ
  have hle : (Finsupp.single v 1 + μ).sum (fun _ k => k) ≤ (X v * p).totalDegree :=
    Finset.le_sup (f := fun s : (Fin m × Fin n) →₀ ℕ => s.sum fun _ k => k) hmem
  have hsum : (Finsupp.single v 1 + μ).sum (fun _ k => k) = (μ.sum fun _ k => k) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm]
  omega

private theorem card_support_le_sum (μ : (Fin m × Fin n) →₀ ℕ) :
    μ.support.card ≤ μ.sum fun _ k => k := by
  rw [Finsupp.sum]
  calc
    μ.support.card = ∑ _v ∈ μ.support, 1 := by simp
    _ ≤ ∑ v ∈ μ.support, μ v := Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)

/-- Multiplying by a variable preserves `fphpInvariant d` within degree `d` when `2 * d ≤ n + 1`. -/
private theorem mulVar_mem_fphpInvariant {d : ℕ} (hd : 2 * d ≤ n + 1)
    (v : Fin m × Fin n) (p : MvPolynomial (Fin m × Fin n) R)
    (hp : p ∈ fphpInvariant m n R d) (hXp : (X v * p).totalDegree ≤ d) :
    X v * p ∈ fphpInvariant m n R d := by
  rw [mem_fphpInvariant, toMatchingVec_X_mul]
  cases d with
  | zero =>
    have hp0 : p = 0 := by
      by_contra hne
      obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.2 hne
      have h1 := degree_add_one_le_totalDegree_X_mul (v := v) hμ
      omega
    rw [hp0, map_zero, map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    have hcard : ∀ σ ∈ (toMatchingVec p).support, σ.card ≤ k := by
      intro σ hσ
      obtain ⟨μ, hμ, rfl⟩ := mem_support_of_mem_support_toMatchingVec hσ
      have h1 := card_support_le_sum μ
      have h2 := degree_add_one_le_totalDegree_X_mul (v := v) hμ
      omega
    exact mulEdge_mem_relSubmodule v (mem_relSubmodule_of_support_card_le hd hp hcard)

/-- Over any nontrivial commutative ring, when `0 < n` every pigeon axiom has total degree `1`. -/
public theorem totalDegree_algPHPPigeonPoly_eq_one [Nontrivial R] (hn : 0 < n) (i : Fin m) :
    (algPHPPigeonPoly (m := m) (n := n) (R := R) i).totalDegree = 1 := by
  classical
  apply le_antisymm (totalDegree_algPHPPigeonPoly_le i)
  let j₀ : Fin n := ⟨0, hn⟩
  have hcoeff : (algPHPPigeonPoly (m := m) (n := n) (R := R) i).coeff
      (Finsupp.single (i, j₀) 1) = -1 := by
    simp only [algPHPPigeonPoly, sumEqOnePoly, AddMonoidAlgebra.coeff_sub_apply,
      MvPolynomial.coeff_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_X]
    have h0ne : (0 : (Fin m × Fin n) →₀ ℕ) ≠ Finsupp.single (i, j₀) 1 := by
      intro h0
      have := congrArg (fun s : (Fin m × Fin n) →₀ ℕ => s (i, j₀)) h0
      simp at this
    rw [ite_eq_right h0ne, zero_sub]
    congr 1
    rw [Finset.sum_eq_single j₀]
    · exact ite_eq_left rfl
    · intro j _ hne
      refine ite_eq_right fun heq => hne ?_
      exact (Prod.mk.inj (Finsupp.single_left_injective one_ne_zero heq)).2
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  have hmem : Finsupp.single (i, j₀) 1 ∈
      (algPHPPigeonPoly (m := m) (n := n) (R := R) i).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]; exact neg_ne_zero.2 one_ne_zero
  have hle : (Finsupp.single (i, j₀) 1).degree ≤
      (algPHPPigeonPoly (m := m) (n := n) (R := R) i).totalDegree :=
    MvPolynomial.le_totalDegree hmem
  simpa only [Finsupp.degree_single] using hle

/-- Every axiom of `algFPHP m n R` of total degree at most `d` lies in `fphpInvariant d` when
`n ≥ 1`. -/
private theorem mem_fphpInvariant_of_mem_algFPHP [Nontrivial R] (hn : 0 < n) {d : ℕ}
    {f : MvPolynomial (Fin m × Fin n) R} (hf : f ∈ algFPHP m n R) (hdeg : f.totalDegree ≤ d) :
    f ∈ fphpInvariant m n R d := by
  rw [mem_fphpInvariant]
  rcases mem_algFPHP.1 hf with h | ⟨v, rfl⟩
  · rcases mem_algFPHPConstraints.1 h with ⟨i, rfl⟩ | ⟨i, j, j', hjj', rfl⟩ |
        ⟨i, i', j, hii', rfl⟩
    · have hpos : 0 < d := by
        have h1 := totalDegree_algPHPPigeonPoly_eq_one (m := m) (n := n) (R := R) hn i
        omega
      rw [toMatchingVec_algPHPPigeonPoly]
      exact pigeonRel_mem_relSubmodule isMatching_empty
        (by simpa only [Finset.card_empty] using hpos) (by simp [dom])
    · rw [toMatchingVec_funcAxiom hjj']
      exact Submodule.zero_mem _
    · rw [toMatchingVec_holeAxiom hii']
      exact Submodule.zero_mem _
  · rw [toMatchingVec_boolAxiom]
    exact Submodule.zero_mem _

end MatchingModule

end Algebraic

open Algebraic

/-! ### Main degree lower bounds for `algFPHP` -/

/-- **Razborov (1998) / Impagliazzo–Pudlák–Sgall (1999) degree lower bound for `algFPHP`.**
Over any nontrivial commutative ring `R`, for `n ≥ 1` holes and any number `m` of pigeons,
`algFPHP m n R` has no polynomial calculus refutation of degree at most `⌈n / 2⌉ = (n + 1) / 2`.
Whereas [Razborov1998] and [ImpagliazzoPudlakSgall1999] state the bound over fields (of arbitrary
characteristic), this formalization generalizes it to every nontrivial commutative ring `R`
(including `ℤ` and rings with zero divisors). For `n = 0 < m`, `algFPHP m 0 R` is refutable in
degree `0` (`Cslib.Logic.PL.Algebraic.pc_refutableInDegree_algFPHP_zero`). -/
public theorem PC.not_refutableInDegree_algFPHP {m n d : ℕ} {R : Type*}
    [CommRing R] [Nontrivial R] (hn : 0 < n) (hd : d ≤ (n + 1) / 2) :
    ¬ PC.RefutableInDegree (algFPHP m n R) d := by
  rintro ⟨ls, hls, h1, hdeg⟩
  have h2d : 2 * d ≤ n + 1 := by omega
  have hmem := hls.mem_of_degree_le hdeg (fphpInvariant m n R d)
    (fun _ hf hfd => mem_fphpInvariant_of_mem_algFPHP hn hf hfd)
    (fun v p hp hXp => mulVar_mem_fphpInvariant h2d v p hp hXp) 1 h1
  rw [mem_fphpInvariant, toMatchingVec_one] at hmem
  exact single_empty_not_mem_relSubmodule h2d hmem

/-- Every polynomial calculus refutation of `algFPHP m n R` (`n ≥ 1`) over any nontrivial
commutative ring `R` has degree strictly greater than `⌈n / 2⌉ = (n + 1) / 2` (i.e., at least
`⌈n / 2⌉ + 1`). -/
public theorem PC.ceil_half_lt_degree_of_algFPHP {m n : ℕ} {R : Type*}
    [CommRing R] [Nontrivial R] (hn : 0 < n)
    {ls : List (MvPolynomial (Fin m × Fin n) R)}
    (hls : PC.IsProof (algFPHP m n R) ls) (h1 : (1 : MvPolynomial (Fin m × Fin n) R) ∈ ls) :
    (n + 1) / 2 < PC.degree ls := by
  by_contra hle
  exact PC.not_refutableInDegree_algFPHP hn (Nat.le_of_not_lt hle)
    ⟨ls, hls, h1, le_rfl⟩

/-- **Nullstellensatz degree lower bound for `algFPHP`.** Over any nontrivial commutative ring
`R`, for `n ≥ 1` holes and any number `m` of pigeons, `algFPHP m n R` has no Nullstellensatz
refutation of degree at most `⌈n / 2⌉ = (n + 1) / 2` (derived from the PC bound; unlike PC, this
threshold is not sharp for Nullstellensatz in general). -/
public theorem NS.not_refutableInDegree_algFPHP {m n d : ℕ} {R : Type*}
    [CommRing R] [Nontrivial R] (hn : 0 < n) (hd : d ≤ (n + 1) / 2) :
    ¬ NS.RefutableInDegree (algFPHP m n R) d := fun h =>
  PC.not_refutableInDegree_algFPHP hn hd (.of_ns h)

/-- Every Nullstellensatz refutation of `algFPHP m n R` (`n ≥ 1`) over any nontrivial commutative
ring `R` has degree strictly greater than `⌈n / 2⌉ = (n + 1) / 2` (i.e., at least `⌈n / 2⌉ + 1`). -/
public theorem NS.ceil_half_lt_degree_of_algFPHP {m n : ℕ} {R : Type*}
    [CommRing R] [Nontrivial R] (hn : 0 < n)
    {P : Fin (algFPHP m n R).length → MvPolynomial (Fin m × Fin n) R}
    (hP : NS.IsProof (algFPHP m n R) P 1) :
    (n + 1) / 2 < NS.degree (algFPHP m n R) P := by
  by_contra hle
  exact NS.not_refutableInDegree_algFPHP hn (Nat.le_of_not_lt hle)
    ⟨P, hP, le_rfl⟩

end Cslib.Logic.PL
