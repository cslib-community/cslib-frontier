/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Dependence
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Collapse of hierarchies built from dependence systems

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §7, pp. 565–566] build classes of
languages from a family `𝔻 = (Dᵢ)_{i ∈ I}` of dependence systems: `L ∈ 𝓛_{m,𝔻}` if every subset
of `L` with fewer than `m` elements is `Dᵢ`-independent for some `i`. For `𝔻 = {D_p, D_s}` and
`m = n + 1` these are the `n`-ps-codes.

This file proves, for an arbitrary set `S`:

* Proposition 7.1: the classes `𝓛_{m,𝔻}` decrease as `m` grows (`IsMIndependent.anti`);
* Proposition 7.2 for dependence systems: every `Dᵢ`-independent set lies in `𝓛_{m,𝔻}`
  (`IsMIndependent.of_notMem`);
* Theorem 7.5(b): if `I` is finite, each `Dᵢ` is an `nᵢ`-dependence system and
  `m > ∑ᵢ (nᵢ - 1)`, then `𝓛_{m,𝔻} = ⋃ᵢ 𝓛_{Dᵢ}` (`isMIndependent_iff_exists_notMem`). The
  collapse of the `n`-ps-code hierarchy at `n = 4` is the case `n_p = n_s = 3`
  (Example 7.2);
* Theorem 7.6(a): if membership in `⋃ᵢ 𝓛_{Dᵢ}` is decided by finite subsets, the limit
  `⋂ₘ 𝓛_{m,𝔻}` is `⋃ᵢ 𝓛_{Dᵢ}` (`forall_isMIndependent_iff_exists_notMem`).
-/

@[expose] public section

namespace Cslib.Language

variable {S ι : Type*}

/-- The class `𝓛_{m,𝔻}` of [JurgensenKonstantinidis1997, §7]: every subset of `L` with fewer than
`m` elements is independent for some member of the family `D`. -/
def IsMIndependent (m : ℕ) (D : ι → Set (Set S)) (L : Set S) : Prop :=
  ∀ L' ⊆ L, L'.encard < m → ∃ i, L' ∉ D i

/-- **[JurgensenKonstantinidis1997, Proposition 7.1]** The classes `𝓛_{m,𝔻}` decrease as `m`
grows. -/
theorem IsMIndependent.anti {m n : ℕ} (hmn : m ≤ n) {D : ι → Set (Set S)} {L : Set S}
    (h : IsMIndependent n D L) : IsMIndependent m D L :=
  fun L' hL' hc => h L' hL' (hc.trans_le (by exact_mod_cast hmn))

/-- Subsets of sets in `𝓛_{m,𝔻}` are in `𝓛_{m,𝔻}`. -/
theorem IsMIndependent.mono {m : ℕ} {D : ι → Set (Set S)} {L M : Set S}
    (h : IsMIndependent m D M) (hLM : L ⊆ M) : IsMIndependent m D L :=
  fun L' hL' hc => h L' (hL'.trans hLM) hc

/-- **[JurgensenKonstantinidis1997, Proposition 7.2]** Every set that is independent for one
member of a family of dependence systems lies in `𝓛_{m,𝔻}`. -/
theorem IsMIndependent.of_notMem {m : ℕ} {D : ι → Set (Set S)}
    (hD : ∀ i, IsDependenceSystem (D i)) {L : Set S} {i : ι} (hL : L ∉ D i) :
    IsMIndependent m D L :=
  fun _ hL' _ => ⟨i, fun h => hL ((hD i).mem_of_subset h hL')⟩

/-- **[JurgensenKonstantinidis1997, Theorem 7.5(b)]** For finitely many `nᵢ`-dependence systems
`Dᵢ` and `m > ∑ᵢ (nᵢ - 1)`, a set lies in `𝓛_{m,𝔻}` iff it is `Dᵢ`-independent for some `i`.
If `L` were dependent for every `Dᵢ`, the union of witnesses `Lᵢ ⊆ L` with `|Lᵢ| ≤ nᵢ - 1` would
be a subset with fewer than `m` elements dependent for every `Dᵢ`. -/
theorem isMIndependent_iff_exists_notMem [Fintype ι] {m : ℕ} {n : ι → ℕ}
    {D : ι → Set (Set S)} (hD : ∀ i, IsNDependenceSystem (n i) (D i))
    (hm : ∑ i, (n i - 1) < m) {L : Set S} :
    IsMIndependent m D L ↔ ∃ i, L ∉ D i := by
  classical
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => .of_notMem (fun i => (hD i).isDependenceSystem) hi⟩
  by_contra hcon
  push Not at hcon
  have hw : ∀ i, ∃ L' ⊆ L, L'.encard < n i ∧ L'.Nonempty ∧ L' ∈ D i :=
    fun i => ((hD i) L).mp (hcon i)
  choose W hWL hWc _ hWD using hw
  have hfin : ∀ i, (W i).Finite := fun i => Set.finite_of_encard_le_coe (hWc i).le
  let F : Finset S := Finset.univ.biUnion fun i => (hfin i).toFinset
  have hF : (F : Set S) = ⋃ i, W i := by
    ext x
    simp [F]
  have hcard : F.card ≤ ∑ i, (n i - 1) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
    have := hWc i
    rw [(hfin i).encard_eq_coe_toFinset_card] at this
    have := ENat.natCast_lt_natCast.mp this
    omega
  obtain ⟨i, hi⟩ := h F (by rw [hF]; exact Set.iUnion_subset hWL)
    (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hcard.trans_lt hm)
  refine hi ((hD i).isDependenceSystem.mem_of_subset (hWD i) ?_)
  rw [hF]
  exact Set.subset_iUnion W i

/-- **[JurgensenKonstantinidis1997, Theorem 7.6(a)]** If membership in `⋃ᵢ 𝓛_{Dᵢ}` is decided
by the finite subsets, then `⋂ₘ 𝓛_{m,𝔻} = ⋃ᵢ 𝓛_{Dᵢ}`. -/
theorem forall_isMIndependent_iff_exists_notMem {D : ι → Set (Set S)}
    (hD : ∀ i, IsDependenceSystem (D i))
    (hsub : ∀ L : Set S, (∃ i, L ∉ D i) ↔ ∀ F ⊆ L, F.Finite → ∃ i, F ∉ D i) {L : Set S} :
    (∀ m, IsMIndependent m D L) ↔ ∃ i, L ∉ D i := by
  refine ⟨fun h => (hsub L).mpr fun F hF hfin => h (F.ncard + 1) F hF ?_,
    fun ⟨i, hi⟩ _ => .of_notMem hD hi⟩
  rw [hfin.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card F hfin]
  exact_mod_cast Nat.lt_succ_self _

end Cslib.Language
