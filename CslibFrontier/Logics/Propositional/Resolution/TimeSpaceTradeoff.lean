/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/
module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.PebblingSpace
public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unconditional Resolution Time–Space Tradeoffs via XOR-Pebbling on Layered Expander DAGs

Formalizes unconditional Resolution clause-space vs. proof-length (time) tradeoffs for
bounded-width CNFs with linear-size unconstrained refutations in the sublinear-space regime
`s ≤ Ω(N^{2/3})`, following the XOR-substitution clause-space framework of Ben-Sasson and Nordström
[BenSassonNordstrom2011] and the stacked-expander pebbling tradeoff exposition of Nordström
[Nordstrom2013] (cf. [Nordstrom2015Survey], [BussNordstrom2021], and Ben-Sasson's variable-space
precursor [BenSasson2009], [BenSassonWigderson2001], [AlekhnovichBenSassonRazborovWigderson2002]).

## Scope

* The subsequent superlinear-space (`s ≥ N^{1+ε}`) Resolution time–space tradeoff of
  Beame–Beck–Impagliazzo [BeameBeckImpagliazzo2016] is **not** formalized in this module.
* The black-pebbling clause-space upper bound (`refutableInSpace_xorPebbling_of_blackPebblable`)
  and the footprint-bounded chunked black-white pebbling simulation
  (`chunkedBWPebbling_of_refutableInSpaceAndTime_xorPebbling`) live in
  `CslibFrontier.Logics.Propositional.Resolution.PebblingSpace`.
* The separating `6`-CNF family is **non-explicit** (existential `∃ f` in the bipartite expander
  wiring `exists_bipartite_vertex_expander`).

## Main results

1. **Bipartite vertex-expander existence (`exists_bipartite_vertex_expander`)**: proves existence of
   a `20`-left-bounded `(m / 100, 6)`-vertex expander over `Fin m`.
2. **Layered binarized expander DAG (`layeredExpanderDAG`, `blackPebblable_layeredExpanderDAG`)**:
   constructs a finite acyclic in-degree-`≤ 2` DAG family over `LayeredVertex k m 20` with
   `O(k + log m)` black-pebbling budget.
3. **Chunked pebbling and Resolution time–space tradeoff
   (`le_length_of_chunkedBWPebbling_layeredExpanderDAG`,
   `length_lowerBound_xorPebbling_layeredExpanderDAG`,
   `unconditional_resolution_time_space_tradeoff`, `exists_exponential_time_space_tradeoff`)**:
   the `6`-CNF `xorPebbling` instances on `layeredExpanderDAG` admit linear-size refutations
   (`≤ 13 * N + 5`) and `O(k + log m)` clause-space refutations, yet force `4 ^ k ≤ L + 1`
   Resolution steps whenever clause space satisfies `8 * (2 * s + 4) ≤ m / 100` (yielding
   `2 ^ Ω(N^{1/3})` length up to `s ≤ Ω(N^{2/3})` space).

## References

* [E. Ben-Sasson, J. Nordström, *Understanding Space in Proof Complexity: Separations and
  Trade-offs via Substitutions*, ICS 2011][BenSassonNordstrom2011]
* [J. Nordström, *Pebble Games, Proof Complexity, and Time-Space Trade-offs*, LMCS 2013]
  [Nordstrom2013]
* [J. Nordström, *New Wine into Old Wineskins*][Nordstrom2015Survey]
* [S. Buss, J. Nordström, *Proof Complexity and SAT Solving*][BussNordstrom2021]
* [E. Ben-Sasson, *Size-Space Tradeoffs for Resolution*, SICOMP 2009][BenSasson2009]
* [E. Ben-Sasson, A. Wigderson, *Short Proofs Are Narrow---Resolution Made Simple*]
  [BenSassonWigderson2001]
* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space Complexity in Propositional
  Calculus*][AlekhnovichBenSassonRazborovWigderson2002]
* [P. Beame, C. Beck, R. Impagliazzo, *Time-Space Tradeoffs in Resolution: Superpolynomial Lower
  Bounds for Superlinear Space*][BeameBeckImpagliazzo2016]
-/

public section

namespace Cslib.Logic.PL.CNF.PebblingSpace

open Cslib.Logic.PL Cslib.Pebbling

/-! ### 1. Bipartite vertex-expander existence and layered in-degree-2 expander DAG -/

section ExpanderExistence

private theorem choose_mul_pow_le (m k : ℕ) : m.choose k * k ^ k ≤ (3 * m) ^ k := by
  have h1 : Nat.factorial k * m.choose k = m.descFactorial k :=
    (Nat.descFactorial_eq_factorial_mul_choose m k).symm
  have h2 : m.descFactorial k ≤ m ^ k := Nat.descFactorial_le_pow m k
  have h3 := Nat.pow_self_le_three_pow_mul_factorial k
  have hmul : (m.choose k * k ^ k) * Nat.factorial k ≤ (3 * m) ^ k * Nat.factorial k := by
    calc (m.choose k * k ^ k) * Nat.factorial k
        = (Nat.factorial k * m.choose k) * k ^ k := by ring
      _ = m.descFactorial k * k ^ k := by rw [h1]
      _ ≤ m ^ k * (3 ^ k * Nat.factorial k) := Nat.mul_le_mul h2 h3
      _ = (3 * m) ^ k * Nat.factorial k := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos k)

private theorem three_mul_sum_four_pow_lt : ∀ r : ℕ,
    3 * (∑ a ∈ Finset.Ico 1 (r + 1), 4 ^ (r - a)) < 4 ^ r
  | 0 => by simp
  | r + 1 => by
    have ih := three_mul_sum_four_pow_lt r
    have hsplit : ∑ a ∈ Finset.Ico 1 (r + 2), 4 ^ (r + 1 - a) =
        4 * (∑ a ∈ Finset.Ico 1 (r + 1), 4 ^ (r - a)) + 1 := by
      have hins : Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      have hc : ∀ a ∈ Finset.Ico 1 (r + 1), 4 ^ (r + 1 - a) = 4 * 4 ^ (r - a) := fun a ha => by
        have := (Finset.mem_Ico.1 ha).2
        rw [show r + 1 - a = (r - a) + 1 by omega, pow_succ']
      rw [Finset.sum_congr rfl hc, Finset.mul_sum, show r + 1 - (r + 1) = 0 by omega, pow_zero]
      omega
    rw [hsplit, pow_succ']
    omega

private theorem sum_four_pow_sub_mul_lt (r M : ℕ) (hM : 0 < M)
    (f : ℕ → ℕ) (hf : ∀ a ∈ Finset.Ico 1 (r + 1), 4 ^ a * f a ≤ M) :
    ∑ a ∈ Finset.Ico 1 (r + 1), f a < M := by
  have h4pos : 0 < 4 ^ r := pow_pos (by decide) r
  have hmul : 4 ^ r * ∑ a ∈ Finset.Ico 1 (r + 1), f a ≤
      (∑ a ∈ Finset.Ico 1 (r + 1), 4 ^ (r - a)) * M := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    have har : a ≤ r := by have := (Finset.mem_Ico.1 ha).2; omega
    have hpow : 4 ^ r = 4 ^ (r - a) * 4 ^ a := by rw [← pow_add]; congr 1; omega
    calc 4 ^ r * f a = 4 ^ (r - a) * (4 ^ a * f a) := by rw [hpow, mul_assoc]
      _ ≤ 4 ^ (r - a) * M := Nat.mul_le_mul_left _ (hf a ha)
  have h3 := three_mul_sum_four_pow_lt r
  have hlt : 3 * 4 ^ r * ∑ a ∈ Finset.Ico 1 (r + 1), f a < 3 * 4 ^ r * M := by
    calc 3 * 4 ^ r * ∑ a ∈ Finset.Ico 1 (r + 1), f a
        = 3 * (4 ^ r * ∑ a ∈ Finset.Ico 1 (r + 1), f a) := by ring
      _ ≤ 3 * ((∑ a ∈ Finset.Ico 1 (r + 1), 4 ^ (r - a)) * M) :=
          Nat.mul_le_mul_left 3 hmul
      _ = (3 * ∑ a ∈ Finset.Ico 1 (r + 1), 4 ^ (r - a)) * M := by ring
      _ < 4 ^ r * M := Nat.mul_lt_mul_of_pos_right h3 hM
      _ ≤ 3 * 4 ^ r * M := by
          have := Nat.mul_le_mul_right (4 ^ r * M) (by decide : 1 ≤ 3); linarith
  exact Nat.lt_of_mul_lt_mul_left hlt

private noncomputable def badExpanderPair (m : ℕ) (S T : Finset (Fin m)) :
    Finset (Fin m → Fin 20 → Fin m) :=
  open Classical in
  Finset.univ.filter fun f => ∀ u ∈ S, ∀ j : Fin 20, f u j ∈ T

private theorem card_badExpanderPair (m : ℕ) (S T : Finset (Fin m)) :
    (badExpanderPair m S T).card = T.card ^ (20 * S.card) * m ^ (20 * (m - S.card)) := by
  classical
  let eqv : { f : Fin m → Fin 20 → Fin m // f ∈ badExpanderPair m S T } ≃
      ((∀ _ : { u // u ∈ S }, Fin 20 → { v // v ∈ T }) ×
        (∀ _ : { u // u ∉ S }, Fin 20 → Fin m)) :=
    { toFun := fun ⟨f, hf⟩ =>
        (fun u j => ⟨f u.val j, (Finset.mem_filter.1 hf).2 u.val u.property j⟩,
          fun u j => f u.val j)
      invFun := fun p =>
        ⟨fun u j => if h : u ∈ S then (p.1 ⟨u, h⟩ j).val else p.2 ⟨u, h⟩ j,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu j => by
            simp only [hu, ↓reduceDIte]
            exact (p.1 ⟨u, hu⟩ j).property⟩⟩
      left_inv := fun ⟨f, _⟩ => by
        ext u j
        by_cases hu : u ∈ S <;> simp [hu]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext u j
        · simp [u.property]
        · simp [u.property] }
  have hcard := Fintype.card_congr eqv
  rw [Fintype.card_coe (badExpanderPair m S T)] at hcard
  rw [hcard, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, Fintype.card_subtype]
  have hflt (A : Finset (Fin m)) : (Finset.univ.filter fun u : Fin m => u ∈ A) = A := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcompl : (Finset.univ.filter fun u : Fin m => u ∉ S).card = m - S.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun u : Fin m => u ∈ S)
    simp only [Finset.card_univ, Fintype.card_fin, hflt S] at this
    omega
  rw [hcompl, hflt S, hflt T]
  simp only [← pow_mul]

private noncomputable def badExpanderA (m a : ℕ) : Finset (Fin m → Fin 20 → Fin m) :=
  open Classical in
  (Finset.univ.powersetCard a ×ˢ Finset.univ.powersetCard (6 * a)).biUnion fun p =>
    badExpanderPair m p.1 p.2

private theorem card_badExpanderA_le (m a : ℕ) :
    (badExpanderA m a).card ≤
      m.choose a * m.choose (6 * a) * ((6 * a) ^ (20 * a) * m ^ (20 * (m - a))) := by
  classical
  calc (badExpanderA m a).card
      ≤ ∑ p ∈ Finset.univ.powersetCard a ×ˢ Finset.univ.powersetCard (6 * a),
          (badExpanderPair m p.1 p.2).card := Finset.card_biUnion_le
    _ = ∑ p ∈ Finset.univ.powersetCard a ×ˢ Finset.univ.powersetCard (6 * a),
          (6 * a) ^ (20 * a) * m ^ (20 * (m - a)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
        rw [card_badExpanderPair m p.1 p.2, (Finset.mem_powersetCard.1 hp1).2,
          (Finset.mem_powersetCard.1 hp2).2]
    _ = (Finset.univ.powersetCard a ×ˢ Finset.univ.powersetCard (6 * a)).card *
          ((6 * a) ^ (20 * a) * m ^ (20 * (m - a))) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = m.choose a * m.choose (6 * a) * ((6 * a) ^ (20 * a) * m ^ (20 * (m - a))) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]

private theorem four_pow_mul_card_badExpanderA_le {m a : ℕ} (ha1 : 1 ≤ a) (ha100 : 100 * a ≤ m) :
    4 ^ a * (badExpanderA m a).card ≤ m ^ (20 * m) := by
  have hc1 := choose_mul_pow_le m a
  have hc2 := choose_mul_pow_le m (6 * a)
  have h6a_pos : 0 < (6 * a) ^ (7 * a) := pow_pos (by omega) (7 * a)
  have hconst : 6 * 4 * 3 ^ 7 * 6 ^ 13 ≤ 100 ^ 13 := by decide
  have h13 : 6 * 4 * 3 ^ 7 * (6 * a) ^ 13 ≤ m ^ 13 := by
    calc 6 * 4 * 3 ^ 7 * (6 * a) ^ 13
        = (6 * 4 * 3 ^ 7 * 6 ^ 13) * a ^ 13 := by rw [mul_pow]; ring
      _ ≤ 100 ^ 13 * a ^ 13 := Nat.mul_le_mul_right _ hconst
      _ = (100 * a) ^ 13 := by rw [mul_pow]
      _ ≤ m ^ 13 := Nat.pow_le_pow_left ha100 13
  have hbig :
      (4 ^ a * (m.choose a * m.choose (6 * a) * (6 * a) ^ (20 * a))) * (6 * a) ^ (7 * a) ≤
        m ^ (20 * a) * (6 * a) ^ (7 * a) := by
    calc (4 ^ a * (m.choose a * m.choose (6 * a) * (6 * a) ^ (20 * a))) * (6 * a) ^ (7 * a)
        = 4 ^ a * 6 ^ a * (m.choose a * a ^ a) *
            (m.choose (6 * a) * (6 * a) ^ (6 * a)) * (6 * a) ^ (20 * a) := by
          have hexp : (6 * a) ^ (7 * a) = 6 ^ a * a ^ a * (6 * a) ^ (6 * a) := by
            rw [show 7 * a = a + 6 * a by omega, pow_add, mul_pow]
          rw [hexp]
          ring
      _ ≤ 4 ^ a * 6 ^ a * (3 * m) ^ a * (3 * m) ^ (6 * a) * (6 * a) ^ (20 * a) := by
          gcongr
      _ = (6 * 4 * 3 ^ 7 * (6 * a) ^ 13) ^ a * m ^ (7 * a) * (6 * a) ^ (7 * a) := by
          have h20 : (6 * a) ^ (20 * a) = (6 * a) ^ (13 * a) * (6 * a) ^ (7 * a) := by
            rw [← pow_add]
            congr 1
            omega
          rw [h20, show 4 ^ a * 6 ^ a * (3 * m) ^ a * (3 * m) ^ (6 * a) *
              ((6 * a) ^ (13 * a) * (6 * a) ^ (7 * a)) =
              (6 * 4 * (3 ^ 1 * 3 ^ 6) * (6 * a) ^ 13) ^ a * m ^ (a + 6 * a) *
                (6 * a) ^ (7 * a) by
            simp only [mul_pow, ← pow_mul, pow_add]
            ring]
          norm_num
          congr 2
          omega
      _ ≤ (m ^ 13) ^ a * m ^ (7 * a) * (6 * a) ^ (7 * a) := by
          gcongr
      _ = m ^ (20 * a) * (6 * a) ^ (7 * a) := by
          rw [← pow_mul, ← pow_add, show 13 * a + 7 * a = 20 * a by omega]
  have hcore : 4 ^ a * (m.choose a * m.choose (6 * a) * (6 * a) ^ (20 * a)) ≤ m ^ (20 * a) :=
    Nat.le_of_mul_le_mul_right hbig h6a_pos
  calc 4 ^ a * (badExpanderA m a).card
      ≤ 4 ^ a * (m.choose a * m.choose (6 * a) * ((6 * a) ^ (20 * a) * m ^ (20 * (m - a)))) :=
        Nat.mul_le_mul_left _ (card_badExpanderA_le m a)
    _ = (4 ^ a * (m.choose a * m.choose (6 * a) * (6 * a) ^ (20 * a))) *
          m ^ (20 * (m - a)) := by
        ring
    _ ≤ m ^ (20 * a) * m ^ (20 * (m - a)) := Nat.mul_le_mul_right _ hcore
    _ = m ^ (20 * m) := by
        rw [← pow_add]
        congr 1
        omega

/-- Existence of a `20`-left-bounded bipartite `(m / 100, 6)`-vertex expander over `Fin m`. -/
theorem exists_bipartite_vertex_expander (m : ℕ) :
    ∃ f : Fin m → Fin 20 → Fin m,
      let B : Fin m → Fin m → Prop := fun u v => ∃ j, f u j = v
      Cslib.Bipartite.IsLeftBounded B 20 ∧ Cslib.Bipartite.IsVertexExpander B (m / 100) 6 := by
  classical
  by_cases hm : m < 100
  · refine ⟨fun u _ => u, fun u => ?_, fun S hS => ?_⟩
    · have hsub : Finset.bipartiteAbove (fun u v => ∃ j : Fin 20, u = v) Finset.univ u ⊆
          ({u} : Finset (Fin m)) := fun v hv => by
        obtain ⟨_, j, rfl⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp)
    · have h0 : m / 100 = 0 := Nat.div_eq_of_lt hm
      have hSc : S.card = 0 := by omega
      simp [hSc]
  · push Not at hm
    let allBad : Finset (Fin m → Fin 20 → Fin m) :=
      (Finset.Ico 1 (m / 100 + 1)).biUnion (badExpanderA m)
    have hM_pos : 0 < m ^ (20 * m) := pow_pos (by omega) (20 * m)
    have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin m → Fin 20 → Fin m)).card := by
      have hcard_univ : (Finset.univ : Finset (Fin m → Fin 20 → Fin m)).card = m ^ (20 * m) := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        rw [← pow_mul]
      rw [hcard_univ]
      refine Finset.card_biUnion_le.trans_lt
        (sum_four_pow_sub_mul_lt (m / 100) _ hM_pos _ fun a ha => ?_)
      have ha1 : 1 ≤ a := (Finset.mem_Ico.1 ha).1
      have har : a ≤ m / 100 := by
        have := (Finset.mem_Ico.1 ha).2
        omega
      exact four_pow_mul_card_badExpanderA_le ha1 (by omega)
    obtain ⟨f, _, hf_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
    refine ⟨f, fun u => ?_, fun S hS => ?_⟩
    · have hsub : Finset.bipartiteAbove (fun u v => ∃ j : Fin 20, f u j = v) Finset.univ u ⊆
          Finset.univ.image (f u) := fun v hv => by
        obtain ⟨_, j, rfl⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    · by_cases hSe : S.card = 0
      · simp [hSe]
      · have hS1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.2 hSe
        by_contra hlt
        have hlt_nat : (Cslib.Bipartite.neighbors (fun u v => ∃ j : Fin 20, f u j = v) S).card <
            6 * S.card := by
          by_contra hge
          push Not at hge
          exact hlt (by exact_mod_cast hge)
        have h6m : 6 * S.card ≤ (Finset.univ : Finset (Fin m)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨T, hsubT, hcardT⟩ := Finset.exists_superset_card_eq (Nat.le_of_lt hlt_nat) h6m
        have hf_badPair : f ∈ badExpanderPair m S T :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu j => hsubT (by
            dsimp only [Cslib.Bipartite.neighbors]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨u, hu, j, rfl⟩)⟩
        have hf_badA : f ∈ badExpanderA m S.card := Finset.mem_biUnion.2 ⟨(S, T),
          Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩,
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcardT⟩⟩, hf_badPair⟩
        exact hf_not (Finset.mem_biUnion.2
          ⟨S.card, Finset.mem_Ico.2 ⟨hS1, by omega⟩, hf_badA⟩)

end ExpanderExistence

section LayeredDAG

/-- Vertices of a layered expander DAG with `k + 1` primary layers of width `m`, internal
degree-`≤ 2` heap gadget trees of size `c`, and a top binary fan-in tree over layer `k`. -/
inductive LayeredVertex (k m c : ℕ) where
  | primary (i : Fin (k + 1)) (u : Fin m)
  | gadget (i : Fin k) (u : Fin m) (h : Fin c) (hh : 2 ≤ h.val)
  | topTree (x : Fin m) (hx : 1 ≤ x.val)
  deriving DecidableEq

/-- Equivalence decomposing `LayeredVertex k m c` into primary, gadget, and top-tree vertices. -/
private def layeredVertexEquiv (k m c : ℕ) :
    LayeredVertex k m c ≃ (Fin (k + 1) × Fin m) ⊕ (Fin k × Fin m × Fin (c - 2)) ⊕ Fin (m - 1) where
  toFun
    | .primary i u => Sum.inl (i, u)
    | .gadget i u h hh => Sum.inr (Sum.inl (i, u, ⟨h.val - 2, by omega⟩))
    | .topTree x hx => Sum.inr (Sum.inr ⟨x.val - 1, by omega⟩)
  invFun
    | Sum.inl (i, u) => .primary i u
    | Sum.inr (Sum.inl (i, u, y)) =>
        .gadget i u ⟨y.val + 2, by have := y.isLt; omega⟩ (Nat.le_add_left 2 y.val)
    | Sum.inr (Sum.inr y) => .topTree ⟨y.val + 1,
        by have := y.isLt; omega⟩ (Nat.le_add_left 1 y.val)
  left_inv
    | .primary _ _ => rfl
    | .gadget i u h hh => by simp only [Nat.sub_add_cancel hh]
    | .topTree x hx => by simp only [Nat.sub_add_cancel hx]
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl (i, u, y)) => by simp only [Nat.add_sub_cancel]
    | Sum.inr (Sum.inr y) => by simp only [Nat.add_sub_cancel]

/-- Fintype instance on `LayeredVertex k m c`. -/
instance instFintypeLayeredVertex (k m c : ℕ) : Fintype (LayeredVertex k m c) :=
  Fintype.ofEquiv ((Fin (k + 1) × Fin m) ⊕ (Fin k × Fin m × Fin (c - 2)) ⊕ Fin (m - 1))
    { toFun := fun
        | Sum.inl (i, u) => .primary i u
        | Sum.inr (Sum.inl (i, u, y)) =>
            .gadget i u ⟨y.val + 2, by have := y.isLt; omega⟩ (Nat.le_add_left 2 y.val)
        | Sum.inr (Sum.inr y) => .topTree ⟨y.val + 1,
            by have := y.isLt; omega⟩ (Nat.le_add_left 1 y.val)
      invFun := fun
        | .primary i u => Sum.inl (i, u)
        | .gadget i u h hh => Sum.inr (Sum.inl (i, u, ⟨h.val - 2, by omega⟩))
        | .topTree x hx => Sum.inr (Sum.inr ⟨x.val - 1, by omega⟩)
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr (Sum.inl (_, _, _)) => by simp only [Nat.add_sub_cancel]
        | Sum.inr (Sum.inr _) => by simp only [Nat.add_sub_cancel]
      right_inv := fun
        | .primary _ _ => rfl
        | .gadget _ _ _ hh => by simp only [Nat.sub_add_cancel hh]
        | .topTree _ hx => by simp only [Nat.sub_add_cancel hx] }

/-- Exact vertex count of `LayeredVertex k m c`. -/
theorem card_layeredVertex (k m c : ℕ) :
    Fintype.card (LayeredVertex k m c) = (k + 1) * m + k * m * (c - 2) + (m - 1) := by
  rw [Fintype.card_congr (layeredVertexEquiv k m c)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private def gadgetNode {k m : ℕ} (f : Fin m → Fin 20 → Fin m)
    (i : Fin k) (u : Fin m) (idx : ℕ) : LayeredVertex k m 20 :=
  if h1 : idx ≤ 1 then .primary i.succ u
  else if h2 : idx < 20 then .gadget i u ⟨idx, h2⟩ (by dsimp only; omega)
  else .primary i.castSucc (f u ⟨(idx - 20) % 20, Nat.mod_lt _ (by decide)⟩)

private def topNode {k m : ℕ} (hm : 1 ≤ m) (x : ℕ) : LayeredVertex k m 20 :=
  if h1 : 1 ≤ x ∧ x < m then .topTree ⟨x, h1.2⟩ h1.1
  else .primary ⟨k, Nat.lt_succ_self k⟩ ⟨(x - m) % m, Nat.mod_lt _ hm⟩

/-- Predecessor list of a vertex in `layeredExpanderDAG`. -/
def layeredExpanderChildren {k m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m) :
    LayeredVertex k m 20 → List (LayeredVertex k m 20)
  | .primary i u =>
    if hi : i.val = 0 then []
    else [gadgetNode f ⟨i.val - 1, by omega⟩ u 2, gadgetNode f ⟨i.val - 1, by omega⟩ u 3]
  | .gadget i u h _ => [gadgetNode f i u (2 * h.val), gadgetNode f i u (2 * h.val + 1)]
  | .topTree x _ => [topNode hm (2 * x.val), topNode hm (2 * x.val + 1)]

/-- Layered bipartite expander DAG with `k + 1` primary layers of width `m`, degree-`≤ 2`
binarized heap gadget trees of size `20`, and a top binary tree combining layer `k` to a single
sink vertex. -/
@[expose] def layeredExpanderDAG (k m : ℕ) (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m) :
    Digraph (LayeredVertex k m 20) where
  Adj u v := u ∈ layeredExpanderChildren hm f v

/-- Computable adjacency relation on `layeredExpanderDAG`. -/
instance instDecidableRelLayeredExpanderAdj (k m : ℕ) (hm : 1 ≤ m)
    (f : Fin m → Fin 20 → Fin m) : DecidableRel (layeredExpanderDAG k m hm f).Adj :=
  fun u v => List.instDecidableMemOfLawfulBEq u (layeredExpanderChildren hm f v)

/-- Unique top sink vertex of `layeredExpanderDAG k m hm f`. -/
def layeredExpanderDAGSink (k m : ℕ) (hm : 1 ≤ m) : LayeredVertex k m 20 :=
  topNode hm 1

private def vertexRank {k m : ℕ} : LayeredVertex k m 20 → ℕ
  | .primary i _ => i.val * 5
  | .gadget i _ h _ => i.val * 5 + (5 - Nat.log2 h.val)
  | .topTree x _ => k * 5 + (Nat.clog 2 m - Nat.log2 x.val)

private theorem log2_lt_five (h : Fin 20) : Nat.log2 h.val < 5 := by
  rcases h with ⟨v, hv⟩
  have hv1 : v < 2 ^ 5 := by omega
  by_cases hv0 : v = 0
  · subst hv0; dsimp only; rw [Nat.log2_zero]; decide
  · have hpow := Nat.log2_self_le hv0
    have hlt : 2 ^ Nat.log2 v < 2 ^ 5 := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hlt

private theorem log2_two_mul_ge {x : ℕ} (hx : 1 ≤ x) : Nat.log2 x + 1 = Nat.log2 (2 * x) := by
  have h1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le (by omega)
  have h2 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have hlo : 2 ^ (Nat.log2 x + 1) ≤ 2 * x := by rw [pow_succ']; omega
  have hhi : 2 * x < 2 ^ (Nat.log2 x + 1 + 1) := by rw [pow_succ']; omega
  exact le_antisymm
    (by
      by_contra hlt
      have hlt2 : 2 * x < 2 ^ (Nat.log2 (2 * x) + 1) := Nat.lt_log2_self
      have hpow : 2 ^ (Nat.log2 (2 * x) + 1) ≤ 2 ^ (Nat.log2 x + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    (by
      by_contra hlt
      have hge := Nat.log2_self_le (by omega : 2 * x ≠ 0)
      have hpow : 2 ^ (Nat.log2 x + 1 + 1) ≤ 2 ^ Nat.log2 (2 * x) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega)

private theorem log2_two_mul_add_one_eq {x : ℕ} (hx : 1 ≤ x) :
    Nat.log2 x + 1 = Nat.log2 (2 * x + 1) := by
  have h1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le (by omega)
  have h2 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have hlo : 2 ^ (Nat.log2 x + 1) ≤ 2 * x + 1 := by rw [pow_succ']; omega
  have hhi : 2 * x + 1 < 2 ^ (Nat.log2 x + 1 + 1) := by rw [pow_succ']; omega
  exact le_antisymm
    (by
      by_contra hlt
      have hlt2 : 2 * x + 1 < 2 ^ (Nat.log2 (2 * x + 1) + 1) := Nat.lt_log2_self
      have hpow : 2 ^ (Nat.log2 (2 * x + 1) + 1) ≤ 2 ^ (Nat.log2 x + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    (by
      by_contra hlt
      have hge := Nat.log2_self_le (by omega : 2 * x + 1 ≠ 0)
      have hpow : 2 ^ (Nat.log2 x + 1 + 1) ≤ 2 ^ Nat.log2 (2 * x + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega)

private theorem log2_lt_two_mul_fin20 (h : Fin 20) (hh : 2 ≤ h.val) (_h2 : 2 * h.val < 20) :
    Nat.log2 h.val < Nat.log2 (2 * h.val) := by
  have := log2_two_mul_ge (by omega : 1 ≤ h.val); omega

private theorem log2_lt_two_mul_add_one_fin20 (h : Fin 20) (hh : 2 ≤ h.val)
    (_h2 : 2 * h.val + 1 < 20) : Nat.log2 h.val < Nat.log2 (2 * h.val + 1) := by
  have := log2_two_mul_add_one_eq (by omega : 1 ≤ h.val); omega

private theorem log2_lt_clog_of_lt {m x : ℕ} (hm : 2 ≤ m) (hx : x < m) :
    Nat.log2 x < Nat.clog 2 m := by
  by_cases hx0 : x = 0
  · subst hx0; rw [Nat.log2_zero]
    exact Nat.clog_pos (by decide) hm
  · have h1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hx0
    have h2 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
    have hlt : 2 ^ Nat.log2 x < 2 ^ Nat.clog 2 m := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hlt

private theorem vertexRank_lt_of_adj {k m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {u v : LayeredVertex k m 20} (h : (layeredExpanderDAG k m hm f).Adj u v) :
    vertexRank u < vertexRank v := by
  change u ∈ layeredExpanderChildren hm f v at h
  cases v with
  | primary i iv =>
    dsimp only [layeredExpanderChildren] at h
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte, List.not_mem_nil] at h
    · simp only [hi, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
        · dsimp only [gadgetNode, vertexRank]
          simp only [show ¬ (2 ≤ 1) by decide, show ¬ (3 ≤ 1) by decide, ↓reduceDIte,
            show (2 : ℕ) < 20 by decide, show (3 : ℕ) < 20 by decide]
          have h5 : Nat.log2 2 = 1 := by decide
          have h5' : Nat.log2 3 = 1 := by decide
          simp only [h5, h5']
          omega
  | gadget i iv gh ghh =>
    dsimp only [layeredExpanderChildren] at h
    rcases List.mem_cons.1 h with rfl | h'
    · dsimp only [gadgetNode, vertexRank]
      have hgt1 : ¬ (2 * gh.val ≤ 1) := by omega
      simp only [hgt1, ↓reduceDIte]
      split_ifs with hlt
      · dsimp only [vertexRank]
        have hl1 := log2_lt_five ⟨2 * gh.val, hlt⟩
        have hl2 := log2_lt_two_mul_fin20 gh ghh hlt
        dsimp only at hl1 hl2
        omega
      · dsimp only [vertexRank]
        have hl := log2_lt_five gh
        simp only [Fin.val_castSucc]; omega
    · rw [List.mem_singleton.1 h']
      dsimp only [gadgetNode, vertexRank]
      have hgt1 : ¬ (2 * gh.val + 1 ≤ 1) := by omega
      simp only [hgt1, ↓reduceDIte]
      split_ifs with hlt
      · dsimp only [vertexRank]
        have hl1 := log2_lt_five ⟨2 * gh.val + 1, hlt⟩
        have hl2 := log2_lt_two_mul_add_one_fin20 gh ghh hlt
        dsimp only at hl1 hl2
        omega
      · dsimp only [vertexRank]
        have hl := log2_lt_five gh
        simp only [Fin.val_castSucc]; omega
  | topTree x hx =>
    dsimp only [layeredExpanderChildren] at h
    have htop (y : ℕ) (hstep : Nat.log2 x.val + 1 = Nat.log2 y) :
        vertexRank (topNode (k := k) hm y) < vertexRank (k := k) (.topTree x hx) := by
      dsimp only [topNode, vertexRank]
      split_ifs with hlt
      · dsimp only [vertexRank]
        have hlt1 := log2_lt_clog_of_lt (by have := x.isLt; omega : 2 ≤ m) x.isLt
        have hlt2 := log2_lt_clog_of_lt (by have := x.isLt; omega : 2 ≤ m) hlt.2
        omega
      · dsimp only [vertexRank]
        have hlt1 := log2_lt_clog_of_lt (by have := x.isLt; omega : 2 ≤ m) x.isLt
        omega
    rcases List.mem_cons.1 h with rfl | h'
    · exact htop (2 * x.val) (log2_two_mul_ge hx)
    · rw [List.mem_singleton.1 h']
      exact htop (2 * x.val + 1) (log2_two_mul_add_one_eq hx)

/-- Every `layeredExpanderDAG` is acyclic (`WellFounded`). -/
theorem layeredExpanderDAG_wellFounded (k m : ℕ) (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m) :
    WellFounded (layeredExpanderDAG k m hm f).Adj :=
  Subrelation.wf (r := InvImage (· < ·) vertexRank)
    (fun {_ _} huv => vertexRank_lt_of_adj hm f huv) (measure vertexRank).wf

/-- Every `layeredExpanderDAG` is loopless. -/
theorem layeredExpanderDAG_irrefl (k m : ℕ) (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    (v : LayeredVertex k m 20) : ¬ (layeredExpanderDAG k m hm f).Adj v v :=
  fun h => Nat.lt_irrefl _ (vertexRank_lt_of_adj hm f h)

/-- Every vertex of `layeredExpanderDAG` has in-degree at most `2`. -/
theorem layeredExpanderDAG_inDeg_le_two (k m : ℕ) (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    (v : LayeredVertex k m 20) :
    (Finset.univ.filter ((layeredExpanderDAG k m hm f).Adj · v)).card ≤ 2 := by
  have hsub : Finset.univ.filter ((layeredExpanderDAG k m hm f).Adj · v) ⊆
      (layeredExpanderChildren hm f v).toFinset := fun u hu =>
    List.mem_toFinset.2 (Finset.mem_filter.1 hu).2
  have hlen : (layeredExpanderChildren hm f v).length ≤ 2 := by
    cases v with
    | primary i _ => dsimp only [layeredExpanderChildren]; split_ifs <;> simp
    | gadget _ _ _ _ => simp [layeredExpanderChildren]
    | topTree _ _ => simp [layeredExpanderChildren]
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans hlen)

private theorem vertexRank_sink_le {k m : ℕ} (hm : 1 ≤ m) :
    vertexRank (layeredExpanderDAGSink k m hm) ≤ 5 * k + Nat.clog 2 m := by
  dsimp only [layeredExpanderDAGSink, topNode]
  split_ifs with hlt
  · have hl1 : Nat.log2 1 = 0 := by decide
    simp only [vertexRank, hl1, Nat.sub_zero]; omega
  · simp only [vertexRank]; omega

/-- **Black pebbling upper bound** on `layeredExpanderDAG`: the sink is pebblable with at most
`5 * k + Nat.clog 2 m + 2` black pebbles. -/
theorem blackPebblable_layeredExpanderDAG (k m : ℕ) (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m) :
    BlackPebblable (layeredExpanderDAG k m hm f) (5 * k + Nat.clog 2 m + 2)
      (layeredExpanderDAGSink k m hm) := by
  have hrank : ∀ r : ℕ, ∀ v : LayeredVertex k m 20, vertexRank v ≤ r →
      BlackPebblable (layeredExpanderDAG k m hm f) (r + 2) v := by
    intro r
    induction r with
    | zero =>
      intro v hr
      have hsrc : ∀ u, ¬ (layeredExpanderDAG k m hm f).Adj u v := fun u hu => by
        have := vertexRank_lt_of_adj hm f hu; omega
      exact (blackPebblable_one_of_source hsrc).mono (by omega)
    | succ r ih =>
      intro v hr
      let ps := Finset.univ.filter ((layeredExpanderDAG k m hm f).Adj · v)
      have hps_card : ps.card ≤ 2 := layeredExpanderDAG_inDeg_le_two k m hm f v
      refine BlackPebblable.of_forall_adj (s := r + 2) ps
        (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩) ?_ ?_ ?_
      · intro u hu
        have hu_adj := (Finset.mem_filter.1 hu).2
        have hu_rank := vertexRank_lt_of_adj hm f hu_adj
        exact ih u (by omega)
      · omega
      · omega
  exact hrank _ _ (vertexRank_sink_le hm)

end LayeredDAG

/-! ### 2. Active-vertex layer recursion and unconditional Resolution time–space tradeoff -/

section ActiveLowerBound

private theorem mem_pebbles_of_placeBlack_or_white {V : Type*} [DecidableEq V] {G : Digraph V}
    {K : ℕ} {C D : BWConfig V} {ms : List (BWMove V)} {v : V}
    (h : (blackWhitePebbleGame G K).MTr C ms D) (hvC : v ∉ C.black) (hvD : v ∈ D.black) :
    BWMove.placeBlack v ∈ ms := by
  induction h with
  | refl => exact absurd hvD hvC
  | @stepL C₁ m C₂ _ _ htr _ ih =>
    by_cases hv₂ : v ∈ C₂.black
    · cases htr.1 with
      | @placeBlack w _ =>
        rcases Finset.mem_insert.1 hv₂ with rfl | hw
        · exact List.mem_cons_self
        · exact absurd hw hvC
      | removeBlack => exact absurd (Finset.mem_of_mem_erase hv₂) hvC
      | placeWhite => exact absurd hv₂ hvC
      | removeWhite => exact absurd hv₂ hvC
    · exact List.mem_cons_of_mem _ (ih hv₂ hvD)

private theorem removeWhite_of_mem_white {V : Type*} [DecidableEq V] {G : Digraph V}
    {K : ℕ} {C D : BWConfig V} {ms : List (BWMove V)} {v : V}
    (h : (blackWhitePebbleGame G K).MTr C ms D) (hvC : v ∈ C.white) (hvD : v ∉ D.white) :
    BWMove.removeWhite v ∈ ms := by
  induction h with
  | refl => exact absurd hvC hvD
  | @stepL C₁ m C₂ _ _ htr _ ih =>
    by_cases hv₂ : v ∈ C₂.white
    · exact List.mem_cons_of_mem _ (ih hv₂ hvD)
    · cases htr.1 with
      | placeBlack => exact absurd hvC hv₂
      | removeBlack => exact absurd hvC hv₂
      | placeWhite => exact absurd (Finset.mem_insert_of_mem hvC) hv₂
      | @removeWhite w _ =>
        by_cases hvw : v = w
        · subst hvw
          exact List.mem_cons_self
        · exact absurd (Finset.mem_erase.2 ⟨hvw, hvC⟩) hv₂

private theorem active_of_visited {V : Type*} [DecidableEq V] {G : Digraph V} {K : ℕ}
    {C D E : BWConfig V} {ms₁ ms₂ : List (BWMove V)} {v : V}
    (h₁ : (blackWhitePebbleGame G K).MTr C ms₁ D)
    (h₂ : (blackWhitePebbleGame G K).MTr D ms₂ E)
    (hvD : v ∈ D.pebbles) (hvC : v ∉ C.pebbles) (hvE : v ∉ E.pebbles) :
    BWMove.placeBlack v ∈ ms₁ ++ ms₂ ∨ BWMove.removeWhite v ∈ ms₁ ++ ms₂ := by
  rcases Finset.mem_union.1 hvD with hDb | hDw
  · have hnotC : v ∉ C.black := fun hc => hvC (Finset.mem_union_left _ hc)
    exact Or.inl (List.mem_append_left _ (mem_pebbles_of_placeBlack_or_white h₁ hnotC hDb))
  · have hnotE : v ∉ E.white := fun he => hvE (Finset.mem_union_right _ he)
    exact Or.inr (List.mem_append_right _ (removeWhite_of_mem_white h₂ hDw hnotE))

private def isActiveMove {V : Type*} : BWMove V → Bool
  | .placeBlack _ | .removeWhite _ => true
  | .removeBlack _ | .placeWhite _ => false

private def activeVerts {V : Type*} [DecidableEq V] (ms : List (BWMove V)) : Finset V :=
  ((ms.filter isActiveMove).map BWMove.vertex).toFinset

private theorem activeVerts_nil {V : Type*} [DecidableEq V] :
    activeVerts ([] : List (BWMove V)) = ∅ := by
  simp only [activeVerts, List.filter_nil, List.map_nil, List.toFinset_nil]

private theorem mem_activeVerts {V : Type*} [DecidableEq V] {ms : List (BWMove V)} {v : V} :
    v ∈ activeVerts ms ↔ BWMove.placeBlack v ∈ ms ∨ BWMove.removeWhite v ∈ ms := by
  simp only [activeVerts, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨m, ⟨hm, ha⟩, rfl⟩
    cases m with
    | placeBlack w => exact Or.inl hm
    | removeWhite w => exact Or.inr hm
    | removeBlack _ => simp only [isActiveMove, Bool.false_eq_true] at ha
    | placeWhite _ => simp only [isActiveMove, Bool.false_eq_true] at ha
  · rintro (h | h)
    · exact ⟨.placeBlack v, ⟨h, rfl⟩, rfl⟩
    · exact ⟨.removeWhite v, ⟨h, rfl⟩, rfl⟩

private theorem activeVerts_append {V : Type*} [DecidableEq V] (ms₁ ms₂ : List (BWMove V)) :
    activeVerts (ms₁ ++ ms₂) = activeVerts ms₁ ∪ activeVerts ms₂ := by
  ext v; simp only [Finset.mem_union, mem_activeVerts, List.mem_append]; tauto

private theorem activeVerts_subset_of_support {V : Type*} [DecidableEq V] {ms : List (BWMove V)}
    {S : Finset V} (h : ∀ m ∈ ms, m.vertex ∈ S) : activeVerts ms ⊆ S := fun v hv => by
  rcases mem_activeVerts.1 hv with hm | hm
  · exact h (.placeBlack v) hm
  · exact h (.removeWhite v) hm

private theorem visited_pred_of_active {V : Type*} [DecidableEq V] {G : Digraph V} {K : ℕ}
    {C₀ C₁ : BWConfig V} {ms : List (BWMove V)} (h : (blackWhitePebbleGame G K).MTr C₀ ms C₁)
    {v u : V} (hv : v ∈ activeVerts ms) (huv : G.Adj u v) :
    ∃ ms₁ ms₂ D, ms₁ ++ ms₂ = ms ∧
      (blackWhitePebbleGame G K).MTr C₀ ms₁ D ∧
      (blackWhitePebbleGame G K).MTr D ms₂ C₁ ∧
      u ∈ D.pebbles := by
  have hmem : BWMove.placeBlack v ∈ ms ∨ BWMove.removeWhite v ∈ ms := mem_activeVerts.1 hv
  clear hv
  induction h with
  | refl => simp only [List.not_mem_nil, or_self] at hmem
  | @stepL Ca m Cb ms' Cc htr hrest ih =>
    by_cases hhead : m = .placeBlack v ∨ m = .removeWhite v
    · have hu_peb : u ∈ Ca.pebbles := by
        rcases hhead with rfl | rfl
        · cases htr.1 with
          | placeBlack hpred => exact hpred u huv
        · cases htr.1 with
          | removeWhite hpred => exact hpred u huv
      exact ⟨[], m :: ms', Ca, rfl, .refl, .stepL htr hrest, hu_peb⟩
    · have htail : BWMove.placeBlack v ∈ ms' ∨ BWMove.removeWhite v ∈ ms' := by
        rcases hmem with hm | hm
        · rcases List.mem_cons.1 hm with rfl | hm'
          · exact absurd (Or.inl rfl) hhead
          · exact Or.inl hm'
        · rcases List.mem_cons.1 hm with rfl | hm'
          · exact absurd (Or.inr rfl) hhead
          · exact Or.inr hm'
      obtain ⟨ms₁', ms₂, D, hflat, h1, h2, huD⟩ := ih htail
      exact ⟨m :: ms₁', ms₂, D, by simp only [List.cons_append, hflat], .stepL htr h1, h2, huD⟩

private theorem active_pred_of_active {V : Type*} [DecidableEq V] {G : Digraph V} {K : ℕ}
    {C₀ C₁ : BWConfig V} {ms : List (BWMove V)} (h : (blackWhitePebbleGame G K).MTr C₀ ms C₁)
    {v u : V} (hv : v ∈ activeVerts ms) (huv : G.Adj u v)
    (hnot : u ∉ C₀.pebbles ∪ C₁.pebbles) : u ∈ activeVerts ms := by
  obtain ⟨ms₁, ms₂, D, rfl, h1, h2, huD⟩ := visited_pred_of_active h hv huv
  have h0 : u ∉ C₀.pebbles := fun h' => hnot (Finset.mem_union_left _ h')
  have h1' : u ∉ C₁.pebbles := fun h' => hnot (Finset.mem_union_right _ h')
  exact mem_activeVerts.2 (active_of_visited h1 h2 huD h0 h1')

private theorem topNode_active_lt {k m K : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr .empty ms .empty)
    (hsink : layeredExpanderDAGSink k m hm ∈ activeVerts ms) :
    ∀ x : ℕ, 1 ≤ x → x < m → topNode hm x ∈ activeVerts ms := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx1 hxm
    by_cases hx_one : x = 1
    · subst hx_one
      exact hsink
    · let p := x / 2
      have hp1 : 1 ≤ p := by omega
      have hpx : p < x := by omega
      have hpm : p < m := by omega
      have hp_act : topNode (k := k) hm p ∈ activeVerts ms := ih p hpx hp1 hpm
      have htp : topNode (k := k) hm p = .topTree ⟨p, hpm⟩ hp1 := by
        dsimp only [topNode]
        simp only [hp1, hpm, and_self, ↓reduceDIte]
      have hadj : (layeredExpanderDAG k m hm f).Adj (topNode hm x) (topNode hm p) := by
        change topNode hm x ∈ layeredExpanderChildren hm f (topNode hm p)
        rw [htp]
        dsimp only [layeredExpanderChildren]
        have hcase : 2 * p = x ∨ 2 * p + 1 = x := by omega
        rcases hcase with hc | hc
        · rw [hc]
          exact List.mem_cons_self
        · rw [hc]
          exact List.mem_cons_of_mem _ List.mem_cons_self
      exact active_pred_of_active hrun hp_act hadj (by simp [BWConfig.pebbles, BWConfig.empty])

private theorem topNode_active_of_sink {k m K : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr .empty ms .empty)
    (hsink : layeredExpanderDAGSink k m hm ∈ activeVerts ms) :
    ∀ u : Fin m, LayeredVertex.primary ⟨k, Nat.lt_succ_self k⟩ u ∈ activeVerts ms := by
  intro u
  by_cases hm1 : m = 1
  · subst hm1
    have hu : u = ⟨0, by decide⟩ := Subsingleton.elim u ⟨0, by decide⟩
    subst hu
    simpa only [layeredExpanderDAGSink, topNode, show ¬ (1 < (1 : ℕ)) by decide,
      and_false, ↓reduceDIte, Nat.sub_self, Nat.zero_mod] using hsink
  · have hm2 : 2 ≤ m := by omega
    let p := (m + u.val) / 2
    have hp1 : 1 ≤ p := by omega
    have hpm : p < m := by omega
    have hp_act := topNode_active_lt hm f hrun hsink p hp1 hpm
    have htp : topNode (k := k) hm p = .topTree ⟨p, hpm⟩ hp1 := by
      dsimp only [topNode]
      simp only [hp1, hpm, and_self, ↓reduceDIte]
    have hnode : topNode hm (m + u.val) = .primary ⟨k, Nat.lt_succ_self k⟩ u := by
      dsimp only [topNode]
      have hnot : ¬ (1 ≤ m + u.val ∧ m + u.val < m) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      congr 1
      ext
      exact Nat.mod_eq_of_lt u.isLt
    have hadj : (layeredExpanderDAG k m hm f).Adj (.primary ⟨k, Nat.lt_succ_self k⟩ u)
        (topNode hm p) := by
      change .primary ⟨k, Nat.lt_succ_self k⟩ u ∈ layeredExpanderChildren hm f (topNode hm p)
      rw [htp]
      dsimp only [layeredExpanderChildren]
      have hcase : 2 * p = m + u.val ∨ 2 * p + 1 = m + u.val := by omega
      rcases hcase with hc | hc
      · rw [hc, hnode]
        exact List.mem_cons_self
      · rw [hc, hnode]
        exact List.mem_cons_of_mem _ List.mem_cons_self
    exact active_pred_of_active hrun hp_act hadj (by simp [BWConfig.pebbles, BWConfig.empty])

private def inGadgetScope {k m : ℕ} (i : Fin k) (u : Fin m) : LayeredVertex k m 20 → Bool
  | .primary i' u' => decide (i' = i.succ ∧ u' = u)
  | .gadget i' u' _ _ => decide (i' = i ∧ u' = u)
  | .topTree _ _ => false

private def gadgetScope {k m : ℕ} (i : Fin k) (u : Fin m) : Finset (LayeredVertex k m 20) :=
  Finset.univ.filter (fun x => inGadgetScope i u x = true)

private theorem mem_gadgetScope {k m : ℕ} {i : Fin k} {u : Fin m} {x : LayeredVertex k m 20} :
    x ∈ gadgetScope i u ↔
      match x with
      | .primary i' u' => i' = i.succ ∧ u' = u
      | .gadget i' u' _ _ => i' = i ∧ u' = u
      | .topTree _ _ => False := by
  simp only [gadgetScope, Finset.mem_filter, Finset.mem_univ, true_and]
  cases x <;> simp only [inGadgetScope, decide_eq_true_eq, Bool.false_eq_true]

private theorem gadgetScope_disjoint {k m : ℕ} {i : Fin k} {u u' : Fin m} (hne : u ≠ u') :
    Disjoint (gadgetScope i u) (gadgetScope i u') := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  rw [mem_gadgetScope] at hx hx'
  cases x with
  | primary _ _ => exact hne (hx.2.symm.trans hx'.2)
  | gadget _ _ _ _ => exact hne (hx.2.symm.trans hx'.2)
  | topTree _ _ => exact hx

private theorem gadgetScope_disjoint_prev {k m : ℕ} (i : Fin k) (u : Fin m) :
    Disjoint (gadgetScope i u) (Finset.univ.image (LayeredVertex.primary i.castSucc)) := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hx'
  rw [mem_gadgetScope] at hx
  have hlt : i.castSucc ≠ i.succ := fun h => by
    have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
  exact hlt hx.1

private theorem gadgetNode_active_of_root {k m K : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {C₀ C₁ : BWConfig (LayeredVertex k m 20)}
    {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ ms C₁)
    {i : Fin k} {u : Fin m}
    (hdisj : Disjoint (C₀.pebbles ∪ C₁.pebbles) (gadgetScope i u))
    (hu : LayeredVertex.primary i.succ u ∈ activeVerts ms) :
    ∀ x : ℕ, 1 ≤ x → x < 20 → gadgetNode f i u x ∈ activeVerts ms := by
  have hnode_mem : ∀ x : ℕ, 1 ≤ x → x < 20 → gadgetNode f i u x ∈ gadgetScope i u := by
    intro x hx1 hx2
    rw [mem_gadgetScope]
    dsimp only [gadgetNode]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx1 hx2
    by_cases hx_one : x = 1
    · subst hx_one
      simpa only [gadgetNode, show (1 : ℕ) ≤ 1 by decide, ↓reduceDIte] using hu
    · let p := x / 2
      have hp1 : 1 ≤ p := by omega
      have hpx : p < x := by omega
      have hp20 : p < 20 := by omega
      have hp_act := ih p hpx hp1 hp20
      have hadj : (layeredExpanderDAG k m hm f).Adj (gadgetNode f i u x)
          (gadgetNode f i u p) := by
        change gadgetNode f i u x ∈ layeredExpanderChildren hm f (gadgetNode f i u p)
        by_cases hp_one : p = 1
        · have hgp : gadgetNode f i u p = .primary i.succ u := by
            simp only [gadgetNode, hp_one, show (1 : ℕ) ≤ 1 by decide, ↓reduceDIte]
          rw [hgp]
          dsimp only [layeredExpanderChildren]
          simp only [Fin.val_succ, Nat.add_sub_cancel]
          have hx_pair : x = 2 ∨ x = 3 := by omega
          rcases hx_pair with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
        · have hgt1 : ¬ (p ≤ 1) := by omega
          have hgp : gadgetNode f i u p = .gadget i u ⟨p, hp20⟩ (by dsimp; omega) := by
            simp only [gadgetNode, hgt1, ↓reduceDIte, hp20]
          rw [hgp]
          dsimp only [layeredExpanderChildren]
          have hcase : 2 * p = x ∨ 2 * p + 1 = x := by omega
          rcases hcase with hc | hc
          · rw [hc]
            exact List.mem_cons_self
          · rw [hc]
            exact List.mem_cons_of_mem _ List.mem_cons_self
      have hnot : gadgetNode f i u x ∉ C₀.pebbles ∪ C₁.pebbles :=
        Finset.disjoint_right.1 hdisj (hnode_mem x hx1 hx2)
      exact active_pred_of_active hrun hp_act hadj hnot

private theorem gadget_pred_active {k m K : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {C₀ C₁ : BWConfig (LayeredVertex k m 20)}
    {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ ms C₁)
    {i : Fin k} {u : Fin m}
    (hdisj : Disjoint (C₀.pebbles ∪ C₁.pebbles) (gadgetScope i u))
    (hu : LayeredVertex.primary i.succ u ∈ activeVerts ms) :
    ∀ j : Fin 20,
      LayeredVertex.primary i.castSucc (f u j) ∉ C₀.pebbles ∪ C₁.pebbles →
      LayeredVertex.primary i.castSucc (f u j) ∈ activeVerts ms := by
  intro j hnot
  let p := (20 + j.val) / 2
  have hp1 : 1 ≤ p := by omega
  have hp20 : p < 20 := by omega
  have hp2 : 2 ≤ p := by omega
  have hp_act := gadgetNode_active_of_root hm f hrun hdisj hu p hp1 hp20
  have hgp : gadgetNode f i u p = .gadget i u ⟨p, hp20⟩ hp2 := by
    simp only [gadgetNode, show ¬ (p ≤ 1) by omega, ↓reduceDIte, hp20]
  have hleaf : gadgetNode f i u (20 + j.val) = .primary i.castSucc (f u j) := by
    dsimp only [gadgetNode]
    have h1 : ¬ (20 + j.val ≤ 1) := by omega
    have h2 : ¬ (20 + j.val < 20) := by omega
    simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    congr 2
    ext
    exact Nat.mod_eq_of_lt j.isLt
  have hadj : (layeredExpanderDAG k m hm f).Adj (.primary i.castSucc (f u j))
      (gadgetNode f i u p) := by
    change .primary i.castSucc (f u j) ∈ layeredExpanderChildren hm f (gadgetNode f i u p)
    rw [hgp]
    dsimp only [layeredExpanderChildren]
    have hcase : 2 * p = 20 + j.val ∨ 2 * p + 1 = 20 + j.val := by omega
    rcases hcase with hc | hc
    · rw [hc, hleaf]
      exact List.mem_cons_self
    · rw [hc, hleaf]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  exact active_pred_of_active hrun hp_act hadj hnot

private def layerSet (k m : ℕ) (i : Fin (k + 1)) : Finset (LayeredVertex k m 20) :=
  Finset.univ.image (LayeredVertex.primary i)

private theorem card_dirty_le_bdy_g {k m : ℕ} (i : Fin k) (S : Finset (Fin m))
    (Bdy : Finset (LayeredVertex k m 20)) :
    (S \ S.filter (fun u => Disjoint Bdy (gadgetScope i u))).card ≤
      (Bdy.filter fun x => ∃ u : Fin m, x ∈ gadgetScope i u).card := by
  let S_dirty := S \ S.filter (fun u => Disjoint Bdy (gadgetScope i u))
  let Bdy_g := Bdy.filter fun x => ∃ u : Fin m, x ∈ gadgetScope i u
  have hmap : ∀ u ∈ S_dirty, ∃ x ∈ Bdy_g, x ∈ gadgetScope i u := fun u hu => by
    have hnd := Finset.mem_sdiff.1 hu
    have hndisj : ¬ Disjoint Bdy (gadgetScope i u) := fun h =>
      hnd.2 (Finset.mem_filter.2 ⟨hnd.1, h⟩)
    obtain ⟨x, hxB, hxg⟩ := Finset.not_disjoint_iff.1 hndisj
    exact ⟨x, Finset.mem_filter.2 ⟨hxB, u, hxg⟩, hxg⟩
  choose gx hgx_in hgx_sc using fun u : { u // u ∈ S_dirty } => hmap u.val u.property
  have hinj : Function.Injective gx := fun a b hab => by
    by_contra hne
    have hd := gadgetScope_disjoint (i := i) (fun e => hne (Subtype.ext e))
    exact Finset.disjoint_left.1 hd (hgx_sc a) (hab ▸ hgx_sc b)
  calc S_dirty.card = S_dirty.attach.card := Finset.card_attach.symm
    _ = (S_dirty.attach.image gx).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ Bdy_g.card := Finset.card_le_card (Finset.image_subset_iff.2 fun u _ => hgx_in u)

private theorem clean_neighbors_subset_active {k m K : ℕ} (hm : 1 ≤ m) {f : Fin m → Fin 20 → Fin m}
    {C₀ C₁ : BWConfig (LayeredVertex k m 20)} {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ ms C₁)
    (i : Fin k) {S : Finset (Fin m)}
    (hS_act : ∀ u ∈ S, LayeredVertex.primary i.succ u ∈ activeVerts ms) :
    let Bdy := C₀.pebbles ∪ C₁.pebbles
    let S_clean := S.filter fun u => Disjoint Bdy (gadgetScope i u)
    let N_prim := (Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v) S_clean).image
      (LayeredVertex.primary (k := k) (m := m) (c := 20) i.castSucc)
    N_prim \ (Bdy ∩ layerSet k m i.castSucc) ⊆ activeVerts ms ∩ layerSet k m i.castSucc := by
  intro Bdy S_clean N_prim x hx
  obtain ⟨hxN, hxB⟩ := Finset.mem_sdiff.1 hx
  obtain ⟨w, hwN, rfl⟩ := Finset.mem_image.1 hxN
  dsimp only [Cslib.Bipartite.neighbors] at hwN
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwN
  obtain ⟨u, huS, j, rfl⟩ := hwN
  have huSc := Finset.mem_filter.1 huS
  have hnot : LayeredVertex.primary i.castSucc (f u j) ∉ Bdy := fun hmB =>
    hxB (Finset.mem_inter.2 ⟨hmB, Finset.mem_image.2 ⟨f u j, Finset.mem_univ _, rfl⟩⟩)
  exact Finset.mem_inter.2 ⟨gadget_pred_active hm f hrun huSc.2 (hS_act u huSc.1) j hnot,
    Finset.mem_image.2 ⟨f u j, Finset.mem_univ _, rfl⟩⟩

private theorem expand_active_layer {k m K : ℕ} (hm : 1 ≤ m) {f : Fin m → Fin 20 → Fin m}
    (hexp : Cslib.Bipartite.IsVertexExpander (fun u v => ∃ j, f u j = v) (m / 100) 6)
    (hmK : 8 * K ≤ m / 100)
    {C₀ C₁ : BWConfig (LayeredVertex k m 20)} {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ ms C₁)
    (hC₀ : C₀.card ≤ K) (hC₁ : C₁.card ≤ K) (i : Fin k)
    (hact : 8 * K ≤ (activeVerts ms ∩ layerSet k m i.succ).card) :
    36 * K ≤ (activeVerts ms ∩ layerSet k m i.castSucc).card := by
  let Bdy := C₀.pebbles ∪ C₁.pebbles
  have hBdy_card : Bdy.card ≤ 2 * K := by
    simp only [BWConfig.card] at hC₀ hC₁
    dsimp only [Bdy]
    finset_card [BWConfig.pebbles, hC₀, hC₁]
  let actNext := Finset.univ.filter fun u : Fin m =>
    LayeredVertex.primary i.succ u ∈ activeVerts ms
  have hactNext_card : 8 * K ≤ actNext.card := by
    have hinj : Function.Injective (LayeredVertex.primary (k := k) (m := m) (c := 20) i.succ) :=
      fun a b h => by cases h; rfl
    have heq :
        actNext.image (LayeredVertex.primary i.succ) = activeVerts ms ∩ layerSet k m i.succ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        actNext, layerSet]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu, u, rfl⟩
      · rintro ⟨hx, u, rfl⟩
        exact ⟨u, hx, rfl⟩
    rw [← heq, Finset.card_image_of_injective _ hinj] at hact
    exact hact
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hactNext_card
  let Bdy_g := Bdy.filter fun x => ∃ u : Fin m, x ∈ gadgetScope i u
  let Bdy_p := Bdy ∩ layerSet k m i.castSucc
  have hgp_disj : Disjoint Bdy_g Bdy_p := Finset.disjoint_left.2 fun x hg hp => by
    obtain ⟨u, hxu⟩ := (Finset.mem_filter.1 hg).2
    exact Finset.disjoint_left.1 (gadgetScope_disjoint_prev i u) hxu (Finset.mem_inter.1 hp).2
  have hgp_card : Bdy_g.card + Bdy_p.card ≤ 2 * K := by
    have hsub : Bdy_g ∪ Bdy_p ⊆ Bdy :=
      Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
    finset_card [hgp_disj, hsub, hBdy_card]
  let S_clean := S.filter fun u => Disjoint Bdy (gadgetScope i u)
  let S_dirty := S \ S_clean
  have hdirty_le : S_dirty.card ≤ Bdy_g.card := card_dirty_le_bdy_g i S Bdy
  have hS_split : S_clean.card + S_dirty.card = S.card := by
    have hsub : S_clean ⊆ S := Finset.filter_subset _ _
    dsimp only [S_dirty]
    finset_card [hsub]
  have hSclean_le : S_clean.card ≤ m / 100 := by omega
  have hexp_nat : 6 * S_clean.card ≤
      (Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v) S_clean).card := by
    exact_mod_cast hexp S_clean hSclean_le
  let N_prim := (Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v) S_clean).image
    (LayeredVertex.primary (k := k) (m := m) (c := 20) i.castSucc)
  have hNprim_card : N_prim.card =
      (Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v) S_clean).card :=
    Finset.card_image_of_injective _ fun a b h => by cases h; rfl
  have hsub_act : N_prim \ Bdy_p ⊆ activeVerts ms ∩ layerSet k m i.castSucc :=
    clean_neighbors_subset_active hm hrun i fun u hu => (Finset.mem_filter.1 (hS_sub hu)).2
  have hfinal : N_prim.card ≤ (activeVerts ms ∩ layerSet k m i.castSucc).card + Bdy_p.card := by
    finset_card [hsub_act]
  omega

private theorem peel_active_prefix {V : Type*} [DecidableEq V] {G : Digraph V} {K K' : ℕ}
    (hKK : K' ≤ K) :
    ∀ (chunks : List (List (BWMove V))) (C₀ C₁ : BWConfig V) (A : Finset V) (T : ℕ),
      1 ≤ T →
      (blackWhitePebbleGame G K).MTr C₀ chunks.flatten C₁ →
      (∀ ch ∈ chunks, ∃ S : Finset V, S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S) →
      T ≤ (activeVerts chunks.flatten ∩ A).card →
      ∃ (pre suf : List (List (BWMove V))) (C_mid : BWConfig V),
        pre ++ suf = chunks ∧
        pre ≠ [] ∧
        (blackWhitePebbleGame G K).MTr C₀ pre.flatten C_mid ∧
        (blackWhitePebbleGame G K).MTr C_mid suf.flatten C₁ ∧
        T ≤ (activeVerts pre.flatten ∩ A).card ∧
        (activeVerts pre.flatten ∩ A).card ≤ T + K
  | [], _, _, _, T, hT, _, _, hle => by
    simp only [List.flatten_nil, activeVerts_nil, Finset.empty_inter, Finset.card_empty] at hle
    omega
  | ch :: rest, C₀, C₁, A, T, hT, hrun, hsupp, hle => by
    have hsupp_ch : ∃ S : Finset V, S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S :=
      hsupp ch List.mem_cons_self
    obtain ⟨S_ch, hS_card, hS_mv⟩ := hsupp_ch
    have hch_card : (activeVerts ch ∩ A).card ≤ K := by
      have h1 : activeVerts ch ∩ A ⊆ S_ch :=
        Finset.inter_subset_left.trans (activeVerts_subset_of_support hS_mv)
      exact (Finset.card_le_card h1).trans (hS_card.trans hKK)
    rw [List.flatten_cons] at hrun hle
    obtain ⟨C_step, h1, h2⟩ := (LTS.MTr.append_iff _).1 hrun
    by_cases hch_ge : T ≤ (activeVerts ch ∩ A).card
    · refine ⟨[ch], rest, C_step, rfl, by simp, ?_, h2, ?_, ?_⟩
      · simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using h1
      · simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using hch_ge
      · simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using
          hch_card.trans (Nat.le_add_left K T)
    · let B := A \ activeVerts ch
      let T' := T - (activeVerts ch ∩ A).card
      have hT' : 1 ≤ T' := by omega
      have hsplit_eq : activeVerts (ch ++ rest.flatten) ∩ A =
          (activeVerts ch ∩ A) ∪ (activeVerts rest.flatten ∩ B) := by
        ext v
        simp only [activeVerts_append, Finset.mem_inter, Finset.mem_union, B, Finset.mem_sdiff]
        tauto
      have hdisj_ab : Disjoint (activeVerts ch ∩ A) (activeVerts rest.flatten ∩ B) :=
        Finset.disjoint_left.2 fun v hv1 hv2 =>
          (Finset.mem_sdiff.1 (Finset.mem_inter.1 hv2).2).2 (Finset.mem_inter.1 hv1).1
      rw [hsplit_eq, Finset.card_union_of_disjoint hdisj_ab] at hle
      have hle' : T' ≤ (activeVerts rest.flatten ∩ B).card := by omega
      obtain ⟨pre', suf, C_mid, hps, _, h1', h2', hlow', hhigh'⟩ :=
        peel_active_prefix hKK rest C_step C₁ B T' hT' h2
          (fun x hx => hsupp x (List.mem_cons_of_mem _ hx)) hle'
      have hcard_pre : (activeVerts (ch :: pre').flatten ∩ A).card =
          (activeVerts ch ∩ A).card + (activeVerts pre'.flatten ∩ B).card := by
        have heq_pre : activeVerts (ch :: pre').flatten ∩ A =
            (activeVerts ch ∩ A) ∪ (activeVerts pre'.flatten ∩ B) := by
          ext v
          simp only [List.flatten_cons, activeVerts_append, Finset.mem_inter, Finset.mem_union,
            B, Finset.mem_sdiff]
          tauto
        have hd_pre : Disjoint (activeVerts ch ∩ A) (activeVerts pre'.flatten ∩ B) :=
          Finset.disjoint_left.2 fun v hv1 hv2 =>
            (Finset.mem_sdiff.1 (Finset.mem_inter.1 hv2).2).2 (Finset.mem_inter.1 hv1).1
        rw [heq_pre, Finset.card_union_of_disjoint hd_pre]
      refine ⟨ch :: pre', suf, C_mid, by rw [← hps]; rfl, by simp,
        by rw [List.flatten_cons]; exact LTS.MTr.comp _ h1 h1', h2', by omega, by omega⟩

private theorem peel_layer_step {k m K K' r : ℕ} (hm : 1 ≤ m) {f : Fin m → Fin 20 → Fin m}
    (hK1 : 1 ≤ K) (hKK : K' ≤ K) {j : Fin (k + 1)}
    (ih : ∀ (sub : List (List (BWMove (LayeredVertex k m 20))))
      (C₀ C₁ : BWConfig (LayeredVertex k m 20)),
      (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ sub.flatten C₁ →
      C₀.card ≤ K → C₁.card ≤ K →
      (∀ ch ∈ sub, ∃ S : Finset (LayeredVertex k m 20), S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S) →
      8 * K ≤ (activeVerts sub.flatten ∩ layerSet k m j).card → 4 ^ r ≤ sub.length)
    {full : List (List (BWMove (LayeredVertex k m 20)))}
    {Cs C₁ : BWConfig (LayeredVertex k m 20)} (d : ℕ)
    (hrun_f : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr Cs full.flatten C₁)
    (hCs : Cs.card ≤ K)
    (hfsupp : ∀ ch ∈ full, ∃ S : Finset (LayeredVertex k m 20),
      S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S)
    (hfcard : (d + 9) * K ≤ (activeVerts full.flatten ∩ layerSet k m j).card) :
    ∃ (suf : List (List (BWMove (LayeredVertex k m 20))))
      (Cm : BWConfig (LayeredVertex k m 20)),
      4 ^ r + suf.length ≤ full.length ∧ Cm.card ≤ K ∧
      (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr Cm suf.flatten C₁ ∧
      (∀ ch ∈ suf, ∃ S : Finset (LayeredVertex k m 20), S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S) ∧
      d * K ≤ (activeVerts suf.flatten ∩ layerSet k m j).card := by
  obtain ⟨c, suf, Cm, hsp, _, hrun_c, hrun_s, hlow, hhigh⟩ :=
    peel_active_prefix hKK full Cs C₁ (layerSet k m j) (8 * K) (by omega) hrun_f hfsupp
      (by nlinarith)
  have hCm : Cm.card ≤ K := card_le_of_blackWhitePebbleGame_mTr hrun_c hCs
  have hlen_c := ih c Cs Cm hrun_c hCs hCm
    (fun ch hch => hfsupp ch (hsp ▸ List.mem_append_left suf hch)) hlow
  have hsplit : activeVerts full.flatten ∩ layerSet k m j ⊆
      (activeVerts c.flatten ∩ layerSet k m j) ∪
        (activeVerts suf.flatten ∩ layerSet k m j) := fun x hx => by
    rw [← hsp, List.flatten_append, activeVerts_append] at hx
    simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
    exact hx.1.elim (fun hc => Or.inl ⟨hc, hx.2⟩) (fun hs => Or.inr ⟨hs, hx.2⟩)
  refine ⟨suf, Cm, by rw [← hsp, List.length_append]; omega, hCm, hrun_s,
    fun ch hch => hfsupp ch (hsp ▸ List.mem_append_right c hch), ?_⟩
  have hmul : (d + 9) * K = d * K + 9 * K := by ring
  finset_card [hsplit, hhigh, hfcard, hmul]

private theorem layer_active_length_ge {k m K K' : ℕ} (hm : 1 ≤ m) {f : Fin m → Fin 20 → Fin m}
    (hexp : Cslib.Bipartite.IsVertexExpander (fun u v => ∃ j, f u j = v) (m / 100) 6)
    (hK1 : 1 ≤ K) (hKK : K' ≤ K) (hmK : 8 * K ≤ m / 100) :
    ∀ (r : ℕ) (i : Fin (k + 1)), r ≤ i.val →
      ∀ (sub : List (List (BWMove (LayeredVertex k m 20))))
        (C₀ C₁ : BWConfig (LayeredVertex k m 20)),
        (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ sub.flatten C₁ →
        C₀.card ≤ K → C₁.card ≤ K →
        (∀ ch ∈ sub, ∃ S : Finset (LayeredVertex k m 20), S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S) →
        8 * K ≤ (activeVerts sub.flatten ∩ layerSet k m i).card →
        4 ^ r ≤ sub.length
  | 0, _, _, sub, _, _, _, _, _, _, hcard => by
    by_cases hsub0 : sub = []
    · subst hsub0
      simp only [List.flatten_nil, activeVerts_nil, Finset.empty_inter, Finset.card_empty] at hcard
      omega
    · rw [pow_zero]
      exact List.length_pos_of_ne_nil hsub0
  | r + 1, i, hr, sub, C₀, C₁, hrun, hC₀, hC₁, hsub_supp, hcard => by
    let i' : Fin k := ⟨i.val - 1, by omega⟩
    have hi_eq : i = i'.succ := by
      ext
      simp only [i', Fin.val_succ]
      omega
    rw [hi_eq] at hcard
    have hri' : r ≤ i'.castSucc.val := by
      have h := hi_eq ▸ hr
      simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
      omega
    have hexp_next := expand_active_layer hm hexp hmK hrun hC₀ hC₁ i' hcard
    have ih := fun sub' C₀' C₁' =>
      layer_active_length_ge hm hexp hK1 hKK hmK r i'.castSucc hri' sub' C₀' C₁'
    obtain ⟨s₁, Cm₁, hl₁, hm₁, hrun_s₁, hs₁_supp, hs₁_card⟩ :=
      peel_layer_step hm hK1 hKK ih 27 hrun hC₀ hsub_supp
        (by simpa only [show 27 + 9 = 36 by rfl] using hexp_next)
    obtain ⟨s₂, Cm₂, hl₂, hm₂, hrun_s₂, hs₂_supp, hs₂_card⟩ :=
      peel_layer_step hm hK1 hKK ih 18 hrun_s₁ hm₁ hs₁_supp
        (by simpa only [show 18 + 9 = 27 by rfl] using hs₁_card)
    obtain ⟨c₄, Cm₃, hl₃, hm₃, hrun_c₄, hc₄_supp, hc₄_card⟩ :=
      peel_layer_step hm hK1 hKK ih 9 hrun_s₂ hm₂ hs₂_supp
        (by simpa only [show 9 + 9 = 18 by rfl] using hs₂_card)
    have h4_4 := ih c₄ Cm₃ C₁ hrun_c₄ hm₃ hC₁ hc₄_supp (by omega)
    rw [pow_succ']
    omega

/-- **Chunked black-white pebbling length lower bound** on `layeredExpanderDAG`: if `f` induces a
`(m / 100, 6)`-vertex expander and `8 * K ≤ m / 100` (`K' ≤ K`, `1 ≤ K`), any chunked visiting
black-white pebbling has at least `4 ^ k` chunks. -/
theorem le_length_of_chunkedBWPebbling_layeredExpanderDAG {k m K K' len : ℕ}
    (hm : 1 ≤ m) {f : Fin m → Fin 20 → Fin m}
    (hexp : Cslib.Bipartite.IsVertexExpander (fun u v => ∃ j, f u j = v) (m / 100) 6)
    (hK1 : 1 ≤ K) (hKK : K' ≤ K) (hmK : 8 * K ≤ m / 100)
    (hchunk : ChunkedBWPebbling (layeredExpanderDAG k m hm f) K K' len
      (layeredExpanderDAGSink k m hm)) :
    4 ^ k ≤ len := by
  obtain ⟨chunks, hlen, hsupp, ms₁, ms₂, C_vis, hflat, h1, htC, h2⟩ := hchunk
  have hrun_full : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr
      .empty chunks.flatten .empty := by
    rw [← hflat]
    exact LTS.MTr.comp _ h1 h2
  have hsink_act : layeredExpanderDAGSink k m hm ∈ activeVerts chunks.flatten := by
    rw [← hflat, mem_activeVerts]
    exact active_of_visited h1 h2 htC (by simp [BWConfig.pebbles, BWConfig.empty])
      (by simp [BWConfig.pebbles, BWConfig.empty])
  have htop_act : ∀ u : Fin m,
      LayeredVertex.primary ⟨k, Nat.lt_succ_self k⟩ u ∈ activeVerts chunks.flatten :=
    topNode_active_of_sink hm f hrun_full hsink_act
  have hlayer_top :
      8 * K ≤ (activeVerts chunks.flatten ∩ layerSet k m ⟨k, Nat.lt_succ_self k⟩).card := by
    have hsub : layerSet k m ⟨k, Nat.lt_succ_self k⟩ ⊆
        activeVerts chunks.flatten ∩ layerSet k m ⟨k, Nat.lt_succ_self k⟩ := fun x hx => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_inter.2 ⟨htop_act u, hx⟩
    have hcard_top : (layerSet k m ⟨k, Nat.lt_succ_self k⟩).card = m := by
      have hinj : Function.Injective
          (LayeredVertex.primary (k := k) (m := m) (c := 20) ⟨k, Nat.lt_succ_self k⟩) :=
        fun a b h => by cases h; rfl
      rw [layerSet, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have h100 : m / 100 ≤ m := Nat.div_le_self m 100
    have hle_top : m ≤ (layerSet k m ⟨k, Nat.lt_succ_self k⟩).card := by rw [hcard_top]
    exact (hmK.trans h100).trans (hle_top.trans (Finset.card_le_card hsub))
  exact (layer_active_length_ge hm hexp hK1 hKK hmK k ⟨k, Nat.lt_succ_self k⟩ le_rfl chunks
    .empty .empty hrun_full (by simp) (by simp) hsupp hlayer_top).trans hlen

/-- **Resolution proof-length lower bound** on `xorPebbling (layeredExpanderDAG k m hm f) sink`:
whenever `f` defines a `(m / 100, 6)`-vertex expander and clause space `s` satisfies
`8 * (2 * s + 4) ≤ m / 100`, every space-`s` length-`L` Resolution refutation satisfies
`4 ^ k ≤ L + 1`. -/
theorem length_lowerBound_xorPebbling_layeredExpanderDAG {k m s L : ℕ} (hm : 1 ≤ m)
    {f : Fin m → Fin 20 → Fin m}
    (hexp : Cslib.Bipartite.IsVertexExpander (fun u v => ∃ j, f u j = v) (m / 100) 6)
    (h : (xorPebbling (layeredExpanderDAG k m hm f)
      (layeredExpanderDAGSink k m hm)).RefutableInSpaceAndTime s L)
    (hmK : 8 * (2 * s + 4) ≤ m / 100) : 4 ^ k ≤ L + 1 := by
  have hchunk := chunkedBWPebbling_of_refutableInSpaceAndTime_xorPebbling
    (layeredExpanderDAG_irrefl k m hm f) (layeredExpanderDAG_inDeg_le_two k m hm f) h
  exact le_length_of_chunkedBWPebbling_layeredExpanderDAG hm hexp (by omega) (by omega) hmK hchunk

/-- **Unconditional Resolution time–space tradeoff (parametric family)**: for every `k, m` with
`1 ≤ m`, there exists a `20`-left-bounded expander wiring `f` such that
`φ := xorPebbling (layeredExpanderDAG k m hm f) (layeredExpanderDAGSink k m hm)` over
`N ≤ 40 * (k + 1) * m` propositional variables satisfies simultaneously:
1. width at most `6` (`φ.RefutableInWidth 6`),
2. unconstrained linear-size Resolution refutations (`φ.RefutableInSize (13 * N + 5)`),
3. small clause-space refutations (`φ.RefutableInSpace (10 * k + 2 * Nat.clog 2 m + 10)`), and
4. exponential proof-length lower bound `4 ^ k ≤ L + 1` for every Resolution refutation in
   clause space `s` satisfying `8 * (2 * s + 4) ≤ m / 100`. -/
theorem unconditional_resolution_time_space_tradeoff (k m : ℕ) (hm : 1 ≤ m) :
    ∃ f : Fin m → Fin 20 → Fin m,
      let G := layeredExpanderDAG k m hm f
      let t := layeredExpanderDAGSink k m hm
      let φ := xorPebbling G t
      let N := Fintype.card (LayeredVertex k m 20 × Bool)
      N ≤ 40 * (k + 1) * m ∧
      (∀ c ∈ φ, c.width ≤ 6) ∧
      φ.RefutableInWidth 6 ∧
      φ.RefutableInSize (13 * N + 5) ∧
      φ.RefutableInSpace (10 * k + 2 * Nat.clog 2 m + 10) ∧
      ∀ s L, φ.RefutableInSpaceAndTime s L → 8 * (2 * s + 4) ≤ m / 100 → 4 ^ k ≤ L + 1 := by
  obtain ⟨f, _, hexp⟩ := exists_bipartite_vertex_expander m
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, card_layeredVertex, Fintype.card_bool]
    have hm1 : m - 1 ≤ m := Nat.sub_le m 1
    calc ((k + 1) * m + k * m * (20 - 2) + (m - 1)) * 2
        ≤ ((k + 1) * m + k * m * 18 + m) * 2 := by omega
      _ ≤ 20 * (k + 1) * m * 2 := by nlinarith
      _ = 40 * (k + 1) * m := by ring
  · intro c hc
    exact width_le_of_mem_xorPebbling (layeredExpanderDAG_inDeg_le_two k m hm f) _ hc
  · exact refutableInWidth_xorPebbling (layeredExpanderDAG_wellFounded k m hm f)
      (layeredExpanderDAG_inDeg_le_two k m hm f) _
  · have hsz := refutableInSize_xorPebbling (layeredExpanderDAG_wellFounded k m hm f)
      (layeredExpanderDAG_inDeg_le_two k m hm f) (layeredExpanderDAGSink k m hm)
    refine hsz.mono ?_
    rw [Fintype.card_prod, Fintype.card_bool]
    ring_nf; omega
  · have hbp := blackPebblable_layeredExpanderDAG k m hm f
    have hsp := refutableInSpace_xorPebbling_of_blackPebblable
      (layeredExpanderDAG_irrefl k m hm f) (layeredExpanderDAG_inDeg_le_two k m hm f) hbp
    simpa only [show 2 * (5 * k + Nat.clog 2 m + 2) + 6 =
      10 * k + 2 * Nat.clog 2 m + 10 by omega] using hsp
  · intro s L hst hmK
    exact length_lowerBound_xorPebbling_layeredExpanderDAG hm hexp hst hmK

private theorem clog_two_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  calc a * b ≤ 2 ^ Nat.clog 2 a * 2 ^ Nat.clog 2 b :=
        Nat.mul_le_mul (Nat.le_pow_clog (by decide) a) (Nat.le_pow_clog (by decide) b)
    _ = 2 ^ (Nat.clog 2 a + Nat.clog 2 b) := (pow_add 2 _ _).symm

/-- **Concrete `2 ^ Ω(N^{1/3})` Resolution time–space separation at `Ω(N^{2/3})` clause space
[BenSassonNordstrom2011], [Nordstrom2013]** (cf. [BenSasson2009] for the variable-space precursor;
sublinear-space regime only, not the superlinear-space [BeameBeckImpagliazzo2016] tradeoff):
for every `n ≥ 1`, taking `k = n` and `m = 131072 * n ^ 2` gives a non-explicit `6`-CNF family
(existential `∃ f` in the expander wiring) over `N ≤ 5242880 * n ^ 2 * (n + 1)` variables
(`O(n ^ 3)`) that simultaneously has:
- unconstrained linear-size (`≤ 13 * N + 5`) and width-`6` refutations,
- small clause-space refutations in space `14 * n + 44` (`O(N^{1/3})`), and
- exponential length lower bound `4 ^ n ≤ L + 1` for every refutation using clause space
  `s ≤ 64 * n ^ 2` (`Ω(N^{2/3})`, strictly exceeding `14 * n + 44` for every `n ≥ 1`). -/
theorem exists_exponential_time_space_tradeoff (n : ℕ) (hn : 1 ≤ n) :
    let m := 131072 * n ^ 2
    have hm : 1 ≤ m := by
      have h1 : 1 ≤ n ^ 2 := one_le_pow₀ hn
      dsimp only [m]
      omega
    ∃ f : Fin m → Fin 20 → Fin m,
      let G := layeredExpanderDAG n m hm f
      let t := layeredExpanderDAGSink n m hm
      let φ := xorPebbling G t
      let N := Fintype.card (LayeredVertex n m 20 × Bool)
      N ≤ 5242880 * n ^ 2 * (n + 1) ∧
      (∀ c ∈ φ, c.width ≤ 6) ∧
      φ.RefutableInWidth 6 ∧
      φ.RefutableInSize (13 * N + 5) ∧
      φ.RefutableInSpace (14 * n + 44) ∧
      ∀ s L, φ.RefutableInSpaceAndTime s L → s ≤ 64 * n ^ 2 → 4 ^ n ≤ L + 1 := by
  intro m hm
  obtain ⟨f, hN, hw, hwid, hsz, hsp, hlb⟩ := unconditional_resolution_time_space_tradeoff n m hm
  refine ⟨f, ?_, hw, hwid, hsz, ?_, ?_⟩
  · calc Fintype.card (LayeredVertex n m 20 × Bool)
        ≤ 40 * (n + 1) * (131072 * n ^ 2) := hN
      _ = 5242880 * n ^ 2 * (n + 1) := by ring
  · have hclog_m : Nat.clog 2 m ≤ 17 + 2 * n := by
      have h131 : Nat.clog 2 131072 = 17 := by decide
      have hle_self : Nat.clog 2 n ≤ n :=
        (Nat.clog_le_iff_le_pow (by decide)).2 Nat.lt_two_pow_self.le
      have hsq : Nat.clog 2 (n ^ 2) ≤ 2 * n := by
        rw [sq]
        exact (clog_two_mul_le n n).trans (by omega)
      calc Nat.clog 2 (131072 * n ^ 2)
          ≤ Nat.clog 2 131072 + Nat.clog 2 (n ^ 2) := clog_two_mul_le _ _
        _ ≤ 17 + 2 * n := by omega
    obtain ⟨ms, M, hrun, hnil⟩ := hsp
    refine ⟨ms, M, ?_, hnil⟩
    exact CNF.configLTS_mTr_mono (by omega) hrun
  · intro s L hst hs
    have hmK : 8 * (2 * s + 4) ≤ m / 100 := by
      have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
      dsimp only [m]
      omega
    exact hlb s L hst hmK

end ActiveLowerBound

end Cslib.Logic.PL.CNF.PebblingSpace
