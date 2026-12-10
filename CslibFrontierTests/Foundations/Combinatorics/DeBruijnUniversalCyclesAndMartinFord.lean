/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

/-!
# Verification tests for `DeBruijnUniversalCyclesAndMartinFord`

Concrete non-vacuous finite witnesses covering every public declaration and all 9 public theorems:
1. Direct computable evaluation (`decide`/`rfl`) of `finWordBaseEquiv`, `deBruijnDigraph`,
   `wordOutDeg`, `wordInDeg`, `Cslib.Multidigraph.arcMatrix`, `cyclicWindow`,
   `IsCyclicDeBruijnSeq`, and `IsZeroAnchoredDeBruijnSeq` (both positive witnesses and
   non-de-Bruijn counterexamples), plus `finWordBaseEquiv_zero`,
   `isCyclicDeBruijnSeq_iff_existsUnique_window`, `deBruijnDigraph_regular`, and
   `deBruijnDigraph_arcMatrix_pow`.
2. Explicit `DeBruijnInArborescence` witnesses, `wordArbParent` convergence, and
   `deBruijnInArbEquivMultidigraph` round-trip bridge checks, plus `deBruijnDigraph_inArbCount`,
   `deBruijnDigraph_natCard_isInArborescence`, `card_isZeroAnchoredDeBruijnSeq`, and
   `card_isCyclicDeBruijnSeq` across `(k, n)` including boundary regimes `k = 1` and `n = 1`.
3. Direct computable execution of `martinFordDeBruijn` for `(2, 2)`, `(2, 3)`, `(2, 4)`, `(3, 2)`,
   `(1, 3)`, and `(3, 1)`, plus concrete first-disagreement extraction from
   `martinFordDeBruijn_is_lex_smallest`.
4. Exhaustive `#print axioms` checks on all 9 public theorems.
-/

namespace CslibFrontierTests.DeBruijnUniversalCyclesAndMartinFord

open Cslib.Combinatorics.DeBruijnUniversalCycles

/-! ### 1. Base-`k` encoding, de Bruijn digraphs, `A ^ (n - 1) = J`, and cyclic windows -/

/-- Helper to convert a `List ℕ` of length `m` into `Fin m → Fin k` for concrete witnesses. -/
private def wordOfList (k : ℕ) (hk : 1 ≤ k) (l : List ℕ) : Fin l.length → Fin k :=
  fun i => ⟨l.get i % k, Nat.mod_lt _ hk⟩

/-- Direct computable evaluation of `finWordBaseEquiv` and its inverse on `(k = 2, d = 3)` and
`(k = 3, d = 2)`, plus `finWordBaseEquiv_zero`. -/
example :
    (finWordBaseEquiv 2 3 (by decide)
      (fun j : Fin 3 =>
        if j.val = 0 then ⟨1, by decide⟩
        else if j.val = 1 then ⟨0, by decide⟩
        else ⟨1, by decide⟩)).val = 5 ∧
    (∀ j : Fin 3,
      ((finWordBaseEquiv 2 3 (by decide)).symm ⟨5, by decide⟩ j).val =
        if j.val = 0 then 1 else if j.val = 1 then 0 else 1) ∧
    (finWordBaseEquiv 3 2 (by decide)
      (fun j : Fin 2 =>
        if j.val = 0 then ⟨2, by decide⟩ else ⟨1, by decide⟩)).val = 7 ∧
    (∀ j : Fin 2,
      ((finWordBaseEquiv 3 2 (by decide)).symm ⟨7, by decide⟩ j).val =
        if j.val = 0 then 2 else 1) ∧
    (finWordBaseEquiv 2 3 (by decide) (fun _ => ⟨0, by decide⟩)).val = 0 :=
  ⟨by decide, by decide, by decide, by decide, finWordBaseEquiv_zero 2 3 (by decide)⟩

/-- Direct evaluation of `deBruijnDigraph 2 3`: `2`-regularity, explicit arcs,
`Cslib.Multidigraph.arcMatrix`, and `A ^ 2 = J`. -/
example :
    (∀ v : Fin 4,
      wordOutDeg (deBruijnDigraph 2 3 (by decide) (by decide)) v = 2 ∧
      wordInDeg (deBruijnDigraph 2 3 (by decide) (by decide)) v = 2) ∧
    (deBruijnDigraph 2 3 (by decide) (by decide)).tail ⟨5, by decide⟩ = ⟨2, by decide⟩ ∧
    (deBruijnDigraph 2 3 (by decide) (by decide)).head ⟨5, by decide⟩ = ⟨1, by decide⟩ ∧
    (Cslib.Multidigraph.arcMatrix (deBruijnDigraph 2 3 (by decide) (by decide)).tail
      (deBruijnDigraph 2 3 (by decide) (by decide)).head ℤ ⟨2, by decide⟩ ⟨1, by decide⟩ =
      (1 : ℤ)) ∧
    (∀ u v : Fin (2 ^ (3 - 1)),
      (Cslib.Multidigraph.arcMatrix (deBruijnDigraph 2 3 (by decide) (by decide)).tail
        (deBruijnDigraph 2 3 (by decide) (by decide)).head ℤ ^ 2) u v = (1 : ℤ)) := by
  refine ⟨fun v => deBruijnDigraph_regular 2 3 (by decide) (by decide) v, by decide, by decide,
    ?_, ?_⟩
  · rw [Cslib.Multidigraph.arcMatrix_apply]; decide
  · intro u v
    exact congrFun (congrFun (deBruijnDigraph_arcMatrix_pow 2 3 (by decide) (by decide)) u) v

/-- Concrete `IsCyclicDeBruijnSeq` / `IsZeroAnchoredDeBruijnSeq` positive and negative checks via
their computable `Decidable` instances. -/
private def dbSeq23Alt : Fin (2 ^ 3) → Fin 2 :=
  fun i => (wordOfList 2 (by decide) [0, 0, 0, 1, 1, 1, 0, 1]) ⟨i.val, i.is_lt⟩

private def dbSeq23Rot : Fin (2 ^ 3) → Fin 2 :=
  fun i => (wordOfList 2 (by decide) [0, 1, 1, 1, 0, 0, 0, 1]) ⟨i.val, i.is_lt⟩

private def nonDbSeq23 : Fin (2 ^ 3) → Fin 2 :=
  fun i => (wordOfList 2 (by decide) [0, 0, 0, 1, 0, 1, 0, 1]) ⟨i.val, i.is_lt⟩

example :
    IsZeroAnchoredDeBruijnSeq 2 3 (by decide) dbSeq23Alt ∧
    IsCyclicDeBruijnSeq 2 3 (by decide) dbSeq23Rot ∧
    ¬ IsZeroAnchoredDeBruijnSeq 2 3 (by decide) dbSeq23Rot ∧
    ¬ IsCyclicDeBruijnSeq 2 3 (by decide) nonDbSeq23 := by
  decide

/-- Instantiating `isCyclicDeBruijnSeq_iff_existsUnique_window` and `deBruijnDigraph_arcMatrix_pow`
at `(k = 2, n = 3)` and boundary cases `(k = 1, n = 3)` and `(k = 3, n = 1)`. -/
example :
    (∃! i : Fin (2 ^ 3),
      cyclicWindow 2 3 (by decide) dbSeq23Alt i =
        fun j : Fin 3 =>
          if j.val = 0 then ⟨1, by decide⟩
          else if j.val = 1 then ⟨0, by decide⟩
          else ⟨1, by decide⟩) ∧
    (Cslib.Multidigraph.arcMatrix (deBruijnDigraph 1 3 (by decide) (by decide)).tail
        (deBruijnDigraph 1 3 (by decide) (by decide)).head ℤ ^ 2 =
      Matrix.of (fun _ _ => (1 : ℤ))) ∧
    (Cslib.Multidigraph.arcMatrix (deBruijnDigraph 3 1 (by decide) (by decide)).tail
        (deBruijnDigraph 3 1 (by decide) (by decide)).head ℤ ^ 0 =
      Matrix.of (fun _ _ => (1 : ℤ))) :=
  ⟨(isCyclicDeBruijnSeq_iff_existsUnique_window 2 3 (by decide) dbSeq23Alt).mp (by decide) _,
    deBruijnDigraph_arcMatrix_pow 1 3 (by decide) (by decide),
    deBruijnDigraph_arcMatrix_pow 3 1 (by decide) (by decide)⟩

/-! ### 2. Spanning in-arborescences and Flye Sainte-Marie–de Bruijn sequence counts -/

/-- Explicit spanning in-arborescence of `deBruijnDigraph 2 3` rooted at `00` (`0`):
`01 ↦ 010 (1 → 2 → 0)`, `10 ↦ 100 (2 → 0)`, `11 ↦ 110 (3 → 2 → 0)`. -/
private def db23ArbA :
    DeBruijnInArborescence (deBruijnDigraph 2 3 (by decide) (by decide)) ⟨0, by decide⟩ where
  arc v := ⟨2 * v.val.val, by omega⟩
  tail_eq := by decide
  converges := by decide

/-- Second distinct spanning in-arborescence of `deBruijnDigraph 2 3` rooted at `00` (`0`):
`01 ↦ 011 (1 → 3 → 2 → 0)`, `10 ↦ 100 (2 → 0)`, `11 ↦ 110 (3 → 2 → 0)`. -/
private def db23ArbB :
    DeBruijnInArborescence (deBruijnDigraph 2 3 (by decide) (by decide)) ⟨0, by decide⟩ where
  arc v :=
    if v.val.val = 1 then ⟨3, by decide⟩ else ⟨2 * v.val.val, by omega⟩
  tail_eq := by decide
  converges := by decide

/-- Non-vacuity, `wordArbParent` step, and public `deBruijnInArbEquivMultidigraph` bridge check
on `db23ArbA ≠ db23ArbB`. -/
example :
    db23ArbA ≠ db23ArbB ∧
    wordArbParent (deBruijnDigraph 2 3 (by decide) (by decide)) ⟨0, by decide⟩ db23ArbB.arc
      ⟨1, by decide⟩ = ⟨3, by decide⟩ ∧
    (deBruijnInArbEquivMultidigraph (deBruijnDigraph 2 3 (by decide) (by decide)) ⟨0, by decide⟩
      ).symm (deBruijnInArbEquivMultidigraph (deBruijnDigraph 2 3 (by decide) (by decide))
        ⟨0, by decide⟩ db23ArbA) = db23ArbA := by
  refine ⟨?_, by decide, Equiv.symm_apply_apply _ _⟩
  intro h
  have h1 : db23ArbA.arc ⟨⟨1, by decide⟩, by decide⟩ =
      db23ArbB.arc ⟨⟨1, by decide⟩, by decide⟩ := by
    rw [h]
  exact absurd h1 (by decide)

/-- Instantiating `deBruijnDigraph_inArbCount` and `deBruijnDigraph_natCard_isInArborescence`
across `(2, 3)`, `(2, 4)`, `(3, 2)`, and boundary cases `(1, 3)` and `(3, 1)`. -/
example :
    Fintype.card (DeBruijnInArborescence
      (deBruijnDigraph 2 3 (by decide) (by decide)) ⟨0, by decide⟩) = 2 ∧
    Nat.card { f : {v : Fin (2 ^ (3 - 1)) // v ≠ ⟨0, by decide⟩} → Fin (2 ^ 3) //
      Cslib.Multidigraph.IsInArborescence
        (deBruijnDigraph 2 3 (by decide) (by decide)).tail
        (deBruijnDigraph 2 3 (by decide) (by decide)).head ⟨0, by decide⟩ f } = 2 ∧
    Fintype.card (DeBruijnInArborescence
      (deBruijnDigraph 2 4 (by decide) (by decide)) ⟨0, by decide⟩) = 16 ∧
    Fintype.card (DeBruijnInArborescence
      (deBruijnDigraph 3 2 (by decide) (by decide)) ⟨0, by decide⟩) = 3 ∧
    Fintype.card (DeBruijnInArborescence
      (deBruijnDigraph 1 3 (by decide) (by decide)) ⟨0, by decide⟩) = 1 ∧
    Fintype.card (DeBruijnInArborescence
      (deBruijnDigraph 3 1 (by decide) (by decide)) ⟨0, by decide⟩) = 1 :=
  ⟨deBruijnDigraph_inArbCount 2 3 (by decide) (by decide) ⟨0, by decide⟩,
    deBruijnDigraph_natCard_isInArborescence 2 3 (by decide) (by decide) ⟨0, by decide⟩,
    deBruijnDigraph_inArbCount 2 4 (by decide) (by decide) ⟨0, by decide⟩,
    deBruijnDigraph_inArbCount 3 2 (by decide) (by decide) ⟨0, by decide⟩,
    deBruijnDigraph_inArbCount 1 3 (by decide) (by decide) ⟨0, by decide⟩,
    deBruijnDigraph_inArbCount 3 1 (by decide) (by decide) ⟨0, by decide⟩⟩

/-- Instantiating `card_isZeroAnchoredDeBruijnSeq` and `card_isCyclicDeBruijnSeq` on `(2, 2)`,
`(2, 3)`, `(2, 4)`, `(3, 2)`, and boundary cases `(1, 3)` and `(3, 1)`. -/
example :
    ((Finset.univ : Finset (Fin (2 ^ 2) → Fin 2)).filter
      (IsZeroAnchoredDeBruijnSeq 2 2 (by decide))).card = 1 ∧
    ((Finset.univ : Finset (Fin (2 ^ 2) → Fin 2)).filter
      (IsCyclicDeBruijnSeq 2 2 (by decide))).card = 4 ∧
    ((Finset.univ : Finset (Fin (2 ^ 3) → Fin 2)).filter
      (IsZeroAnchoredDeBruijnSeq 2 3 (by decide))).card = 2 ∧
    ((Finset.univ : Finset (Fin (2 ^ 3) → Fin 2)).filter
      (IsCyclicDeBruijnSeq 2 3 (by decide))).card = 16 ∧
    ((Finset.univ : Finset (Fin (2 ^ 4) → Fin 2)).filter
      (IsZeroAnchoredDeBruijnSeq 2 4 (by decide))).card = 16 ∧
    ((Finset.univ : Finset (Fin (2 ^ 4) → Fin 2)).filter
      (IsCyclicDeBruijnSeq 2 4 (by decide))).card = 256 ∧
    ((Finset.univ : Finset (Fin (3 ^ 2) → Fin 3)).filter
      (IsZeroAnchoredDeBruijnSeq 3 2 (by decide))).card = 24 ∧
    ((Finset.univ : Finset (Fin (3 ^ 2) → Fin 3)).filter
      (IsCyclicDeBruijnSeq 3 2 (by decide))).card = 216 ∧
    ((Finset.univ : Finset (Fin (1 ^ 3) → Fin 1)).filter
      (IsZeroAnchoredDeBruijnSeq 1 3 (by decide))).card = 1 ∧
    ((Finset.univ : Finset (Fin (3 ^ 1) → Fin 3)).filter
      (IsZeroAnchoredDeBruijnSeq 3 1 (by decide))).card = 2 ∧
    ((Finset.univ : Finset (Fin (3 ^ 1) → Fin 3)).filter
      (IsCyclicDeBruijnSeq 3 1 (by decide))).card = 6 :=
  ⟨card_isZeroAnchoredDeBruijnSeq 2 2 (by decide) (by decide),
    card_isCyclicDeBruijnSeq 2 2 (by decide) (by decide),
    card_isZeroAnchoredDeBruijnSeq 2 3 (by decide) (by decide),
    card_isCyclicDeBruijnSeq 2 3 (by decide) (by decide),
    card_isZeroAnchoredDeBruijnSeq 2 4 (by decide) (by decide),
    card_isCyclicDeBruijnSeq 2 4 (by decide) (by decide),
    card_isZeroAnchoredDeBruijnSeq 3 2 (by decide) (by decide),
    card_isCyclicDeBruijnSeq 3 2 (by decide) (by decide),
    card_isZeroAnchoredDeBruijnSeq 1 3 (by decide) (by decide),
    card_isZeroAnchoredDeBruijnSeq 3 1 (by decide) (by decide),
    card_isCyclicDeBruijnSeq 3 1 (by decide) (by decide)⟩

/-! ### 3. Direct computable execution of `martinFordDeBruijn` & lex-minimality -/

/-- Direct computable `decide` execution of `martinFordDeBruijn` on `(2, 2)`, `(2, 3)`, `(2, 4)`,
`(3, 2)`, `(1, 3)`, and `(3, 1)`, verifying exact output sequences and zero-anchoring. -/
example :
    List.ofFn (fun i : Fin (2 ^ 2) => (martinFordDeBruijn 2 2 (by decide) (by decide) i).val) =
      [0, 0, 1, 1] ∧
    List.ofFn (fun i : Fin (2 ^ 3) => (martinFordDeBruijn 2 3 (by decide) (by decide) i).val) =
      [0, 0, 0, 1, 0, 1, 1, 1] ∧
    List.ofFn (fun i : Fin (2 ^ 4) => (martinFordDeBruijn 2 4 (by decide) (by decide) i).val) =
      [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1] ∧
    List.ofFn (fun i : Fin (3 ^ 2) => (martinFordDeBruijn 3 2 (by decide) (by decide) i).val) =
      [0, 0, 1, 0, 2, 1, 1, 2, 2] ∧
    List.ofFn (fun i : Fin (1 ^ 3) => (martinFordDeBruijn 1 3 (by decide) (by decide) i).val) =
      [0] ∧
    List.ofFn (fun i : Fin (3 ^ 1) => (martinFordDeBruijn 3 1 (by decide) (by decide) i).val) =
      [0, 1, 2] ∧
    IsZeroAnchoredDeBruijnSeq 2 3 (by decide) (martinFordDeBruijn 2 3 (by decide) (by decide)) ∧
    IsZeroAnchoredDeBruijnSeq 3 2 (by decide) (martinFordDeBruijn 3 2 (by decide) (by decide)) := by
  decide

/-- Instantiating `martinFordDeBruijn_is_lex_smallest` at `(2, 3)` against `00011101` produces
the exact first disagreement index `t = 4` (`0 < 1`). -/
example :
    ∃ t : Fin (2 ^ 3), t.val = 4 ∧
      (∀ r : Fin (2 ^ 3), r < t → dbSeq23Alt r = martinFordDeBruijn 2 3 (by decide) (by decide) r) ∧
      martinFordDeBruijn 2 3 (by decide) (by decide) t < dbSeq23Alt t := by
  rcases martinFordDeBruijn_is_lex_smallest 2 3 (by decide) (by decide) with ⟨_, hmin⟩
  rcases hmin dbSeq23Alt (by decide) (by decide) with ⟨t, hpre, hlt⟩
  refine ⟨t, ?_, hpre, hlt⟩
  by_contra hne
  have h4 : (⟨4, by decide⟩ : Fin (2 ^ 3)) < t ∨ t < ⟨4, by decide⟩ :=
    lt_or_gt_of_ne (fun h => hne (congrArg Fin.val h).symm)
  rcases h4 with hgt | hlt4
  · have hEq := hpre ⟨4, by decide⟩ hgt
    exact absurd hEq (by decide)
  · have hEq : ∀ r : Fin (2 ^ 3), r < ⟨4, by decide⟩ →
        dbSeq23Alt r = martinFordDeBruijn 2 3 (by decide) (by decide) r := by decide
    exact (ne_of_lt hlt) (hEq t hlt4).symm

/-! ### 4. Exhaustive `#print axioms` checks on all 9 public theorems -/

/--
info: 'Cslib.Combinatorics.DeBruijnUniversalCycles.finWordBaseEquiv_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finWordBaseEquiv_zero

/--
info: 'Cslib.Combinatorics.DeBruijnUniversalCycles.isCyclicDeBruijnSeq_iff_existsUnique_window'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCyclicDeBruijnSeq_iff_existsUnique_window

/--
info: 'Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_regular'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deBruijnDigraph_regular

/--
info: 'Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_arcMatrix_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deBruijnDigraph_arcMatrix_pow

/--
info: 'Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_inArbCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deBruijnDigraph_inArbCount

/--
info: 'Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_natCard_isInArborescence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deBruijnDigraph_natCard_isInArborescence

/--
info: 'Cslib.Combinatorics.DeBruijnUniversalCycles.card_isZeroAnchoredDeBruijnSeq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_isZeroAnchoredDeBruijnSeq

/--
info: 'Cslib.Combinatorics.DeBruijnUniversalCycles.card_isCyclicDeBruijnSeq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_isCyclicDeBruijnSeq

/--
info: 'Cslib.Combinatorics.DeBruijnUniversalCycles.martinFordDeBruijn_is_lex_smallest'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms martinFordDeBruijn_is_lex_smallest

end CslibFrontierTests.DeBruijnUniversalCyclesAndMartinFord
