/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Birkhoff Representation, Rota–Weisner–Crapo Möbius Theory, and Dowling–Wilson Inequalities

Strictly zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`),
computable order- and matroid-lattice combinatorics over `ℕ`, `ℤ`, and `ℚ`:

1. **Birkhoff's fundamental representation theorem for finite distributive lattices**
   (G. Birkhoff, *Rings of sets*, Duke Math. J. 3(3) (1937), 443–454):
   computable order isomorphism `birkhoffEquiv : L ≃o FinLowerSet {x : L // IsJoinIrred x}`,
   poset reconstruction `joinIrredFinLowerSetIso : P ≃o {I : FinLowerSet P // IsJoinIrred I}`,
   classification `nonempty_orderIso_iff_finLowerSet`, antichain bijection
   `finLowerSetEquivAntichain`, explicit order isomorphism
   `joinIrredOrderIsoMeetIrred : {x : L // IsJoinIrred x} ≃o {x : L // IsMeetIrred x}`, equal
   irreducible counts `card_joinIrred_eq_card_meetIrred`, and the exact Jordan–Dedekind maximal
   chain theorem `jordan_dedekind_distribLattice`.
2. **Rota's poset Möbius function, Weisner's theorem, Crapo's complementation theorem, and the
   partition-lattice Möbius value** (L. Weisner, *Abstract theory of inversion of finite series*,
   Trans. Amer. Math. Soc. 38(3) (1935), 474–484; M. P. Schützenberger, *Contribution aux
   applications statistiques de la théorie de l'information*, Publ. Inst. Statist. Univ. Paris 3
   (1954), 3–117; R. Frucht and G.-C. Rota, *La función de Möbius para particiones de un conjunto*,
   Scientia (Valparaíso) 122 (1963), 111–115; G.-C. Rota, *On the foundations of combinatorial
   theory I. Theory of Möbius functions*, Z. Wahrsch. Verw. Gebiete 2(4) (1964), 340–368;
   H. H. Crapo, *The Möbius function of a lattice*, J. Combin. Theory 1(1) (1966), 126–131):
   computable recursion `finPosetMoebius`, left/right interval sums
   `sum_finPosetMoebius_left_and_right`, left/right inversion `moebius_inversion_left` and
   `moebius_inversion_right` over arbitrary `[AddCommGroup M]`, order-dual symmetry
   `finPosetMoebius_orderDual`, product multiplicativity `finPosetMoebius_prod`, Boolean subset
   formula `finPosetMoebius_finset_subset`, primal/dual Weisner vanishing
   `weisner_sum_join_eq_zero` and `weisner_sum_meet_eq_zero`, exception-free Crapo complementation
   `crapo_complementation` and non-complemented vanishing
   `finPosetMoebius_eq_zero_of_not_complemented`, and the Schützenberger–Frucht–Rota formula
   `finPosetMoebius_partitionLattice` (`μ(⊥, ⊤) = (-1)^(n - 1) (n - 1)!`) proved directly via dual
   Weisner induction on computable canonical minimal-representative partitions `FinPartRGS n`.
3. **Finite geometric lattices, Rota sign alternation, Dowling–Wilson top-heavy inequalities, and
   Greene's generalized de Bruijn–Erdős bounds** (C. Greene, *A rank inequality for finite
   geometric lattices*, J. Combin. Theory 9(4) (1970), 357–364; T. A. Dowling and R. M. Wilson,
   *The slimmest geometric lattices*, Trans. Amer. Math. Soc. 196 (1974), 203–215, and *Whitney
   number inequalities for geometric lattices*, Proc. Amer. Math. Soc. 47(2) (1975), 504–512
   [DowlingWilson1975]):
   grading and Birkhoff rank submodularity `latRank_spec_and_submodular`, Rota strict Möbius sign
   alternation `finPosetMoebius_geometric_sign_pos`, pure-`ℚ` linear-algebraic injectivity proof of
   `dowling_wilson_top_heavy` (`∑_{i ≤ k} W_i ≤ ∑_{j ≤ k} W_{r - j}` for all `k ≤ r`), modular
   symmetry `whitneySnd_symm_of_modular` (`W_k = W_{r - k}`), Greene's atom-coatom and rank-`k`
   truncation bounds `greene_atoms_le_coatoms_and_whitneySnd` (`W_1 ≤ W_{r - 1}` and `W_1 ≤ W_k`),
   and concrete strict/equality witnesses `exists_geometric_strict_and_eq_whitneySnd`
   (`FinPartRGS 4` with `6 < 7`, `U_{3, 4}` with `4 < 6`, and Fano `PG(2, 2)` with `7 = 7`).

## Relationship to existing modules

* `Mathlib.Order.Birkhoff` (`OrderIso.lowerSetSupIrred`, `OrderIso.supIrredLowerSet`) and
  `Mathlib.Order.Irreducible` (`SupIrred`, `InfIrred`) establish Birkhoff representation over
  `Set`-backed `LowerSet` as `noncomputable` definitions without antichain bijections,
  join/meet-irreducible order duality, or Jordan–Dedekind chain length; here `Finset`-backed
  `FinLowerSet`, `IsJoinIrred`, and `IsMeetIrred` keep all definitions and instances `0`
  `noncomputable` and add `nonempty_orderIso_iff_finLowerSet`, `finLowerSetEquivAntichain`,
  `joinIrredOrderIsoMeetIrred`, `card_joinIrred_eq_card_meetIrred`, and
  `jordan_dedekind_distribLattice`.
* `Mathlib.Combinatorics.Enumerative.IncidenceAlgebra` (`IncidenceAlgebra.mu`,
  `moebius_inversion_bot`, `moebius_inversion_top`, `mu_toDual`, `mu_prod_mu`),
  `Mathlib.Order.Cover` (`CovBy`), and `Mathlib.Order.ModularLattice` (`IsUpperModularLattice`,
  `IsModularLattice`) define Möbius functions under `[LocallyFiniteOrder α]` with one-way inversion
  over `[Ring 𝕜]` and abstract covering/modularity typeclasses; here `finPosetMoebius` computes
  directly over `[Fintype P] [DecidableEq P] [DecidableLE P]` without `[LocallyFiniteOrder P]`,
  proves two-way `↔` left/right inversion over arbitrary `[AddCommGroup M]`, Boolean subset
  formulas, primal/dual Weisner, Crapo complementation, dual-Weisner
  `finPosetMoebius_partitionLattice`, and Rota sign alternation, while computable `IsPosetCover`
  (`instDecidableIsPosetCover`) and `IsFinGeometricLattice` keep finite covering chains and
  `latRank` self-contained with decidability instances.
* `CslibFrontier/Foundations/Order/UpperLower.lean` (`IsLowerSet.antitone_indicator_one`),
  `CslibFrontier/Foundations/Order/Mirsky.lean` (`exists_isChain_and_antichain_coloring`,
  `Order.height`), `CslibFrontier/Foundations/Order/AntitoneSwap.lean`,
  `CslibFrontier/Foundations/Order/BooleanSubalgebra.lean`,
  `CslibFrontier/Foundations/Order/Changes.lean`, and
  `CslibFrontier/Foundations/Order/FiniteFixedPoint.lean` treat `Set`-level lower-set indicators,
  chain–antichain height colourings, and monotone fixed points without finite lower-set lattices,
  irreducible duality, Möbius theory, or geometric-lattice Whitney inequalities.
* `CslibFrontier/Foundations/Combinatorics/SetPartition/Basic.lean` (`Cslib.SetPartition.blocks`,
  `Cslib.SetPartition.instFiniteSetoid`) and
  `CslibFrontier/Foundations/Combinatorics/SetPartition/JoinMatrix.lean`
  (`Cslib.SetPartition.mu_top`, `Cslib.SetPartition.rank_joinMatrix`) evaluate
  `IncidenceAlgebra.mu` on classical `Setoid α` via falling-factorial polynomial derivatives and
  prove join-matrix nonsingularity specifically for the partition lattice; here `finPosetMoebius`
  is computable on arbitrary finite posets, `finPosetMoebius_partitionLattice` derives
  `(-1)^(n - 1) (n - 1)!` on computable `FinPartRGS n` without polynomials from
  `weisner_sum_meet_eq_zero`, and `dowling_wilson_top_heavy` proves the general geometric-lattice
  Whitney-number inequalities.

## Main definitions

* `Cslib.Order.LatticeCombinatorics.IsJoinIrred`,
  `Cslib.Order.LatticeCombinatorics.instDecidableIsJoinIrred`: join-irreducible elements and
  decidability.
* `Cslib.Order.LatticeCombinatorics.IsMeetIrred`,
  `Cslib.Order.LatticeCombinatorics.instDecidableIsMeetIrred`: meet-irreducible elements and
  decidability.
* `Cslib.Order.LatticeCombinatorics.FinLowerSet`,
  `Cslib.Order.LatticeCombinatorics.instDecidableEqFinLowerSet`,
  `Cslib.Order.LatticeCombinatorics.instDistribLatticeFinLowerSet`,
  `Cslib.Order.LatticeCombinatorics.instBoundedOrderFinLowerSet`,
  `Cslib.Order.LatticeCombinatorics.instFintypeFinLowerSet`,
  `Cslib.Order.LatticeCombinatorics.instDecidableLEFinLowerSet`,
  `Cslib.Order.LatticeCombinatorics.instDecidableLTFinLowerSet`: finite lower sets, their
  computable bounded distributive lattice instances, and carrier specification
  `Cslib.Order.LatticeCombinatorics.finLowerSet_order_spec`.
* `Cslib.Order.LatticeCombinatorics.birkhoffEquiv`: Birkhoff order isomorphism
  `L ≃o FinLowerSet {x : L // IsJoinIrred x}` (with forward/inverse interface specification
  `Cslib.Order.LatticeCombinatorics.birkhoffEquiv_apply_and_symm`).
* `Cslib.Order.LatticeCombinatorics.joinIrredFinLowerSetIso`: poset reconstruction
  `P ≃o {I : FinLowerSet P // IsJoinIrred I}`.
* `Cslib.Order.LatticeCombinatorics.finLowerSetEquivAntichain`: bijection between lower sets and
  antichains of `P`.
* `Cslib.Order.LatticeCombinatorics.joinIrredOrderIsoMeetIrred`: order isomorphism
  `{x : L // IsJoinIrred x} ≃o {x : L // IsMeetIrred x}`.
* `Cslib.Order.LatticeCombinatorics.IsPosetCover`,
  `Cslib.Order.LatticeCombinatorics.instDecidableIsPosetCover`,
  `Cslib.Order.LatticeCombinatorics.IsMaxBotTopChain`: poset covering relation and maximal
  `⊥`-to-`⊤` chains.
* `Cslib.Order.LatticeCombinatorics.finPosetMoebius`: computable Rota poset Möbius function.
* `Cslib.Order.LatticeCombinatorics.latticeComplements`: finite set of lattice complements of `a`.
* `Cslib.Order.LatticeCombinatorics.FinPartRGS`,
  `Cslib.Order.LatticeCombinatorics.instDecidableEqFinPartRGS`,
  `Cslib.Order.LatticeCombinatorics.instFintypeFinPartRGS`,
  `Cslib.Order.LatticeCombinatorics.instLatticeFinPartRGS`,
  `Cslib.Order.LatticeCombinatorics.instBoundedOrderFinPartRGS`,
  `Cslib.Order.LatticeCombinatorics.instDecidableLEFinPartRGS`,
  `Cslib.Order.LatticeCombinatorics.instDecidableLTFinPartRGS`: computable canonical partition
  lattice `Π_n` on `Fin n`, its lattice instances, and refinement/bound specification
  `Cslib.Order.LatticeCombinatorics.finPartRGS_le_and_bounds`.
* `Cslib.Order.LatticeCombinatorics.IsFinGeometricLattice`,
  `Cslib.Order.LatticeCombinatorics.latRank`,
  `Cslib.Order.LatticeCombinatorics.whitneySnd`: finite geometric lattices, poset rank, and Whitney
  numbers of the second kind.

## Main results

* `Cslib.Order.LatticeCombinatorics.nonempty_orderIso_iff_finLowerSet`,
  `Cslib.Order.LatticeCombinatorics.card_joinIrred_eq_card_meetIrred`,
  `Cslib.Order.LatticeCombinatorics.jordan_dedekind_distribLattice`: poset-isomorphism
  characterization, join/meet-irreducible equinumerosity, and Jordan–Dedekind chain length.
* `Cslib.Order.LatticeCombinatorics.sum_finPosetMoebius_left_and_right`,
  `Cslib.Order.LatticeCombinatorics.moebius_inversion_left`,
  `Cslib.Order.LatticeCombinatorics.moebius_inversion_right`,
  `Cslib.Order.LatticeCombinatorics.finPosetMoebius_orderDual`,
  `Cslib.Order.LatticeCombinatorics.finPosetMoebius_prod`,
  `Cslib.Order.LatticeCombinatorics.finPosetMoebius_finset_subset`: Möbius interval identities,
  left/right inversion, duality, product multiplicativity, and Boolean `(-1)^#(T \ S)` formula.
* `Cslib.Order.LatticeCombinatorics.weisner_sum_join_eq_zero`,
  `Cslib.Order.LatticeCombinatorics.weisner_sum_meet_eq_zero`,
  `Cslib.Order.LatticeCombinatorics.crapo_complementation`,
  `Cslib.Order.LatticeCombinatorics.finPosetMoebius_eq_zero_of_not_complemented`: Weisner's primal
  and dual theorems, Crapo's complementation theorem, and non-complemented vanishing.
* `Cslib.Order.LatticeCombinatorics.finPosetMoebius_partitionLattice`: dual-Weisner evaluation
  `μ_{Π_n}(⊥, ⊤) = (-1)^(n - 1) (n - 1)!`.
* `Cslib.Order.LatticeCombinatorics.latRank_spec_and_submodular`,
  `Cslib.Order.LatticeCombinatorics.finPosetMoebius_geometric_sign_pos`,
  `Cslib.Order.LatticeCombinatorics.dowling_wilson_top_heavy`,
  `Cslib.Order.LatticeCombinatorics.whitneySnd_symm_of_modular`,
  `Cslib.Order.LatticeCombinatorics.greene_atoms_le_coatoms_and_whitneySnd`,
  `Cslib.Order.LatticeCombinatorics.exists_geometric_strict_and_eq_whitneySnd`: geometric-lattice
  grading/submodularity, Rota strict sign alternation, Dowling–Wilson top-heavy inequalities,
  modular symmetry, Greene's bounds, and strict/equality witnesses.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Order.LatticeCombinatorics

open Finset
open scoped BigOperators

universe u v

/-! ### 1. Birkhoff's (1937) representation theorem for finite distributive lattices -/

/-- An element `x` of a bounded lattice is join-irreducible if `x ≠ ⊥` and `x = a ⊔ b` implies
`x = a ∨ x = b`. -/
@[expose] def IsJoinIrred {L : Type u} [Lattice L] [BoundedOrder L] (x : L) : Prop :=
  x ≠ ⊥ ∧ ∀ a b : L, x = a ⊔ b → x = a ∨ x = b

/-- Computable decidability of `IsJoinIrred` on a finite lattice with decidable equality. -/
instance instDecidableIsJoinIrred {L : Type u} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] (x : L) : Decidable (IsJoinIrred x) :=
  inferInstanceAs (Decidable (x ≠ ⊥ ∧ ∀ a b : L, x = a ⊔ b → x = a ∨ x = b))

/-- An element `x` of a bounded lattice is meet-irreducible if `x ≠ ⊤` and `x = a ⊓ b` implies
`x = a ∨ x = b`. -/
@[expose] def IsMeetIrred {L : Type u} [Lattice L] [BoundedOrder L] (x : L) : Prop :=
  x ≠ ⊤ ∧ ∀ a b : L, x = a ⊓ b → x = a ∨ x = b

/-- Computable decidability of `IsMeetIrred` on a finite lattice with decidable equality. -/
instance instDecidableIsMeetIrred {L : Type u} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] (x : L) : Decidable (IsMeetIrred x) :=
  inferInstanceAs (Decidable (x ≠ ⊤ ∧ ∀ a b : L, x = a ⊓ b → x = a ∨ x = b))

/-- Finite downward-closed subsets (order ideals) of a poset `P`. -/
structure FinLowerSet (P : Type u) [PartialOrder P] where
  /-- Underlying finite set of elements in the lower set. -/
  carrier : Finset P
  /-- Downward closure of `carrier` under the partial order on `P`. -/
  isLower' : ∀ ⦃x y : P⦄, x ∈ carrier → y ≤ x → y ∈ carrier

private theorem FinLowerSet.ext_carrier {P : Type u} [PartialOrder P]
    {I J : FinLowerSet P} (h : I.carrier = J.carrier) : I = J := by
  cases I
  cases J
  cases h
  rfl

/-- Decidable equality on `FinLowerSet P` via equality of underlying carriers. -/
instance instDecidableEqFinLowerSet (P : Type u) [PartialOrder P] [DecidableEq P] :
    DecidableEq (FinLowerSet P) :=
  fun I J => decidable_of_iff (I.carrier = J.carrier)
    ⟨by intro h; exact FinLowerSet.ext_carrier h, congrArg FinLowerSet.carrier⟩

/-- Distributive lattice structure on `FinLowerSet P` ordered by inclusion, with `⊔ = ∪` and
`⊓ = ∩`. -/
instance instDistribLatticeFinLowerSet (P : Type u) [PartialOrder P] [DecidableEq P] :
    DistribLattice (FinLowerSet P) where
  le I J := I.carrier ⊆ J.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ hIJ hJK := Subset.trans hIJ hJK
  le_antisymm _ _ hIJ hJI := by exact FinLowerSet.ext_carrier (Subset.antisymm hIJ hJI)
  sup I J :=
    { carrier := I.carrier ∪ J.carrier
      isLower' := fun _ _ hx hyx =>
        (mem_union.mp hx).elim
          (fun hI => mem_union_left _ (I.isLower' hI hyx))
          (fun hJ => mem_union_right _ (J.isLower' hJ hyx)) }
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf I J :=
    { carrier := I.carrier ∩ J.carrier
      isLower' := fun _ _ hx hyx =>
        mem_inter.mpr ⟨I.isLower' (mem_inter.mp hx).left hyx,
          J.isLower' (mem_inter.mp hx).right hyx⟩ }
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter
  le_sup_inf I J K x hx := by
    have hxIJ : x ∈ I.carrier ∪ J.carrier := (mem_inter.mp hx).left
    have hxIK : x ∈ I.carrier ∪ K.carrier := (mem_inter.mp hx).right
    exact (mem_union.mp hxIJ).elim
      (fun hI => mem_union_left _ hI)
      (fun hJ => (mem_union.mp hxIK).elim
        (fun hI => mem_union_left _ hI)
        (fun hK => mem_union_right _ (mem_inter.mpr ⟨hJ, hK⟩)))

/-- Bounded order on `FinLowerSet P` with `⊥ = ∅` and `⊤ = univ`. -/
instance instBoundedOrderFinLowerSet (P : Type u) [PartialOrder P] [Fintype P] [DecidableEq P] :
    BoundedOrder (FinLowerSet P) where
  top := { carrier := univ, isLower' := fun _ _ _ _ => mem_univ _ }
  le_top _ _ _ := mem_univ _
  bot := { carrier := ∅, isLower' := fun _ _ hx _ => False.elim (notMem_empty _ hx) }
  bot_le _ _ hx := False.elim (notMem_empty _ hx)

/-- Computable `Fintype` instance on `FinLowerSet P`. -/
instance instFintypeFinLowerSet (P : Type u) [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableLE P] : Fintype (FinLowerSet P) :=
  Fintype.ofEquiv {S : Finset P // ∀ x ∈ S, ∀ y : P, y ≤ x → y ∈ S}
    { toFun := fun S => ⟨S.val, fun _ _ hx hyx => S.property _ hx _ hyx⟩
      invFun := fun I => ⟨I.carrier, fun _ hx _ hyx => I.isLower' hx hyx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Computable decidability of `≤` on `FinLowerSet P`. -/
instance instDecidableLEFinLowerSet (P : Type u) [PartialOrder P] [DecidableEq P] :
    DecidableLE (FinLowerSet P) :=
  fun I J => inferInstanceAs (Decidable (I.carrier ⊆ J.carrier))

/-- Computable decidability of `<` on `FinLowerSet P`. -/
instance instDecidableLTFinLowerSet (P : Type u) [PartialOrder P] [DecidableEq P] :
    DecidableLT (FinLowerSet P) :=
  fun I J => inferInstanceAs (Decidable (I.carrier ⊆ J.carrier ∧ ¬ J.carrier ⊆ I.carrier))

private theorem isJoinIrred_le_sup_iff {L : Type u} {α : Type v} [DistribLattice L]
    [BoundedOrder L] {x : L} (hx : IsJoinIrred x) (S : Finset α) (f : α → L) :
    x ≤ S.sup f ↔ ∃ s ∈ S, x ≤ f s := by
  refine ⟨?_, fun ⟨s, hs, hxs⟩ => le_trans hxs (Finset.le_sup hs)⟩
  induction S using Finset.cons_induction with
  | empty =>
    intro hle
    have hbot : (∅ : Finset α).sup f = ⊥ := Finset.sup_empty
    exact False.elim (hx.left (le_bot_iff.mp (hbot ▸ hle)))
  | cons a T haT ih =>
    intro hle
    rw [Finset.sup_cons] at hle
    have hxeq : x = (x ⊓ f a) ⊔ (x ⊓ T.sup f) := by
      rw [← inf_sup_left, inf_eq_left.mpr hle]
    rcases hx.right _ _ hxeq with h1 | h2
    · exact ⟨a, mem_cons_self a T, inf_eq_left.mp h1.symm⟩
    · rcases ih (inf_eq_left.mp h2.symm) with ⟨s, hs, hxs⟩
      exact ⟨s, mem_cons_of_mem hs, hxs⟩

private theorem sup_joinIrred_le_eq {L : Type u} [DistribLattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] (a : L) :
    (univ.filter fun x : {x : L // IsJoinIrred x} => x.val ≤ a).sup Subtype.val = a := by
  apply le_antisymm
  · exact Finset.sup_le fun x hx => (mem_filter.mp hx).right
  · suffices h : ∀ (n : ℕ) (b : L), #(univ.filter fun y : L => y ≤ b) = n →
        b ≤ (univ.filter fun x : {x : L // IsJoinIrred x} => x.val ≤ b).sup Subtype.val from
      h _ a rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro b hcard
      by_cases hb0 : b = ⊥
      · rw [hb0]
        exact bot_le
      · by_cases hji : IsJoinIrred b
        · let jb : {x : L // IsJoinIrred x} := ⟨b, hji⟩
          have hmem : jb ∈ univ.filter (fun x : {x : L // IsJoinIrred x} => x.val ≤ b) :=
            mem_filter.mpr ⟨mem_univ jb, le_rfl⟩
          exact Finset.le_sup (f := Subtype.val) hmem
        · have hex : ∃ u v : L, b = u ⊔ v ∧ b ≠ u ∧ b ≠ v := by
            by_contra hno
            apply hji
            refine ⟨hb0, fun u v huv => ?_⟩
            by_contra hne
            exact hno ⟨u, v, huv, fun hu => hne (Or.inl hu), fun hv => hne (Or.inr hv)⟩
          rcases hex with ⟨u, v, rfl, hbu, hbv⟩
          have hlt_sub : ∀ w : L, w ≤ u ⊔ v → u ⊔ v ≠ w →
              #(univ.filter fun y : L => y ≤ w) < n := fun w hle hne => by
            rw [← hcard]
            refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨fun y hy => mem_filter.mpr ⟨mem_univ y, le_trans (mem_filter.mp hy).right hle⟩,
               fun heq => hne (le_antisymm ?_ hle)⟩)
            have hmem : u ⊔ v ∈ univ.filter (fun y : L => y ≤ w) :=
              heq.symm ▸ mem_filter.mpr ⟨mem_univ (u ⊔ v), le_rfl⟩
            exact (mem_filter.mp hmem).right
          have hu := le_trans (ih _ (hlt_sub u le_sup_left hbu) u rfl)
            (Finset.sup_mono fun x hx =>
              mem_filter.mpr ⟨mem_univ x, le_trans (mem_filter.mp hx).right
                (le_sup_left : u ≤ u ⊔ v)⟩)
          have hv := le_trans (ih _ (hlt_sub v le_sup_right hbv) v rfl)
            (Finset.sup_mono fun x hx =>
              mem_filter.mpr ⟨mem_univ x, le_trans (mem_filter.mp hx).right
                (le_sup_right : v ≤ u ⊔ v)⟩)
          exact sup_le hu hv

/-- Birkhoff's representation isomorphism `L ≃o FinLowerSet {x : L // IsJoinIrred x}`. -/
@[expose] def birkhoffEquiv (L : Type u) [DistribLattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] :
    L ≃o FinLowerSet {x : L // IsJoinIrred x} where
  toFun a :=
    { carrier := univ.filter fun x : {x : L // IsJoinIrred x} => x.val ≤ a
      isLower' := fun _ _ hx hyx =>
        mem_filter.mpr ⟨mem_univ _, le_trans hyx (mem_filter.mp hx).right⟩ }
  invFun I := I.carrier.sup Subtype.val
  left_inv a := by exact sup_joinIrred_le_eq a
  right_inv I := by
    refine FinLowerSet.ext_carrier (Subset.antisymm ?_ ?_)
    · intro x hx
      rcases (isJoinIrred_le_sup_iff x.property I.carrier Subtype.val).mp
          (mem_filter.mp hx).right with ⟨y, hy, hxy⟩
      exact I.isLower' hy hxy
    · exact fun x hx => mem_filter.mpr ⟨mem_univ x, Finset.le_sup (f := Subtype.val) hx⟩
  map_rel_iff' {a b} := by
    refine ⟨fun h => ?_,
      fun h x hx => mem_filter.mpr ⟨mem_univ x, le_trans (mem_filter.mp hx).right h⟩⟩
    rw [← sup_joinIrred_le_eq a, ← sup_joinIrred_le_eq b]
    exact Finset.sup_mono h

private theorem isJoinIrred_principalFinLowerSet {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] (p : P) :
    IsJoinIrred ({ carrier := univ.filter (· ≤ p)
                   isLower' := fun _ _ hx hyx =>
                     mem_filter.mpr ⟨mem_univ _, le_trans hyx (mem_filter.mp hx).right⟩ } :
      FinLowerSet P) := by
  refine ⟨fun h => ?_, fun A B hAB => ?_⟩
  · have hp : p ∈ (⊥ : FinLowerSet P).carrier :=
      h ▸ mem_filter.mpr ⟨mem_univ p, le_rfl⟩
    exact notMem_empty p hp
  · have hp : p ∈ A.carrier ∪ B.carrier := by
      have hp' : p ∈ (A ⊔ B).carrier :=
        hAB ▸ mem_filter.mpr ⟨mem_univ p, le_rfl⟩
      exact hp'
    rcases mem_union.mp hp with hpA | hpB
    · left
      refine FinLowerSet.ext_carrier (Subset.antisymm (fun x hx => ?_) ?_)
      · exact A.isLower' hpA (mem_filter.mp hx).right
      · exact hAB ▸ subset_union_left
    · right
      refine FinLowerSet.ext_carrier (Subset.antisymm (fun x hx => ?_) ?_)
      · exact B.isLower' hpB (mem_filter.mp hx).right
      · exact hAB ▸ subset_union_right

private theorem existsUnique_principal_of_isJoinIrred {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] {I : FinLowerSet P} (hI : IsJoinIrred I) :
    ∃! p : P, p ∈ univ ∧ univ.filter (· ≤ p) = I.carrier := by
  let prin : P → FinLowerSet P := fun p =>
    { carrier := univ.filter (· ≤ p)
      isLower' := fun _ _ hx hyx =>
        mem_filter.mpr ⟨mem_univ _, le_trans hyx (mem_filter.mp hx).right⟩ }
  have hsup : I ≤ I.carrier.sup prin := fun x hx => by
    have hx' : x ∈ (prin x).carrier := mem_filter.mpr ⟨mem_univ x, le_rfl⟩
    exact Finset.le_sup (f := prin) hx hx'
  rcases (isJoinIrred_le_sup_iff hI I.carrier prin).mp hsup with ⟨p, hpI, hIp⟩
  have hpeq : univ.filter (· ≤ p) = I.carrier :=
    Subset.antisymm (fun x hx => I.isLower' hpI (mem_filter.mp hx).right) hIp
  refine ⟨p, ⟨mem_univ p, hpeq⟩, fun q ⟨_, hq⟩ => le_antisymm ?_ ?_⟩
  · have hqp : q ∈ univ.filter (· ≤ p) :=
      hpeq.symm ▸ (hq ▸ mem_filter.mpr ⟨mem_univ q, le_rfl⟩)
    exact (mem_filter.mp hqp).right
  · have hpq : p ∈ univ.filter (· ≤ q) := hq.symm ▸ hpI
    exact (mem_filter.mp hpq).right

/-- Poset reconstruction `P ≃o {I : FinLowerSet P // IsJoinIrred I}`. -/
@[expose] def joinIrredFinLowerSetIso (P : Type u) [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableLE P] :
    P ≃o {I : FinLowerSet P // IsJoinIrred I} where
  toFun p :=
    ⟨{ carrier := univ.filter (· ≤ p)
       isLower' := fun _ _ hx hyx =>
         mem_filter.mpr ⟨mem_univ _, le_trans hyx (mem_filter.mp hx).right⟩ },
     by exact isJoinIrred_principalFinLowerSet p⟩
  invFun I := Finset.choose (fun p : P => univ.filter (· ≤ p) = I.val.carrier) univ
    (by exact existsUnique_principal_of_isJoinIrred I.property)
  left_inv p := by
    have hspec := Finset.choose_spec (fun q : P => univ.filter (· ≤ q) = univ.filter (· ≤ p)) univ
      (existsUnique_principal_of_isJoinIrred (isJoinIrred_principalFinLowerSet p))
    exact (existsUnique_principal_of_isJoinIrred (isJoinIrred_principalFinLowerSet p)).unique
      hspec ⟨mem_univ p, rfl⟩
  right_inv I := by
    refine Subtype.ext (FinLowerSet.ext_carrier ?_)
    exact (Finset.choose_spec (fun p : P => univ.filter (· ≤ p) = I.val.carrier) univ
      (existsUnique_principal_of_isJoinIrred I.property)).right
  map_rel_iff' {p q} :=
    ⟨fun h => (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ p, le_rfl⟩))).right,
     fun h x hx => mem_filter.mpr ⟨mem_univ x, le_trans (mem_filter.mp hx).right h⟩⟩

private def orderIsoJoinIrredOfOrderIso {L₁ : Type u} {L₂ : Type v} [Lattice L₁] [Lattice L₂]
    [BoundedOrder L₁] [BoundedOrder L₂] (e : L₁ ≃o L₂) :
    {x : L₁ // IsJoinIrred x} ≃o {y : L₂ // IsJoinIrred y} where
  toFun x := ⟨e x.val, by
    refine ⟨fun h => x.property.left (e.injective (h.trans e.map_bot.symm)), fun a b hab => ?_⟩
    have hx : x.val = e.symm a ⊔ e.symm b := by
      apply e.injective
      rw [hab, map_sup, e.apply_symm_apply, e.apply_symm_apply]
    rcases x.property.right _ _ hx with h1 | h2
    · exact Or.inl (by rw [h1, e.apply_symm_apply])
    · exact Or.inr (by rw [h2, e.apply_symm_apply])⟩
  invFun y := ⟨e.symm y.val, by
    refine ⟨fun h => y.property.left (e.symm.injective (h.trans e.symm.map_bot.symm)),
      fun a b hab => ?_⟩
    have hy : y.val = e a ⊔ e b := by
      apply e.symm.injective
      rw [hab, map_sup, e.symm_apply_apply, e.symm_apply_apply]
    rcases y.property.right _ _ hy with h1 | h2
    · exact Or.inl (by rw [h1, e.symm_apply_apply])
    · exact Or.inr (by rw [h2, e.symm_apply_apply])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_rel_iff'

/-- Two finite posets are order-isomorphic iff their lower-set distributive lattices are. -/
theorem nonempty_orderIso_iff_finLowerSet (P : Type u) (Q : Type v) [PartialOrder P]
    [PartialOrder Q] [Finite P] [Finite Q] [DecidableEq P] [DecidableEq Q] :
    Nonempty (P ≃o Q) ↔ Nonempty (FinLowerSet P ≃o FinLowerSet Q) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have : Fintype Q := Fintype.ofFinite Q
  refine ⟨fun ⟨e⟩ => ⟨?_⟩, fun ⟨E⟩ =>
    ⟨(joinIrredFinLowerSetIso P).trans
      ((orderIsoJoinIrredOfOrderIso E).trans (joinIrredFinLowerSetIso Q).symm)⟩⟩
  refine
    { toFun := fun I =>
        { carrier := I.carrier.map e.toEquiv.toEmbedding
          isLower' := fun _ y hx hyx => by
            rcases mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
            refine mem_map.mpr ⟨e.symm y, I.isLower' hx₀ ?_, e.apply_symm_apply y⟩
            have hyx' : y ≤ e x₀ := hyx
            exact e.le_iff_le.mp (by simpa only [e.apply_symm_apply] using hyx') }
      invFun := fun J =>
        { carrier := J.carrier.map e.symm.toEquiv.toEmbedding
          isLower' := fun _ y hx hyx => by
            rcases mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
            refine mem_map.mpr ⟨e y, J.isLower' hx₀ ?_, e.symm_apply_apply y⟩
            have hyx' : y ≤ e.symm x₀ := hyx
            exact e.symm.le_iff_le.mp (by simpa only [e.symm_apply_apply] using hyx') }
      left_inv := fun I => FinLowerSet.ext_carrier <| by
        ext x
        simp only [mem_map, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
        exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ => by
          have hzx : z = x := by rw [← hx, ← hy, e.symm_apply_apply]
          exact hzx ▸ hz,
          fun hx => ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
      right_inv := fun J => FinLowerSet.ext_carrier <| by
        ext y
        simp only [mem_map, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
        exact ⟨fun ⟨x, ⟨z, hz, hx⟩, hy⟩ => by
          have hzy : z = y := by rw [← hy, ← hx, e.apply_symm_apply]
          exact hzy ▸ hz,
          fun hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
      map_rel_iff' := fun {I J} => by
        change I.carrier.map e.toEquiv.toEmbedding ⊆ J.carrier.map e.toEquiv.toEmbedding ↔
          I.carrier ⊆ J.carrier
        exact ⟨fun h x hx => mem_map.mp (h (mem_map_of_mem _ hx)) |>.elim fun y ⟨hy, heq⟩ =>
          e.injective heq ▸ hy, Finset.map_subset_map.mpr⟩ }

private theorem exists_maximal_mem {P : Type u} [PartialOrder P] {S : Finset P}
    (hS : S.Nonempty) : ∃ m ∈ S, ∀ y ∈ S, m ≤ y → m = y := by
  induction S using Finset.cons_induction with
  | empty => exact False.elim (not_nonempty_empty hS)
  | cons a T haT ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨a, mem_cons_self a ∅, fun y hy _ => mem_singleton.mp hy ▸ rfl⟩
    · rcases ih hT with ⟨m, hmT, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, mem_cons_self a T, fun y hy hay => ?_⟩
        rcases mem_cons.mp hy with rfl | hyT
        · rfl
        · have hmy : m = y := hmax y hyT (le_trans hma hay)
          exact le_antisymm hay (hmy ▸ hma)
      · refine ⟨m, mem_cons_of_mem hmT, fun y hy hmy => ?_⟩
        rcases mem_cons.mp hy with rfl | hyT
        · exact False.elim (hma hmy)
        · exact hmax y hyT hmy

/-- Explicit bijection between lower sets and antichains of a finite poset `P`. -/
@[expose] def finLowerSetEquivAntichain (P : Type u) [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableLE P] :
    FinLowerSet P ≃ {A : Finset P // ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y} where
  toFun I :=
    ⟨I.carrier.filter fun x => ∀ y ∈ I.carrier, x ≤ y → x = y,
     fun x hx y hy hxy => (mem_filter.mp hx).right y (mem_filter.mp hy).left hxy⟩
  invFun A :=
    { carrier := univ.filter fun z : P => ∃ x ∈ A.val, z ≤ x
      isLower' := fun _ z hx hzx => by
        rcases (mem_filter.mp hx).right with ⟨w, hw, hxw⟩
        exact mem_filter.mpr ⟨mem_univ z, w, hw, le_trans hzx hxw⟩ }
  left_inv I := by
    refine FinLowerSet.ext_carrier (Subset.antisymm ?_ ?_)
    · intro z hz
      rcases (mem_filter.mp hz).right with ⟨x, hx, hzx⟩
      exact I.isLower' (mem_filter.mp hx).left hzx
    · intro z hz
      have hne : (I.carrier.filter fun x => z ≤ x).Nonempty :=
        ⟨z, mem_filter.mpr ⟨hz, le_rfl⟩⟩
      rcases exists_maximal_mem hne with ⟨m, hm, hmax⟩
      have hmI : m ∈ I.carrier := (mem_filter.mp hm).left
      have hzm : z ≤ m := (mem_filter.mp hm).right
      refine mem_filter.mpr ⟨mem_univ z, m, mem_filter.mpr ⟨hmI, fun y hyI hmy => ?_⟩, hzm⟩
      exact hmax y (mem_filter.mpr ⟨hyI, le_trans hzm hmy⟩) hmy
  right_inv A := Subtype.ext <| Subset.antisymm
    (fun z hz => by
      rcases (mem_filter.mp (mem_filter.mp hz).left).right with ⟨x, hxA, hzx⟩
      have hx_mem : x ∈ univ.filter (fun w : P => ∃ u ∈ A.val, w ≤ u) :=
        mem_filter.mpr ⟨mem_univ x, x, hxA, le_rfl⟩
      exact (mem_filter.mp hz).right x hx_mem hzx ▸ hxA)
    (fun x hxA => by
      have hx_mem : x ∈ univ.filter (fun w : P => ∃ u ∈ A.val, w ≤ u) :=
        mem_filter.mpr ⟨mem_univ x, x, hxA, le_rfl⟩
      refine mem_filter.mpr ⟨hx_mem, fun y hy hxy => ?_⟩
      rcases (mem_filter.mp hy).right with ⟨w, hwA, hyw⟩
      have hxw : x = w := A.property x hxA w hwA (le_trans hxy hyw)
      exact le_antisymm hxy (hxw ▸ hyw))

private theorem le_sup_not_le_of_not_le {L : Type u} [DistribLattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableLE L]
    {p : {x : L // IsJoinIrred x}} {a : L} (hnpa : ¬ p.val ≤ a) :
    a ≤ (univ.filter fun q : {x : L // IsJoinIrred x} => ¬ p.val ≤ q.val).sup Subtype.val := by
  rw [← sup_joinIrred_le_eq a]
  refine Finset.sup_le fun q hq => ?_
  have hqa : q.val ≤ a := (mem_filter.mp hq).right
  exact Finset.le_sup (f := Subtype.val)
    (mem_filter.mpr ⟨mem_univ q, fun hpq => hnpa (le_trans hpq hqa)⟩)

private theorem isMeetIrred_sup_not_le {L : Type u} [DistribLattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableLE L] (p : {x : L // IsJoinIrred x}) :
    IsMeetIrred ((univ.filter fun q : {x : L // IsJoinIrred x} => ¬ p.val ≤ q.val).sup
      Subtype.val) := by
  set m := (univ.filter fun q : {x : L // IsJoinIrred x} => ¬ p.val ≤ q.val).sup Subtype.val
  have hnp : ¬ p.val ≤ m := fun hpm => by
    rcases (isJoinIrred_le_sup_iff p.property _ Subtype.val).mp hpm with ⟨q, hq, hpq⟩
    exact (mem_filter.mp hq).right hpq
  refine ⟨fun hm => hnp (hm ▸ le_top), fun a b hab => ?_⟩
  by_contra hne
  have hpa : p.val ≤ a := by
    by_contra hnpa
    exact hne (Or.inl (le_antisymm (hab ▸ inf_le_left) (le_sup_not_le_of_not_le hnpa)))
  have hpb : p.val ≤ b := by
    by_contra hnpb
    exact hne (Or.inr (le_antisymm (hab ▸ inf_le_right) (le_sup_not_le_of_not_le hnpb)))
  exact hnp (hab ▸ le_inf hpa hpb)

private theorem sup_not_le_le_iff {L : Type u} [DistribLattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableLE L] (p r : {x : L // IsJoinIrred x}) :
    (univ.filter fun q : {x : L // IsJoinIrred x} => ¬ p.val ≤ q.val).sup Subtype.val ≤
      (univ.filter fun q : {x : L // IsJoinIrred x} => ¬ r.val ≤ q.val).sup Subtype.val ↔
      p.val ≤ r.val := by
  refine ⟨fun hle => ?_, fun hpr => Finset.sup_mono fun q hq =>
    mem_filter.mpr ⟨mem_univ q, fun hrq => (mem_filter.mp hq).right (le_trans hpr hrq)⟩⟩
  by_contra hnpr
  have hr_mem : r ∈ univ.filter (fun q : {x : L // IsJoinIrred x} => ¬ p.val ≤ q.val) :=
    mem_filter.mpr ⟨mem_univ r, hnpr⟩
  have hr_le := le_trans (Finset.le_sup (f := Subtype.val) hr_mem) hle
  rcases (isJoinIrred_le_sup_iff r.property _ Subtype.val).mp hr_le with ⟨q, hq, hrq⟩
  exact (mem_filter.mp hq).right hrq

private theorem existsUnique_joinIrred_of_isMeetIrred {L : Type u} [DistribLattice L]
    [BoundedOrder L] [Fintype L] [DecidableEq L] [DecidableLE L]
    {m : L} (hm : IsMeetIrred m) :
    ∃! p : {x : L // IsJoinIrred x}, p ∈ univ ∧
      (univ.filter fun q : {x : L // IsJoinIrred x} => ¬ p.val ≤ q.val).sup Subtype.val = m := by
  let dualMap : {x : L // IsJoinIrred x} → L := fun p =>
    (univ.filter fun q : {x : L // IsJoinIrred x} => ¬ p.val ≤ q.val).sup Subtype.val
  let S := univ.filter fun p : {x : L // IsJoinIrred x} => ¬ p.val ≤ m
  have hminf : S.inf dualMap = m := by
    apply le_antisymm
    · rw [← sup_joinIrred_le_eq (S.inf dualMap)]
      refine Finset.sup_le fun q hq => ?_
      have hqinf : q.val ≤ S.inf dualMap := (mem_filter.mp hq).right
      by_contra hqm
      have hqS : q ∈ S := mem_filter.mpr ⟨mem_univ q, hqm⟩
      have hqd : q.val ≤ dualMap q := le_trans hqinf (Finset.inf_le hqS)
      rcases (isJoinIrred_le_sup_iff q.property _ Subtype.val).mp hqd with ⟨w, hw, hqw⟩
      exact (mem_filter.mp hw).right hqw
    · exact Finset.le_inf fun p hp => le_sup_not_le_of_not_le (mem_filter.mp hp).right
  have hex : ∃ p ∈ S, dualMap p = m := by
    have hm_irred_dual : IsJoinIrred (OrderDual.toDual m) := hm
    have hle_dual : OrderDual.toDual m ≤ S.sup (fun p => OrderDual.toDual (dualMap p)) := by
      change S.inf dualMap ≤ m
      exact le_of_eq hminf
    rcases (isJoinIrred_le_sup_iff hm_irred_dual S
        (fun p => OrderDual.toDual (dualMap p))).mp hle_dual with ⟨p, hpS, hpm⟩
    have hpm' : dualMap p ≤ m := hpm
    refine ⟨p, hpS, le_antisymm hpm' ?_⟩
    rw [← hminf]
    exact Finset.inf_le (f := dualMap) hpS
  rcases hex with ⟨p, _, hp_eq⟩
  refine ⟨p, ⟨mem_univ p, hp_eq⟩, fun r ⟨_, hr_eq⟩ => Subtype.ext (le_antisymm ?_ ?_)⟩
  · exact (sup_not_le_le_iff r p).mp (le_of_eq (hr_eq.trans hp_eq.symm))
  · exact (sup_not_le_le_iff p r).mp (le_of_eq (hp_eq.trans hr_eq.symm))

/-- Explicit order isomorphism between join-irreducible and meet-irreducible elements of `L`. -/
@[expose] def joinIrredOrderIsoMeetIrred (L : Type u) [DistribLattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableLE L] :
    {x : L // IsJoinIrred x} ≃o {x : L // IsMeetIrred x} where
  toFun p :=
    ⟨(univ.filter fun q : {x : L // IsJoinIrred x} => ¬ p.val ≤ q.val).sup Subtype.val,
     by exact isMeetIrred_sup_not_le p⟩
  invFun m := Finset.choose
    (fun p : {x : L // IsJoinIrred x} =>
      (univ.filter fun q : {x : L // IsJoinIrred x} => ¬ p.val ≤ q.val).sup Subtype.val = m.val)
    univ (by exact existsUnique_joinIrred_of_isMeetIrred m.property)
  left_inv p := by
    have hspec := Finset.choose_spec
      (fun r : {x : L // IsJoinIrred x} =>
        (univ.filter fun q : {x : L // IsJoinIrred x} => ¬ r.val ≤ q.val).sup Subtype.val =
          (univ.filter fun q : {x : L // IsJoinIrred x} => ¬ p.val ≤ q.val).sup Subtype.val)
      univ (existsUnique_joinIrred_of_isMeetIrred (isMeetIrred_sup_not_le p))
    exact (existsUnique_joinIrred_of_isMeetIrred (isMeetIrred_sup_not_le p)).unique
      hspec ⟨mem_univ p, rfl⟩
  right_inv m := by
    refine Subtype.ext ?_
    exact (Finset.choose_spec
      (fun p : {x : L // IsJoinIrred x} =>
        (univ.filter fun q : {x : L // IsJoinIrred x} => ¬ p.val ≤ q.val).sup Subtype.val = m.val)
      univ (existsUnique_joinIrred_of_isMeetIrred m.property)).right
  map_rel_iff' {p r} := by exact sup_not_le_le_iff p r

/-- Equal cardinality of join-irreducible and meet-irreducible elements in a finite bounded
distributive lattice. -/
theorem card_joinIrred_eq_card_meetIrred (L : Type u) [DistribLattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] :
    #(univ.filter (IsJoinIrred (L := L))) = #(univ.filter (IsMeetIrred (L := L))) := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (joinIrredOrderIsoMeetIrred L).toEquiv

/-- Covering relation `x ⋖ y` in a poset. -/
@[expose] def IsPosetCover {P : Type u} [PartialOrder P] (x y : P) : Prop :=
  x < y ∧ ∀ z : P, x < z → z ≤ y → z = y

/-- Computable decidability of `IsPosetCover`. -/
instance instDecidableIsPosetCover {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] [DecidableLT P] (x y : P) : Decidable (IsPosetCover x y) :=
  inferInstanceAs (Decidable (x < y ∧ ∀ z : P, x < z → z ≤ y → z = y))

/-- A maximal chain of length `m` from `⊥` to `⊤` in a bounded poset. -/
@[expose] def IsMaxBotTopChain {L : Type u} [PartialOrder L] [BoundedOrder L] {m : ℕ}
    (c : Fin (m + 1) → L) : Prop :=
  c 0 = ⊥ ∧ c (Fin.last m) = ⊤ ∧ ∀ i : Fin m, IsPosetCover (c i.castSucc) (c i.succ)

private theorem exists_minimal_mem {P : Type u} [PartialOrder P] {S : Finset P}
    (hS : S.Nonempty) : ∃ m ∈ S, ∀ y ∈ S, y ≤ m → y = m := by
  rcases exists_maximal_mem (P := Pᵒᵈ) hS with ⟨m, hm, hmax⟩
  exact ⟨m, hm, fun y hy hym => (hmax y hy hym).symm⟩

private theorem card_carrier_succ_of_isPosetCover {P : Type u} [PartialOrder P] [DecidableEq P]
    {I J : FinLowerSet P} (hcov : IsPosetCover I J) :
    #J.carrier = #I.carrier + 1 := by
  have hsub : I.carrier ⊂ J.carrier :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨hcov.left.le, fun h => hcov.left.ne (FinLowerSet.ext_carrier h)⟩
  have hne : (J.carrier \ I.carrier).Nonempty := sdiff_nonempty.mpr hsub.not_subset
  rcases exists_minimal_mem hne with ⟨p, hp, hmin⟩
  have hpJ : p ∈ J.carrier := (mem_sdiff.mp hp).left
  have hpI : p ∉ I.carrier := (mem_sdiff.mp hp).right
  let K : FinLowerSet P :=
    { carrier := insert p I.carrier
      isLower' := fun x y hx hyx => by
        rcases mem_insert.mp hx with hxp | hxI
        · subst hxp
          by_cases hyI : y ∈ I.carrier
          · exact mem_insert_of_mem hyI
          · have hyJ : y ∈ J.carrier := J.isLower' hpJ hyx
            have hyp : y = x := hmin y (mem_sdiff.mpr ⟨hyJ, hyI⟩) hyx
            exact hyp ▸ mem_insert_self x I.carrier
        · exact mem_insert_of_mem (I.isLower' hxI hyx) }
  have hIK : I < K := lt_of_le_of_ne (fun _ hx => mem_insert_of_mem hx)
    (fun h => hpI (h ▸ mem_insert_self p I.carrier))
  have hKJ : K ≤ J := insert_subset hpJ hcov.left.le
  have hJK : K = J := hcov.right K hIK hKJ
  rw [← hJK, card_insert_of_notMem hpI]

private theorem eq_of_ssubset_of_subset_insert {α : Type u} [DecidableEq α]
    {A Z : Finset α} {p : α} (hAZ : A ⊂ Z) (hZp : Z ⊆ insert p A) :
    Z = insert p A := by
  rcases sdiff_nonempty.mpr hAZ.not_subset with ⟨z, hz⟩
  have hzZ : z ∈ Z := (mem_sdiff.mp hz).left
  have hzp : z = p := (mem_insert.mp (hZp hzZ)).resolve_right (mem_sdiff.mp hz).right
  exact Subset.antisymm hZp (insert_subset (hzp ▸ hzZ) hAZ.subset)

private theorem exists_finLowerSet_chain_len {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] :
    ∀ (k : ℕ), k ≤ Fintype.card P →
      ∃ c : Fin (k + 1) → FinLowerSet P,
        c 0 = ⊥ ∧ #(c (Fin.last k)).carrier = k ∧
        ∀ i : Fin k, IsPosetCover (c i.castSucc) (c i.succ)
  | 0, _ => ⟨fun _ => ⊥, rfl, card_empty, fun i => Fin.elim0 i⟩
  | k + 1, hk => by
    rcases exists_finLowerSet_chain_len k (Nat.le_of_succ_le hk) with ⟨c₀, hc0, hck, hcov⟩
    let Ik := c₀ (Fin.last k)
    have hlt : #Ik.carrier < #(univ : Finset P) := by
      rw [hck, card_univ]
      exact hk
    have hne : (univ \ Ik.carrier).Nonempty :=
      sdiff_nonempty.mpr fun hsub => Nat.lt_irrefl _ (lt_of_lt_of_le hlt (card_le_card hsub))
    rcases exists_minimal_mem hne with ⟨p, hp, hmin⟩
    have hp_not : p ∉ Ik.carrier := (mem_sdiff.mp hp).right
    let J : FinLowerSet P :=
      { carrier := insert p Ik.carrier
        isLower' := fun x y hx hyx => by
          rcases mem_insert.mp hx with hxp | hxI
          · subst hxp
            by_cases hyI : y ∈ Ik.carrier
            · exact mem_insert_of_mem hyI
            · have hyp : y = x := hmin y (mem_sdiff.mpr ⟨mem_univ y, hyI⟩) hyx
              exact hyp ▸ mem_insert_self x Ik.carrier
          · exact mem_insert_of_mem (Ik.isLower' hxI hyx) }
    have hIJ : IsPosetCover Ik J := by
      refine ⟨lt_of_le_of_ne (fun _ hx => mem_insert_of_mem hx)
        (fun h => hp_not (h ▸ mem_insert_self p Ik.carrier)), fun Z hIZ hZJ => ?_⟩
      have hsubZ : Ik.carrier ⊂ Z.carrier :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hIZ.le, fun h => hIZ.ne (FinLowerSet.ext_carrier h)⟩
      exact FinLowerSet.ext_carrier (eq_of_ssubset_of_subset_insert hsubZ hZJ)
    let c : Fin (k + 2) → FinLowerSet P := fun i =>
      if hi : i.val < k + 1 then c₀ ⟨i.val, hi⟩ else J
    refine ⟨c, ?_, ?_, ?_⟩
    · simp only [c, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
      exact hc0
    · simp only [c, Fin.val_last, lt_self_iff_false, ↓reduceDIte, J]
      rw [card_insert_of_notMem hp_not, hck]
    · intro i
      by_cases hik : i.val < k
      · have h1 : i.castSucc.val < k + 1 := Nat.lt_succ_of_lt hik
        have h2 : i.succ.val < k + 1 := by
          rw [Fin.val_succ]
          exact Nat.succ_lt_succ hik
        simp only [c, h1, h2, ↓reduceDIte]
        exact hcov ⟨i.val, hik⟩
      · have hieq : i.val = k := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hik)
        have h1 : i.castSucc.val < k + 1 := by
          rw [Fin.val_castSucc, hieq]
          exact Nat.lt_succ_self k
        have h2 : ¬ i.succ.val < k + 1 := by
          rw [Fin.val_succ, hieq]
          exact lt_irrefl (k + 1)
        simp only [c, h1, h2, ↓reduceDIte]
        have hfin : (⟨i.castSucc.val, h1⟩ : Fin (k + 1)) = Fin.last k := by
          ext
          simpa only [Fin.val_castSucc, Fin.val_last] using hieq
        rw [hfin]
        exact hIJ

private theorem isPosetCover_orderIso_iff {L₁ : Type u} {L₂ : Type v} [PartialOrder L₁]
    [PartialOrder L₂] (e : L₁ ≃o L₂) (x y : L₁) :
    IsPosetCover (e x) (e y) ↔ IsPosetCover x y := by
  refine ⟨fun ⟨hlt, hmax⟩ => ⟨e.lt_iff_lt.mp hlt, fun z hxz hzy => e.injective
      (hmax (e z) (e.lt_iff_lt.mpr hxz) (e.le_iff_le.mpr hzy))⟩,
    fun ⟨hlt, hmax⟩ => ⟨e.lt_iff_lt.mpr hlt, fun z hxz hzy => ?_⟩⟩
  have hxz' : x < e.symm z := e.lt_iff_lt.mp (by simpa only [e.apply_symm_apply] using hxz)
  have hzy' : e.symm z ≤ y := e.le_iff_le.mp (by simpa only [e.apply_symm_apply] using hzy)
  simpa only [e.apply_symm_apply] using congrArg e (hmax (e.symm z) hxz' hzy')

/-- Jordan–Dedekind chain theorem for finite bounded distributive lattices. -/
theorem jordan_dedekind_distribLattice (L : Type u) [DistribLattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] :
    (∃ c : Fin (#(univ.filter (IsJoinIrred (L := L))) + 1) → L, IsMaxBotTopChain c) ∧
    ∀ (m : ℕ) (c : Fin (m + 1) → L), IsMaxBotTopChain c →
      m = #(univ.filter (IsJoinIrred (L := L))) := by
  classical
  set P := {x : L // IsJoinIrred x}
  let e := birkhoffEquiv L
  have hcardP : Fintype.card P = #(univ.filter (IsJoinIrred (L := L))) :=
    Fintype.card_subtype _
  refine ⟨?_, fun m c ⟨hc0, hcm, hcov⟩ => ?_⟩
  · rcases exists_finLowerSet_chain_len (P := P) (Fintype.card P) le_rfl with
      ⟨cF, hcF0, hcFlast, hcFcov⟩
    have hcFtop : cF (Fin.last (Fintype.card P)) = ⊤ :=
      FinLowerSet.ext_carrier (eq_univ_of_card _ hcFlast)
    let c' : Fin (#(univ.filter (IsJoinIrred (L := L))) + 1) → L := fun i =>
      e.symm (cF (Fin.cast (congrArg (· + 1) hcardP.symm) i))
    refine ⟨c', ?_, ?_, fun i => ?_⟩
    · simp only [c', Fin.cast_zero, hcF0, OrderIso.map_bot]
    · have hlast : Fin.cast (congrArg (· + 1) hcardP.symm)
          (Fin.last #(univ.filter (IsJoinIrred (L := L)))) = Fin.last (Fintype.card P) := by
        ext
        simp only [Fin.val_cast, Fin.val_last, hcardP]
      simp only [c', hlast, hcFtop, OrderIso.map_top]
    · have hcs : Fin.cast (congrArg (· + 1) hcardP.symm) i.castSucc =
          (Fin.cast hcardP.symm i).castSucc := rfl
      have hs : Fin.cast (congrArg (· + 1) hcardP.symm) i.succ =
          (Fin.cast hcardP.symm i).succ := rfl
      simp only [c', hcs, hs]
      exact (isPosetCover_orderIso_iff e.symm _ _).mpr (hcFcov (Fin.cast hcardP.symm i))
  · let cF : Fin (m + 1) → FinLowerSet P := fun i => e (c i)
    have hstep : ∀ (k : ℕ) (hk : k < m + 1), #(cF ⟨k, hk⟩).carrier = k := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
        rw [h0]
        simp only [cF, hc0, OrderIso.map_bot]
        exact card_empty
      | succ k ih =>
        intro hk
        have hk_lt : k < m := Nat.lt_of_succ_lt_succ hk
        have hcovF : IsPosetCover (cF ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self m)⟩)
            (cF ⟨k + 1, hk⟩) :=
          (isPosetCover_orderIso_iff e _ _).mpr (hcov ⟨k, hk_lt⟩)
        rw [card_carrier_succ_of_isPosetCover hcovF, ih]
    have hm_eq := hstep m (Nat.lt_succ_self m)
    have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast] at hm_eq
    simp only [cF, hcm, OrderIso.map_top] at hm_eq
    have htop_card : #(⊤ : FinLowerSet P).carrier = Fintype.card P := card_univ
    rw [htop_card, hcardP] at hm_eq
    exact hm_eq.symm

/-! ### 2. Rota (1964) poset Möbius function, Weisner (1935), Crapo (1966), & `Π_n` -/

/-- One topological DP layer of the Rota Möbius table on interval `I = [x, y]`. -/
@[expose] def moebiusStep {P : Type u} [PartialOrder P] [DecidableEq P] [DecidableLE P]
    (I : Finset P) (T : Finset (P × ℤ)) : Finset (P × ℤ) :=
  let S := T.image Prod.fst
  let ready := I.filter fun z => z ∉ S ∧ ∀ w ∈ I, w ≤ z → w ≠ z → w ∈ S
  T ∪ ready.image fun z =>
    (z, - ∑ p ∈ T.filter (fun p => let (w, _) := p; w ≤ z), (let (_, v) := p; v))

/-- Iterated topological DP table for `finPosetMoebius x y` in `O(height · |I|²)` time. -/
@[expose] def moebiusLoop {P : Type u} [PartialOrder P] [DecidableEq P] [DecidableLE P]
    (I : Finset P) (y : P) : ℕ → Finset (P × ℤ) → ℤ
  | 0, T => ∑ p ∈ T.filter (fun p => let (w, _) := p; w = y), (let (_, v) := p; v)
  | fuel + 1, T =>
      if y ∈ T.image Prod.fst then
        ∑ p ∈ T.filter (fun p => let (w, _) := p; w = y), (let (_, v) := p; v)
      else
        moebiusLoop I y fuel (moebiusStep I T)

/-- Computable polynomial-time Rota poset Möbius function `μ(x, y) : ℤ` via topological DP. -/
@[expose] def finPosetMoebius {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableLE P] (x y : P) : ℤ :=
  if x ≤ y then
    let I := univ.filter fun w : P => x ≤ w ∧ w ≤ y
    moebiusLoop I y #I {(x, 1)}
  else 0

private def IsMoebiusTable {P : Type u} [PartialOrder P] [DecidableEq P] [DecidableLE P]
    (x : P) (I : Finset P) (T : Finset (P × ℤ)) : Prop :=
  (x, (1 : ℤ)) ∈ T ∧
  (∀ p ∈ T, p.fst ∈ I) ∧
  (∀ p ∈ T, ∀ q ∈ T, p.fst = q.fst → p = q) ∧
  (∀ z ∈ T.image Prod.fst, ∀ w ∈ I, w ≤ z → w ∈ T.image Prod.fst) ∧
  (∀ p ∈ T, p.snd =
    if x = p.fst then 1
    else - ∑ q ∈ T.filter (fun q => q.fst ≤ p.fst ∧ q.fst ≠ p.fst), q.snd)

private theorem moebiusTable_lookup {P : Type u} [PartialOrder P] [DecidableEq P] [DecidableLE P]
    {x : P} {I : Finset P} {T : Finset (P × ℤ)} (hT : IsMoebiusTable x I T)
    {z : P} {v : ℤ} (hmem : (z, v) ∈ T) :
    (∑ p ∈ T.filter (fun p => let (w, _) := p; w = z), (let (_, u) := p; u)) = v := by
  have hfilt : T.filter (fun p => let (w, _) := p; w = z) = {(z, v)} := by
    ext ⟨w, u⟩
    simp only [mem_filter, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, rfl⟩
      have heq := hT.right.right.left (w, u) hp (w, v) hmem rfl
      exact ⟨rfl, congrArg Prod.snd heq⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hmem, rfl⟩
  rw [hfilt, sum_singleton]

private theorem moebiusStep_preserves {P : Type u} [PartialOrder P] [DecidableEq P] [DecidableLE P]
    {x : P} {I : Finset P} {T : Finset (P × ℤ)} (hT : IsMoebiusTable x I T) :
    IsMoebiusTable x I (moebiusStep I T) := by
  set S := T.image Prod.fst
  set ready := I.filter fun z => z ∉ S ∧ ∀ w ∈ I, w ≤ z → w ≠ z → w ∈ S
  set f : P → P × ℤ := fun z =>
    (z, - ∑ p ∈ T.filter (fun p => let (w, _) := p; w ≤ z), (let (_, v) := p; v))
  have hdisj : ∀ z ∈ ready, z ∉ S := fun z hz => (mem_filter.mp hz).right.left
  have hT_sub : ∀ p ∈ T, p.fst ∈ S := fun p hp => mem_image.mpr ⟨p, hp, rfl⟩
  have hxS : x ∈ S := hT_sub (x, 1) hT.left
  change IsMoebiusTable x I (T ∪ ready.image f)
  refine ⟨mem_union_left _ hT.left, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hpT | hpR
    · exact hT.right.left p hpT
    · rcases mem_image.mp hpR with ⟨z, hz, rfl⟩
      exact (mem_filter.mp hz).left
  · intro p hp q hq heq
    rcases mem_union.mp hp with hpT | hpR <;> rcases mem_union.mp hq with hqT | hqR
    · exact hT.right.right.left p hpT q hqT heq
    · rcases mem_image.mp hqR with ⟨z, hz, rfl⟩
      exact False.elim (hdisj z hz ((show p.fst = z from heq) ▸ hT_sub p hpT))
    · rcases mem_image.mp hpR with ⟨z, hz, rfl⟩
      exact False.elim (hdisj z hz ((show q.fst = z from heq.symm) ▸ hT_sub q hqT))
    · rcases mem_image.mp hpR with ⟨z₁, _, rfl⟩
      rcases mem_image.mp hqR with ⟨z₂, _, rfl⟩
      have : z₁ = z₂ := heq
      rw [this]
  · intro z hz w hwI hwz
    rcases mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases mem_union.mp hp with hpT | hpR
    · have hwS : w ∈ S := hT.right.right.right.left p.fst (hT_sub p hpT) w hwI hwz
      rcases mem_image.mp hwS with ⟨q, hqT, rfl⟩
      exact mem_image.mpr ⟨q, mem_union_left _ hqT, rfl⟩
    · rcases mem_image.mp hpR with ⟨u, hu, rfl⟩
      by_cases hwu : w = u
      · exact hwu ▸ mem_image.mpr ⟨f u, mem_union_right _ (mem_image_of_mem f hu), rfl⟩
      · have hwS : w ∈ S := (mem_filter.mp hu).right.right w hwI hwz hwu
        rcases mem_image.mp hwS with ⟨q, hqT, rfl⟩
        exact mem_image.mpr ⟨q, mem_union_left _ hqT, rfl⟩
  · intro p hp
    rcases mem_union.mp hp with hpT | hpR
    · rw [hT.right.right.right.right p hpT]
      by_cases hxp : x = p.fst
      · simp only [hxp, ↓reduceIte]
      · simp only [hxp, ↓reduceIte]
        congr 1
        refine sum_congr ?_ fun _ _ => rfl
        ext q
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hqT, hqp⟩
          exact ⟨Or.inl hqT, hqp⟩
        · rintro ⟨hqT | hqR, hle, hne⟩
          · exact ⟨hqT, hle, hne⟩
          · rcases mem_image.mp hqR with ⟨z, hz, rfl⟩
            have hzS : z ∈ S :=
              hT.right.right.right.left p.fst (hT_sub p hpT) z (mem_filter.mp hz).left hle
            exact False.elim (hdisj z hz hzS)
    · rcases mem_image.mp hpR with ⟨z, hz, rfl⟩
      have hxz : x ≠ z := fun h => hdisj z hz (h ▸ hxS)
      simp only [f, hxz, ↓reduceIte]
      congr 1
      refine sum_congr ?_ fun _ _ => rfl
      ext q
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hqT, hle⟩
        exact ⟨Or.inl hqT, hle, fun heq => hdisj z hz (heq ▸ hT_sub q hqT)⟩
      · rintro ⟨hqT | hqR, hle, hne⟩
        · exact ⟨hqT, hle⟩
        · rcases mem_image.mp hqR with ⟨u, hu, rfl⟩
          have huS : u ∈ S := (mem_filter.mp hz).right.right u (mem_filter.mp hu).left hle hne
          exact False.elim (hdisj u hu huS)

private theorem moebiusStep_card_lt {P : Type u} [PartialOrder P] [DecidableEq P] [DecidableLE P]
    {y : P} {I : Finset P} {T : Finset (P × ℤ)} (hyI : y ∈ I) (hyS : y ∉ T.image Prod.fst) :
    #(I \ (moebiusStep I T).image Prod.fst) < #(I \ T.image Prod.fst) := by
  set S := T.image Prod.fst
  have hne : (I \ S).Nonempty := ⟨y, mem_sdiff.mpr ⟨hyI, hyS⟩⟩
  rcases exists_minimal_mem hne with ⟨m, hm, hmin⟩
  have hmI : m ∈ I := (mem_sdiff.mp hm).left
  have hmS : m ∉ S := (mem_sdiff.mp hm).right
  have hm_ready : m ∈ I.filter (fun z => z ∉ S ∧ ∀ w ∈ I, w ≤ z → w ≠ z → w ∈ S) := by
    refine mem_filter.mpr ⟨hmI, hmS, fun w hwI hwm hne' => ?_⟩
    by_contra hwS
    exact hne' (hmin w (mem_sdiff.mpr ⟨hwI, hwS⟩) hwm)
  have hsub : S ⊆ (moebiusStep I T).image Prod.fst :=
    image_subset_image subset_union_left
  have hm_in : m ∈ (moebiusStep I T).image Prod.fst :=
    mem_image.mpr ⟨(_, _), mem_union_right _ (mem_image_of_mem _ hm_ready), rfl⟩
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset_sdiff Subset.rfl hsub, ?_⟩)
  intro heq
  have hm_in_lhs : m ∈ I \ (moebiusStep I T).image Prod.fst := heq ▸ hm
  exact (mem_sdiff.mp hm_in_lhs).right hm_in

private theorem moebiusLoop_exists_table {P : Type u} [PartialOrder P] [DecidableEq P]
    [DecidableLE P] {x y : P} {I : Finset P} (hyI : y ∈ I) :
    ∀ (fuel : ℕ) (T : Finset (P × ℤ)),
      IsMoebiusTable x I T → #(I \ T.image Prod.fst) ≤ fuel →
      ∃ T' : Finset (P × ℤ), IsMoebiusTable x I T' ∧
        (y, moebiusLoop I y fuel T) ∈ T'
  | 0, T, hT, hcard => by
    have hempty : I \ T.image Prod.fst = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hyS : y ∈ T.image Prod.fst := by
      by_contra hnot
      have : y ∈ I \ T.image Prod.fst := mem_sdiff.mpr ⟨hyI, hnot⟩
      rw [hempty] at this
      exact notMem_empty y this
    rcases mem_image.mp hyS with ⟨⟨w, v⟩, hmem, rfl⟩
    refine ⟨T, hT, ?_⟩
    dsimp only [moebiusLoop]
    rwa [moebiusTable_lookup hT hmem]
  | fuel + 1, T, hT, hcard => by
    dsimp only [moebiusLoop]
    by_cases hyS : y ∈ T.image Prod.fst
    · simp only [hyS, ↓reduceIte]
      rcases mem_image.mp hyS with ⟨⟨w, v⟩, hmem, rfl⟩
      refine ⟨T, hT, ?_⟩
      rwa [moebiusTable_lookup hT hmem]
    · simp only [hyS, ↓reduceIte]
      have hlt := moebiusStep_card_lt hyI hyS
      exact moebiusLoop_exists_table hyI fuel (moebiusStep I T)
        (moebiusStep_preserves hT) (by omega)

private theorem moebiusTable_unique_val {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] {x : P} {I₁ I₂ : Finset P}
    {T₁ T₂ : Finset (P × ℤ)}
    (hI₁ : ∀ z ∈ I₁, ∀ w : P, x ≤ w → w ≤ z → w ∈ I₁)
    (hI₂ : ∀ z ∈ I₂, ∀ w : P, x ≤ w → w ≤ z → w ∈ I₂)
    (hI₁_ge : ∀ z ∈ I₁, x ≤ z) (hI₂_ge : ∀ z ∈ I₂, x ≤ z)
    (hT₁ : IsMoebiusTable x I₁ T₁) (hT₂ : IsMoebiusTable x I₂ T₂) :
    ∀ (k : ℕ) (z : P) (v₁ v₂ : ℤ),
      #(univ.filter fun w : P => x ≤ w ∧ w ≤ z) = k →
      (z, v₁) ∈ T₁ → (z, v₂) ∈ T₂ → v₁ = v₂ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro z v₁ v₂ hk h1 h2
    have hv1 := hT₁.right.right.right.right (z, v₁) h1
    have hv2 := hT₂.right.right.right.right (z, v₂) h2
    dsimp only at hv1 hv2
    rw [hv1, hv2]
    by_cases hxz : x = z
    · simp only [hxz, ↓reduceIte]
    · simp only [hxz, ↓reduceIte]
      congr 1
      have hsum_eq : ∀ (I : Finset P) (T : Finset (P × ℤ)),
          (∀ u ∈ I, ∀ w : P, x ≤ w → w ≤ u → w ∈ I) →
          (∀ u ∈ I, x ≤ u) →
          IsMoebiusTable x I T →
          ∀ (v : ℤ), (z, v) ∈ T →
          (∑ q ∈ T.filter (fun q => q.fst ≤ z ∧ q.fst ≠ z), q.snd) =
            ∑ w ∈ univ.filter (fun w : P => x ≤ w ∧ w ≤ z ∧ w ≠ z),
              ∑ q ∈ T.filter (fun q => let (u, _) := q; u = w), (let (_, val) := q; val) := by
        intro I T hI hIge hT v hv
        have hzI : z ∈ I := hT.right.left (z, v) hv
        have hzS : z ∈ T.image Prod.fst := mem_image.mpr ⟨(z, v), hv, rfl⟩
        have hbij : ∀ w ∈ univ.filter (fun w : P => x ≤ w ∧ w ≤ z ∧ w ≠ z),
            ∃ u, (w, u) ∈ T := fun w hw => by
          have hwp := (mem_filter.mp hw).right
          have hwI : w ∈ I := hI z hzI w hwp.left hwp.right.left
          have hwS : w ∈ T.image Prod.fst := hT.right.right.right.left z hzS w hwI hwp.right.left
          rcases mem_image.mp hwS with ⟨⟨w', u⟩, hq, rfl⟩
          exact ⟨u, hq⟩
        refine Finset.sum_nbij' (fun q => q.fst)
          (fun w => (w, ∑ q ∈ T.filter (fun q => let (u, _) := q; u = w), (let (_, val) := q; val)))
          ?_ ?_ ?_ ?_ ?_
        · intro q hq
          rcases mem_filter.mp hq with ⟨hqT, hle, hne⟩
          exact mem_filter.mpr ⟨mem_univ _, hIge q.fst (hT.right.left q hqT), hle, hne⟩
        · intro w hw
          rcases hbij w hw with ⟨u, hu⟩
          have hlu := moebiusTable_lookup hT hu
          rw [hlu]
          have hwp := (mem_filter.mp hw).right
          exact mem_filter.mpr ⟨hu, hwp.right.left, hwp.right.right⟩
        · intro q hq
          rcases mem_filter.mp hq with ⟨hqT, _⟩
          have hlu := moebiusTable_lookup hT hqT
          exact Prod.ext rfl hlu
        · intro w _
          rfl
        · intro q hq
          rcases mem_filter.mp hq with ⟨hqT, _⟩
          exact (moebiusTable_lookup hT hqT).symm
      rw [hsum_eq I₁ T₁ hI₁ hI₁_ge hT₁ v₁ h1, hsum_eq I₂ T₂ hI₂ hI₂_ge hT₂ v₂ h2]
      refine sum_congr rfl fun w hw => ?_
      have hwp := (mem_filter.mp hw).right
      have hwI₁ : w ∈ I₁ := hI₁ z (hT₁.right.left (z, v₁) h1) w hwp.left hwp.right.left
      have hwI₂ : w ∈ I₂ := hI₂ z (hT₂.right.left (z, v₂) h2) w hwp.left hwp.right.left
      have hwS₁ : w ∈ T₁.image Prod.fst :=
        hT₁.right.right.right.left z (mem_image.mpr ⟨(z, v₁), h1, rfl⟩) w hwI₁ hwp.right.left
      have hwS₂ : w ∈ T₂.image Prod.fst :=
        hT₂.right.right.right.left z (mem_image.mpr ⟨(z, v₂), h2, rfl⟩) w hwI₂ hwp.right.left
      rcases mem_image.mp hwS₁ with ⟨⟨w₁, u₁⟩, hu₁, hw1⟩
      rcases mem_image.mp hwS₂ with ⟨⟨w₂, u₂⟩, hu₂, hw2⟩
      dsimp only at hw1 hw2
      rw [hw1] at hu₁
      rw [hw2] at hu₂
      rw [moebiusTable_lookup hT₁ hu₁, moebiusTable_lookup hT₂ hu₂]
      have hlt : #(univ.filter fun t : P => x ≤ t ∧ t ≤ w) < k := by
        rw [← hk]
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun t ht => mem_filter.mpr ⟨mem_univ t, (mem_filter.mp ht).right.left,
            le_trans (mem_filter.mp ht).right.right hwp.right.left⟩,
           fun heq => hwp.right.right (le_antisymm hwp.right.left ?_)⟩)
        have hz_in : z ∈ univ.filter (fun t : P => x ≤ t ∧ t ≤ w) :=
          heq.symm ▸ mem_filter.mpr ⟨mem_univ z, hI₁_ge z (hT₁.right.left (z, v₁) h1), le_rfl⟩
        exact (mem_filter.mp hz_in).right.right
      exact ih _ hlt w u₁ u₂ rfl hu₁ hu₂

private theorem finPosetMoebius_exists_table {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] {x y : P} (hxy : x ≤ y) :
    let I := univ.filter fun w : P => x ≤ w ∧ w ≤ y
    ∃ T : Finset (P × ℤ), IsMoebiusTable x I T ∧ (y, finPosetMoebius x y) ∈ T := by
  intro I
  have hxI : x ∈ I := mem_filter.mpr ⟨mem_univ x, le_rfl, hxy⟩
  have hyI : y ∈ I := mem_filter.mpr ⟨mem_univ y, hxy, le_rfl⟩
  have hT0 : IsMoebiusTable x I {(x, 1)} := by
    refine ⟨mem_singleton_self _, ?_, ?_, ?_, ?_⟩
    · intro p hp; rw [mem_singleton.mp hp]; exact hxI
    · intro p hp q hq _; rw [mem_singleton.mp hp, mem_singleton.mp hq]
    · intro z hz w hwI hwz
      rcases mem_image.mp hz with ⟨p, hp, rfl⟩
      rw [mem_singleton.mp hp] at hwz
      have hwx : w = x := le_antisymm hwz (mem_filter.mp hwI).right.left
      exact hwx.symm ▸ mem_image.mpr ⟨(x, 1), mem_singleton_self _, rfl⟩
    · intro p hp; rw [mem_singleton.mp hp]; simp only [↓reduceIte]
  have hcard : #(I \ ({(x, (1 : ℤ))} : Finset (P × ℤ)).image Prod.fst) ≤ #I :=
    card_le_card sdiff_subset
  have hdef : finPosetMoebius x y = moebiusLoop I y #I {(x, 1)} := by
    unfold finPosetMoebius
    simp only [hxy, ↓reduceIte]
    rfl
  rw [hdef]
  exact moebiusLoop_exists_table hyI #I {(x, 1)} hT0 hcard

private theorem finPosetMoebius_apply {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] (x y : P) :
    finPosetMoebius x y =
      if x ≤ y then
        if x = y then 1
        else - ∑ z ∈ univ.filter (fun z : P => x ≤ z ∧ z ≤ y ∧ z ≠ y), finPosetMoebius x z
      else 0 := by
  by_cases hle : x ≤ y
  · simp only [hle, ↓reduceIte]
    set I := univ.filter fun w : P => x ≤ w ∧ w ≤ y
    rcases finPosetMoebius_exists_table hle with ⟨T, hT, hyT⟩
    have hval := hT.right.right.right.right (y, finPosetMoebius x y) hyT
    dsimp only at hval
    rw [hval]
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]
    · simp only [hxy, ↓reduceIte]
      congr 1
      have hI_down : ∀ z ∈ I, ∀ w : P, x ≤ w → w ≤ z → w ∈ I := fun z hz w hxw hwz =>
        mem_filter.mpr ⟨mem_univ w, hxw, le_trans hwz (mem_filter.mp hz).right.right⟩
      have hI_ge : ∀ z ∈ I, x ≤ z := fun z hz => (mem_filter.mp hz).right.left
      have hyS : y ∈ T.image Prod.fst := mem_image.mpr ⟨(y, finPosetMoebius x y), hyT, rfl⟩
      refine Finset.sum_nbij' (fun q => q.fst) (fun z => (z, finPosetMoebius x z))
        ?_ ?_ ?_ ?_ ?_
      · intro q hq
        rcases mem_filter.mp hq with ⟨hqT, hle', hne'⟩
        exact mem_filter.mpr ⟨mem_univ _, hI_ge q.fst (hT.right.left q hqT), hle', hne'⟩
      · intro z hz
        have hzp := (mem_filter.mp hz).right
        have hzI : z ∈ I := mem_filter.mpr ⟨mem_univ z, hzp.left, hzp.right.left⟩
        have hzS : z ∈ T.image Prod.fst :=
          hT.right.right.right.left y hyS z hzI hzp.right.left
        rcases mem_image.mp hzS with ⟨⟨z', v⟩, hqT, rfl⟩
        rcases finPosetMoebius_exists_table hzp.left with ⟨Tz, hTz, hzz⟩
        have heq : v = finPosetMoebius x z' :=
          moebiusTable_unique_val hI_down
            (fun u hu w hxw hwu =>
              mem_filter.mpr ⟨mem_univ w, hxw, le_trans hwu (mem_filter.mp hu).right.right⟩)
            hI_ge (fun u hu => (mem_filter.mp hu).right.left) hT hTz _ z' v _ rfl hqT hzz
        exact mem_filter.mpr ⟨heq ▸ hqT, hzp.right.left, hzp.right.right⟩
      · intro q hq
        rcases mem_filter.mp hq with ⟨hqT, _⟩
        have hxq : x ≤ q.fst := hI_ge q.fst (hT.right.left q hqT)
        rcases finPosetMoebius_exists_table hxq with ⟨Tq, hTq, hqq⟩
        have heq : q.snd = finPosetMoebius x q.fst :=
          moebiusTable_unique_val hI_down
            (fun u hu w hxw hwu =>
              mem_filter.mpr ⟨mem_univ w, hxw, le_trans hwu (mem_filter.mp hu).right.right⟩)
            hI_ge (fun u hu => (mem_filter.mp hu).right.left) hT hTq _ q.fst q.snd _ rfl hqT hqq
        exact Prod.ext rfl heq.symm
      · intro z _; rfl
      · intro q hq
        rcases mem_filter.mp hq with ⟨hqT, _⟩
        have hxq : x ≤ q.fst := hI_ge q.fst (hT.right.left q hqT)
        rcases finPosetMoebius_exists_table hxq with ⟨Tq, hTq, hqq⟩
        exact moebiusTable_unique_val hI_down
          (fun u hu w hxw hwu =>
            mem_filter.mpr ⟨mem_univ w, hxw, le_trans hwu (mem_filter.mp hu).right.right⟩)
          hI_ge (fun u hu => (mem_filter.mp hu).right.left) hT hTq _ q.fst q.snd _ rfl hqT hqq
  · unfold finPosetMoebius
    simp only [hle, ↓reduceIte]

private theorem filter_Icc_self {P : Type u} [PartialOrder P] [Fintype P] [DecidableLE P] (x : P) :
    univ.filter (fun z : P => x ≤ z ∧ z ≤ x) = {x} := by
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h => le_antisymm h.right h.left, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

private theorem sum_finPosetMoebius_left {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] {u v : P} (huv : u ≤ v) :
    ∑ z ∈ univ.filter (fun z : P => u ≤ z ∧ z ≤ v), finPosetMoebius u z =
      if u = v then 1 else 0 := by
  by_cases heq : u = v
  · subst heq
    rw [filter_Icc_self, sum_singleton, finPosetMoebius_apply]
    simp only [le_rfl, ↓reduceIte]
  · simp only [heq, ↓reduceIte]
    have hv_mem : v ∈ univ.filter (fun z : P => u ≤ z ∧ z ≤ v) :=
      mem_filter.mpr ⟨mem_univ v, huv, le_rfl⟩
    rw [← add_sum_erase _ _ hv_mem]
    have herase : (univ.filter (fun z : P => u ≤ z ∧ z ≤ v)).erase v =
        univ.filter (fun z : P => u ≤ z ∧ z ≤ v ∧ z ≠ v) := by
      ext z
      simp only [mem_erase, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hzv, huz, hzv'⟩ => ⟨huz, hzv', hzv⟩, fun ⟨huz, hzv', hzv⟩ => ⟨hzv, huz, hzv'⟩⟩
    rw [herase, finPosetMoebius_apply u v]
    simp only [huv, heq, ↓reduceIte, neg_add_cancel]

/-- Left and right interval-sum identities for `finPosetMoebius`. -/
theorem sum_finPosetMoebius_left_and_right {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] {x y : P} (hxy : x ≤ y) :
    (∑ z ∈ univ.filter (fun z : P => x ≤ z ∧ z ≤ y), finPosetMoebius x z =
      if x = y then 1 else 0) ∧
    (∑ z ∈ univ.filter (fun z : P => x ≤ z ∧ z ≤ y), finPosetMoebius z y =
      if x = y then 1 else 0) := by
  refine ⟨sum_finPosetMoebius_left hxy, ?_⟩
  suffices hright : ∀ (n : ℕ) (u v : P), u ≤ v →
      #(univ.filter fun w : P => u ≤ w ∧ w ≤ v) = n →
      ∑ z ∈ univ.filter (fun z : P => u ≤ z ∧ z ≤ v), finPosetMoebius z v =
        if u = v then 1 else 0 from hright _ x y hxy rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v huv hcard
    by_cases heq : u = v
    · subst heq
      rw [filter_Icc_self, sum_singleton, finPosetMoebius_apply]
      simp only [le_rfl, ↓reduceIte]
    · simp only [heq, ↓reduceIte]
      let I := univ.filter fun w : P => u ≤ w ∧ w ≤ v
      have huI : u ∈ I := mem_filter.mpr ⟨mem_univ u, le_rfl, huv⟩
      have hv_er : v ∈ I.erase u :=
        mem_erase.mpr ⟨Ne.symm heq, mem_filter.mpr ⟨mem_univ v, huv, le_rfl⟩⟩
      have hD1 : ∑ w ∈ I, finPosetMoebius u w *
            (∑ z ∈ univ.filter (fun z : P => w ≤ z ∧ z ≤ v), finPosetMoebius z v) =
          (∑ z ∈ I, finPosetMoebius z v) + finPosetMoebius u v := by
        rw [← add_sum_erase _ _ huI, finPosetMoebius_apply u u]
        simp only [le_rfl, ↓reduceIte, one_mul]
        rw [← add_sum_erase _ _ hv_er, filter_Icc_self, sum_singleton, finPosetMoebius_apply v v]
        simp only [le_rfl, ↓reduceIte, mul_one]
        have hrest : ∑ w ∈ (I.erase u).erase v, finPosetMoebius u w *
            (∑ z ∈ univ.filter (fun z : P => w ≤ z ∧ z ≤ v), finPosetMoebius z v) = 0 := by
          refine sum_eq_zero fun w hw => ?_
          have hw_not_v : w ≠ v := (mem_erase.mp hw).left
          have hw_not_u : w ≠ u := (mem_erase.mp (mem_erase.mp hw).right).left
          have hwI := (mem_filter.mp (mem_erase.mp (mem_erase.mp hw).right).right).right
          have hlt_card : #(univ.filter fun t : P => w ≤ t ∧ t ≤ v) < n := by
            rw [← hcard]
            refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨fun t ht => mem_filter.mpr ⟨mem_univ t, le_trans hwI.left
                (mem_filter.mp ht).right.left, (mem_filter.mp ht).right.right⟩,
               fun hset => hw_not_u (le_antisymm
                 (mem_filter.mp ((Finset.ext_iff.mp hset u).mpr huI)).right.left hwI.left)⟩)
          rw [ih _ hlt_card w v hwI.right rfl]
          simp only [hw_not_v, ↓reduceIte, mul_zero]
        rw [hrest, add_zero]
      have hD2 : ∑ w ∈ I, finPosetMoebius u w *
            (∑ z ∈ univ.filter (fun z : P => w ≤ z ∧ z ≤ v), finPosetMoebius z v) =
          finPosetMoebius u v := by
        have hrew (w : P) (hw : w ∈ I) :
            finPosetMoebius u w *
              (∑ z ∈ univ.filter (fun z : P => w ≤ z ∧ z ≤ v), finPosetMoebius z v) =
            ∑ z ∈ I, if w ≤ z then finPosetMoebius u w * finPosetMoebius z v else 0 := by
          rw [mul_sum, ← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext z
          simp only [I, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨hwz, hzv⟩ => ⟨⟨le_trans (mem_filter.mp hw).right.left hwz, hzv⟩, hwz⟩,
            fun ⟨⟨_, hzv⟩, hwz⟩ => ⟨hwz, hzv⟩⟩
        rw [sum_congr rfl hrew, sum_comm]
        have hrew2 (z : P) (hz : z ∈ I) :
            (∑ w ∈ I, if w ≤ z then finPosetMoebius u w * finPosetMoebius z v else 0) =
              (∑ w ∈ univ.filter (fun w : P => u ≤ w ∧ w ≤ z), finPosetMoebius u w) *
                finPosetMoebius z v := by
          rw [← sum_filter, sum_mul]
          refine sum_congr ?_ fun _ _ => rfl
          ext w
          simp only [I, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨⟨huw, _⟩, hwz⟩ => ⟨huw, hwz⟩,
            fun ⟨huw, hwz⟩ => ⟨⟨huw, le_trans hwz (mem_filter.mp hz).right.right⟩, hwz⟩⟩
        rw [sum_congr rfl hrew2, ← add_sum_erase _ _ huI, sum_finPosetMoebius_left le_rfl]
        simp only [↓reduceIte, one_mul]
        have hzero : ∑ z ∈ I.erase u,
            (∑ w ∈ univ.filter (fun w : P => u ≤ w ∧ w ≤ z), finPosetMoebius u w) *
              finPosetMoebius z v = 0 :=
          sum_eq_zero fun z hz => by
            rw [sum_finPosetMoebius_left (mem_filter.mp (mem_erase.mp hz).right).right.left]
            simp only [Ne.symm (mem_erase.mp hz).left, ↓reduceIte, zero_mul]
        rw [hzero, add_zero]
      have hsub := congrArg (· - finPosetMoebius u v) (hD1.symm.trans hD2)
      simpa only [add_sub_cancel_right, sub_self] using hsub

/-- Rota's left Möbius inversion formula over an arbitrary additive commutative group. -/
theorem moebius_inversion_left {P : Type u} {M : Type v} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] [AddCommGroup M] (f g : P → M) :
    (∀ y : P, g y = ∑ x ∈ univ.filter (fun x => x ≤ y), f x) ↔
    (∀ y : P, f y = ∑ x ∈ univ.filter (fun x => x ≤ y), finPosetMoebius x y • g x) := by
  have swap_sum : ∀ (F : P → P → M) (y : P),
      ∑ x ∈ univ.filter (fun x => x ≤ y), ∑ z ∈ univ.filter (fun z => z ≤ x), F x z =
        ∑ z ∈ univ.filter (fun z => z ≤ y),
          ∑ x ∈ univ.filter (fun x => z ≤ x ∧ x ≤ y), F x z := by
    intro F y
    rw [sum_sigma']
    let S1 : Finset (Σ x : P, P) := (univ.filter fun x => x ≤ y).sigma fun x =>
      univ.filter fun z => z ≤ x
    let S2 : Finset (Σ z : P, P) := (univ.filter fun z => z ≤ y).sigma fun z =>
      univ.filter fun x => z ≤ x ∧ x ≤ y
    have hbij : ∑ p ∈ S1, F p.fst p.snd = ∑ q ∈ S2, F q.snd q.fst := by
      refine sum_bij (fun p _ => ⟨p.snd, p.fst⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rcases mem_sigma.mp hp with ⟨hp1, hp2⟩
        have hxy := (mem_filter.mp hp1).right
        have hzx := (mem_filter.mp hp2).right
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_trans hzx hxy⟩,
          mem_filter.mpr ⟨mem_univ _, hzx, hxy⟩⟩
      · intro p₁ _ p₂ _ heq
        cases p₁; cases p₂; cases heq; rfl
      · intro q hq
        rcases mem_sigma.mp hq with ⟨_, hq2⟩
        have h2 := (mem_filter.mp hq2).right
        exact ⟨⟨q.snd, q.fst⟩, mem_sigma.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, h2.right⟩, mem_filter.mpr ⟨mem_univ _, h2.left⟩⟩, rfl⟩
      · intro _ _; rfl
    change ∑ p ∈ S1, F p.fst p.snd = _
    rw [hbij]
    dsimp only [S2]
    rw [sum_sigma]
  have collapse_delta : ∀ (h : P → M) (c : P → ℤ) (y : P),
      (∀ z : P, z ≤ y → c z = if z = y then 1 else 0) →
      ∑ z ∈ univ.filter (fun z => z ≤ y), c z • h z = h y := by
    intro h c y hc
    have hy : y ∈ univ.filter (fun z => z ≤ y) := mem_filter.mpr ⟨mem_univ y, le_rfl⟩
    rw [← add_sum_erase _ _ hy, hc y le_rfl]
    simp only [↓reduceIte, one_smul]
    have hzero : ∑ z ∈ (univ.filter fun z => z ≤ y).erase y, c z • h z = 0 := by
      refine sum_eq_zero fun z hz => ?_
      have hzy : z ≠ y := (mem_erase.mp hz).left
      rw [hc z (mem_filter.mp (mem_erase.mp hz).right).right]
      simp only [hzy, ↓reduceIte, zero_smul]
    rw [hzero, add_zero]
  refine ⟨fun hg y => ?_, fun hf y => ?_⟩
  · simp_rw [hg, smul_sum]
    rw [swap_sum (fun x z => finPosetMoebius x y • f z) y]
    simp_rw [← sum_smul]
    exact (collapse_delta f _ y fun z hle =>
      (sum_finPosetMoebius_left_and_right hle).right).symm
  · simp_rw [hf]
    rw [swap_sum (fun x z => finPosetMoebius z x • g z) y]
    simp_rw [← sum_smul]
    exact (collapse_delta g _ y fun z hle =>
      (sum_finPosetMoebius_left_and_right hle).left).symm

private theorem finPosetMoebius_eq_of_sum_left {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] (ν : P → P → ℤ)
    (hnotle : ∀ x y : P, ¬ x ≤ y → ν x y = 0)
    (hsum : ∀ {x y : P}, x ≤ y →
      ∑ z ∈ univ.filter (fun z : P => x ≤ z ∧ z ≤ y), ν x z = if x = y then 1 else 0)
    (x y : P) : ν x y = finPosetMoebius x y := by
  let d : P → ℤ := fun z => ν x z - finPosetMoebius x z
  have hd_zero : ∀ w : P, (0 : ℤ) = ∑ z ∈ univ.filter (fun z => z ≤ w), d z := by
    intro w
    have hsub : ∑ z ∈ univ.filter (fun z => z ≤ w), d z =
        ∑ z ∈ univ.filter (fun z => x ≤ z ∧ z ≤ w), d z := by
      symm
      refine sum_subset (fun z hz => mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).right.right⟩)
        fun z hzw hnot => ?_
      have hnxz : ¬ x ≤ z := fun hxz =>
        hnot (mem_filter.mpr ⟨mem_univ z, hxz, (mem_filter.mp hzw).right⟩)
      simp only [d, hnotle x z hnxz, finPosetMoebius_apply x z, hnxz, ↓reduceIte, sub_self]
    rw [hsub]
    by_cases hxw : x ≤ w
    · simp only [d, sum_sub_distrib, hsum hxw, (sum_finPosetMoebius_left_and_right hxw).left,
        sub_self]
    · symm
      refine sum_eq_zero fun z hz => ?_
      exact False.elim (hxw (le_trans (mem_filter.mp hz).right.left
        (mem_filter.mp hz).right.right))
  have hd := (moebius_inversion_left d (fun _ => 0)).mp hd_zero y
  simp only [smul_zero, sum_const_zero] at hd
  exact sub_eq_zero.mp hd

private theorem finPosetMoebius_orderDual_aux {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] (x y : P) :
    finPosetMoebius (OrderDual.toDual y) (OrderDual.toDual x) = finPosetMoebius x y := by
  symm
  refine finPosetMoebius_eq_of_sum_left (P := Pᵒᵈ)
    (fun u v => finPosetMoebius (OrderDual.ofDual v) (OrderDual.ofDual u))
    (fun u v hnot => by
      have hnot' : ¬ OrderDual.ofDual v ≤ OrderDual.ofDual u := hnot
      rw [finPosetMoebius_apply]
      simp only [hnot', ↓reduceIte])
    (fun {u v} huv => ?_)
    (OrderDual.toDual y) (OrderDual.toDual x)
  have hbij : ∑ z ∈ univ.filter (fun z : Pᵒᵈ => u ≤ z ∧ z ≤ v),
      finPosetMoebius (OrderDual.ofDual z) (OrderDual.ofDual u) =
      ∑ w ∈ univ.filter (fun w : P => OrderDual.ofDual v ≤ w ∧ w ≤ OrderDual.ofDual u),
        finPosetMoebius w (OrderDual.ofDual u) := by
    refine sum_bij (fun z _ => OrderDual.ofDual z) ?_ ?_ ?_ ?_
    · intro z hz
      have h := (mem_filter.mp hz).right
      exact mem_filter.mpr ⟨mem_univ _, h.right, h.left⟩
    · intro _ _ _ _ h; exact OrderDual.ofDual.injective h
    · intro w hw
      have h := (mem_filter.mp hw).right
      exact ⟨OrderDual.toDual w, mem_filter.mpr ⟨mem_univ _, h.right, h.left⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij, (sum_finPosetMoebius_left_and_right (x := OrderDual.ofDual v)
    (y := OrderDual.ofDual u) huv).right]
  by_cases heq : u = v
  · have heq' : OrderDual.ofDual v = OrderDual.ofDual u := congrArg OrderDual.ofDual heq.symm
    simp only [heq, heq', ↓reduceIte]
  · have hne' : OrderDual.ofDual v ≠ OrderDual.ofDual u :=
      fun h => heq (OrderDual.ofDual.injective h.symm)
    simp only [heq, hne', ↓reduceIte]

/-- Rota's right Möbius inversion formula over an arbitrary additive commutative group. -/
theorem moebius_inversion_right {P : Type u} {M : Type v} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] [AddCommGroup M] (f g : P → M) :
    (∀ x : P, g x = ∑ y ∈ univ.filter (fun y => x ≤ y), f y) ↔
    (∀ x : P, f x = ∑ y ∈ univ.filter (fun y => x ≤ y), finPosetMoebius x y • g y) := by
  let f' : Pᵒᵈ → M := fun x => f (OrderDual.ofDual x)
  let g' : Pᵒᵈ → M := fun x => g (OrderDual.ofDual x)
  have sum_ge_eq_dual : ∀ (φ : P → M) (x : P),
      ∑ y ∈ univ.filter (fun y => x ≤ y), φ y =
        ∑ z ∈ univ.filter (fun z : Pᵒᵈ => z ≤ OrderDual.toDual x), φ (OrderDual.ofDual z) :=
    fun φ x => sum_bij (fun z _ => OrderDual.toDual z)
      (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).right⟩)
      (fun _ _ _ _ heq => OrderDual.toDual.injective heq)
      (fun z hz => ⟨OrderDual.ofDual z,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).right⟩, rfl⟩)
      (fun _ _ => rfl)
  have h1 : (∀ x : P, g x = ∑ y ∈ univ.filter (fun y => x ≤ y), f y) ↔
      (∀ y : Pᵒᵈ, g' y = ∑ x ∈ univ.filter (fun x : Pᵒᵈ => x ≤ y), f' x) :=
    ⟨fun h y => (h (OrderDual.ofDual y)).trans (sum_ge_eq_dual f (OrderDual.ofDual y)),
     fun h x => (h (OrderDual.toDual x)).trans (sum_ge_eq_dual f x).symm⟩
  have h2 : (∀ x : P, f x = ∑ y ∈ univ.filter (fun y => x ≤ y), finPosetMoebius x y • g y) ↔
      (∀ y : Pᵒᵈ, f' y = ∑ x ∈ univ.filter (fun x : Pᵒᵈ => x ≤ y),
        finPosetMoebius x y • g' x) := by
    have hmu_congr : ∀ x : P,
        ∑ z ∈ univ.filter (fun z : Pᵒᵈ => z ≤ OrderDual.toDual x),
          finPosetMoebius x (OrderDual.ofDual z) • g (OrderDual.ofDual z) =
        ∑ z ∈ univ.filter (fun z : Pᵒᵈ => z ≤ OrderDual.toDual x),
          finPosetMoebius z (OrderDual.toDual x) • g' z := fun x =>
      sum_congr rfl fun z _ => by
        have hd := finPosetMoebius_orderDual_aux x (OrderDual.ofDual z)
        simpa only [OrderDual.toDual_ofDual] using congrArg (· • g (OrderDual.ofDual z)) hd.symm
    exact ⟨fun h y => (h (OrderDual.ofDual y)).trans
        ((sum_ge_eq_dual (fun w => finPosetMoebius (OrderDual.ofDual y) w • g w)
          (OrderDual.ofDual y)).trans (hmu_congr (OrderDual.ofDual y))),
      fun h x => (h (OrderDual.toDual x)).trans
        ((hmu_congr x).symm.trans
          (sum_ge_eq_dual (fun y => finPosetMoebius x y • g y) x).symm)⟩
  exact h1.trans ((moebius_inversion_left f' g').trans h2.symm)

/-- Order-dual symmetry of `finPosetMoebius`. -/
theorem finPosetMoebius_orderDual {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableLE P] (x y : P) :
    finPosetMoebius (OrderDual.toDual y) (OrderDual.toDual x) = finPosetMoebius x y :=
  finPosetMoebius_orderDual_aux x y

/-- Multiplicativity of `finPosetMoebius` on finite poset products `P × Q`. -/
theorem finPosetMoebius_prod {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] [DecidableLE P] [DecidableLE Q]
    (p₁ p₂ : P × Q) :
    finPosetMoebius p₁ p₂ = finPosetMoebius p₁.fst p₂.fst * finPosetMoebius p₁.snd p₂.snd := by
  symm
  refine finPosetMoebius_eq_of_sum_left
    (fun q₁ q₂ => finPosetMoebius q₁.fst q₂.fst * finPosetMoebius q₁.snd q₂.snd)
    (fun q₁ q₂ hnot => ?_) (fun {q₁ q₂} hle => ?_) p₁ p₂
  · by_cases h1 : q₁.fst ≤ q₂.fst
    · have h2 : ¬ q₁.snd ≤ q₂.snd := fun h2 => hnot ⟨h1, h2⟩
      rw [finPosetMoebius_apply q₁.snd q₂.snd]
      simp only [h2, ↓reduceIte, mul_zero]
    · rw [finPosetMoebius_apply q₁.fst q₂.fst]
      simp only [h1, ↓reduceIte, zero_mul]
  · have hprod : univ.filter (fun z : P × Q => q₁ ≤ z ∧ z ≤ q₂) =
        (univ.filter fun u : P => q₁.fst ≤ u ∧ u ≤ q₂.fst) ×ˢ
          (univ.filter fun v : Q => q₁.snd ≤ v ∧ v ≤ q₂.snd) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_product, Prod.le_def]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
        fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
    rw [hprod, sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul,
      (sum_finPosetMoebius_left_and_right hle.left).left,
      (sum_finPosetMoebius_left_and_right hle.right).left]
    by_cases h1 : q₁.fst = q₂.fst
    · by_cases h2 : q₁.snd = q₂.snd
      · have hp : q₁ = q₂ := Prod.ext h1 h2
        subst hp
        simp only [↓reduceIte, mul_one]
      · have hnp : q₁ ≠ q₂ := fun h => h2 (congrArg Prod.snd h)
        simp only [h1, h2, hnp, ↓reduceIte, mul_zero]
    · have hnp : q₁ ≠ q₂ := fun h => h1 (congrArg Prod.fst h)
      simp only [h1, hnp, ↓reduceIte, zero_mul]

/-- Möbius function of the Boolean subset lattice `Finset α`. -/
theorem finPosetMoebius_finset_subset {α : Type u} [Fintype α] [DecidableEq α]
    (S T : Finset α) :
    finPosetMoebius S T = if S ⊆ T then (-1 : ℤ) ^ #(T \ S) else 0 := by
  symm
  refine finPosetMoebius_eq_of_sum_left
    (fun A B => if A ⊆ B then (-1 : ℤ) ^ #(B \ A) else 0)
    (fun A B hnot => by simp only [hnot, ↓reduceIte])
    (fun {A B} hAB => ?_) S T
  have hbij : ∑ Z ∈ univ.filter (fun Z : Finset α => A ⊆ Z ∧ Z ⊆ B),
      (if A ⊆ Z then (-1 : ℤ) ^ #(Z \ A) else 0) =
      ∑ D ∈ (B \ A).powerset, (-1 : ℤ) ^ #D := by
    refine sum_bij (fun Z _ => Z \ A) ?_ ?_ ?_ ?_
    · intro Z hZ
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hZ).right.right Subset.rfl)
    · intro Z₁ hZ₁ Z₂ hZ₂ heq
      rw [← union_sdiff_of_subset (mem_filter.mp hZ₁).right.left,
        ← union_sdiff_of_subset (mem_filter.mp hZ₂).right.left, heq]
    · intro D hD
      have hDB : D ⊆ B \ A := mem_powerset.mp hD
      refine ⟨A ∪ D, mem_filter.mpr ⟨mem_univ _, subset_union_left,
        union_subset hAB (Subset.trans hDB sdiff_subset)⟩, ?_⟩
      ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨hx, hnxA⟩ => hx.resolve_left hnxA,
        fun hxD => ⟨Or.inr hxD, (mem_sdiff.mp (hDB hxD)).right⟩⟩
    · intro Z hZ
      simp only [(mem_filter.mp hZ).right.left, ↓reduceIte]
  rw [hbij, Finset.sum_powerset_neg_one_pow_card]
  by_cases heq : A = B
  · subst heq
    have hAA : A \ A = ∅ := sdiff_eq_empty_iff_subset.mpr Subset.rfl
    simp only [hAA, ↓reduceIte]
  · have hne : B \ A ≠ ∅ := fun h =>
      heq (Subset.antisymm hAB (sdiff_eq_empty_iff_subset.mp h))
    simp only [hne, heq, ↓reduceIte]

/-- Weisner's primal theorem for finite bounded lattices. -/
theorem weisner_sum_join_eq_zero {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] {a : L} (ha : ⊥ < a) (b : L) :
    ∑ x ∈ univ.filter (fun x : L => x ⊔ a = b), finPosetMoebius (⊥ : L) x = 0 := by
  let f : L → ℤ := fun c => ∑ x ∈ univ.filter (fun x : L => x ⊔ a = c), finPosetMoebius (⊥ : L) x
  have hsum : ∀ d : L, (0 : ℤ) = ∑ c ∈ univ.filter (fun c : L => c ≤ d), f c := by
    intro d
    symm
    simp only [f]
    rw [sum_sigma']
    let S1 : Finset (Σ c : L, L) := (univ.filter fun c : L => c ≤ d).sigma fun c =>
      univ.filter fun x : L => x ⊔ a = c
    have hbij : ∑ p ∈ S1, finPosetMoebius (⊥ : L) p.snd =
        ∑ x ∈ univ.filter (fun x : L => x ⊔ a ≤ d), finPosetMoebius (⊥ : L) x := by
      refine sum_bij (fun p _ => p.snd) ?_ ?_ ?_ ?_
      · intro p hp
        rcases mem_sigma.mp hp with ⟨hp1, hp2⟩
        have hcd := (mem_filter.mp hp1).right
        have hxc := (mem_filter.mp hp2).right
        exact mem_filter.mpr ⟨mem_univ _, hxc ▸ hcd⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases mem_sigma.mp hp₁ with ⟨_, hp₁2⟩
        rcases mem_sigma.mp hp₂ with ⟨_, hp₂2⟩
        have hc1 := (mem_filter.mp hp₁2).right
        have hc2 := (mem_filter.mp hp₂2).right
        cases p₁; cases p₂
        dsimp only at heq hc1 hc2
        subst heq
        cases hc1.symm.trans hc2
        rfl
      · intro x hx
        have hxd := (mem_filter.mp hx).right
        exact ⟨⟨x ⊔ a, x⟩, mem_sigma.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hxd⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, rfl⟩
      · intro _ _; rfl
    change ∑ p ∈ S1, finPosetMoebius (⊥ : L) p.snd = 0
    rw [hbij]
    by_cases had : a ≤ d
    · have hfilt : univ.filter (fun x : L => x ⊔ a ≤ d) =
          univ.filter (fun x : L => (⊥ : L) ≤ x ∧ x ≤ d) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, bot_le, sup_le_iff]
        exact ⟨fun h => h.left, fun h => ⟨h, had⟩⟩
      rw [hfilt, (sum_finPosetMoebius_left_and_right (bot_le : (⊥ : L) ≤ d)).left]
      have hne0 : (⊥ : L) ≠ d := ne_of_lt (lt_of_lt_of_le ha had)
      simp only [hne0, ↓reduceIte]
    · refine sum_eq_zero fun x hx => ?_
      exact False.elim (had (le_trans le_sup_right (mem_filter.mp hx).right))
  have hf := (moebius_inversion_left f (fun _ => 0)).mp hsum b
  simpa only [f, smul_zero, sum_const_zero] using hf

/-- Weisner's dual theorem for finite bounded lattices. -/
theorem weisner_sum_meet_eq_zero {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] {a : L} (ha : a < ⊤) (b : L) :
    ∑ x ∈ univ.filter (fun x : L => x ⊓ a = b), finPosetMoebius x (⊤ : L) = 0 := by
  have hdual := weisner_sum_join_eq_zero (L := Lᵒᵈ)
    (a := OrderDual.toDual a) ha (OrderDual.toDual b)
  rw [← hdual]
  refine sum_bij (fun x _ => OrderDual.toDual x) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, congrArg OrderDual.toDual (mem_filter.mp hx).right⟩
  · intro _ _ _ _ h; exact OrderDual.toDual.injective h
  · intro y hy
    exact ⟨OrderDual.ofDual y,
      mem_filter.mpr ⟨mem_univ _, congrArg OrderDual.ofDual (mem_filter.mp hy).right⟩, rfl⟩
  · intro x _
    exact (finPosetMoebius_orderDual x (⊤ : L)).symm

/-- Finite set of lattice complements of `a : L`. -/
@[expose] def latticeComplements {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] (a : L) : Finset L :=
  univ.filter fun x : L => x ⊓ a = ⊥ ∧ x ⊔ a = ⊤

private theorem crapo_meet_bot_sum {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] (a x : L) :
    ∑ y ∈ univ.filter (fun y : L => x ≤ y ∧ y ⊓ a = ⊥), finPosetMoebius y ⊤ =
      ∑ b ∈ univ.filter (fun b : L => b ≤ a ∧ x ⊔ b = ⊤), finPosetMoebius (⊥ : L) b := by
  let G : L → ℤ := fun c =>
    ∑ y ∈ univ.filter (fun y : L => x ≤ y ∧ y ⊓ a = c), finPosetMoebius y ⊤
  let H : L → ℤ := fun b => if b ≤ a ∧ x ⊔ b = ⊤ then 1 else 0
  have hGH (b : L) : H b = ∑ c ∈ univ.filter (fun c : L => b ≤ c), G c := by
    have hbij : ∑ c ∈ univ.filter (fun c : L => b ≤ c), G c =
        ∑ y ∈ univ.filter (fun y : L => x ≤ y ∧ b ≤ y ⊓ a), finPosetMoebius y (⊤ : L) := by
      simp only [G, sum_filter]
      have hpush :
          (∑ c : L, if b ≤ c then
              ∑ y : L, if x ≤ y ∧ y ⊓ a = c then finPosetMoebius y (⊤ : L) else 0
            else 0) =
          ∑ c : L, ∑ y : L, if b ≤ c then
              (if x ≤ y ∧ y ⊓ a = c then finPosetMoebius y (⊤ : L) else 0)
            else 0 :=
        sum_congr rfl fun c _ => by split_ifs <;> simp
      rw [hpush, sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single_of_mem (y ⊓ a) (mem_univ _) fun c _ hc => by simp [hc.symm]]
      split_ifs <;> simp_all
    rw [hbij]
    by_cases hba : b ≤ a
    · have hfilt : univ.filter (fun y : L => x ≤ y ∧ b ≤ y ⊓ a) =
          univ.filter (fun y : L => x ⊔ b ≤ y ∧ y ≤ (⊤ : L)) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, le_top, and_true, sup_le_iff, le_inf_iff]
        exact ⟨fun ⟨hxy, hby, _⟩ => ⟨hxy, hby⟩, fun ⟨hxy, hby⟩ => ⟨hxy, hby, hba⟩⟩
      rw [hfilt, (sum_finPosetMoebius_left_and_right (le_top : x ⊔ b ≤ ⊤)).right]
      simp only [H, hba, true_and]
    · simp only [H, hba, false_and, ↓reduceIte]
      exact (sum_eq_zero fun y hy =>
        False.elim (hba (le_inf_iff.mp (mem_filter.mp hy).right.right).right)).symm
  have hG0 := (moebius_inversion_right G H).mp hGH ⊥
  rw [filter_true_of_mem fun _ _ => bot_le] at hG0
  simp only [G, H, smul_eq_mul, mul_ite, mul_one, mul_zero] at hG0
  rw [hG0, ← sum_filter]

/-- Crapo's complementation theorem for finite bounded lattices. -/
theorem crapo_complementation {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] (a : L) :
    finPosetMoebius (⊥ : L) (⊤ : L) =
      ∑ x ∈ latticeComplements a,
        ∑ y ∈ (latticeComplements a).filter (fun y => x ≤ y),
          finPosetMoebius (⊥ : L) x * finPosetMoebius y (⊤ : L) := by
  have hrhs : ∑ x ∈ latticeComplements a,
        ∑ y ∈ (latticeComplements a).filter (fun y => x ≤ y),
          finPosetMoebius (⊥ : L) x * finPosetMoebius y (⊤ : L) =
      ∑ x ∈ univ.filter (fun x : L => x ⊔ a = ⊤),
        finPosetMoebius (⊥ : L) x *
          (∑ y ∈ univ.filter (fun y : L => x ≤ y ∧ y ⊓ a = ⊥), finPosetMoebius y (⊤ : L)) := by
    simp_rw [← mul_sum]
    rw [sum_subset (fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).right.right⟩)
      (fun x hx hnot => by
        have hxa : x ⊓ a ≠ ⊥ := fun h0 =>
          hnot (mem_filter.mpr ⟨mem_univ x, h0, (mem_filter.mp hx).right⟩)
        have hempty : (latticeComplements a).filter (fun y => x ≤ y) = ∅ := by
          ext y
          simp only [mem_filter, latticeComplements, mem_univ, true_and, notMem_empty, iff_false]
          exact fun ⟨⟨hya0, _⟩, hxy⟩ => hxa (le_bot_iff.mp (hya0 ▸ inf_le_inf_right a hxy))
        rw [hempty, sum_empty, mul_zero])]
    refine sum_congr rfl fun x hx => congrArg (finPosetMoebius (⊥ : L) x * ·) (sum_congr ?_
      fun _ _ => rfl)
    have hxa_top : x ⊔ a = ⊤ := (mem_filter.mp hx).right
    ext y
    simp only [mem_filter, latticeComplements, mem_univ, true_and]
    exact ⟨fun ⟨⟨hy0, _⟩, hxy⟩ => ⟨hxy, hy0⟩,
      fun ⟨hxy, hy0⟩ => ⟨⟨hy0, top_unique (hxa_top ▸ sup_le_sup_right hxy a)⟩, hxy⟩⟩
  rw [hrhs]
  simp_rw [crapo_meet_bot_sum a, mul_sum, sum_filter]
  have hpush :
      (∑ x : L, if x ⊔ a = ⊤ then
          ∑ b : L, if b ≤ a ∧ x ⊔ b = ⊤
            then finPosetMoebius (⊥ : L) x * finPosetMoebius (⊥ : L) b else 0
        else 0) =
      ∑ x : L, ∑ b : L, if x ⊔ a = ⊤ then
          (if b ≤ a ∧ x ⊔ b = ⊤
            then finPosetMoebius (⊥ : L) x * finPosetMoebius (⊥ : L) b else 0)
        else 0 :=
    sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hpush, sum_comm]
  have hswap (b : L) :
      (∑ x : L, if x ⊔ a = ⊤ then
          if b ≤ a ∧ x ⊔ b = ⊤ then finPosetMoebius (⊥ : L) x * finPosetMoebius (⊥ : L) b else 0
        else 0) =
      if b ≤ a then
        finPosetMoebius (⊥ : L) b *
          ∑ x ∈ univ.filter (fun x : L => x ⊔ b = ⊤), finPosetMoebius (⊥ : L) x
      else 0 := by
    by_cases hba : b ≤ a
    · simp only [hba, true_and, ↓reduceIte, mul_sum, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hxb : x ⊔ b = ⊤
      · have hxa : x ⊔ a = ⊤ := top_unique (hxb ▸ sup_le_sup_left hba x)
        simp [hxb, hxa, mul_comm]
      · simp [hxb]
    · simp [hba]
  simp_rw [hswap, ← sum_filter]
  have hbot : (⊥ : L) ∈ univ.filter (fun b : L => b ≤ a) := mem_filter.mpr ⟨mem_univ ⊥, bot_le⟩
  rw [← add_sum_erase _ _ hbot]
  have hat0 : finPosetMoebius (⊥ : L) (⊥ : L) *
      (∑ x ∈ univ.filter (fun x : L => x ⊔ ⊥ = ⊤), finPosetMoebius (⊥ : L) x) =
      finPosetMoebius (⊥ : L) (⊤ : L) := by
    have hset : univ.filter (fun x : L => x ⊔ ⊥ = ⊤) = {(⊤ : L)} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, sup_bot_eq, mem_singleton]
    rw [hset, sum_singleton, finPosetMoebius_apply (⊥ : L) (⊥ : L)]
    simp only [le_rfl, ↓reduceIte, one_mul]
  have hrest : ∑ b ∈ (univ.filter fun b : L => b ≤ a).erase ⊥,
      finPosetMoebius (⊥ : L) b *
        (∑ x ∈ univ.filter (fun x : L => x ⊔ b = ⊤), finPosetMoebius (⊥ : L) x) = 0 :=
    sum_eq_zero fun b hb => by
      rw [weisner_sum_join_eq_zero (lt_of_le_of_ne bot_le (Ne.symm (mem_erase.mp hb).left)) ⊤,
        mul_zero]
  rw [hat0, hrest, add_zero]

/-- Vanishing of `μ(⊥, ⊤)` on non-complemented finite bounded lattices. -/
theorem finPosetMoebius_eq_zero_of_not_complemented {L : Type u} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableLE L]
    (hnc : ¬ ∀ a : L, (latticeComplements a).Nonempty) :
    finPosetMoebius (⊥ : L) (⊤ : L) = 0 := by
  have hex : ∃ a : L, latticeComplements a = ∅ := by
    by_contra hno
    exact hnc fun a => Finset.ne_empty_iff_nonempty.mp fun he => hno ⟨a, he⟩
  rcases hex with ⟨a, ha⟩
  rw [crapo_complementation a, ha, sum_empty]

/-- Computable canonical partition lattice on `Fin n` represented via minimal-fiber
idempotent maps. -/
structure FinPartRGS (n : ℕ) where
  /-- Canonical minimal representative of each element's block. -/
  rep : Fin n → Fin n
  /-- Each representative is at most the element itself. -/
  rep_le : ∀ i : Fin n, rep i ≤ i
  /-- Representative selection is idempotent. -/
  rep_idem : ∀ i : Fin n, rep (rep i) = rep i

private theorem FinPartRGS.ext_rep {n : ℕ} {p q : FinPartRGS n} (h : p.rep = q.rep) : p = q := by
  cases p; cases q; cases h; rfl

/-- Computable decidable equality on `FinPartRGS n`. -/
instance instDecidableEqFinPartRGS (n : ℕ) : DecidableEq (FinPartRGS n) :=
  fun p q => decidable_of_iff (p.rep = q.rep)
    ⟨by intro h; exact FinPartRGS.ext_rep h, congrArg FinPartRGS.rep⟩

/-- Computable `Fintype` instance on `FinPartRGS n`. -/
instance instFintypeFinPartRGS (n : ℕ) : Fintype (FinPartRGS n) :=
  Fintype.ofEquiv {r : Fin n → Fin n // (∀ i, r i ≤ i) ∧ (∀ i, r (r i) = r i)}
    { toFun := fun r => ⟨r.val, r.property.left, r.property.right⟩
      invFun := fun p => ⟨p.rep, p.rep_le, p.rep_idem⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem equivClass_min_rep_idem {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (heqv : Equivalence R) (i : Fin n) :
    let minRep : Fin n → Fin n := fun k =>
      (univ.filter fun j : Fin n => R k j).min' ⟨k, mem_filter.mpr ⟨mem_univ k, heqv.refl k⟩⟩
    minRep (minRep i) = minRep i := by
  intro minRep
  have hri : R i (minRep i) := (mem_filter.mp (Finset.min'_mem
    (univ.filter fun j : Fin n => R i j)
    ⟨i, mem_filter.mpr ⟨mem_univ i, heqv.refl i⟩⟩)).right
  apply le_antisymm
  · exact Finset.min'_le _ (minRep i) (mem_filter.mpr ⟨mem_univ _, heqv.refl _⟩)
  · have hm : R (minRep i) (minRep (minRep i)) :=
      (mem_filter.mp (Finset.min'_mem (univ.filter fun j : Fin n => R (minRep i) j)
        ⟨minRep i, mem_filter.mpr ⟨mem_univ _, heqv.refl _⟩⟩)).right
    exact Finset.min'_le _ _ (mem_filter.mpr ⟨mem_univ _, heqv.trans hri hm⟩)

private theorem equivClass_min_rep_eq_iff {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (heqv : Equivalence R) (i j : Fin n) :
    (univ.filter fun k : Fin n => R i k).min' ⟨i, mem_filter.mpr ⟨mem_univ i, heqv.refl i⟩⟩ =
      (univ.filter fun k : Fin n => R j k).min' ⟨j, mem_filter.mpr ⟨mem_univ j, heqv.refl j⟩⟩ ↔
      R i j := by
  refine ⟨fun heq => ?_, fun hij => le_antisymm ?_ ?_⟩
  · have hi : R i ((univ.filter fun k : Fin n => R i k).min'
        ⟨i, mem_filter.mpr ⟨mem_univ i, heqv.refl i⟩⟩) :=
      (mem_filter.mp (Finset.min'_mem (univ.filter fun k : Fin n => R i k)
        ⟨i, mem_filter.mpr ⟨mem_univ i, heqv.refl i⟩⟩)).right
    have hj : R j ((univ.filter fun k : Fin n => R j k).min'
        ⟨j, mem_filter.mpr ⟨mem_univ j, heqv.refl j⟩⟩) :=
      (mem_filter.mp (Finset.min'_mem (univ.filter fun k : Fin n => R j k)
        ⟨j, mem_filter.mpr ⟨mem_univ j, heqv.refl j⟩⟩)).right
    exact heqv.trans hi (heqv.symm (heq ▸ hj))
  · have hj : R j ((univ.filter fun k : Fin n => R j k).min'
        ⟨j, mem_filter.mpr ⟨mem_univ j, heqv.refl j⟩⟩) :=
      (mem_filter.mp (Finset.min'_mem (univ.filter fun k : Fin n => R j k)
        ⟨j, mem_filter.mpr ⟨mem_univ j, heqv.refl j⟩⟩)).right
    exact Finset.min'_le _ _ (mem_filter.mpr ⟨mem_univ _, heqv.trans hij hj⟩)
  · have hi : R i ((univ.filter fun k : Fin n => R i k).min'
        ⟨i, mem_filter.mpr ⟨mem_univ i, heqv.refl i⟩⟩) :=
      (mem_filter.mp (Finset.min'_mem (univ.filter fun k : Fin n => R i k)
        ⟨i, mem_filter.mpr ⟨mem_univ i, heqv.refl i⟩⟩)).right
    exact Finset.min'_le _ _ (mem_filter.mpr ⟨mem_univ _, heqv.trans (heqv.symm hij) hi⟩)

/-- Computable refinement `Lattice` structure on `FinPartRGS n`. -/
instance instLatticeFinPartRGS (n : ℕ) : Lattice (FinPartRGS n) where
  le p q := ∀ i j : Fin n, p.rep i = p.rep j → q.rep i = q.rep j
  le_refl _ _ _ h := h
  le_trans _ _ _ hpq hqr i j h := hqr i j (hpq i j h)
  le_antisymm p q hpq hqp := by
    refine FinPartRGS.ext_rep (funext fun i => le_antisymm ?_ ?_)
    · have h1 : p.rep (q.rep i) = p.rep i := hqp (q.rep i) i (q.rep_idem i)
      exact h1 ▸ p.rep_le (q.rep i)
    · have h2 : q.rep (p.rep i) = q.rep i := hpq (p.rep i) i (p.rep_idem i)
      exact h2 ▸ q.rep_le (p.rep i)
  sup p q :=
    { rep := fun i =>
        (univ.filter fun j : Fin n => ∀ r : FinPartRGS n,
          (∀ a b, p.rep a = p.rep b → r.rep a = r.rep b) →
          (∀ a b, q.rep a = q.rep b → r.rep a = r.rep b) → r.rep i = r.rep j).min'
          ⟨i, mem_filter.mpr ⟨mem_univ i, fun _ _ _ => rfl⟩⟩
      rep_le := fun i => Finset.min'_le _ i (mem_filter.mpr ⟨mem_univ i, fun _ _ _ => rfl⟩)
      rep_idem := fun i => by
        exact equivClass_min_rep_idem
          (fun u v => ∀ r : FinPartRGS n,
            (∀ a b, p.rep a = p.rep b → r.rep a = r.rep b) →
            (∀ a b, q.rep a = q.rep b → r.rep a = r.rep b) → r.rep u = r.rep v)
          ⟨fun _ _ _ _ => rfl,
           fun h r hp hq => (h r hp hq).symm,
           fun h₁ h₂ r hp hq => (h₁ r hp hq).trans (h₂ r hp hq)⟩ i }
  le_sup_left p q i j hij := by
    dsimp only
    exact (equivClass_min_rep_eq_iff
      (fun u v => ∀ r : FinPartRGS n,
        (∀ a b, p.rep a = p.rep b → r.rep a = r.rep b) →
        (∀ a b, q.rep a = q.rep b → r.rep a = r.rep b) → r.rep u = r.rep v)
      ⟨fun _ _ _ _ => rfl,
       fun h r hp hq => (h r hp hq).symm,
       fun h₁ h₂ r hp hq => (h₁ r hp hq).trans (h₂ r hp hq)⟩ i j).mpr
      fun _ hp _ => hp i j hij
  le_sup_right p q i j hij := by
    dsimp only
    exact (equivClass_min_rep_eq_iff
      (fun u v => ∀ r : FinPartRGS n,
        (∀ a b, p.rep a = p.rep b → r.rep a = r.rep b) →
        (∀ a b, q.rep a = q.rep b → r.rep a = r.rep b) → r.rep u = r.rep v)
      ⟨fun _ _ _ _ => rfl,
       fun h r hp hq => (h r hp hq).symm,
       fun h₁ h₂ r hp hq => (h₁ r hp hq).trans (h₂ r hp hq)⟩ i j).mpr
      fun _ _ hq => hq i j hij
  sup_le p q r hpr hqr i j hij := by
    dsimp only at hij
    exact ((equivClass_min_rep_eq_iff
      (fun u v => ∀ s : FinPartRGS n,
        (∀ a b, p.rep a = p.rep b → s.rep a = s.rep b) →
        (∀ a b, q.rep a = q.rep b → s.rep a = s.rep b) → s.rep u = s.rep v)
      ⟨fun _ _ _ _ => rfl,
       fun h s hp hq => (h s hp hq).symm,
       fun h₁ h₂ s hp hq => (h₁ s hp hq).trans (h₂ s hp hq)⟩ i j).mp hij) r hpr hqr
  inf p q :=
    { rep := fun i =>
        (univ.filter fun j : Fin n => p.rep i = p.rep j ∧ q.rep i = q.rep j).min'
          ⟨i, mem_filter.mpr ⟨mem_univ i, rfl, rfl⟩⟩
      rep_le := fun i => Finset.min'_le _ i (mem_filter.mpr ⟨mem_univ i, rfl, rfl⟩)
      rep_idem := fun i => by
        exact equivClass_min_rep_idem
          (fun u v => p.rep u = p.rep v ∧ q.rep u = q.rep v)
          ⟨fun _ => ⟨rfl, rfl⟩,
           fun h => ⟨h.left.symm, h.right.symm⟩,
           fun h₁ h₂ => ⟨h₁.left.trans h₂.left, h₁.right.trans h₂.right⟩⟩ i }
  inf_le_left p q i j hij := by
    dsimp only at hij
    exact ((equivClass_min_rep_eq_iff
      (fun u v => p.rep u = p.rep v ∧ q.rep u = q.rep v)
      ⟨fun _ => ⟨rfl, rfl⟩,
       fun h => ⟨h.left.symm, h.right.symm⟩,
       fun h₁ h₂ => ⟨h₁.left.trans h₂.left, h₁.right.trans h₂.right⟩⟩ i j).mp hij).left
  inf_le_right p q i j hij := by
    dsimp only at hij
    exact ((equivClass_min_rep_eq_iff
      (fun u v => p.rep u = p.rep v ∧ q.rep u = q.rep v)
      ⟨fun _ => ⟨rfl, rfl⟩,
       fun h => ⟨h.left.symm, h.right.symm⟩,
       fun h₁ h₂ => ⟨h₁.left.trans h₂.left, h₁.right.trans h₂.right⟩⟩ i j).mp hij).right
  le_inf p q r hpq hpr i j hij := by
    dsimp only
    exact (equivClass_min_rep_eq_iff
      (fun u v => q.rep u = q.rep v ∧ r.rep u = r.rep v)
      ⟨fun _ => ⟨rfl, rfl⟩,
       fun h => ⟨h.left.symm, h.right.symm⟩,
       fun h₁ h₂ => ⟨h₁.left.trans h₂.left, h₁.right.trans h₂.right⟩⟩ i j).mpr
      ⟨hpq i j hij, hpr i j hij⟩

/-- Computable `BoundedOrder` structure on `FinPartRGS n`. -/
instance instBoundedOrderFinPartRGS (n : ℕ) : BoundedOrder (FinPartRGS n) where
  top :=
    { rep := fun i => ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      rep_le := fun i => Nat.zero_le i.val
      rep_idem := fun _ => rfl }
  le_top _ _ _ _ := rfl
  bot :=
    { rep := fun i => i
      rep_le := fun _ => le_rfl
      rep_idem := fun _ => rfl }
  bot_le p _ _ hij := congrArg p.rep hij

/-- Computable decidability of `≤` on `FinPartRGS n`. -/
instance instDecidableLEFinPartRGS (n : ℕ) : DecidableLE (FinPartRGS n) :=
  fun p q => inferInstanceAs (Decidable (∀ i j : Fin n, p.rep i = p.rep j → q.rep i = q.rep j))

/-- Computable decidability of `<` on `FinPartRGS n`. -/
instance instDecidableLTFinPartRGS (n : ℕ) : DecidableLT (FinPartRGS n) :=
  fun p q => inferInstanceAs (Decidable (p ≤ q ∧ ¬ q ≤ p))

private theorem finPosetMoebius_orderIso_eq {P : Type u} {Q : Type v} [PartialOrder P]
    [PartialOrder Q] [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    [DecidableLE P] [DecidableLE Q] (e : P ≃o Q) (x y : P) :
    finPosetMoebius (e x) (e y) = finPosetMoebius x y := by
  refine finPosetMoebius_eq_of_sum_left (fun u v => finPosetMoebius (e u) (e v))
    (fun u v hnot => by
      have hnot' : ¬ e u ≤ e v := fun h => hnot (e.le_iff_le.mp h)
      rw [finPosetMoebius_apply]
      simp only [hnot', ↓reduceIte])
    (fun {u v} huv => ?_) x y
  have hbij : ∑ z ∈ univ.filter (fun z : P => u ≤ z ∧ z ≤ v), finPosetMoebius (e u) (e z) =
      ∑ w ∈ univ.filter (fun w : Q => e u ≤ w ∧ w ≤ e v), finPosetMoebius (e u) w := by
    refine sum_bij (fun z _ => e z) ?_ ?_ ?_ ?_
    · intro z hz
      have h := (mem_filter.mp hz).right
      exact mem_filter.mpr ⟨mem_univ _, e.le_iff_le.mpr h.left, e.le_iff_le.mpr h.right⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro w hw
      have h := (mem_filter.mp hw).right
      refine ⟨e.symm w, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, e.apply_symm_apply w⟩
      · exact e.le_iff_le.mp (by simpa only [e.apply_symm_apply] using h.left)
      · exact e.le_iff_le.mp (by simpa only [e.apply_symm_apply] using h.right)
    · intro _ _; rfl
  rw [hbij, (sum_finPosetMoebius_left_and_right (e.le_iff_le.mpr huv)).left]
  by_cases heq : u = v
  · subst heq
    simp only [↓reduceIte]
  · have hne' : e u ≠ e v := fun h => heq (e.injective h)
    simp only [heq, hne', ↓reduceIte]

private theorem finPosetMoebius_subtype_Icc {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] {a b : P}
    (x y : {w : P // a ≤ w ∧ w ≤ b}) :
    finPosetMoebius x y = finPosetMoebius x.val y.val := by
  symm
  refine finPosetMoebius_eq_of_sum_left (fun u v => finPosetMoebius u.val v.val)
    (fun u v hnot => by
      have hnot' : ¬ u.val ≤ v.val := hnot
      rw [finPosetMoebius_apply]
      simp only [hnot', ↓reduceIte])
    (fun {u v} huv => ?_) x y
  have hbij : ∑ z ∈ univ.filter (fun z : {w : P // a ≤ w ∧ w ≤ b} => u ≤ z ∧ z ≤ v),
      finPosetMoebius u.val z.val =
      ∑ w ∈ univ.filter (fun w : P => u.val ≤ w ∧ w ≤ v.val), finPosetMoebius u.val w := by
    refine sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).right⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro w hw
      have h := (mem_filter.mp hw).right
      exact ⟨⟨w, le_trans u.property.left h.left, le_trans h.right v.property.right⟩,
        mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
    · intro _ _; rfl
  have huv' : u.val ≤ v.val := huv
  rw [hbij, (sum_finPosetMoebius_left_and_right huv').left]
  by_cases heq : u = v
  · subst heq
    simp only [↓reduceIte]
  · have hne' : u.val ≠ v.val := fun h => heq (Subtype.ext h)
    simp only [heq, hne', ↓reduceIte]

private def finPartAtomLast (m : ℕ) (i : Fin (m + 1)) : FinPartRGS (m + 2) where
  rep k := if k = Fin.last (m + 1) then i.castSucc else k
  rep_le k := by
    by_cases hk : k = Fin.last (m + 1)
    · simp only [hk, ↓reduceIte]
      exact Fin.le_last _
    · simp only [hk, ↓reduceIte, le_rfl]
  rep_idem k := by
    by_cases hk : k = Fin.last (m + 1)
    · simp only [hk, ↓reduceIte, Fin.castSucc_ne_last]
    · simp only [hk, ↓reduceIte]

private def upperPartAtomIso (m : ℕ) (i : Fin (m + 1)) :
    {y : FinPartRGS (m + 2) // finPartAtomLast m i ≤ y ∧ y ≤ ⊤} ≃o FinPartRGS (m + 1) where
  toFun y :=
    { rep := fun j =>
        ⟨(y.val.rep j.castSucc).val, Nat.lt_of_le_of_lt (y.val.rep_le j.castSucc) j.isLt⟩
      rep_le := fun j => y.val.rep_le j.castSucc
      rep_idem := fun j => by
        ext
        have hcs : (⟨(y.val.rep j.castSucc).val,
            Nat.lt_of_le_of_lt (y.val.rep_le j.castSucc) j.isLt⟩ : Fin (m + 1)).castSucc =
            y.val.rep j.castSucc := rfl
        simpa only [Fin.val_mk, hcs] using congrArg Fin.val (y.val.rep_idem j.castSucc) }
  invFun p :=
    ⟨{ rep := fun k =>
         if hk : k = Fin.last (m + 1) then (p.rep i).castSucc
         else (p.rep ⟨k.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt)
           (fun h => hk (Fin.ext h))⟩).castSucc
       rep_le := fun k => by
         by_cases hk : k = Fin.last (m + 1)
         · simp only [hk, ↓reduceDIte]
           exact Fin.le_last _
         · simp only [hk, ↓reduceDIte]
           exact p.rep_le ⟨k.val, _⟩
       rep_idem := fun k => by
         by_cases hk : k = Fin.last (m + 1)
         · simp only [hk, ↓reduceDIte, Fin.castSucc_ne_last, Fin.val_castSucc, Fin.eta,
             p.rep_idem]
         · simp only [hk, ↓reduceDIte, Fin.castSucc_ne_last, Fin.val_castSucc, Fin.eta,
             p.rep_idem] },
     ⟨fun u v huv => by
       dsimp only
       have hstep : ∀ k : Fin (m + 2),
           (if hk : k = Fin.last (m + 1) then (p.rep i).castSucc
            else (p.rep ⟨k.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt)
              (fun h => hk (Fin.ext h))⟩).castSucc) =
           (if hk : (finPartAtomLast m i).rep k = Fin.last (m + 1) then (p.rep i).castSucc
            else (p.rep ⟨((finPartAtomLast m i).rep k).val,
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((finPartAtomLast m i).rep k).isLt)
                (fun h => hk (Fin.ext h))⟩).castSucc) := by
         intro k
         by_cases hk : k = Fin.last (m + 1)
         · simp only [finPartAtomLast, hk, ↓reduceIte, ↓reduceDIte, Fin.castSucc_ne_last,
             Fin.val_castSucc, Fin.eta]
         · simp only [finPartAtomLast, hk, ↓reduceIte, ↓reduceDIte]
       rw [hstep u, hstep v]
       exact congrArg (fun w : Fin (m + 2) =>
         if hw : w = Fin.last (m + 1) then (p.rep i).castSucc
         else (p.rep ⟨w.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w.isLt)
           (fun h => hw (Fin.ext h))⟩).castSucc) huv,
      le_top⟩⟩
  left_inv y := Subtype.ext <| FinPartRGS.ext_rep <| funext fun k => by
    have hlast_eq : y.val.rep (Fin.last (m + 1)) = y.val.rep i.castSucc := by
      apply y.property.left
      simp only [finPartAtomLast, ↓reduceIte, Fin.castSucc_ne_last]
    by_cases hk : k = Fin.last (m + 1)
    · subst hk
      simp only [↓reduceDIte]
      exact hlast_eq.symm
    · simp only [hk, ↓reduceDIte]
      rfl
  right_inv p := FinPartRGS.ext_rep <| funext fun j => by
    ext
    simp only [Fin.castSucc_ne_last, ↓reduceDIte, Fin.val_castSucc, Fin.eta]
  map_rel_iff' {y₁ y₂} := by
    have hy1 : y₁.val.rep (Fin.last (m + 1)) = y₁.val.rep i.castSucc :=
      y₁.property.left _ _ (by simp only [finPartAtomLast, ↓reduceIte, Fin.castSucc_ne_last])
    have hy2 : y₂.val.rep (Fin.last (m + 1)) = y₂.val.rep i.castSucc :=
      y₂.property.left _ _ (by simp only [finPartAtomLast, ↓reduceIte, Fin.castSucc_ne_last])
    refine ⟨fun h u v huv => ?_, fun h a b hab => ?_⟩
    · let toIdx : Fin (m + 2) → Fin (m + 1) := fun k =>
        if hk : k = Fin.last (m + 1) then i
        else ⟨k.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun he => hk (Fin.ext he))⟩
      have hmap : ∀ (z : FinPartRGS (m + 2)),
          z.rep (Fin.last (m + 1)) = z.rep i.castSucc →
          ∀ k : Fin (m + 2), z.rep k = z.rep (toIdx k).castSucc := by
        intro z hz k
        by_cases hk : k = Fin.last (m + 1)
        · simp only [toIdx, hk, ↓reduceDIte, hz]
        · simp only [toIdx, hk, ↓reduceDIte]
          rfl
      have huv' : y₁.val.rep (toIdx u).castSucc = y₁.val.rep (toIdx v).castSucc := by
        rw [← hmap y₁.val hy1 u, ← hmap y₁.val hy1 v]
        exact huv
      have harg :
          (⟨(y₁.val.rep (toIdx u).castSucc).val,
            Nat.lt_of_le_of_lt (y₁.val.rep_le (toIdx u).castSucc) (toIdx u).isLt⟩ : Fin (m + 1)) =
          ⟨(y₁.val.rep (toIdx v).castSucc).val,
            Nat.lt_of_le_of_lt (y₁.val.rep_le (toIdx v).castSucc) (toIdx v).isLt⟩ :=
        Fin.ext (congrArg (Fin.val (n := m + 2)) huv')
      have h12 := congrArg (Fin.val (n := m + 1)) (h (toIdx u) (toIdx v) harg)
      rw [hmap y₂.val hy2 u, hmap y₂.val hy2 v]
      exact Fin.ext h12
    · apply Fin.ext
      have hab' : y₁.val.rep a.castSucc = y₁.val.rep b.castSucc :=
        Fin.ext (congrArg (Fin.val (n := m + 1)) hab)
      exact congrArg (Fin.val (n := m + 2)) (h a.castSucc b.castSucc hab')

private def finPartCoatomLast (m : ℕ) : FinPartRGS (m + 2) where
  rep k := if k = Fin.last (m + 1) then Fin.last (m + 1) else ⟨0, Nat.zero_lt_succ (m + 1)⟩
  rep_le k := by
    by_cases hk : k = Fin.last (m + 1)
    · simp only [hk, ↓reduceIte, le_rfl]
    · simp only [hk, ↓reduceIte]
      exact Nat.zero_le k.val
  rep_idem k := by
    by_cases hk : k = Fin.last (m + 1)
    · simp only [hk, ↓reduceIte]
    · have h0 : (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) ≠ Fin.last (m + 1) :=
        fun h => Nat.succ_ne_zero m (congrArg Fin.val h).symm
      simp only [hk, h0, ↓reduceIte]

private theorem finPartRGS_meet_coatomLast_eq_bot_iff (m : ℕ) (x : FinPartRGS (m + 2)) :
    x ⊓ finPartCoatomLast m = ⊥ ↔ x = ⊥ ∨ ∃ i : Fin (m + 1), x = finPartAtomLast m i := by
  let last : Fin (m + 2) := Fin.last (m + 1)
  let zeroFin : Fin (m + 2) := ⟨0, Nat.zero_lt_succ (m + 1)⟩
  let c := finPartCoatomLast m
  have heqv_xc : Equivalence (fun a b : Fin (m + 2) => x.rep a = x.rep b ∧ c.rep a = c.rep b) :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun h => ⟨h.left.symm, h.right.symm⟩,
     fun h₁ h₂ => ⟨h₁.left.trans h₂.left, h₁.right.trans h₂.right⟩⟩
  refine ⟨fun hxc => ?_, fun h => ?_⟩
  · have hpair (u v : Fin (m + 2)) (hx : x.rep u = x.rep v) (hc : c.rep u = c.rep v) : u = v := by
      have hinf : (x ⊓ c).rep u = (x ⊓ c).rep v :=
        (equivClass_min_rep_eq_iff _ heqv_xc u v).mpr ⟨hx, hc⟩
      rwa [hxc] at hinf
    have hnonlast (k : Fin (m + 2)) (hk : k ≠ last) : x.rep k = k := by
      have hxk_ne : x.rep k ≠ last := fun h =>
        hk (le_antisymm (Fin.le_last k) (h ▸ x.rep_le k))
      exact hpair (x.rep k) k (x.rep_idem k)
        (by simp only [c, finPartCoatomLast, last, hxk_ne, hk, ↓reduceIte])
    by_cases hxlast : x.rep last = last
    · left
      refine FinPartRGS.ext_rep (funext fun k => ?_)
      by_cases hk : k = last
      · exact hk ▸ hxlast
      · exact hnonlast k hk
    · right
      let i : Fin (m + 1) := ⟨(x.rep last).val,
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (x.rep last).isLt) (fun h => hxlast (Fin.ext h))⟩
      refine ⟨i, FinPartRGS.ext_rep (funext fun k => ?_)⟩
      by_cases hk : k = last
      · subst hk
        simp only [finPartAtomLast, last, ↓reduceIte]
        rfl
      · simp only [finPartAtomLast, last] at hk ⊢
        simp only [hk, ↓reduceIte]
        exact hnonlast k hk
  · refine le_bot_iff.mp fun u v huv => ?_
    have hxc : x.rep u = x.rep v ∧ c.rep u = c.rep v :=
      (equivClass_min_rep_eq_iff _ heqv_xc u v).mp huv
    rcases h with rfl | ⟨i, rfl⟩
    · exact hxc.left
    · have h0 : zeroFin ≠ last := fun he => Nat.succ_ne_zero m (congrArg Fin.val he).symm
      by_cases hu : u = last <;> by_cases hv : v = last
      · exact hu.trans hv.symm
      · simp only [c, finPartCoatomLast, last, hu, hv, ↓reduceIte] at hxc
        exact False.elim (h0 hxc.right.symm)
      · simp only [c, finPartCoatomLast, last, hu, hv, ↓reduceIte] at hxc
        exact False.elim (h0 hxc.right)
      · simp only [finPartAtomLast, last] at hu hv hxc
        simp only [hu, hv, ↓reduceIte] at hxc
        exact hxc.left

/-- Schützenberger–Frucht–Rota partition-lattice Möbius formula `μ(⊥, ⊤) = (-1)^(n - 1) (n - 1)!`.
-/
theorem finPosetMoebius_partitionLattice (n : ℕ) :
    finPosetMoebius (⊥ : FinPartRGS n) (⊤ : FinPartRGS n) =
      (-1 : ℤ) ^ (n - 1) * ((n - 1).factorial : ℤ) := by
  match n with
  | 0 =>
    have hbt : (⊥ : FinPartRGS 0) = ⊤ := FinPartRGS.ext_rep (funext fun i => Fin.elim0 i)
    rw [hbt, finPosetMoebius_apply]
    simp only [le_rfl, ↓reduceIte]
    rfl
  | 1 =>
    have hbt : (⊥ : FinPartRGS 1) = ⊤ := FinPartRGS.ext_rep <| funext fun i => by
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      rfl
    rw [hbt, finPosetMoebius_apply]
    simp only [le_rfl, ↓reduceIte]
    rfl
  | m + 2 =>
    have ih := finPosetMoebius_partitionLattice (m + 1)
    let last : Fin (m + 2) := Fin.last (m + 1)
    let c : FinPartRGS (m + 2) := finPartCoatomLast m
    have hc_lt_top : c < (⊤ : FinPartRGS (m + 2)) := by
      refine lt_of_le_of_ne le_top fun heq => ?_
      have h0 := congrFun (congrArg FinPartRGS.rep heq) last
      have hlast_val : (c.rep last).val = m + 1 := by
        simp only [c, finPartCoatomLast, ↓reduceIte, last, Fin.val_last]
      exact Nat.succ_ne_zero m (hlast_val.symm.trans (congrArg Fin.val h0))
    have hw := weisner_sum_meet_eq_zero hc_lt_top (⊥ : FinPartRGS (m + 2))
    have hatom_ne_bot (i : Fin (m + 1)) : finPartAtomLast m i ≠ ⊥ := fun heq => by
      have h1 := congrFun (congrArg FinPartRGS.rep heq) last
      simp only [finPartAtomLast, last, ↓reduceIte] at h1
      exact Fin.castSucc_ne_last i h1
    have hatom_inj : Function.Injective (finPartAtomLast m) := fun i j hij => by
      have h1 := congrFun (congrArg FinPartRGS.rep hij) last
      simp only [finPartAtomLast, last, ↓reduceIte] at h1
      exact Fin.castSucc_inj.mp h1
    have hfilt : univ.filter (fun x : FinPartRGS (m + 2) => x ⊓ c = ⊥) =
        insert ⊥ (univ.image (finPartAtomLast m)) := by
      ext x
      simp only [c, mem_filter, mem_univ, true_and, finPartRGS_meet_coatomLast_eq_bot_iff,
        mem_insert, mem_image]
      exact ⟨fun h => h.elim Or.inl fun ⟨i, hi⟩ => Or.inr ⟨i, hi.symm⟩,
        fun h => h.elim Or.inl fun ⟨i, hi⟩ => Or.inr ⟨i, hi.symm⟩⟩
    have hbot_notMem : (⊥ : FinPartRGS (m + 2)) ∉ univ.image (finPartAtomLast m) := fun hmem => by
      rcases mem_image.mp hmem with ⟨i, _, hi⟩
      exact hatom_ne_bot i hi
    rw [hfilt, sum_insert hbot_notMem, sum_image (fun i _ j _ h => hatom_inj h)] at hw
    have hatom_mu (i : Fin (m + 1)) :
        finPosetMoebius (finPartAtomLast m i) (⊤ : FinPartRGS (m + 2)) =
          (-1 : ℤ) ^ m * (m.factorial : ℤ) := by
      let bSub : {y : FinPartRGS (m + 2) // finPartAtomLast m i ≤ y ∧ y ≤ ⊤} :=
        ⟨finPartAtomLast m i, ⟨le_rfl, le_top⟩⟩
      let tSub : {y : FinPartRGS (m + 2) // finPartAtomLast m i ≤ y ∧ y ≤ ⊤} :=
        ⟨⊤, ⟨le_top, le_rfl⟩⟩
      rw [← finPosetMoebius_subtype_Icc bSub tSub,
        ← finPosetMoebius_orderIso_eq (upperPartAtomIso m i) bSub tSub]
      have hb_eq : upperPartAtomIso m i bSub = ⊥ := FinPartRGS.ext_rep <| funext fun j => by
        apply Fin.ext
        change (if j.castSucc = Fin.last (m + 1) then i.castSucc else j.castSucc).val = j.val
        simp only [Fin.castSucc_ne_last j, ↓reduceIte, Fin.val_castSucc]
      have ht_eq : upperPartAtomIso m i tSub = ⊤ :=
        FinPartRGS.ext_rep <| funext fun _ => Fin.ext rfl
      rw [hb_eq, ht_eq]
      exact ih
    simp_rw [hatom_mu] at hw
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hw
    have hgoal : finPosetMoebius (⊥ : FinPartRGS (m + 2)) (⊤ : FinPartRGS (m + 2)) =
        - (((m + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ m * (m.factorial : ℤ))) :=
      eq_neg_of_add_eq_zero_left hw
    rw [hgoal, show m + 2 - 1 = m + 1 from rfl, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-! ### 3. Geometric lattices, Dowling–Wilson (1974) top-heavy, & Greene (1970) -/

/-- Predicate characterizing finite geometric (atomistic, upper semimodular) bounded lattices. -/
structure IsFinGeometricLattice (L : Type u) [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] : Prop where
  /-- Every element is the join of the atoms below it. -/
  atomistic : ∀ x : L, x = (univ.filter fun a : L => IsPosetCover ⊥ a ∧ a ≤ x).sup id
  /-- Upper semimodularity of the covering relation: `x ⊓ y ⋖ x → y ⋖ x ⊔ y`. -/
  upper_semimod : ∀ x y : L, IsPosetCover (x ⊓ y) x → IsPosetCover y (x ⊔ y)

/-- Kahn-style topological layer peeling for poset height in `O(rank · |L|²)` time. -/
@[expose] def latRankLoop {L : Type u} [PartialOrder L] [Fintype L] [DecidableEq L]
    [DecidableLT L] (x : L) : ℕ → ℕ → Finset L → ℕ
  | 0, acc, _ => acc
  | fuel + 1, acc, S =>
      let S' := S ∪ univ.filter fun z => ∀ w : L, w < z → w ∈ S
      if x ∈ S' then acc else latRankLoop x fuel (acc + 1) S'

/-- Computable polynomial-time poset height / lattice rank `latRank x : ℕ`. -/
@[expose] def latRank {L : Type u} [PartialOrder L] [Fintype L] [DecidableEq L]
    [DecidableLT L] (x : L) : ℕ :=
  latRankLoop x (Fintype.card L) 0 ∅

private def posetLayer {L : Type u} [PartialOrder L] [Fintype L] [DecidableEq L]
    [DecidableLT L] : ℕ → Finset L
  | 0 => ∅
  | k + 1 => posetLayer k ∪ univ.filter fun z => ∀ w : L, w < z → w ∈ posetLayer k

private theorem posetLayer_mono {L : Type u} [PartialOrder L] [Fintype L] [DecidableEq L]
    [DecidableLT L] {a b : ℕ} (hab : a ≤ b) : posetLayer (L := L) a ⊆ posetLayer b := by
  induction hab with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih subset_union_left

private theorem posetLayer_down {L : Type u} [PartialOrder L] [Fintype L] [DecidableEq L]
    [DecidableLT L] : ∀ (k : ℕ) {w z : L}, w < z → z ∈ posetLayer k → w ∈ posetLayer k
  | 0, _, _, _, hz => False.elim (notMem_empty _ hz)
  | k + 1, w, z, hwz, hz => by
    rcases mem_union.mp hz with hz' | hz'
    · exact mem_union_left _ (posetLayer_down k hwz hz')
    · exact mem_union_left _ ((mem_filter.mp hz').right w hwz)

private theorem latRankLoop_eq {L : Type u} [PartialOrder L] [Fintype L] [DecidableEq L]
    [DecidableLT L] {x : L} {k : ℕ}
    (hnot : x ∉ posetLayer k) (hin : x ∈ posetLayer (k + 1)) :
    ∀ (fuel acc : ℕ), acc ≤ k → k < acc + fuel →
      latRankLoop x fuel acc (posetLayer acc) = k
  | 0, acc, _, hlt => by omega
  | fuel + 1, acc, hle, hlt => by
    dsimp only [latRankLoop]
    change (if x ∈ posetLayer (acc + 1) then acc
      else latRankLoop x fuel (acc + 1) (posetLayer (acc + 1))) = k
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · simp only [hin, ↓reduceIte]
    · have hnot' : x ∉ posetLayer (acc + 1) := fun h => hnot (posetLayer_mono hlt' h)
      simp only [hnot', ↓reduceIte]
      exact latRankLoop_eq hnot hin fuel (acc + 1) hlt' (by omega)

private def IsCoverChain {L : Type u} [PartialOrder L] {m : ℕ} (x y : L)
    (c : Fin (m + 1) → L) : Prop :=
  c 0 = x ∧ c (Fin.last m) = y ∧ ∀ i : Fin m, IsPosetCover (c i.castSucc) (c i.succ)

private theorem isCoverChain_strictMono {L : Type u} [PartialOrder L] {m : ℕ} {x y : L}
    {c : Fin (m + 1) → L} (hc : IsCoverChain x y c) : StrictMono c := by
  have hstep : ∀ (d : ℕ) (a : ℕ) (ha_lt : a < m + 1) (hd : a + d + 1 < m + 1),
      c ⟨a, ha_lt⟩ < c ⟨a + d + 1, hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro a _ hd
      have ha : a < m := Nat.lt_of_succ_lt_succ hd
      exact (hc.right.right ⟨a, ha⟩).left
    | succ d ih =>
      intro a ha_lt hd
      have hd' : a + d + 1 < m + 1 := Nat.lt_of_succ_lt hd
      have hlt1 := ih a ha_lt hd'
      have ha' : a + d + 1 < m := Nat.lt_of_succ_lt_succ hd
      have hlt2 : c ⟨a + d + 1, hd'⟩ < c ⟨a + (d + 1) + 1, hd⟩ :=
        (hc.right.right ⟨a + d + 1, ha'⟩).left
      exact lt_trans hlt1 hlt2
  intro i j hij
  let d0 : ℕ := j.val - i.val - 1
  have hd : i.val + d0 + 1 = j.val := by omega
  have hj_lt : i.val + d0 + 1 < m + 1 := hd.symm ▸ j.isLt
  have hlt := hstep d0 i.val i.isLt hj_lt
  have hi_eq : (⟨i.val, i.isLt⟩ : Fin (m + 1)) = i := Fin.ext rfl
  have hj_eq : (⟨i.val + d0 + 1, hj_lt⟩ : Fin (m + 1)) = j := Fin.ext hd
  rwa [hi_eq, hj_eq] at hlt

private theorem prepend_isCoverChain {L : Type u} [PartialOrder L] {m : ℕ} {x z y : L}
    (hxz : IsPosetCover x z) {c₀ : Fin (m + 1) → L} (hc₀ : IsCoverChain z y c₀) :
    ∃ c : Fin (m + 2) → L, IsCoverChain x y c ∧ c 1 = z := by
  let c : Fin (m + 2) → L := fun i =>
    if hi : i.val = 0 then x else c₀ ⟨i.val - 1, Nat.sub_lt_right_of_lt_add
      (Nat.one_le_iff_ne_zero.mpr hi) (by omega)⟩
  refine ⟨c, ⟨?_, ?_, fun i => ?_⟩, ?_⟩
  · simp only [c, Fin.val_zero, ↓reduceDIte]
  · simp only [c, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    exact hc₀.right.left
  · by_cases hi0 : i.val = 0
    · have hcs : i.castSucc.val = 0 := by rw [Fin.val_castSucc]; exact hi0
      have hs : i.succ.val ≠ 0 := by rw [Fin.val_succ]; exact Nat.succ_ne_zero i.val
      have hs_lt : i.succ.val - 1 < m + 1 :=
        Nat.sub_lt_right_of_lt_add (Nat.one_le_iff_ne_zero.mpr hs) (by omega)
      have hs0 : (⟨i.succ.val - 1, hs_lt⟩ : Fin (m + 1)) = 0 := by
        ext
        simp only [Fin.val_succ, hi0, Nat.zero_add, Nat.sub_self, Fin.val_zero]
      simp only [c, hcs, hs, ↓reduceDIte, hs0, hc₀.left]
      exact hxz
    · have hcs : i.castSucc.val ≠ 0 := by rw [Fin.val_castSucc]; exact hi0
      have hs : i.succ.val ≠ 0 := by rw [Fin.val_succ]; exact Nat.succ_ne_zero i.val
      have hcs_lt : i.castSucc.val - 1 < m + 1 :=
        Nat.sub_lt_right_of_lt_add (Nat.one_le_iff_ne_zero.mpr hcs) (by omega)
      have hs_lt : i.succ.val - 1 < m + 1 :=
        Nat.sub_lt_right_of_lt_add (Nat.one_le_iff_ne_zero.mpr hs) (by omega)
      let j : Fin m := ⟨i.val - 1, by omega⟩
      have h1 : (⟨i.castSucc.val - 1, hcs_lt⟩ : Fin (m + 1)) = j.castSucc := by
        ext
        simp only [Fin.val_castSucc, j]
      have h2 : (⟨i.succ.val - 1, hs_lt⟩ : Fin (m + 1)) = j.succ := by
        ext
        simp only [Fin.val_succ, j]
        omega
      simp only [c, hcs, hs, ↓reduceDIte, h1, h2]
      exact hc₀.right.right j
  · have h1 : (1 : Fin (m + 2)).val = 1 := rfl
    have hne : (1 : Fin (m + 2)).val ≠ 0 := by rw [h1]; exact Nat.one_ne_zero
    have h1_lt : (1 : Fin (m + 2)).val - 1 < m + 1 :=
      Nat.sub_lt_right_of_lt_add (Nat.one_le_iff_ne_zero.mpr hne) (by omega)
    have h0 : (⟨(1 : Fin (m + 2)).val - 1, h1_lt⟩ : Fin (m + 1)) = 0 :=
      Fin.ext (by change (1 : Fin (m + 2)).val - 1 = 0; rw [h1])
    simp only [c, hne, ↓reduceDIte, h0, hc₀.left]

private theorem concat_isCoverChain {L : Type u} [PartialOrder L] {m₁ m₂ : ℕ} {x y z : L}
    {c₁ : Fin (m₁ + 1) → L} {c₂ : Fin (m₂ + 1) → L}
    (hc₁ : IsCoverChain x y c₁) (hc₂ : IsCoverChain y z c₂) :
    ∃ c : Fin (m₁ + m₂ + 1) → L, IsCoverChain x z c := by
  induction m₁ generalizing x with
  | zero =>
    have hxy : x = y := hc₁.left.symm.trans hc₁.right.left
    subst hxy
    have hm : 0 + m₂ + 1 = m₂ + 1 := by omega
    exact ⟨fun i => c₂ (Fin.cast hm i), by
      refine ⟨hc₂.left, ?_, fun i => ?_⟩
      · dsimp only
        have hl : Fin.cast hm (Fin.last (0 + m₂)) = Fin.last m₂ := by
          ext; simp only [Fin.val_cast, Fin.val_last, Nat.zero_add]
        rw [hl]; exact hc₂.right.left
      · have h0 : 0 + m₂ = m₂ := Nat.zero_add m₂
        exact hc₂.right.right (Fin.cast h0 i)⟩
  | succ k ih =>
    have hcov0 : IsPosetCover x (c₁ 1) := by
      have hc0 := hc₁.right.right 0
      change IsPosetCover (c₁ 0) (c₁ 1) at hc0
      rwa [hc₁.left] at hc0
    let tail : Fin (k + 1) → L := fun i => c₁ i.succ
    have htail : IsCoverChain (c₁ 1) y tail :=
      ⟨rfl, hc₁.right.left, fun i => hc₁.right.right i.succ⟩
    rcases ih htail with ⟨c', hc'⟩
    rcases prepend_isCoverChain hcov0 hc' with ⟨c'', hc'', _⟩
    have hm : k + 1 + m₂ + 1 = k + m₂ + 2 := by omega
    exact ⟨fun i => c'' (Fin.cast hm i), by
      refine ⟨hc''.left, ?_, fun i => ?_⟩
      · dsimp only
        have hl : Fin.cast hm (Fin.last (k + 1 + m₂)) = Fin.last (k + m₂ + 1) := by
          ext; simp only [Fin.val_cast, Fin.val_last]; omega
        rw [hl]; exact hc''.right.left
      · have hm' : k + 1 + m₂ = k + m₂ + 1 := by omega
        exact hc''.right.right (Fin.cast hm' i)⟩

private theorem exists_cover_le_of_lt {L : Type u} [PartialOrder L] [Finite L]
    {x y : L} (hxy : x < y) :
    ∃ z : L, IsPosetCover x z ∧ z ≤ y := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have hne : (univ.filter fun z : L => x < z ∧ z ≤ y).Nonempty :=
    ⟨y, mem_filter.mpr ⟨mem_univ y, hxy, le_rfl⟩⟩
  rcases exists_minimal_mem hne with ⟨z, hz, hmin⟩
  have h := (mem_filter.mp hz).right
  refine ⟨z, ⟨h.left, fun w hxw hwy => ?_⟩, h.right⟩
  exact hmin w (mem_filter.mpr ⟨mem_univ w, hxw, le_trans hwy h.right⟩) hwy

private theorem upperSemimod_coverChain_exists_unique {L : Type u} [Lattice L] [Finite L]
    (hsem : ∀ x y : L, IsPosetCover (x ⊓ y) x → IsPosetCover y (x ⊔ y))
    {x y : L} (hxy : x ≤ y) :
    (∃ m : ℕ, ∃ c : Fin (m + 1) → L, IsCoverChain x y c) ∧
    (∀ (m₁ m₂ : ℕ) (c₁ : Fin (m₁ + 1) → L) (c₂ : Fin (m₂ + 1) → L),
      IsCoverChain x y c₁ → IsCoverChain x y c₂ → m₁ = m₂) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  suffices h : ∀ (n : ℕ) (u v : L), u ≤ v → #(univ.filter fun t : L => u ≤ t ∧ t ≤ v) = n →
      (∃ m : ℕ, ∃ c : Fin (m + 1) → L, IsCoverChain u v c) ∧
      (∀ (m₁ m₂ : ℕ) (c₁ : Fin (m₁ + 1) → L) (c₂ : Fin (m₂ + 1) → L),
        IsCoverChain u v c₁ → IsCoverChain u v c₂ → m₁ = m₂) from h _ x y hxy rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v huv hcard
    have hlt_int {w : L} (huw : u < w) (hwv : w ≤ v) :
        #(univ.filter fun t : L => w ≤ t ∧ t ≤ v) < n := by
      rw [← hcard]
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun t ht => mem_filter.mpr ⟨mem_univ t, le_trans huw.le (mem_filter.mp ht).right.left,
          (mem_filter.mp ht).right.right⟩,
         fun hset => huw.ne (le_antisymm huw.le
           (mem_filter.mp ((Finset.ext_iff.mp hset u).mpr
             (mem_filter.mpr ⟨mem_univ u, le_rfl, huv⟩))).right.left)⟩)
    by_cases heq : u = v
    · subst heq
      have h0 (m : ℕ) (c : Fin (m + 1) → L) (hc : IsCoverChain u u c) : m = 0 := by
        cases m with
        | zero => rfl
        | succ k =>
          have hlt := isCoverChain_strictMono hc (show (0 : Fin (k + 2)) < Fin.last (k + 1) from
            Nat.zero_lt_succ k)
          rw [hc.left, hc.right.left] at hlt
          exact False.elim (lt_irrefl u hlt)
      exact ⟨⟨0, fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩,
        fun m₁ m₂ c₁ c₂ hc₁ hc₂ => (h0 m₁ c₁ hc₁).trans (h0 m₂ c₂ hc₂).symm⟩
    · rcases exists_cover_le_of_lt (lt_of_le_of_ne huv heq) with ⟨z₀, hz₀_cov, hz₀_le⟩
      rcases (ih _ (hlt_int hz₀_cov.left hz₀_le) z₀ v hz₀_le rfl).left with ⟨k₀, c₀, hc₀⟩
      rcases prepend_isCoverChain hz₀_cov hc₀ with ⟨c_ex, hc_ex, _⟩
      refine ⟨⟨k₀ + 1, c_ex, hc_ex⟩, fun m₁ m₂ c₁ c₂ hc₁ hc₂ => ?_⟩
      cases m₁ with
      | zero => exact False.elim (heq (hc₁.left.symm.trans hc₁.right.left))
      | succ k₁ =>
        cases m₂ with
        | zero => exact False.elim (heq (hc₂.left.symm.trans hc₂.right.left))
        | succ k₂ =>
          let z₁ := c₁ 1
          let z₂ := c₂ 1
          have hz₁_cov : IsPosetCover u z₁ := hc₁.left ▸ hc₁.right.right 0
          have hz₂_cov : IsPosetCover u z₂ := hc₂.left ▸ hc₂.right.right 0
          let t₁ : Fin (k₁ + 1) → L := fun i => c₁ i.succ
          let t₂ : Fin (k₂ + 1) → L := fun i => c₂ i.succ
          have ht₁ : IsCoverChain z₁ v t₁ := ⟨rfl, hc₁.right.left, fun i => hc₁.right.right i.succ⟩
          have ht₂ : IsCoverChain z₂ v t₂ := ⟨rfl, hc₂.right.left, fun i => hc₂.right.right i.succ⟩
          have h1_le_end {k : ℕ} {c : Fin (k + 2) → L} (hc : IsCoverChain u v c) : c 1 ≤ v :=
            if h1last : (1 : Fin (k + 2)) = Fin.last (k + 1) then
              le_of_eq ((congrArg c h1last).trans hc.right.left)
            else
              (isCoverChain_strictMono hc
                (lt_of_le_of_ne (Fin.le_last 1) h1last)).le.trans (le_of_eq hc.right.left)
          have hz₁_le : z₁ ≤ v := h1_le_end hc₁
          have hz₂_le : z₂ ≤ v := h1_le_end hc₂
          by_cases hz12 : z₁ = z₂
          · exact congrArg (· + 1) ((ih _ (hlt_int hz₂_cov.left hz₂_le) z₂ v hz₂_le rfl).right
              k₁ k₂ t₁ t₂ (hz12 ▸ ht₁) ht₂)
          · have hinf : z₁ ⊓ z₂ = u := by
              by_contra hne_u
              have heq1 := hz₁_cov.right _
                (lt_of_le_of_ne (le_inf hz₁_cov.left.le hz₂_cov.left.le) (Ne.symm hne_u))
                inf_le_left
              exact hz12 (hz₂_cov.right z₁ hz₁_cov.left (inf_eq_left.mp heq1))
            have hcov_z2 : IsPosetCover z₂ (z₁ ⊔ z₂) := hsem z₁ z₂ (hinf.symm ▸ hz₁_cov)
            have hcov_z1 : IsPosetCover z₁ (z₁ ⊔ z₂) := by
              rw [sup_comm]
              exact hsem z₂ z₁ ((inf_comm z₂ z₁).trans hinf |>.symm ▸ hz₂_cov)
            have hsup_le : z₁ ⊔ z₂ ≤ v := sup_le hz₁_le hz₂_le
            rcases (ih _ (hlt_int (lt_trans hz₁_cov.left hcov_z1.left) hsup_le)
              (z₁ ⊔ z₂) v hsup_le rfl).left with ⟨k₃, c₃, hc₃⟩
            rcases prepend_isCoverChain hcov_z1 hc₃ with ⟨c₁₃, hc₁₃, _⟩
            rcases prepend_isCoverChain hcov_z2 hc₃ with ⟨c₂₃, hc₂₃, _⟩
            have hk1 := (ih _ (hlt_int hz₁_cov.left hz₁_le) z₁ v hz₁_le rfl).right
              k₁ (k₃ + 1) t₁ c₁₃ ht₁ hc₁₃
            have hk2 := (ih _ (hlt_int hz₂_cov.left hz₂_le) z₂ v hz₂_le rfl).right
              k₂ (k₃ + 1) t₂ c₂₃ ht₂ hc₂₃
            rw [hk1, hk2]

private theorem latRank_eq_of_isCoverChain {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLT L]
    (hsem : ∀ x y : L, IsPosetCover (x ⊓ y) x → IsPosetCover y (x ⊔ y))
    {m : ℕ} {x : L} {c : Fin (m + 1) → L} (hc : IsCoverChain ⊥ x c) :
    latRank x = m := by
  have hin : ∀ (k : ℕ) (y : L) (cy : Fin (k + 1) → L),
      IsCoverChain ⊥ y cy → y ∈ posetLayer (k + 1) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro y cy hcy
      refine mem_union_right _ (mem_filter.mpr ⟨mem_univ y, fun w hwy => ?_⟩)
      rcases (upperSemimod_coverChain_exists_unique hsem (bot_le : ⊥ ≤ w)).left with ⟨rw, cw, hcw⟩
      rcases (upperSemimod_coverChain_exists_unique hsem hwy.le).left with ⟨rwy, cwy, hcwy⟩
      have hrwy_pos : 1 ≤ rwy := by
        cases rwy with
        | zero => exact False.elim (hwy.ne (hcwy.left.symm.trans hcwy.right.left))
        | succ d => exact Nat.succ_pos d
      rcases concat_isCoverChain hcw hcwy with ⟨c_cat, hc_cat⟩
      have hk_eq : k = rw + rwy :=
        (upperSemimod_coverChain_exists_unique hsem (bot_le : ⊥ ≤ y)).right k (rw + rwy)
          cy c_cat hcy hc_cat
      exact posetLayer_mono (by omega : rw + 1 ≤ k) (ih rw (by omega) w cw hcw)
  have hnot : ∀ (k : ℕ) (hk : k < m + 1), c ⟨k, hk⟩ ∉ posetLayer k := by
    intro k
    induction k with
    | zero => intro _; exact notMem_empty _
    | succ k ih =>
      intro hk hmem
      have hcov := hc.right.right ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hlt : c ⟨k, Nat.lt_of_succ_lt hk⟩ < c ⟨k + 1, hk⟩ := hcov.left
      rcases mem_union.mp hmem with h1 | h2
      · exact ih (Nat.lt_of_succ_lt hk) (posetLayer_down k hlt h1)
      · exact ih (Nat.lt_of_succ_lt hk) ((mem_filter.mp h2).right _ hlt)
  have hnot_x : x ∉ posetLayer m := by
    have h := hnot m (Nat.lt_succ_self m)
    have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rwa [hlast, hc.right.left] at h
  have hm_lt : m < Fintype.card L := by
    have hinj : Function.Injective c := (isCoverChain_strictMono hc).injective
    have hle := Fintype.card_le_of_injective c hinj
    rw [Fintype.card_fin] at hle
    omega
  exact latRankLoop_eq hnot_x (hin m x c hc) (Fintype.card L) 0 (Nat.zero_le m)
    (by simpa only [Nat.zero_add] using hm_lt)

private theorem upperSemimod_spec_and_submod {L : Type u} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableLT L]
    (hsem : ∀ x y : L, IsPosetCover (x ⊓ y) x → IsPosetCover y (x ⊔ y)) :
    latRank (⊥ : L) = 0 ∧
    (∀ x y : L, IsPosetCover x y ↔ x ≤ y ∧ latRank y = latRank x + 1) ∧
    (∀ x y : L, latRank (x ⊔ y) + latRank (x ⊓ y) ≤ latRank x + latRank y) := by
  have hbot : latRank (⊥ : L) = 0 :=
    latRank_eq_of_isCoverChain hsem (m := 0) (c := fun _ => ⊥)
      ⟨rfl, rfl, fun i => Fin.elim0 i⟩
  have hadd : ∀ {x y : L} {d : ℕ} {c : Fin (d + 1) → L},
      IsCoverChain x y c → latRank y = latRank x + d := by
    intro x y d c hxy_c
    rcases (upperSemimod_coverChain_exists_unique hsem (bot_le : ⊥ ≤ x)).left with ⟨rx, cx, hcx⟩
    rcases concat_isCoverChain hcx hxy_c with ⟨cy, hcy⟩
    rw [latRank_eq_of_isCoverChain hsem hcx, latRank_eq_of_isCoverChain hsem hcy]
  have hcov_iff : ∀ x y : L, IsPosetCover x y ↔ x ≤ y ∧ latRank y = latRank x + 1 := by
    intro x y
    refine ⟨fun hcov => ⟨hcov.left.le, ?_⟩, fun ⟨hxy, hr⟩ => ?_⟩
    · let c : Fin 2 → L := fun i => if i.val = 0 then x else y
      have hc : IsCoverChain x y c := ⟨rfl, rfl, fun i => by
        have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi0
        exact hcov⟩
      exact hadd hc
    · rcases (upperSemimod_coverChain_exists_unique hsem hxy).left with ⟨d, c, hc⟩
      have hd1 : d = 1 := by
        have := hadd hc
        omega
      subst hd1
      have h0 : (0 : Fin 1).castSucc = 0 := rfl
      have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
      have hcov0 := hc.right.right 0
      rw [h0, h1, hc.left, hc.right.left] at hcov0
      exact hcov0
  refine ⟨hbot, hcov_iff, fun x y => ?_⟩
  rcases (upperSemimod_coverChain_exists_unique hsem (inf_le_left : x ⊓ y ≤ x)).left with
    ⟨d, c, hc⟩
  have hrank_x : latRank x = latRank (x ⊓ y) + d := hadd hc
  have hstep : ∀ (k : ℕ) (hk : k < d + 1), latRank (y ⊔ c ⟨k, hk⟩) ≤ latRank y + k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin (d + 1)) = 0 := rfl
      rw [h0, hc.left, inf_comm, sup_inf_self, Nat.add_zero]
    | succ k ih =>
      intro hk
      have hk_lt : k < d := Nat.lt_of_succ_lt_succ hk
      let uk := c ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self d)⟩
      let uk1 := c ⟨k + 1, hk⟩
      have hcov_u : IsPosetCover uk uk1 := hc.right.right ⟨k, hk_lt⟩
      have ihk : latRank (y ⊔ uk) ≤ latRank y + k := ih _
      by_cases hle : uk1 ≤ y ⊔ uk
      · have hsup_eq : y ⊔ uk1 = y ⊔ uk := by
          apply le_antisymm
          · exact sup_le le_sup_left hle
          · exact sup_le le_sup_left (le_trans hcov_u.left.le le_sup_right)
        change latRank (y ⊔ uk1) ≤ latRank y + (k + 1)
        rw [hsup_eq]
        omega
      · have hinf_u : uk1 ⊓ (y ⊔ uk) = uk := by
          have huk_le : uk ≤ uk1 ⊓ (y ⊔ uk) := le_inf hcov_u.left.le le_sup_right
          by_contra hne_u
          have hlt_i : uk < uk1 ⊓ (y ⊔ uk) := lt_of_le_of_ne huk_le (Ne.symm hne_u)
          have heq_i := hcov_u.right _ hlt_i inf_le_left
          exact hle (inf_eq_left.mp heq_i)
        have hcov_sup : IsPosetCover (y ⊔ uk) (uk1 ⊔ (y ⊔ uk)) :=
          hsem uk1 (y ⊔ uk) (hinf_u.symm ▸ hcov_u)
        have hsup_assoc : uk1 ⊔ (y ⊔ uk) = y ⊔ uk1 := by
          apply le_antisymm
          · exact sup_le le_sup_right (sup_le le_sup_left (le_trans hcov_u.left.le le_sup_right))
          · exact sup_le (le_trans le_sup_left le_sup_right) le_sup_left
        rw [hsup_assoc] at hcov_sup
        have hr_step : latRank (y ⊔ uk1) = latRank (y ⊔ uk) + 1 :=
          (hcov_iff _ _).mp hcov_sup |>.right
        change latRank (y ⊔ uk1) ≤ latRank y + (k + 1)
        omega
  have hlast_bound := hstep d (Nat.lt_succ_self d)
  have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
  rw [hlast, hc.right.left, sup_comm] at hlast_bound
  omega

/-- Grading and Birkhoff rank submodularity of finite geometric lattices. -/
theorem latRank_spec_and_submodular {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L) :
    latRank (⊥ : L) = 0 ∧
    (∀ x y : L, IsPosetCover x y ↔ x ≤ y ∧ latRank y = latRank x + 1) ∧
    (∀ x y : L, latRank (x ⊔ y) + latRank (x ⊓ y) ≤ latRank x + latRank y) :=
  upperSemimod_spec_and_submod hL.upper_semimod

private theorem upperSemimod_rank_add_dist {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLT L]
    (hsem : ∀ x y : L, IsPosetCover (x ⊓ y) x → IsPosetCover y (x ⊔ y))
    {x y : L} (hxy : x ≤ y) :
    ∃ (d : ℕ) (c : Fin (d + 1) → L), IsCoverChain x y c ∧ latRank y = latRank x + d := by
  rcases (upperSemimod_coverChain_exists_unique hsem hxy).left with ⟨d, c, hc⟩
  rcases (upperSemimod_coverChain_exists_unique hsem (bot_le : ⊥ ≤ x)).left with ⟨rx, cx, hcx⟩
  rcases concat_isCoverChain hcx hc with ⟨cy, hcy⟩
  refine ⟨d, c, hc, ?_⟩
  rw [latRank_eq_of_isCoverChain hsem hcx, latRank_eq_of_isCoverChain hsem hcy]

private theorem upperSemimod_latRank_mono {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLT L]
    (hsem : ∀ x y : L, IsPosetCover (x ⊓ y) x → IsPosetCover y (x ⊔ y))
    {x y : L} (hxy : x ≤ y) : latRank x ≤ latRank y := by
  rcases upperSemimod_rank_add_dist hsem hxy with ⟨d, _, _, hr⟩
  omega

private theorem upperSemimod_latRank_strictMono {L : Type u} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableLT L]
    (hsem : ∀ x y : L, IsPosetCover (x ⊓ y) x → IsPosetCover y (x ⊔ y))
    {x y : L} (hxy : x < y) : latRank x < latRank y := by
  rcases exists_cover_le_of_lt hxy with ⟨z, hxz, hzy⟩
  have hrz : latRank z = latRank x + 1 :=
    ((upperSemimod_spec_and_submod hsem).right.left x z).mp hxz |>.right
  have hzy_r := upperSemimod_latRank_mono hsem hzy
  omega

private theorem exists_maximal_not_le_join_eq {L : Type u} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableLE L] [DecidableLT L]
    (hL : IsFinGeometricLattice L) {x y a : L} (hxa : x ≤ a) (hay : a ≤ y) (hnax : ¬ a ≤ x) :
    ∃ z : L, x ≤ z ∧ z < y ∧ ¬ a ≤ z ∧ z ⊔ a = y := by
  let F := univ.filter fun w : L => x ≤ w ∧ w ≤ y ∧ ¬ a ≤ w
  have hxF : x ∈ F := mem_filter.mpr ⟨mem_univ x, le_rfl, le_trans hxa hay, hnax⟩
  rcases exists_maximal_mem ⟨x, hxF⟩ with ⟨z, hzF, hzmax⟩
  have hz := (mem_filter.mp hzF).right
  have hzy_lt : z < y := lt_of_le_of_ne hz.right.left fun h => hz.right.right (h ▸ hay)
  refine ⟨z, hz.left, hzy_lt, hz.right.right, ?_⟩
  apply le_antisymm (sup_le hz.right.left hay)
  by_contra hnot
  have hatom_ex : ∃ b : L, IsPosetCover ⊥ b ∧ b ≤ y ∧ ¬ b ≤ z ⊔ a := by
    by_contra hno
    apply hnot
    conv_lhs => rw [hL.atomistic y]
    refine Finset.sup_le fun b hb => ?_
    have hb_prop := (mem_filter.mp hb).right
    by_contra hnb
    exact hno ⟨b, hb_prop.left, hb_prop.right, hnb⟩
  rcases hatom_ex with ⟨b, hb_atom, hby, hnb_za⟩
  have hnb_z : ¬ b ≤ z := fun hbz => hnb_za (le_trans hbz le_sup_left)
  have hbz_inf : b ⊓ z = ⊥ := by
    by_contra hne_b
    have hlt : ⊥ < b ⊓ z := lt_of_le_of_ne bot_le (Ne.symm hne_b)
    exact hnb_z (inf_eq_left.mp (hb_atom.right _ hlt inf_le_left))
  have hcov_zb : IsPosetCover z (b ⊔ z) := hL.upper_semimod b z (hbz_inf.symm ▸ hb_atom)
  rw [sup_comm] at hcov_zb
  have hazb : a ≤ z ⊔ b := by
    by_contra hna_zb
    have hzb_F : z ⊔ b ∈ F := mem_filter.mpr
      ⟨mem_univ _, le_trans hz.left le_sup_left, sup_le hz.right.left hby, hna_zb⟩
    exact hcov_zb.left.ne (hzmax (z ⊔ b) hzb_F hcov_zb.left.le)
  have hz_lt_za : z < z ⊔ a := lt_of_le_of_ne le_sup_left
    (fun h => hz.right.right (sup_eq_left.mp h.symm))
  have hza_eq_zb : z ⊔ a = z ⊔ b := hcov_zb.right (z ⊔ a) hz_lt_za (sup_le le_sup_left hazb)
  exact hnb_za (hza_eq_zb ▸ le_sup_right)

/-- Rota's strict Möbius sign-alternation theorem for finite geometric lattices. -/
theorem finPosetMoebius_geometric_sign_pos {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L)
    {x y : L} (hxy : x ≤ y) :
    0 < (-1 : ℤ) ^ (latRank y - latRank x) * finPosetMoebius x y := by
  have hspec := latRank_spec_and_submodular hL
  suffices h : ∀ (d : ℕ) (u v : L), u ≤ v → latRank v - latRank u = d →
      0 < (-1 : ℤ) ^ d * finPosetMoebius u v from h _ x y hxy rfl
  intro d
  induction d with
  | zero =>
    intro u v huv hd0
    have huv_eq : u = v := by
      by_contra hne
      have := upperSemimod_latRank_strictMono hL.upper_semimod (lt_of_le_of_ne huv hne)
      omega
    subst huv_eq
    rw [pow_zero, finPosetMoebius_apply]
    simp only [le_rfl, ↓reduceIte, mul_one, zero_lt_one]
  | succ k ih =>
    intro u v huv hd
    have huv_lt : u < v := lt_of_le_of_ne huv fun h => by
      subst h
      simp only [Nat.sub_self] at hd
      omega
    rcases exists_cover_le_of_lt huv_lt with ⟨a, hua_cov, hav⟩
    let I := {w : L // u ≤ w ∧ w ≤ v}
    let instLatI : Lattice I :=
      { sup := fun w₁ w₂ => ⟨w₁.val ⊔ w₂.val, le_trans w₁.property.left le_sup_left,
          sup_le w₁.property.right w₂.property.right⟩
        le_sup_left := fun _ _ => le_sup_left
        le_sup_right := fun _ _ => le_sup_right
        sup_le := fun _ _ _ h1 h2 => sup_le h1 h2
        inf := fun w₁ w₂ => ⟨w₁.val ⊓ w₂.val, le_inf w₁.property.left w₂.property.left,
          le_trans inf_le_left w₁.property.right⟩
        inf_le_left := fun _ _ => inf_le_left
        inf_le_right := fun _ _ => inf_le_right
        le_inf := fun _ _ _ h1 h2 => le_inf h1 h2 }
    let instBdI : BoundedOrder I :=
      { top := ⟨v, huv, le_rfl⟩
        le_top := fun w => w.property.right
        bot := ⟨u, le_rfl, huv⟩
        bot_le := fun w => w.property.left }
    let aI : I := ⟨a, hua_cov.left.le, hav⟩
    have hw := weisner_sum_join_eq_zero (L := I) (show (⊥ : I) < aI from hua_cov.left) (⊤ : I)
    let S : Finset L := univ.filter fun z : L => u ≤ z ∧ z < v ∧ z ⊔ a = v
    have hw_val : finPosetMoebius u v + ∑ z ∈ S, finPosetMoebius u z = 0 := by
      have hv_in : (⊤ : I) ∈ univ.filter (fun w : I => w ⊔ aI = ⊤) :=
        mem_filter.mpr ⟨mem_univ _, Subtype.ext (sup_eq_left.mpr hav)⟩
      rw [← add_sum_erase _ _ hv_in, finPosetMoebius_subtype_Icc (⊥ : I) (⊤ : I)] at hw
      have her_eq : ∑ w ∈ (univ.filter fun w : I => w ⊔ aI = ⊤).erase ⊤,
          finPosetMoebius (⊥ : I) w = ∑ z ∈ S, finPosetMoebius u z := by
        refine sum_bij (fun w _ => w.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          (fun w _ => finPosetMoebius_subtype_Icc (⊥ : I) w)
        · intro w hw_m
          have hjoin : w.val ⊔ a = v :=
            congrArg Subtype.val (mem_filter.mp (mem_erase.mp hw_m).right).right
          exact mem_filter.mpr ⟨mem_univ _, w.property.left,
            lt_of_le_of_ne w.property.right (fun h => (mem_erase.mp hw_m).left (Subtype.ext h)),
            hjoin⟩
        · intro z hzS
          have hz := (mem_filter.mp hzS).right
          exact ⟨⟨z, hz.left, hz.right.left.le⟩,
            mem_erase.mpr ⟨fun h => hz.right.left.ne (congrArg Subtype.val h),
              mem_filter.mpr ⟨mem_univ _, Subtype.ext hz.right.right⟩⟩, rfl⟩
      rwa [her_eq] at hw
    have hmu_eq : (-1 : ℤ) ^ (k + 1) * finPosetMoebius u v =
        ∑ z ∈ S, (-1 : ℤ) ^ k * finPosetMoebius u z := by
      rw [eq_neg_of_add_eq_zero_left hw_val, pow_succ, ← mul_sum]
      ring
    rw [hmu_eq]
    rcases exists_maximal_not_le_join_eq hL hua_cov.left.le hav
        (fun hau => hua_cov.left.not_ge hau) with ⟨z₀, hz₀u, hz₀v, _, hz₀join⟩
    refine Finset.sum_pos (fun z hzS => ?_)
      ⟨z₀, mem_filter.mpr ⟨mem_univ z₀, hz₀u, hz₀v, hz₀join⟩⟩
    have hz := (mem_filter.mp hzS).right
    have hnaz : ¬ a ≤ z := fun haz =>
      hz.right.left.ne ((sup_eq_left.mpr haz).symm.trans hz.right.right)
    have haz_inf : a ⊓ z = u := by
      by_contra hne_u
      exact hnaz (inf_eq_left.mp (hua_cov.right _
        (lt_of_le_of_ne (le_inf hua_cov.left.le hz.left) (Ne.symm hne_u)) inf_le_left))
    have hcov_zv : IsPosetCover z v := by
      have hc := hL.upper_semimod a z (haz_inf.symm ▸ hua_cov)
      rwa [sup_comm, hz.right.right] at hc
    have hrz : latRank v = latRank z + 1 := (hspec.right.left z v).mp hcov_zv |>.right
    have hru_le_rz : latRank u ≤ latRank z := upperSemimod_latRank_mono hL.upper_semimod hz.left
    exact ih u z hz.left (by omega)

/-- Whitney numbers of the second kind `W_k(L) = #{x : L | latRank x = k}`. -/
@[expose] def whitneySnd (L : Type u) [PartialOrder L] [Fintype L] [DecidableEq L]
    [DecidableLT L] (k : ℕ) : ℕ :=
  #(univ.filter fun x : L => latRank x = k)

private theorem card_filter_latRank_le {L : Type u} [PartialOrder L] [Fintype L]
    [DecidableEq L] [DecidableLT L] (k : ℕ) :
    Fintype.card {x : L // latRank x ≤ k} = ∑ i ∈ range (k + 1), whitneySnd L i := by
  rw [Fintype.card_subtype]
  dsimp only [whitneySnd]
  rw [← card_biUnion (fun i _ j _ hij => disjoint_left.mpr fun x hxi hxj =>
    hij ((mem_filter.mp hxi).right.symm.trans (mem_filter.mp hxj).right))]
  refine congrArg Finset.card ?_
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
  exact ⟨fun h => ⟨latRank x, Nat.lt_succ_of_le h, rfl⟩,
    fun ⟨i, hi, hxi⟩ => hxi ▸ Nat.le_of_lt_succ hi⟩

private theorem card_filter_latRank_ge {L : Type u} [PartialOrder L] [Fintype L]
    [DecidableEq L] [DecidableLT L] {r k : ℕ} (hk : k ≤ r) (hle_r : ∀ x : L, latRank x ≤ r) :
    Fintype.card {y : L // r - k ≤ latRank y} = ∑ j ∈ range (k + 1), whitneySnd L (r - j) := by
  rw [Fintype.card_subtype]
  dsimp only [whitneySnd]
  rw [← card_biUnion (fun i hi j hj hij => disjoint_left.mpr fun x hxi hxj => by
    have h1 : latRank x = r - i := (mem_filter.mp hxi).right
    have h2 : latRank x = r - j := (mem_filter.mp hxj).right
    have hi' : i < k + 1 := mem_range.mp hi
    have hj' : j < k + 1 := mem_range.mp hj
    omega)]
  refine congrArg Finset.card ?_
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
  have hxr := hle_r x
  exact ⟨fun h => ⟨r - latRank x, by omega, by omega⟩, fun ⟨j, hj, hxj⟩ => by omega⟩

/-- Dowling–Wilson top-heavy Whitney-number inequality for finite geometric lattices. -/
theorem dowling_wilson_top_heavy {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L)
    {k : ℕ} (hk : k ≤ latRank (⊤ : L)) :
    ∑ i ∈ range (k + 1), whitneySnd L i ≤
      ∑ j ∈ range (k + 1), whitneySnd L (latRank (⊤ : L) - j) := by
  have hspec := latRank_spec_and_submodular hL
  let r := latRank (⊤ : L)
  let Low := {x : L // latRank x ≤ k}
  let High := {y : L // r - k ≤ latRank y}
  let Φ : (Low → ℚ) →ₗ[ℚ] (High → ℚ) :=
    { toFun := fun f₀ y => ∑ x : Low, if x.val ≤ y.val then f₀ x else 0
      map_add' := fun f₁ f₂ => funext fun y => by
        dsimp only [Pi.add_apply]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun x _ => by by_cases hxy : x.val ≤ y.val <;> simp [hxy]
      map_smul' := fun c f₀ => funext fun y => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun x _ => by by_cases hxy : x.val ≤ y.val <;> simp [hxy] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f₀ hf₀
    have hf₀_zero : Φ f₀ = 0 := LinearMap.mem_ker.mp hf₀
    let f : L → ℚ := fun a => if ha : latRank a ≤ k then f₀ ⟨a, ha⟩ else 0
    let g : L → ℚ := fun z => ∑ a ∈ univ.filter (fun a : L => a ≤ z), f a
    let h : L → ℚ := fun z => (finPosetMoebius z (⊤ : L) : ℚ) * g z
    have hg_high (z : L) (hz : r - k ≤ latRank z) : g z = 0 := by
      have hval := congrFun hf₀_zero ⟨z, hz⟩
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hval
      rw [← hval]
      have hsub_eq : ∑ x : Low, (if x.val ≤ z then f₀ x else 0) =
          ∑ a ∈ univ.filter (fun a : L => latRank a ≤ k ∧ a ≤ z), f a := by
        rw [← sum_filter]
        refine sum_bij (fun x _ => x.val) (fun x hx => mem_filter.mpr
          ⟨mem_univ _, x.property, (mem_filter.mp hx).right⟩) (fun _ _ _ _ he => Subtype.ext he)
          (fun a ha => ⟨⟨a, (mem_filter.mp ha).right.left⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).right.right⟩, rfl⟩)
          fun x _ => by simp only [f, x.property, ↓reduceDIte, Subtype.eta]
      rw [hsub_eq]
      exact (sum_subset (fun a ha => mem_filter.mpr ⟨mem_univ a, (mem_filter.mp ha).right.right⟩)
        fun a haz hnot => by
          have hnk : ¬ latRank a ≤ k := fun hlk =>
            hnot (mem_filter.mpr ⟨mem_univ a, hlk, (mem_filter.mp haz).right⟩)
          simp only [f, hnk, ↓reduceDIte]).symm
    have hsum_h (b : L) : (0 : ℚ) = ∑ z ∈ univ.filter (fun z : L => b ≤ z), h z := by
      by_cases hb_hi : r - k ≤ latRank b
      · exact (sum_eq_zero fun z hz => by
          have := upperSemimod_latRank_mono hL.upper_semimod (mem_filter.mp hz).right
          simp only [h, hg_high z (by omega), mul_zero]).symm
      · have hswap : ∑ z ∈ univ.filter (fun z : L => b ≤ z), h z =
            ∑ a ∈ univ.filter (fun a : L => a ⊔ b = ⊤), f a := by
          simp only [h, g, mul_sum, sum_filter, mul_ite, mul_zero]
          have hpush :
              (∑ z : L, if b ≤ z then
                  ∑ a : L, if a ≤ z then (finPosetMoebius z (⊤ : L) : ℚ) * f a else 0 else 0) =
              ∑ z : L, ∑ a : L, if b ≤ z then
                  (if a ≤ z then (finPosetMoebius z (⊤ : L) : ℚ) * f a else 0) else 0 :=
            sum_congr rfl fun z _ => by split_ifs <;> simp
          rw [hpush, sum_comm]
          have hterm (a : L) :
              (∑ z : L, if b ≤ z then
                  if a ≤ z then (finPosetMoebius z (⊤ : L) : ℚ) * f a else 0 else 0) =
                if a ⊔ b = ⊤ then f a else 0 := by
            have heq : (∑ z : L, if b ≤ z then
                if a ≤ z then (finPosetMoebius z (⊤ : L) : ℚ) * f a else 0 else 0) =
                (∑ z ∈ univ.filter (fun z : L => a ⊔ b ≤ z ∧ z ≤ (⊤ : L)),
                  (finPosetMoebius z (⊤ : L) : ℚ)) * f a := by
              rw [sum_mul, sum_filter]
              exact sum_congr rfl fun z _ => by
                by_cases hbz : b ≤ z <;> by_cases haz : a ≤ z <;> simp [hbz, haz, sup_le_iff]
            rw [heq, ← Int.cast_sum,
              (sum_finPosetMoebius_left_and_right (le_top : a ⊔ b ≤ ⊤)).right]
            by_cases hab : a ⊔ b = ⊤ <;> simp [hab]
          simp_rw [hterm]
        rw [hswap]
        refine (sum_eq_zero fun a ha => ?_).symm
        have hsub := hspec.right.right a b
        rw [(mem_filter.mp ha).right] at hsub
        simp only [f, show ¬ latRank a ≤ k by omega, ↓reduceDIte]
    have hh_zero (z : L) : h z = 0 := by
      simpa only [smul_zero, sum_const_zero] using
        (moebius_inversion_right h (fun _ => 0)).mp hsum_h z
    have hg_zero (z : L) : (0 : ℚ) = ∑ a ∈ univ.filter (fun a : L => a ≤ z), f a := by
      have hpos := finPosetMoebius_geometric_sign_pos hL (le_top : z ≤ ⊤)
      have hmu_ne : (finPosetMoebius z (⊤ : L) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => by
        rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
      exact ((mul_eq_zero.mp (hh_zero z)).resolve_left hmu_ne).symm
    have hf_zero (a : L) : f a = 0 := by
      simpa only [smul_zero, sum_const_zero] using
        (moebius_inversion_left f (fun _ => 0)).mp hg_zero a
    ext x
    simpa only [f, x.property, ↓reduceDIte, Subtype.eta, Pi.zero_apply] using hf_zero x.val
  have hdim := (LinearMap.range Φ).finrank_le
  rw [LinearMap.finrank_range_of_inj hΦ_inj, Module.finrank_fintype_fun_eq_card ℚ,
    Module.finrank_fintype_fun_eq_card ℚ, card_filter_latRank_le k,
    card_filter_latRank_ge hk fun x => upperSemimod_latRank_mono hL.upper_semimod le_top] at hdim
  exact hdim

private theorem isFinGeometricLattice_orderDual_of_modular {L : Type u} [Lattice L]
    [BoundedOrder L] [Fintype L] [DecidableEq L] [DecidableLE L] [DecidableLT L]
    (hL : IsFinGeometricLattice L)
    (hmod : ∀ x y : L, latRank (x ⊔ y) + latRank (x ⊓ y) = latRank x + latRank y) :
    IsFinGeometricLattice Lᵒᵈ := by
  have hspec := latRank_spec_and_submodular hL
  refine ⟨fun u => ?_, fun u v hcov => ?_⟩
  · let x : L := OrderDual.ofDual u
    change x = (univ.filter fun a : Lᵒᵈ =>
      IsPosetCover (⊥ : Lᵒᵈ) a ∧ a ≤ OrderDual.toDual x).inf (fun a => OrderDual.ofDual a)
    set m := (univ.filter fun a : Lᵒᵈ =>
      IsPosetCover (⊥ : Lᵒᵈ) a ∧ a ≤ OrderDual.toDual x).inf (fun a => OrderDual.ofDual a)
    have hxm : x ≤ m := Finset.le_inf fun a ha => (mem_filter.mp ha).right.right
    apply le_antisymm hxm
    by_contra hnmx
    have hatom : ∃ b : L, IsPosetCover ⊥ b ∧ b ≤ m ∧ ¬ b ≤ x := by
      by_contra hno
      apply hnmx
      conv_lhs => rw [hL.atomistic m]
      refine Finset.sup_le fun b hb => ?_
      have hbp := (mem_filter.mp hb).right
      by_contra hnbx
      exact hno ⟨b, hbp.left, hbp.right, hnbx⟩
    rcases hatom with ⟨b, hb_atom, hbm, hnbx⟩
    let F := univ.filter fun w : L => x ≤ w ∧ ¬ b ≤ w
    rcases exists_maximal_mem (S := F) ⟨x, mem_filter.mpr ⟨mem_univ x, le_rfl, hnbx⟩⟩ with
      ⟨c, hcF, hcmax⟩
    have hc := (mem_filter.mp hcF).right
    have hcb_top : c ⊔ b = ⊤ := by
      by_contra hne_top
      have hat2 : ∃ d : L, IsPosetCover ⊥ d ∧ ¬ d ≤ c ⊔ b := by
        by_contra hno2
        apply hne_top
        apply top_unique
        conv_lhs => rw [hL.atomistic (⊤ : L)]
        refine Finset.sup_le fun d hd => ?_
        by_contra hnd
        exact hno2 ⟨d, (mem_filter.mp hd).right.left, hnd⟩
      rcases hat2 with ⟨d, hd_atom, hnd_cb⟩
      have hdc_inf : d ⊓ c = ⊥ := by
        by_contra hne0
        exact hnd_cb (le_trans (inf_eq_left.mp (hd_atom.right _
          (lt_of_le_of_ne bot_le (Ne.symm hne0)) inf_le_left)) le_sup_left)
      have hcov_cd : IsPosetCover c (c ⊔ d) := by
        rw [sup_comm]
        exact hL.upper_semimod d c (hdc_inf.symm ▸ hd_atom)
      have hbcd : b ≤ c ⊔ d := by
        by_contra hnb_cd
        exact hcov_cd.left.ne (hcmax (c ⊔ d)
          (mem_filter.mpr ⟨mem_univ _, le_trans hc.left le_sup_left, hnb_cd⟩) hcov_cd.left.le)
      have hcb_eq_cd := hcov_cd.right (c ⊔ b)
        (lt_of_le_of_ne le_sup_left fun h => hc.right (sup_eq_left.mp h.symm))
        (sup_le le_sup_left hbcd)
      exact hnd_cb (hcb_eq_cd ▸ le_sup_right)
    have hbc_inf : b ⊓ c = ⊥ := by
      by_contra hne0
      exact hc.right (inf_eq_left.mp (hb_atom.right _
        (lt_of_le_of_ne bot_le (Ne.symm hne0)) inf_le_left))
    have hcov_ctop : IsPosetCover c (⊤ : L) := by
      have h1 := hL.upper_semimod b c (hbc_inf.symm ▸ hb_atom)
      rwa [sup_comm, hcb_top] at h1
    have hc_dual_cov : IsPosetCover (⊥ : Lᵒᵈ) (OrderDual.toDual c) :=
      ⟨hcov_ctop.left, fun z hbz hzc => by
        by_contra hne_zc
        exact hbz.ne (hcov_ctop.right _
          (lt_of_le_of_ne hzc fun h => hne_zc (OrderDual.ofDual.injective h.symm)) le_top).symm⟩
    have hmc : m ≤ c := Finset.inf_le (f := fun a : Lᵒᵈ => OrderDual.ofDual a)
      (mem_filter.mpr ⟨mem_univ _, hc_dual_cov, hc.left⟩)
    exact hc.right (le_trans hbm hmc)
  · let a : L := OrderDual.ofDual u
    let b : L := OrderDual.ofDual v
    have hcov_L : IsPosetCover a (a ⊔ b) :=
      ⟨hcov.left, fun z haz hzab => by
        by_contra hne_z
        have hlt_dual : (u ⊓ v : Lᵒᵈ) < OrderDual.toDual z :=
          lt_of_le_of_ne hzab fun h => hne_z (OrderDual.toDual.injective h).symm
        exact haz.ne (congrArg OrderDual.ofDual (hcov.right _ hlt_dual haz.le)).symm⟩
    have hr_sup : latRank (a ⊔ b) = latRank a + 1 := (hspec.right.left a (a ⊔ b)).mp hcov_L |>.right
    have hm := hmod a b
    have hcov_inf : IsPosetCover (a ⊓ b) b :=
      (hspec.right.left (a ⊓ b) b).mpr ⟨inf_le_right, by omega⟩
    refine ⟨hcov_inf.left, fun z hvz hzub => by
      by_contra hne_z
      have hlt_L : a ⊓ b < OrderDual.ofDual z :=
        lt_of_le_of_ne hzub fun h => hne_z (OrderDual.ofDual.injective h.symm)
      exact hvz.ne (OrderDual.ofDual.injective (hcov_inf.right _ hlt_L hvz.le).symm)⟩

/-- Exact Whitney-number symmetry `W_k = W_{r - k}` for modular finite geometric lattices. -/
theorem whitneySnd_symm_of_modular {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L)
    (hmod : ∀ x y : L, latRank (x ⊔ y) + latRank (x ⊓ y) = latRank x + latRank y)
    {k : ℕ} (hk : k ≤ latRank (⊤ : L)) :
    whitneySnd L k = whitneySnd L (latRank (⊤ : L) - k) := by
  have hspec := latRank_spec_and_submodular hL
  let r := latRank (⊤ : L)
  have hdual_geom := isFinGeometricLattice_orderDual_of_modular hL hmod
  have hrank_dual (x : L) : latRank (OrderDual.toDual x) = r - latRank x := by
    rcases upperSemimod_rank_add_dist hL.upper_semimod (le_top : x ≤ ⊤) with ⟨d, c, hc, hr_top⟩
    let c' : Fin (d + 1) → Lᵒᵈ := fun i => OrderDual.toDual (c i.rev)
    have hc' : IsCoverChain (⊥ : Lᵒᵈ) (OrderDual.toDual x) c' := by
      refine ⟨?_, ?_, fun i => ?_⟩
      · simp only [c', Fin.rev_zero, hc.right.left]
        rfl
      · simp only [c', Fin.rev_last, hc.left]
      · simp only [c', Fin.rev_castSucc, Fin.rev_succ]
        have hcov_i := hc.right.right i.rev
        refine ⟨hcov_i.left, fun z h1 h2 => by
          by_contra hne_z
          have hlt_L : c i.rev.castSucc < OrderDual.ofDual z :=
            lt_of_le_of_ne h2 fun h => hne_z (OrderDual.ofDual.injective h.symm)
          exact h1.ne (OrderDual.ofDual.injective (hcov_i.right _ hlt_L h1.le).symm)⟩
    rw [latRank_eq_of_isCoverChain hdual_geom.upper_semimod hc']
    change d = latRank (⊤ : L) - latRank x
    omega
  have hW_dual (j : ℕ) (hj : j ≤ r) : whitneySnd Lᵒᵈ j = whitneySnd L (r - j) := by
    dsimp only [whitneySnd]
    refine card_bij (fun u _ => OrderDual.ofDual u) (fun u hu => ?_)
      (fun _ _ _ _ h => OrderDual.ofDual.injective h) fun x hx => ?_
    · have hru' : r - latRank (OrderDual.ofDual u) = j :=
        (hrank_dual (OrderDual.ofDual u)).symm.trans (mem_filter.mp hu).right
      have hle_r : latRank (OrderDual.ofDual u) ≤ r :=
        upperSemimod_latRank_mono hL.upper_semimod le_top
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    · have hrx : latRank x = r - j := (mem_filter.mp hx).right
      exact ⟨OrderDual.toDual x, mem_filter.mpr ⟨mem_univ _, by rw [hrank_dual x, hrx]; omega⟩, rfl⟩
  have hsum_eq (m : ℕ) (hm : m ≤ r) :
      ∑ i ∈ range (m + 1), whitneySnd L i = ∑ j ∈ range (m + 1), whitneySnd L (r - j) := by
    apply le_antisymm (dowling_wilson_top_heavy hL hm)
    have hr_dual_top : latRank (⊤ : Lᵒᵈ) = r := by
      change latRank (OrderDual.toDual (⊥ : L)) = r
      rw [hrank_dual ⊥, hspec.left, Nat.sub_zero]
    have hdw_dual := dowling_wilson_top_heavy hdual_geom (k := m) (hr_dual_top.symm ▸ hm)
    rw [hr_dual_top] at hdw_dual
    have hlhs : ∑ i ∈ range (m + 1), whitneySnd Lᵒᵈ i =
        ∑ i ∈ range (m + 1), whitneySnd L (r - i) :=
      sum_congr rfl fun i hi => hW_dual i (le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hm)
    have hrhs : ∑ j ∈ range (m + 1), whitneySnd Lᵒᵈ (r - j) =
        ∑ j ∈ range (m + 1), whitneySnd L j := sum_congr rfl fun j hj => by
      have hj_le : j ≤ r := le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) hm
      rw [hW_dual (r - j) (Nat.sub_le r j), Nat.sub_sub_self hj_le]
    rwa [hlhs, hrhs] at hdw_dual
  cases k with
  | zero =>
    have h0 := hsum_eq 0 (Nat.zero_le r)
    dsimp only [r] at h0
    simpa only [Nat.zero_add, range_one, sum_singleton, Nat.sub_zero] using h0
  | succ k' =>
    have h1 := hsum_eq (k' + 1) hk
    have h2 := hsum_eq k' (Nat.le_of_succ_le hk)
    rw [sum_range_succ _ (k' + 1), sum_range_succ _ (k' + 1), h2] at h1
    exact Nat.add_left_cancel h1

private theorem whitneySnd_zero_and_top {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L) :
    whitneySnd L 0 = 1 ∧ whitneySnd L (latRank (⊤ : L)) = 1 := by
  have hspec := latRank_spec_and_submodular hL
  refine ⟨?_, ?_⟩
  · have hset : univ.filter (fun x : L => latRank x = 0) = {(⊥ : L)} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hx0 => ?_, fun h => h ▸ hspec.left⟩
      by_contra hne
      have hpos := upperSemimod_latRank_strictMono hL.upper_semimod
        (lt_of_le_of_ne bot_le (Ne.symm hne))
      rw [hspec.left, hx0] at hpos
      exact lt_irrefl 0 hpos
    dsimp only [whitneySnd]
    rw [hset, card_singleton]
  · have hset : univ.filter (fun x : L => latRank x = latRank (⊤ : L)) = {(⊤ : L)} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hxt => ?_, fun h => congrArg latRank h⟩
      by_contra hne
      have hlt := upperSemimod_latRank_strictMono hL.upper_semimod (lt_of_le_of_ne le_top hne)
      rw [hxt] at hlt
      exact lt_irrefl _ hlt
    dsimp only [whitneySnd]
    rw [hset, card_singleton]

private structure TruncGeom {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (_hL : IsFinGeometricLattice L) (k : ℕ) where
  val : L
  prop : latRank val ≤ k ∨ val = ⊤

private theorem TruncGeom.ext_val {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] {hL : IsFinGeometricLattice L} {k : ℕ}
    {u v : TruncGeom hL k} (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl

private instance instDecidableEqTruncGeom {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L) (k : ℕ) :
    DecidableEq (TruncGeom hL k) :=
  fun u v => decidable_of_iff (u.val = v.val) ⟨TruncGeom.ext_val, congrArg TruncGeom.val⟩

private instance instFintypeTruncGeom {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L) (k : ℕ) :
    Fintype (TruncGeom hL k) :=
  Fintype.ofEquiv {x : L // latRank x ≤ k ∨ x = ⊤}
    { toFun := fun x => ⟨x.val, x.property⟩
      invFun := fun u => ⟨u.val, u.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private instance instLatticeTruncGeom {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L) (k : ℕ) :
    Lattice (TruncGeom hL k) where
  le u v := u.val ≤ v.val
  le_refl u := le_refl u.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := TruncGeom.ext_val (le_antisymm h1 h2)
  sup u v :=
    if h : latRank (u.val ⊔ v.val) ≤ k then ⟨u.val ⊔ v.val, Or.inl h⟩
    else ⟨⊤, Or.inr rfl⟩
  le_sup_left u v := by
    by_cases h : latRank (u.val ⊔ v.val) ≤ k
    · simp only [h, ↓reduceDIte]
      exact le_sup_left
    · simp only [h, ↓reduceDIte]
      exact le_top
  le_sup_right u v := by
    by_cases h : latRank (u.val ⊔ v.val) ≤ k
    · simp only [h, ↓reduceDIte]
      exact le_sup_right
    · simp only [h, ↓reduceDIte]
      exact le_top
  sup_le u v w huw hvw := by
    by_cases h : latRank (u.val ⊔ v.val) ≤ k
    · simp only [h, ↓reduceDIte]
      exact sup_le huw hvw
    · simp only [h, ↓reduceDIte]
      rcases w.prop with hwk | hwtop
      · have hle := upperSemimod_latRank_mono hL.upper_semimod (sup_le huw hvw)
        exact False.elim (h (le_trans hle hwk))
      · exact le_of_eq hwtop.symm
  inf u v := ⟨u.val ⊓ v.val, by
    rcases u.prop with huk | hutop
    · exact Or.inl (le_trans (upperSemimod_latRank_mono hL.upper_semimod inf_le_left) huk)
    · rcases v.prop with hvk | hvtop
      · exact Or.inl (le_trans (upperSemimod_latRank_mono hL.upper_semimod inf_le_right) hvk)
      · exact Or.inr (by rw [hutop, hvtop, top_inf_eq])⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2

private instance instBoundedOrderTruncGeom {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L) (k : ℕ) :
    BoundedOrder (TruncGeom hL k) where
  top := ⟨⊤, Or.inr rfl⟩
  le_top _ := le_top
  bot := ⟨⊥, Or.inl (by rw [(latRank_spec_and_submodular hL).left]; exact Nat.zero_le k)⟩
  bot_le _ := bot_le

private instance instDecidableLETruncGeom {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L) (k : ℕ) :
    DecidableLE (TruncGeom hL k) :=
  fun u v => inferInstanceAs (Decidable (u.val ≤ v.val))

private instance instDecidableLTTruncGeom {L : Type u} [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L) (k : ℕ) :
    DecidableLT (TruncGeom hL k) :=
  fun u v => inferInstanceAs (Decidable (u.val ≤ v.val ∧ ¬ v.val ≤ u.val))

private theorem truncGeom_cover_and_isGeometric {L : Type u} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 1 ≤ latRank (⊤ : L)) :
    (∀ u : TruncGeom hL k, u ≠ ⊤ ↔ latRank u.val ≤ k) ∧
      (∀ u v : TruncGeom hL k, IsPosetCover u v ↔
        (latRank u.val < k ∧ IsPosetCover u.val v.val) ∨ (latRank u.val = k ∧ v = ⊤)) ∧
      IsFinGeometricLattice (TruncGeom hL k) := by
  have hspec := latRank_spec_and_submodular hL
  have hprop_iff (u : TruncGeom hL k) : u ≠ ⊤ ↔ latRank u.val ≤ k :=
    ⟨fun hne => u.prop.resolve_right fun h => hne (TruncGeom.ext_val h),
     fun hle htop => by have hut : u.val = ⊤ := congrArg TruncGeom.val htop; rw [hut] at hle; omega⟩
  have hlt_iff (u v : TruncGeom hL k) : u < v ↔ u.val < v.val :=
    ⟨fun h => lt_of_le_of_ne h.le fun he => h.ne (TruncGeom.ext_val he),
     fun h => lt_of_le_of_ne h.le fun he => h.ne (congrArg TruncGeom.val he)⟩
  have hcov_trunc (u v : TruncGeom hL k) :
      IsPosetCover u v ↔
        (latRank u.val < k ∧ IsPosetCover u.val v.val) ∨ (latRank u.val = k ∧ v = ⊤) := by
    refine ⟨fun ⟨huv, hmax⟩ => ?_, fun h => ?_⟩
    · have hu_ne : u ≠ ⊤ := fun h => huv.ne (h.trans (top_unique (h ▸ huv.le)).symm)
      have huk : latRank u.val ≤ k := (hprop_iff u).mp hu_ne
      by_cases hlt_k : latRank u.val < k
      · left
        rcases exists_cover_le_of_lt ((hlt_iff u v).mp huv) with ⟨z, huz_cov, hzv⟩
        have hrz : latRank z = latRank u.val + 1 := (hspec.right.left u.val z).mp huz_cov |>.right
        let zT : TruncGeom hL k := ⟨z, Or.inl (by omega)⟩
        exact ⟨hlt_k,
          congrArg TruncGeom.val (hmax zT ((hlt_iff u zT).mpr huz_cov.left) hzv) ▸ huz_cov⟩
      · right
        refine ⟨by omega, ?_⟩
        by_contra hv_ne
        have hvk : latRank v.val ≤ k := (hprop_iff v).mp hv_ne
        have hlt_r := upperSemimod_latRank_strictMono hL.upper_semimod ((hlt_iff u v).mp huv)
        omega
    · rcases h with ⟨_, hcov_L⟩ | ⟨heq_k, rfl⟩
      · exact ⟨(hlt_iff u v).mpr hcov_L.left, fun z huz hzv =>
          TruncGeom.ext_val (hcov_L.right z.val ((hlt_iff u z).mp huz) hzv)⟩
      · refine ⟨lt_of_le_of_ne le_top ((hprop_iff u).mpr (le_of_eq heq_k)), fun z huz _ => ?_⟩
        by_contra hz_ne
        have hzk : latRank z.val ≤ k := (hprop_iff z).mp hz_ne
        have hlt_r := upperSemimod_latRank_strictMono hL.upper_semimod ((hlt_iff u z).mp huz)
        omega
  refine ⟨hprop_iff, hcov_trunc, ⟨fun u => ?_, fun u v hcov => ?_⟩⟩
  · let S := univ.filter fun a : TruncGeom hL k => IsPosetCover ⊥ a ∧ a ≤ u
    apply le_antisymm ?_ (Finset.sup_le fun a ha => (mem_filter.mp ha).right.right)
    change u.val ≤ (S.sup id).val
    conv_lhs => rw [hL.atomistic u.val]
    refine Finset.sup_le fun b hb => ?_
    have hbp := (mem_filter.mp hb).right
    have hrb : latRank b = 1 := by rw [(hspec.right.left ⊥ b).mp hbp.left |>.right, hspec.left]
    let bT : TruncGeom hL k := ⟨b, Or.inl (hrb ▸ hk1)⟩
    have hbT_cov : IsPosetCover (⊥ : TruncGeom hL k) bT :=
      (hcov_trunc ⊥ bT).mpr
        (Or.inl ⟨by change latRank (⊥ : L) < k; rw [hspec.left]; omega, hbp.left⟩)
    exact Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_univ bT, hbT_cov, hbp.right⟩)
  · rw [hcov_trunc] at hcov ⊢
    rcases hcov with ⟨_, hcov_L⟩ | ⟨heq_inf, hu_top⟩
    · have hcov_sup_L : IsPosetCover v.val (u.val ⊔ v.val) := hL.upper_semimod u.val v.val hcov_L
      have hv_ne : v ≠ ⊤ := fun h => hcov_L.left.ne (by subst h; exact inf_top_eq u.val)
      have hvk : latRank v.val ≤ k := (hprop_iff v).mp hv_ne
      have hr_sup : latRank (u.val ⊔ v.val) = latRank v.val + 1 :=
        (hspec.right.left v.val (u.val ⊔ v.val)).mp hcov_sup_L |>.right
      by_cases hv_lt : latRank v.val < k
      · left
        have hsup_le_k : latRank (u.val ⊔ v.val) ≤ k := by omega
        have hsup_val : (u ⊔ v).val = u.val ⊔ v.val := by
          change (if h : latRank (u.val ⊔ v.val) ≤ k
            then (⟨u.val ⊔ v.val, Or.inl h⟩ : TruncGeom hL k) else ⟨⊤, Or.inr rfl⟩).val = _
          simp only [hsup_le_k, ↓reduceDIte]
        exact ⟨hv_lt, hsup_val.symm ▸ hcov_sup_L⟩
      · right
        have hsup_not_le : ¬ latRank (u.val ⊔ v.val) ≤ k := by omega
        have hsup_top : u ⊔ v = ⊤ := by
          change (if h : latRank (u.val ⊔ v.val) ≤ k
            then (⟨u.val ⊔ v.val, Or.inl h⟩ : TruncGeom hL k) else ⟨⊤, Or.inr rfl⟩) = ⊤
          simp only [hsup_not_le, ↓reduceDIte]
          rfl
        exact ⟨by omega, hsup_top⟩
    · subst hu_top
      exact Or.inr ⟨(top_inf_eq v.val) ▸ heq_inf, top_sup_eq v⟩

private theorem truncGeom_isGeometric_and_whitney {L : Type u} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 1 ≤ latRank (⊤ : L)) :
    IsFinGeometricLattice (TruncGeom hL k) ∧
      latRank (⊤ : TruncGeom hL k) = k + 1 ∧
      whitneySnd (TruncGeom hL k) 1 = whitneySnd L 1 ∧
      whitneySnd (TruncGeom hL k) k = whitneySnd L k := by
  rcases truncGeom_cover_and_isGeometric hL hk1 hkr with ⟨hprop_iff, hcov_trunc, hgeom⟩
  have hspecT := latRank_spec_and_submodular hgeom
  have hrank_le_k (u : TruncGeom hL k) (huk : latRank u.val ≤ k) : latRank u = latRank u.val := by
    rcases (upperSemimod_coverChain_exists_unique hL.upper_semimod (bot_le : ⊥ ≤ u.val)).left with
      ⟨m, c, hc⟩
    have hm_eq : latRank u.val = m := latRank_eq_of_isCoverChain hL.upper_semimod hc
    have hci_le (i : Fin (m + 1)) : latRank (c i) ≤ k := by
      by_cases hil : i = Fin.last m
      · exact (hil ▸ hc.right.left) ▸ huk
      · have hlt := isCoverChain_strictMono hc (lt_of_le_of_ne (Fin.le_last i) hil)
        rw [hc.right.left] at hlt
        exact le_trans (upperSemimod_latRank_mono hL.upper_semimod hlt.le) huk
    let cT : Fin (m + 1) → TruncGeom hL k := fun i => ⟨c i, Or.inl (hci_le i)⟩
    have hcT : IsCoverChain (⊥ : TruncGeom hL k) u cT := by
      refine ⟨TruncGeom.ext_val hc.left, TruncGeom.ext_val hc.right.left, fun i => ?_⟩
      rw [hcov_trunc]
      left
      have hcov_i := hc.right.right i
      have hlt_s := upperSemimod_latRank_strictMono hL.upper_semimod hcov_i.left
      have hs_le := hci_le i.succ
      exact ⟨by dsimp only [cT]; omega, hcov_i⟩
    rw [latRank_eq_of_isCoverChain hgeom.upper_semimod hcT, hm_eq]
  have hex_k : ∃ w : L, latRank w = k := by
    rcases (upperSemimod_coverChain_exists_unique hL.upper_semimod (bot_le : (⊥ : L) ≤ ⊤)).left with
      ⟨r, c, hc⟩
    have hr_eq : latRank (⊤ : L) = r := latRank_eq_of_isCoverChain hL.upper_semimod hc
    let idx : Fin (r + 1) := ⟨k, by omega⟩
    let cPre : Fin (k + 1) → L := fun i => c ⟨i.val, by omega⟩
    exact ⟨c idx, latRank_eq_of_isCoverChain hL.upper_semimod (c := cPre)
      ⟨hc.left, rfl, fun i => hc.right.right ⟨i.val, by omega⟩⟩⟩
  have hrank_topT : latRank (⊤ : TruncGeom hL k) = k + 1 := by
    rcases hex_k with ⟨w, hwk⟩
    let wT : TruncGeom hL k := ⟨w, Or.inl (le_of_eq hwk)⟩
    have hcov_wT : IsPosetCover wT (⊤ : TruncGeom hL k) :=
      (hcov_trunc wT ⊤).mpr (Or.inr ⟨hwk, rfl⟩)
    rw [(hspecT.right.left wT ⊤).mp hcov_wT |>.right, hrank_le_k wT (le_of_eq hwk), hwk]
  have hW_eq (j : ℕ) (hjk : j ≤ k) : whitneySnd (TruncGeom hL k) j = whitneySnd L j := by
    dsimp only [whitneySnd]
    refine card_bij (fun u _ => u.val) (fun u hu => ?_)
      (fun _ _ _ _ h => TruncGeom.ext_val h) fun x hx => ?_
    · have hru : latRank u = j := (mem_filter.mp hu).right
      have huk : latRank u.val ≤ k :=
        (hprop_iff u).mp fun h => by rw [h, hrank_topT] at hru; omega
      rw [hrank_le_k u huk] at hru
      exact mem_filter.mpr ⟨mem_univ _, hru⟩
    · have hrx : latRank x = j := (mem_filter.mp hx).right
      have hxk : latRank x ≤ k := hrx ▸ hjk
      exact ⟨⟨x, Or.inl hxk⟩, mem_filter.mpr ⟨mem_univ _, by rw [hrank_le_k _ hxk, hrx]⟩, rfl⟩
  exact ⟨hgeom, hrank_topT, hW_eq 1 hk1, hW_eq k le_rfl⟩

/-- Greene's generalized de Bruijn–Erdős atom-coatom inequality and truncation bound. -/
theorem greene_atoms_le_coatoms_and_whitneySnd {L : Type u} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableLE L] [DecidableLT L] (hL : IsFinGeometricLattice L) :
    (1 ≤ latRank (⊤ : L) → whitneySnd L 1 ≤ whitneySnd L (latRank (⊤ : L) - 1)) ∧
    (∀ k : ℕ, 1 ≤ k → k + 1 ≤ latRank (⊤ : L) → whitneySnd L 1 ≤ whitneySnd L k) := by
  have h1 : ∀ {M : Type u} [Lattice M] [BoundedOrder M] [Fintype M]
      [DecidableEq M] [DecidableLE M] [DecidableLT M],
      IsFinGeometricLattice M → 1 ≤ latRank (⊤ : M) →
      whitneySnd M 1 ≤ whitneySnd M (latRank (⊤ : M) - 1) := by
    intro M _ _ _ _ _ _ hM hr1
    have hdw := dowling_wilson_top_heavy hM (k := 1) hr1
    have h0t := whitneySnd_zero_and_top hM
    rw [sum_range_succ, range_one, sum_singleton, sum_range_succ, range_one, sum_singleton,
      Nat.sub_zero, h0t.left, h0t.right] at hdw
    omega
  refine ⟨h1 hL, fun k hk1 hkr => ?_⟩
  rcases truncGeom_isGeometric_and_whitney hL hk1 hkr with ⟨hgeomT, hrT, hW1, hWk⟩
  have hineq := h1 hgeomT (by rw [hrT]; omega)
  rw [hrT, Nat.add_sub_cancel, hW1, hWk] at hineq
  exact hineq

private theorem isFinGeometricLattice_finset (n : ℕ) :
    IsFinGeometricLattice (Finset (Fin n)) ∧
    ∀ S : Finset (Fin n), latRank S = #S := by
  have hcov_iff : ∀ A B : Finset (Fin n),
      IsPosetCover A B ↔ ∃ i, i ∉ A ∧ B = insert i A := by
    intro A B
    refine ⟨fun ⟨hAB, hmax⟩ => ?_, fun ⟨i, hiA, hB⟩ => ?_⟩
    · rcases sdiff_nonempty.mpr hAB.not_subset with ⟨i, hi⟩
      have hiB : i ∈ B := (mem_sdiff.mp hi).left
      have hiA : i ∉ A := (mem_sdiff.mp hi).right
      have hlt : A < insert i A := lt_of_le_of_ne (fun _ hx => mem_insert_of_mem hx)
        (fun h => hiA (h ▸ mem_insert_self i A))
      exact ⟨i, hiA, (hmax (insert i A) hlt (insert_subset hiB hAB.le)).symm⟩
    · subst hB
      refine ⟨lt_of_le_of_ne (fun _ hx => mem_insert_of_mem hx)
        (fun h => hiA (h ▸ mem_insert_self i A)),
        fun Z hAZ hZB => eq_of_ssubset_of_subset_insert hAZ hZB⟩
  have hgeom : IsFinGeometricLattice (Finset (Fin n)) := by
    refine ⟨fun S => Subset.antisymm (fun i hiS => ?_)
      (Finset.sup_le fun A hA => (mem_filter.mp hA).right.right),
      fun X Y hcov => ?_⟩
    · have hc : IsPosetCover (∅ : Finset (Fin n)) {i} :=
        (hcov_iff ∅ {i}).mpr ⟨i, notMem_empty i, (insert_empty_eq i).symm⟩
      have hmem : ({i} : Finset (Fin n)) ∈
          univ.filter (fun A : Finset (Fin n) => IsPosetCover ⊥ A ∧ A ≤ S) :=
        mem_filter.mpr ⟨mem_univ _, Finset.bot_eq_empty.symm ▸ hc, singleton_subset_iff.mpr hiS⟩
      exact Finset.le_sup (f := id) hmem (mem_singleton_self i)
    · rcases (hcov_iff (X ∩ Y) X).mp hcov with ⟨i, hiXY, hX_eq⟩
      have hiX : i ∈ X := hX_eq ▸ mem_insert_self i (X ∩ Y)
      have hiY : i ∉ Y := fun h => hiXY (mem_inter.mpr ⟨hiX, h⟩)
      refine (hcov_iff Y (X ∪ Y)).mpr ⟨i, hiY, ?_⟩
      ext j
      simp only [mem_union, mem_insert]
      exact ⟨fun h => h.elim (fun hjX =>
        (mem_insert.mp (hX_eq ▸ hjX)).elim Or.inl fun hjXY => Or.inr (mem_inter.mp hjXY).right)
        Or.inr,
        fun h => h.elim (fun hji => Or.inl (hji ▸ hiX)) Or.inr⟩
  have hspec := latRank_spec_and_submodular hgeom
  have hrank : ∀ S : Finset (Fin n), latRank S = #S := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      rw [card_empty, ← Finset.bot_eq_empty]
      exact hspec.left
    | cons i T hiT ih =>
      rw [cons_eq_insert, card_insert_of_notMem hiT]
      have hcov : IsPosetCover T (insert i T) := (hcov_iff T (insert i T)).mpr ⟨i, hiT, rfl⟩
      rw [(hspec.right.left T (insert i T)).mp hcov |>.right, ih]
  exact ⟨hgeom, hrank⟩

private def finPartMergeBlocks {n : ℕ} (p : FinPartRGS n) (a b : Fin n)
    (ha : p.rep a = a) (_hb : p.rep b = b) (hab : a < b) : FinPartRGS n where
  rep k := if p.rep k = b then a else p.rep k
  rep_le k := by
    by_cases hkb : p.rep k = b
    · simp only [hkb, ↓reduceIte]
      exact le_trans hab.le (hkb ▸ p.rep_le k)
    · simp only [hkb, ↓reduceIte]
      exact p.rep_le k
  rep_idem k := by
    by_cases hkb : p.rep k = b
    · have hab_ne : a ≠ b := hab.ne
      simp only [hkb, ↓reduceIte, ha, hab_ne]
    · simp only [hkb, ↓reduceIte, p.rep_idem]

private theorem finPartMergeBlocks_spec {n : ℕ} (p : FinPartRGS n) (a b : Fin n)
    (ha : p.rep a = a) (hb : p.rep b = b) (hab : a < b) :
    let m := finPartMergeBlocks p a b ha hb hab
    p < m ∧ #(univ.image m.rep) + 1 = #(univ.image p.rep) ∧
      ∀ q : FinPartRGS n, p ≤ q → q.rep a = q.rep b → m ≤ q := by
  intro m
  have hpm_le : p ≤ m := fun i j hij => by dsimp only [m, finPartMergeBlocks]; rw [hij]
  have hpm_lt : p < m := lt_of_le_of_ne hpm_le fun heq => by
    have hmb : m.rep b = a := by simp only [m, finPartMergeBlocks, hb, ↓reduceIte]
    exact hab.ne (hmb.symm.trans (congrFun (congrArg FinPartRGS.rep heq.symm) b |>.trans hb))
  have himg_eq : univ.image m.rep = (univ.image p.rep).erase b := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, m, finPartMergeBlocks]
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨hxb, i, hi⟩ => ⟨i, by simp only [hi, hxb, ↓reduceIte]⟩⟩
    by_cases hib : p.rep i = b
    · simp only [hib, ↓reduceIte] at hi
      exact ⟨hi ▸ hab.ne, a, ha.trans hi⟩
    · simp only [hib, ↓reduceIte] at hi
      exact ⟨hi ▸ hib, i, hi⟩
  have hb_mem : b ∈ univ.image p.rep := mem_image.mpr ⟨b, mem_univ b, hb⟩
  have hnB_m : #(univ.image m.rep) + 1 = #(univ.image p.rep) := by
    rw [himg_eq, card_erase_of_mem hb_mem]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨b, hb_mem⟩)
  refine ⟨hpm_lt, hnB_m, fun q hpq hqab i j hmij => ?_⟩
  dsimp only [m, finPartMergeBlocks] at hmij
  by_cases hib : p.rep i = b <;> by_cases hjb : p.rep j = b
  · exact hpq i j (hib.trans hjb.symm)
  · simp only [hib, hjb, ↓reduceIte] at hmij
    exact (hpq i b (hib.trans hb.symm)).trans (hqab.symm.trans (hpq a j (ha.trans hmij)))
  · simp only [hib, hjb, ↓reduceIte] at hmij
    exact (hpq i a (hmij.trans ha.symm)).trans (hqab.trans (hpq b j (hb.trans hjb.symm)))
  · simp only [hib, hjb, ↓reduceIte] at hmij
    exact hpq i j hmij

private theorem finPartRGS_cover_iff {n : ℕ} (p q : FinPartRGS n) :
    IsPosetCover p q ↔ p ≤ q ∧ #(univ.image q.rep) + 1 = #(univ.image p.rep) ∧
      ∃ (a b : Fin n) (ha : p.rep a = a) (hb : p.rep b = b) (hab : a < b),
        q = finPartMergeBlocks p a b ha hb hab := by
  have hnB_anti {p' q' : FinPartRGS n} (hpq : p' < q') :
      #(univ.image q'.rep) < #(univ.image p'.rep) := by
    have himg : univ.image q'.rep = (univ.image p'.rep).image q'.rep := by
      ext x
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨p'.rep i, ⟨i, rfl⟩, hpq.le _ _ (p'.rep_idem i) |>.trans hi⟩,
        fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨p'.rep i, hi⟩⟩
    rw [himg]
    by_contra hge
    have hinj := Finset.injOn_of_card_image_eq (le_antisymm card_image_le (Nat.not_lt.mp hge))
    exact hpq.not_ge fun i j hij => hinj (mem_image_of_mem _ (mem_univ i))
      (mem_image_of_mem _ (mem_univ j))
      ((hpq.le _ _ (p'.rep_idem i)).trans (hij.trans (hpq.le _ _ (p'.rep_idem j)).symm))
  refine ⟨fun ⟨hpq, hmax⟩ => ?_, fun ⟨hpq, hnB_eq, _⟩ => ?_⟩
  · have hex_pair : ∃ u v : Fin n, p.rep u ≠ p.rep v ∧ q.rep u = q.rep v := by
      by_contra hno
      exact hpq.not_ge fun u v hquv => by by_contra hpuv; exact hno ⟨u, v, hpuv, hquv⟩
    rcases hex_pair with ⟨u, v, hpuv, hquv⟩
    have hq_r12 : q.rep (p.rep u) = q.rep (p.rep v) :=
      (hpq.le _ _ (p.rep_idem u)).trans (hquv.trans (hpq.le _ _ (p.rep_idem v)).symm)
    rcases lt_trichotomy (p.rep u) (p.rep v) with hlt | heq | hgt
    · rcases finPartMergeBlocks_spec p _ _ (p.rep_idem u) (p.rep_idem v) hlt with ⟨hpm, hnBm, hmle⟩
      have hmq := hmax _ hpm (hmle q hpq.le hq_r12)
      exact ⟨hpq.le, hmq ▸ hnBm, _, _, p.rep_idem u, p.rep_idem v, hlt, hmq.symm⟩
    · exact False.elim (hpuv heq)
    · rcases finPartMergeBlocks_spec p _ _ (p.rep_idem v) (p.rep_idem u) hgt with ⟨hpm, hnBm, hmle⟩
      have hmq := hmax _ hpm (hmle q hpq.le hq_r12.symm)
      exact ⟨hpq.le, hmq ▸ hnBm, _, _, p.rep_idem v, p.rep_idem u, hgt, hmq.symm⟩
  · refine ⟨lt_of_le_of_ne hpq fun h => by subst h; omega, fun z hpz hzq => ?_⟩
    by_contra hzq_ne
    have h1 := hnB_anti hpz
    have h2 := hnB_anti (lt_of_le_of_ne hzq hzq_ne)
    omega

private theorem isFinGeometricLattice_finPartRGS (n : ℕ) :
    IsFinGeometricLattice (FinPartRGS n) ∧
    ∀ p : FinPartRGS n, latRank p = n - #(univ.image p.rep) := by
  have hgeom : IsFinGeometricLattice (FinPartRGS n) := by
    refine ⟨fun x => ?_, fun x y hcov => ?_⟩
    · let S := univ.filter fun a : FinPartRGS n => IsPosetCover ⊥ a ∧ a ≤ x
      apply le_antisymm ?_ (Finset.sup_le fun a ha => (mem_filter.mp ha).right.right)
      have hrep_eq (i : Fin n) : (S.sup id).rep (x.rep i) = (S.sup id).rep i := by
        by_cases hxi : x.rep i = i
        · rw [hxi]
        · have hlt : x.rep i < i := lt_of_le_of_ne (x.rep_le i) hxi
          let atP := finPartMergeBlocks (⊥ : FinPartRGS n) (x.rep i) i rfl rfl hlt
          rcases finPartMergeBlocks_spec ⊥ (x.rep i) i rfl rfl hlt with ⟨_, hnB_at, hm_le⟩
          have hat_cov : IsPosetCover ⊥ atP :=
            (finPartRGS_cover_iff ⊥ atP).mpr ⟨bot_le, hnB_at, x.rep i, i, rfl, rfl, hlt, rfl⟩
          have hat_S : atP ≤ S.sup id := Finset.le_sup (f := id)
            (mem_filter.mpr ⟨mem_univ atP, hat_cov, hm_le x bot_le (x.rep_idem i)⟩)
          apply hat_S
          change (if x.rep i = i then x.rep i else x.rep i) = (if i = i then x.rep i else i)
          simp only [hxi, ↓reduceIte]
      exact fun i j hij => (hrep_eq i).symm.trans ((congrArg (S.sup id).rep hij).trans (hrep_eq j))
    · rcases (finPartRGS_cover_iff (x ⊓ y) x).mp hcov with ⟨_, _, a, b, ha, hb, hab, hx_eq⟩
      have heqv_xy : Equivalence (fun u v : Fin n => x.rep u = x.rep v ∧ y.rep u = y.rep v) :=
        ⟨fun _ => ⟨rfl, rfl⟩, fun h => ⟨h.left.symm, h.right.symm⟩,
         fun h₁ h₂ => ⟨h₁.left.trans h₂.left, h₁.right.trans h₂.right⟩⟩
      have hx_ab : x.rep a = x.rep b := by
        rw [hx_eq]
        simp only [finPartMergeBlocks, ha, hb, hab.ne, ↓reduceIte]
      have hy_ab_ne : y.rep a ≠ y.rep b := fun hy_ab =>
        hab.ne (ha.symm.trans
          (((equivClass_min_rep_eq_iff _ heqv_xy a b).mpr ⟨hx_ab, hy_ab⟩).trans hb))
      have hmerge_pair {u v : Fin n} (hu : y.rep u = u) (hv : y.rep v = v) (huv : u < v)
          (hpair : (u = y.rep a ∧ v = y.rep b) ∨ (u = y.rep b ∧ v = y.rep a)) :
          IsPosetCover y (x ⊔ y) := by
        let m := finPartMergeBlocks y u v hu hv huv
        rcases finPartMergeBlocks_spec y u v hu hv huv with ⟨hym_lt, hnBm, hm_univ⟩
        have hm_ab : m.rep a = m.rep b := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [m, finPartMergeBlocks, huv.ne, ↓reduceIte]
          · simp only [m, finPartMergeBlocks, huv.ne, ↓reduceIte]
        have hxm : x ≤ m := by
          rw [hx_eq]
          exact (finPartMergeBlocks_spec (x ⊓ y) a b ha hb hab).right.right m
            (le_trans inf_le_right hym_lt.le) hm_ab
        have hm_le_sup : m ≤ x ⊔ y := by
          apply hm_univ (x ⊔ y) le_sup_right
          have hle1 : x ≤ x ⊔ y := le_sup_left
          have hle2 : y ≤ x ⊔ y := le_sup_right
          have hsup_ab : (x ⊔ y).rep a = (x ⊔ y).rep b := hle1 a b hx_ab
          have hya : (x ⊔ y).rep (y.rep a) = (x ⊔ y).rep a := hle2 _ _ (y.rep_idem a)
          have hyb : (x ⊔ y).rep (y.rep b) = (x ⊔ y).rep b := hle2 _ _ (y.rep_idem b)
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hya.trans (hsup_ab.trans hyb.symm)
          · exact hyb.trans (hsup_ab.symm.trans hya.symm)
        rw [le_antisymm (sup_le hxm hym_lt.le) hm_le_sup]
        exact (finPartRGS_cover_iff y m).mpr ⟨hym_lt.le, hnBm, u, v, hu, hv, huv, rfl⟩
      rcases lt_trichotomy (y.rep a) (y.rep b) with hlt | heq | hgt
      · exact hmerge_pair (y.rep_idem a) (y.rep_idem b) hlt (Or.inl ⟨rfl, rfl⟩)
      · exact False.elim (hy_ab_ne heq)
      · exact hmerge_pair (y.rep_idem b) (y.rep_idem a) hgt (Or.inr ⟨rfl, rfl⟩)
  have hspec := latRank_spec_and_submodular hgeom
  have hrank (p : FinPartRGS n) : latRank p = n - #(univ.image p.rep) := by
    rcases upperSemimod_rank_add_dist hgeom.upper_semimod (bot_le : ⊥ ≤ p) with ⟨d, c, hc, hrd⟩
    rw [hspec.left, Nat.zero_add] at hrd
    have hnB_bot : #(univ.image (⊥ : FinPartRGS n).rep) = n := by
      have himg : univ.image (⊥ : FinPartRGS n).rep = univ :=
        eq_univ_iff_forall.mpr fun i => mem_image.mpr ⟨i, mem_univ i, rfl⟩
      rw [himg, card_univ, Fintype.card_fin]
    have hstep_nB : ∀ (k : ℕ) (hk : k < d + 1), #(univ.image (c ⟨k, hk⟩).rep) + k = n := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [show (⟨0, hk⟩ : Fin (d + 1)) = 0 from rfl, hc.left, hnB_bot, Nat.add_zero]
      | succ k ih =>
        intro hk
        have hk_lt : k < d := Nat.lt_of_succ_lt_succ hk
        have h1 := ((finPartRGS_cover_iff _ _).mp (hc.right.right ⟨k, hk_lt⟩)).right.left
        have ihk := ih (Nat.lt_trans hk_lt (Nat.lt_succ_self d))
        change #(univ.image (c ⟨k + 1, hk⟩).rep) + 1 =
          #(univ.image (c ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self d)⟩).rep) at h1
        omega
    have hlast_nB := hstep_nB d (Nat.lt_succ_self d)
    rw [show (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d from rfl, hc.right.left]
      at hlast_nB
    omega
  exact ⟨hgeom, hrank⟩

private abbrev FanoVec : Type := Bool × Bool × Bool

private def fanoZero : FanoVec := (false, false, false)

private def fanoAdd (u v : FanoVec) : FanoVec :=
  (xor u.fst v.fst, xor u.snd.fst v.snd.fst, xor u.snd.snd v.snd.snd)

private theorem fanoAdd_laws :
    (∀ u : FanoVec, fanoAdd u fanoZero = u) ∧
    (∀ u : FanoVec, fanoAdd fanoZero u = u) ∧
    (∀ u : FanoVec, fanoAdd u u = fanoZero) ∧
    (∀ u v : FanoVec, fanoAdd u v = fanoAdd v u) ∧
    (∀ u v w : FanoVec, fanoAdd (fanoAdd u v) w = fanoAdd u (fanoAdd v w)) := by
  decide

private structure FanoSubspace where
  carrier : Finset FanoVec
  zero_mem : fanoZero ∈ carrier
  add_mem : ∀ ⦃u v : FanoVec⦄, u ∈ carrier → v ∈ carrier → fanoAdd u v ∈ carrier

private theorem FanoSubspace.ext_carrier {U W : FanoSubspace} (h : U.carrier = W.carrier) :
    U = W := by
  cases U; cases W; cases h; rfl

private instance instDecidableEqFanoSubspace : DecidableEq FanoSubspace :=
  fun U W => decidable_of_iff (U.carrier = W.carrier)
    ⟨FanoSubspace.ext_carrier, congrArg FanoSubspace.carrier⟩

private instance instFintypeFanoSubspace : Fintype FanoSubspace :=
  Fintype.ofEquiv
    {S : Finset FanoVec // fanoZero ∈ S ∧ ∀ u ∈ S, ∀ v ∈ S, fanoAdd u v ∈ S}
    { toFun := fun S => ⟨S.val, S.property.left, fun _ _ hu hv => S.property.right _ hu _ hv⟩
      invFun := fun U => ⟨U.carrier, U.zero_mem, fun _ hu _ hv => U.add_mem hu hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private instance instLatticeFanoSubspace : Lattice FanoSubspace where
  le U W := U.carrier ⊆ W.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm _ _ h1 h2 := FanoSubspace.ext_carrier (Subset.antisymm h1 h2)
  sup U W :=
    { carrier := univ.filter fun z : FanoVec => ∃ u ∈ U.carrier, ∃ w ∈ W.carrier, z = fanoAdd u w
      zero_mem := mem_filter.mpr ⟨mem_univ _, fanoZero, U.zero_mem, fanoZero, W.zero_mem,
        (fanoAdd_laws.left fanoZero).symm⟩
      add_mem := fun _ _ hx hy => by
        rcases (mem_filter.mp hx).right with ⟨u₁, hu₁, w₁, hw₁, rfl⟩
        rcases (mem_filter.mp hy).right with ⟨u₂, hu₂, w₂, hw₂, rfl⟩
        refine mem_filter.mpr ⟨mem_univ _, fanoAdd u₁ u₂, U.add_mem hu₁ hu₂,
          fanoAdd w₁ w₂, W.add_mem hw₁ hw₂, ?_⟩
        have hassoc := fanoAdd_laws.right.right.right.right
        have hcomm := fanoAdd_laws.right.right.right.left
        rw [hassoc, hassoc u₁ u₂, ← hassoc w₁ u₂, hcomm w₁ u₂, hassoc u₂ w₁] }
  le_sup_left U W u hu :=
    mem_filter.mpr ⟨mem_univ u, u, hu, fanoZero, W.zero_mem, (fanoAdd_laws.left u).symm⟩
  le_sup_right U W w hw :=
    mem_filter.mpr ⟨mem_univ w, fanoZero, U.zero_mem, w, hw, (fanoAdd_laws.right.left w).symm⟩
  sup_le _ _ Z hUZ hWZ _ hz := by
    rcases (mem_filter.mp hz).right with ⟨u, hu, w, hw, rfl⟩
    exact Z.add_mem (hUZ hu) (hWZ hw)
  inf U W :=
    { carrier := U.carrier ∩ W.carrier
      zero_mem := mem_inter.mpr ⟨U.zero_mem, W.zero_mem⟩
      add_mem := fun _ _ hu hv =>
        mem_inter.mpr ⟨U.add_mem (mem_inter.mp hu).left (mem_inter.mp hv).left,
          W.add_mem (mem_inter.mp hu).right (mem_inter.mp hv).right⟩ }
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter

private instance instBoundedOrderFanoSubspace : BoundedOrder FanoSubspace where
  top := { carrier := univ, zero_mem := mem_univ _, add_mem := fun _ _ _ _ => mem_univ _ }
  le_top _ := subset_univ _
  bot :=
    { carrier := {fanoZero}
      zero_mem := mem_singleton_self fanoZero
      add_mem := fun _ _ hu hv => by
        rw [mem_singleton.mp hu, mem_singleton.mp hv, fanoAdd_laws.left]
        exact mem_singleton_self fanoZero }
  bot_le U := singleton_subset_iff.mpr U.zero_mem

private instance instDecidableLEFanoSubspace : DecidableLE FanoSubspace :=
  fun U W => inferInstanceAs (Decidable (U.carrier ⊆ W.carrier))

private instance instDecidableLTFanoSubspace : DecidableLT FanoSubspace :=
  fun U W => inferInstanceAs (Decidable (U.carrier ⊆ W.carrier ∧ ¬ W.carrier ⊆ U.carrier))

private theorem fanoSubspace_span (W : FanoSubspace) (x : FanoVec) (hxW : x ∉ W.carrier) :
    ∃ Z : FanoSubspace, W < Z ∧ x ∈ Z.carrier ∧ #Z.carrier = 2 * #W.carrier ∧
      ∀ T : FanoSubspace, W ≤ T → x ∈ T.carrier → Z ≤ T := by
  let S : Finset FanoVec := W.carrier ∪ W.carrier.image (fanoAdd x)
  have haddS : ∀ ⦃a b : FanoVec⦄, a ∈ S → b ∈ S → fanoAdd a b ∈ S := by
    intro a b ha hb
    have hassoc := fanoAdd_laws.right.right.right.right
    have hcomm := fanoAdd_laws.right.right.right.left
    have hself := fanoAdd_laws.right.right.left
    have hz := fanoAdd_laws.right.left
    rcases mem_union.mp ha with haW | haI <;> rcases mem_union.mp hb with hbW | hbI
    · exact mem_union_left _ (W.add_mem haW hbW)
    · rcases mem_image.mp hbI with ⟨w, hwW, rfl⟩
      exact mem_union_right _ (mem_image.mpr ⟨fanoAdd a w, W.add_mem haW hwW, by
        rw [← hassoc, hcomm x a, hassoc]⟩)
    · rcases mem_image.mp haI with ⟨w, hwW, rfl⟩
      exact mem_union_right _ (mem_image.mpr ⟨fanoAdd w b, W.add_mem hwW hbW, by rw [hassoc]⟩)
    · rcases mem_image.mp haI with ⟨w₁, hw₁, rfl⟩
      rcases mem_image.mp hbI with ⟨w₂, hw₂, rfl⟩
      refine mem_union_left _ ?_
      have heq : fanoAdd (fanoAdd x w₁) (fanoAdd x w₂) = fanoAdd w₁ w₂ := by
        rw [hassoc, ← hassoc w₁ x w₂, hcomm w₁ x, hassoc x w₁ w₂, ← hassoc x x, hself x, hz]
      exact heq ▸ W.add_mem hw₁ hw₂
  let Z : FanoSubspace := ⟨S, mem_union_left _ W.zero_mem, haddS⟩
  have hxZ : x ∈ Z.carrier := mem_union_right _
    (mem_image.mpr ⟨fanoZero, W.zero_mem, fanoAdd_laws.left x⟩)
  have hdisj : Disjoint W.carrier (W.carrier.image (fanoAdd x)) :=
    disjoint_left.mpr fun u huW huI => by
      rcases mem_image.mp huI with ⟨w, hwW, rfl⟩
      have hx_in := W.add_mem huW hwW
      rw [fanoAdd_laws.right.right.right.right, fanoAdd_laws.right.right.left w,
        fanoAdd_laws.left x] at hx_in
      exact hxW hx_in
  have hinj : Function.Injective (fanoAdd x) := fun w₁ w₂ heq => by
    simpa only [← fanoAdd_laws.right.right.right.right, fanoAdd_laws.right.right.left,
      fanoAdd_laws.right.left] using congrArg (fanoAdd x) heq
  have hcardZ : #Z.carrier = 2 * #W.carrier := by
    change #(W.carrier ∪ W.carrier.image (fanoAdd x)) = 2 * #W.carrier
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj]
    omega
  refine ⟨Z, lt_of_le_of_ne subset_union_left fun h => hxW (congrArg FanoSubspace.carrier h ▸ hxZ),
    hxZ, hcardZ, fun T hWT hxT u huZ => ?_⟩
  rcases mem_union.mp huZ with huW | huI
  · exact hWT huW
  · rcases mem_image.mp huI with ⟨w, hwW, rfl⟩
    exact T.add_mem hxT (hWT hwW)

private theorem fanoSubspace_isGeometric_and_rank :
    IsFinGeometricLattice FanoSubspace ∧
      ∀ U : FanoSubspace, #U.carrier = 2 ^ latRank U := by
  have hex_span {A B : FanoSubspace} (hAB : A < B) :
      ∃ Z : FanoSubspace, A < Z ∧ #Z.carrier = 2 * #A.carrier ∧ Z ≤ B := by
    have hsub : A.carrier ⊂ B.carrier := Finset.ssubset_iff_subset_ne.mpr
      ⟨hAB.le, fun h => hAB.ne (FanoSubspace.ext_carrier h)⟩
    rcases sdiff_nonempty.mpr hsub.not_subset with ⟨x, hx⟩
    rcases fanoSubspace_span A x (mem_sdiff.mp hx).right with ⟨Z, hAZ, _, hcardZ, hmin⟩
    exact ⟨Z, hAZ, hcardZ, hmin B hAB.le (mem_sdiff.mp hx).left⟩
  have hcov_iff (U W : FanoSubspace) :
      IsPosetCover U W ↔ U ≤ W ∧ #W.carrier = 2 * #U.carrier := by
    refine ⟨fun ⟨hUW, hmax⟩ => ?_, fun ⟨hUW, hcard⟩ => ?_⟩
    · rcases hex_span hUW with ⟨Z, hUZ, hcardZ, hZW_le⟩
      exact ⟨hUW.le, hmax Z hUZ hZW_le ▸ hcardZ⟩
    · have hU_pos : 0 < #U.carrier := card_pos.mpr ⟨fanoZero, U.zero_mem⟩
      refine ⟨lt_of_le_of_ne hUW fun h => by
        have := congrArg (fun X : FanoSubspace => #X.carrier) h; omega,
        fun Z hUZ hZW => FanoSubspace.ext_carrier ?_⟩
      rcases hex_span hUZ with ⟨Z₀, _, hcardZ₀, hZ₀Z_le⟩
      have h1 := card_le_card hZ₀Z_le
      have h2 := card_le_card hZW
      exact eq_of_subset_of_card_le hZW (by omega)
  have hgeom : IsFinGeometricLattice FanoSubspace := by
    refine ⟨fun U => FanoSubspace.ext_carrier (Subset.antisymm (fun x hxU => ?_)
        (show ((univ.filter fun A : FanoSubspace => IsPosetCover ⊥ A ∧ A ≤ U).sup id) ≤ U from
          Finset.sup_le fun A hA => (mem_filter.mp hA).right.right)), fun U W hcov => ?_⟩
    · by_cases hx0 : x = fanoZero
      · exact hx0 ▸ ((univ.filter fun A : FanoSubspace => IsPosetCover ⊥ A ∧ A ≤ U).sup id).zero_mem
      · rcases fanoSubspace_span ⊥ x (fun h => hx0 (mem_singleton.mp h)) with
          ⟨A, _, hxA, hcardA, hAmin⟩
        have hsupA : A ≤ (univ.filter fun B : FanoSubspace => IsPosetCover ⊥ B ∧ B ≤ U).sup id :=
          Finset.le_sup (f := id) (mem_filter.mpr
            ⟨mem_univ A, (hcov_iff ⊥ A).mpr ⟨bot_le, hcardA⟩, hAmin U bot_le hxU⟩)
        exact hsupA hxA
    · have hsub : (U ⊓ W).carrier ⊂ U.carrier := Finset.ssubset_iff_subset_ne.mpr
        ⟨hcov.left.le, fun h => hcov.left.ne (FanoSubspace.ext_carrier h)⟩
      rcases sdiff_nonempty.mpr hsub.not_subset with ⟨x, hx⟩
      have hxU : x ∈ U.carrier := (mem_sdiff.mp hx).left
      have hxUW : x ∉ (U ⊓ W).carrier := (mem_sdiff.mp hx).right
      rcases fanoSubspace_span (U ⊓ W) x hxUW with ⟨Z₁, hZ₁_lt, _, _, hZ₁_min⟩
      have hZ₁_eq : Z₁ = U := hcov.right Z₁ hZ₁_lt (hZ₁_min U inf_le_left hxU)
      rcases fanoSubspace_span W x (fun h => hxUW (mem_inter.mpr ⟨hxU, h⟩)) with
        ⟨Z₂, hWZ₂, hxZ₂, hcardZ₂, hZ₂_min⟩
      have hUZ₂ : U ≤ Z₂ := hZ₁_eq ▸ hZ₁_min Z₂ (le_trans inf_le_right hWZ₂.le) hxZ₂
      have hU_sup : U ≤ U ⊔ W := le_sup_left
      have hsup_eq : U ⊔ W = Z₂ :=
        le_antisymm (sup_le hUZ₂ hWZ₂.le) (hZ₂_min (U ⊔ W) le_sup_right (hU_sup hxU))
      exact hsup_eq.symm ▸ (hcov_iff W Z₂).mpr ⟨hWZ₂.le, hcardZ₂⟩
  have hspec := latRank_spec_and_submodular hgeom
  refine ⟨hgeom, fun U => ?_⟩
  rcases upperSemimod_rank_add_dist hgeom.upper_semimod (bot_le : ⊥ ≤ U) with ⟨d, c, hc, hrd⟩
  rw [hspec.left, Nat.zero_add] at hrd
  have hstep_c : ∀ (k : ℕ) (hk : k < d + 1), #(c ⟨k, hk⟩).carrier = 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [show (⟨0, hk⟩ : Fin (d + 1)) = 0 from rfl, hc.left, pow_zero]
      exact card_singleton fanoZero
    | succ k ih =>
      intro hk
      have hk_lt : k < d := Nat.lt_of_succ_lt_succ hk
      have hcard_s : #(c ⟨k + 1, hk⟩).carrier =
          2 * #(c ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self d)⟩).carrier :=
        ((hcov_iff _ _).mp (hc.right.right ⟨k, hk_lt⟩)).right
      rw [hcard_s, ih (Nat.lt_trans hk_lt (Nat.lt_succ_self d)), pow_succ]
      omega
  have hlast_c := hstep_c d (Nat.lt_succ_self d)
  rwa [show (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d from rfl, hc.right.left, ← hrd]
    at hlast_c

private theorem fanoSubspace_prod_card (U W : FanoSubspace) :
    #U.carrier * #W.carrier = #(U ⊔ W).carrier * #(U ⊓ W).carrier := by
  rw [← card_product]
  have hpart : #(U.carrier ×ˢ W.carrier) =
      ∑ z ∈ (U ⊔ W).carrier,
        #((U.carrier ×ˢ W.carrier).filter fun p => fanoAdd p.fst p.snd = z) := by
    rw [← card_biUnion (fun z₁ _ z₂ _ hz => disjoint_left.mpr fun p hp1 hp2 =>
      hz ((mem_filter.mp hp1).right.symm.trans (mem_filter.mp hp2).right))]
    refine congrArg Finset.card (Subset.antisymm (fun p hp => ?_) fun p hp => ?_)
    · rcases mem_product.mp hp with ⟨hu, hw⟩
      exact mem_biUnion.mpr ⟨fanoAdd p.fst p.snd,
        mem_filter.mpr ⟨mem_univ _, p.fst, hu, p.snd, hw, rfl⟩, mem_filter.mpr ⟨hp, rfl⟩⟩
    · rcases mem_biUnion.mp hp with ⟨_, _, hp'⟩
      exact (mem_filter.mp hp').left
  have hfib (z : FanoVec) (hz : z ∈ (U ⊔ W).carrier) :
      #((U.carrier ×ˢ W.carrier).filter fun p => fanoAdd p.fst p.snd = z) = #(U ⊓ W).carrier := by
    rcases (mem_filter.mp hz).right with ⟨u₀, hu₀, w₀, hw₀, rfl⟩
    refine card_bij (fun p _ => fanoAdd u₀ p.fst) ?_ ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hp_uw, hsum⟩
      rcases mem_product.mp hp_uw with ⟨hu, hw⟩
      have hswap : ∀ a b x₁ x₂ : FanoVec,
          fanoAdd x₁ x₂ = fanoAdd a b → fanoAdd a x₁ = fanoAdd b x₂ := by decide
      exact mem_inter.mpr ⟨U.add_mem hu₀ hu, (hswap u₀ w₀ p.fst p.snd hsum).symm ▸ W.add_mem hw₀ hw⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hu_eq : p₁.fst = p₂.fst := by
        simpa only [← fanoAdd_laws.right.right.right.right, fanoAdd_laws.right.right.left,
          fanoAdd_laws.right.left] using congrArg (fanoAdd u₀) heq
      have h2 : fanoAdd p₁.fst p₁.snd = fanoAdd p₁.fst p₂.snd :=
        (mem_filter.mp hp₁).right.trans (hu_eq ▸ (mem_filter.mp hp₂).right.symm)
      have hw_eq : p₁.snd = p₂.snd := by
        simpa only [← fanoAdd_laws.right.right.right.right, fanoAdd_laws.right.right.left,
          fanoAdd_laws.right.left] using congrArg (fanoAdd p₁.fst) h2
      exact Prod.ext hu_eq hw_eq
    · intro t ht
      refine ⟨(fanoAdd u₀ t, fanoAdd w₀ t), mem_filter.mpr ⟨mem_product.mpr
        ⟨U.add_mem hu₀ (mem_inter.mp ht).left, W.add_mem hw₀ (mem_inter.mp ht).right⟩, ?_⟩, ?_⟩
      · have hassoc := fanoAdd_laws.right.right.right.right
        have hcomm := fanoAdd_laws.right.right.right.left
        rw [hassoc, ← hassoc t w₀ t, hcomm t w₀, hassoc w₀ t t,
          fanoAdd_laws.right.right.left t, fanoAdd_laws.left]
      · simp only [← fanoAdd_laws.right.right.right.right, fanoAdd_laws.right.right.left,
          fanoAdd_laws.right.left]
  rw [hpart, sum_congr rfl hfib, sum_const, smul_eq_mul]

private theorem fanoSubspace_witness :
    IsFinGeometricLattice FanoSubspace ∧
      latRank (⊤ : FanoSubspace) = 3 ∧
      whitneySnd FanoSubspace 1 = 7 ∧
      whitneySnd FanoSubspace 2 = 7 := by
  rcases fanoSubspace_isGeometric_and_rank with ⟨hgeom, hrank⟩
  have hrank_iff (U : FanoSubspace) (k : ℕ) : latRank U = k ↔ #U.carrier = 2 ^ k :=
    ⟨fun h => h ▸ hrank U,
      fun h => Nat.pow_right_injective (by decide : 1 < 2) ((hrank U).symm.trans h)⟩
  have htop_r : latRank (⊤ : FanoSubspace) = 3 := (hrank_iff ⊤ 3).mpr (by decide)
  have hW1 : whitneySnd FanoSubspace 1 = 7 := by
    dsimp only [whitneySnd]
    have hline : ∀ x : FanoVec,
        fanoZero ∈ ({fanoZero, x} : Finset FanoVec) ∧
        ∀ ⦃u v : FanoVec⦄, u ∈ ({fanoZero, x} : Finset FanoVec) →
          v ∈ ({fanoZero, x} : Finset FanoVec) →
          fanoAdd u v ∈ ({fanoZero, x} : Finset FanoVec) := by decide
    have hbij : #(univ.filter fun x : FanoVec => x ≠ fanoZero) =
        #(univ.filter fun U : FanoSubspace => latRank U = 1) := by
      refine card_bij (fun x _ => ⟨{fanoZero, x}, (hline x).left, (hline x).right⟩) ?_ ?_ ?_
      · intro x hx
        have hx0 : x ≠ fanoZero := (mem_filter.mp hx).right
        refine mem_filter.mpr ⟨mem_univ _, (hrank_iff _ 1).mpr ?_⟩
        dsimp only
        rw [card_insert_of_notMem (fun h => hx0 (mem_singleton.mp h).symm), card_singleton]
        rfl
      · intro x₁ hx₁ x₂ _ heq
        have hcar : ({fanoZero, x₁} : Finset FanoVec) = {fanoZero, x₂} :=
          congrArg FanoSubspace.carrier heq
        have hx1_in : x₁ ∈ ({fanoZero, x₂} : Finset FanoVec) :=
          hcar ▸ mem_insert_of_mem (mem_singleton_self x₁)
        exact (mem_insert.mp hx1_in).elim (fun h => False.elim ((mem_filter.mp hx₁).right h))
          mem_singleton.mp
      · intro U hU
        have hc2 : #U.carrier = 2 := (hrank_iff U 1).mp (mem_filter.mp hU).right
        rcases card_eq_one.mp (by rw [card_erase_of_mem U.zero_mem, hc2] :
          #(U.carrier.erase fanoZero) = 1) with ⟨x, hx_er⟩
        have hx_in := mem_erase.mp (hx_er ▸ mem_singleton_self x)
        refine ⟨x, mem_filter.mpr ⟨mem_univ x, hx_in.left⟩, FanoSubspace.ext_carrier ?_⟩
        refine eq_of_subset_of_card_le
          (insert_subset U.zero_mem (singleton_subset_iff.mpr hx_in.right)) ?_
        rw [hc2, card_insert_of_notMem (fun h => hx_in.left (mem_singleton.mp h).symm),
          card_singleton]
    rw [← hbij]
    decide
  have hmod (U W : FanoSubspace) :
      latRank (U ⊔ W) + latRank (U ⊓ W) = latRank U + latRank W := by
    have hprod := fanoSubspace_prod_card U W
    rw [hrank U, hrank W, hrank (U ⊔ W), hrank (U ⊓ W), ← pow_add, ← pow_add] at hprod
    exact (Nat.pow_right_injective (by decide : 1 < 2) hprod).symm
  have hW2 : whitneySnd FanoSubspace 2 = 7 := by
    have hsym := whitneySnd_symm_of_modular hgeom hmod (k := 2) (by rw [htop_r]; decide)
    rwa [htop_r, show 3 - 2 = 1 from rfl, hW1] at hsym
  exact ⟨hgeom, htop_r, hW1, hW2⟩

private def finPart4Tuple (t : Fin 2 × Fin 3 × Fin 4) (i : Fin 4) : Fin 4 :=
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => ⟨t.fst.val, by omega⟩
  | ⟨2, _⟩ => ⟨t.snd.fst.val, by omega⟩
  | ⟨3, _⟩ => t.snd.snd

private theorem whitneySnd_finPartRGS4 :
    whitneySnd (FinPartRGS 4) 1 = 6 ∧ whitneySnd (FinPartRGS 4) 2 = 7 := by
  let validTuple : Fin 2 × Fin 3 × Fin 4 → Bool := fun t =>
    decide (∀ i : Fin 4, finPart4Tuple t (finPart4Tuple t i) = finPart4Tuple t i)
  let tupleBlocks : Fin 2 × Fin 3 × Fin 4 → ℕ := fun t =>
    #(univ.image (finPart4Tuple t))
  have hbij_W : ∀ k : ℕ, whitneySnd (FinPartRGS 4) k =
      #(univ.filter fun t : Fin 2 × Fin 3 × Fin 4 =>
        validTuple t = true ∧ 4 - tupleBlocks t = k) := by
    intro k
    dsimp only [whitneySnd]
    refine card_bij
      (fun p _ =>
        (⟨(p.rep 1).val, Nat.lt_succ_of_le (p.rep_le 1)⟩,
         ⟨(p.rep 2).val, Nat.lt_succ_of_le (p.rep_le 2)⟩,
         p.rep 3))
      ?_ ?_ ?_
    · intro p hp
      have heq_f : finPart4Tuple
          (⟨(p.rep 1).val, Nat.lt_succ_of_le (p.rep_le 1)⟩,
           ⟨(p.rep 2).val, Nat.lt_succ_of_le (p.rep_le 2)⟩,
           p.rep 3) = p.rep := by
        funext i
        match i with
        | ⟨0, _⟩ =>
          have h0 : p.rep 0 ≤ 0 := p.rep_le 0
          exact (Fin.ext (Nat.eq_zero_of_le_zero h0)).symm
        | ⟨1, _⟩ => exact Fin.ext rfl
        | ⟨2, _⟩ => exact Fin.ext rfl
        | ⟨3, _⟩ => rfl
      refine mem_filter.mpr ⟨mem_univ _, decide_eq_true (by rw [heq_f]; exact p.rep_idem), ?_⟩
      have hr : latRank p = k := (mem_filter.mp hp).right
      rw [(isFinGeometricLattice_finPartRGS 4).right p] at hr
      simpa only [tupleBlocks, heq_f] using hr
    · intro p₁ _ p₂ _ heq
      have h1 : (p₁.rep 1).val = (p₂.rep 1).val := congrArg (fun t => t.fst.val) heq
      have h2 : (p₁.rep 2).val = (p₂.rep 2).val := congrArg (fun t => t.snd.fst.val) heq
      have h3 : p₁.rep 3 = p₂.rep 3 := congrArg (fun t => t.snd.snd) heq
      refine FinPartRGS.ext_rep (funext fun i => ?_)
      match i with
      | ⟨0, _⟩ =>
        have h01 := Nat.eq_zero_of_le_zero (p₁.rep_le 0)
        have h02 := Nat.eq_zero_of_le_zero (p₂.rep_le 0)
        exact Fin.ext (h01.trans h02.symm)
      | ⟨1, _⟩ => exact Fin.ext h1
      | ⟨2, _⟩ => exact Fin.ext h2
      | ⟨3, _⟩ => exact h3
    · intro t ht
      have hp := (mem_filter.mp ht).right
      have hidem := of_decide_eq_true hp.left
      let p : FinPartRGS 4 :=
        { rep := finPart4Tuple t
          rep_le := fun i => by
            match i with
            | ⟨0, _⟩ => exact le_rfl
            | ⟨1, _⟩ => exact Nat.le_of_lt_succ t.fst.isLt
            | ⟨2, _⟩ => exact Nat.le_of_lt_succ t.snd.fst.isLt
            | ⟨3, _⟩ => exact Nat.le_of_lt_succ t.snd.snd.isLt
          rep_idem := hidem }
      refine ⟨p, mem_filter.mpr ⟨mem_univ p, ?_⟩, ?_⟩
      · rw [(isFinGeometricLattice_finPartRGS 4).right p]
        exact hp.right
      · exact Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) rfl)
  exact ⟨(hbij_W 1).trans (by decide), (hbij_W 2).trans (by decide)⟩

/-- Concrete witnesses for Boolean, partition, `U_{3, 4}`, and Fano `PG(2, 2)` geometric lattices.
-/
theorem exists_geometric_strict_and_eq_whitneySnd :
    (∀ n : ℕ, IsFinGeometricLattice (Finset (Fin n)) ∧ IsFinGeometricLattice (FinPartRGS n)) ∧
    whitneySnd (FinPartRGS 4) 1 = 6 ∧ whitneySnd (FinPartRGS 4) 2 = 7 ∧
    (∃ (L : Type) (hLat : Lattice L) (hBd : BoundedOrder L) (hFin : Fintype L)
        (hEq : DecidableEq L) (hLE : DecidableLE L) (hLT : DecidableLT L),
      letI := hLat; letI := hBd; letI := hFin; letI := hEq; letI := hLE; letI := hLT
      IsFinGeometricLattice L ∧ latRank (⊤ : L) = 3 ∧
      whitneySnd L 1 = 4 ∧ whitneySnd L 2 = 6) ∧
    (∃ (P : Type) (hLat : Lattice P) (hBd : BoundedOrder P) (hFin : Fintype P)
        (hEq : DecidableEq P) (hLE : DecidableLE P) (hLT : DecidableLT P),
      letI := hLat; letI := hBd; letI := hFin; letI := hEq; letI := hLE; letI := hLT
      IsFinGeometricLattice P ∧ latRank (⊤ : P) = 3 ∧
      whitneySnd P 1 = 7 ∧ whitneySnd P 2 = 7) := by
  refine ⟨fun n => ⟨(isFinGeometricLattice_finset n).left,
      (isFinGeometricLattice_finPartRGS n).left⟩,
    whitneySnd_finPartRGS4.left, whitneySnd_finPartRGS4.right, ?_, ?_⟩
  · have hB4 := isFinGeometricLattice_finset 4
    have htop4 : latRank (⊤ : Finset (Fin 4)) = 4 := by
      change latRank (univ : Finset (Fin 4)) = 4
      rw [hB4.right, card_univ, Fintype.card_fin]
    rcases truncGeom_isGeometric_and_whitney hB4.left (k := 2) (by decide)
        (by rw [htop4]; decide) with ⟨hgeomU, hrU, hW1U, hW2U⟩
    have hW_B4 : ∀ j : ℕ,
        whitneySnd (Finset (Fin 4)) j = #(univ.filter fun S : Finset (Fin 4) => #S = j) := by
      intro j
      dsimp only [whitneySnd]
      refine congrArg Finset.card ?_
      ext S
      simp only [mem_filter, mem_univ, true_and, hB4.right]
    exact ⟨TruncGeom hB4.left 2, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hgeomU, hrU,
      hW1U.trans ((hW_B4 1).trans (by decide)),
      hW2U.trans ((hW_B4 2).trans (by decide))⟩
  · exact ⟨FanoSubspace, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, fanoSubspace_witness⟩

end Cslib.Order.LatticeCombinatorics
