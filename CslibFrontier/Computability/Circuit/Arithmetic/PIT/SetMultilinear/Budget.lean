/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.SetMultilinear.Caterpillar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Ring

/-!
# Integer coefficient budgets and nonnegative majorization for caterpillar decompositions

Differentiating an integer set-multilinear circuit `C : SMCircuit ℤ d t` can move folded scalar
constants across factors, so individual factors need not obey `2 ^ (|S| * β * (Δ + 1))`. This
module establishes two complementary global bounds:

1. An inductive gatewise budget predicate `SMCircuit.HasBudget`, initialized to
   `stdBudget C β i = 2 ^ (|B(i)| * β * (depthAt i + 1)) ≤ 2 ^ (d * β * (Δ + 1))` when `β ≥ 1`
   and all constants satisfy `|c| ≤ 2 ^ β`. Formal differentiation `diffAt` preserves the **exact
   same** gatewise budget (`hasBudget_diffAt`), bounding all folded constants (including
   unreachable gates) and all monomial coefficients across every factor of `caterpillarDecomp`.
2. Nonnegative majorization (`SMCircuit.absCircuit` and `SMCircuit.DomBy`): replacing every scalar
   constant `c` by `|c| ≥ 0` keeps pivot selection identical, so `caterpillarDecomp` produces
   factor-by-factor dominating nonnegative circuits with identical block partitions
   (`caterpillarDecomp_domBy`) to bound intermediate contraction
   tensors and the sum of absolute pairwise inner products.

## Main definitions

* `Cslib.Circuits.Arithmetic.SetMultilinearPIT.SMCircuit.HasConstBound`: gate constant cap `2 ^ β`.
* `SMCircuit.HasBudget`, `SMCircuit.stdBudget`: differentiation-invariant gatewise magnitude budget.
* `SMCircuit.DomGate`, `SMCircuit.DomBy`, `SMCircuit.absCircuit`: nonnegative circuit majorization.

## Main results

* `SMCircuit.hasBudget_stdBudget`, `SMCircuit.stdBudget_le`: initial budget for `β ≥ 1`.
* `SMCircuit.const_natAbs_le_of_hasBudget`, `SMCircuit.coeff_polyAt_natAbs_le_of_hasBudget`:
  all gate constants (including dead gates) and monomial coefficients obey the budget.
* `SMCircuit.hasBudget_diffAt`, `SMCircuit.hasBudget_caterpillarDecomp`: budget invariance across
  every differentiation step and output factor.
* `SMCircuit.coeff_poly_abs_le_of_domBy`, `SMCircuit.caterpillarDecomp_domBy`: coefficientwise and
  factor-by-factor domination by `C.absCircuit`.
-/

public section

namespace Cslib.Circuits.Arithmetic.SetMultilinearPIT

open Finset

namespace SMCircuit

variable {d t : ℕ}

/-! ### Integer coefficient budgets and nonnegative majorizing circuit -/

/-- Every leaf/scaling constant in an integer circuit `C` has magnitude at most `2 ^ β`. -/
@[expose] def HasConstBound (C : SMCircuit ℤ d t) (β : ℕ) : Prop :=
  ∀ i : Fin C.size, match C.gates i with
    | .var _ _ c => c.natAbs ≤ 2 ^ β
    | .scale _ c => c.natAbs ≤ 2 ^ β
    | _ => True

/-- Inductive multiplicative-additive magnitude budget preserved verbatim by `diffAt`, bounding
every scalar constant (including unreachable folded constants) and every monomial coefficient. -/
@[expose] def HasBudget (C : SMCircuit ℤ d t) (budget : Fin C.size → ℕ) : Prop :=
  (∀ i, 1 ≤ budget i) ∧
  ∀ i : Fin C.size, match C.gates i with
    | .var _ _ c => c.natAbs ≤ budget i
    | .zero _ => True
    | .scale g c => c.natAbs * budget (liftChild g) ≤ budget i
    | .add g₁ g₂ => budget (liftChild g₁) + budget (liftChild g₂) ≤ budget i
    | .mul g₁ g₂ => budget (liftChild g₁) * budget (liftChild g₂) ≤ budget i

/-- Standard bit-length budget `2 ^ (|B(i)| * β * (depthAt i + 1))`. -/
@[expose] def stdBudget (C : SMCircuit ℤ d t) (β : ℕ) (i : Fin C.size) : ℕ :=
  2 ^ ((C.blocks i).card * β * (C.depthAt i + 1))

/-- Gatewise upper bound `C.stdBudget β i ≤ 2 ^ (d * β * (C.depth + 1))`. -/
theorem stdBudget_le (C : SMCircuit ℤ d t) (β : ℕ) (i : Fin C.size) :
    C.stdBudget β i ≤ 2 ^ (d * β * (C.depth + 1)) := by
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hcard : (C.blocks i).card ≤ d := by
    calc (C.blocks i).card ≤ (Finset.univ : Finset (Fin d)).card :=
          Finset.card_le_univ _
      _ = d := Finset.card_fin d
  exact Nat.mul_le_mul (Nat.mul_le_mul_right β hcard) (Nat.succ_le_succ (C.depthAt_le_depth i))

/-- Every integer circuit with constant bound `2 ^ β` (`β ≥ 1`) and no degree-zero multiplication
gates satisfies `HasBudget (stdBudget C β)`. -/
theorem hasBudget_stdBudget (C : SMCircuit ℤ d t) {β : ℕ} (hβ : 1 ≤ β)
    (hcb : C.HasConstBound β) : C.HasBudget (C.stdBudget β) := by
  refine ⟨fun i => Nat.one_le_pow _ 2 (by norm_num), fun i => ?_⟩
  have ht := C.typed i; have hc := hcb i
  have hd_unfold := C.depthAt_eq i
  cases hg : C.gates i with
  | var j v c =>
    rw [hg] at hc ht hd_unfold
    simp only [stdBudget, ht, card_singleton, one_mul, hd_unfold, zero_add, mul_one]
    exact hc
  | zero _ => trivial
  | scale g c =>
    rw [hg] at hc ht hd_unfold
    have hpos : 1 ≤ (C.blocks (liftChild g)).card := Finset.card_pos.mpr (C.blocks_nonempty _)
    calc c.natAbs * C.stdBudget β (liftChild g)
        ≤ 2 ^ β * 2 ^ ((C.blocks (liftChild g)).card * β * (C.depthAt (liftChild g) + 1)) :=
          Nat.mul_le_mul_right _ hc
      _ = 2 ^ (β + (C.blocks (liftChild g)).card * β * (C.depthAt (liftChild g) + 1)) :=
          (pow_add _ _ _).symm
      _ ≤ 2 ^ ((C.blocks i).card * β * (C.depthAt i + 1)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          rw [ht, hd_unfold]; dsimp only
          have h1 : β ≤ (C.blocks (liftChild g)).card * β := Nat.le_mul_of_pos_left β hpos
          have : (C.blocks (liftChild g)).card * β * (C.depthAt (liftChild g) + 1 + 1) =
              (C.blocks (liftChild g)).card * β +
              (C.blocks (liftChild g)).card * β * (C.depthAt (liftChild g) + 1) := by ring
          omega
  | add g₁ g₂ =>
    rw [hg] at ht hd_unfold; rcases ht with ⟨h1, h2⟩
    set B := (C.blocks i).card; set m := max (C.depthAt (liftChild g₁)) (C.depthAt (liftChild g₂))
    have hB : 1 ≤ B := Finset.card_pos.mpr (C.blocks_nonempty i)
    have hBβ : 1 ≤ B * β := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hle1 : C.stdBudget β (liftChild g₁) ≤ 2 ^ (B * β * (m + 1)) := by
      rw [stdBudget, ← h1]
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_left _ _)))
    have hle2 : C.stdBudget β (liftChild g₂) ≤ 2 ^ (B * β * (m + 1)) := by
      rw [stdBudget, ← h2, ← h1]
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_right _ _)))
    calc C.stdBudget β (liftChild g₁) + C.stdBudget β (liftChild g₂)
        ≤ 2 ^ (B * β * (m + 1)) + 2 ^ (B * β * (m + 1)) := Nat.add_le_add hle1 hle2
      _ = 2 ^ (1 + B * β * (m + 1)) := by rw [pow_add, pow_one]; ring
      _ ≤ 2 ^ (B * β * (C.depthAt i + 1)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          rw [hd_unfold]; dsimp only
          change _ ≤ B * β * (m + 1 + 1)
          have : B * β * (m + 1 + 1) = B * β + B * β * (m + 1) := by ring
          omega
  | mul g₁ g₂ =>
    rw [hg] at ht hd_unfold; rcases ht with ⟨hdisj, hunion⟩
    set m := max (C.depthAt (liftChild g₁)) (C.depthAt (liftChild g₂))
    have hcard : (C.blocks i).card =
        (C.blocks (liftChild g₁)).card + (C.blocks (liftChild g₂)).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    calc C.stdBudget β (liftChild g₁) * C.stdBudget β (liftChild g₂)
        = 2 ^ ((C.blocks (liftChild g₁)).card * β * (C.depthAt (liftChild g₁) + 1) +
            (C.blocks (liftChild g₂)).card * β * (C.depthAt (liftChild g₂) + 1)) :=
          (pow_add _ _ _).symm
      _ ≤ 2 ^ ((C.blocks i).card * β * (C.depthAt i + 1)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have e1 : (C.blocks (liftChild g₁)).card * β * (C.depthAt (liftChild g₁) + 1) ≤
              (C.blocks (liftChild g₁)).card * β * (m + 1) :=
            Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_left _ _))
          have e2 : (C.blocks (liftChild g₂)).card * β * (C.depthAt (liftChild g₂) + 1) ≤
              (C.blocks (liftChild g₂)).card * β * (m + 1) :=
            Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_right _ _))
          have hB := C.depthAt_eq i; rw [hg] at hB
          rw [hcard, hB]; dsimp only
          change _ ≤ ((C.blocks (liftChild g₁)).card + (C.blocks (liftChild g₂)).card) * β *
            (m + 1 + 1)
          have hdist :
              ((C.blocks (liftChild g₁)).card + (C.blocks (liftChild g₂)).card) * β * (m + 1) =
              (C.blocks (liftChild g₁)).card * β * (m + 1) +
              (C.blocks (liftChild g₂)).card * β * (m + 1) := by ring
          have hstep :
              ((C.blocks (liftChild g₁)).card + (C.blocks (liftChild g₂)).card) * β * (m + 1) ≤
              ((C.blocks (liftChild g₁)).card + (C.blocks (liftChild g₂)).card) * β *
                (m + 1 + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
          omega

/-- Every scalar constant in a budgeted circuit (including unreachable gates) obeys
`|c| ≤ budget i`.
-/
theorem const_natAbs_le_of_hasBudget {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) (i : Fin C.size) :
    match C.gates i with
    | .var _ _ c => c.natAbs ≤ budget i
    | .scale _ c => c.natAbs ≤ budget i
    | _ => True := by
  have hi := hb.2 i
  cases hg : C.gates i with
  | var _ _ c => rw [hg] at hi; exact hi
  | zero _ => trivial
  | scale g c => rw [hg] at hi; exact le_trans (Nat.le_mul_of_pos_right _ (hb.1 (liftChild g))) hi
  | add _ _ => trivial
  | mul _ _ => trivial

/-- Every formal scalar derivative produced by `scalarDeriv` satisfies `|κ(i)| ≤ budget i`. -/
theorem scalarDeriv_natAbs_le_of_hasBudget {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    (C.scalarDeriv killed u i).natAbs ≤ budget i := by
  rw [scalarDeriv_eq]
  split_ifs
  · exact Nat.zero_le _
  · exact hb.1 i
  · have hi := hb.2 i
    cases hg : C.gates i with
    | var _ _ _ => exact Nat.zero_le _
    | zero _ => exact Nat.zero_le _
    | scale g c =>
      rw [hg] at hi; rw [Int.natAbs_mul]
      exact le_trans (Nat.mul_le_mul_left _
        (scalarDeriv_natAbs_le_of_hasBudget hb killed u (liftChild g))) hi
    | add g₁ g₂ =>
      rw [hg] at hi
      exact le_trans (Int.natAbs_add_le _ _) (le_trans (Nat.add_le_add
          (scalarDeriv_natAbs_le_of_hasBudget hb killed u (liftChild g₁))
          (scalarDeriv_natAbs_le_of_hasBudget hb killed u (liftChild g₂))) hi)
    | mul _ _ => exact Nat.zero_le _
  · exact Nat.zero_le _
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

/-- `diffAt` preserves `HasBudget` with the exact same gatewise budget function (including all
folded scalar constants on unreachable gates). -/
theorem hasBudget_diffAt {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) (killed : Finset (Fin C.size)) (u : Fin C.size) :
    (C.diffAt killed u).HasBudget budget := by
  refine ⟨hb.1, fun i => ?_⟩
  have hi := hb.2 i; dsimp only [diffAt]
  split_ifs
  · trivial
  · cases hg : C.gates i with
    | var _ _ _ => trivial
    | zero _ => trivial
    | scale g c => rw [hg] at hi; exact hi
    | add g₁ g₂ => rw [hg] at hi; exact hi
    | mul g₁ g₂ =>
      rw [hg] at hi; dsimp only
      split_ifs
      · exact le_trans (Nat.mul_le_mul_right _
          (scalarDeriv_natAbs_le_of_hasBudget hb killed u (liftChild g₁))) hi
      · exact hi
      · dsimp only at hi; rw [mul_comm] at hi
        exact le_trans (Nat.mul_le_mul_right _
          (scalarDeriv_natAbs_le_of_hasBudget hb killed u (liftChild g₂))) hi
      · exact hi
      · trivial
  · trivial
  · trivial
  · cases hg : C.gates i <;> rw [hg] at hi <;> exact hi

/-- Every monomial coefficient of gate `i` in a budgeted circuit satisfies
`|[x^m] polyAt i| ≤ budget i`.
-/
theorem coeff_polyAt_natAbs_le_of_hasBudget {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) (i : Fin C.size) (m : (Fin d × Fin t) →₀ ℕ) :
    ((C.polyAt i).coeff m).natAbs ≤ budget i := by
  have hi := hb.2 i; have ht := C.typed i
  rw [polyAt_eq]
  cases hg : C.gates i with
  | var j v c =>
    rw [hg] at hi; rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs
    · simpa only [mul_one] using hi
    · simp
  | zero _ => simp
  | scale g c =>
    rw [hg] at hi; rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]
    exact le_trans (Nat.mul_le_mul_left _
      (coeff_polyAt_natAbs_le_of_hasBudget hb (liftChild g) m)) hi
  | add g₁ g₂ =>
    rw [hg] at hi; rw [AddMonoidAlgebra.coeff_add]
    exact le_trans (Int.natAbs_add_le _ _) (le_trans (Nat.add_le_add
        (coeff_polyAt_natAbs_le_of_hasBudget hb (liftChild g₁) m)
        (coeff_polyAt_natAbs_le_of_hasBudget hb (liftChild g₂) m)) hi)
  | mul g₁ g₂ =>
    rw [hg] at hi ht
    rcases coeff_mul_eq_zero_or_split ht.1
      (C.isSetMultilinear_polyAt (liftChild g₁))
      (C.isSetMultilinear_polyAt (liftChild g₂)) m with h0 | ⟨m₁, m₂, hsp⟩
    · rw [h0]; exact Nat.zero_le _
    · rw [hsp, Int.natAbs_mul]
      exact le_trans (Nat.mul_le_mul (coeff_polyAt_natAbs_le_of_hasBudget hb (liftChild g₁) m₁)
        (coeff_polyAt_natAbs_le_of_hasBudget hb (liftChild g₂) m₂)) hi
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

/-- Every factor circuit produced by `caterpillarDecomp C D` inherits the exact gatewise `budget`
of `C` (combining with `hasBudget_stdBudget`, `stdBudget_le`, `const_natAbs_le_of_hasBudget`, and
`coeff_polyAt_natAbs_le_of_hasBudget` yields `2 ^ (d * β * (C.depth + 1))`). -/
theorem hasBudget_caterpillarDecomp {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) (D : ℕ) :
    ∀ term ∈ C.caterpillarDecomp D, ∀ F ∈ term,
      ∃ hsz : F.size = C.size, F.HasBudget (fun i => budget ⟨i.val, hsz ▸ i.isLt⟩) := by
  rw [caterpillarDecomp_eq]
  split_ifs with hcond
  · intro term hterm F hF
    rw [List.mem_flatMap] at hterm; rcases hterm with ⟨⟨⟨killed, u⟩, _⟩, _, hterm'⟩
    dsimp only at hterm'
    split_ifs at hterm' with hss
    · rw [List.mem_map] at hterm'
      rcases hterm' with ⟨rest, hrest, rfl⟩; rcases List.mem_cons.mp hF with rfl | hFr
      · refine ⟨rfl, hb.1, fun i => ?_⟩
        have hi := hb.2 i
        cases hg : C.gates i <;> rw [hg] at hi <;> exact hi
      · have hbd : (C.diffAt killed u).HasBudget budget := hasBudget_diffAt hb killed u
        exact hasBudget_caterpillarDecomp hbd D rest hrest F hFr
    · cases hterm'
  · intro term hterm F hF
    simp only [List.mem_singleton] at hterm; subst hterm
    simp only [List.mem_singleton] at hF; subst hF
    exact ⟨rfl, hb⟩
termination_by (C.blocks C.root).card
decreasing_by
  change ((C.diffAt killed u).blocks C.root).card < (C.blocks C.root).card
  dsimp only [diffAt]; rw [ite_eq_left hss]
  exact Finset.card_lt_card (Finset.sdiff_ssubset hss.subset (C.blocks_nonempty u))

/-- Gatewise domination `|c| ≤ c⁺` with `0 ≤ c⁺` and identical gate structure. -/
@[expose] def DomGate {i : ℕ} : SMGate ℤ d t i → SMGate ℤ d t i → Prop
  | .var j₁ v₁ c₁, .var j₂ v₂ c₂ => j₁ = j₂ ∧ v₁ = v₂ ∧ |c₁| ≤ c₂
  | .zero B₁, .zero B₂ => B₁ = B₂
  | .scale g₁ c₁, .scale g₂ c₂ => g₁ = g₂ ∧ |c₁| ≤ c₂
  | .add a₁ b₁, .add a₂ b₂ => a₁ = a₂ ∧ b₁ = b₂
  | .mul a₁ b₁, .mul a₂ b₂ => a₁ = a₂ ∧ b₁ = b₂
  | _, _ => False

/-- Circuit domination: `Cpos` has the same size, root, block types, and gate topology as `C`,
with nonnegative constants satisfying `|c| ≤ c⁺` at every gate. -/
structure DomBy (C Cpos : SMCircuit ℤ d t) : Prop where
  /-- Identical gate count. -/
  hsize : C.size = Cpos.size
  /-- Identical root index. -/
  hroot : C.root.val = Cpos.root.val
  /-- Identical block-set annotation at every index. -/
  hblocks : ∀ i : Fin C.size, C.blocks i = Cpos.blocks ⟨i.val, hsize ▸ i.isLt⟩
  /-- Identical gate shape with `|c| ≤ c⁺` on every leaf and scalar gate. -/
  hgates : ∀ i : Fin C.size, DomGate (C.gates i) (Cpos.gates ⟨i.val, hsize ▸ i.isLt⟩)

/-- Replace every scalar constant `c` of an integer circuit `C` by `|c| ≥ 0`. -/
@[expose] def absCircuit (C : SMCircuit ℤ d t) : SMCircuit ℤ d t :=
  C.mapConsts abs

theorem domBy_absCircuit (C : SMCircuit ℤ d t) : DomBy C C.absCircuit where
  hsize := rfl
  hroot := rfl
  hblocks _ := rfl
  hgates i := by cases h : C.gates i <;> simp [absCircuit, mapConsts, mapGate, h, DomGate]

theorem hasBudget_absCircuit {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) : C.absCircuit.HasBudget budget := by
  refine ⟨hb.1, fun i => ?_⟩
  have hi := hb.2 i
  cases h : C.gates i with
  | var _ _ c => rw [h] at hi; simpa [absCircuit, mapConsts, mapGate, h, Int.natAbs_abs] using hi
  | zero _ => simp [absCircuit, mapConsts, mapGate, h]
  | scale g c => rw [h] at hi; simpa [absCircuit, mapConsts, mapGate, h, Int.natAbs_abs] using hi
  | add _ _ => rw [h] at hi; simpa [absCircuit, mapConsts, mapGate, h] using hi
  | mul _ _ => rw [h] at hi; simpa [absCircuit, mapConsts, mapGate, h] using hi

/-- Monomial coefficients of `C` are bounded in absolute value by those of a dominating `Cpos`. -/
theorem coeff_abs_le_of_domBy {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos)
    (i : Fin C.size) (m : (Fin d × Fin t) →₀ ℕ) :
    |(C.polyAt i).coeff m| ≤ (Cpos.polyAt ⟨i.val, hd.hsize ▸ i.isLt⟩).coeff m := by
  have hg := hd.hgates i
  let j : Fin Cpos.size := ⟨i.val, hd.hsize ▸ i.isLt⟩
  rw [polyAt_eq C i, polyAt_eq Cpos j]
  cases h1 : C.gates i <;> cases h2 : Cpos.gates j <;> rw [h1, h2] at hg
  all_goals try exact False.elim hg
  · rcases hg with ⟨rfl, rfl, hc⟩
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs <;> simp [hc]
  · simp
  · rcases hg with ⟨rfl, hc⟩
    rename_i g c₁ c₂; simp only [MvPolynomial.coeff_C_mul, abs_mul]
    have ih := coeff_abs_le_of_domBy hd (liftChild g) m
    exact mul_le_mul hc ih (abs_nonneg _) (le_trans (abs_nonneg _) hc)
  · rcases hg with ⟨rfl, rfl⟩
    rename_i g₁ g₂; simp only [AddMonoidAlgebra.coeff_add]
    exact le_trans (abs_add_le _ _) (add_le_add (coeff_abs_le_of_domBy hd (liftChild g₁) m)
        (coeff_abs_le_of_domBy hd (liftChild g₂) m))
  · rcases hg with ⟨rfl, rfl⟩
    rename_i g₁ g₂; rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul]; have ih1 := coeff_abs_le_of_domBy hd (liftChild g₁) p.1
    have ih2 := coeff_abs_le_of_domBy hd (liftChild g₂) p.2
    exact mul_le_mul ih1 ih2 (abs_nonneg _) (le_trans (abs_nonneg _) ih1)
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

/-- Root coefficientwise absolute-value bound under `DomBy`. -/
theorem coeff_poly_abs_le_of_domBy {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos)
    (m : (Fin d × Fin t) →₀ ℕ) :
    |C.poly.coeff m| ≤ Cpos.poly.coeff m := by
  have h := coeff_abs_le_of_domBy hd C.root m
  have hr : (⟨C.root.val, hd.hsize ▸ C.root.isLt⟩ : Fin Cpos.size) = Cpos.root := Fin.ext hd.hroot
  rwa [hr] at h

private theorem scalarDeriv_abs_le_of_domBy {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    |C.scalarDeriv killed u i| ≤
      Cpos.scalarDeriv (killed.image fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩)
        ⟨u.val, hd.hsize ▸ u.isLt⟩ ⟨i.val, hd.hsize ▸ i.isLt⟩ := by
  let f : Fin C.size → Fin Cpos.size := fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩
  have hfinj : Function.Injective f := fun a b hab =>
    Fin.ext (congrArg (fun x : Fin Cpos.size => x.val) hab)
  rw [scalarDeriv_eq C, scalarDeriv_eq Cpos]
  have hmem : (⟨i.val, hd.hsize ▸ i.isLt⟩ : Fin Cpos.size) ∈ killed.image f ↔ i ∈ killed :=
    ⟨fun h => by rcases mem_image.mp h with ⟨a, ha, heq⟩; rwa [← hfinj heq],
     fun h => mem_image_of_mem f h⟩
  have hequ : (⟨i.val, hd.hsize ▸ i.isLt⟩ : Fin Cpos.size) = ⟨u.val, hd.hsize ▸ u.isLt⟩ ↔ i = u :=
    hfinj.eq_iff
  have hblk : Cpos.blocks ⟨i.val, hd.hsize ▸ i.isLt⟩ = Cpos.blocks ⟨u.val, hd.hsize ▸ u.isLt⟩ ↔
      C.blocks i = C.blocks u := by
    rw [← hd.hblocks i, ← hd.hblocks u]
  rw [show (killed.image fun k => (⟨k.val, hd.hsize ▸ k.isLt⟩ : Fin Cpos.size)) = killed.image f
    from rfl]
  simp only [hmem, hequ, hblk]
  split_ifs
  · simp
  · simp
  · have hg := hd.hgates i
    cases h1 : C.gates i <;> cases h2 : Cpos.gates (f i) <;> rw [h1, h2] at hg
    all_goals try exact False.elim hg
    · simp
    · simp
    · rcases hg with ⟨rfl, hc⟩
      rename_i g c₁ c₂; dsimp only
      rw [abs_mul]; have ih := scalarDeriv_abs_le_of_domBy hd killed u (liftChild g)
      exact mul_le_mul hc ih (abs_nonneg _) (le_trans (abs_nonneg _) hc)
    · rcases hg with ⟨rfl, rfl⟩
      rename_i g₁ g₂; dsimp only
      exact le_trans (abs_add_le _ _)
        (add_le_add (scalarDeriv_abs_le_of_domBy hd killed u (liftChild g₁))
          (scalarDeriv_abs_le_of_domBy hd killed u (liftChild g₂)))
    · simp
  · simp
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

private theorem domBy_diffAt {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos)
    (killed : Finset (Fin C.size)) (u : Fin C.size) :
    DomBy (C.diffAt killed u)
      (Cpos.diffAt (killed.image fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩)
        ⟨u.val, hd.hsize ▸ u.isLt⟩) := by
  let f : Fin C.size → Fin Cpos.size := fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩
  have hfinj : Function.Injective f := fun a b hab =>
    Fin.ext (congrArg (fun x : Fin Cpos.size => x.val) hab)
  have hmem : ∀ i, f i ∈ killed.image f ↔ i ∈ killed := fun i =>
    ⟨fun h => by rcases mem_image.mp h with ⟨a, ha, heq⟩; rwa [← hfinj heq],
     fun h => mem_image_of_mem f h⟩
  refine ⟨hd.hsize, hd.hroot, fun i => ?_, fun i0 => ?_⟩
  · dsimp only [diffAt]; rw [← hd.hblocks u, ← hd.hblocks i]
  · let i : Fin C.size := i0
    change DomGate ((C.diffAt killed u).gates i) ((Cpos.diffAt (killed.image f) (f u)).gates (f i))
    rw [diffAt_gates C killed u i, diffAt_gates Cpos (killed.image f) (f u) (f i)]
    have hbu : C.blocks u = Cpos.blocks (f u) := hd.hblocks u
    have hbi : C.blocks i = Cpos.blocks (f i) := hd.hblocks i; simp only [← hbu, ← hbi, hmem i]
    split_ifs with hsub hk
    · rfl
    · have hg := hd.hgates i
      cases h1 : C.gates i <;> cases h2 : Cpos.gates (f i) <;> rw [h1, h2] at hg
      all_goals try exact False.elim hg
      · rfl
      · rfl
      · exact hg
      · exact hg
      · rcases hg with ⟨rfl, rfl⟩
        rename_i g₁ g₂; dsimp only
        have hb1 : C.blocks (liftChild g₁) = Cpos.blocks (f (liftChild g₁)) :=
          hd.hblocks (liftChild g₁)
        have hb2 : C.blocks (liftChild g₂) = Cpos.blocks (f (liftChild g₂)) :=
          hd.hblocks (liftChild g₂)
        change DomGate (if C.blocks u = C.blocks (liftChild g₁) then _ else _)
          (if C.blocks u = Cpos.blocks (f (liftChild g₁)) then _ else _)
        rw [← hb1, ← hb2]
        split_ifs
        · exact ⟨rfl, scalarDeriv_abs_le_of_domBy hd killed u (liftChild g₁)⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, scalarDeriv_abs_le_of_domBy hd killed u (liftChild g₂)⟩
        · exact ⟨rfl, rfl⟩
        · rfl
    · rfl
    · rfl
    · exact hd.hgates i

private theorem pivotList_map_of_domBy {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos) (D : ℕ) :
    Cpos.pivotList D = (C.pivotList D).map fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩ := by
  let f : Fin C.size → Fin Cpos.size := fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩
  have hrange : List.finRange Cpos.size = (List.finRange C.size).map f := by
    apply List.ext_getElem
    · simp [hd.hsize]
    · intro n h1 h2; apply Fin.ext; simp [f]
  rw [pivotList, pivotList, hrange, List.filter_map]
  refine congrArg (List.map f) (List.filter_congr fun i _ => ?_)
  change Cpos.isPivotGate D (f i) = C.isPivotGate D i
  have hroot_eq : Cpos.blocks Cpos.root = C.blocks C.root := by
    have : f C.root = Cpos.root := Fin.ext hd.hroot; rw [← this, ← hd.hblocks C.root]
  unfold isPivotGate
  split_ifs with h2
  · have hg := hd.hgates i
    generalize C.gates i = gL at hg; generalize Cpos.gates (f i) = gR at hg
    cases gL <;> cases gR
    all_goals try exact False.elim hg
    · rfl
    · rfl
    · rfl
    · rfl
    · rcases hg with ⟨rfl, rfl⟩
      rename_i g₁ g₂; have hbi : C.blocks i = Cpos.blocks (f i) := hd.hblocks i
      have hb1 : C.blocks (liftChild g₁) = Cpos.blocks (f (liftChild g₁)) :=
        hd.hblocks (liftChild g₁)
      have hb2 : C.blocks (liftChild g₂) = Cpos.blocks (f (liftChild g₂)) :=
        hd.hblocks (liftChild g₂)
      change decide (Cpos.blocks (f i) ⊆ Cpos.blocks Cpos.root ∧
        D / 2 + 1 ≤ (Cpos.blocks (f i)).card ∧
        (Cpos.blocks (f (liftChild g₁))).card < D / 2 + 1 ∧
        (Cpos.blocks (f (liftChild g₂))).card < D / 2 + 1) = _
      rw [hroot_eq, ← hbi, ← hb1, ← hb2]
  · have hmin : (Cpos.blocks Cpos.root).min' (Cpos.blocks_nonempty Cpos.root) =
        (C.blocks C.root).min' (C.blocks_nonempty C.root) := by
      congr 1
    have hg := hd.hgates i; generalize C.gates i = gL at hg
    generalize Cpos.gates (f i) = gR at hg
    cases gL <;> cases gR
    all_goals try exact False.elim hg
    · rcases hg with ⟨rfl, rfl, _⟩; simp [hmin]
    · rfl
    · rfl
    · rfl
    · rfl

private theorem scanKilled_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (acc : Finset α) (l : List α) :
    scanKilled (acc.image f) (l.map f) =
      (scanKilled acc l).map fun p => (p.1.image f, f p.2) := by
  induction l generalizing acc with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.map_cons, scanKilled, ← Finset.image_insert]
    exact congrArg _ (ih (insert u acc))

private theorem forall₂_flatMap {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → List γ} {g : β → List δ} {l₁ : List α} {l₂ : List β}
    (hl : List.Forall₂ R l₁ l₂) (hfg : ∀ a b, R a b → List.Forall₂ S (f a) (g b)) :
    List.Forall₂ S (l₁.flatMap f) (l₂.flatMap g) :=
  List.rel_flatMap hl fun {_ _} hab => hfg _ _ hab

private theorem forall₂_attach_map {α β : Type*} (g : α → β) (l₁ : List α) {l₂ : List β}
    (heq : l₂ = l₁.map g) :
    List.Forall₂ (fun (a : {x // x ∈ l₁}) (b : {y // y ∈ l₂}) => b.val = g a.val)
      l₁.attach l₂.attach := by
  subst heq
  have hgen : ∀ (xs : List α) (hx : ∀ x ∈ xs, x ∈ l₁) (hy : ∀ y ∈ xs.map g, y ∈ l₁.map g),
      List.Forall₂ (fun (a : {x // x ∈ l₁}) (b : {y // y ∈ l₁.map g}) => b.val = g a.val)
        (xs.pmap Subtype.mk hx) ((xs.map g).pmap Subtype.mk hy) := by
    intro xs
    induction xs with
    | nil => intros; exact .nil
    | cons x rest ih => intro hx hy; exact .cons rfl (ih _ _)
  exact hgen l₁ (fun _ h => h) (fun _ h => h)

/-- Running `caterpillarDecomp` on `C` and any dominating nonnegative circuit `Cpos` (in
particular `C.absCircuit`) produces factor-by-factor dominating decompositions with identical
shapes and block partitions. -/
theorem caterpillarDecomp_domBy {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos) (D : ℕ) :
    List.Forall₂ (List.Forall₂ DomBy) (C.caterpillarDecomp D) (Cpos.caterpillarDecomp D) := by
  let f : Fin C.size → Fin Cpos.size := fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩
  have hroot_eq : Cpos.blocks Cpos.root = C.blocks C.root := by
    have : f C.root = Cpos.root := Fin.ext hd.hroot; rw [← this, ← hd.hblocks C.root]
  rw [caterpillarDecomp_eq C, caterpillarDecomp_eq Cpos]
  by_cases hcond : 1 ≤ D ∧ D < (C.blocks C.root).card
  · have hcond2 : 1 ≤ D ∧ D < (Cpos.blocks Cpos.root).card := by rwa [hroot_eq]
    rw [ite_eq_left hcond, ite_eq_left hcond2]
    have hscan : scanKilled ∅ (Cpos.pivotList D) =
        (scanKilled ∅ (C.pivotList D)).map fun p => (p.1.image f, f p.2) := by
      rw [pivotList_map_of_domBy hd D, ← Finset.image_empty (f := f)]
      exact scanKilled_map f ∅ (C.pivotList D)
    have hrel := forall₂_attach_map (fun p : Finset (Fin C.size) × Fin C.size =>
      (p.1.image f, f p.2)) (scanKilled ∅ (C.pivotList D)) hscan
    refine forall₂_flatMap hrel fun ⟨⟨killed, u⟩, _⟩ ⟨⟨killed', u'⟩, _⟩ heq => ?_
    dsimp only at heq ⊢; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hbu := hd.hblocks u
    by_cases hss : C.blocks u ⊂ C.blocks C.root
    · have hss2 : Cpos.blocks (f u) ⊂ Cpos.blocks Cpos.root := by rw [← hbu, hroot_eq]; exact hss
      rw [ite_eq_left hss, ite_eq_left hss2]
      have hdA : DomBy { C with root := u } { Cpos with root := f u } :=
        ⟨hd.hsize, rfl, hd.hblocks, hd.hgates⟩
      have hdB := domBy_diffAt hd killed u
      have hmap : ∀ {l₁ l₂ : List (List (SMCircuit ℤ d t))},
          List.Forall₂ (List.Forall₂ DomBy) l₁ l₂ →
          List.Forall₂ (List.Forall₂ DomBy)
            (l₁.map ({ C with root := u } :: ·)) (l₂.map ({ Cpos with root := f u } :: ·)) := by
        intro l₁ l₂ h
        induction h with
        | nil => exact .nil
        | cons hr _ ihr => exact .cons (.cons hdA hr) ihr
      exact hmap (caterpillarDecomp_domBy hdB D)
    · have hss2 : ¬ Cpos.blocks (f u) ⊂ Cpos.blocks Cpos.root := by
        rw [← hbu, hroot_eq]; exact hss
      rw [ite_eq_right hss, ite_eq_right hss2]; exact .nil
  · have hcond2 : ¬ (1 ≤ D ∧ D < (Cpos.blocks Cpos.root).card) := by rwa [hroot_eq]
    rw [ite_eq_right hcond, ite_eq_right hcond2]; exact .cons (.cons hd .nil) .nil
termination_by (C.blocks C.root).card
decreasing_by
  change ((C.diffAt killed u).blocks C.root).card < (C.blocks C.root).card
  dsimp only [diffAt]; rw [ite_eq_left hss]
  exact Finset.card_lt_card (Finset.sdiff_ssubset hss.subset (C.blocks_nonempty u))

end SMCircuit

end Cslib.Circuits.Arithmetic.SetMultilinearPIT
