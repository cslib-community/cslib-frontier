/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.AbelianShiftSocleCrux
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases

/-!
# Prime-Power Box Sperner Bound and Cotangent Dimension of Group-Algebra Ideals

Proves the de Bruijn–Tengbergen–Kruyswijk symmetric chain decomposition and Sperner bound on
mixed-radix discrete boxes `Box q = Π_{i : Fin m} Fin (q i)`, together with the prime-power
initial-ideal cotangent bound `cotangentDim F J ≤ middleLevelWidth (fun i => p ^ e i)` for every
ideal `J` of `F[Π_{i : Fin m} ZMod (p ^ e i)]` over a characteristic-`p` field `F`.

## Main results

- `exists_symChainDecomp`: symmetric chain decomposition of `Box q` via hook chains.
- `antichain_card_le_middleLevelWidth`: every coordinatewise antichain in `Box q` has size at most
  `middleLevelWidth q`.
- `antichain_card_avoiding_upperIdeal_two`: any antichain in a 2-factor box avoiding the upper
  ideal above `u` has size at most `(u 0).val + (u 1).val`.
- `cotangentDim_ideal_le_middleLevelWidth`: for every prime `p`, characteristic-`p` field `F`, and
  ideal `J ≤ F[Π_{i : Fin m} ZMod (p ^ e i)]`, `cotangentDim F J ≤ middleLevelWidth (p ^ e ·)`.
-/

@[expose] public section

namespace Cslib.Catalytic.BoxSperner

open AddMonoidAlgebra Submodule Cslib.Catalytic.AbelianShiftSocleCrux

/-- The mixed-radix discrete box `∏_{i : Fin m} {0, ..., q i - 1}`. -/
abbrev Box {m : ℕ} (q : Fin m → ℕ) := ∀ i : Fin m, Fin (q i)

/-- Coordinate sum (rank) of a point in `Box q`. -/
def boxWeight {m : ℕ} {q : Fin m → ℕ} (α : Box q) : ℕ :=
  ∑ i : Fin m, (α i).val

/-- Maximum rank `∑ i, (q i - 1)` in `Box q`. -/
def boxMaxWeight {m : ℕ} (q : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, (q i - 1)

/-- Middle-level width `M(q₁, ..., q_m)`, the size of rank `⌊boxMaxWeight q / 2⌋` in `Box q`. -/
def middleLevelWidth {m : ℕ} (q : Fin m → ℕ) : ℕ :=
  (Finset.univ.filter fun α : Box q => boxWeight α = boxMaxWeight q / 2).card

/-- Coordinatewise partial order on `Box q`. -/
def boxLE {m : ℕ} {q : Fin m → ℕ} (α β : Box q) : Prop :=
  ∀ i : Fin m, (α i).val ≤ (β i).val

private theorem box_eq_of_boxLE_of_weight_eq {m : ℕ} {q : Fin m → ℕ} {α β : Box q}
    (hle : boxLE α β) (hw : boxWeight α = boxWeight β) : α = β := by
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin m)), (α i).val = (β i).val :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hw
  exact funext fun i => Fin.ext (hall i (Finset.mem_univ i))

private theorem hookChain_comparable {m : ℕ} {q : Fin (m + 1) → ℕ} {ι : Type}
    (cid : Box (fun i : Fin m => q i.succ) → ι) (lo : ι → ℕ)
    (hbnd : ∀ x : Box (fun i : Fin m => q i.succ),
      lo (cid x) ≤ boxWeight x ∧ boxWeight x ≤ boxMaxWeight (fun i => q i.succ) - lo (cid x))
    {c : ι} {u v : Box q}
    (hcu : cid (fun i => u i.succ) = c) (hcv : cid (fun i => v i.succ) = c)
    (huv : boxLE (fun i => u i.succ) (fun i => v i.succ))
    (hmin : min (boxWeight (fun i => u i.succ) - lo c) (q 0 - 1 - (u 0).val) =
      min (boxWeight (fun i => v i.succ) - lo c) (q 0 - 1 - (v 0).val)) :
    boxLE u v ∨ boxLE v u := by
  have hwu : boxWeight (fun i => u i.succ) ≤ boxWeight (fun i => v i.succ) :=
    Finset.sum_le_sum fun i _ => huv i
  have hbu := hbnd (fun i => u i.succ); rw [hcu] at hbu
  have hbv := hbnd (fun i => v i.succ); rw [hcv] at hbv
  have hu0 := (u 0).isLt; have hv0 := (v 0).isLt
  by_cases hteq : boxWeight (fun i : Fin m => u i.succ) = boxWeight (fun i : Fin m => v i.succ)
  · have heq : (fun i : Fin m => u i.succ) = (fun i : Fin m => v i.succ) :=
      box_eq_of_boxLE_of_weight_eq huv hteq
    have heq' : ∀ j : Fin m, (u j.succ).val = (v j.succ).val := fun j =>
      congrArg Fin.val (congr_fun heq j)
    by_cases h0 : (u 0).val ≤ (v 0).val
    · exact Or.inl fun i => Fin.cases h0 (fun j => (heq' j).le) i
    · exact Or.inr fun i => Fin.cases (by omega) (fun j => (heq' j).ge) i
  · have h0 : (u 0).val ≤ (v 0).val := by omega
    exact Or.inl fun i => Fin.cases h0 (fun j => huv j) i

private theorem hookChain_covers_rank {m : ℕ} {q : Fin (m + 1) → ℕ} {ι : Type}
    (cid : Box (fun i : Fin m => q i.succ) → ι) (lo : ι → ℕ)
    (h2lo : ∀ c : ι, 2 * lo c ≤ boxMaxWeight (fun i => q i.succ))
    (hcov : ∀ c : ι, ∀ w, lo c ≤ w → w ≤ boxMaxWeight (fun i => q i.succ) - lo c →
      ∃ x : Box (fun i : Fin m => q i.succ), cid x = c ∧ boxWeight x = w)
    (c : ι) (r : ℕ) (hL : r < boxMaxWeight (fun i => q i.succ) - 2 * lo c + 1)
    (hk' : r < q 0) (w : ℕ) (hlo : lo c + r ≤ w)
    (hhi : w ≤ (q 0 - 1) + boxMaxWeight (fun i => q i.succ) - (lo c + r)) :
    ∃ x : Box q, cid (fun i => x i.succ) = c ∧
      min (boxWeight (fun i => x i.succ) - lo c) (q 0 - 1 - (x 0).val) = r ∧
      boxWeight x = w := by
  have h2 := h2lo c
  have hwt : ∀ x : Box q, boxWeight x = (x 0).val + boxWeight (fun i => x i.succ) := fun x =>
    Fin.sum_univ_succ _
  by_cases hcase : w ≤ lo c + (q 0 - 1)
  · rcases hcov c (lo c + r) (by omega) (by omega) with ⟨x', hx'c, hx'w⟩
    let y : Fin (q 0) := ⟨w - (lo c + r), by omega⟩
    let x : Box q := Fin.cons y x'
    have hsx : (fun i : Fin m => x i.succ) = x' := funext fun _ => rfl
    refine ⟨x, hsx ▸ hx'c, ?_, ?_⟩
    · rw [hsx, hx'w]; change min _ (q 0 - 1 - y.val) = r; dsimp only [y]; omega
    · rw [hwt, hsx, hx'w]; change (w - (lo c + r)) + (lo c + r) = w; omega
  · rcases hcov c (w - (q 0 - 1 - r)) (by omega) (by omega) with ⟨x', hx'c, hx'w⟩
    let y : Fin (q 0) := ⟨q 0 - 1 - r, by omega⟩
    let x : Box q := Fin.cons y x'
    have hsx : (fun i : Fin m => x i.succ) = x' := funext fun _ => rfl
    refine ⟨x, hsx ▸ hx'c, ?_, ?_⟩
    · rw [hsx, hx'w]; change min _ (q 0 - 1 - y.val) = r; dsimp only [y]; omega
    · rw [hwt, hsx, hx'w]; change (q 0 - 1 - r) + (w - (q 0 - 1 - r)) = w; omega

/-- **de Bruijn–Tengbergen–Kruyswijk Symmetric Chain Decomposition:** every mixed-radix box
`Box q` (`∀ i, 0 < q i`) admits a partition into symmetric chains indexed by a finite type `ι`. -/
theorem exists_symChainDecomp : ∀ {m : ℕ} (q : Fin m → ℕ), (∀ i, 0 < q i) →
    ∃ (ι : Type) (_ : Fintype ι) (cid : Box q → ι) (lo : ι → ℕ),
      (∀ x y : Box q, cid x = cid y → boxLE x y ∨ boxLE y x) ∧
      (∀ c : ι, 2 * lo c ≤ boxMaxWeight q) ∧
      (∀ c : ι, ∀ w, lo c ≤ w → w ≤ boxMaxWeight q - lo c →
        ∃ x : Box q, cid x = c ∧ boxWeight x = w) ∧
      (∀ x : Box q, lo (cid x) ≤ boxWeight x ∧ boxWeight x ≤ boxMaxWeight q - lo (cid x))
  | 0, q, _ => by
    refine ⟨Unit, inferInstance, fun _ => (), fun _ => 0, fun _ _ _ => Or.inl (fun i => i.elim0),
      fun _ => Nat.zero_le _, fun _ w _ hw => ⟨fun i => i.elim0, rfl, ?_⟩,
      fun x => ⟨Nat.zero_le _, by simp [boxWeight, boxMaxWeight]⟩⟩
    have : boxMaxWeight q = 0 := by simp [boxMaxWeight]
    simp only [boxWeight, Finset.univ_eq_empty, Finset.sum_empty]; omega
  | m + 1, q, hq => by
    let q' : Fin m → ℕ := fun i => q i.succ
    rcases exists_symChainDecomp q' (fun i => hq i.succ) with
      ⟨ι, _, cid, lo, hcomp, h2lo, hcov, hbnd⟩
    have hW' : boxMaxWeight q = (q 0 - 1) + boxMaxWeight q' := Fin.sum_univ_succ _
    let L : ι → ℕ := fun c => boxMaxWeight q' - 2 * lo c + 1
    let ι' := Σ c : ι, Fin (min (L c) (q 0))
    let cid' : Box q → ι' := fun x =>
      let c := cid (fun i => x i.succ)
      let r := min (boxWeight (fun i => x i.succ) - lo c) (q 0 - 1 - (x 0).val)
      have hr : r < min (L c) (q 0) := by
        have hb := hbnd (fun i => x i.succ); have h2 := h2lo c; have hx0 := (x 0).isLt
        dsimp only [L, r, c]; exact lt_min (by omega) (by omega)
      ⟨c, ⟨r, hr⟩⟩
    refine ⟨ι', inferInstance, cid', fun ⟨c, r⟩ => lo c + r.val, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      have hc : cid (fun i => x i.succ) = cid (fun i => y i.succ) := congrArg Sigma.fst hxy
      have hr : (cid' x).2.val = (cid' y).2.val := congrArg (fun p : ι' => p.2.val) hxy
      dsimp only [cid'] at hr; rw [hc] at hr
      rcases hcomp _ _ hc with h1 | h2
      · exact hookChain_comparable cid lo hbnd hc rfl h1 hr
      · exact (hookChain_comparable cid lo hbnd rfl hc h2 hr.symm).symm
    · rintro ⟨c, ⟨r, hr⟩⟩
      have h2 := h2lo c; have hL : r < L c := lt_of_lt_of_le hr (min_le_left _ _)
      have hk' : r < q 0 := lt_of_lt_of_le hr (min_le_right _ _)
      rw [hW']; dsimp only [L] at hL ⊢; omega
    · rintro ⟨c, ⟨r, hr⟩⟩ w hlo hhi
      have hL : r < L c := lt_of_lt_of_le hr (min_le_left _ _)
      have hk' : r < q 0 := lt_of_lt_of_le hr (min_le_right _ _)
      rw [hW'] at hhi; dsimp only [L] at hL hlo hhi
      rcases hookChain_covers_rank cid lo h2lo hcov c r hL hk' w hlo hhi with ⟨x, hxc, hxr, hxw⟩
      refine ⟨x, Sigma.ext hxc ((Fin.heq_ext_iff (by dsimp only [cid']; rw [hxc])).mpr ?_), hxw⟩
      dsimp only [cid']; rw [hxc]; exact hxr
    · intro x
      have hb := hbnd (fun i => x i.succ); have h2 := h2lo (cid (fun i => x i.succ))
      have hx0 := (x 0).isLt
      have hwt : boxWeight x = (x 0).val + boxWeight (fun i => x i.succ) := Fin.sum_univ_succ _
      rw [hwt, hW']; dsimp only [cid']; omega

/-- **Mixed-Radix Sperner Theorem:** every coordinatewise antichain in `Box q` (`∀ i, 0 < q i`)
has cardinality at most `middleLevelWidth q`. -/
theorem antichain_card_le_middleLevelWidth {m : ℕ} (q : Fin m → ℕ) (hq : ∀ i, 0 < q i)
    (A : Finset (Box q)) (hA : ∀ α ∈ A, ∀ β ∈ A, boxLE α β → α = β) :
    A.card ≤ middleLevelWidth q := by
  classical
  rcases exists_symChainDecomp q hq with ⟨ι, _, cid, lo, hcomp, h2lo, hcov, _⟩
  have hmid : ∀ c : ι, ∃ x : Box q, cid x = c ∧ boxWeight x = boxMaxWeight q / 2 := fun c =>
    hcov c (boxMaxWeight q / 2) (by have := h2lo c; omega) (by have := h2lo c; omega)
  let f : Box q → Box q := fun α => (hmid (cid α)).choose
  refine Finset.card_le_card_of_injOn f (fun α _ => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hmid (cid α)).choose_spec.2⟩) (fun α hα β hβ hfab => ?_)
  have hcid : cid α = cid β := by
    have h1 := (hmid (cid α)).choose_spec.1; have h2 := (hmid (cid β)).choose_spec.1
    rw [← h1, ← h2]; exact congrArg cid hfab
  rcases hcomp α β hcid with h1 | h2
  · exact hA α hα β hβ h1
  · exact (hA β hβ α hα h2).symm

/-- **Two-Factor Upper-Ideal Chain Cover:** in any 2-factor box `Box q`, every coordinatewise
antichain `A` disjoint from `{x | boxLE u x}` has cardinality at most `(u 0).val + (u 1).val`. -/
theorem antichain_card_avoiding_upperIdeal_two (q : Fin 2 → ℕ) (u : Box q)
    (A : Finset (Box q)) (hA : ∀ α ∈ A, ∀ β ∈ A, boxLE α β → α = β)
    (hdisj : ∀ α ∈ A, ¬boxLE u α) :
    A.card ≤ (u 0).val + (u 1).val := by
  classical
  let A₀ := A.filter fun α => (α 0).val < (u 0).val
  let A₁ := A.filter fun α => ¬((α 0).val < (u 0).val)
  have hpart : A.card = A₀.card + A₁.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not A _ _),
      Finset.filter_union_filter_not_eq]
  have h0 : A₀.card ≤ (u 0).val := by
    have hinj := Finset.card_le_card_of_injOn (s := A₀) (t := Finset.range (u 0).val)
      (fun α : Box q => (α 0).val)
      (fun α hα => Finset.mem_range.mpr (Finset.mem_filter.mp hα).2)
      (fun α hα β hβ heq => by
        have hαA := (Finset.mem_filter.mp hα).1; have hβA := (Finset.mem_filter.mp hβ).1
        have heq' : (α 0).val = (β 0).val := heq
        by_cases h1 : (α 1).val ≤ (β 1).val
        · exact hA α hαA β hβA (fun i => by fin_cases i <;> dsimp <;> omega)
        · exact (hA β hβA α hαA (fun i => by fin_cases i <;> dsimp <;> omega)).symm)
    simpa only [Finset.card_range] using hinj
  have h1 : A₁.card ≤ (u 1).val := by
    have hinj := Finset.card_le_card_of_injOn (s := A₁) (t := Finset.range (u 1).val)
      (fun α : Box q => (α 1).val)
      (fun α hα => Finset.mem_range.mpr (by
        have hαA := (Finset.mem_filter.mp hα).1
        have hge : (u 0).val ≤ (α 0).val := Nat.le_of_not_lt (Finset.mem_filter.mp hα).2
        change (α 1).val < (u 1).val
        by_contra hge1
        exact hdisj α hαA (fun i => by fin_cases i <;> dsimp <;> omega)))
      (fun α hα β hβ heq => by
        have hαA := (Finset.mem_filter.mp hα).1; have hβA := (Finset.mem_filter.mp hβ).1
        have heq' : (α 1).val = (β 1).val := heq
        by_cases h0le : (α 0).val ≤ (β 0).val
        · exact hA α hαA β hβA (fun i => by fin_cases i <;> dsimp <;> omega)
        · exact (hA β hβA α hαA (fun i => by fin_cases i <;> dsimp <;> omega)).symm)
    simpa only [Finset.card_range] using hinj
  omega

/-- For a 1-factor box `Box q`, `middleLevelWidth q ≤ 1`. -/
theorem middleLevelWidth_one_le (q : Fin 1 → ℕ) : middleLevelWidth q ≤ 1 := by
  refine Finset.card_le_one.mpr fun α hα β hβ => funext fun i => Fin.ext ?_
  have h1 := (Finset.mem_filter.mp hα).2
  have h2 := (Finset.mem_filter.mp hβ).2
  simp only [boxWeight, Fin.sum_univ_one] at h1 h2
  fin_cases i; exact h1.trans h2.symm

/-- For a 2-factor box `Box q`, `middleLevelWidth q ≤ min (q 0) (q 1)`. -/
theorem middleLevelWidth_two_prod (q : Fin 2 → ℕ) :
    middleLevelWidth q ≤ min (q 0) (q 1) := by
  classical
  unfold middleLevelWidth
  refine le_min ?_ ?_
  · have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun α : Box q =>
        boxWeight α = boxMaxWeight q / 2) (t := (Finset.univ : Finset (Fin (q 0))))
      (fun α : Box q => α 0) (fun _ _ => Finset.mem_univ _) (fun α hα β hβ h0 => funext fun i => by
        have h1 := (Finset.mem_filter.mp hα).2; have h2 := (Finset.mem_filter.mp hβ).2
        have h0' : (α 0).val = (β 0).val := congrArg Fin.val h0
        simp only [boxWeight, Fin.sum_univ_two] at h1 h2
        fin_cases i
        · exact h0
        · exact Fin.ext (by dsimp; omega))
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  · have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun α : Box q =>
        boxWeight α = boxMaxWeight q / 2) (t := (Finset.univ : Finset (Fin (q 1))))
      (fun α : Box q => α 1) (fun _ _ => Finset.mem_univ _)
      (fun α hα β hβ h1eq => funext fun i => by
        have h1 := (Finset.mem_filter.mp hα).2; have h2 := (Finset.mem_filter.mp hβ).2
        have h1' : (α 1).val = (β 1).val := congrArg Fin.val h1eq
        simp only [boxWeight, Fin.sum_univ_two] at h1 h2
        fin_cases i
        · exact Fin.ext (by dsimp; omega)
        · exact h1eq)
    simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- For the Boolean cube `Box (fun _ : Fin m => 2)`, `middleLevelWidth = Nat.choose m (m / 2)`. -/
theorem middleLevelWidth_bool (m : ℕ) :
    middleLevelWidth (fun _ : Fin m => 2) = Nat.choose m (m / 2) := by
  classical
  have hmax : boxMaxWeight (fun _ : Fin m => 2) = m := by simp [boxMaxWeight]
  have hpow : (Finset.powersetCard (m / 2) (Finset.univ : Finset (Fin m))).card =
      Nat.choose m (m / 2) := by simp
  rw [middleLevelWidth, hmax, ← hpow]
  have hwt : ∀ α : Box (fun _ : Fin m => 2),
      boxWeight α = (Finset.univ.filter fun i : Fin m => (α i).val = 1).card := fun α => by
    rw [boxWeight, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (α i).val < 2 := (α i).isLt
    split_ifs <;> omega
  refine Finset.card_bij (fun α _ => Finset.univ.filter fun i : Fin m => (α i).val = 1)
    (fun α hα => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [← hwt α]; exact (Finset.mem_filter.mp hα).2⟩)
    (fun α _ β _ h => funext fun i => Fin.ext (by
      have hαi : (α i).val < 2 := (α i).isLt; have hβi : (β i).val < 2 := (β i).isLt
      have hmem : (α i).val = 1 ↔ (β i).val = 1 := by
        have := Finset.ext_iff.mp h i; simpa using this
      omega))
    (fun s hs => ⟨fun i => if i ∈ s then (⟨1, by omega⟩ : Fin 2) else (⟨0, by omega⟩ : Fin 2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hwt]; convert (Finset.mem_powersetCard.mp hs).2
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hi <;> simp [hi]⟩,
      by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
         split_ifs with hi <;> simp [hi]⟩)

/-! ### Prime-Power Group-Algebra Monomial Basis and Ascending Deglex Initial Ideals -/

private def deglexLT {m : ℕ} {q : Fin m → ℕ} (α β : Box q) : Prop :=
  boxWeight α < boxWeight β ∨
    (boxWeight α = boxWeight β ∧
      ∃ i : Fin m, (α i).val < (β i).val ∧ ∀ j < i, (α j).val = (β j).val)

private theorem deglexLT_irrefl {m : ℕ} {q : Fin m → ℕ} (α : Box q) : ¬deglexLT α α := by
  rintro (h | ⟨_, i, hi, _⟩) <;> omega

private theorem deglexLT_trans {m : ℕ} {q : Fin m → ℕ} {α β γ : Box q}
    (h₁ : deglexLT α β) (h₂ : deglexLT β γ) : deglexLT α γ := by
  rcases h₁ with hw₁ | ⟨hw₁, i₁, hi₁, hpre₁⟩ <;> rcases h₂ with hw₂ | ⟨hw₂, i₂, hi₂, hpre₂⟩
  · exact Or.inl (lt_trans hw₁ hw₂)
  · exact Or.inl (hw₂ ▸ hw₁)
  · exact Or.inl (hw₁.symm ▸ hw₂)
  · right; refine ⟨hw₁.trans hw₂, ?_⟩
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact ⟨i₁, by rw [← hpre₂ i₁ hlt]; exact hi₁,
        fun j hj => (hpre₁ j hj).trans (hpre₂ j (lt_trans hj hlt))⟩
    · exact ⟨i₁, lt_trans hi₁ hi₂, fun j hj => (hpre₁ j hj).trans (hpre₂ j hj)⟩
    · exact ⟨i₂, by rw [hpre₁ i₂ hgt]; exact hi₂,
        fun j hj => (hpre₁ j (lt_trans hj hgt)).trans (hpre₂ j hj)⟩

private theorem deglexLT_trichotomy {m : ℕ} {q : Fin m → ℕ} (α β : Box q) :
    deglexLT α β ∨ α = β ∨ deglexLT β α := by
  rcases lt_trichotomy (boxWeight α) (boxWeight β) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · by_cases hab : α = β
    · exact Or.inr (Or.inl hab)
    · have hex : ∃ i : Fin m, (α i).val ≠ (β i).val := by
        by_contra hall; push Not at hall
        exact hab (funext fun i => Fin.ext (hall i))
      classical
      let s := Finset.univ.filter fun i : Fin m => (α i).val ≠ (β i).val
      have hs : s.Nonempty :=
        let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ := s.min' hs
      have hi₀ : (α i₀).val ≠ (β i₀).val := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
      have hpre : ∀ j < i₀, (α j).val = (β j).val := fun j hj => by
        by_contra hne
        exact not_le_of_gt hj (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
      rcases lt_or_gt_of_ne hi₀ with h1 | h2
      · exact Or.inl (Or.inr ⟨heq, i₀, h1, hpre⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, i₀, h2, fun j hj => (hpre j hj).symm⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private theorem deglexLT_add {m : ℕ} {q : Fin m → ℕ} {α β γ α' β' : Box q}
    (h : deglexLT α β) (hα : ∀ i, (α' i).val = (α i).val + (γ i).val)
    (hβ : ∀ i, (β' i).val = (β i).val + (γ i).val) : deglexLT α' β' := by
  have hwα : boxWeight α' = boxWeight α + boxWeight γ := by
    simp only [boxWeight, hα, Finset.sum_add_distrib]
  have hwβ : boxWeight β' = boxWeight β + boxWeight γ := by
    simp only [boxWeight, hβ, Finset.sum_add_distrib]
  rcases h with hw | ⟨hw, i, hi, hpre⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, i, by rw [hα, hβ]; omega, fun j hj => by rw [hα, hβ, hpre j hj]⟩

private theorem exists_deglex_min {m : ℕ} {q : Fin m → ℕ} (s : Finset (Box q)) (hs : s.Nonempty) :
    ∃ α ∈ s, ∀ β ∈ s, ¬deglexLT β α := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s has ih =>
    by_cases hse : s.Nonempty
    · rcases ih hse with ⟨b, hbs, hbmin⟩
      rcases deglexLT_trichotomy a b with hlt | heq | hgt
      · refine ⟨a, Finset.mem_insert_self a s, fun β hβ => ?_⟩
        rcases Finset.mem_insert.mp hβ with rfl | hβs
        · exact deglexLT_irrefl _
        · exact fun h => hbmin β hβs (deglexLT_trans h hlt)
      · refine ⟨b, Finset.mem_insert_of_mem hbs, fun β hβ => ?_⟩
        rcases Finset.mem_insert.mp hβ with rfl | hβs
        · rw [heq]; exact deglexLT_irrefl _
        · exact hbmin β hβs
      · refine ⟨b, Finset.mem_insert_of_mem hbs, fun β hβ => ?_⟩
        rcases Finset.mem_insert.mp hβ with rfl | hβs
        · exact fun h => deglexLT_irrefl _ (deglexLT_trans h hgt)
        · exact hbmin β hβs
    · rw [Finset.not_nonempty_iff_eq_empty] at hse; subst hse
      exact ⟨a, Finset.mem_singleton_self a, fun β hβ => by
        rw [Finset.mem_singleton.mp hβ]; exact deglexLT_irrefl a⟩

private theorem charP_addMonoidAlgebra (F : Type*) [Field F] (G : Type*) [AddCommGroup G]
    (p : ℕ) [CharP F p] : CharP (AddMonoidAlgebra F G) p :=
  ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff F p n]
    constructor
    · intro h
      have := congrArg (fun a : AddMonoidAlgebra F G => a.coeff 0) h
      simpa [AddMonoidAlgebra.one_def, Finsupp.single_apply] using this
    · intro h
      rw [← map_natCast (algebraMap F (AddMonoidAlgebra F G)), h, map_zero]⟩

private noncomputable def xGen (F : Type*) [Field F] {m : ℕ} (q : Fin m → ℕ)
    (i : Fin m) : AddMonoidAlgebra F (∀ j : Fin m, ZMod (q j)) :=
  single (Pi.single i 1) 1 - 1

private noncomputable def boxMonom (F : Type*) [Field F] {m : ℕ} (q : Fin m → ℕ)
    (α : Box q) : AddMonoidAlgebra F (∀ j : Fin m, ZMod (q j)) :=
  ∏ i : Fin m, xGen F q i ^ (α i).val

private theorem xGen_pow_eq_zero (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ) (i : Fin m) :
    xGen F (fun j => p ^ e j) i ^ (p ^ e i) = 0 := by
  classical
  have : CharP (AddMonoidAlgebra F (∀ j : Fin m, ZMod (p ^ e j))) p :=
    charP_addMonoidAlgebra F _ p
  dsimp only [xGen]
  rw [sub_pow_char_pow, one_pow, AddMonoidAlgebra.single_pow, one_pow]
  have hns : (p ^ e i) • (Pi.single i (1 : ZMod (p ^ e i)) : ∀ j, ZMod (p ^ e j)) = 0 := by
    ext j; simp only [Pi.smul_apply, Pi.zero_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  rw [hns, ← AddMonoidAlgebra.one_def, sub_self]

private theorem boxMonom_mul (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ) (α β : Box (fun i => p ^ e i)) :
    boxMonom F (fun i => p ^ e i) α * boxMonom F (fun i => p ^ e i) β =
      if h : ∀ i, (α i).val + (β i).val < p ^ e i then
        boxMonom F (fun i => p ^ e i) (fun i => ⟨(α i).val + (β i).val, h i⟩)
      else 0 := by
  classical
  dsimp only [boxMonom]
  rw [← Finset.prod_mul_distrib]
  simp_rw [← pow_add]
  split_ifs with h
  · rfl
  · push Not at h; rcases h with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [← Nat.add_sub_of_le hi₀, pow_add, xGen_pow_eq_zero F p e i₀, zero_mul]

private theorem span_boxMonom_eq_top (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ) :
    Submodule.span F (Set.range (boxMonom F (fun i => p ^ e i))) = ⊤ := by
  classical
  let q : Fin m → ℕ := fun i => p ^ e i
  have hqpos : ∀ i, 0 < q i := fun i => pow_pos (Fact.out : p.Prime).pos _
  have : ∀ i, NeZero (q i) := fun i => ⟨(hqpos i).ne'⟩
  have hclosed : ∀ x ∈ Submodule.span F (Set.range (boxMonom F q)),
      ∀ y ∈ Submodule.span F (Set.range (boxMonom F q)),
      x * y ∈ Submodule.span F (Set.range (boxMonom F q)) := fun x hx y hy => by
    refine Submodule.span_induction (fun _ ⟨α, hα⟩ => ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ => by rw [add_mul]; exact add_mem h₁ h₂)
      (fun r _ _ ih => by rw [smul_mul_assoc]; exact smul_mem _ r ih) hx
    subst hα
    refine Submodule.span_induction (fun _ ⟨β, hβ⟩ => ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ => by rw [mul_add]; exact add_mem h₁ h₂)
      (fun r _ _ ih => by rw [mul_smul_comm]; exact smul_mem _ r ih) hy
    subst hβ; rw [boxMonom_mul F p e]
    split_ifs with h
    · exact subset_span ⟨_, rfl⟩
    · exact zero_mem _
  have hone : (1 : AddMonoidAlgebra F (∀ i, ZMod (q i))) ∈
      Submodule.span F (Set.range (boxMonom F q)) :=
    subset_span ⟨fun i => ⟨0, hqpos i⟩, by simp [boxMonom]⟩
  have hxmem : ∀ i : Fin m, xGen F q i ∈ Submodule.span F (Set.range (boxMonom F q)) := fun i => by
    by_cases hqi : q i = 1
    · have hpow1 : xGen F q i ^ q i = 0 := xGen_pow_eq_zero F p e i
      have h0 : xGen F q i = 0 := by simpa [hqi] using hpow1
      rw [h0]; exact zero_mem _
    · refine subset_span ⟨fun j => if hji : j = i then ⟨1, hji ▸ by have := hqpos i; omega⟩
        else ⟨0, hqpos j⟩, ?_⟩
      dsimp only [boxMonom]
      rw [Finset.prod_eq_single i (fun j _ hji => by simp [hji]) (by simp)]
      simp
  have hpow_mem : ∀ {x}, x ∈ Submodule.span F (Set.range (boxMonom F q)) →
      ∀ n : ℕ, x ^ n ∈ Submodule.span F (Set.range (boxMonom F q)) := fun hx n => by
    induction n with
    | zero => simpa using hone
    | succ n ih => rw [pow_succ]; exact hclosed _ ih _ hx
  rw [eq_top_iff]; intro a _
  refine induction_linear a (zero_mem _) (fun _ _ h₁ h₂ => add_mem h₁ h₂) fun g c => ?_
  rw [show single g c = c • single g (1 : F) by rw [smul_single, smul_eq_mul, mul_one]]
  refine smul_mem _ c ?_
  have hsg : single g (1 : F) = ∏ i : Fin m, (1 + xGen F q i) ^ (g i).val := by
    have h1 : ∀ i, 1 + xGen F q i = single (Pi.single i (1 : ZMod (q i))) (1 : F) := fun i => by
      dsimp only [xGen]; abel
    simp_rw [h1, AddMonoidAlgebra.single_pow, one_pow]
    have hprod : ∀ s : Finset (Fin m),
        ∏ i ∈ s, single ((g i).val • Pi.single i (1 : ZMod (q i))) (1 : F) =
          single (∑ i ∈ s, (g i).val • Pi.single i (1 : ZMod (q i))) (1 : F) := fun s =>
      Finset.induction_on s (by simp [AddMonoidAlgebra.one_def]) fun i s his ih => by
        rw [Finset.prod_insert his, Finset.sum_insert his, ih, single_mul_single, one_mul]
    rw [hprod]; congr 1; ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun i _ hij => by simp [Pi.smul_apply, Pi.single_eq_of_ne hij.symm]) (by simp)]
    simp [Pi.smul_apply, Pi.single_eq_same]
  rw [hsg]
  exact Finset.prod_induction _ (fun x => x ∈ Submodule.span F (Set.range (boxMonom F q)))
    (fun _ _ h₁ h₂ => hclosed _ h₁ _ h₂) hone fun i _ => hpow_mem (add_mem hone (hxmem i)) _

private noncomputable def boxMonomCoord (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ) :
    AddMonoidAlgebra F (∀ i : Fin m, ZMod (p ^ e i)) ≃ₗ[F] (Box (fun i => p ^ e i) → F) := by
  classical
  let q : Fin m → ℕ := fun i => p ^ e i
  have : ∀ i, NeZero (q i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  let P := ∀ i : Fin m, ZMod (q i)
  let A := AddMonoidAlgebra F P
  have : FiniteDimensional F A := Module.Finite.of_basis (AddMonoidAlgebra.basis P F)
  let L : (Box q → F) →ₗ[F] A :=
    ⟨⟨fun c => ∑ α : Box q, c α • boxMonom F q α, fun _ _ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩,
      fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]⟩
  have hLsurj : Function.Surjective L := fun a => by
    have ha : a ∈ Submodule.span F (Set.range (boxMonom F q)) :=
      span_boxMonom_eq_top F p e ▸ trivial
    refine Submodule.span_induction (fun _ ⟨α, hα⟩ => ⟨fun β => if β = α then 1 else 0, by
        subst hα; simp [L]⟩) ⟨0, by simp [L]⟩
      (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, by rw [map_add, h₁, h₂]⟩)
      (fun r _ _ ⟨c, hc⟩ => ⟨r • c, by rw [map_smul, hc]⟩) ha
  have hcard : Module.finrank F (Box q → F) = Module.finrank F A := by
    rw [Module.finrank_pi_fintype, Module.finrank_eq_card_basis (AddMonoidAlgebra.basis P F)]
    simp [P, Fintype.card_pi, ZMod.card]
  have hLinj : Function.Injective L := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top, hcard] at h
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp (by omega)
  exact (LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩).symm

private theorem boxMonomCoord_symm_sum (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ)
    (f : AddMonoidAlgebra F (∀ i : Fin m, ZMod (p ^ e i))) :
    f = ∑ α : Box (fun i => p ^ e i),
      boxMonomCoord F p e f α • boxMonom F (fun i => p ^ e i) α :=
  ((boxMonomCoord F p e).symm_apply_apply f).symm

private theorem boxMonomCoord_monom (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ)
    (α β : Box (fun i => p ^ e i)) :
    boxMonomCoord F p e (boxMonom F (fun i => p ^ e i) α) β = if β = α then 1 else 0 := by
  classical
  have h : (boxMonomCoord F p e).symm (fun γ => if γ = α then 1 else 0) =
      boxMonom F (fun i => p ^ e i) α := by
    change ∑ γ : Box (fun i => p ^ e i),
      (if γ = α then (1 : F) else 0) • boxMonom F (fun i => p ^ e i) γ = _
    simp
  have h2 := (boxMonomCoord F p e).apply_symm_apply (fun γ => if γ = α then 1 else 0)
  rw [h] at h2
  exact congr_fun h2 β

private def isLM {F : Type*} [Field F] {m : ℕ} {q : Fin m → ℕ} {A : Type*}
    (coord : A → Box q → F) (f : A) (α : Box q) : Prop :=
  coord f α ≠ 0 ∧ ∀ β : Box q, deglexLT β α → coord f β = 0

private noncomputable def lmSet {F : Type*} [Field F] {m : ℕ} {q : Fin m → ℕ}
    {A : Type*} [AddCommGroup A] [Module F A]
    (coord : A → Box q → F) (U : Submodule F A) : Finset (Box q) := by
  classical exact Finset.univ.filter fun α => ∃ f ∈ U, isLM coord f α

private theorem finrank_eq_card_lmSet {F : Type*} [Field F] {m : ℕ} {q : Fin m → ℕ}
    {A : Type*} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    (coord : A ≃ₗ[F] (Box q → F)) :
    ∀ (n : ℕ) (U : Submodule F A), (lmSet coord U).card = n → Module.finrank F U = n := by
  classical
  have hexLM : ∀ f : A, f ≠ 0 → ∃ α : Box q, isLM coord f α := fun f hf => by
    let supp := Finset.univ.filter fun α : Box q => coord f α ≠ 0
    have hne : supp.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hf; apply coord.injective; rw [map_zero]; funext α
      by_contra h0
      exact Finset.notMem_empty α (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    rcases exists_deglex_min supp hne with ⟨α, hαs, hαmin⟩
    refine ⟨α, (Finset.mem_filter.mp hαs).2, fun β hβα => ?_⟩
    by_contra h0
    exact hαmin β (Finset.mem_filter.mpr ⟨Finset.mem_univ β, h0⟩) hβα
  intro n
  induction n with
  | zero =>
    intro U hU
    have hbot : U = ⊥ := eq_bot_iff.mpr fun f hf => by
      by_contra hne
      rcases hexLM f hne with ⟨α, hα⟩
      have hmem : α ∈ lmSet coord U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hα⟩
      rw [Finset.card_eq_zero.mp hU] at hmem; exact Finset.notMem_empty α hmem
    rw [hbot, finrank_bot]
  | succ n ih =>
    intro U hU
    have hne : (lmSet coord U).Nonempty := Finset.card_pos.mp (by omega)
    rcases exists_deglex_min (lmSet coord U) hne with ⟨α₀, hα₀, hα₀min⟩
    rcases (Finset.mem_filter.mp hα₀).2 with ⟨f₀, hf₀U, hf₀ne, _⟩
    let evα : U →ₗ[F] F := ⟨⟨fun x => coord x.val α₀, fun _ _ => by simp⟩, fun _ _ => by simp⟩
    let U' : Submodule F A := (LinearMap.ker evα).map U.subtype
    have hU'eq : lmSet coord U' = (lmSet coord U).erase α₀ := by
      ext α; simp only [lmSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨⟨x, hxU⟩, hx0, rfl⟩, hfne, hflt⟩
        exact ⟨fun h => hfne (h ▸ hx0), x, hxU, hfne, hflt⟩
      · rintro ⟨hneα, f, hfU, hfne, hflt⟩
        have hαgt : deglexLT α₀ α := by
          rcases deglexLT_trichotomy α₀ α with h | h | h
          · exact h
          · exact absurd h.symm hneα
          · exact absurd h
              (hα₀min α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hfU, hfne, hflt⟩))
        exact ⟨f, ⟨⟨f, hfU⟩, hflt α₀ hαgt, rfl⟩, hfne, hflt⟩
    have hfinU' : Module.finrank F U' = n :=
      ih U' (by rw [hU'eq, Finset.card_erase_of_mem hα₀, hU]; omega)
    have hsurj : Function.Surjective evα := fun r =>
      ⟨⟨(r * (coord f₀ α₀)⁻¹) • f₀, smul_mem U _ hf₀U⟩, by
        change coord ((r * (coord f₀ α₀)⁻¹) • f₀) α₀ = r
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hf₀ne,
          mul_one]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker evα
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      (Submodule.finrank_map_subtype_eq U (LinearMap.ker evα)).symm, hfinU'] at hrk
    omega

private theorem boxMonom_mul_coord (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ)
    (γ : Box (fun i => p ^ e i))
    (f : AddMonoidAlgebra F (∀ i : Fin m, ZMod (p ^ e i)))
    (δ : Box (fun i => p ^ e i)) :
    boxMonomCoord F p e (boxMonom F (fun i => p ^ e i) γ * f) δ =
      ∑ τ : Box (fun i => p ^ e i),
        if (∀ i, (γ i).val + (τ i).val = (δ i).val) then boxMonomCoord F p e f τ else 0 := by
  classical
  conv_lhs => rw [boxMonomCoord_symm_sum F p e f, Finset.mul_sum]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul, boxMonom_mul F p e γ τ]
  split_ifs with h1 h2 h2
  · rw [boxMonomCoord_monom]; split_ifs with h3
    · exact mul_one _
    · exact absurd (funext fun i => Fin.ext (h2 i).symm) h3
  · rw [boxMonomCoord_monom]; split_ifs with h3
    · exact absurd (fun i => (congrArg Fin.val (congr_fun h3 i)).symm) h2
    · exact mul_zero _
  · exfalso; exact h1 fun i => by rw [h2 i]; exact (δ i).isLt
  · simp

private theorem lmSet_augIdeal_smul_of_boxLT (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] {m : ℕ} (e : Fin m → ℕ)
    (J : Ideal (AddMonoidAlgebra F (∀ i : Fin m, ZMod (p ^ e i))))
    {α β : Box (fun i => p ^ e i)} (hα : α ∈ lmSet (boxMonomCoord F p e) (J.restrictScalars F))
    (hle : boxLE α β) (hne : α ≠ β) :
    β ∈ lmSet (boxMonomCoord F p e)
      ((augIdeal F (∀ i : Fin m, ZMod (p ^ e i)) • J).restrictScalars F) := by
  classical
  let q : Fin m → ℕ := fun i => p ^ e i
  let P := ∀ i : Fin m, ZMod (q i)
  rcases (Finset.mem_filter.mp hα).2 with ⟨f, hfJ, hfne, hflt⟩
  let γ : Box q := fun i => ⟨(β i).val - (α i).val, by have : (β i).val < q i := (β i).isLt; omega⟩
  have hγne : ∃ i, 0 < (γ i).val := by
    by_contra hall; push Not at hall
    refine hne (funext fun i => Fin.ext ?_)
    have h1 := hall i; dsimp only [γ] at h1; have h2 := hle i; omega
  have hmem_aug : boxMonom F q γ ∈ augIdeal F P := by
    rcases hγne with ⟨i₀, hi₀⟩
    change AddMonoidAlgebra.lift F F P (1 : Multiplicative P →* F) (boxMonom F q γ) = 0
    dsimp only [boxMonom]; rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [map_pow, show AddMonoidAlgebra.lift F F P (1 : Multiplicative P →* F) (xGen F q i₀) = 0 by
      simp [xGen, AddMonoidAlgebra.lift_single], zero_pow (by omega)]
  have hprod_mem : boxMonom F q γ * f ∈ augIdeal F P • J := smul_mem_smul hmem_aug hfJ
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ β, boxMonom F q γ * f, hprod_mem, ?_, ?_⟩
  · rw [boxMonom_mul_coord F p e γ f β]
    rw [Finset.sum_eq_single α (fun τ _ hτα => by
      split_ifs with h
      · exfalso; exact hτα (funext fun i => Fin.ext (by
          have hi := h i; have hli := hle i; dsimp only [γ] at hi; omega))
      · rfl) (by simp)]
    split_ifs with h
    · exact hfne
    · exfalso; exact h fun i => by dsimp only [γ]; have := hle i; omega
  · intro δ hδβ
    rw [boxMonom_mul_coord F p e γ f δ]
    refine Finset.sum_eq_zero fun τ _ => ?_
    split_ifs with h
    · have hτα : deglexLT τ α := by
        rcases deglexLT_trichotomy τ α with h1 | rfl | h1
        · exact h1
        · exfalso; exact deglexLT_irrefl β (by
            convert hδβ using 1; exact funext fun i => Fin.ext (by
              have hi := h i; have hli := hle i; dsimp only [γ] at hi; omega))
        · exfalso
          have hβδ : deglexLT β δ := deglexLT_add (γ := γ) h1
            (fun i => by dsimp only [γ]; have := hle i; omega)
            (fun i => by have hi := h i; omega)
          exact deglexLT_irrefl δ (deglexLT_trans hδβ hβδ)
      exact hflt τ hτα
    · rfl

/-- **Prime-Power Box Sperner Cotangent Bound:** for every prime `p`, characteristic-`p` field `F`,
exponents `e : Fin m → ℕ`, and ideal `J ≤ F[∏_{i : Fin m} ZMod (p ^ e i)]` (not necessarily
monomial), `cotangentDim F J ≤ middleLevelWidth (fun i => p ^ e i)`. -/
theorem cotangentDim_ideal_le_middleLevelWidth (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] {m : ℕ} (e : Fin m → ℕ)
    (J : Ideal (AddMonoidAlgebra F (∀ i : Fin m, ZMod (p ^ e i)))) :
    cotangentDim F J ≤ middleLevelWidth (fun i => p ^ e i) := by
  classical
  let q : Fin m → ℕ := fun i => p ^ e i
  have hqpos : ∀ i, 0 < q i := fun i => pow_pos (Fact.out : p.Prime).pos _
  have : ∀ i, NeZero (q i) := fun i => ⟨(hqpos i).ne'⟩
  let P := ∀ i : Fin m, ZMod (q i)
  let coord := boxMonomCoord F p e
  let D := lmSet coord (J.restrictScalars F) \ lmSet coord ((augIdeal F P • J).restrictScalars F)
  have hsub : lmSet coord ((augIdeal F P • J).restrictScalars F) ⊆
      lmSet coord (J.restrictScalars F) := fun α hα => by
    rcases (Finset.mem_filter.mp hα).2 with ⟨f, hf, hlm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f,
      smul_le_right (I := augIdeal F P) (N := J) hf, hlm⟩
  have hanti : ∀ α ∈ D, ∀ β ∈ D, boxLE α β → α = β := fun α hα β hβ hle => by
    by_contra hne
    exact (Finset.mem_sdiff.mp hβ).2
      (lmSet_augIdeal_smul_of_boxLT F p e J (Finset.mem_sdiff.mp hα).1 hle hne)
  have hcardD : D.card ≤ middleLevelWidth (fun i => p ^ e i) :=
    antichain_card_le_middleLevelWidth q hqpos D hanti
  have : FiniteDimensional F (AddMonoidAlgebra F P) :=
    Module.Finite.of_basis (AddMonoidAlgebra.basis P F)
  have hq := Submodule.finrank_quotient_add_finrank
    (((augIdeal F P • J).restrictScalars F).comap (J.restrictScalars F).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe
    (show (augIdeal F P • J).restrictScalars F ≤ J.restrictScalars F from
      smul_le_right (I := augIdeal F P) (N := J))).finrank_eq] at hq
  have hdJ := finrank_eq_card_lmSet coord _ (J.restrictScalars F) rfl
  have hdM := finrank_eq_card_lmSet coord _ ((augIdeal F P • J).restrictScalars F) rfl
  have hsdiff : D.card = (lmSet coord (J.restrictScalars F)).card -
      (lmSet coord ((augIdeal F P • J).restrictScalars F)).card :=
    Finset.card_sdiff_of_subset hsub
  have hcard_le := Finset.card_le_card hsub
  change cotangentDim F J + Module.finrank F ((augIdeal F P • J).restrictScalars F) =
    Module.finrank F (J.restrictScalars F) at hq
  rw [hdJ, hdM] at hq
  omega

end Cslib.Catalytic.BoxSperner
