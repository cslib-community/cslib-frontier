/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Symmetric Chain Decomposition and Sperner Bound on Mixed-Radix Boxes

Proves the de Bruijn–Tengbergen–Kruyswijk symmetric chain decomposition and Sperner bound on
mixed-radix discrete boxes `Box q = Π_{i : Fin m} Fin (q i)`, decoupled from group-algebra and
characteristic-`p` machinery.

## Main definitions

- `Cslib.Catalytic.BoxSperner.Box`: the mixed-radix discrete box `∏_{i : Fin m} Fin (q i)`.
- `Cslib.Catalytic.BoxSperner.boxWeight`, `boxMaxWeight`, `middleLevelWidth`, `boxLE`: rank,
  maximum rank, middle-level width, and coordinatewise partial order on `Box q`.

## Main results

- `Cslib.Catalytic.BoxSperner.exists_symChainDecomp`: symmetric chain decomposition of `Box q` via
  hook chains.
- `Cslib.Catalytic.BoxSperner.antichain_card_le_middleLevelWidth`: every coordinatewise antichain
  in `Box q` has size at most `middleLevelWidth q`.
- `Cslib.Catalytic.BoxSperner.antichain_card_avoiding_upperIdeal_two`: any antichain in a 2-factor
  box avoiding the upper ideal above `u` has size at most `(u 0).val + (u 1).val`.
- `Cslib.Catalytic.BoxSperner.middleLevelWidth_one_le`, `middleLevelWidth_two_prod`,
  `middleLevelWidth_bool`: concrete bounds and the Boolean-cube middle binomial coefficient.
-/

public section

namespace Cslib.Catalytic.BoxSperner

/-- The mixed-radix discrete box `∏_{i : Fin m} {0, ..., q i - 1}`. -/
abbrev Box {m : ℕ} (q : Fin m → ℕ) := ∀ i : Fin m, Fin (q i)

/-- Coordinate sum (rank) of a point in `Box q`. -/
@[expose] def boxWeight {m : ℕ} {q : Fin m → ℕ} (α : Box q) : ℕ :=
  ∑ i : Fin m, (α i).val

/-- Maximum rank `∑ i, (q i - 1)` in `Box q`. -/
@[expose] def boxMaxWeight {m : ℕ} (q : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, (q i - 1)

/-- Middle-level width `M(q₁, ..., q_m)`, the size of rank `⌊boxMaxWeight q / 2⌋` in `Box q`. -/
@[expose] def middleLevelWidth {m : ℕ} (q : Fin m → ℕ) : ℕ :=
  (Finset.univ.filter fun α : Box q => boxWeight α = boxMaxWeight q / 2).card

/-- Coordinatewise partial order on `Box q`. -/
@[expose] def boxLE {m : ℕ} {q : Fin m → ℕ} (α β : Box q) : Prop :=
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
  have hbu := hbnd (fun i => u i.succ)
  rw [hcu] at hbu
  have hbv := hbnd (fun i => v i.succ)
  rw [hcv] at hbv
  have hu0 := (u 0).isLt
  have hv0 := (v 0).isLt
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
    · rw [hsx, hx'w]
      change min _ (q 0 - 1 - y.val) = r
      dsimp only [y]
      omega
    · rw [hwt, hsx, hx'w]
      change (w - (lo c + r)) + (lo c + r) = w
      omega
  · rcases hcov c (w - (q 0 - 1 - r)) (by omega) (by omega) with ⟨x', hx'c, hx'w⟩
    let y : Fin (q 0) := ⟨q 0 - 1 - r, by omega⟩
    let x : Box q := Fin.cons y x'
    have hsx : (fun i : Fin m => x i.succ) = x' := funext fun _ => rfl
    refine ⟨x, hsx ▸ hx'c, ?_, ?_⟩
    · rw [hsx, hx'w]
      change min _ (q 0 - 1 - y.val) = r
      dsimp only [y]
      omega
    · rw [hwt, hsx, hx'w]
      change (q 0 - 1 - r) + (w - (q 0 - 1 - r)) = w
      omega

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
    simp only [boxWeight, Finset.univ_eq_empty, Finset.sum_empty]
    omega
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
        have hb := hbnd (fun i => x i.succ)
        have h2 := h2lo c
        have hx0 := (x 0).isLt
        dsimp only [L, r, c]
        exact lt_min (by omega) (by omega)
      ⟨c, ⟨r, hr⟩⟩
    refine ⟨ι', inferInstance, cid', fun ⟨c, r⟩ => lo c + r.val, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      have hc : cid (fun i => x i.succ) = cid (fun i => y i.succ) := congrArg Sigma.fst hxy
      have hr : (cid' x).2.val = (cid' y).2.val := congrArg (fun p : ι' => p.2.val) hxy
      dsimp only [cid'] at hr
      rw [hc] at hr
      rcases hcomp _ _ hc with h1 | h2
      · exact hookChain_comparable cid lo hbnd hc rfl h1 hr
      · exact (hookChain_comparable cid lo hbnd rfl hc h2 hr.symm).symm
    · rintro ⟨c, ⟨r, hr⟩⟩
      have h2 := h2lo c
      have hL : r < L c := lt_of_lt_of_le hr (min_le_left _ _)
      have hk' : r < q 0 := lt_of_lt_of_le hr (min_le_right _ _)
      rw [hW']
      dsimp only [L] at hL ⊢
      omega
    · rintro ⟨c, ⟨r, hr⟩⟩ w hlo hhi
      have hL : r < L c := lt_of_lt_of_le hr (min_le_left _ _)
      have hk' : r < q 0 := lt_of_lt_of_le hr (min_le_right _ _)
      rw [hW'] at hhi
      dsimp only [L] at hL hlo hhi
      rcases hookChain_covers_rank cid lo h2lo hcov c r hL hk' w hlo hhi with ⟨x, hxc, hxr, hxw⟩
      refine ⟨x, Sigma.ext hxc ((Fin.heq_ext_iff (by dsimp only [cid']; rw [hxc])).mpr ?_), hxw⟩
      dsimp only [cid']
      rw [hxc]
      exact hxr
    · intro x
      have hb := hbnd (fun i => x i.succ)
      have h2 := h2lo (cid (fun i => x i.succ))
      have hx0 := (x 0).isLt
      have hwt : boxWeight x = (x 0).val + boxWeight (fun i => x i.succ) := Fin.sum_univ_succ _
      rw [hwt, hW']
      dsimp only [cid']
      omega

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
    have h1 := (hmid (cid α)).choose_spec.1
    have h2 := (hmid (cid β)).choose_spec.1
    rw [← h1, ← h2]
    exact congrArg cid hfab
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
        have hαA := (Finset.mem_filter.mp hα).1
        have hβA := (Finset.mem_filter.mp hβ).1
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
        have hαA := (Finset.mem_filter.mp hα).1
        have hβA := (Finset.mem_filter.mp hβ).1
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
  fin_cases i
  exact h1.trans h2.symm

/-- For a 2-factor box `Box q`, `middleLevelWidth q ≤ min (q 0) (q 1)`. -/
theorem middleLevelWidth_two_prod (q : Fin 2 → ℕ) :
    middleLevelWidth q ≤ min (q 0) (q 1) := by
  classical
  unfold middleLevelWidth
  refine le_min ?_ ?_
  · have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun α : Box q =>
        boxWeight α = boxMaxWeight q / 2) (t := (Finset.univ : Finset (Fin (q 0))))
      (fun α : Box q => α 0) (fun _ _ => Finset.mem_univ _) (fun α hα β hβ h0 => funext fun i => by
        have h1 := (Finset.mem_filter.mp hα).2
        have h2 := (Finset.mem_filter.mp hβ).2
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
        have h1 := (Finset.mem_filter.mp hα).2
        have h2 := (Finset.mem_filter.mp hβ).2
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
      rw [← hwt α]
      exact (Finset.mem_filter.mp hα).2⟩)
    (fun α _ β _ h => funext fun i => Fin.ext (by
      have hαi : (α i).val < 2 := (α i).isLt
      have hβi : (β i).val < 2 := (β i).isLt
      have hmem : (α i).val = 1 ↔ (β i).val = 1 := by
        have := Finset.ext_iff.mp h i
        simpa using this
      omega))
    (fun s hs => ⟨fun i => if i ∈ s then (⟨1, by omega⟩ : Fin 2) else (⟨0, by omega⟩ : Fin 2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hwt]
        convert (Finset.mem_powersetCard.mp hs).2
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hi <;> simp [hi]⟩,
      by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hi <;> simp [hi]⟩)

end Cslib.Catalytic.BoxSperner
