/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.Data.BitString.Sensitivity
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Computability.Complexity.FineGrained.PPZ
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# $k$-Limits and Top-Down Depth-3 Circuit Lower Bounds

This module formalizes the Smal–Talebanfard / Meir–Wigderson $k$-limit neighbor lemma via
prefix-forced Kraft coding and Jensen's inequality, together with the induced top-down lower bounds
for bounded-bottom-fan-in $\Pi_3^k$ circuits and unrestricted $\Pi_3$ circuits from large
high-sensitivity zero-sets, strictly under standard Lean axioms.

## Main definitions

- `Cslib.BooleanFunction.Pi3Circuit`: depth-$3$ $\mathrm{AND}$-of-$\mathrm{DNF}$ circuits.
- `Cslib.BooleanFunction.IsKLimit`: $k$-limits of a set of Boolean assignments.
- `Cslib.BooleanFunction.sensitivityAt`: local sensitivity of a Boolean function at an
  input.

## References

- A. Smal and N. Talebanfard, *On the Complexity of Depth-3 Boolean Circuits* (and *Lower Bounds
  for Depth-3 Circuits via the k-Limit Lemma*), formalized here with bottom fan-in / clause width
  convention `∀ c ∈ φ, c.length ≤ k` and top-down constant `k * |S| * (n - log₂ |S|)` for
  `card_not_kLimit_neighbors_le` and `s ≤ k * (n - log₂ (#S / L))` for
  `pi3k_topFanIn_ge_of_highSensitivity`.

## Main results

- `Cslib.BooleanFunction.card_not_kLimit_neighbors_le`: for nonempty $S \subseteq \{0,
  1\}^n$,
  at most $k \cdot |S| \cdot (n - \log_2 |S|)$ pairs $(x, i) \in S \times [n]$ fail to have
  $x \oplus e_i$ as a $k$-limit of $S$.
- `Cslib.BooleanFunction.term_eval_false_of_isKLimit`: no width-$k$ term accepts a $k$-limit
  of
  $S'$ while rejecting every element of $S'$.
- `Cslib.BooleanFunction.pi3k_topFanIn_ge_of_highSensitivity`: top-down $\Pi_3^k$ lower
  bound
  from a large high-sensitivity zero-set.
- `Cslib.BooleanFunction.pi3_gateCount_bound_of_highSensitivity`: top-down unrestricted
  $\Pi_3$
  lower bound from a large high-sensitivity zero-set.

-/

public section

namespace Cslib.BooleanFunction

open Finset Cslib Cslib.Logic.PL Cslib.Complexity

/-! ### $\Pi_3$ circuits, $k$-limits, and local sensitivity -/

/-- A $\Pi_3$ circuit on $n$ Boolean variables: a top $\mathrm{AND}$ gate over a list of DNF
formulas. -/
@[ext]
structure Pi3Circuit (n : ℕ) where
  /-- The list of DNFs feeding into the top $\mathrm{AND}$ gate. -/
  dnfs : List (DNF (Fin n))

/-- Evaluate a $\Pi_3$ circuit on an input assignment. -/
@[expose]
def Pi3Circuit.eval {n : ℕ} (C : Pi3Circuit n) (x : Fin n → Bool) : Bool :=
  C.dnfs.all fun d ↦ d.eval x

/-- The top fan-in (number of constituent DNFs) of a $\Pi_3$ circuit. -/
@[expose]
def Pi3Circuit.topFanIn {n : ℕ} (C : Pi3Circuit n) : ℕ :=
  C.dnfs.length

/-- The total gate count (DNFs plus terms) of a $\Pi_3$ circuit. -/
@[expose]
def Pi3Circuit.gateCount {n : ℕ} (C : Pi3Circuit n) : ℕ :=
  C.dnfs.length + (C.dnfs.map List.length).sum

/-- Predicate asserting that every bottom term of a $\Pi_3$ circuit has width at most $k$. -/
@[expose]
def Pi3Circuit.HasBottomFanInLe {n : ℕ} (C : Pi3Circuit n) (k : ℕ) : Prop :=
  ∀ d ∈ C.dnfs, ∀ t ∈ d, t.length ≤ k

/-- `C.eval x = true` iff every constituent DNF evaluates to `true`. -/
theorem Pi3Circuit.eval_eq_true_iff {n : ℕ} (C : Pi3Circuit n) (x : Fin n → Bool) :
    C.eval x = true ↔ ∀ d ∈ C.dnfs, d.eval x = true := by
  simp [Pi3Circuit.eval]

/-- `C.eval x = false` iff some constituent DNF evaluates to `false`. -/
theorem Pi3Circuit.eval_eq_false_iff {n : ℕ} (C : Pi3Circuit n) (x : Fin n → Bool) :
    C.eval x = false ↔ ∃ d ∈ C.dnfs, d.eval x = false := by
  simp [Pi3Circuit.eval]

/-- Every constituent DNF has length at most `C.gateCount`. -/
theorem Pi3Circuit.length_le_gateCount {n : ℕ} (C : Pi3Circuit n) {d : DNF (Fin n)}
    (hd : d ∈ C.dnfs) : d.length ≤ C.gateCount := by
  have h1 : d.length ≤ (C.dnfs.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hd)
  dsimp [Pi3Circuit.gateCount]
  omega

/-- The top fan-in of a $\Pi_3$ circuit is at most its gate count. -/
theorem Pi3Circuit.topFanIn_le_gateCount {n : ℕ} (C : Pi3Circuit n) :
    C.topFanIn ≤ C.gateCount := by
  dsimp [Pi3Circuit.topFanIn, Pi3Circuit.gateCount]
  omega

/-- An assignment `y` is a `$k$-limit` of `S` if for every subset `Q` of at most `k` coordinates,
some element of `S` agrees with `y` on `Q`. -/
@[expose]
def IsKLimit {n : ℕ} (k : ℕ) (S : Finset (Fin n → Bool)) (y : Fin n → Bool) : Prop :=
  ∀ Q : Finset (Fin n), Q.card ≤ k → ∃ x ∈ S, ∀ j ∈ Q, x j = y j

instance instDecidableIsKLimit {n : ℕ} (k : ℕ) (S : Finset (Fin n → Bool))
    (y : Fin n → Bool) : Decidable (IsKLimit k S y) :=
  inferInstanceAs
    (Decidable (∀ Q : Finset (Fin n), Q.card ≤ k → ∃ x ∈ S, ∀ j ∈ Q, x j = y j))

/-- The local sensitivity of `f : (Fin n → Bool) → Bool` at input `x`: the number of coordinates
whose flip changes `f x`. Re-exported from `Cslib.BitString.sensitivityAt`. -/
noncomputable abbrev sensitivityAt {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  Cslib.BitString.sensitivityAt f x

/-! ### Prefix-forced Kraft coding and the Smal–Talebanfard $k$-limit lemma -/

/-- Number of coordinates of `x` forced in `S` by earlier coordinates in identity order. -/
private def idForcedCount {m : ℕ} (S : Finset (Fin m → Bool)) (x : Fin m → Bool) : ℕ :=
  #{i : Fin m | ∀ y ∈ S, (∀ j : Fin m, j < i → y j = x j) → y i = x i}

/-- Exact Kraft identity for prefix-forced coordinates in identity order. -/
private lemma sum_two_pow_idForcedCount : ∀ {m : ℕ} (S : Finset (Fin m → Bool)),
    S.Nonempty → ∑ x ∈ S, (2 : ℝ) ^ (idForcedCount S x) = (2 : ℝ) ^ m := by
  intro m
  induction m with
  | zero =>
    intro S hSne
    have hS : S = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro _; funext i; exact i.elim0
      · rintro rfl
        rcases hSne with ⟨y, hy⟩
        have hy0 : y = Fin.elim0 := by funext i; exact i.elim0
        exact hy0 ▸ hy
    subst hS
    simp [idForcedCount]
  | succ m ih =>
    intro S hSne
    classical
    let consB : Bool → (Fin m → Bool) → (Fin (m + 1) → Bool) :=
      fun b τ ↦ Fin.cons (α := fun _ ↦ Bool) b τ
    let S0 : Finset (Fin m → Bool) := Finset.univ.filter fun τ ↦ consB false τ ∈ S
    let S1 : Finset (Fin m → Bool) := Finset.univ.filter fun τ ↦ consB true τ ∈ S
    have hsplit : S = (S0.image (consB false)) ∪ (S1.image (consB true)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, S0, S1]
      constructor
      · intro hx
        cases h0 : x 0
        · left; refine ⟨Fin.tail x, ?_, ?_⟩
          · convert hx using 1; funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact h0.symm
          · funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact h0.symm
        · right; refine ⟨Fin.tail x, ?_, ?_⟩
          · convert hx using 1; funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact h0.symm
          · funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact h0.symm
      · rintro (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩) <;> exact hτ
    have hdisj : Disjoint (S0.image (consB false)) (S1.image (consB true)) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨τ0, _, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨τ1, _, heq⟩
      have := congrFun heq 0
      simp [consB] at this
    have hinj : ∀ b : Bool, Function.Injective (consB b) := by
      intro b τ₁ τ₂ h
      funext i
      exact congrFun h i.succ
    have hforced_succ : ∀ (b : Bool) (τ : Fin m → Bool),
        idForcedCount S (consB b τ) =
          (if (∀ y ∈ S, y 0 = b) then 1 else 0) +
            idForcedCount (if b then S1 else S0) τ := by
      intro b τ
      dsimp [idForcedCount]
      have h0_mem : (0 : Fin (m + 1)) ∈ (Finset.univ.filter fun i : Fin (m + 1) ↦
          ∀ y ∈ S, (∀ j : Fin (m + 1), j < i → y j = consB b τ j) →
            y i = consB b τ i) ↔ ∀ y ∈ S, y 0 = b := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, consB, Fin.cons_zero]
        exact ⟨fun h y hy ↦ h y hy (fun j hj ↦ absurd hj (Fin.not_lt_zero j)),
          fun h y hy _ ↦ h y hy⟩
      have hbij_tail :
          #((Finset.univ.filter fun i : Fin (m + 1) ↦
              ∀ y ∈ S, (∀ j : Fin (m + 1), j < i → y j = consB b τ j) →
                y i = consB b τ i).erase 0) =
            #(Finset.univ.filter fun i : Fin m ↦
              ∀ y ∈ (if b then S1 else S0), (∀ j : Fin m, j < i → y j = τ j) → y i = τ i) := by
        refine Finset.card_bij (fun i hi ↦ i.pred (Finset.ne_of_mem_erase hi)) ?_ ?_ ?_
        · intro i hi
          have hne0 : i ≠ 0 := Finset.ne_of_mem_erase hi
          have hfi := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy hlt ↦ ?_⟩
          have hyS : consB b y ∈ S := by
            cases b <;> simpa [S0, S1] using hy
          have hpre : ∀ j : Fin (m + 1), j < i → consB b y j = consB b τ j := by
            intro j
            refine Fin.cases (fun _ ↦ rfl) (fun k hj ↦ ?_) j
            have hk : k < i.pred hne0 := by
              rw [Fin.lt_def, Fin.val_pred]
              rw [Fin.lt_def, Fin.val_succ] at hj
              omega
            exact hlt k hk
          have heq := hfi (consB b y) hyS hpre
          have hisucc : (i.pred hne0).succ = i := Fin.succ_pred i hne0
          have heq1 : consB b y (i.pred hne0).succ = consB b τ (i.pred hne0).succ := by
            rw [hisucc]; exact heq
          simpa only [consB, Fin.cons_succ] using heq1
        · intro i₁ h1 i₂ h2 h
          have := congrArg Fin.succ h
          simpa [Fin.succ_pred] using this
        · intro k hk
          have hfk := (Finset.mem_filter.mp hk).2
          refine ⟨k.succ, ?_, Fin.pred_succ k⟩
          refine Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy hlt ↦ ?_⟩⟩
          have hy0 : y 0 = b := hlt 0 (Fin.succ_pos k)
          have htail_mem : Fin.tail y ∈ (if b then S1 else S0) := by
            have hy_eq : consB b (Fin.tail y) = y := by
              funext j; refine Fin.cases hy0.symm (fun _ ↦ rfl) j
            cases b
            · change Fin.tail y ∈ S0
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0]
              rwa [hy_eq]
            · change Fin.tail y ∈ S1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1]
              rwa [hy_eq]
          exact hfk (Fin.tail y) htail_mem fun j hj ↦ hlt j.succ (Fin.succ_lt_succ_iff.mpr hj)
      by_cases h0 : ∀ y ∈ S, y 0 = b
      · have h_ite : (if ∀ y ∈ S, y 0 = b then 1 else 0) = 1 := ite_eq_left h0
        rw [h_ite, ← hbij_tail, add_comm 1]
        exact (Finset.card_erase_add_one (h0_mem.mpr h0)).symm
      · have h_ite : (if ∀ y ∈ S, y 0 = b then 1 else 0) = 0 := ite_eq_right h0
        rw [h_ite, zero_add, ← hbij_tail, Finset.erase_eq_of_notMem (mt h0_mem.mp h0)]
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj false h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj true h)]
    by_cases hS0 : S0.Nonempty <;> by_cases hS1 : S1.Nonempty
    · have hnot0 : ¬∀ y ∈ S, y 0 = false := by
        rcases hS1 with ⟨τ, hτ⟩
        intro h; have := h (consB true τ) (Finset.mem_filter.mp hτ).2; simp [consB] at this
      have hnot1 : ¬∀ y ∈ S, y 0 = true := by
        rcases hS0 with ⟨τ, hτ⟩
        intro h; have := h (consB false τ) (Finset.mem_filter.mp hτ).2; simp [consB] at this
      have hsum0 : ∑ τ ∈ S0, (2 : ℝ) ^ (idForcedCount S (consB false τ)) = (2 : ℝ) ^ m := by
        have hcongr : ∀ τ ∈ S0, (2 : ℝ) ^ (idForcedCount S (consB false τ)) =
            (2 : ℝ) ^ (idForcedCount S0 τ) := by
          intro τ _
          rw [hforced_succ false τ]
          have h_ite : (if ∀ y ∈ S, y 0 = false then 1 else 0) = 0 := ite_eq_right hnot0
          rw [h_ite, zero_add]; rfl
        rw [Finset.sum_congr rfl hcongr]
        exact ih S0 hS0
      have hsum1 : ∑ τ ∈ S1, (2 : ℝ) ^ (idForcedCount S (consB true τ)) = (2 : ℝ) ^ m := by
        have hcongr : ∀ τ ∈ S1, (2 : ℝ) ^ (idForcedCount S (consB true τ)) =
            (2 : ℝ) ^ (idForcedCount S1 τ) := by
          intro τ _
          rw [hforced_succ true τ]
          have h_ite : (if ∀ y ∈ S, y 0 = true then 1 else 0) = 0 := ite_eq_right hnot1
          rw [h_ite, zero_add]; rfl
        rw [Finset.sum_congr rfl hcongr]
        exact ih S1 hS1
      rw [hsum0, hsum1, pow_succ]; ring
    · have hS1e : S1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS1
      have hall0 : ∀ y ∈ S, y 0 = false := by
        intro y hy
        cases h0 : y 0
        · rfl
        · exfalso
          have hmem : Fin.tail y ∈ S1 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert hy using 1; funext i; refine Fin.cases h0.symm (fun _ ↦ rfl) i
          rw [hS1e] at hmem; exact Finset.notMem_empty _ hmem
      rw [hS1e, Finset.sum_empty, add_zero]
      have hcongr : ∀ τ ∈ S0, (2 : ℝ) ^ (idForcedCount S (consB false τ)) =
          2 * (2 : ℝ) ^ (idForcedCount S0 τ) := by
        intro τ _
        rw [hforced_succ false τ]
        have h_ite : (if ∀ y ∈ S, y 0 = false then 1 else 0) = 1 := ite_eq_left hall0
        rw [h_ite, pow_add, pow_one]; rfl
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ih S0 hS0, pow_succ]; ring
    · have hS0e : S0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS0
      have hall1 : ∀ y ∈ S, y 0 = true := by
        intro y hy
        cases h0 : y 0
        · exfalso
          have hmem : Fin.tail y ∈ S0 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert hy using 1; funext i; refine Fin.cases h0.symm (fun _ ↦ rfl) i
          rw [hS0e] at hmem; exact Finset.notMem_empty _ hmem
        · rfl
      rw [hS0e, Finset.sum_empty, zero_add]
      have hcongr : ∀ τ ∈ S1, (2 : ℝ) ^ (idForcedCount S (consB true τ)) =
          2 * (2 : ℝ) ^ (idForcedCount S1 τ) := by
        intro τ _
        rw [hforced_succ true τ]
        have h_ite : (if ∀ y ∈ S, y 0 = true then 1 else 0) = 1 := ite_eq_left hall1
        rw [h_ite, pow_add, pow_one]; rfl
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ih S1 hS1, pow_succ]; ring
    · exfalso
      have hS0e := Finset.not_nonempty_iff_eq_empty.mp hS0
      have hS1e := Finset.not_nonempty_iff_eq_empty.mp hS1
      rw [hS0e, hS1e] at hsplit
      simp only [Finset.image_empty, Finset.union_empty] at hsplit
      exact hSne.ne_empty hsplit

/-- Number of coordinates of `x` forced in `S` by earlier coordinates in permutation `π`. -/
private def permForcedCount {n : ℕ} (S : Finset (Fin n → Bool)) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) : ℕ :=
  #{i : Fin n | ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm i → y j = x j) → y i = x i}

private lemma sum_two_pow_permForcedCount {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (π : Equiv.Perm (Fin n)) :
    ∑ x ∈ S, (2 : ℝ) ^ (permForcedCount S π x) = (2 : ℝ) ^ n := by
  classical
  let mapπ : (Fin n → Bool) → (Fin n → Bool) := fun x j ↦ x (π j)
  have hmap_inj : Function.Injective mapπ := by
    intro x₁ x₂ h; funext i
    have := congrFun h (π.symm i); simpa [mapπ] using this
  let S' := S.image mapπ
  have hS' : S'.Nonempty := hS.image mapπ
  have hfc : ∀ x ∈ S, permForcedCount S π x = idForcedCount S' (mapπ x) := by
    intro x _
    dsimp [permForcedCount, idForcedCount]
    refine Finset.card_bij (fun i _ ↦ π.symm i) ?_ ?_ ?_
    · intro i hi
      have hfi := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y' hy' hlt ↦ ?_⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
      have hpre : ∀ j : Fin n, π.symm j < π.symm i → y j = x j := by
        intro j hj
        simpa [mapπ] using hlt (π.symm j) hj
      simpa [mapπ] using hfi y hy hpre
    · intro i₁ _ i₂ _ h; exact π.symm.injective h
    · intro k hk
      have hfk := (Finset.mem_filter.mp hk).2
      refine ⟨π k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy hlt ↦ ?_⟩,
        π.symm_apply_apply k⟩
      have hpre : ∀ j : Fin n, j < k → mapπ y j = mapπ x j := by
        intro j hj
        exact hlt (π j) (by simpa using hj)
      simpa [mapπ] using hfk (mapπ y) (Finset.mem_image_of_mem _ hy) hpre
  calc
    ∑ x ∈ S, (2 : ℝ) ^ (permForcedCount S π x)
        = ∑ x ∈ S, (2 : ℝ) ^ (idForcedCount S' (mapπ x)) :=
          Finset.sum_congr rfl fun x hx ↦ by rw [hfc x hx]
    _ = ∑ y ∈ S', (2 : ℝ) ^ (idForcedCount S' y) :=
          (Finset.sum_image (f := fun y ↦ (2 : ℝ) ^ idForcedCount S' y)
            (g := mapπ) (fun _ _ _ _ h ↦ hmap_inj h)).symm
    _ = (2 : ℝ) ^ n := sum_two_pow_idForcedCount S' hS'

/-- **Smal–Talebanfard / Meir–Wigderson $k$-limit lemma**: for any nonempty set
$S \subseteq \{0, 1\}^n$ and $k \in \mathbb{N}$, the number of pairs $(x, i) \in S \times [n]$
such that $x \oplus e_i$ is **not** a $k$-limit of $S$ is at most
$k \cdot |S| \cdot (n - \log_2 |S|)$. -/
theorem card_not_kLimit_neighbors_le {n k : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    (#((S ×ˢ (Finset.univ : Finset (Fin n))).filter
        fun p ↦ ¬IsKLimit k S (Function.update p.1 p.2 (!p.1 p.2))) : ℝ) ≤
      (k : ℝ) * (#S : ℝ) * ((n : ℝ) - Real.logb 2 (#S : ℝ)) := by
  classical
  set B := (S ×ˢ (Finset.univ : Finset (Fin n))).filter
    fun p ↦ ¬IsKLimit k S (Function.update p.1 p.2 (!p.1 p.2))
  have hSpos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hS.card_pos
  -- Step 1: For every `(x, i) ∈ B`, at least `n! / k` permutations force `i` at `x`
  have hforce_count : ∀ p ∈ B,
      (n.factorial : ℝ) ≤ (k : ℝ) *
        (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm p.2 → y j = p.1 j) →
            y p.2 = p.1 p.2) : ℝ) := by
    rintro ⟨x, i⟩ hp
    have hxS : x ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hnot : ¬IsKLimit k S (Function.update x i (!x i)) := (Finset.mem_filter.mp hp).2
    dsimp [IsKLimit] at hnot
    push Not at hnot
    rcases hnot with ⟨Q, hQle, hQ⟩
    have hiQ : i ∈ Q := by
      by_contra hni
      rcases hQ x hxS with ⟨j, hjQ, hjne⟩
      have hji : j ≠ i := fun h ↦ hni (h ▸ hjQ)
      exact hjne (by simp [hji])
    have hsub :
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ PPZ.IsLast π Q i) ⊆
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm i → y j = x j) → y i = x i) := by
      intro π hπ
      have hlast : PPZ.IsLast π Q i := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy hpre ↦ ?_⟩
      by_contra hyne
      rcases hQ y hy with ⟨j, hjQ, hjne⟩
      by_cases hji : j = i
      · subst hji
        have : y j = !x j := by cases hyj : y j <;> cases hxj : x j <;> simp_all
        exact hjne (by simpa using this)
      · have hlt : π.symm j < π.symm i := hlast j hjQ hji
        exact hjne (by rw [Function.update_of_ne hji, hpre j hlt])
    have hcard_last := PPZ.card_isLast_mul hiQ
    have hnat : n.factorial ≤ k *
        #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm i → y j = x j) → y i = x i) := by
      calc
        n.factorial = #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ PPZ.IsLast π Q i) *
            Q.card := hcard_last.symm
        _ = Q.card * #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ PPZ.IsLast π Q i) :=
            mul_comm _ _
        _ ≤ k * #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm i → y j = x j) → y i = x i) :=
          Nat.mul_le_mul hQle (Finset.card_le_card hsub)
    exact_mod_cast hnat
  -- Step 2: For every `π`, Jensen gives `∑ x ∈ S, permForcedCount S π x ≤ |S| * (n - log₂ |S|)`
  have hjensen : ∀ π : Equiv.Perm (Fin n),
      ∑ x ∈ S, (permForcedCount S π x : ℝ) ≤ (#S : ℝ) * ((n : ℝ) - Real.logb 2 (#S : ℝ)) := by
    intro π
    have hsum_pow := sum_two_pow_permForcedCount S hS π
    have hconv : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
    have hmap := hconv.map_sum_le (t := S) (w := fun _ ↦ (#S : ℝ)⁻¹)
      (p := fun x ↦ (permForcedCount S π x : ℝ) * Real.log 2)
      (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hSpos))
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hSpos)])
      (fun _ _ ↦ Set.mem_univ _)
    have hrhs :
        ∑ x ∈ S, (#S : ℝ)⁻¹ • Real.exp ((permForcedCount S π x : ℝ) * Real.log 2) =
          (2 : ℝ) ^ n / (#S : ℝ) := by
      simp only [smul_eq_mul, ← Finset.mul_sum]
      have hterm : ∀ x ∈ S,
          Real.exp ((permForcedCount S π x : ℝ) * Real.log 2) =
            (2 : ℝ) ^ (permForcedCount S π x) := by
        intro x _
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      rw [Finset.sum_congr rfl hterm, hsum_pow, div_eq_inv_mul]
    rw [hrhs] at hmap
    have hlog := Real.log_le_log (Real.exp_pos _) hmap
    rw [Real.log_exp, Real.log_div (by positivity) (ne_of_gt hSpos), Real.log_pow] at hlog
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlhs :
        ∑ x ∈ S, (#S : ℝ)⁻¹ • ((permForcedCount S π x : ℝ) * Real.log 2) =
          ((∑ x ∈ S, (permForcedCount S π x : ℝ)) / (#S : ℝ)) * Real.log 2 := by
      simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hlhs] at hlog
    have hdiv_log :
        (∑ x ∈ S, (permForcedCount S π x : ℝ)) / (#S : ℝ) ≤ (n : ℝ) - Real.logb 2 (#S : ℝ) := by
      rw [Real.logb]
      have := (le_div_iff₀ hlog2).mpr hlog
      linarith [sub_div ((n : ℝ) * Real.log 2) (Real.log (#S : ℝ)) (Real.log 2),
        mul_div_cancel_right₀ (n : ℝ) (ne_of_gt hlog2)]
    exact (div_le_iff₀ hSpos).mp hdiv_log |>.trans_eq (mul_comm _ _)
  -- Step 3: Double counting over `(x, i, π)`
  have hdouble :
      (#B : ℝ) * (n.factorial : ℝ) ≤
        (k : ℝ) * ∑ π : Equiv.Perm (Fin n), ∑ x ∈ S, (permForcedCount S π x : ℝ) := by
    have h1 : (#B : ℝ) * (n.factorial : ℝ) ≤
        (k : ℝ) * ∑ p ∈ B,
          (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm p.2 → y j = p.1 j) →
              y p.2 = p.1 p.2) : ℝ) := by
      calc
        (#B : ℝ) * (n.factorial : ℝ) = ∑ _p ∈ B, (n.factorial : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ B, (k : ℝ) *
              (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
                ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm p.2 → y j = p.1 j) →
                  y p.2 = p.1 p.2) : ℝ) := Finset.sum_le_sum hforce_count
        _ = (k : ℝ) * ∑ p ∈ B,
              (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
                ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm p.2 → y j = p.1 j) →
                  y p.2 = p.1 p.2) : ℝ) := (Finset.mul_sum _ _ _).symm
    have h2 :
        ∑ p ∈ B,
          #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm p.2 → y j = p.1 j) → y p.2 = p.1 p.2) ≤
          ∑ π : Equiv.Perm (Fin n), ∑ x ∈ S, permForcedCount S π x := by
      have hsub :
          ∑ p ∈ B,
            #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
              ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm p.2 → y j = p.1 j) → y p.2 = p.1 p.2) ≤
          ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin n)),
            #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
              ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm p.2 → y j = p.1 j) → y p.2 = p.1 p.2) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      refine le_trans hsub (le_of_eq ?_)
      simp_rw [Finset.sum_product, permForcedCount, Finset.card_filter]
      calc
        ∑ x ∈ S, ∑ i : Fin n, ∑ π : Equiv.Perm (Fin n),
            (if ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm i → y j = x j) → y i = x i
              then 1 else 0)
            = ∑ x ∈ S, ∑ π : Equiv.Perm (Fin n), ∑ i : Fin n,
                (if ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm i → y j = x j) → y i = x i
                  then 1 else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ π : Equiv.Perm (Fin n), ∑ x ∈ S, ∑ i : Fin n,
              (if ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm i → y j = x j) → y i = x i
                then 1 else 0) := Finset.sum_comm
    have h2R :
        ∑ p ∈ B,
          (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            ∀ y ∈ S, (∀ j : Fin n, π.symm j < π.symm p.2 → y j = p.1 j) →
              y p.2 = p.1 p.2) : ℝ) ≤
          ∑ π : Equiv.Perm (Fin n), ∑ x ∈ S, (permForcedCount S π x : ℝ) := by
      exact_mod_cast h2
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2R (Nat.cast_nonneg k))
  have hsum_jensen :
      ∑ π : Equiv.Perm (Fin n), ∑ x ∈ S, (permForcedCount S π x : ℝ) ≤
        (n.factorial : ℝ) * ((#S : ℝ) * ((n : ℝ) - Real.logb 2 (#S : ℝ))) := by
    calc
      ∑ π : Equiv.Perm (Fin n), ∑ x ∈ S, (permForcedCount S π x : ℝ)
          ≤ ∑ _π : Equiv.Perm (Fin n), ((#S : ℝ) * ((n : ℝ) - Real.logb 2 (#S : ℝ))) :=
            Finset.sum_le_sum fun π _ ↦ hjensen π
      _ = (n.factorial : ℝ) * ((#S : ℝ) * ((n : ℝ) - Real.logb 2 (#S : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hmul_le :
      (#B : ℝ) * (n.factorial : ℝ) ≤
        ((k : ℝ) * (#S : ℝ) * ((n : ℝ) - Real.logb 2 (#S : ℝ))) * (n.factorial : ℝ) := by
    calc
      (#B : ℝ) * (n.factorial : ℝ)
          ≤ (k : ℝ) * ((n.factorial : ℝ) * ((#S : ℝ) * ((n : ℝ) - Real.logb 2 (#S : ℝ)))) :=
            le_trans hdouble (mul_le_mul_of_nonneg_left hsum_jensen (Nat.cast_nonneg k))
      _ = ((k : ℝ) * (#S : ℝ) * ((n : ℝ) - Real.logb 2 (#S : ℝ))) * (n.factorial : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul_le hfac_pos

/-- No width-`k` term can accept a `k`-limit of `S'` while rejecting every element of `S'`. -/
theorem term_eval_false_of_isKLimit {n k : ℕ} {S' : Finset (Fin n → Bool)} {t : Term (Fin n)}
    (ht : t.length ≤ k) (hrej : ∀ x ∈ S', t.eval x = false) {y : Fin n → Bool}
    (hy : IsKLimit k S' y) : t.eval y = false := by
  classical
  by_contra hne
  have htrue : t.eval y = true := by cases h : t.eval y <;> simp_all
  set Q : Finset (Fin n) := (t.map Prod.fst).toFinset
  have hQle : Q.card ≤ k :=
    le_trans (List.toFinset_card_le _) (by simpa using ht)
  rcases hy Q hQle with ⟨x, hxS', hxy⟩
  have htx : t.eval x = true := by
    rw [Term.eval_eq_true_iff] at htrue ⊢
    intro l hl
    have hlQ : l.1 ∈ Q := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    rw [hxy l.1 hlQ]
    exact htrue l hl
  have := hrej x hxS'
  rw [htx] at this
  cases this

/-- A term that accepts `|T'|` inputs in `{0, 1}^n` reads at most `n - log₂ |T'|` distinct
variables. -/
private lemma card_vars_term_le_of_accepts {n : ℕ} (t : Term (Fin n))
    (T' : Finset (Fin n → Bool)) (hT' : T'.Nonempty) (hacc : ∀ y ∈ T', t.eval y = true) :
    ((t.map Prod.fst).toFinset.card : ℝ) ≤ (n : ℝ) - Real.logb 2 (#T' : ℝ) := by
  classical
  set Q : Finset (Fin n) := (t.map Prod.fst).toFinset
  rcases hT' with ⟨y0, hy0⟩
  have hT'_le : #T' ≤ 2 ^ (n - Q.card) := by
    have hinj : ∀ y₁ ∈ T', ∀ y₂ ∈ T',
        (fun i : ↥Qᶜ ↦ y₁ i.val) = (fun i : ↥Qᶜ ↦ y₂ i.val) → y₁ = y₂ := by
      intro y₁ h1 y₂ h2 hrest
      funext i
      by_cases hi : i ∈ Q
      · rcases List.mem_map.mp (List.mem_toFinset.mp hi) with ⟨l, hl, rfl⟩
        have h1l := (Term.eval_eq_true_iff y₁ t).mp (hacc y₁ h1) l hl
        have h2l := (Term.eval_eq_true_iff y₂ t).mp (hacc y₂ h2) l hl
        exact h1l.trans h2l.symm
      · exact congrFun hrest ⟨i, Finset.mem_compl.mpr hi⟩
    calc
      #T' = #(T'.image fun y (i : ↥Qᶜ) ↦ y i.val) :=
        (Finset.card_image_of_injOn fun y₁ h1 y₂ h2 h ↦ hinj y₁ h1 y₂ h2 h).symm
      _ ≤ Fintype.card (↥Qᶜ → Bool) := Finset.card_le_univ _
      _ = 2 ^ (n - Q.card) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl,
          Fintype.card_fin]
  have hQ_le_n : Q.card ≤ n := by simpa using Finset.card_le_univ Q
  have hlog : Real.logb 2 (#T' : ℝ) ≤ ((n - Q.card : ℕ) : ℝ) := by
    have hTpos : (0 : ℝ) < (#T' : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨y0, hy0⟩)
    calc
      Real.logb 2 (#T' : ℝ) ≤ Real.logb 2 ((2 ^ (n - Q.card) : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hTpos (by exact_mod_cast hT'_le)
      _ = ((n - Q.card : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
          mul_one]
  rw [Nat.cast_sub hQ_le_n] at hlog
  linarith

/-- **Top-down $\Pi_3^k$ lower bound from a large high-sensitivity zero-set**: if `S ⊆ f⁻¹(false)`
is nonempty, every `x ∈ S` has sensitivity at least `s`, and a $\Pi_3$ circuit `C` of bottom fan-in
at most `k` computes `f` with top fan-in `L = C.topFanIn`, then
`s ≤ k * (n - log₂ (#S / L))`. -/
theorem pi3k_topFanIn_ge_of_highSensitivity {n k : ℕ} {s : ℝ}
    (f : (Fin n → Bool) → Bool) (S : Finset (Fin n → Bool)) (hSne : S.Nonempty)
    (hSzero : ∀ x ∈ S, f x = false)
    (hsens : ∀ x ∈ S, s ≤ (sensitivityAt f x : ℝ))
    (C : Pi3Circuit n) (hC : ∀ x, C.eval x = f x) (hbot : C.HasBottomFanInLe k) :
    s ≤ (k : ℝ) * ((n : ℝ) - Real.logb 2 ((#S : ℝ) / (C.topFanIn : ℝ))) := by
  classical
  have hcov : S ⊆ C.dnfs.toFinset.biUnion fun d ↦ S.filter fun x ↦ d.eval x = false := by
    intro x hx
    have hCx : C.eval x = false := by rw [hC x, hSzero x hx]
    rcases (C.eval_eq_false_iff x).mp hCx with ⟨d, hdC, hdx⟩
    exact Finset.mem_biUnion.mpr ⟨d, List.mem_toFinset.mpr hdC, Finset.mem_filter.mpr ⟨hx, hdx⟩⟩
  have hCpos : 0 < C.topFanIn := by
    rcases hSne with ⟨x0, hx0⟩
    have hCx0 : C.eval x0 = false := by rw [hC x0, hSzero x0 hx0]
    rcases (C.eval_eq_false_iff x0).mp hCx0 with ⟨d, hdC, _⟩
    exact List.length_pos_of_mem hdC
  have hLpos : (0 : ℝ) < (C.topFanIn : ℝ) := by exact_mod_cast hCpos
  obtain ⟨d, hdC, hS'card⟩ : ∃ d ∈ C.dnfs,
      (#S : ℝ) / (C.topFanIn : ℝ) ≤ (#(S.filter fun x ↦ d.eval x = false) : ℝ) := by
    by_contra hall
    push Not at hall
    have h1 : (#S : ℝ) ≤ ∑ d ∈ C.dnfs.toFinset,
        (#(S.filter fun x ↦ d.eval x = false) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    have hne_toFinset : C.dnfs.toFinset.Nonempty := by
      rcases hSne with ⟨x0, hx0⟩
      rcases (C.eval_eq_false_iff x0).mp (by rw [hC x0, hSzero x0 hx0]) with ⟨d, hd, _⟩
      exact ⟨d, List.mem_toFinset.mpr hd⟩
    have hsum := lt_of_le_of_lt h1 (Finset.sum_lt_sum_of_nonempty hne_toFinset fun d hd ↦
      hall d (List.mem_toFinset.mp hd))
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hle : (C.dnfs.toFinset.card : ℝ) ≤ (C.topFanIn : ℝ) := by
      exact_mod_cast List.toFinset_card_le C.dnfs
    have hmul : (C.dnfs.toFinset.card : ℝ) * ((#S : ℝ) / (C.topFanIn : ℝ)) ≤ (#S : ℝ) := by
      calc
        (C.dnfs.toFinset.card : ℝ) * ((#S : ℝ) / (C.topFanIn : ℝ))
            ≤ (C.topFanIn : ℝ) * ((#S : ℝ) / (C.topFanIn : ℝ)) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (#S : ℝ) := mul_div_cancel₀ _ (ne_of_gt hLpos)
    linarith
  set S' := S.filter fun x ↦ d.eval x = false
  have hSpos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hSne.card_pos
  have hS'pos : (0 : ℝ) < (#S' : ℝ) := lt_of_lt_of_le (div_pos hSpos hLpos) hS'card
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS'pos)
  have hsub_bad :
      ((S' ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun p ↦ f (Function.update p.1 p.2 (!p.1 p.2)) ≠ f p.1) ⊆
      ((S' ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun p ↦ ¬IsKLimit k S' (Function.update p.1 p.2 (!p.1 p.2))) := by
    rintro ⟨x, i⟩ hp
    have hxS' : x ∈ S' := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hne : f (Function.update x i (!x i)) ≠ f x := (Finset.mem_filter.mp hp).2
    have hfx : f x = false := hSzero x (Finset.mem_filter.mp hxS').1
    have hfy : f (Function.update x i (!x i)) = true := by
      cases hy : f (Function.update x i (!x i)) <;> simp_all
    have hdy : d.eval (Function.update x i (!x i)) = true :=
      (C.eval_eq_true_iff _).mp (by rw [hC, hfy]) d hdC
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS', Finset.mem_univ _⟩, fun hlim ↦ ?_⟩
    rcases (DNF.eval_eq_true_iff _ _).mp hdy with ⟨t, htd, hty⟩
    have hrej : ∀ z ∈ S', t.eval z = false := by
      intro z hz
      have hdz : d.eval z = false := (Finset.mem_filter.mp hz).2
      by_contra htz
      have htz_true : t.eval z = true := by cases h : t.eval z <;> simp_all
      have : d.eval z = true := (DNF.eval_eq_true_iff _ _).mpr ⟨t, htd, htz_true⟩
      rw [this] at hdz; cases hdz
    have hfalse := term_eval_false_of_isKLimit (hbot d hdC t htd) hrej hlim
    rw [hfalse] at hty; cases hty
  have hlower : (#S' : ℝ) * s ≤
      (#((S' ×ˢ (Finset.univ : Finset (Fin n))).filter
        fun p ↦ f (Function.update p.1 p.2 (!p.1 p.2)) ≠ f p.1) : ℝ) := by
    have hcard_eq :
        #((S' ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun p ↦ f (Function.update p.1 p.2 (!p.1 p.2)) ≠ f p.1) =
        ∑ x ∈ S', sensitivityAt f x := by
      simp_rw [Finset.card_filter, Finset.sum_product,
        Cslib.BitString.sensitivityAt_eq_card_update, Finset.card_filter]
    rw [hcard_eq, Nat.cast_sum]
    calc
      (#S' : ℝ) * s = ∑ _x ∈ S', s := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S', (sensitivityAt f x : ℝ) :=
        Finset.sum_le_sum fun x hx ↦ hsens x (Finset.mem_filter.mp hx).1
  have hupper := card_not_kLimit_neighbors_le (k := k) S' hS'ne
  have hle_card :
      (#((S' ×ˢ (Finset.univ : Finset (Fin n))).filter
        fun p ↦ f (Function.update p.1 p.2 (!p.1 p.2)) ≠ f p.1) : ℝ) ≤
      (#((S' ×ˢ (Finset.univ : Finset (Fin n))).filter
        fun p ↦ ¬IsKLimit k S' (Function.update p.1 p.2 (!p.1 p.2))) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_bad
  have hcomb : s ≤ (k : ℝ) * ((n : ℝ) - Real.logb 2 (#S' : ℝ)) := by
    have h1 := le_trans hlower (le_trans hle_card hupper)
    nlinarith
  have hlog_le : Real.logb 2 ((#S : ℝ) / (C.topFanIn : ℝ)) ≤ Real.logb 2 (#S' : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos hSpos hLpos) hS'card
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- **Top-down unrestricted $\Pi_3$ lower bound from a large high-sensitivity zero-set**:
for every `k : ℕ` and `n ≥ 1`, either `s - 1 ≤ k * (n - log₂ (#S / G))` or
`k < n - log₂ (#S / (n * G^2))`, where `G = C.gateCount`. -/
theorem pi3_gateCount_bound_of_highSensitivity {n k : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (f : (Fin n → Bool) → Bool) (S : Finset (Fin n → Bool)) (hSne : S.Nonempty)
    (hSzero : ∀ x ∈ S, f x = false)
    (hsens : ∀ x ∈ S, s ≤ (sensitivityAt f x : ℝ))
    (C : Pi3Circuit n) (hC : ∀ x, C.eval x = f x) :
    s - 1 ≤ (k : ℝ) * ((n : ℝ) - Real.logb 2 ((#S : ℝ) / (C.gateCount : ℝ))) ∨
      (k : ℝ) < (n : ℝ) - Real.logb 2 ((#S : ℝ) / ((n : ℝ) * (C.gateCount : ℝ) ^ 2)) := by
  classical
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hgt_s, hle_k⟩
  have hCpos : 0 < C.topFanIn := by
    rcases hSne with ⟨x0, hx0⟩
    rcases (C.eval_eq_false_iff x0).mp (by rw [hC x0, hSzero x0 hx0]) with ⟨d, hdC, _⟩
    exact List.length_pos_of_mem hdC
  have hGpos : (0 : ℝ) < (C.gateCount : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hCpos C.topFanIn_le_gateCount)
  have hLleG : (C.topFanIn : ℝ) ≤ (C.gateCount : ℝ) := by exact_mod_cast C.topFanIn_le_gateCount
  have hSpos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hSne.card_pos
  have hcov : S ⊆ C.dnfs.toFinset.biUnion fun d ↦ S.filter fun x ↦ d.eval x = false := by
    intro x hx
    rcases (C.eval_eq_false_iff x).mp (by rw [hC x, hSzero x hx]) with ⟨d, hdC, hdx⟩
    exact Finset.mem_biUnion.mpr ⟨d, List.mem_toFinset.mpr hdC, Finset.mem_filter.mpr ⟨hx, hdx⟩⟩
  obtain ⟨d, hdC, hS'card⟩ : ∃ d ∈ C.dnfs,
      (#S : ℝ) / (C.gateCount : ℝ) ≤ (#(S.filter fun x ↦ d.eval x = false) : ℝ) := by
    by_contra hall
    push Not at hall
    have hne_toFinset : C.dnfs.toFinset.Nonempty := by
      rcases hSne with ⟨x0, hx0⟩
      rcases (C.eval_eq_false_iff x0).mp (by rw [hC x0, hSzero x0 hx0]) with ⟨d, hd, _⟩
      exact ⟨d, List.mem_toFinset.mpr hd⟩
    have h1 : (#S : ℝ) ≤ ∑ d ∈ C.dnfs.toFinset,
        (#(S.filter fun x ↦ d.eval x = false) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    have hlt := lt_of_le_of_lt h1 (Finset.sum_lt_sum_of_nonempty hne_toFinset fun d hd ↦
      hall d (List.mem_toFinset.mp hd))
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hcard_le : (C.dnfs.toFinset.card : ℝ) ≤ (C.gateCount : ℝ) :=
      le_trans (by exact_mod_cast List.toFinset_card_le C.dnfs) hLleG
    have hmul : (C.dnfs.toFinset.card : ℝ) * ((#S : ℝ) / (C.gateCount : ℝ)) ≤ (#S : ℝ) := by
      calc
        (C.dnfs.toFinset.card : ℝ) * ((#S : ℝ) / (C.gateCount : ℝ))
            ≤ (C.gateCount : ℝ) * ((#S : ℝ) / (C.gateCount : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (#S : ℝ) := mul_div_cancel₀ _ (ne_of_gt hGpos)
    linarith
  set S' := S.filter fun x ↦ d.eval x = false
  have hS'pos : (0 : ℝ) < (#S' : ℝ) := lt_of_lt_of_le (div_pos hSpos hGpos) hS'card
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS'pos)
  set A := (S' ×ˢ (Finset.univ : Finset (Fin n))).filter fun p ↦
    f (Function.update p.1 p.2 (!p.1 p.2)) = true ∧
      IsKLimit k S' (Function.update p.1 p.2 (!p.1 p.2))
  have hA_ge : (#S' : ℝ) ≤ (#A : ℝ) := by
    set Sens := (S' ×ˢ (Finset.univ : Finset (Fin n))).filter fun p ↦
      f (Function.update p.1 p.2 (!p.1 p.2)) ≠ f p.1
    set Bad := (S' ×ˢ (Finset.univ : Finset (Fin n))).filter fun p ↦
      ¬IsKLimit k S' (Function.update p.1 p.2 (!p.1 p.2))
    have hsub : Sens ⊆ A ∪ Bad := by
      rintro ⟨x, i⟩ hp
      have hxS' : x ∈ S' := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hne : f (Function.update x i (!x i)) ≠ f x := (Finset.mem_filter.mp hp).2
      have hfx : f x = false := hSzero x (Finset.mem_filter.mp hxS').1
      have hfy : f (Function.update x i (!x i)) = true := by
        cases hy : f (Function.update x i (!x i)) <;> simp_all
      by_cases hlim : IsKLimit k S' (Function.update x i (!x i))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hxS', Finset.mem_univ _⟩, hfy, hlim⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hxS', Finset.mem_univ _⟩, hlim⟩)
    have hSens_ge : (#S' : ℝ) * s ≤ (#Sens : ℝ) := by
      have hcard_eq : #Sens = ∑ x ∈ S', sensitivityAt f x := by
        dsimp only [Sens]
        simp_rw [Finset.card_filter, Finset.sum_product,
        Cslib.BitString.sensitivityAt_eq_card_update, Finset.card_filter]
      rw [hcard_eq, Nat.cast_sum]
      calc
        (#S' : ℝ) * s = ∑ _x ∈ S', s := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S', (sensitivityAt f x : ℝ) :=
          Finset.sum_le_sum fun x hx ↦ hsens x (Finset.mem_filter.mp hx).1
    have hBad_le : (#Bad : ℝ) ≤ (k : ℝ) * (#S' : ℝ) * ((n : ℝ) - Real.logb 2 (#S' : ℝ)) :=
      card_not_kLimit_neighbors_le (k := k) S' hS'ne
    have hlog_le : Real.logb 2 ((#S : ℝ) / (C.gateCount : ℝ)) ≤ Real.logb 2 (#S' : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos hSpos hGpos) hS'card
    have hcard_union : (#Sens : ℝ) ≤ (#A : ℝ) + (#Bad : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le A Bad)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hBad_ub : (#Bad : ℝ) ≤ (#S' : ℝ) * ((k : ℝ) *
        ((n : ℝ) - Real.logb 2 ((#S : ℝ) / (C.gateCount : ℝ)))) := by
      have : (k : ℝ) * ((n : ℝ) - Real.logb 2 (#S' : ℝ)) ≤
          (k : ℝ) * ((n : ℝ) - Real.logb 2 ((#S : ℝ) / (C.gateCount : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hk_nn
      nlinarith
    nlinarith
  set T : Finset (Fin n → Bool) := A.image fun p ↦ Function.update p.1 p.2 (!p.1 p.2)
  have hT_ge : (#S' : ℝ) / (n : ℝ) ≤ (#T : ℝ) := by
    have hA_le_nT : #A ≤ n * #T := by
      have hcovA : A ⊆ T.biUnion fun y ↦
          (Finset.univ : Finset (Fin n)).image fun i ↦ (Function.update y i (!y i), i) := by
        rintro ⟨x, i⟩ hxi
        refine Finset.mem_biUnion.mpr ⟨Function.update x i (!x i),
          Finset.mem_image_of_mem _ hxi, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
        refine Prod.ext (funext fun j ↦ ?_) rfl
        by_cases hji : j = i
        · subst hji; simp [Function.update_self]
        · simp [Function.update_of_ne hji]
      calc
        #A ≤ ∑ y ∈ T, #((Finset.univ : Finset (Fin n)).image
              fun i ↦ (Function.update y i (!y i), i)) :=
            le_trans (Finset.card_le_card hcovA) Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ T, n := Finset.sum_le_sum fun _ _ ↦
            (Finset.card_image_le).trans (by simp)
        _ = n * #T := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hn_pos]
    have hA_leR : (#A : ℝ) ≤ (n : ℝ) * (#T : ℝ) := by exact_mod_cast hA_le_nT
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hTne : T.Nonempty := by
    have hTpos : (0 : ℝ) < (#T : ℝ) := lt_of_lt_of_le (div_pos hS'pos hn_pos) hT_ge
    exact Finset.card_pos.mp (by exact_mod_cast hTpos)
  have hTacc : ∀ y ∈ T, d.eval y = true := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨x, i⟩, hxi, rfl⟩
    have hfy : f (Function.update x i (!x i)) = true := (Finset.mem_filter.mp hxi).2.1
    exact (C.eval_eq_true_iff _).mp (by rw [hC, hfy]) d hdC
  have hTcov : T ⊆ d.toFinset.biUnion fun t ↦ T.filter fun y ↦ t.eval y = true := by
    intro y hy
    rcases (DNF.eval_eq_true_iff _ _).mp (hTacc y hy) with ⟨t, htd, hty⟩
    exact Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr htd, Finset.mem_filter.mpr ⟨hy, hty⟩⟩
  obtain ⟨t, htd, hT'card⟩ : ∃ t ∈ d,
      (#T : ℝ) / (C.gateCount : ℝ) ≤ (#(T.filter fun y ↦ t.eval y = true) : ℝ) := by
    by_contra hall
    push Not at hall
    have hdne : d.toFinset.Nonempty := by
      rcases hTne with ⟨y0, hy0⟩
      rcases (DNF.eval_eq_true_iff _ _).mp (hTacc y0 hy0) with ⟨t, ht, _⟩
      exact ⟨t, List.mem_toFinset.mpr ht⟩
    have h1 : (#T : ℝ) ≤ ∑ t ∈ d.toFinset, (#(T.filter fun y ↦ t.eval y = true) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hTcov) Finset.card_biUnion_le
    have hlt := lt_of_le_of_lt h1 (Finset.sum_lt_sum_of_nonempty hdne fun t ht ↦
      hall t (List.mem_toFinset.mp ht))
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hd_le_G : (d.toFinset.card : ℝ) ≤ (C.gateCount : ℝ) := by
      exact_mod_cast le_trans (List.toFinset_card_le d) (C.length_le_gateCount hdC)
    have hmul : (d.toFinset.card : ℝ) * ((#T : ℝ) / (C.gateCount : ℝ)) ≤ (#T : ℝ) := by
      calc
        (d.toFinset.card : ℝ) * ((#T : ℝ) / (C.gateCount : ℝ))
            ≤ (C.gateCount : ℝ) * ((#T : ℝ) / (C.gateCount : ℝ)) :=
              mul_le_mul_of_nonneg_right hd_le_G (by positivity)
        _ = (#T : ℝ) := mul_div_cancel₀ _ (ne_of_gt hGpos)
    linarith
  set T' := T.filter fun y ↦ t.eval y = true
  have hT'_lb : (#S : ℝ) / ((n : ℝ) * (C.gateCount : ℝ) ^ 2) ≤ (#T' : ℝ) := by
    calc
      (#S : ℝ) / ((n : ℝ) * (C.gateCount : ℝ) ^ 2)
          = ((#S : ℝ) / (C.gateCount : ℝ)) / (n : ℝ) / (C.gateCount : ℝ) := by ring
      _ ≤ (#S' : ℝ) / (n : ℝ) / (C.gateCount : ℝ) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hS'card (le_of_lt hn_pos))
              (le_of_lt hGpos)
      _ ≤ (#T : ℝ) / (C.gateCount : ℝ) := div_le_div_of_nonneg_right hT_ge (le_of_lt hGpos)
      _ ≤ (#T' : ℝ) := hT'card
  have hT'pos : (0 : ℝ) < (#T' : ℝ) :=
    lt_of_lt_of_le (div_pos hSpos (mul_pos hn_pos (sq_pos_of_pos hGpos))) hT'_lb
  have hT'ne : T'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hT'pos)
  have hvars_le := card_vars_term_le_of_accepts t T' hT'ne (fun y hy ↦ (Finset.mem_filter.mp hy).2)
  have hlog_T' :
      Real.logb 2 ((#S : ℝ) / ((n : ℝ) * (C.gateCount : ℝ) ^ 2)) ≤ Real.logb 2 (#T' : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num)
      (div_pos hSpos (mul_pos hn_pos (sq_pos_of_pos hGpos))) hT'_lb
  have hQ_le_k : (t.map Prod.fst).toFinset.card ≤ k := by
    have hR : ((t.map Prod.fst).toFinset.card : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast hR
  rcases hT'ne with ⟨y0, hy0⟩
  have hy0T : y0 ∈ T := (Finset.mem_filter.mp hy0).1
  have hy0t : t.eval y0 = true := (Finset.mem_filter.mp hy0).2
  rcases Finset.mem_image.mp hy0T with ⟨⟨x0, i0⟩, hxi0, rfl⟩
  have hlim0 : IsKLimit k S' (Function.update x0 i0 (!x0 i0)) :=
    (Finset.mem_filter.mp hxi0).2.2
  rcases hlim0 (t.map Prod.fst).toFinset hQ_le_k with ⟨z, hzS', hzy⟩
  have htz : t.eval z = true := by
    rw [Term.eval_eq_true_iff] at hy0t ⊢
    intro l hl
    rw [hzy l.1 (List.mem_toFinset.mpr (List.mem_map_of_mem hl))]
    exact hy0t l hl
  have hdz_true : d.eval z = true := (DNF.eval_eq_true_iff _ _).mpr ⟨t, htd, htz⟩
  have hdz_false : d.eval z = false := (Finset.mem_filter.mp hzS').2
  rw [hdz_true] at hdz_false
  cases hdz_false

end Cslib.BooleanFunction

end
