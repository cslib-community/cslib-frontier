/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.JetArray.Basic
public import Mathlib.Data.Nat.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Dense truncated bivariate jet arrays in polynomial time

Appendix B.2 of [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] represents
elements of the truncated bivariate polynomial ring `ℤ[V]/(V^ℓ)[z]/(z^J)` as dense `J × ℓ`
tables of integer coefficients, stored in their unique representative modulo `(z^J, V^ℓ)`.

Re-exporting the executable operations and algebraic laws from
`CslibFrontier.Computability.PolyTime.JetArray.Basic`, this module establishes `ℓ₁`
coefficient-norm and binary bit-length bounds for truncated 2D convolution, and certifies that
every operation is computable in polynomial time on multi-tape Turing machines
(`Turing.MultiTapeTM.ComputableInPolyTime`) with dimensions `(J, ℓ)` in unary and coefficient
tables in `Cslib.encIntTable`, whose entries are binary.

## Main definitions

* `Cslib.jetL1Norm`: the `ℓ₁` coefficient norm `∑ |c_{j, u}|` of a list of rows.
* `Cslib.encJetWithDims`: the encoding of a jet array together with its unary dimensions.

## Main results

* `Cslib.jetL1Norm_addJet_le`, `Cslib.jetL1Norm_convJet_le`: subadditivity and submultiplicativity
  of the `ℓ₁` coefficient norm under truncated addition and 2D convolution.
* `Cslib.size_natAbs_rowEntry_convJet_le`, `Cslib.length_encIntBin_mem_convJet_le`: binary
  magnitude and encoded bit-length bounds on entries of `convJet`.
* `Cslib.computableInPolyTime_zeroJet`, `Cslib.computableInPolyTime_constJet`,
  `Cslib.computableInPolyTime_zJet`, `Cslib.computableInPolyTime_vJet`,
  `Cslib.computableInPolyTime_addJet`, `Cslib.computableInPolyTime_negJet`,
  `Cslib.computableInPolyTime_subJet`, `Cslib.computableInPolyTime_smulJet`,
  `Cslib.computableInPolyTime_shiftZJet`, `Cslib.computableInPolyTime_shiftVJet`,
  `Cslib.computableInPolyTime_convJet`: plain `ComputableInPolyTime` composition rules and
  direct certificates (`zeroJet_polytime`, …, `convJet_polytime`).

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]
-/

public section

namespace Cslib

/-! ### `ℓ₁` coefficient norm and binary bit-length bounds -/

/-- The `ℓ₁` coefficient norm `∑ |c|` of a list of integer rows. -/
@[expose] def jetL1Norm (A : List (List ℤ)) : ℕ :=
  (A.map fun row => (row.map Int.natAbs).sum).sum

lemma jetL1Norm_tabulateTable (J ℓ : ℕ) (g : ℕ → ℕ → ℤ) :
    jetL1Norm (tabulateTable J ℓ g) =
      ∑ j ∈ Finset.range J, ∑ u ∈ Finset.range ℓ, (g j u).natAbs := by
  simp only [jetL1Norm, tabulateTable, List.map_map, Function.comp_def, List.sum_map_range,
    Finset.sum_range]

private lemma sum_getD_natAbs_le (ℓ : ℕ) (row : List ℤ) :
    (∑ u ∈ Finset.range ℓ, (row.getD u 0).natAbs) ≤ (row.map Int.natAbs).sum := by
  induction row generalizing ℓ with
  | nil => simp
  | cons x xs ih =>
    cases ℓ with
    | zero => simp
    | succ ℓ' =>
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.sum_cons]
      have h := ih ℓ'
      omega

/-- Truncating any list of rows to `(J, ℓ)` cannot increase its `ℓ₁` coefficient norm. -/
lemma sum_rowEntry_natAbs_le_jetL1Norm (J ℓ : ℕ) (A : List (List ℤ)) :
    (∑ j ∈ Finset.range J, ∑ u ∈ Finset.range ℓ, (rowEntry A j u).natAbs) ≤ jetL1Norm A := by
  induction A generalizing J with
  | nil => simp [rowEntry, jetL1Norm]
  | cons row rows ih =>
    cases J with
    | zero => simp
    | succ J' =>
      rw [Finset.sum_range_succ']
      simp only [rowEntry, List.getD_cons_zero, List.getD_cons_succ, jetL1Norm, List.map_cons,
        List.sum_cons]
      have hrow := sum_getD_natAbs_le ℓ row
      have hrows := ih J'
      simp only [rowEntry, jetL1Norm] at hrows
      omega

/-- On a `(J, ℓ)`-shaped jet array, `jetL1Norm` equals the sum of in-bounds `|rowEntry A j u|`. -/
lemma jetL1Norm_eq_sum_rowEntry {J ℓ : ℕ} {A : List (List ℤ)} (hA : IsTableShape J ℓ A) :
    jetL1Norm A = ∑ j ∈ Finset.range J, ∑ u ∈ Finset.range ℓ, (rowEntry A j u).natAbs := by
  conv_lhs => rw [← tabulateTable_rowEntry hA]
  exact jetL1Norm_tabulateTable J ℓ (rowEntry A)

@[simp]
theorem jetL1Norm_zeroJet (J ℓ : ℕ) : jetL1Norm (zeroJet J ℓ) = 0 := by
  simp [zeroJet, jetL1Norm_tabulateTable]

theorem jetL1Norm_constJet_le (J ℓ : ℕ) (c : ℤ) :
    jetL1Norm (constJet J ℓ c) ≤ c.natAbs := by
  rw [constJet, jetL1Norm_tabulateTable]
  cases J with
  | zero => simp
  | succ J' =>
    cases ℓ with
    | zero => simp
    | succ ℓ' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, false_and, and_false, ↓reduceIte, Int.natAbs_zero,
        Finset.sum_const_zero, zero_add, and_self, le_rfl]

theorem jetL1Norm_negJet_le (J ℓ : ℕ) (A : List (List ℤ)) :
    jetL1Norm (negJet J ℓ A) ≤ jetL1Norm A := by
  rw [negJet, jetL1Norm_tabulateTable]
  simp only [Int.natAbs_neg]
  exact sum_rowEntry_natAbs_le_jetL1Norm J ℓ A

/-- Triangle inequality for the `ℓ₁` coefficient norm under `addJet`. -/
theorem jetL1Norm_addJet_le (J ℓ : ℕ) (A B : List (List ℤ)) :
    jetL1Norm (addJet J ℓ A B) ≤ jetL1Norm A + jetL1Norm B := by
  rw [addJet, jetL1Norm_tabulateTable]
  calc
    (∑ j ∈ Finset.range J, ∑ u ∈ Finset.range ℓ, (rowEntry A j u + rowEntry B j u).natAbs)
        ≤ ∑ j ∈ Finset.range J, ∑ u ∈ Finset.range ℓ,
            ((rowEntry A j u).natAbs + (rowEntry B j u).natAbs) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Int.natAbs_add_le _ _
    _ = (∑ j ∈ Finset.range J, ∑ u ∈ Finset.range ℓ, (rowEntry A j u).natAbs) +
          (∑ j ∈ Finset.range J, ∑ u ∈ Finset.range ℓ, (rowEntry B j u).natAbs) := by
          simp only [Finset.sum_add_distrib]
    _ ≤ jetL1Norm A + jetL1Norm B :=
          Nat.add_le_add (sum_rowEntry_natAbs_le_jetL1Norm J ℓ A)
            (sum_rowEntry_natAbs_le_jetL1Norm J ℓ B)

theorem jetL1Norm_subJet_le (J ℓ : ℕ) (A B : List (List ℤ)) :
    jetL1Norm (subJet J ℓ A B) ≤ jetL1Norm A + jetL1Norm B := by
  rw [subJet_eq_addJet_negJet]
  exact (jetL1Norm_addJet_le J ℓ A _).trans
    (Nat.add_le_add_left (jetL1Norm_negJet_le J ℓ B) _)

theorem jetL1Norm_smulJet_le (J ℓ : ℕ) (c : ℤ) (A : List (List ℤ)) :
    jetL1Norm (smulJet J ℓ c A) ≤ c.natAbs * jetL1Norm A := by
  rw [smulJet, jetL1Norm_tabulateTable]
  simp only [Int.natAbs_mul, ← Finset.mul_sum]
  exact Nat.mul_le_mul_left c.natAbs (sum_rowEntry_natAbs_le_jetL1Norm J ℓ A)

theorem jetL1Norm_shiftZJet_le (J ℓ : ℕ) (A : List (List ℤ)) :
    jetL1Norm (shiftZJet J ℓ A) ≤ jetL1Norm A := by
  rw [shiftZJet, jetL1Norm_tabulateTable]
  cases J with
  | zero => simp
  | succ J' =>
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Int.natAbs_zero, Finset.sum_const_zero, add_zero, Nat.succ_ne_zero,
      Nat.add_sub_cancel]
    exact sum_rowEntry_natAbs_le_jetL1Norm J' ℓ A

theorem jetL1Norm_shiftVJet_le (J ℓ : ℕ) (A : List (List ℤ)) :
    jetL1Norm (shiftVJet J ℓ A) ≤ jetL1Norm A := by
  rw [shiftVJet, jetL1Norm_tabulateTable]
  cases ℓ with
  | zero => simp
  | succ ℓ' =>
    have hrow (j : ℕ) :
        (∑ u ∈ Finset.range (ℓ' + 1), (if u = 0 then 0 else rowEntry A j (u - 1)).natAbs) =
          ∑ u ∈ Finset.range ℓ', (rowEntry A j u).natAbs := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Int.natAbs_zero, add_zero]
    simp only [hrow]
    exact sum_rowEntry_natAbs_le_jetL1Norm J ℓ' A

private lemma sum_conv_nat_le_mul (N : ℕ) (a b : ℕ → ℕ) :
    (∑ j ∈ Finset.range N, ∑ j₁ ∈ Finset.range (j + 1), a j₁ * b (j - j₁)) ≤
      (∑ j₁ ∈ Finset.range N, a j₁) * (∑ j₂ ∈ Finset.range N, b j₂) := by
  rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
  let S := (Finset.range N).sigma fun j => Finset.range (j + 1)
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
  have hinj : Set.InjOn φ S := by
    intro ⟨j, j₁⟩ hp ⟨j', j₁'⟩ hq hφ
    simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp hq
    simp only [φ, Prod.mk.injEq] at hφ
    simp only [Sigma.mk.injEq, heq_eq_eq]
    omega
  have hsub : S.image φ ⊆ Finset.range N ×ˢ Finset.range N := by
    intro q hq
    obtain ⟨⟨j, j₁⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [φ, Finset.mem_product, Finset.mem_range]
    omega
  calc
    (∑ p ∈ S, a p.2 * b (p.1 - p.2))
        = ∑ q ∈ S.image φ, a q.1 * b q.2 :=
          (Finset.sum_image (f := fun q : ℕ × ℕ => a q.1 * b q.2) hinj).symm
    _ ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range N, a q.1 * b q.2 :=
          Finset.sum_le_sum_of_subset hsub

/-- Submultiplicativity of the `ℓ₁` coefficient norm under truncated 2D convolution
([OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix B.2):
`‖A * B mod (z^J, V^ℓ)‖₁ ≤ ‖A‖₁ · ‖B‖₁`. -/
theorem jetL1Norm_convJet_le (J ℓ : ℕ) (A B : List (List ℤ)) :
    jetL1Norm (convJet J ℓ A B) ≤ jetL1Norm A * jetL1Norm B := by
  rw [convJet, jetL1Norm_tabulateTable]
  let rowNorm (M : List (List ℤ)) (j : ℕ) : ℕ :=
    ∑ u ∈ Finset.range ℓ, (rowEntry M j u).natAbs
  have hentry (j u : ℕ) :
      (convEntry A B j u).natAbs ≤
        ∑ j₁ ∈ Finset.range (j + 1), ∑ u₁ ∈ Finset.range (u + 1),
          (rowEntry A j₁ u₁).natAbs * (rowEntry B (j - j₁) (u - u₁)).natAbs := by
    rw [convEntry_eq_sum]
    refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun j₁ _ => ?_)
    refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun u₁ _ => ?_)
    rw [Int.natAbs_mul]
  calc
    (∑ j ∈ Finset.range J, ∑ u ∈ Finset.range ℓ, (convEntry A B j u).natAbs)
        ≤ ∑ j ∈ Finset.range J, ∑ u ∈ Finset.range ℓ,
            ∑ j₁ ∈ Finset.range (j + 1), ∑ u₁ ∈ Finset.range (u + 1),
              (rowEntry A j₁ u₁).natAbs * (rowEntry B (j - j₁) (u - u₁)).natAbs :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun u _ => hentry j u
    _ = ∑ j ∈ Finset.range J, ∑ j₁ ∈ Finset.range (j + 1),
          ∑ u ∈ Finset.range ℓ, ∑ u₁ ∈ Finset.range (u + 1),
            (rowEntry A j₁ u₁).natAbs * (rowEntry B (j - j₁) (u - u₁)).natAbs :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range J, ∑ j₁ ∈ Finset.range (j + 1),
          rowNorm A j₁ * rowNorm B (j - j₁) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j₁ _ =>
            sum_conv_nat_le_mul ℓ (fun u₁ => (rowEntry A j₁ u₁).natAbs)
              (fun u₂ => (rowEntry B (j - j₁) u₂).natAbs)
    _ ≤ (∑ j₁ ∈ Finset.range J, rowNorm A j₁) * (∑ j₂ ∈ Finset.range J, rowNorm B j₂) :=
          sum_conv_nat_le_mul J (rowNorm A) (rowNorm B)
    _ ≤ jetL1Norm A * jetL1Norm B :=
          Nat.mul_le_mul (sum_rowEntry_natAbs_le_jetL1Norm J ℓ A)
            (sum_rowEntry_natAbs_le_jetL1Norm J ℓ B)

/-- Every stored entry of `A` has magnitude bounded by `jetL1Norm A`. -/
lemma natAbs_le_jetL1Norm_of_mem {A : List (List ℤ)} {row : List ℤ} (hrow : row ∈ A)
    {z : ℤ} (hz : z ∈ row) : z.natAbs ≤ jetL1Norm A := by
  have hz' : z.natAbs ∈ row.map Int.natAbs := List.mem_map_of_mem hz
  have hrow' : (row.map Int.natAbs).sum ∈ A.map fun r => (r.map Int.natAbs).sum :=
    List.mem_map_of_mem hrow
  exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hz').trans
    (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hrow')

/-- Every coefficient `rowEntry A j u` has magnitude bounded by `jetL1Norm A`. -/
lemma natAbs_rowEntry_le_jetL1Norm (A : List (List ℤ)) (j u : ℕ) :
    (rowEntry A j u).natAbs ≤ jetL1Norm A :=
  rowEntry_rel_of_mem (Nat.zero_le _) (fun _ hrow _ hz => natAbs_le_jetL1Norm_of_mem hrow hz) j u

/-- Magnitude bound on every entry of `convJet` in terms of input `ℓ₁` norms. -/
theorem natAbs_rowEntry_convJet_le_norm (J ℓ : ℕ) (A B : List (List ℤ)) (j u : ℕ) :
    (rowEntry (convJet J ℓ A B) j u).natAbs ≤ jetL1Norm A * jetL1Norm B :=
  (natAbs_rowEntry_le_jetL1Norm _ j u).trans (jetL1Norm_convJet_le J ℓ A B)

/-- Encoded bit-length bound on every stored entry of `convJet` via input `ℓ₁` norms. -/
theorem length_encIntBin_mem_convJet_le_norm {J ℓ : ℕ} {A B : List (List ℤ)}
    {row : List ℤ} (hrow : row ∈ convJet J ℓ A B) {z : ℤ} (hz : z ∈ row) :
    (Turing.MultiTapeTM.encIntBin z).length ≤ (jetL1Norm A * jetL1Norm B).size + 1 := by
  rw [Turing.MultiTapeTM.length_encIntBin]
  exact Nat.add_le_add_right
    (Nat.size_le_size ((natAbs_le_jetL1Norm_of_mem hrow hz).trans (jetL1Norm_convJet_le J ℓ A B)))
    1

/-- Entrywise max-magnitude bound for `convJet`: if entries of `A` and `B` have magnitudes at most
`MA` and `MB`, then every coefficient of `convJet J ℓ A B` has magnitude at most
`J * ℓ * (MA * MB)`. -/
theorem natAbs_rowEntry_convJet_le {J ℓ MA MB : ℕ} {A B : List (List ℤ)}
    (hA : ∀ row ∈ A, ∀ z ∈ row, z.natAbs ≤ MA)
    (hB : ∀ row ∈ B, ∀ z ∈ row, z.natAbs ≤ MB) (j u : ℕ) :
    (rowEntry (convJet J ℓ A B) j u).natAbs ≤ J * ℓ * (MA * MB) := by
  have hA' := rowEntry_rel_of_mem (Nat.zero_le MA) hA
  have hB' := rowEntry_rel_of_mem (Nat.zero_le MB) hB
  rw [convJet, rowEntry_tabulateTable]
  split_ifs with hju
  · obtain ⟨hj, hu⟩ := hju
    rw [convEntry_eq_sum]
    calc
      (∑ j₁ ∈ Finset.range (j + 1), ∑ u₁ ∈ Finset.range (u + 1),
          rowEntry A j₁ u₁ * rowEntry B (j - j₁) (u - u₁)).natAbs
          ≤ ∑ j₁ ∈ Finset.range (j + 1), ∑ u₁ ∈ Finset.range (u + 1),
              (rowEntry A j₁ u₁ * rowEntry B (j - j₁) (u - u₁)).natAbs := by
            refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
            exact Int.natAbs_sum_le _ _
      _ ≤ ∑ _j₁ ∈ Finset.range (j + 1), ∑ _u₁ ∈ Finset.range (u + 1), MA * MB := by
            refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun u₁ _ => ?_
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul (hA' j₁ u₁) (hB' (j - j₁) (u - u₁))
      _ = (j + 1) * (u + 1) * (MA * MB) := by
            simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_assoc]
      _ ≤ J * ℓ * (MA * MB) := by gcongr <;> omega
  · exact Nat.zero_le _

/-- Binary magnitude-size bound for `convJet`: if stored entries of `A` and `B` have binary
magnitude size at most `bA` and `bB`, then every coefficient of `convJet J ℓ A B` has binary
magnitude size at most `bA + bB + (J * ℓ).size`. -/
theorem size_natAbs_rowEntry_convJet_le {J ℓ bA bB : ℕ} {A B : List (List ℤ)}
    (hA : ∀ row ∈ A, ∀ z ∈ row, z.natAbs.size ≤ bA)
    (hB : ∀ row ∈ B, ∀ z ∈ row, z.natAbs.size ≤ bB) (j u : ℕ) :
    (rowEntry (convJet J ℓ A B) j u).natAbs.size ≤ bA + bB + (J * ℓ).size := by
  have hA' := rowEntry_rel_of_mem (by simp) hA
  have hB' := rowEntry_rel_of_mem (by simp) hB
  rw [convJet, rowEntry_tabulateTable]
  split_ifs with hju
  · obtain ⟨hj, hu⟩ := hju
    unfold convEntry
    rw [← Function.comp_def List.sum, ← List.map_map, ← List.sum_flatten,
      ← List.flatMap_def]
    let terms := (List.range (j + 1)).flatMap fun j₁ =>
      (List.range (u + 1)).map fun u₁ => rowEntry A j₁ u₁ * rowEntry B (j - j₁) (u - u₁)
    have hmem : ∀ z ∈ terms, z.natAbs.size ≤ bA + bB := by
      intro z hz
      obtain ⟨j₁, -, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨u₁, -, rfl⟩ := List.mem_map.mp hz
      exact (Int.size_natAbs_mul_le _ _).trans (Nat.add_le_add (hA' j₁ u₁) (hB' _ _))
    have hlen : terms.length = (j + 1) * (u + 1) := by
      simp [terms, List.length_flatMap]
    refine (Int.size_natAbs_sum_le hmem).trans ?_
    rw [hlen]
    exact Nat.add_le_add_left (Nat.size_le_size (Nat.mul_le_mul hj hu)) (bA + bB)
  · simp

/-- Encoded bit-length bound for every stored entry of `convJet`: if stored entries of `A` and `B`
have `encIntBin` length at most `bA + 1` and `bB + 1`, then every stored entry of
`convJet J ℓ A B` has `encIntBin` length at most `bA + bB + (J * ℓ).size + 1`. -/
theorem length_encIntBin_mem_convJet_le {J ℓ bA bB : ℕ} {A B : List (List ℤ)}
    (hA : ∀ row ∈ A, ∀ z ∈ row, (Turing.MultiTapeTM.encIntBin z).length ≤ bA + 1)
    (hB : ∀ row ∈ B, ∀ z ∈ row, (Turing.MultiTapeTM.encIntBin z).length ≤ bB + 1)
    {row : List ℤ} (hrow : row ∈ convJet J ℓ A B) {z : ℤ} (hz : z ∈ row) :
    (Turing.MultiTapeTM.encIntBin z).length ≤ bA + bB + (J * ℓ).size + 1 := by
  obtain ⟨j, u, rfl⟩ := exists_rowEntry_eq hrow hz
  rw [Turing.MultiTapeTM.length_encIntBin]
  exact Nat.add_le_add_right (size_natAbs_rowEntry_convJet_le
    (fun r hr x hx =>
      Nat.le_of_add_le_add_right (Turing.MultiTapeTM.length_encIntBin x ▸ hA r hr x hx))
    (fun r hr x hx =>
      Nat.le_of_add_le_add_right (Turing.MultiTapeTM.length_encIntBin x ▸ hB r hr x hx))
    j u) 1

/-! ### Plain polynomial-time certificates -/

section PolyTime

open Turing MultiTapeTM

variable {α : Type} {encIn : α ↪ List Bool}

/-- A jet array with its dimensions in unary: the pair `((J, ℓ), A)`. The dimension pair is framed,
and inside it the unary `J` is framed again before the unary `ℓ`; the array `A` follows, encoded by
`encIntTable` with binary entries. -/
abbrev encJetWithDims : (ℕ × ℕ) × List (List ℤ) ↪ List Bool :=
  encProd (encProd encUnary encUnary) encIntTable

@[local fun_prop]
private theorem computableInPolyTime_ite_nat_eq {β γ : Type} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {a b : β → ℕ} {t e : β → γ}
    (ha : ComputableInPolyTime a encB encUnary) (hb : ComputableInPolyTime b encB encUnary)
    (ht : ComputableInPolyTime t encB encC) (he : ComputableInPolyTime e encB encC) :
    ComputableInPolyTime (fun x => if a x = b x then t x else e x) encB encC := by
  rw [show (fun x => if a x = b x then t x else e x) =
      fun x => if a x == b x then t x else e x by
    funext x
    simp]
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_ite_nat_eq_and {β γ : Type} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {a₁ b₁ a₂ b₂ : β → ℕ} {t e : β → γ}
    (ha₁ : ComputableInPolyTime a₁ encB encUnary) (hb₁ : ComputableInPolyTime b₁ encB encUnary)
    (ha₂ : ComputableInPolyTime a₂ encB encUnary) (hb₂ : ComputableInPolyTime b₂ encB encUnary)
    (ht : ComputableInPolyTime t encB encC) (he : ComputableInPolyTime e encB encC) :
    ComputableInPolyTime (fun x => if a₁ x = b₁ x ∧ a₂ x = b₂ x then t x else e x) encB encC := by
  rw [show (fun x => if a₁ x = b₁ x ∧ a₂ x = b₂ x then t x else e x) =
      fun x => if (a₁ x == b₁ x && a₂ x == b₂ x) then t x else e x by
    funext x
    simp]
  fun_prop

/-- `zeroJet` is computable in polynomial time for unary `(J, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_zeroJet {J ℓ : α → ℕ}
    (hJ : ComputableInPolyTime J encIn encUnary)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary) :
    ComputableInPolyTime (fun x => zeroJet (J x) (ℓ x))
      encIn encIntTable :=
  computableInPolyTime_tabulateTable hJ hℓ (.const 0)

/-- `constJet` is computable in polynomial time for unary `(J, ℓ)` and binary `c`. -/
@[fun_prop]
theorem computableInPolyTime_constJet {J ℓ : α → ℕ} {c : α → ℤ}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hc : ComputableInPolyTime c encIn encIntBin) :
    ComputableInPolyTime (fun x => constJet (J x) (ℓ x) (c x))
      encIn encIntTable :=
  computableInPolyTime_tabulateTable hJ hℓ (by fun_prop)

/-- `zJet` is computable in polynomial time for unary `(J, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_zJet {J ℓ : α → ℕ}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary) :
    ComputableInPolyTime (fun x => zJet (J x) (ℓ x)) encIn encIntTable :=
  computableInPolyTime_tabulateTable hJ hℓ (by fun_prop)

/-- `vJet` is computable in polynomial time for unary `(J, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_vJet {J ℓ : α → ℕ}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary) :
    ComputableInPolyTime (fun x => vJet (J x) (ℓ x)) encIn encIntTable :=
  computableInPolyTime_tabulateTable hJ hℓ (by fun_prop)

/-- `addJet` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_addJet {J ℓ : α → ℕ} {A B : α → List (List ℤ)}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable)
    (hB : ComputableInPolyTime B encIn encIntTable) :
    ComputableInPolyTime (fun x => addJet (J x) (ℓ x) (A x) (B x))
      encIn encIntTable :=
  computableInPolyTime_tabulateTable hJ hℓ (by fun_prop)

/-- `negJet` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_negJet {J ℓ : α → ℕ} {A : α → List (List ℤ)}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable) :
    ComputableInPolyTime (fun x => negJet (J x) (ℓ x) (A x)) encIn encIntTable :=
  computableInPolyTime_tabulateTable hJ hℓ (by fun_prop)

/-- `subJet` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_subJet {J ℓ : α → ℕ} {A B : α → List (List ℤ)}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable)
    (hB : ComputableInPolyTime B encIn encIntTable) :
    ComputableInPolyTime (fun x => subJet (J x) (ℓ x) (A x) (B x))
      encIn encIntTable :=
  computableInPolyTime_tabulateTable hJ hℓ (by fun_prop)

/-- `smulJet` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_smulJet {J ℓ : α → ℕ} {c : α → ℤ} {A : α → List (List ℤ)}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hc : ComputableInPolyTime c encIn encIntBin)
    (hA : ComputableInPolyTime A encIn encIntTable) :
    ComputableInPolyTime (fun x => smulJet (J x) (ℓ x) (c x) (A x))
      encIn encIntTable :=
  computableInPolyTime_tabulateTable hJ hℓ (by fun_prop)

/-- `shiftZJet` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_shiftZJet {J ℓ : α → ℕ} {A : α → List (List ℤ)}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable) :
    ComputableInPolyTime (fun x => shiftZJet (J x) (ℓ x) (A x))
      encIn encIntTable :=
  computableInPolyTime_tabulateTable hJ hℓ (by fun_prop)

/-- `shiftVJet` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_shiftVJet {J ℓ : α → ℕ} {A : α → List (List ℤ)}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable) :
    ComputableInPolyTime (fun x => shiftVJet (J x) (ℓ x) (A x))
      encIn encIntTable :=
  computableInPolyTime_tabulateTable hJ hℓ (by fun_prop)

/-- Computing a single truncated 2D convolution coefficient `convEntry` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_convEntry {A B : α → List (List ℤ)} {j u : α → ℕ}
    (hA : ComputableInPolyTime A encIn encIntTable)
    (hB : ComputableInPolyTime B encIn encIntTable)
    (hj : ComputableInPolyTime j encIn encUnary) (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => convEntry (A x) (B x) (j x) (u x)) encIn encIntBin := by
  unfold convEntry
  fun_prop

/-- Truncated 2D convolution `convJet` is computable in polynomial time for unary `(J, ℓ)` and
dense `List (List ℤ)` arrays over `encIntBin`. -/
@[fun_prop]
theorem computableInPolyTime_convJet {J ℓ : α → ℕ} {A B : α → List (List ℤ)}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable)
    (hB : ComputableInPolyTime B encIn encIntTable) :
    ComputableInPolyTime (fun x => convJet (J x) (ℓ x) (A x) (B x))
      encIn encIntTable :=
  computableInPolyTime_tabulateTable hJ hℓ (by fun_prop)

/-- Direct polynomial-time certificate for `zeroJet`. -/
theorem zeroJet_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => zeroJet p.1 p.2)
      (encProd encUnary encUnary) encIntTable := by fun_prop

/-- Direct polynomial-time certificate for `constJet`. -/
theorem constJet_polytime :
    ComputableInPolyTime
      (fun (((J, ℓ), c) : (ℕ × ℕ) × ℤ) => constJet J ℓ c)
      (encProd (encProd encUnary encUnary) encIntBin) encIntTable :=
  show ComputableInPolyTime (fun p : (ℕ × ℕ) × ℤ => constJet p.1.1 p.1.2 p.2) _ _ by fun_prop

/-- Direct polynomial-time certificate for `zJet`. -/
theorem zJet_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => zJet p.1 p.2)
      (encProd encUnary encUnary) encIntTable := by fun_prop

/-- Direct polynomial-time certificate for `vJet`. -/
theorem vJet_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => vJet p.1 p.2)
      (encProd encUnary encUnary) encIntTable := by fun_prop

/-- Direct polynomial-time certificate for `addJet`. -/
theorem addJet_polytime :
    ComputableInPolyTime
      (fun ((((J, ℓ), a), b) : ((ℕ × ℕ) × List (List ℤ)) × List (List ℤ)) => addJet J ℓ a b)
      (encProd encJetWithDims encIntTable) encIntTable :=
  show ComputableInPolyTime
    (fun p : ((ℕ × ℕ) × List (List ℤ)) × List (List ℤ) => addJet p.1.1.1 p.1.1.2 p.1.2 p.2)
    _ _ by fun_prop

/-- Direct polynomial-time certificate for `negJet`. -/
theorem negJet_polytime :
    ComputableInPolyTime
      (fun (((J, ℓ), a) : (ℕ × ℕ) × List (List ℤ)) => negJet J ℓ a)
      encJetWithDims encIntTable :=
  show ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℤ) => negJet p.1.1 p.1.2 p.2)
    _ _ by fun_prop

/-- Direct polynomial-time certificate for `subJet`. -/
theorem subJet_polytime :
    ComputableInPolyTime
      (fun ((((J, ℓ), a), b) : ((ℕ × ℕ) × List (List ℤ)) × List (List ℤ)) => subJet J ℓ a b)
      (encProd encJetWithDims encIntTable) encIntTable :=
  show ComputableInPolyTime
    (fun p : ((ℕ × ℕ) × List (List ℤ)) × List (List ℤ) => subJet p.1.1.1 p.1.1.2 p.1.2 p.2)
    _ _ by fun_prop

/-- Direct polynomial-time certificate for `smulJet`. -/
theorem smulJet_polytime :
    ComputableInPolyTime
      (fun ((((J, ℓ), c), a) : ((ℕ × ℕ) × ℤ) × List (List ℤ)) => smulJet J ℓ c a)
      (encProd (encProd (encProd encUnary encUnary) encIntBin) encIntTable) encIntTable :=
  show ComputableInPolyTime
    (fun p : ((ℕ × ℕ) × ℤ) × List (List ℤ) => smulJet p.1.1.1 p.1.1.2 p.1.2 p.2)
    _ _ by fun_prop

/-- Direct polynomial-time certificate for `shiftZJet`. -/
theorem shiftZJet_polytime :
    ComputableInPolyTime
      (fun (((J, ℓ), a) : (ℕ × ℕ) × List (List ℤ)) => shiftZJet J ℓ a)
      encJetWithDims encIntTable :=
  show ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℤ) => shiftZJet p.1.1 p.1.2 p.2)
    _ _ by fun_prop

/-- Direct polynomial-time certificate for `shiftVJet`. -/
theorem shiftVJet_polytime :
    ComputableInPolyTime
      (fun (((J, ℓ), a) : (ℕ × ℕ) × List (List ℤ)) => shiftVJet J ℓ a)
      encJetWithDims encIntTable :=
  show ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℤ) => shiftVJet p.1.1 p.1.2 p.2)
    _ _ by fun_prop

/-- Direct polynomial-time certificate for `convJet`. -/
theorem convJet_polytime :
    ComputableInPolyTime
      (fun ((((J, ℓ), a), b) : ((ℕ × ℕ) × List (List ℤ)) × List (List ℤ)) => convJet J ℓ a b)
      (encProd encJetWithDims encIntTable) encIntTable :=
  show ComputableInPolyTime
    (fun p : ((ℕ × ℕ) × List (List ℤ)) × List (List ℤ) => convJet p.1.1.1 p.1.1.2 p.1.2 p.2)
    _ _ by fun_prop

end PolyTime

end Cslib
