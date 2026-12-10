/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Crypto.Protocols.MPC.KOS15
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Tests for KOS '15-Style Column-Wise Field-VOLE Consistency Check

Ordinary `module` client checks for `CslibFrontier.Crypto.Protocols.MPC.KOS15`:

1. **`F = ZMod 5` (`m = 2`, `κ = 2`)**: concrete non-vacuity checks in strictly `< 1` soundness
   regimes for `kos15_correct`, `kos15_selectiveFailure_bound` (`≤ 2 ^ (-2) = 1 / 4`),
   `kos15_inconsistent_columns_prob_eq` (`= 1 / 5`),
   `kos15_maliciousReceiver_soundness_honestTCheck` (`≤ 1 / 5`),
   `kos15_maliciousReceiver_soundness` (`≤ 1 / 5 + 1 / 2 = 7 / 10`), and
   `kos15_maliciousSender_private`.
2. **`F = ZMod 7` (`m = 2`, `κ = 3`, `w = 2`, where `2 * w > κ`)**: concrete universal-disagreement
   witness for `kos15_maliciousReceiver_soundness_of_forall_disagree` in the non-majority,
   `2 * w > κ` regime (`2 / 7 + 2 ^ (-2) = 15 / 28 < 1`).
3. **`F = GaloisField 2 3` (`|F| = 2 ^ 3 = 8`)**: concrete check of
   `kos15_maliciousReceiver_soundness_honestTCheck` (`≤ 1 / 8 < 1`).
4. **Negative consistency-check witness & VOLE validity**: proves no `x_check : ZMod 5` passes
   `kos15Check` on inconsistent columns `U_mal` at `Δ = ![true, true]`, `χ = ![1, 0]` with honest
   `kos15CheckTags ![1, 0] T`, and checks `kos15ColumnVOLE_valid` on the same concrete columns.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.KOS15

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### 1. Concrete checks over `ZMod 5` (`m = 2`, `κ = 2`) -/

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let T : Fin 2 → Fin 3 → ZMod 5 := ![ ![1, 2, 3], ![4, 0, 1] ]
    let r : Fin 2 → Bool := ![true, false]
    let x : Fin 2 → ZMod 5 := kos15BitVec r
    let x_pad : ZMod 5 := 2
    let Δ : Fin 2 → Bool := ![true, false]
    let χ : Fin 2 → ZMod 5 := ![3, 4]
    let X : Fin 2 → Bool → ZMod 5 :=
      fun j b => if j = 0 then (if b then 2 else 1) else (if b then 4 else 3)
    let H : Fin 2 → (Fin 2 → ZMod 5) → ZMod 5 := fun _ v => v 0 + v 1
    let Q_honest := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
    let U_mal : Fin 2 → Fin 3 → ZMod 5 := ![T 0 + ![1, 0, 0], T 1 + ![2, 0, 0]]
    let d_mal := kos15ColDiff T U_mal
    let advChi : (Fin 2 → Fin 3 → ZMod 5) → (Fin 2 → ZMod 5) := fun Q => ![Q 0 0, Q 1 1]
    (kos15Check Δ Q_honest χ (kos15LinComb χ (Fin.snoc x x_pad)) (kos15CheckTags χ T) ∧
      kos15ReceiverOutput H r T (kos15Masked H X Δ Q_honest) = ![2, 3]) ∧
    ((PMF.uniformOfFintype (Fin 2 → Bool)).toOuterMeasure
        {Δ' | kos15Check Δ' (kos15SenderMatrix Δ' T U_mal) ![1, 0] 0 ![0, 0]}).toReal ≤
      (2 : ℝ) ^ (-(2 : ℤ)) ∧
    ((PMF.uniformOfFintype (Fin 2 → ZMod 5)).toOuterMeasure
        {χ' | ∃ x_check, 0 ∉ kos15BadCols d_mal χ' x_check ∧
          1 ∉ kos15BadCols d_mal χ' x_check}).toReal = (5 : ℝ)⁻¹ ∧
    (∀ advX : (Fin 2 → ZMod 5) → ZMod 5,
      ((PMF.uniformOfFintype (Fin 2 → ZMod 5)).toOuterMeasure
          {χ' | kos15Check ![true, true] (kos15SenderMatrix ![true, true] T U_mal)
            χ' (advX χ') (kos15CheckTags χ' T)}).toReal ≤ (5 : ℝ)⁻¹) ∧
    (∀ (advX : (Fin 2 → ZMod 5) → ZMod 5) (advT : (Fin 2 → ZMod 5) → Fin 2 → ZMod 5),
      ((PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → ZMod 5))).toOuterMeasure
          {p | kos15Check p.1 (kos15SenderMatrix p.1 T U_mal) p.2 (advX p.2) (advT p.2)}).toReal ≤
        (1 : ℝ) / 5 + (2 : ℝ) ^ (-(1 : ℤ))) ∧
    kos15RealSenderView x Δ advChi = kos15MaliciousSenderSim Δ advChi := by
  intro _ T r x x_pad Δ χ X H Q_honest U_mal d_mal advChi
  have hd0 : d_mal 0 = ![1, 0, 0] := by
    funext k
    fin_cases k <;> simp [d_mal, kos15ColDiff, U_mal, T]
  have hd1 : d_mal 1 = ![2, 0, 0] := by
    funext k
    fin_cases k <;> simp [d_mal, kos15ColDiff, U_mal, T]
  have hne01 : d_mal 0 (0 : Fin 2).castSucc ≠ d_mal 1 (0 : Fin 2).castSucc := by
    rw [hd0, hd1]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, kos15_maliciousSender_private x Δ advChi⟩
  · obtain ⟨hchk, _, hout⟩ := kos15_correct H X r x_pad T Δ χ
    refine ⟨hchk, ?_⟩
    rw [hout]
    funext j
    fin_cases j <;> rfl
  · have hbad : (kos15BadCols d_mal ![1, 0] (0 : ZMod 5)).card = 2 := by
      have hall : kos15BadCols d_mal ![1, 0] (0 : ZMod 5) = Finset.univ := by
        ext i
        fin_cases i
        · simp only [kos15BadCols, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            kos15LinComb, Fin.sum_univ_two]
          decide
        · simp only [kos15BadCols, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            kos15LinComb, Fin.sum_univ_two]
          decide
      rw [hall, Finset.card_univ, Fintype.card_fin]
    simpa [d_mal, hbad] using kos15_selectiveFailure_bound T U_mal ![1, 0] (0 : ZMod 5) ![0, 0]
  · simpa [ZMod.card] using kos15_inconsistent_columns_prob_eq (d := d_mal) hne01
  · intro advX
    simpa [ZMod.card] using kos15_maliciousReceiver_soundness_honestTCheck (T := T) (U := U_mal)
      (Δ := ![true, true]) (i₁ := 0) (i₂ := 1) (j₀ := 0) rfl rfl hne01 advX
  · intro advX advT
    let x_ref : Fin 2 → ZMod 5 := ![1, 0]
    let S : Finset (Fin 2) := {1}
    have hS_ne : ∀ i ∈ S, ∃ j : Fin 2, d_mal i j.castSucc ≠ x_ref j := by
      intro i hi
      simp only [S, Finset.mem_singleton] at hi
      subst hi
      exact ⟨0, by rw [hd1]; decide⟩
    have hS_maj : S.card ≤ (Finset.univ.filter fun i : Fin 2 =>
        ∀ j : Fin 2, d_mal i j.castSucc = x_ref j).card := by
      have h0mem : (0 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 =>
          ∀ j : Fin 2, d_mal i j.castSucc = x_ref j := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        fin_cases j <;> simp [hd0, x_ref]
      simpa [S] using Finset.card_pos.mpr ⟨0, h0mem⟩
    simpa [S, ZMod.card] using kos15_maliciousReceiver_soundness x_ref S hS_ne hS_maj advX advT

/-! ### 2. Universal-disagreement soundness witness over `ZMod 7` (`κ = 3`, `w = 2`, `2 * w > κ`) -/

example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let T : Fin 3 → Fin 3 → ZMod 7 := 0
    let U : Fin 3 → Fin 3 → ZMod 7 := ![ ![1, 0, 0], ![2, 0, 0], ![3, 0, 0] ]
    ∀ (advX : (Fin 2 → ZMod 7) → ZMod 7) (advT : (Fin 2 → ZMod 7) → Fin 3 → ZMod 7),
      ((PMF.uniformOfFintype ((Fin 3 → Bool) × (Fin 2 → ZMod 7))).toOuterMeasure
          {p | kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
        (2 : ℝ) / 7 + (2 : ℝ) ^ (-(2 : ℤ)) := by
  intro _ T U advX advT
  have hdis : ∀ x_ref : Fin 2 → ZMod 7,
      2 ≤ (Finset.univ.filter fun i : Fin 3 =>
        ∃ j : Fin 2, kos15ColDiff T U i j.castSucc ≠ x_ref j).card := by
    intro x_ref
    have hle1 : (Finset.univ.filter fun i : Fin 3 =>
        ∀ j : Fin 2, kos15ColDiff T U i j.castSucc = x_ref j).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi k hk => ?_
      have hi0 := (Finset.mem_filter.mp hi).2 0
      have hk0 := (Finset.mem_filter.mp hk).2 0
      have heq : kos15ColDiff T U i (0 : Fin 2).castSucc =
          kos15ColDiff T U k (0 : Fin 2).castSucc := hi0.trans hk0.symm
      have hcol : ∀ idx : Fin 3,
          kos15ColDiff T U idx (0 : Fin 2).castSucc = (idx.val + 1 : ZMod 7) := by
        intro idx
        fin_cases idx <;> decide
      rw [hcol i, hcol k] at heq
      fin_cases i <;> fin_cases k <;> first | rfl | exact absurd heq (by decide)
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
      (p := fun i : Fin 3 => ∀ j : Fin 2, kos15ColDiff T U i j.castSucc = x_ref j)
    have hneg :
        (Finset.univ.filter fun i : Fin 3 =>
          ¬ ∀ j : Fin 2, kos15ColDiff T U i j.castSucc = x_ref j) =
        (Finset.univ.filter fun i : Fin 3 =>
          ∃ j : Fin 2, kos15ColDiff T U i j.castSucc ≠ x_ref j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
    rw [hneg, Finset.card_univ, Fintype.card_fin] at hsplit
    omega
  simpa [ZMod.card] using
    kos15_maliciousReceiver_soundness_of_forall_disagree (w := 2) hdis advX advT

/-! ### 3. Binary-extension soundness witness over `GaloisField 2 3` (`|F| = 8`) -/

example :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    let T : Fin 2 → Fin 3 → GaloisField 2 3 := 0
    let U : Fin 2 → Fin 3 → GaloisField 2 3 := ![ ![0, 0, 0], ![1, 0, 0] ]
    ∀ advX : (Fin 2 → GaloisField 2 3) → GaloisField 2 3,
      ((PMF.uniformOfFintype (Fin 2 → GaloisField 2 3)).toOuterMeasure
          {χ | kos15Check ![true, true] (kos15SenderMatrix ![true, true] T U)
            χ (advX χ) (kos15CheckTags χ T)}).toReal ≤
        (8 : ℝ)⁻¹ := by
  intro _ _ T U advX
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card]
    simpa using GaloisField.card 2 3 (by decide)
  have hne : kos15ColDiff T U 0 (0 : Fin 2).castSucc ≠
      kos15ColDiff T U 1 (0 : Fin 2).castSucc := by
    simp [kos15ColDiff, T, U]
  simpa [hcard] using
    kos15_maliciousReceiver_soundness_honestTCheck (T := T) (U := U)
      (Δ := ![true, true]) (i₁ := 0) (i₂ := 1) (j₀ := 0) rfl rfl hne advX

/-! ### 4. Negative consistency-check witness & VOLE validity -/

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let T : Fin 2 → Fin 3 → ZMod 5 := ![ ![1, 2, 3], ![4, 0, 1] ]
    let U_mal : Fin 2 → Fin 3 → ZMod 5 := ![T 0 + ![1, 0, 0], T 1 + ![2, 0, 0]]
    (∀ x_check : ZMod 5,
      ¬ kos15Check ![true, true] (kos15SenderMatrix ![true, true] T U_mal)
          ![1, 0] x_check (kos15CheckTags ![1, 0] T)) ∧
    (kos15ColumnVOLE ![true, false] T U_mal 0).Valid := by
  intro _ T U_mal
  refine ⟨fun x_check hchk => ?_, kos15ColumnVOLE_valid ![true, false] T U_mal 0⟩
  have h0 := hchk 0
  have h1 := hchk 1
  simp only [kos15CheckTags, kos15SenderMatrix, kos15LinComb, Fin.sum_univ_two, T, U_mal] at h0 h1
  revert h0 h1
  fin_cases x_check <;> decide

end CslibFrontierTests.Crypto.KOS15
