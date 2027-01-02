/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.SetCover.AgreementGame
public import CslibFrontier.Computability.PCP.Encoded.Constraints
public import CslibFrontier.Computability.PCP.SelectedComposition
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PCP.Approximation.LabelCover.Incidence
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Computability.PCP.Encoded.RegularDegree
import CslibFrontier.Computability.PCP.ParallelRepetition.DinurSteurer.GeneralRepetition
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.FlatMapRange
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularized base projection game and mixed-radix parallel repetition

Intermediate projection-game regularization and mixed-radix parallel-repetition infrastructure for
quasipolynomial-time Set Cover inapproximability (`FeigeQuasiPoly.lean`).

This module builds the strictly `(2, baseRightDeg)`-bi-regular simple projection game
`regularBaseGame` from a `SelectedAlphabet` binary constraint graph and its mixed-radix `k`-fold
parallel repetition `powProjGame`, transporting answer-size-independent soundness decay from
`CslibFrontier.Computability.PCP.ParallelRepetition.DinurSteurer.GeneralRepetition`
([DinurSteurer2014]) without requiring simplicity, together with the fuel-capped multi-tape
polynomial-time companion `powProjGameCapped`. It does not itself prove or register an end-to-end
Set Cover inapproximability theorem; the final quasipolynomial reduction is assembled downstream.

## Main definitions

* `Cslib.PCP.baseExpanderDeg`, `Cslib.PCP.baseRightDeg`, `Cslib.PCP.baseGap`: fixed degree and
  soundness-gap constants for the regularized base projection game.
* `Cslib.PCP.regularBaseGame`: executable transformation from a `SelectedAlphabet` constraint
  graph to a strictly `(2, baseRightDeg)`-bi-regular simple `ProjGameInstance` with constant
  alphabets `(128 * 128, 128)`.
* `Cslib.PCP.powProjGame`: `k`-fold mixed-radix parallel repetition of a `ProjGameInstance`.
* `Cslib.PCP.powProjGameCapped`: unary-fuel-capped variant of `powProjGame` used for certified
  multi-tape polynomial-time construction.

## Main results

* `Cslib.PCP.regularBaseGame_spec`, `Cslib.PCP.regularBaseGame_satisfiable`,
  `Cslib.PCP.regularBaseGame_valueLe`, `Cslib.PCP.computableInPolyTime_regularBaseGame`:
  structural bi-regularity/simplicity, perfect completeness, constant soundness `1 - baseGap`, and
  multi-tape polynomial-time computability of `regularBaseGame`.
* `Cslib.PCP.powProjGame_spec`, `Cslib.PCP.powProjGame_satisfiable`,
  `Cslib.PCP.powProjGame_valueLe`: preservation of well-formedness, simplicity, bi-regularity, and
  satisfiability under `powProjGame`, together with answer-size-independent soundness decay
  `Real.exp (-(ε ^ 2 * k / 3200))` transported from
  `Cslib.PCP.ParallelRepetition.DinurSteurer.PartialProjGame.val_tensorPow_le_one_sub_sq` without
  requiring `ProjGameInstance.IsSimple`.
* `Cslib.PCP.powProjGameCapped_eq`, `Cslib.PCP.computableInPolyTime_powProjGameCapped`: exact
  agreement of `powProjGameCapped` with `powProjGame` above the power size bound and a multi-tape
  polynomial-time computability certificate.

## References

* [Moshkovitz2015] D. Moshkovitz, "The Projection Games Conjecture and the NP-Hardness of
  ln n-Approximating Set-Cover", *Theory of Computing* 11(7), 221–235, 2015 (Section 2 &
  Section 4.1, bi-regular projection-game input layer for agreement boosting).
* [DinurSteurer2014] I. Dinur, D. Steurer, "Analytical Approach to Parallel Repetition",
  *STOC 2014*, 624–633 (arXiv:1305.1979v3, via
  `CslibFrontier.Computability.PCP.ParallelRepetition.DinurSteurer.GeneralRepetition`).
* Reuses in-repo Apache-2.0 `cslib-frontier` modules authored by Samuel Schlesinger, Bolton Bailey
  (`SelectedComposition.lean`), Phillipp Schoppmann (`GeneralRepetition.lean`), Erik Demaine
  (`Automation.lean`, `RegularDegree.lean`, `Size.lean`), Christian Reitwiessner (`Counting.lean`,
  `CslibFrontier/Foundations/Data/Nat/Div.lean`, `Size.lean`, `EncLen.lean`), OpenAI and Karn Seth
  (`Binary.lean`, `OfFn.lean`), and Anton Kovsharov (`Counting.lean`, `Size.lean`).
-/

public section

open scoped Finset BigOperators
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Cslib.PCP

/-! ### Base `(2, baseRightDeg)`-bi-regular projection game from `Encoded.Graph` -/

private abbrev ExpLabel := Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

private local instance instFinEnumZMod257 : FinEnum (ZMod 257) :=
  FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm

/-- Fixed outgoing/incoming degree `1 + 2 * 257 ^ 12` of the arithmetic degree-reduced graph. -/
@[irreducible] def baseExpanderDeg : ℕ := 1 + 2 * 257 ^ 12

/-- Defining equation for `baseExpanderDeg`. -/
theorem baseExpanderDeg_eq : baseExpanderDeg = 1 + 2 * 257 ^ 12 := by rw [baseExpanderDeg]

/-- Fixed right degree `2 * baseExpanderDeg` of `regularBaseGame`. -/
@[irreducible] def baseRightDeg : ℕ := 2 * baseExpanderDeg

/-- Defining equation for `baseRightDeg`. -/
theorem baseRightDeg_eq : baseRightDeg = 2 * baseExpanderDeg := by rw [baseRightDeg]

/-- `baseExpanderDeg` is at least `2`. -/
theorem two_le_baseExpanderDeg : 2 ≤ baseExpanderDeg := by rw [baseExpanderDeg_eq]; norm_num

scoped grind_pattern two_le_baseExpanderDeg => baseExpanderDeg

/-- `baseRightDeg` is at least `4`. -/
theorem four_le_baseRightDeg : 4 ≤ baseRightDeg := by
  rw [baseRightDeg_eq]
  have := two_le_baseExpanderDeg
  omega

scoped grind_pattern four_le_baseRightDeg => baseRightDeg

/-- Constant soundness gap `1 / (8 * baseExpanderDeg * 2 ^ 61)` of `regularBaseGame`. -/
noncomputable def baseGap : ℝ := 1 / (8 * (baseExpanderDeg : ℝ) * 2 ^ 61)

/-- Defining equation for `baseGap`. -/
theorem baseGap_eq : baseGap = 1 / (8 * (baseExpanderDeg : ℝ) * 2 ^ 61) := by rfl

/-- `baseGap` is strictly positive and at most `1 / 2`. -/
theorem baseGap_bounds : 0 < baseGap ∧ baseGap ≤ 1 / 2 := by
  rw [baseGap_eq]
  have h2 := two_le_baseExpanderDeg
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  cast_nlinarith

private def selectedToNat (a : SelectedAlphabet) : ℕ :=
  a.1.toNat + 2 * (a.2 0).toNat + 4 * (a.2 1).toNat + 8 * (a.2 2).toNat +
    16 * (a.2 3).toNat + 32 * (a.2 4).toNat + 64 * (a.2 5).toNat

private def natToSelected (n : ℕ) : SelectedAlphabet :=
  (n.testBit 0, fun i => n.testBit (i.val + 1))

private theorem selectedToNat_lt (a : SelectedAlphabet) : selectedToNat a < 128 := by
  rcases a with ⟨b0, f⟩
  have h : ∀ x0 x1 x2 x3 x4 x5 x6 : Bool,
      x0.toNat + 2 * x1.toNat + 4 * x2.toNat + 8 * x3.toNat +
        16 * x4.toNat + 32 * x5.toNat + 64 * x6.toNat < 128 := by decide
  exact h b0 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)

private theorem natToSelected_selectedToNat (a : SelectedAlphabet) :
    natToSelected (selectedToNat a) = a := by
  rcases a with ⟨b0, f⟩
  have hdec : ∀ (x0 x1 x2 x3 x4 x5 x6 : Bool) (j : Fin 7),
      (x0.toNat + 2 * x1.toNat + 4 * x2.toNat + 8 * x3.toNat +
        16 * x4.toNat + 32 * x5.toNat + 64 * x6.toNat).testBit j.val =
        ![x0, x1, x2, x3, x4, x5, x6] j := by decide
  have h0 := hdec b0 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) 0
  refine Prod.ext (by simpa [natToSelected, selectedToNat] using h0) (funext fun i => ?_)
  have hi := hdec b0 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) i.succ
  fin_cases i <;> simpa [natToSelected, selectedToNat] using hi

private theorem mixedRadix_mod {a b B : ℕ} (hb : b < B) : (a * B + b) % B = b := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private def pairToNat (p : SelectedAlphabet × SelectedAlphabet) : ℕ :=
  selectedToNat p.1 * 128 + selectedToNat p.2

private def natToPair (n : ℕ) : SelectedAlphabet × SelectedAlphabet :=
  (natToSelected (n / 128), natToSelected (n % 128))

private theorem pairToNat_lt (p : SelectedAlphabet × SelectedAlphabet) :
    pairToNat p < 128 * 128 := by
  have := selectedToNat_lt p.1
  have := selectedToNat_lt p.2
  unfold pairToNat
  omega

private theorem natToPair_pairToNat (p : SelectedAlphabet × SelectedAlphabet) :
    natToPair (pairToNat p) = p := by
  unfold natToPair pairToNat
  rw [Nat.mul_add_div_of_lt _ (selectedToNat_lt p.2), mixedRadix_mod (selectedToNat_lt p.2),
    natToSelected_selectedToNat, natToSelected_selectedToNat]

@[irreducible] private def baseLeftAlph : ℕ := 128 * 128

private theorem baseLeftAlph_eq : baseLeftAlph = 128 * 128 := by rw [baseLeftAlph]

private def allSelectedPairs : List (SelectedAlphabet × SelectedAlphabet) :=
  (List.range baseLeftAlph).map natToPair

private theorem mem_allSelectedPairs (p : SelectedAlphabet × SelectedAlphabet) :
    p ∈ allSelectedPairs :=
  List.mem_map.2 ⟨pairToNat p, List.mem_range.2 (baseLeftAlph_eq.symm ▸ pairToNat_lt p),
    natToPair_pairToNat p⟩

private def defaultSel : SelectedAlphabet := (false, fun _ => false)

private def projTable (π : SelectedAlphabet × SelectedAlphabet → SelectedAlphabet) : List ℕ :=
  (List.range baseLeftAlph).map fun σ => selectedToNat (π (natToPair σ))

private theorem projTable_spec (π : SelectedAlphabet × SelectedAlphabet → SelectedAlphabet) :
    (projTable π).length = 128 * 128 ∧ (∀ v ∈ projTable π, v < 128) ∧
      ∀ σ < 128 * 128, (projTable π).getD σ 0 = selectedToNat (π (natToPair σ)) := by
  refine ⟨by rw [projTable, List.length_map, List.length_range, baseLeftAlph_eq],
    fun v hv => let ⟨_, _, hv⟩ := List.mem_map.1 hv; hv ▸ selectedToNat_lt _, fun σ hσ => ?_⟩
  have hσ' : σ < baseLeftAlph := baseLeftAlph_eq ▸ hσ
  rw [projTable, List.getD_eq_getElem _ 0 (by simpa using hσ'), List.getElem_map,
    List.getElem_range]

private theorem countP_flatMap_pair {α β : Type*} (l : List α) (f g : α → β) (p : β → Bool) :
    (l.flatMap fun x => [f x, g x]).countP p =
      l.countP (fun x => p (f x)) + l.countP (fun x => p (g x)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.countP_cons, ih]
    omega

private theorem countP_eq_d_mul_of_regular {C : Type} {g : Encoded.Graph C} {d : ℕ}
    {f : Encoded.Edge C → ℕ} (e : Fin g.edges.length ≃ Fin g.vertices × Fin d)
    (hf : ∀ i, f (g.edges.get i) = (e i).1.val) (P : ℕ → Bool) :
    g.edges.countP (fun x => P (f x)) =
      d * (Finset.univ.filter fun v : Fin g.vertices => P v.val = true).card := by
  rw [List.countP_eq_card_filter_getElem, ← Fintype.card_fin d, ← Finset.card_univ, mul_comm,
    ← Finset.card_product]
  refine Finset.card_nbij e (fun i hi => ?_) (fun _ _ _ _ h => e.injective h)
    (fun p hp => ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Fin.getElem_fin] at hi ⊢
    have h1 := hf i
    simp only [List.get_eq_getElem] at h1
    exact ⟨by rwa [← h1], trivial⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Fin.getElem_fin] at hp ⊢
    have h1 := hf (e.symm p)
    simp only [List.get_eq_getElem, Equiv.apply_symm_apply] at h1
    have hp1 := hp.1
    rwa [h1]

private def toBipartiteCSP (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool) :=
  ⟨2 * g.vertices, g.edges.flatMap fun e =>
    [⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩,
     ⟨2 * e.src, 2 * e.src + 1, fun a b => decide (a = b)⟩]⟩

private theorem toBipartiteCSP_wf_deg
    {g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)} {d : ℕ}
    (hreg : g.IsRegular d) (hRall : ∀ e ∈ g.edges, ∃ a b, e.constraint a b = true) :
    let g₂ := toBipartiteCSP g
    g₂.WellFormed ∧ (∀ e ∈ g₂.edges, e.src ≠ e.dst) ∧
      (∀ b < g₂.vertices,
        g₂.edges.countP (fun e => decide (e.src = b)) +
          g₂.edges.countP (fun e => decide (e.dst = b)) = 2 * d) ∧
      (∀ e ∈ g₂.edges, ∃ a b, e.constraint a b = true) := by
  obtain ⟨src, dst, hsd⟩ := hreg
  have hWFg : ∀ e ∈ g.edges, e.src < g.vertices ∧ e.dst < g.vertices := fun e he => by
    obtain ⟨i, rfl⟩ := List.get_of_mem he
    exact ⟨(hsd i).1 ▸ (src i).1.isLt, (hsd i).2 ▸ (dst i).1.isLt⟩
  refine ⟨fun e he => ?_, fun e he => ?_, fun b hb => ?_, fun e he => ?_⟩
  · obtain ⟨e₀, he₀, he⟩ := List.mem_flatMap.1 he
    have := hWFg e₀ he₀
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      exact ⟨by dsimp only [toBipartiteCSP]; omega, by dsimp only [toBipartiteCSP]; omega⟩
  · obtain ⟨_, _, he⟩ := List.mem_flatMap.1 he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (dsimp only; omega)
  · dsimp only [toBipartiteCSP] at hb ⊢
    rw [countP_flatMap_pair, countP_flatMap_pair]
    simp only
    have hv : b / 2 < g.vertices := by omega
    have hcard : (Finset.univ.filter fun u : Fin g.vertices =>
        decide (u.val = b / 2) = true).card = 1 := by
      have hset : (Finset.univ.filter fun u : Fin g.vertices => decide (u.val = b / 2) = true) =
          {⟨b / 2, hv⟩} := by ext u; simp [Fin.ext_iff]
      rw [hset, Finset.card_singleton]
    have hcnt (c : Encoded.Edge (SelectedAlphabet → SelectedAlphabet → Bool) → ℕ)
        (eqv : Fin g.edges.length ≃ Fin g.vertices × Fin d)
        (hc : ∀ i, c (g.edges.get i) = (eqv i).1)
        (f : Encoded.Edge (SelectedAlphabet → SelectedAlphabet → Bool) → ℕ)
        (hf : ∀ e, f e = b ↔ c e = b / 2) :
        g.edges.countP (fun e => decide (f e = b)) = d := by
      rw [List.countP_congr (q := fun e => decide (c e = b / 2)) fun e _ => by
          simp only [decide_eq_true_eq, hf e],
        countP_eq_d_mul_of_regular eqv hc (fun x => decide (x = b / 2)), hcard, mul_one]
    have hzero (f : Encoded.Edge (SelectedAlphabet → SelectedAlphabet → Bool) → ℕ)
        (hf : ∀ e, f e ≠ b) : g.edges.countP (fun e => decide (f e = b)) = 0 :=
      List.countP_eq_zero.2 fun e _ => by simp [hf e]
    rcases Nat.mod_two_eq_zero_or_one b with hev | hodd
    · rw [hcnt _ src (fun i => (hsd i).1) (fun e => 2 * e.src) (fun _ => by omega),
        hzero (fun e => 2 * e.dst + 1) (fun _ => by omega),
        hzero (fun e => 2 * e.src + 1) (fun _ => by omega)]
      omega
    · rw [hzero (fun e => 2 * e.src) (fun _ => by omega),
        hcnt _ src (fun i => (hsd i).1) (fun e => 2 * e.src + 1) (fun _ => by omega),
        hcnt _ dst (fun i => (hsd i).2) (fun e => 2 * e.dst + 1) (fun _ => by omega)]
      omega
  · obtain ⟨e₀, he₀, he⟩ := List.mem_flatMap.1 he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hRall e₀ he₀
    · exact ⟨defaultSel, defaultSel, decide_eq_true rfl⟩

private theorem toBipartiteCSP_sat
    {g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)}
    (hsat : (g.toGraph id).Satisfiable) : ((toBipartiteCSP g).toGraph id).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hsat
  refine ⟨fun v => σ (v / 2), fun i => ?_⟩
  obtain ⟨e₀, he₀, he⟩ := List.mem_flatMap.1 (List.getElem_mem i.isLt)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he₀
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  change ((toBipartiteCSP g).edges[i.val]).constraint
      (σ (((toBipartiteCSP g).edges[i.val]).src / 2))
      (σ (((toBipartiteCSP g).edges[i.val]).dst / 2)) = true
  rcases he with h | h <;> (rw [h]; dsimp only; rw [Nat.mul_div_cancel_left _ (by decide)])
  · rw [show (2 * (g.edges[j]'hj).dst + 1) / 2 = (g.edges[j]'hj).dst by omega]
    exact hσ ⟨j, hj⟩
  · rw [show (2 * (g.edges[j]'hj).src + 1) / 2 = (g.edges[j]'hj).src by omega]
    exact decide_eq_true rfl

private theorem toBipartiteCSP_unsatVal
    {g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)} {d : ℕ}
    (hreg : g.IsRegular d) :
    (g.toGraph id).unsatVal / 2 ≤ ((toBipartiteCSP g).toGraph id).unsatVal := by
  obtain ⟨src, dst, hsd⟩ := hreg
  refine (ConstraintGraph.le_unsatVal_iff _).2 fun τ => ?_
  have hdis : g.edges.countP (fun e => !decide (τ (2 * e.src) = τ (2 * e.src + 1))) =
      g.edges.countP (fun e => decide (τ (2 * e.dst) ≠ τ (2 * e.dst + 1))) := by
    rw [List.countP_congr (q := fun e => decide (τ (2 * e.src) ≠ τ (2 * e.src + 1)))
        fun _ _ => by simp]
    exact (countP_eq_d_mul_of_regular src (fun i => (hsd i).1)
      (fun v => decide (τ (2 * v) ≠ τ (2 * v + 1)))).trans
      (countP_eq_d_mul_of_regular dst (fun i => (hsd i).2)
        (fun v => decide (τ (2 * v) ≠ τ (2 * v + 1)))).symm
  have hcnt : g.edges.countP (fun e => !e.constraint (τ (2 * e.src)) (τ (2 * e.dst))) ≤
      (toBipartiteCSP g).edges.countP (fun e => !e.constraint (τ e.src) (τ e.dst)) := by
    dsimp only [toBipartiteCSP]
    rw [countP_flatMap_pair]
    simp only
    rw [hdis]
    induction g.edges with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons]
      by_cases h : τ (2 * x.dst) = τ (2 * x.dst + 1)
      · rw [h]
        split_ifs <;> omega
      · simp only [decide_eq_true h, ↓reduceIte]
        split_ifs <;> omega
  have hv := (g.toGraph id).unsatVal_le (fun v => τ (2 * v))
  rw [Encoded.Graph.unsatFrac_toGraph] at hv ⊢
  rw [show (toBipartiteCSP g).edges.length = 2 * g.edges.length from by
      dsimp only [toBipartiteCSP]
      rw [List.length_flatMap_of_forall_length_eq (k := 2) fun _ _ => rfl, Nat.mul_comm],
    Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right
    (hv.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 hcnt) (Nat.cast_nonneg _)))
    (by positivity)

private def graphToProjGame (nL nR : ℕ)
    (h : Encoded.Graph (SelectedAlphabet × SelectedAlphabet → SelectedAlphabet)) :
    ProjGameInstance :=
  ⟨nL, nR, 128 * 128, 128, h.edges.map fun e => ⟨e.src, e.dst, projTable e.constraint⟩⟩

private def incidenceProjGame (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    ProjGameInstance :=
  graphToProjGame g.edges.length g.vertices
    (Encoded.LabelCoverIncidence.incidence allSelectedPairs (defaultSel, defaultSel) g)

private theorem incidenceProjGame_spec
    {g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)} {dR : ℕ}
    (hWF : g.WellFormed) (hloop : ∀ e ∈ g.edges, e.src ≠ e.dst)
    (hdeg : ∀ b < g.vertices,
      g.edges.countP (fun e => decide (e.src = b)) +
        g.edges.countP (fun e => decide (e.dst = b)) = dR) :
    let G := incidenceProjGame g
    G.WellFormed ∧ G.IsSimple ∧ G.IsBiRegular 2 dR ∧
      ∀ e ∈ G.edges, e.proj.length = 128 * 128 ∧ ∀ v ∈ e.proj, v < 128 := by
  refine ⟨⟨by dsimp only [incidenceProjGame, graphToProjGame]; omega,
    by dsimp only [incidenceProjGame, graphToProjGame]; omega, fun e he => ?_⟩, ?_,
    ⟨fun a ha => ?_, fun b hb => ?_⟩, fun e he => ?_⟩
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    obtain ⟨⟨d, idx⟩, hdi, he₀⟩ := List.mem_flatMap.1 he₀
    obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hdi)
    have hbd := hWF d (hget ▸ List.getElem_mem hidx)
    simp only [Encoded.LabelCoverIncidence.block, List.mem_cons, List.not_mem_nil, or_false] at he₀
    rcases he₀ with rfl | rfl <;>
      exact ⟨hidx, by first | exact hbd.1 | exact hbd.2,
        fun σ hσ => by rw [(projTable_spec _).2.2 σ hσ]; exact selectedToNat_lt _⟩
  · have hnp := Encoded.LabelCoverIncidence.noParallelEdges_incidence allSelectedPairs
      (defaultSel, defaultSel) hloop
    rw [Encoded.Graph.NoParallelEdges] at hnp
    simpa only [incidenceProjGame, graphToProjGame, ProjGameInstance.IsSimple, List.map_map,
      Function.comp_def] using hnp
  · rw [ProjGameInstance.degL_eq, ProjGameInstance.leftEdges_eq, ← List.countP_eq_length_filter]
    dsimp only [incidenceProjGame, graphToProjGame, Encoded.LabelCoverIncidence.incidence,
      Encoded.LabelCoverIncidence.block] at ha ⊢
    rw [List.countP_map, countP_flatMap_pair]
    have h1 : g.edges.zipIdx.countP (fun p => decide (p.2 = a)) = 1 := by
      have hm := congrArg (List.countP fun i => decide (i = a)) (List.zipIdx_map_snd 0 g.edges)
      rw [List.countP_map, ← List.range_eq_range'] at hm
      exact hm.trans (List.countP_eq_one_of_unique List.nodup_range (List.mem_range.2 ha)
        (decide_eq_true rfl) fun _ _ hx => of_decide_eq_true hx)
    change g.edges.zipIdx.countP (fun p => decide (p.2 = a)) +
        g.edges.zipIdx.countP (fun p => decide (p.2 = a)) = 2
    rw [h1]
  · rw [ProjGameInstance.degR_eq, ProjGameInstance.incEdges_eq, ← List.countP_eq_length_filter]
    dsimp only [incidenceProjGame, graphToProjGame, Encoded.LabelCoverIncidence.incidence,
      Encoded.LabelCoverIncidence.block] at hb ⊢
    rw [List.countP_map, countP_flatMap_pair]
    have hfst (P : Encoded.Edge (SelectedAlphabet → SelectedAlphabet → Bool) → Bool) :
        g.edges.zipIdx.countP (fun p => P p.1) = g.edges.countP P := by
      simpa only [List.countP_map, Function.comp_def] using
        congrArg (List.countP P) (List.zipIdx_map_fst 0 g.edges)
    change g.edges.zipIdx.countP (fun p => decide (p.1.src = b)) +
        g.edges.zipIdx.countP (fun p => decide (p.1.dst = b)) = dR
    rw [hfst (fun e => decide (e.src = b)), hfst (fun e => decide (e.dst = b))]
    exact hdeg b hb
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    exact ⟨(projTable_spec _).1, (projTable_spec _).2.1⟩

private theorem incidenceProjGame_satisfiable
    {g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)}
    (hsat : (g.toGraph id).Satisfiable) : (incidenceProjGame g).Satisfiable := by
  obtain ⟨ℓ, r, hlr⟩ := (Cslib.Complexity.satisfiable_toGraph_projectionEval_iff _).1
    (Encoded.LabelCoverIncidence.satisfiable_incidence allSelectedPairs
      (defaultSel, defaultSel) hsat)
  refine ⟨fun a => pairToNat (ℓ a), fun b => selectedToNat (r b), fun _ _ => pairToNat_lt _,
    fun _ _ => selectedToNat_lt _, fun e he => ?_⟩
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
  dsimp only
  rw [(projTable_spec _).2.2 _ (pairToNat_lt _), natToPair_pairToNat, hlr e₀ he₀]

private theorem incidenceProjGame_valueLe
    {g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)}
    (hR : ∀ d ∈ g.edges, ∃ a b, d.constraint a b = true) :
    (incidenceProjGame g).ValueLe (1 - (g.toGraph id).unsatVal / 2) := by
  set h := Encoded.LabelCoverIncidence.incidence allSelectedPairs (defaultSel, defaultSel) g
  intro φA φB hA _
  have hcard := Cslib.Complexity.card_filter_satisfies_le_mul_one_sub_unsatVal h
    (fun a => natToPair (φA a)) (fun b => natToSelected (φB b))
  have hhalf := Encoded.LabelCoverIncidence.half_unsatVal_le_incidence allSelectedPairs
    (defaultSel, defaultSel) g fun d hd =>
      let ⟨a, b, hab⟩ := hR d hd; List.any_eq_true.2 ⟨(a, b), mem_allSelectedPairs _, hab⟩
  have hcnt : (incidenceProjGame g).edges.countP
      (fun e => decide (e.proj.getD (φA e.left) 0 = φB e.right)) ≤
      (Finset.univ.filter fun i : Fin h.edges.length =>
        (h.edges.get i).constraint (natToPair (φA (h.edges.get i).src)) =
          natToSelected (φB (h.edges.get i).dst)).card := by
    rw [incidenceProjGame, graphToProjGame, List.countP_map, List.countP_eq_card_filter_getElem]
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_def,
      decide_eq_true_eq, List.get_eq_getElem, Fin.getElem_fin] at hi ⊢
    obtain ⟨⟨_, idx⟩, hdi, hm⟩ := List.mem_flatMap.1 (List.getElem_mem i.isLt)
    have hidx := (List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hdi)).1
    simp only [Encoded.LabelCoverIncidence.block, List.mem_cons, List.not_mem_nil, or_false] at hm
    have hsrc : h.edges[i.val].src < g.edges.length := by
      rcases hm with hEq | hEq <;> simpa only [h, hEq] using hidx
    rw [(projTable_spec _).2.2 _ (hA _ hsrc)] at hi
    rw [← natToSelected_selectedToNat (h.edges[i.val].constraint _), hi]
  rw [show (incidenceProjGame g).edges.length = h.edges.length from List.length_map _]
  exact ((Nat.cast_le.2 hcnt).trans hcard).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

private def regGraph (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool) :=
  (g.degreeReduce (fun _ _ => true) Cslib.RotationMap.arithmeticExpanderRotate
    (FinEnum.toList ExpLabel)).mapConstraints (Encoded.Graph.degreeReduceEval id)

private def satGraph : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool) :=
  ⟨1, [⟨0, 0, fun _ _ => true⟩]⟩

private def unsatGraph : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool) :=
  ⟨2, [⟨0, 1, fun a _ => a.1⟩, ⟨0, 1, fun a _ => !a.1⟩]⟩

private def sanitizeGraph (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool) :=
  if g.edges.isEmpty then satGraph
  else if g.edges.any (fun d => !(allSelectedPairs.any fun p => d.constraint p.1 p.2)) then
    unsatGraph
  else g

/-- Strictly `(2, baseRightDeg)`-bi-regular simple projection game built from a `SelectedAlphabet`
constraint graph via sanitization, constant-degree expander degree reduction, bipartite
double-cover CSP duplication, and incidence projections. -/
def regularBaseGame (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    ProjGameInstance :=
  incidenceProjGame (toBipartiteCSP (regGraph (sanitizeGraph g)))

private theorem sanitizeGraph_spec
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    1 ≤ (sanitizeGraph g).edges.length ∧
      (∀ e ∈ (sanitizeGraph g).edges, ∃ a b, e.constraint a b = true) ∧
      ((g.toGraph id).Satisfiable → ((sanitizeGraph g).toGraph id).Satisfiable) ∧
      (1 / (2 : ℝ) ^ 61 ≤ (g.toGraph id).unsatVal →
        1 / (2 : ℝ) ^ 61 ≤ ((sanitizeGraph g).toGraph id).unsatVal) := by
  by_cases h1 : g.edges.isEmpty = true
  · rw [show sanitizeGraph g = satGraph by simp [sanitizeGraph, h1]]
    refine ⟨by decide, fun e he => by
        obtain rfl := List.mem_singleton.1 he
        exact ⟨defaultSel, defaultSel, rfl⟩,
      fun _ => ⟨fun _ => defaultSel, fun i => by fin_cases i; rfl⟩, fun hu => ?_⟩
    exfalso
    have hnil : g.edges = [] := List.isEmpty_iff.1 h1
    have : IsEmpty (Fin g.edges.length) := ⟨fun i => by simpa [hnil] using i.isLt⟩
    have h0 : (g.toGraph id).unsatVal = 0 := ConstraintGraph.unsatVal_of_isEmpty _
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ 61 by positivity]
  · by_cases h2 : g.edges.any
        (fun d => !(allSelectedPairs.any fun p => d.constraint p.1 p.2)) = true
    · rw [show sanitizeGraph g = unsatGraph by simp [sanitizeGraph, h1, h2]]
      refine ⟨by decide, fun e he => ?_, fun ⟨σ, hσ⟩ => ?_, fun _ => ?_⟩
      · simp only [unsatGraph, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨(true, fun _ => false), defaultSel, rfl⟩
        · exact ⟨defaultSel, defaultSel, rfl⟩
      · exfalso
        obtain ⟨d, hd, hbad⟩ := List.any_eq_true.1 h2
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
        have hgood : allSelectedPairs.any (fun p => (g.edges[i]'hi).constraint p.1 p.2) = true :=
          List.any_eq_true.2 ⟨(σ _, σ _), mem_allSelectedPairs _, hσ ⟨i, hi⟩⟩
        simp [hgood] at hbad
      · refine le_trans (by norm_num : (1 / (2 : ℝ) ^ 61) ≤ 1 / 2)
          ((ConstraintGraph.le_unsatVal_iff _).2 fun σ => ?_)
        rw [Encoded.Graph.unsatFrac_toGraph]
        dsimp only [unsatGraph]
        cases h : (σ 0).1 <;> norm_num [h]
    · rw [show sanitizeGraph g = g by simp [sanitizeGraph, h1, h2]]
      refine ⟨List.length_pos_iff_ne_nil.2 (by simpa using h1), fun e he => ?_, id, id⟩
      have hall := List.any_eq_false.1 (Bool.eq_false_iff.2 h2) e he
      have hany : allSelectedPairs.any (fun p => e.constraint p.1 p.2) = true := by
        cases h : allSelectedPairs.any (fun p => e.constraint p.1 p.2) <;> simp_all
      obtain ⟨p, -, hp⟩ := List.any_eq_true.1 hany
      exact ⟨p.1, p.2, hp⟩

private theorem regGraph_isRegular_and_satPairs
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    (regGraph (sanitizeGraph g)).IsRegular baseExpanderDeg ∧
      1 ≤ (sanitizeGraph g).edges.length ∧
      ∀ d ∈ (regGraph (sanitizeGraph g)).edges, ∃ a b, d.constraint a b = true := by
  obtain ⟨h1, hR, -, -⟩ := sanitizeGraph_spec g
  have hcard : Fintype.card ExpLabel = 2 * 257 ^ 12 :=
    Cslib.RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  refine ⟨by rw [baseExpanderDeg_eq, ← hcard]; exact ((sanitizeGraph g).isRegular_degreeReduce
      (D := ExpLabel) _ Cslib.RotationMap.arithmeticExpander
      Cslib.RotationMap.arithmeticExpanderRotate Cslib.RotationMap.arithmeticExpanderRotate_eq
      (FinEnum.toList ExpLabel) FinEnum.nodup_toList FinEnum.mem_toList).mapConstraints _,
    h1, fun d hd => ?_⟩
  rw [regGraph, Encoded.Graph.mapConstraints] at hd
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 hd
  obtain ⟨⟨⟨i, side⟩, tag⟩, hdart, rfl⟩ := List.mem_map.1 he₀
  cases tag with
  | none =>
    have hi : i < (sanitizeGraph g).edges.length :=
      (((sanitizeGraph g).mem_degreeReduceDarts_iff _ _).1 hdart).1
    obtain ⟨a, b, hab⟩ := hR ((sanitizeGraph g).edges[i]'hi) (List.getElem_mem hi)
    have hedge : (sanitizeGraph g).edgeAt (fun _ _ => true) i = (sanitizeGraph g).edges[i]'hi := by
      simp [Encoded.Graph.edgeAt, List.getElem?_eq_getElem hi]
    cases side
    · exact ⟨a, b, by simp [Encoded.Graph.degreeReduceEdge, Encoded.Graph.degreeReduceEval,
        hedge, hab]⟩
    · exact ⟨b, a, by simp [Encoded.Graph.degreeReduceEdge, Encoded.Graph.degreeReduceEval,
        hedge, hab]⟩
  | some _ =>
    exact ⟨defaultSel, defaultSel, by simp [Encoded.Graph.degreeReduceEdge,
      Encoded.Graph.degreeReduceEval]⟩

/-- Structural specification of `regularBaseGame g`. -/
theorem regularBaseGame_spec (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    let G := regularBaseGame g
    G.WellFormed ∧ G.IsSimple ∧ G.IsBiRegular 2 baseRightDeg ∧ 2 ≤ G.numRight ∧
      G.numLeft = baseExpanderDeg * G.numRight ∧
      G.leftAlphabet = 128 * 128 ∧ G.rightAlphabet = 128 ∧
      ∀ e ∈ G.edges, e.proj.length = 128 * 128 ∧ ∀ v ∈ e.proj, v < 128 := by
  obtain ⟨hreg, h1, hRall⟩ := regGraph_isRegular_and_satPairs g
  obtain ⟨hWF₂, hloop₂, hdeg₂, -⟩ := toBipartiteCSP_wf_deg hreg hRall
  obtain ⟨hWF, hS, hBi, ht⟩ := incidenceProjGame_spec hWF₂ hloop₂ hdeg₂
  rw [← baseRightDeg_eq] at hBi
  have hcard := ((regularBaseGame g).biRegular_card_edges hWF hBi).1.trans
    ((regularBaseGame g).biRegular_card_edges hWF hBi).2
  rw [baseRightDeg_eq] at hcard
  exact ⟨hWF, hS, hBi,
    by change 2 ≤ 2 * (2 * (sanitizeGraph g).edges.length)
       omega,
    by linarith, rfl, rfl, ht⟩

/-- Left alphabet of `regularBaseGame g` is `128 * 128`. -/
@[simp, scoped grind =]
theorem regularBaseGame_leftAlphabet
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    (regularBaseGame g).leftAlphabet = 128 * 128 :=
  (regularBaseGame_spec g).2.2.2.2.2.1

/-- Right alphabet of `regularBaseGame g` is `128`. -/
@[simp, scoped grind =]
theorem regularBaseGame_rightAlphabet
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    (regularBaseGame g).rightAlphabet = 128 :=
  (regularBaseGame_spec g).2.2.2.2.2.2.1

/-- Completeness of `regularBaseGame`. -/
theorem regularBaseGame_satisfiable
    {g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)}
    (hsat : (g.toGraph id).Satisfiable) : (regularBaseGame g).Satisfiable := by
  refine incidenceProjGame_satisfiable (toBipartiteCSP_sat ?_)
  rw [regGraph, Encoded.Graph.satisfiable_mapConstraints_iff]
  exact ((sanitizeGraph g).satisfiable_degreeReduce_iff id _ Cslib.RotationMap.arithmeticExpander
    Cslib.RotationMap.arithmeticExpanderRotate Cslib.RotationMap.arithmeticExpanderRotate_eq
    (FinEnum.toList ExpLabel) FinEnum.nodup_toList FinEnum.mem_toList).2
    (((sanitizeGraph g).toGraph id).satisfiable_degreeReduce _ ((sanitizeGraph_spec g).2.2.1 hsat))

/-- Soundness of `regularBaseGame`. -/
theorem regularBaseGame_valueLe
    {g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)}
    (hunsat : 1 / (2 : ℝ) ^ 61 ≤ (g.toGraph id).unsatVal) :
    (regularBaseGame g).ValueLe (1 - baseGap) := by
  have hunsat_san := (sanitizeGraph_spec g).2.2.2 hunsat
  obtain ⟨hreg, -, hRall⟩ := regGraph_isRegular_and_satPairs g
  have hR₂ := (toBipartiteCSP_wf_deg hreg hRall).2.2.2
  have hgap₂ := toBipartiteCSP_unsatVal hreg
  have hgap₁ : 1 / (2 * (baseExpanderDeg : ℝ) * 2 ^ 61) ≤
      ((regGraph (sanitizeGraph g)).toGraph id).unsatVal := by
    rw [regGraph, Encoded.Graph.unsatVal_mapConstraints]
    have hdeg := (sanitizeGraph g).le_unsatVal_degreeReduce id (fun _ _ => true)
      Cslib.RotationMap.arithmeticExpander Cslib.RotationMap.arithmeticExpanderRotate
      Cslib.RotationMap.arithmeticExpanderRotate_eq (FinEnum.toList ExpLabel)
      FinEnum.nodup_toList FinEnum.mem_toList _
      Cslib.RotationMap.spectralExpansion_arithmeticExpander_le
    rw [Cslib.RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm] at hdeg
    rw [baseExpanderDeg_eq]
    norm_num at hdeg ⊢
    linarith
  intro φA φB hA hB
  refine (incidenceProjGame_valueLe hR₂ φA φB hA hB).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [baseGap_eq]
  have hdeg_pos : (0 : ℝ) < baseExpanderDeg := lt_of_lt_of_le (by norm_num)
    (Nat.cast_le.2 two_le_baseExpanderDeg)
  have hq : 1 / (8 * (baseExpanderDeg : ℝ) * 2 ^ 61) =
      1 / (2 * (baseExpanderDeg : ℝ) * 2 ^ 61) / 4 := by field_simp; ring
  linarith

/-- Polynomial-time computability of `regularBaseGame`. -/
@[fun_prop]
theorem computableInPolyTime_regularBaseGame :
    ComputableInPolyTime regularBaseGame
      (Encoded.Graph.encoding Encoded.encConstraintTable) encProjGame := by
  let encC := Encoded.encConstraintTable (α := SelectedAlphabet)
  let encG := Encoded.Graph.encoding encC
  let encSel : SelectedAlphabet ↪ List Bool := encProd encBool (encPi encBool)
  have hsan : ComputableInPolyTime sanitizeGraph encG encG := by
    have _ : ComputableInPolyTime (fun R : SelectedAlphabet → SelectedAlphabet → Bool =>
        !(allSelectedPairs.any fun p => R p.1 p.2)) encC encBool := .of_finite _
    polytime [sanitizeGraph]
  have hreg : ComputableInPolyTime regGraph encG encG :=
    (Encoded.Graph.isPolyTime_tabulateConstraints
      (Encoded.Graph.isPolyTime_degreeReduceEval
        (Encoded.Graph.isPolyTime_constraintTableEval encSel))).comp
      (Encoded.Graph.isPolyTime_degreeReduce _ (FinEnum.toList ExpLabel)
        Cslib.RotationMap.arithmeticExpanderRotate
        (Cslib.RotationMap.polytime_arithmeticExpanderRotate (encFinEnum ExpLabel)))
  have hbip : ComputableInPolyTime toBipartiteCSP encG encG := by
    have _ : ComputableInPolyTime
        (fun _ : Encoded.Edge (SelectedAlphabet → SelectedAlphabet → Bool) =>
          fun a b : SelectedAlphabet => decide (a = b))
        (Encoded.Edge.encoding encC) encC := .const _
    polytime [toBipartiteCSP]
  have hinc : ComputableInPolyTime incidenceProjGame encG encProjGame := by
    have hp1 : ComputableInPolyTime (fun R : SelectedAlphabet → SelectedAlphabet → Bool =>
        projTable fun q => (Encoded.LabelCoverIncidence.repair allSelectedPairs
          (defaultSel, defaultSel) R q).1) encC (encList encNat) := .of_finite _
    have hp2 : ComputableInPolyTime (fun R : SelectedAlphabet → SelectedAlphabet → Bool =>
        projTable fun q => (Encoded.LabelCoverIncidence.repair allSelectedPairs
          (defaultSel, defaultSel) R q).2) encC (encList encNat) := .of_finite _
    have hc := Encoded.Edge.encoding_constraint_polyTime encC
      (fst (Encoded.Edge.encoding encC) encUnary)
    have _ : ComputableInPolyTime
        (fun p : Encoded.Edge (SelectedAlphabet → SelectedAlphabet → Bool) × ℕ =>
          (Encoded.LabelCoverIncidence.block allSelectedPairs (defaultSel, defaultSel) p.1 p.2).map
            fun e => ⟨e.src, e.dst, projTable e.constraint⟩)
        (encProd (Encoded.Edge.encoding encC) encUnary) (encList encProjEdge) := by
      have _ := hp1.comp hc
      have _ := hp2.comp hc
      polytime [Encoded.LabelCoverIncidence.block]
    rw [show incidenceProjGame = fun g => ⟨g.edges.length, g.vertices, 128 * 128, 128,
        g.edges.zipIdx.flatMap fun p =>
          (Encoded.LabelCoverIncidence.block allSelectedPairs (defaultSel, defaultSel) p.1 p.2).map
            fun e => ⟨e.src, e.dst, projTable e.constraint⟩⟩ from funext fun g => by
      simp [incidenceProjGame, graphToProjGame, Encoded.LabelCoverIncidence.incidence,
        List.map_flatMap]]
    polytime
  exact hinc.comp (hbip.comp (hreg.comp hsan))

/-! ### Mixed-radix parallel repetition of `ProjGameInstance` -/

private def unitProjGame : ProjGameInstance := ⟨1, 1, 1, 1, [⟨0, 0, [0]⟩]⟩

private def prodEdge (e₁ e₂ : ProjEdge) (G₁ G₂ : ProjGameInstance) : ProjEdge :=
  ⟨e₁.left * G₂.numLeft + e₂.left, e₁.right * G₂.numRight + e₂.right,
   (List.range G₁.leftAlphabet).flatMap fun σ₁ =>
     let base := e₁.proj.getD σ₁ 0 * G₂.rightAlphabet
     (List.range G₂.leftAlphabet).map fun σ₂ => base + e₂.proj.getD σ₂ 0⟩

private def prodProjGame (G₁ G₂ : ProjGameInstance) : ProjGameInstance :=
  ⟨G₁.numLeft * G₂.numLeft, G₁.numRight * G₂.numRight,
   G₁.leftAlphabet * G₂.leftAlphabet, G₁.rightAlphabet * G₂.rightAlphabet,
   G₁.edges.flatMap fun e₁ => G₂.edges.map fun e₂ => prodEdge e₁ e₂ G₁ G₂⟩

/-- `k`-fold mixed-radix parallel repetition of a projection game `G`. -/
def powProjGame (G : ProjGameInstance) : ℕ → ProjGameInstance
  | 0 => unitProjGame
  | k + 1 => prodProjGame (powProjGame G k) G

/-- Left-vertex count of `powProjGame G k`. -/
@[simp, scoped grind =]
theorem powProjGame_numLeft (G : ProjGameInstance) (k : ℕ) :
    (powProjGame G k).numLeft = G.numLeft ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [powProjGame, prodProjGame, pow_succ] using congrArg (· * G.numLeft) ih

/-- Right-vertex count of `powProjGame G k`. -/
@[simp, scoped grind =]
theorem powProjGame_numRight (G : ProjGameInstance) (k : ℕ) :
    (powProjGame G k).numRight = G.numRight ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [powProjGame, prodProjGame, pow_succ] using congrArg (· * G.numRight) ih

/-- Left alphabet size of `powProjGame G k`. -/
@[simp, scoped grind =]
theorem powProjGame_leftAlphabet (G : ProjGameInstance) (k : ℕ) :
    (powProjGame G k).leftAlphabet = G.leftAlphabet ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa [powProjGame, prodProjGame, pow_succ] using congrArg (· * G.leftAlphabet) ih

/-- Right alphabet size of `powProjGame G k`. -/
@[simp, scoped grind =]
theorem powProjGame_rightAlphabet (G : ProjGameInstance) (k : ℕ) :
    (powProjGame G k).rightAlphabet = G.rightAlphabet ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa [powProjGame, prodProjGame, pow_succ] using congrArg (· * G.rightAlphabet) ih

/-- Edge count of `powProjGame G k`. -/
@[simp, scoped grind =]
theorem powProjGame_edges_length (G : ProjGameInstance) (k : ℕ) :
    (powProjGame G k).edges.length = G.edges.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (List.flatMap (fun e₁ => G.edges.map fun e₂ => prodEdge e₁ e₂ (powProjGame G k) G)
      (powProjGame G k).edges).length = G.edges.length ^ (k + 1)
    rw [List.length_flatMap_of_forall_length_eq (k := G.edges.length) fun _ _ => List.length_map _,
      ih, pow_succ]

private theorem prodProjGame_countP_coord {G₁ G₂ : ProjGameInstance}
    (coord : ProjEdge → ℕ) (N₂ : ℕ) (hc : ∀ e₁ e₂, coord (prodEdge e₁ e₂ G₁ G₂) =
      coord e₁ * N₂ + coord e₂) (hbound : ∀ e₂ ∈ G₂.edges, coord e₂ < N₂)
    {c : ℕ} (hN₂ : 0 < N₂) :
    (prodProjGame G₁ G₂).edges.countP (fun e => decide (coord e = c)) =
      G₁.edges.countP (fun e => decide (coord e = c / N₂)) *
        G₂.edges.countP (fun e => decide (coord e = c % N₂)) := by
  have hiff (e₁ e₂ : ProjEdge) (he₂ : e₂ ∈ G₂.edges) :
      decide (coord (prodEdge e₁ e₂ G₁ G₂) = c) =
        (decide (coord e₁ = c / N₂) && decide (coord e₂ = c % N₂)) := by
    have hceq : c = c / N₂ * N₂ + c % N₂ := by have := Nat.div_add_mod c N₂; linarith
    apply Bool.eq_iff_iff.2
    rw [hc]
    conv_lhs => rw [hceq]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.mul_add_inj_right (hbound e₂ he₂) (Nat.mod_lt c hN₂),
      fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  dsimp only [prodProjGame]
  induction G₁.edges with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_map, Function.comp_def,
      List.countP_cons, ih]
    rw [List.countP_congr fun e₂ he₂ => by rw [hiff x e₂ he₂]]
    cases decide (coord x = c / N₂) <;> simp [Nat.add_mul, add_comm]

private theorem prodProjGame_wellFormed {G₁ G₂ : ProjGameInstance}
    (hWF₁ : G₁.WellFormed) (hWF₂ : G₂.WellFormed) :
    (prodProjGame G₁ G₂).WellFormed ∧
      ∀ e ∈ (prodProjGame G₁ G₂).edges,
        e.proj.length = (prodProjGame G₁ G₂).leftAlphabet ∧
          ∀ v ∈ e.proj, v < (prodProjGame G₁ G₂).rightAlphabet := by
  refine ⟨⟨Nat.mul_pos hWF₁.1 hWF₂.1, Nat.mul_pos hWF₁.2.1 hWF₂.2.1, fun e he => ?_⟩,
    fun e he => ?_⟩
  · obtain ⟨e₁, he₁, he⟩ := List.mem_flatMap.1 he
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 he
    obtain ⟨hl₁, hr₁, hp₁⟩ := hWF₁.2.2 e₁ he₁
    obtain ⟨hl₂, hr₂, hp₂⟩ := hWF₂.2.2 e₂ he₂
    refine ⟨by dsimp only [prodEdge, prodProjGame]; nlinarith,
      by dsimp only [prodEdge, prodProjGame]; nlinarith, fun σ hσ => ?_⟩
    dsimp only [prodEdge, prodProjGame] at hσ ⊢
    rw [List.getD_eq_getElem _ 0 (by
        rw [List.length_flatMap_range (K := G₂.leftAlphabet) (fun _ => by simp), mul_comm]
        exact hσ),
      Cslib.ForMathlib.List.getElem_flatMap_range_map]
    have hv₁ := hp₁ _ (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hσ))
    have hv₂ := hp₂ _ (Nat.mod_lt σ hWF₂.1)
    nlinarith
  · obtain ⟨e₁, he₁, he⟩ := List.mem_flatMap.1 he
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 he
    refine ⟨by
      dsimp only [prodEdge, prodProjGame]
      rw [List.length_flatMap_range (K := G₂.leftAlphabet) (fun _ => by simp), mul_comm],
      fun v hv => ?_⟩
    obtain ⟨σ₁, hσ₁, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨σ₂, hσ₂, rfl⟩ := List.mem_map.1 hv
    have hv₁ := (hWF₁.2.2 e₁ he₁).2.2 σ₁ (List.mem_range.1 hσ₁)
    have hv₂ := (hWF₂.2.2 e₂ he₂).2.2 σ₂ (List.mem_range.1 hσ₂)
    dsimp only [prodProjGame]
    nlinarith

private theorem prodProjGame_isSimple {G₁ G₂ : ProjGameInstance}
    (hWF₂ : G₂.WellFormed) (hS₁ : G₁.IsSimple) (hS₂ : G₂.IsSimple) :
    (prodProjGame G₁ G₂).IsSimple := by
  rw [ProjGameInstance.IsSimple] at hS₁ hS₂ ⊢
  rw [prodProjGame, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun e₁ _ => List.Nodup.of_map (fun p : ℕ × ℕ => (p.1 % G₂.numLeft, p.2 % G₂.numRight))
      (by
        rw [List.map_map, List.map_map]
        have hcongr : G₂.edges.map (fun e₂ =>
            ((prodEdge e₁ e₂ G₁ G₂).left % G₂.numLeft,
              (prodEdge e₁ e₂ G₁ G₂).right % G₂.numRight)) =
            G₂.edges.map fun e₂ => (e₂.left, e₂.right) := List.map_congr_left fun e₂ he₂ => by
          obtain ⟨hl₂, hr₂, -⟩ := hWF₂.2.2 e₂ he₂
          simp [prodEdge, mixedRadix_mod hl₂, mixedRadix_mod hr₂]
        simpa only [Function.comp_def, hcongr] using hS₂),
    List.Pairwise.of_map (fun e : ProjEdge => (e.left, e.right)) (fun e₁ e₁' hne =>
      List.disjoint_iff_ne.2 fun _ hp _ hq hEq => by
        dsimp only at hp hq
        rw [List.map_map] at hp hq
        obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 hp
        obtain ⟨e₂', he₂', h2⟩ := List.mem_map.1 hq
        have hL := Nat.mul_add_inj_right (hWF₂.2.2 e₂' he₂').1 (hWF₂.2.2 e₂ he₂).1
          (Prod.mk.inj (h2.trans hEq.symm)).1
        have hR := Nat.mul_add_inj_right (hWF₂.2.2 e₂' he₂').2.1 (hWF₂.2.2 e₂ he₂).2.1
          (Prod.mk.inj (h2.trans hEq.symm)).2
        exact hne (Prod.ext hL.1.symm hR.1.symm)) hS₁⟩

private theorem prodProjGame_satisfiable {G₁ G₂ : ProjGameInstance}
    (hWF₁ : G₁.WellFormed) (hWF₂ : G₂.WellFormed) (hs₁ : G₁.Satisfiable) (hs₂ : G₂.Satisfiable) :
    (prodProjGame G₁ G₂).Satisfiable := by
  obtain ⟨φA₁, φB₁, hA₁, hB₁, hsat₁⟩ := hs₁
  obtain ⟨φA₂, φB₂, hA₂, hB₂, hsat₂⟩ := hs₂
  refine ⟨fun a => φA₁ (a / G₂.numLeft) * G₂.leftAlphabet + φA₂ (a % G₂.numLeft),
    fun b => φB₁ (b / G₂.numRight) * G₂.rightAlphabet + φB₂ (b % G₂.numRight),
    fun a ha => ?_, fun b hb => ?_, fun e he => ?_⟩
  · dsimp only [prodProjGame] at ha ⊢
    have h1 := hA₁ _ (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ha))
    have h2 := hA₂ _ (Nat.mod_lt a (by nlinarith))
    nlinarith
  · dsimp only [prodProjGame] at hb ⊢
    have h1 := hB₁ _ (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb))
    have h2 := hB₂ _ (Nat.mod_lt b (by nlinarith))
    nlinarith
  · obtain ⟨e₁, he₁, he⟩ := List.mem_flatMap.1 he
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 he
    obtain ⟨hl₁, -, -⟩ := hWF₁.2.2 e₁ he₁
    obtain ⟨hl₂, hr₂, -⟩ := hWF₂.2.2 e₂ he₂
    have hσ₁ := hA₁ _ hl₁
    have hσ₂ := hA₂ _ hl₂
    dsimp only [prodEdge]
    rw [Nat.mul_add_div_of_lt _ hl₂, mixedRadix_mod hl₂, Nat.mul_add_div_of_lt _ hr₂,
      mixedRadix_mod hr₂, List.getD_eq_getElem _ 0 (by
        rw [List.length_flatMap_range (K := G₂.leftAlphabet) (fun _ => by simp), mul_comm]
        nlinarith),
      Cslib.ForMathlib.List.getElem_flatMap_range_map, Nat.mul_add_div_of_lt _ hσ₂,
      mixedRadix_mod hσ₂, hsat₁ e₁ he₁, hsat₂ e₂ he₂]

private theorem unitProjGame_spec :
    unitProjGame.WellFormed ∧ unitProjGame.IsSimple ∧ unitProjGame.IsBiRegular 1 1 ∧
      (∀ e ∈ unitProjGame.edges, e.proj.length = 1 ∧ ∀ v ∈ e.proj, v < 1) ∧
      unitProjGame.Satisfiable := by
  refine ⟨⟨by decide, by decide, fun e he => ?_⟩, ?_, ⟨fun a ha => ?_, fun b hb => ?_⟩,
    fun e he => ?_, ⟨fun _ => 0, fun _ => 0, fun _ _ => by dsimp only [unitProjGame]; omega,
      fun _ _ => by dsimp only [unitProjGame]; omega, fun e he => ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 he
    exact ⟨by decide, by decide, fun σ hσ => by
      dsimp only [unitProjGame] at hσ ⊢; interval_cases σ; decide⟩
  · simp [ProjGameInstance.IsSimple, unitProjGame]
  · dsimp only [unitProjGame] at ha
    interval_cases a
    simp [ProjGameInstance.degL_eq, ProjGameInstance.leftEdges_eq, unitProjGame]
  · dsimp only [unitProjGame] at hb
    interval_cases b
    simp [ProjGameInstance.degR_eq, ProjGameInstance.incEdges_eq, unitProjGame]
  · obtain rfl := List.mem_singleton.1 he
    exact ⟨rfl, fun v hv => by obtain rfl := List.mem_singleton.1 hv; decide⟩
  · obtain rfl := List.mem_singleton.1 he
    rfl

/-- Structural specification of `powProjGame G k`. -/
theorem powProjGame_spec {G : ProjGameInstance} {dL dR : ℕ}
    (hWF : G.WellFormed) (hS : G.IsSimple) (hBi : G.IsBiRegular dL dR) (k : ℕ) :
    let Gk := powProjGame G k
    Gk.WellFormed ∧ Gk.IsSimple ∧ Gk.IsBiRegular (dL ^ k) (dR ^ k) ∧
      ∀ e ∈ Gk.edges, e.proj.length = Gk.leftAlphabet ∧ ∀ v ∈ e.proj, v < Gk.rightAlphabet := by
  induction k with
  | zero => exact ⟨unitProjGame_spec.1, unitProjGame_spec.2.1, unitProjGame_spec.2.2.1,
      unitProjGame_spec.2.2.2.1⟩
  | succ k ih =>
    obtain ⟨hWFk, hSk, hBik, -⟩ := ih
    obtain ⟨hWF', ht'⟩ := prodProjGame_wellFormed hWFk hWF
    have hdeg (coord : ProjEdge → ℕ) (N₁ N₂ d₁ d₂ c : ℕ)
        (hc : ∀ e₁ e₂, coord (prodEdge e₁ e₂ (powProjGame G k) G) = coord e₁ * N₂ + coord e₂)
        (hbd : ∀ e ∈ G.edges, coord e < N₂) (hct : c < N₁ * N₂)
        (h1 : ∀ x < N₁, (powProjGame G k).edges.countP (fun e => decide (coord e = x)) = d₁)
        (h2 : ∀ x < N₂, G.edges.countP (fun e => decide (coord e = x)) = d₂) :
        (powProjGame G (k + 1)).edges.countP (fun e => decide (coord e = c)) = d₁ * d₂ := by
      have hN₂ : 0 < N₂ := by nlinarith
      rw [powProjGame, prodProjGame_countP_coord coord N₂ hc hbd hN₂,
        h1 _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm])), h2 _ (Nat.mod_lt c hN₂)]
    refine ⟨hWF', prodProjGame_isSimple hWF hSk hS, ⟨fun a ha => ?_, fun b hb => ?_⟩, ht'⟩
    · simp only [ProjGameInstance.degL_eq, ProjGameInstance.leftEdges_eq,
        ← List.countP_eq_length_filter, pow_succ]
      exact hdeg ProjEdge.left _ _ _ _ a (fun _ _ => rfl) (fun e he => (hWF.2.2 e he).1) ha
        (fun x hx => by simpa [ProjGameInstance.degL_eq, ProjGameInstance.leftEdges_eq,
          List.countP_eq_length_filter] using hBik.1 x hx)
        (fun x hx => by simpa [ProjGameInstance.degL_eq, ProjGameInstance.leftEdges_eq,
          List.countP_eq_length_filter] using hBi.1 x hx)
    · simp only [ProjGameInstance.degR_eq, ProjGameInstance.incEdges_eq,
        ← List.countP_eq_length_filter, pow_succ]
      exact hdeg ProjEdge.right _ _ _ _ b (fun _ _ => rfl) (fun e he => (hWF.2.2 e he).2.1) hb
        (fun x hx => by simpa [ProjGameInstance.degR_eq, ProjGameInstance.incEdges_eq,
          List.countP_eq_length_filter] using hBik.2 x hx)
        (fun x hx => by simpa [ProjGameInstance.degR_eq, ProjGameInstance.incEdges_eq,
          List.countP_eq_length_filter] using hBi.2 x hx)

/-- Completeness of `powProjGame G k`. -/
theorem powProjGame_satisfiable {G : ProjGameInstance} (hWF : G.WellFormed) (hs : G.Satisfiable)
    (k : ℕ) : (powProjGame G k).Satisfiable := by
  have hwf : ∀ j, (powProjGame G j).WellFormed := fun j => by
    induction j with
    | zero => exact unitProjGame_spec.1
    | succ j ih => exact (prodProjGame_wellFormed ih hWF).1
  induction k with
  | zero => exact unitProjGame_spec.2.2.2.2
  | succ k ih => exact prodProjGame_satisfiable (hwf k) hWF ih hs

private def encodeTuple (m : ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => encodeTuple m (fun i : Fin k => f i.castSucc) * m + f (Fin.last k)

private theorem encodeTuple_lt {m k : ℕ} {f : Fin k → ℕ} (hf : ∀ i, f i < m) :
    encodeTuple m f < m ^ k := by
  induction k with
  | zero => simp [encodeTuple]
  | succ k ih =>
    rw [encodeTuple, pow_succ]
    nlinarith [ih fun i => hf i.castSucc, hf (Fin.last k)]

private def powEdge (G : ProjGameInstance) : ∀ {k : ℕ}, (Fin k → Fin G.edges.length) → ProjEdge
  | 0, _ => ⟨0, 0, [0]⟩
  | k + 1, t =>
    prodEdge (powEdge G fun i => t i.castSucc) G.edges[t (Fin.last k)] (powProjGame G k) G

private theorem countP_powProjGame_eq (G : ProjGameInstance) (k : ℕ) (p : ProjEdge → Bool) :
    (powProjGame G k).edges.countP p =
      (Finset.univ.filter fun t : Fin k → Fin G.edges.length => p (powEdge G t) = true).card := by
  have hcp (l : List ProjEdge) : l.countP p = (l.map fun e => if p e then 1 else 0).sum := by
    induction l with | nil => rfl | cons x xs ih => cases h : p x <;> simp [ih, h, add_comm]
  rw [hcp, Finset.card_filter]
  suffices ∀ (f : ProjEdge → ℕ),
      ((powProjGame G k).edges.map f).sum = ∑ t : Fin k → Fin G.edges.length, f (powEdge G t) from
    this _
  intro f
  induction k generalizing f with
  | zero => simp [powProjGame, unitProjGame, powEdge]
  | succ m ih =>
    let e := (Fin.snocEquiv (fun _ : Fin (m + 1) => Fin G.edges.length)).symm
    simp only [powProjGame, prodProjGame, List.flatMap_def, List.map_flatten, List.sum_flatten,
      List.map_map, Function.comp_def]
    rw [ih, Fintype.sum_equiv e _ (fun q => f (powEdge G (e.symm q))) (fun _ => by simp),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← List.sum_ofFn (f := fun j : Fin G.edges.length => f (powEdge G (e.symm (j, t))))]
    exact congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ => by
      simp [e, powEdge, Fin.snocEquiv])

private theorem powEdge_spec {G : ProjGameInstance} (hWF : G.WellFormed) {k : ℕ}
    (t : Fin k → Fin G.edges.length) :
    (powEdge G t).left = encodeTuple G.numLeft (fun i => G.edges[t i].left) ∧
      (powEdge G t).right = encodeTuple G.numRight (fun i => G.edges[t i].right) ∧
      ∀ σ < G.leftAlphabet ^ k, ∀ i : Fin k,
        ((powEdge G t).proj.getD σ 0 / G.rightAlphabet ^ (k - 1 - i.val)) % G.rightAlphabet =
          G.edges[t i].proj.getD ((σ / G.leftAlphabet ^ (k - 1 - i.val)) % G.leftAlphabet) 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl, fun _ _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨hL, hR, hP⟩ := ih fun i => t i.castSucc
    refine ⟨by simp [powEdge, prodEdge, encodeTuple, hL],
      by simp [powEdge, prodEdge, encodeTuple, hR], fun σ hσ i => ?_⟩
    have hlt : G.edges[t (Fin.last k)].proj.getD (σ % G.leftAlphabet) 0 < G.rightAlphabet :=
      (hWF.2.2 _ (List.getElem_mem _)).2.2 _ (Nat.mod_lt σ hWF.1)
    simp only [powEdge, prodEdge, powProjGame_leftAlphabet]
    rw [List.getD_eq_getElem _ 0 (by
      rw [List.length_flatMap_range (K := G.leftAlphabet) (fun _ => by simp), mul_comm, ← pow_succ]
      exact hσ), Cslib.ForMathlib.List.getElem_flatMap_range_map]
    refine Fin.lastCases (by simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, Nat.div_one, mixedRadix_mod hlt]) (fun j => ?_) i
    simp only [Fin.val_castSucc, show k + 1 - 1 - j.val = (k - 1 - j.val) + 1 by omega,
      pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div_of_lt _ hlt]
    exact hP (σ / G.leftAlphabet) (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) j

private def toPartialProjGame (G : ProjGameInstance) (hWF : G.WellFormed) :
    ParallelRepetition.DinurSteurer.PartialProjGame
      (Fin G.numLeft) (Fin G.numRight) (Fin G.edges.length)
      (Fin G.leftAlphabet) (Fin G.rightAlphabet) where
  src i := ⟨G.edges[i].left, (hWF.2.2 _ (List.getElem_mem i.isLt)).1⟩
  dst i := ⟨G.edges[i].right, (hWF.2.2 _ (List.getElem_mem i.isLt)).2.1⟩
  π i a := some ⟨G.edges[i].proj.getD a.val 0,
    (hWF.2.2 _ (List.getElem_mem i.isLt)).2.2 a.val a.isLt⟩

section DinurSteurerBridge

open ParallelRepetition ParallelRepetition.DinurSteurer

private theorem tensorPow_sat_iff {U V E A B : Type*} (P : PartialProjGame U V E A B)
    (r : ℕ) (e : PowT E r) (a : PowT A r) (b : PowT B r) :
    (∀ i : Fin (r + 1),
      powTEquivFin U r ((P.tensorPow r).src e) i = P.src (powTEquivFin E r e i) ∧
      powTEquivFin V r ((P.tensorPow r).dst e) i = P.dst (powTEquivFin E r e i)) ∧
    ((P.tensorPow r).π e a = some b ↔
      ∀ i : Fin (r + 1),
        P.π (powTEquivFin E r e i) (powTEquivFin A r a i) = some (powTEquivFin B r b i)) := by
  induction r with
  | zero => exact ⟨fun _ => ⟨rfl, rfl⟩, ⟨fun h i => by rw [Fin.eq_zero i]; exact h, fun h => h 0⟩⟩
  | succ m ih =>
    rcases e with ⟨_, er⟩
    rcases a with ⟨_, ar⟩
    rcases b with ⟨_, br⟩
    obtain ⟨hend, hpi⟩ := ih er ar br
    refine ⟨fun i => Fin.cases ⟨rfl, rfl⟩ (fun j => by simpa [powTEquivFin] using hend j) i, ?_⟩
    rw [PartialProjGame.tensorPow_succ, PartialProjGame.tensor_π_eq_some_iff, hpi]
    exact ⟨fun ⟨h0, hr⟩ i => Fin.cases h0 (fun j => by simpa [powTEquivFin] using hr j) i,
      fun h => ⟨by simpa [powTEquivFin] using h 0, fun j => by simpa [powTEquivFin] using h j.succ⟩⟩

private theorem toPartialProjGame_val_le {G : ProjGameInstance} {v : ℝ}
    (hWF : G.WellFormed) (he : 0 < G.edges.length) (hVal : G.ValueLe v) :
    (toPartialProjGame G hWF).val ≤ v := by
  classical
  refine (toPartialProjGame G hWF).val_eq.symm ▸ Real.sSup_le ?_ (nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg _).trans (hVal (fun _ => 0) (fun _ => 0)
      (fun _ _ => hWF.1) (fun _ _ => hWF.2.1))) (Nat.cast_pos.2 he))
  rintro _ ⟨f, g, rfl⟩
  let φA (a : ℕ) := if h : a < G.numLeft then (f ⟨a, h⟩).val else 0
  let φB (b : ℕ) := if h : b < G.numRight then (g ⟨b, h⟩).val else 0
  rw [PartialProjGame.satFrac_eq, Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.2 he)]
  refine (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)).trans
    ((List.countP_eq_card_filter_getElem G.edges _).symm ▸
      hVal φA φB (fun _ h => by simp [φA, h]) (fun _ h => by simp [φB, h]))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, toPartialProjGame,
    Option.some.injEq, Fin.ext_iff, decide_eq_true_eq] at hi ⊢
  simpa [φA, φB, (hWF.2.2 _ (List.getElem_mem i.isLt)).1,
    (hWF.2.2 _ (List.getElem_mem i.isLt)).2.1] using hi

/-- Intermediate parallel-repetition soundness bound for `powProjGame G k`: lifts `G` to a
`DinurSteurer.PartialProjGame` indexed by `Fin G.edges.length` (allowing parallel edges without
`G.IsSimple`) and transports `PartialProjGame.val_tensorPow_le_one_sub_sq` ([DinurSteurer2014],
via `GeneralRepetition.lean`) to bound
`(powProjGame G k).ValueLe (Real.exp (-(ε ^ 2 * k / 3200)))`. -/
theorem powProjGame_valueLe {G : ProjGameInstance} {ε : ℝ}
    (hWF : G.WellFormed) (hε0 : 0 ≤ ε) (hVal : G.ValueLe (1 - ε)) (k : ℕ) :
    (powProjGame G k).ValueLe (Real.exp (-(ε ^ 2 * (k : ℝ) / 3200))) := by
  classical
  cases k with
  | zero =>
    intro _ _ _ _
    simpa only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, one_mul] using
      (Nat.cast_le (α := ℝ)).2 (List.countP_le_length (l := (powProjGame G 0).edges))
  | succ r =>
    by_cases he : 0 < G.edges.length
    · intro φA φB hA _
      rw [powProjGame_numLeft, powProjGame_leftAlphabet] at hA
      let P := toPartialProjGame G hWF
      have hval1 : P.val ≤ 1 - ε := toPartialProjGame_val_le hWF he hVal
      let dec (N A : ℕ) (hA0 : 0 < A) (φ : ℕ → ℕ) (x : PowT (Fin N) r) : PowT (Fin A) r :=
        (powTEquivFin (Fin A) r).symm fun i =>
          ⟨(φ (encodeTuple N fun j => (powTEquivFin (Fin N) r x j).val) / A ^ (r - i.val)) % A,
            Nat.mod_lt _ hA0⟩
      let eE := powTEquivFin (Fin G.edges.length) r
      have hpow_le : (P.tensorPow r).satFrac (dec _ _ hWF.1 φA) (dec _ _ hWF.2.1 φB) ≤
          Real.exp (-(ε ^ 2 * ((r + 1 : ℕ) : ℝ) / 3200)) :=
        (((P.tensorPow r).satFrac_le_val _ _).trans
          (P.val_tensorPow_le_one_sub_sq hε0 hval1 r)).trans <|
          ((pow_le_pow_left₀ (by nlinarith [P.val_nonneg])
            (by linarith [Real.add_one_le_exp (-(ε ^ 2 / 16))]) (r + 1)).trans_eq
            (Real.exp_natCast_mul (r + 1) (-(ε ^ 2 / 16))).symm).trans
            (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ε]))
      rw [PartialProjGame.satFrac_eq, Fintype.card_congr eE, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Nat.cast_pow,
        div_le_iff₀ (pow_pos (Nat.cast_pos.2 he) (r + 1))] at hpow_le
      rw [powProjGame_edges_length, Nat.cast_pow, countP_powProjGame_eq]
      refine (Nat.cast_le.2 (Finset.card_le_card_of_injOn eE.symm (fun t ht => ?_)
        (fun _ _ _ _ h => eE.symm.injective h))).trans hpow_le
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq] at ht ⊢
      obtain ⟨hL, hR, hP⟩ := powEdge_spec hWF t
      obtain ⟨hend, hpi⟩ := tensorPow_sat_iff P r (eE.symm t) _ _
      refine hpi.2 fun i => ?_
      have hdec := congrArg (fun v => (v / G.rightAlphabet ^ (r - i.val)) % G.rightAlphabet) ht
      have hPi := hP _ (hA _ (hL ▸ encodeTuple_lt fun j => (hWF.2.2 _ (List.getElem_mem _)).1)) i
      simp only [Nat.add_sub_cancel] at hPi
      rw [hPi] at hdec
      simp only [dec, Equiv.apply_symm_apply, fun j => (hend j).1, fun j => (hend j).2,
        show powTEquivFin (Fin G.edges.length) r (eE.symm t) = t from eE.apply_symm_apply t]
      simpa only [P, toPartialProjGame, Option.some.injEq, Fin.ext_iff, hL, hR] using hdec
    · intro _ _ _ _
      simp [List.length_eq_zero_iff.1 (by simp [powProjGame_edges_length,
        Nat.eq_zero_of_not_pos he] : (powProjGame G (r + 1)).edges.length = 0)]

end DinurSteurerBridge

/-! ### Fuel-capped polynomial-time parallel repetition -/

private def projGameFits (G : ProjGameInstance) (M : ℕ) : Bool :=
  decide (G.numLeft ≤ M ∧ G.numRight ≤ M ∧ G.leftAlphabet ≤ M ∧ G.rightAlphabet ≤ M ∧
    G.edges.length ≤ M) &&
    G.edges.all fun e => decide (e.left ≤ M ∧ e.right ≤ M ∧ e.proj.length ≤ M) &&
      e.proj.all fun v => decide (v ≤ M)

private def prodProjGameCapped (G₁ G₂ : ProjGameInstance) (M : ℕ) : ProjGameInstance :=
  let P := prodProjGame G₁ G₂
  if projGameFits P M then P else unitProjGame

/-- Fuel-capped `k`-fold parallel repetition of `G` under unary size cap `M`. -/
def powProjGameCapped (G : ProjGameInstance) (k M : ℕ) : ProjGameInstance :=
  (fun acc => prodProjGameCapped acc G M)^[k] unitProjGame

/-- When all powers of `G`'s dimensions up to `k` fit in `M`, `powProjGameCapped G k M` agrees
with `powProjGame G k`. -/
theorem powProjGameCapped_eq {G : ProjGameInstance} {k M : ℕ} (hWF : G.WellFormed)
    (hM : max (max G.numLeft G.numRight)
      (max (max G.leftAlphabet G.rightAlphabet) G.edges.length) ^ k ≤ M) :
    powProjGameCapped G k M = powProjGame G k := by
  set B := max (max G.numLeft G.numRight)
    (max (max G.leftAlphabet G.rightAlphabet) G.edges.length)
  have hB1 : 1 ≤ B := le_trans hWF.1 (by omega)
  have hwf_pow : ∀ j, (powProjGame G j).WellFormed ∧ ∀ e ∈ (powProjGame G j).edges,
      e.proj.length = (powProjGame G j).leftAlphabet ∧
        ∀ v ∈ e.proj, v < (powProjGame G j).rightAlphabet := fun j => by
    induction j with
    | zero => exact ⟨unitProjGame_spec.1, unitProjGame_spec.2.2.2.1⟩
    | succ j ih => exact prodProjGame_wellFormed ih.1 hWF
  have hfit (j : ℕ) (hj : j ≤ k) : projGameFits (powProjGame G j) M = true := by
    have hpow (x : ℕ) (hx : x ≤ B) : x ^ j ≤ M :=
      (Nat.pow_le_pow_left hx j).trans ((Nat.pow_le_pow_right hB1 hj).trans hM)
    obtain ⟨hWFj, htj⟩ := hwf_pow j
    simp only [projGameFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      powProjGame_numLeft, powProjGame_numRight, powProjGame_leftAlphabet,
      powProjGame_rightAlphabet, powProjGame_edges_length]
    refine ⟨⟨hpow _ (by omega), hpow _ (by omega), hpow _ (by omega), hpow _ (by omega),
        hpow _ (by omega)⟩, fun e he => ?_⟩
    obtain ⟨hl, hr, -⟩ := hWFj.2.2 e he
    obtain ⟨hpl, hpv⟩ := htj e he
    rw [powProjGame_numLeft] at hl
    rw [powProjGame_numRight] at hr
    rw [powProjGame_leftAlphabet] at hpl
    rw [powProjGame_rightAlphabet] at hpv
    have := hpow G.numLeft (by omega)
    have := hpow G.numRight (by omega)
    have := hpow G.leftAlphabet (by omega)
    have := hpow G.rightAlphabet (by omega)
    exact ⟨⟨by omega, by omega, by omega⟩, fun v hv => by have := hpv v hv; omega⟩
  have hgo : ∀ j ≤ k, powProjGameCapped G j M = powProjGame G j := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [powProjGameCapped, Function.iterate_succ_apply', ← powProjGameCapped,
        ih (Nat.le_of_succ_le hj), prodProjGameCapped]
      change (if projGameFits (powProjGame G (j + 1)) M = true then powProjGame G (j + 1)
        else unitProjGame) = powProjGame G (j + 1)
      simp only [hfit (j + 1) hj, ↓reduceIte]
  exact hgo k le_rfl

private theorem encProjGame_length_le_of_fits {G : ProjGameInstance} {M : ℕ}
    (h : projGameFits G M = true ∨ G = unitProjGame) :
    (encProjGame G).length ≤ 100 * (M + 2) ^ 3 := by
  rcases h with hf | rfl
  · simp only [projGameFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
    obtain ⟨⟨hL, hR, hA, hB, hE⟩, hall⟩ := hf
    have hnat (n : ℕ) : (encNat n).length ≤ n := by
      rw [length_encNat_eq_size, Nat.size_le]
      exact Nat.lt_two_pow_self
    have hedge : ∀ e ∈ G.edges, (encProjEdge e).length ≤ 2 * M ^ 2 + 8 * M + 3 := fun e he => by
      obtain ⟨⟨hl, hr, hpl⟩, hpv⟩ := hall e he
      have hproj := Turing.MultiTapeTM.length_encList_le encNat e.proj fun v hv =>
        (hnat v).trans (hpv v hv)
      have hlen : (encProjEdge e).length ≤ 4 * e.left + 2 * e.right +
          (encList encNat e.proj).length + 3 := by enc_len [encProjEdge_apply]
      nlinarith
    have hedgList := Turing.MultiTapeTM.length_encList_le encProjEdge G.edges hedge
    have hlen : (encProjGame G).length ≤ 16 * G.numLeft + 8 * G.numRight + 4 * G.leftAlphabet +
        2 * (encNat G.rightAlphabet).length + (encList encProjEdge G.edges).length + 15 := by
      enc_len [encProjGame_apply]
    have hB' := (hnat G.rightAlphabet).trans hB
    nlinarith
  · exact (show (encProjGame unitProjGame).length ≤ 100 * (0 + 2) ^ 3 by decide).trans
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega) 3))

/-- Polynomial-time computability of `powProjGameCapped` in `(G, k, M)` with unary `k, M`. -/
@[fun_prop]
theorem computableInPolyTime_powProjGameCapped :
    ComputableInPolyTime (fun q : (ProjGameInstance × ℕ) × ℕ => powProjGameCapped q.1.1 q.1.2 q.2)
      (encProd (encProd encProjGame encUnary) encUnary) encProjGame := by
  let encIn := encProd (encProd encProjGame encUnary) encUnary
  let encPar := encProd encProjGame encUnary
  have _ : ComputableInPolyTime (fun p : ProjGameInstance × ProjGameInstance =>
      prodProjGame p.1 p.2) (encProd encProjGame encProjGame) encProjGame := by
    polytime [prodProjGame, prodEdge]
  have _ : ComputableInPolyTime (fun p : ProjGameInstance × ℕ => projGameFits p.1 p.2)
      (encProd encProjGame encUnary) encBool := by
    polytime [projGameFits]
  have hstep : ComputableInPolyTime
      (fun p : (ProjGameInstance × ℕ) × ProjGameInstance =>
        prodProjGameCapped p.2 p.1.1 p.1.2)
      (encProd encPar encProjGame) encProjGame := by
    polytime [prodProjGameCapped]
  exact (iterateWith_spec (encIn := encIn) (encPar := encPar) (encState := encProjGame)
    (par := fun q => (q.1.1, q.2)) (count := fun q => q.1.2) (init := fun _ => unitProjGame)
    (step := fun par acc => prodProjGameCapped acc par.1 par.2)
    (by polytime) (by polytime) (const unitProjGame) hstep
    (invariant := fun q _ state => projGameFits state q.2 = true ∨ state = unitProjGame)
    (fun _ => Or.inr rfl)
    (fun q _ state _ _ => by dsimp only [prodProjGameCapped]; split_ifs with h1 <;> simp [h1])
    (size := fun q => 100 * (q.2 + 2) ^ 3)
    (by growth_poly)
    (fun q _ state _ hinv => encProjGame_length_le_of_fits hinv)).1

end Cslib.PCP

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.PCP

-- Concrete non-vacuity witness for `powProjGame` and `powProjGameCapped` on a `(1, 1)`-game.
private example :
    let G : ProjGameInstance := ⟨2, 2, 2, 2, [⟨0, 0, [0, 1]⟩, ⟨1, 1, [1, 0]⟩]⟩
    (powProjGame G 2).numLeft = 4 ∧ (powProjGame G 2).numRight = 4 ∧
      powProjGameCapped G 2 16 = powProjGame G 2 :=
  ⟨rfl, rfl, rfl⟩

-- Concrete boundary check: `incidenceProjGame` on a 1-edge loopless CSP has 2 edges.
private example :
    let g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool) :=
      ⟨2, [⟨0, 1, fun _ _ => true⟩]⟩
    (incidenceProjGame g).numLeft = 1 ∧ (incidenceProjGame g).numRight = 2 ∧
      (incidenceProjGame g).edges.length = 2 := by
  refine ⟨rfl, rfl, ?_⟩
  simp [incidenceProjGame, graphToProjGame, Encoded.LabelCoverIncidence.incidence,
    Encoded.LabelCoverIncidence.block]

-- Concrete empty-edge boundary check for `powProjGame_valueLe` at `k = 0` and `k = 1`.
private example :
    let G : ProjGameInstance := ⟨1, 1, 1, 1, []⟩
    (powProjGame G 0).ValueLe (Real.exp (-(1 ^ 2 * (0 : ℝ) / 3200))) ∧
      (powProjGame G 1).ValueLe (Real.exp (-(1 ^ 2 * (1 : ℝ) / 3200))) := by
  have hWF : (⟨1, 1, 1, 1, []⟩ : ProjGameInstance).WellFormed :=
    ⟨by decide, by decide, fun _ h => absurd h (List.not_mem_nil)⟩
  have hVal : (⟨1, 1, 1, 1, []⟩ : ProjGameInstance).ValueLe (1 - 1) := fun _ _ _ _ => by simp
  exact ⟨by simpa using powProjGame_valueLe hWF (by norm_num) hVal 0,
    by simpa using powProjGame_valueLe hWF (by norm_num) hVal 1⟩

-- Concrete non-simple (parallel-edge) boundary check for `powProjGame_valueLe`.
private example :
    let G : ProjGameInstance := ⟨1, 1, 2, 2, [⟨0, 0, [0, 0]⟩, ⟨0, 0, [1, 1]⟩]⟩
    ¬ G.IsSimple ∧ (powProjGame G 2).ValueLe (Real.exp (-((1 / 2 : ℝ) ^ 2 * 2 / 3200))) := by
  let G : ProjGameInstance := ⟨1, 1, 2, 2, [⟨0, 0, [0, 0]⟩, ⟨0, 0, [1, 1]⟩]⟩
  have hWF : G.WellFormed := ⟨by decide, by decide, fun e he => by
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      exact ⟨by decide, by decide, fun σ hσ => by interval_cases σ <;> decide⟩⟩
  have hVal : G.ValueLe (1 - 1 / 2) := fun φA φB hA hB => by
    have h0 := hA 0 (by decide)
    have h1 := hB 0 (by decide)
    interval_cases hA0 : φA 0 <;> interval_cases hB0 : φB 0 <;> simp [G, hA0, hB0] <;> norm_num
  exact ⟨by simp [ProjGameInstance.IsSimple],
    by simpa using powProjGame_valueLe hWF (by norm_num) hVal 2⟩

end Cslib.PCP
