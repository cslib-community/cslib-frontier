/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.MaxCSP
public import CslibFrontier.Computability.PCP.Approximation.SetCover.AgreementGame
public import CslibFrontier.Computability.PCP.TwoProverGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PCP.Approximation.LabelCover.Incidence
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Computability.PCP.Encoded.RegularDegree
import CslibFrontier.Computability.PCP.ParallelRepetition.Projection
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularized base projection game and mixed-radix parallel repetition

Builds the strictly `(2, baseRightDeg)`-bi-regular simple projection game `regularBaseGame` from a
`GapTwoCSP` constraint graph and its mixed-radix `k`-fold parallel repetition `powProjGame`, with
answer-size-independent soundness decay via [Rao2011] (`Projection.lean`) and a fuel-capped
multi-tape polynomial-time certificate (`computableInPolyTime_powProjGameCapped`).

## Main definitions and theorems

* `baseExpanderDeg`, `baseRightDeg`, `baseGap`: fixed degree and soundness-gap constants for the
  regularized base projection game.
* `incidenceProjGame`, `regularBaseGame`: polynomial-time transformation
  (`computableInPolyTime_regularBaseGame`) of a `GapTwoCSP` instance into a strictly
  `(2, baseRightDeg)`-bi-regular simple `ProjGameInstance` with completeness `1`
  (`regularBaseGame_satisfiable`), constant soundness `1 - baseGap` (`regularBaseGame_valueLe`),
  and constant alphabets `(128 * 128, 128)` (`regularBaseGame_spec`).
* `unitProjGame`, `prodProjGame`, `powProjGame`, `toTwoProverGame`: mixed-radix direct product and
  `k`-fold parallel repetition of `ProjGameInstance`, preserving bi-regularity and simplicity
  (`powProjGame_spec`), completeness (`powProjGame_satisfiable`), and achieving
  answer-size-independent exponential soundness decay (`powProjGame_valueLe`).
* `projGameFits`, `prodProjGameCapped`, `powProjGameCapped`: fuel-capped parallel repetition
  agreeing with `powProjGame` above the power bound (`powProjGameCapped_eq`) and computable in
  multi-tape polynomial time (`computableInPolyTime_powProjGameCapped`).

## References

* [Moshkovitz2015] D. Moshkovitz, "The Projection Games Conjecture and the NP-Hardness of
  ln n-Approximating Set-Cover", *Theory of Computing* 11(7), 221–235, 2015 (regularized
  projection-game input layer).
* [Rao2011] A. Rao, "Parallel Repetition in Projection Games and a Concentration Bound",
  *SIAM J. Comput.* 40(6), 1871–1891, 2011 (via `Projection.lean`).
* Reuses in-repo Apache-2.0 `cslib-frontier` modules authored by Samuel Schlesinger, Erik Demaine
  (`MaxCSP.lean`, `Binary.lean`, `RegularDegree.lean`, `Incidence.lean`, `Automation.lean`,
  `Counting.lean`), Edward Lockhart (`Projection.lean`,
  `CslibFrontier/Foundations/Data/Nat/Div.lean`), Christian Reitwiessner (`TwoProverGame.lean`,
  `Binary.lean`, `Family.lean`, `Automation.lean`, `Incidence.lean`, `Counting.lean`,
  `CslibFrontier/Foundations/Data/Nat/Div.lean`, `EncLen.lean`, `PolyTime.lean`), OpenAI, Karn
  Seth, Chris Henson, and Vincent Liew (`Binary.lean`, `OfFn.lean`, `PolyTime.lean`), Anton
  Kovsharov (`Counting.lean`), Paulo Matos (`CslibFrontier/Foundations/Data/Nat/Div.lean`), and
  Josha Dekker, Devon Tuma, Kexing Ying, and Renfei Zhou (`Uniform.lean`,
  `CslibFrontier/Foundations/Data/Nat/Div.lean`).
-/

public section

open scoped Finset BigOperators
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Cslib.PCP

/-! ### Base `(2, baseRightDeg)`-bi-regular projection game from `GapTwoCSP` -/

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
@[simp, scoped grind =]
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

private theorem mixedRadix_eq_iff {a₁ a₂ b₁ b₂ B : ℕ} (hb₁ : b₁ < B) (hb₂ : b₂ < B) :
    a₁ * B + b₁ = a₂ * B + b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h =>
    ⟨by simpa only [Nat.mul_add_div_of_lt _ hb₁, Nat.mul_add_div_of_lt _ hb₂] using
          congrArg (· / B) h,
     by simpa only [mixedRadix_mod hb₁, mixedRadix_mod hb₂] using congrArg (· % B) h⟩,
   fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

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
  have hcnt : g.edges.countP (fun e => !e.constraint (τ (2 * e.src)) (τ (2 * e.dst))) ≤
      (toBipartiteCSP g).edges.countP (fun e => !e.constraint (τ e.src) (τ e.dst)) := by
    dsimp only [toBipartiteCSP]
    rw [countP_flatMap_pair]
    simp only
    have hdis : g.edges.countP (fun e => !decide (τ (2 * e.src) = τ (2 * e.src + 1))) =
        g.edges.countP (fun e => decide (τ (2 * e.dst) ≠ τ (2 * e.dst + 1))) := by
      rw [List.countP_congr (q := fun e => decide (τ (2 * e.src) ≠ τ (2 * e.src + 1)))
          fun _ _ => by simp]
      exact (countP_eq_d_mul_of_regular src (fun i => (hsd i).1)
        (fun v => decide (τ (2 * v) ≠ τ (2 * v + 1)))).trans
        (countP_eq_d_mul_of_regular dst (fun i => (hsd i).2)
          (fun v => decide (τ (2 * v) ≠ τ (2 * v + 1)))).symm
    rw [hdis]
    have hle : ∀ l : List (Encoded.Edge (SelectedAlphabet → SelectedAlphabet → Bool)),
        l.countP (fun e => !e.constraint (τ (2 * e.src)) (τ (2 * e.dst))) ≤
          l.countP (fun e => !e.constraint (τ (2 * e.src)) (τ (2 * e.dst + 1))) +
            l.countP (fun e => decide (τ (2 * e.dst) ≠ τ (2 * e.dst + 1))) := fun l => by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.countP_cons]
        by_cases h : τ (2 * x.dst) = τ (2 * x.dst + 1)
        · rw [show x.constraint (τ (2 * x.src)) (τ (2 * x.dst)) =
            x.constraint (τ (2 * x.src)) (τ (2 * x.dst + 1)) by rw [h]]
          split_ifs <;> omega
        · simp only [decide_eq_true h, ↓reduceIte]
          split_ifs <;> omega
    exact hle g.edges
  have hv := (g.toGraph id).unsatVal_le (fun v => τ (2 * v))
  rw [Encoded.Graph.unsatFrac_toGraph] at hv ⊢
  rw [show (toBipartiteCSP g).edges.length = 2 * g.edges.length by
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

/-- Incidence projection game of a `128`-alphabet constraint graph `g`, built directly from
`Encoded.LabelCoverIncidence.incidence`. -/
def incidenceProjGame (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    ProjGameInstance :=
  graphToProjGame g.edges.length g.vertices
    (Encoded.LabelCoverIncidence.incidence allSelectedPairs (defaultSel, defaultSel) g)

/-- Right-vertex count of `incidenceProjGame g`. -/
@[simp, scoped grind =]
theorem incidenceProjGame_numRight
    (g : Encoded.Graph (SelectedAlphabet → SelectedAlphabet → Bool)) :
    (incidenceProjGame g).numRight = g.vertices := by rfl

/-- Structural specification of `incidenceProjGame g`. -/
theorem incidenceProjGame_spec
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

/-- Completeness of `incidenceProjGame`. -/
theorem incidenceProjGame_satisfiable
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

/-- Soundness of `incidenceProjGame`. -/
theorem incidenceProjGame_valueLe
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
    have hsrc : h.edges[i.val].src < g.edges.length := by
      obtain ⟨⟨_, idx⟩, hdi, hm⟩ := List.mem_flatMap.1 (List.getElem_mem i.isLt)
      obtain ⟨hidx, _⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hdi)
      simp only [Encoded.LabelCoverIncidence.block, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hEq | hEq <;> (rw [hEq]; exact hidx)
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

/-- Strictly `(2, baseRightDeg)`-bi-regular simple projection game built from a `GapTwoCSP`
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
    by rw [regularBaseGame, incidenceProjGame_numRight]
       change 2 ≤ 2 * (2 * (sanitizeGraph g).edges.length)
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
  obtain ⟨-, -, -, hR₂⟩ := toBipartiteCSP_wf_deg hreg hRall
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
  have hinc := incidenceProjGame_valueLe hR₂
  intro φA φB hA hB
  refine (hinc φA φB hA hB).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  unfold baseGap
  have hdeg_pos : (0 : ℝ) < baseExpanderDeg := by
    have := two_le_baseExpanderDeg
    positivity
  have : 1 / (8 * (baseExpanderDeg : ℝ) * 2 ^ 61) =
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

/-- Trivial `1`-vertex, `1`-alphabet, `1`-edge projection game (unit for `prodProjGame`). -/
def unitProjGame : ProjGameInstance := ⟨1, 1, 1, 1, [⟨0, 0, [0]⟩]⟩

/-- Defining equation for `unitProjGame`. -/
@[simp, scoped grind =]
theorem unitProjGame_eq : unitProjGame = ⟨1, 1, 1, 1, [⟨0, 0, [0]⟩]⟩ := by rfl

private def prodEdge (e₁ e₂ : ProjEdge) (G₁ G₂ : ProjGameInstance) : ProjEdge :=
  ⟨e₁.left * G₂.numLeft + e₂.left, e₁.right * G₂.numRight + e₂.right,
   (List.range G₁.leftAlphabet).flatMap fun σ₁ =>
     (List.range G₂.leftAlphabet).map fun σ₂ =>
       e₁.proj.getD σ₁ 0 * G₂.rightAlphabet + e₂.proj.getD σ₂ 0⟩

/-- Mixed-radix direct product of two projection games. -/
def prodProjGame (G₁ G₂ : ProjGameInstance) : ProjGameInstance :=
  ⟨G₁.numLeft * G₂.numLeft, G₁.numRight * G₂.numRight,
   G₁.leftAlphabet * G₂.leftAlphabet, G₁.rightAlphabet * G₂.rightAlphabet,
   G₁.edges.flatMap fun e₁ => G₂.edges.map fun e₂ => prodEdge e₁ e₂ G₁ G₂⟩

/-- Left-vertex count of `prodProjGame G₁ G₂`. -/
@[simp, scoped grind =]
theorem prodProjGame_numLeft (G₁ G₂ : ProjGameInstance) :
    (prodProjGame G₁ G₂).numLeft = G₁.numLeft * G₂.numLeft := by rfl

/-- Right-vertex count of `prodProjGame G₁ G₂`. -/
@[simp, scoped grind =]
theorem prodProjGame_numRight (G₁ G₂ : ProjGameInstance) :
    (prodProjGame G₁ G₂).numRight = G₁.numRight * G₂.numRight := by rfl

/-- Left alphabet size of `prodProjGame G₁ G₂`. -/
@[simp, scoped grind =]
theorem prodProjGame_leftAlphabet (G₁ G₂ : ProjGameInstance) :
    (prodProjGame G₁ G₂).leftAlphabet = G₁.leftAlphabet * G₂.leftAlphabet := by rfl

/-- Right alphabet size of `prodProjGame G₁ G₂`. -/
@[simp, scoped grind =]
theorem prodProjGame_rightAlphabet (G₁ G₂ : ProjGameInstance) :
    (prodProjGame G₁ G₂).rightAlphabet = G₁.rightAlphabet * G₂.rightAlphabet := by rfl

/-- `k`-fold mixed-radix parallel repetition of a projection game `G`. -/
def powProjGame (G : ProjGameInstance) : ℕ → ProjGameInstance
  | 0 => unitProjGame
  | k + 1 => prodProjGame (powProjGame G k) G

/-- Zero-round parallel repetition equals `unitProjGame`. -/
@[simp, scoped grind =]
theorem powProjGame_zero (G : ProjGameInstance) : powProjGame G 0 = unitProjGame := by rfl

/-- Successor-round parallel repetition equals `prodProjGame (powProjGame G k) G`. -/
@[simp, scoped grind =]
theorem powProjGame_succ (G : ProjGameInstance) (k : ℕ) :
    powProjGame G (k + 1) = prodProjGame (powProjGame G k) G := by rfl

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

private theorem length_prodProj (f : ℕ → ℕ → ℕ) (A₁ A₂ : ℕ) :
    ((List.range A₁).flatMap fun σ₁ => (List.range A₂).map (f σ₁)).length = A₁ * A₂ := by
  rw [List.length_flatMap_of_forall_length_eq (k := A₂) fun _ _ => by simp, List.length_range]

private theorem getElem_prodProj (f : ℕ → ℕ → ℕ) (A₁ A₂ σ : ℕ) (hσ : σ < A₁ * A₂) :
    ((List.range A₁).flatMap fun σ₁ => (List.range A₂).map (f σ₁))[σ]'(by
      rwa [length_prodProj]) = f (σ / A₂) (σ % A₂) := by
  induction A₁ with
  | zero => simp at hσ
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases h : σ < n * A₂
    · rw [List.getElem_append_left (by rwa [length_prodProj])]
      exact ih h
    · rw [List.getElem_append_right (by rw [length_prodProj]; omega),
        List.getElem_map, List.getElem_range]
      simp only [length_prodProj]
      have hA₂ : 0 < A₂ := by nlinarith
      have hq : σ / A₂ = n := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
      have hr : σ % A₂ = σ - n * A₂ := by
        have := Nat.div_add_mod σ A₂
        rw [hq, mul_comm] at this
        omega
      rw [hq, hr]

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
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      mixedRadix_eq_iff (hbound e₂ he₂) (Nat.mod_lt c hN₂)]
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
    rw [List.getD_eq_getElem _ 0 (by rwa [length_prodProj]), getElem_prodProj _ _ _ _ hσ]
    have hv₁ := hp₁ _ (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hσ))
    have hv₂ := hp₂ _ (Nat.mod_lt σ hWF₂.1)
    nlinarith
  · obtain ⟨e₁, he₁, he⟩ := List.mem_flatMap.1 he
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 he
    refine ⟨length_prodProj _ _ _, fun v hv => ?_⟩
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
        have hL := (mixedRadix_eq_iff (hWF₂.2.2 e₂' he₂').1 (hWF₂.2.2 e₂ he₂).1).1
          (Prod.mk.inj (h2.trans hEq.symm)).1
        have hR := (mixedRadix_eq_iff (hWF₂.2.2 e₂' he₂').2.1 (hWF₂.2.2 e₂ he₂).2.1).1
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
      mixedRadix_mod hr₂, List.getD_eq_getElem _ 0 (by rw [length_prodProj]; nlinarith),
      getElem_prodProj _ _ _ _ (by nlinarith), Nat.mul_add_div_of_lt _ hσ₂, mixedRadix_mod hσ₂,
      hsat₁ e₁ he₁, hsat₂ e₂ he₂]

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
    rw [List.getD_eq_getElem _ 0 (by rwa [length_prodProj]),
      getElem_prodProj _ _ _ _ (by rwa [← pow_succ])]
    refine Fin.lastCases (by simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, Nat.div_one, mixedRadix_mod hlt]) (fun j => ?_) i
    simp only [Fin.val_castSucc, show k + 1 - 1 - j.val = (k - 1 - j.val) + 1 by omega,
      pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div_of_lt _ hlt]
    exact hP (σ / G.leftAlphabet) (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) j

/-- Two-prover game associated to a well-formed projection game `G` with at least one edge. -/
noncomputable def toTwoProverGame (G : ProjGameInstance) (hWF : G.WellFormed)
    (he : 0 < G.edges.length) :
    TwoProverGame (Fin G.numLeft) (Fin G.numRight) (Fin G.leftAlphabet) (Fin G.rightAlphabet) :=
  have : Nonempty (Fin G.edges.length) := ⟨⟨0, he⟩⟩
  { questions := (Probability.PMF.uniformOfFintype (Fin G.edges.length)).map fun i =>
      (⟨G.edges[i].left, (hWF.2.2 _ (List.getElem_mem i.isLt)).1⟩,
       ⟨G.edges[i].right, (hWF.2.2 _ (List.getElem_mem i.isLt)).2.1⟩)
    accepts := fun x y a b =>
      ∃ e ∈ G.edges, e.left = x.val ∧ e.right = y.val ∧ e.proj.getD a.val 0 = b.val }

private theorem edge_eq_of_isSimple {G : ProjGameInstance} (hS : G.IsSimple)
    {e₁ e₂ : ProjEdge} (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (hl : e₁.left = e₂.left) (hr : e₁.right = e₂.right) : e₁ = e₂ := by
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 he₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.1 he₂
  have hij := (List.Nodup.getElem_inj_iff hS).1 (by simp [hl, hr] :
    (G.edges.map fun e => (e.left, e.right))[i₁]'(by simpa using hi₁) =
      (G.edges.map fun e => (e.left, e.right))[i₂]'(by simpa using hi₂))
  subst hij
  rfl

private theorem isProjectionGame_toTwoProverGame {G : ProjGameInstance}
    (hWF : G.WellFormed) (hS : G.IsSimple) (he : 0 < G.edges.length) :
    ParallelRepetition.IsProjectionGame (toTwoProverGame G hWF he) := by
  rintro x y a b₁ b₂ ⟨e₁, he₁, hl₁, hr₁, hp₁⟩ ⟨e₂, he₂, hl₂, hr₂, hp₂⟩
  cases edge_eq_of_isSimple hS he₁ he₂ (hl₁.trans hl₂.symm) (hr₁.trans hr₂.symm)
  exact Fin.ext (hp₁.symm.trans hp₂)

/-- The `TwoProverGame` value of `toTwoProverGame G` is bounded above by any `v` satisfying
`G.ValueLe v` whenever `G` is simple. -/
theorem toTwoProverGame_value_le {G : ProjGameInstance} {v : ℝ}
    (hWF : G.WellFormed) (hS : G.IsSimple) (he : 0 < G.edges.length) (hVal : G.ValueLe v) :
    (toTwoProverGame G hWF he).value ≤ v := by
  classical
  have hv0 : 0 ≤ v := by
    have h0 := hVal (fun _ => 0) (fun _ => 0) (fun _ _ => hWF.1) (fun _ _ => hWF.2.1)
    nlinarith [(Nat.cast_pos (α := ℝ)).2 he,
      Nat.cast_nonneg (α := ℝ) (G.edges.countP fun e => decide (e.proj.getD 0 0 = 0))]
  have : Nonempty (Fin G.edges.length) := ⟨⟨0, he⟩⟩
  refine Real.iSup_le (fun ha => Real.iSup_le (fun hb => ?_) hv0) hv0
  let φA : ℕ → ℕ := fun a => if h : a < G.numLeft then (ha ⟨a, h⟩).val else 0
  let φB : ℕ → ℕ := fun b => if h : b < G.numRight then (hb ⟨b, h⟩).val else 0
  rw [TwoProverGame.winProb, toTwoProverGame, PMF.toOuterMeasure_map_apply,
    Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fin,
    div_le_iff₀ (Nat.cast_pos.2 he)]
  refine (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)).trans
    ((List.countP_eq_card_filter_getElem G.edges _).symm ▸ hVal φA φB
      (fun a ha' => by simp only [φA, ha', ↓reduceDIte]; exact (ha _).isLt)
      (fun b hb' => by simp only [φB, hb', ↓reduceDIte]; exact (hb _).isLt))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq,
    decide_eq_true_eq] at hi ⊢
  obtain ⟨e, he_mem, hl, hr, hp⟩ := hi
  rw [edge_eq_of_isSimple hS he_mem (List.getElem_mem i.isLt) hl hr] at hp
  obtain ⟨hli, hri, -⟩ := hWF.2.2 _ (List.getElem_mem i.isLt)
  simpa only [φA, φB, hli, hri, ↓reduceDIte, Fin.getElem_fin] using hp

/-- **Answer-size-independent parallel repetition for `ProjGameInstance`**: reuses
`ParallelRepetition.proj_value_pow_le_of_value_le` (`Projection.lean`) to bound
`(powProjGame G k).ValueLe (Real.exp (-(ε ^ 2 * k / 3200)))`. -/
theorem powProjGame_valueLe {G : ProjGameInstance} {ε : ℝ}
    (hWF : G.WellFormed) (hS : G.IsSimple) (he : 0 < G.edges.length)
    (hε0 : 0 ≤ ε) (hVal : G.ValueLe (1 - ε)) (k : ℕ) :
    (powProjGame G k).ValueLe (Real.exp (-(ε ^ 2 * (k : ℝ) / 3200))) := by
  classical
  have : Nonempty (Fin G.leftAlphabet) := ⟨⟨0, hWF.1⟩⟩
  have : Nonempty (Fin G.rightAlphabet) := ⟨⟨0, hWF.2.1⟩⟩
  have : Nonempty (Fin G.edges.length) := ⟨⟨0, he⟩⟩
  intro φA φB hA _
  rw [powProjGame_numLeft, powProjGame_leftAlphabet] at hA
  have hwin := (((toTwoProverGame G hWF he).pow k).winProb_le_value
    (fun x i => ⟨(φA (encodeTuple G.numLeft fun r => (x r).val) /
      G.leftAlphabet ^ (k - 1 - i.val)) % G.leftAlphabet, Nat.mod_lt _ hWF.1⟩)
    (fun y i => ⟨(φB (encodeTuple G.numRight fun r => (y r).val) /
      G.rightAlphabet ^ (k - 1 - i.val)) % G.rightAlphabet, Nat.mod_lt _ hWF.2.1⟩)).trans
    (ParallelRepetition.proj_value_pow_le_of_value_le
      (isProjectionGame_toTwoProverGame hWF hS he) hε0 (toTwoProverGame_value_le hWF hS he hVal) k)
  rw [TwoProverGame.winProb, TwoProverGame.pow, toTwoProverGame, Probability.PMF.pi_map,
    Probability.PMF.pi_uniformOfFintype, PMF.map_comp, PMF.toOuterMeasure_map_apply,
    Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.2 he) k)] at hwin
  rw [powProjGame_edges_length, Nat.cast_pow, countP_powProjGame_eq]
  refine (Nat.cast_le.2 (Finset.card_le_card fun t ht => ?_)).trans hwin
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq,
    decide_eq_true_eq] at ht ⊢
  obtain ⟨hL, hR, hP⟩ := powEdge_spec hWF t
  refine fun i => ⟨G.edges[t i], List.getElem_mem _, rfl, rfl, ?_⟩
  have hdec := congrArg (fun v => (v / G.rightAlphabet ^ (k - 1 - i.val)) % G.rightAlphabet) ht
  rw [hP _ (hA _ (hL ▸ encodeTuple_lt fun r => (hWF.2.2 _ (List.getElem_mem _)).1)) i] at hdec
  simpa only [hL, hR, Function.comp_apply] using hdec

/-! ### Fuel-capped polynomial-time parallel repetition -/

/-- Predicate checking that all dimensions, edge count, endpoints, and projection entries of `G`
are at most `M`. -/
def projGameFits (G : ProjGameInstance) (M : ℕ) : Bool :=
  decide (G.numLeft ≤ M ∧ G.numRight ≤ M ∧ G.leftAlphabet ≤ M ∧ G.rightAlphabet ≤ M ∧
    G.edges.length ≤ M) &&
    G.edges.all fun e => decide (e.left ≤ M ∧ e.right ≤ M ∧ e.proj.length ≤ M) &&
      e.proj.all fun v => decide (v ≤ M)

/-- Defining equation for `projGameFits`. -/
theorem projGameFits_eq (G : ProjGameInstance) (M : ℕ) :
    projGameFits G M =
      (decide (G.numLeft ≤ M ∧ G.numRight ≤ M ∧ G.leftAlphabet ≤ M ∧ G.rightAlphabet ≤ M ∧
          G.edges.length ≤ M) &&
        G.edges.all fun e => decide (e.left ≤ M ∧ e.right ≤ M ∧ e.proj.length ≤ M) &&
          e.proj.all fun v => decide (v ≤ M)) := by rfl

/-- Fuel-capped mixed-radix product returning `prodProjGame G₁ G₂` when its dimensions and
entries fit within `M`, and `unitProjGame` otherwise. -/
def prodProjGameCapped (G₁ G₂ : ProjGameInstance) (M : ℕ) : ProjGameInstance :=
  let P := prodProjGame G₁ G₂
  if projGameFits P M then P else unitProjGame

/-- Defining equation for `prodProjGameCapped`. -/
theorem prodProjGameCapped_eq (G₁ G₂ : ProjGameInstance) (M : ℕ) :
    prodProjGameCapped G₁ G₂ M =
      if projGameFits (prodProjGame G₁ G₂) M then prodProjGame G₁ G₂ else unitProjGame := by rfl

/-- Fuel-capped `k`-fold parallel repetition of `G` under unary size cap `M`. -/
def powProjGameCapped (G : ProjGameInstance) (k M : ℕ) : ProjGameInstance :=
  (fun acc => prodProjGameCapped acc G M)^[k] unitProjGame

/-- Zero-round fuel-capped parallel repetition equals `unitProjGame`. -/
@[simp, scoped grind =]
theorem powProjGameCapped_zero (G : ProjGameInstance) (M : ℕ) :
    powProjGameCapped G 0 M = unitProjGame := by rfl

/-- Successor-round fuel-capped parallel repetition applies `prodProjGameCapped`. -/
@[simp, scoped grind =]
theorem powProjGameCapped_succ (G : ProjGameInstance) (k M : ℕ) :
    powProjGameCapped G (k + 1) M = prodProjGameCapped (powProjGameCapped G k M) G M :=
  Function.iterate_succ_apply' _ k _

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
    rw [powProjGame_numLeft] at hl; rw [powProjGame_numRight] at hr
    rw [powProjGame_leftAlphabet] at hpl; rw [powProjGame_rightAlphabet] at hpv
    have := hpow G.numLeft (by omega); have := hpow G.numRight (by omega)
    have := hpow G.leftAlphabet (by omega); have := hpow G.rightAlphabet (by omega)
    exact ⟨⟨by omega, by omega, by omega⟩, fun v hv => by have := hpv v hv; omega⟩
  have hgo : ∀ j ≤ k, powProjGameCapped G j M = powProjGame G j := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [powProjGameCapped_succ, ih (Nat.le_of_succ_le hj), prodProjGameCapped_eq,
        ← powProjGame_succ]
      simp only [hfit (j + 1) hj, ↓reduceIte]
  exact hgo k le_rfl

private theorem length_encList_le {α : Type*} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (hB : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 2) := by
  induction l with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    have hx := hB x (List.mem_cons_self ..)
    have hxs := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
    simp only [encList_cons, List.length_append, List.length_cons, length_delimit]
    nlinarith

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
      have hproj := length_encList_le encNat e.proj M fun v hv => (hnat v).trans (hpv v hv)
      have hlen : (encProjEdge e).length ≤ 4 * e.left + 2 * e.right +
          (encList encNat e.proj).length + 3 := by enc_len [encProjEdge_apply]
      nlinarith
    have hedgList := length_encList_le encProjEdge G.edges _ hedge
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

end Cslib.PCP
