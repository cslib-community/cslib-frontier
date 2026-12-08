/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.SubsystemCode

/-!
# Client Witnesses for `SubsystemCode`

Concrete finite-dimensional witnesses exercising `Cslib.Quantum.SubsystemCode`:
1. The `[[4, 2, 2]]` stabilizer code embedded via `toSubsystemCode`.
2. The genuine non-stabilizer 4-qubit Bacon–Shor `[[4, 1, 1, 2]]` subsystem code
   (`gauge ≠ stab`, `logicalDim > 0`, `HasDistance 2`), exercising the exact dimension law,
   even-codimension radical theorem, bare and dressed cleaning lemmas, and quantum Singleton bound.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.SubsystemCode

open Cslib.Quantum

/-- The `[[4, 2, 2]]` four-qubit CSS code with all-ones `X` and `Z` checks. -/
def code422 : CSSCode 4 1 1 where
  hx _ _ := true
  hz _ _ := true
  orth _ _ := by decide

/-- The subsystem code obtained by embedding `code422.toStabilizerCode` preserves stabilizer
and logical dimension. -/
theorem code422_subsystem_witness :
    let sub := code422.toStabilizerCode.toSubsystemCode
    sub.stab = code422.toStabilizerCode.stab ∧
      sub.logicalDim = code422.toStabilizerCode.logicalDim := by
  intro sub
  exact ⟨code422.toStabilizerCode.toSubsystemCode_stab,
    code422.toStabilizerCode.toSubsystemCode_logicalDim⟩

private def bsX0 : PauliVec 4 := (![1, 1, 0, 0], 0)
private def bsX1 : PauliVec 4 := (![0, 0, 1, 1], 0)
private def bsZ0 : PauliVec 4 := (0, ![1, 0, 1, 0])
private def bsZ1 : PauliVec 4 := (0, ![0, 1, 0, 1])

/-- Generating set `{X₀X₁, X₂X₃, Z₀Z₂, Z₁Z₃}` of the 2×2 Bacon–Shor `[[4, 1, 1, 2]]` subsystem
code. -/
def baconShor4Gens : Finset (PauliVec 4) := {bsX0, bsX1, bsZ0, bsZ1}

/-- The 2×2 Bacon–Shor `[[4, 1, 1, 2]]` non-stabilizer subsystem code on 4 qubits. -/
@[expose] def baconShor4 : SubsystemCode 4 where
  gauge := Submodule.span (ZMod 2) (baconShor4Gens : Set (PauliVec 4))

private lemma bsX0_bsZ0_anticomm : pauliSymp bsX0 bsZ0 = 1 := by decide

private lemma baconShor4_stab_mem :
    (![1, 1, 1, 1], (0 : Fin 4 → ZMod 2)) ∈ baconShor4.stab ∧
      ((0 : Fin 4 → ZMod 2), ![1, 1, 1, 1]) ∈ baconShor4.stab := by
  have hXeq : (![1, 1, 1, 1], (0 : Fin 4 → ZMod 2)) = bsX0 + bsX1 := by decide
  have hZeq : ((0 : Fin 4 → ZMod 2), ![1, 1, 1, 1]) = bsZ0 + bsZ1 := by decide
  have hXmem : (![1, 1, 1, 1], (0 : Fin 4 → ZMod 2)) ∈ baconShor4.gauge := by
    rw [hXeq]
    exact baconShor4.gauge.add_mem
      (Submodule.subset_span (by simp [baconShor4Gens]))
      (Submodule.subset_span (by simp [baconShor4Gens]))
  have hZmem : ((0 : Fin 4 → ZMod 2), ![1, 1, 1, 1]) ∈ baconShor4.gauge := by
    rw [hZeq]
    exact baconShor4.gauge.add_mem
      (Submodule.subset_span (by simp [baconShor4Gens]))
      (Submodule.subset_span (by simp [baconShor4Gens]))
  have horth (s : PauliVec 4) (h0 : pauliSymp s bsX0 = 0) (h1 : pauliSymp s bsX1 = 0)
      (h2 : pauliSymp s bsZ0 = 0) (h3 : pauliSymp s bsZ1 = 0) : s ∈ sympOrth baconShor4.gauge := by
    intro q hq
    refine Submodule.span_induction (p := fun q _ => pauliSymp s q = 0) ?_ ?_ ?_ ?_ hq
    · intro g hg
      simp only [baconShor4Gens, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · exact pauliSymp_zero_right s
    · intro u w _ _ hu hw
      rw [pauliSymp_add_right, hu, hw, add_zero]
    · intro c u _ hu
      rw [pauliSymp_smul_right, hu, mul_zero]
  exact ⟨⟨hXmem, horth _ (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨hZmem, horth _ (by decide) (by decide) (by decide) (by decide)⟩⟩

private lemma baconShor4_hasDistance_two : baconShor4.HasDistance 2 := by
  intro p hpD hpnotG
  have hp0 : p ≠ 0 := fun h => hpnotG (h ▸ baconShor4.gauge.zero_mem)
  have hXeven : pauliSymp p ((0 : Fin 4 → ZMod 2), ![1, 1, 1, 1]) = 0 :=
    hpD _ baconShor4_stab_mem.2
  have hZeven : pauliSymp p (![1, 1, 1, 1], (0 : Fin 4 → ZMod 2)) = 0 :=
    hpD _ baconShor4_stab_mem.1
  have heven : ∀ v : Fin 4 → ZMod 2, v ≠ 0 → v 0 + v 1 + v 2 + v 3 = 0 →
      2 ≤ (Finset.univ.filter fun i : Fin 4 => v i ≠ 0).card := by
    decide
  by_cases hp1 : p.fst ≠ 0
  · have hsum : p.fst 0 + p.fst 1 + p.fst 2 + p.fst 3 = 0 := by
      simpa [pauliSymp, Fin.sum_univ_four, add_assoc] using hXeven
    exact (heven p.fst hp1 hsum).trans (Finset.card_le_card fun i hi =>
      mem_pauliSupp.mpr (Or.inl (Finset.mem_filter.mp hi).2))
  · push Not at hp1
    have hp2 : p.snd ≠ 0 := fun h2 => hp0 (Prod.ext hp1 h2)
    have hsum : p.snd 0 + p.snd 1 + p.snd 2 + p.snd 3 = 0 := by
      simpa [pauliSymp, Fin.sum_univ_four, add_assoc] using hZeven
    exact (heven p.snd hp2 hsum).trans (Finset.card_le_card fun i hi =>
      mem_pauliSupp.mpr (Or.inr (Finset.mem_filter.mp hi).2))

private lemma baconShor4_logicalDim_pos : 0 < baconShor4.logicalDim := by
  let lX : PauliVec 4 := (![1, 0, 1, 0], 0)
  have hlD : lX ∈ baconShor4.dressedLogical := by
    intro s hs
    have hinv : ∀ u ∈ baconShor4.gauge, u.snd 0 = u.snd 2 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx
        simp only [baconShor4Gens, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      · rfl
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro c a _ ha
        simp [ha]
    have h02 := hinv s hs.1
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    simp [pauliSymp, lX, Fin.sum_univ_four, h02, h2]
  have hlnotG : lX ∉ baconShor4.gauge := by
    intro hmem
    have hinv : ∀ u ∈ baconShor4.gauge, u.fst 0 = u.fst 1 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx
        simp only [baconShor4Gens, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      · rfl
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro c a _ ha
        simp [ha]
    have h01 := hinv lX hmem
    revert h01
    decide
  by_contra h0
  have hle : baconShor4.dressedLogical ≤ baconShor4.gauge := by
    have hdim := baconShor4.two_mul_logicalDim_add_finrank_gauge_add_finrank_stab
    have hdimD : Module.finrank (ZMod 2) baconShor4.dressedLogical +
        Module.finrank (ZMod 2) baconShor4.stab = 2 * 4 :=
      finrank_sympOrth_add_finrank baconShor4.stab
    have hle' : baconShor4.gauge ≤ baconShor4.dressedLogical := baconShor4.gauge_le_dressedLogical
    have hEq : baconShor4.gauge = baconShor4.dressedLogical :=
      Submodule.eq_of_le_of_finrank_eq hle' (by omega)
    exact hEq.ge
  exact hlnotG (hle hlD)

/-- Genuine non-stabilizer witness for `baconShor4`: `gauge ≠ stab`, `logicalDim > 0`, exact
dimension law, even radical codimension, `HasDistance 2`, tight quantum Singleton bound, and both
bare and dressed cleaning lemmas on `{0}`. -/
theorem baconShor4_subsystem_witness :
    baconShor4.gauge ≠ baconShor4.stab ∧
      0 < baconShor4.logicalDim ∧
      2 * baconShor4.logicalDim +
        Module.finrank (ZMod 2) baconShor4.gauge +
        Module.finrank (ZMod 2) baconShor4.stab = 2 * 4 ∧
      Even (Module.finrank (ZMod 2) baconShor4.gauge -
        Module.finrank (ZMod 2) baconShor4.stab) ∧
      baconShor4.HasDistance 2 ∧
      baconShor4.logicalDim + 2 * (2 - 1) ≤ 4 ∧
      (∀ p ∈ baconShor4.dressedLogical, ∃ g ∈ baconShor4.gauge,
        pauliSupp (p + g) ⊆ ({0} : Finset (Fin 4))ᶜ) := by
  have hne : baconShor4.gauge ≠ baconShor4.stab := fun h => by
    have hX0 : bsX0 ∈ baconShor4.gauge := Submodule.subset_span (by simp [baconShor4Gens])
    have hZ0 : bsZ0 ∈ baconShor4.gauge := Submodule.subset_span (by simp [baconShor4Gens])
    have hS : bsX0 ∈ baconShor4.stab := h ▸ hX0
    have h0 := hS.2 bsZ0 hZ0
    rw [bsX0_bsZ0_anticomm] at h0
    revert h0
    decide
  have hD := baconShor4_hasDistance_two
  have hk := baconShor4_logicalDim_pos
  have h0 : baconShor4.IsBareCorrectable {0} :=
    baconShor4.isBareCorrectable_of_isCorrectable
      (baconShor4.isCorrectable_of_card_lt hD (by decide))
  exact ⟨hne, hk, baconShor4.two_mul_logicalDim_add_finrank_gauge_add_finrank_stab,
    even_finrank_sub_radical baconShor4.gauge, hD, baconShor4.quantum_singleton_bound hk hD,
    fun _ hp => baconShor4.bare_cleaning_lemma h0 hp⟩

end CslibFrontierTests.Foundations.Quantum.SubsystemCode
