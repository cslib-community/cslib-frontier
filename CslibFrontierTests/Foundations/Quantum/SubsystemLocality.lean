/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.GeometricLocality
import CslibFrontier.Foundations.Quantum.SubsystemCode
import CslibFrontier.Foundations.Quantum.SubsystemLocality
import Mathlib.Tactic.FinCases

/-!
# Client Witnesses for Geometric Locality, Subsystem Codes, and Subsystem Locality

Consolidated concrete finite-dimensional witnesses exercising `GeometricLocality`,
`SubsystemCode`, and `SubsystemLocality` on:
1. The `[[4, 2, 2]]` four-qubit CSS code embedded on 2D (`2 × 2`) and 1D (`1 × 4`) lattices and
   as a subsystem code (`toSubsystemCode`, `toLocalSubsystemCode`).
2. A 1D 0-local two-qubit stabilizer code witnessing non-empty `isCorrectable_toricBox` and
   `isBareCorrectable_toricBox`, plus the `n > ρ * L ^ D` branch of `tradeoff_nat_of_fixed_scale`.
3. The genuine non-stabilizer 2×2 Bacon–Shor `[[4, 1, 1, 2]]` subsystem code
   (`gauge ≠ stab`, `logicalDim > 0`, `HasDistance 2`, Bravyi–Terhal and Bravyi 2011 tradeoffs).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Quantum.SubsystemLocality

open Cslib.Quantum

example : openCoordDist (0 : Fin 5) (3 : Fin 5) = 3 := rfl

example : toricCoordDist 5 (0 : Fin 5) (4 : Fin 5) = 1 := rfl

/-- Exercising `tradeoff_nat_of_fixed_scale` in the non-small-distance branch when
`n > ρ * L ^ D` (`10 > 1 * 2 ^ 2`), witnessing removal of the redundant `hnL` hypothesis. -/
example :
    ¬ (10 ≤ 1 * 2 ^ 2) ∧
      1 ^ (2 - 1) * 5 ^ 1 ≤ (1 * (2 * 2 * 0 + 1)) ^ 1 * (8 ^ 1 * 1) ^ (2 - 1) * 10 ^ (2 - 1) :=
  ⟨by decide, tradeoff_nat_of_fixed_scale (D := 2) (L := 2) (r := 0) (ρ := 1) (n := 10) (k := 1)
    (d := 5) (e := 1) (c0 := 1) (cFix := 1) (by omega) (by omega) (by omega)
    (fun _ => by omega) (by omega) (fun _ _ hPL _ => by rw [pow_one]; omega)⟩

private def code422 : CSSCode 4 1 1 where
  hx _ _ := true
  hz _ _ := true
  orth _ _ := by decide

private lemma code422_hasDistance_two : code422.toStabilizerCode.HasDistance 2 := by
  rw [code422.toStabilizerCode_hasDistance_iff]
  have hpar : ∀ v : Fin 4 → Bool, v ≠ 0 → v ⬝ᵥ (fun _ => true) = false → 2 ≤ hammingNorm v := by
    decide
  refine ⟨fun z hz hn => hpar z (fun h => hn (h ▸ code422.stabX.zero_mem)) ?_,
    fun x hx hn => hpar x (fun h => hn (h ▸ code422.stabZ.zero_mem)) ?_⟩
  · rw [dotProduct_comm]
    exact Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mp hz 0
  · rw [dotProduct_comm]
    exact Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mp hx 0

private lemma code422_logicalDim_pos : 0 < code422.toStabilizerCode.logicalDim := by
  rw [code422.toStabilizerCode_logicalDim]
  have hle := code422.n_sub_mX_sub_mZ_le_logicalDim
  omega

/-- Embedding of the `[[4, 2, 2]]` stabilizer code onto the `2 × 2` grid (`r = 1`, `ρ = 1`). -/
private def code422Local2D : LocalStabilizerCode 2 2 1 1 4 :=
  LocalStabilizerCode.ofOpenBoundary code422.toStabilizerCode code422.pauliGenerators
    code422.toStabilizerCode_span_generators
    (fun q => ![⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩])
    (fun x => by
      have hcard : ∀ y : Fin 2 → Fin 2,
          (Finset.univ.filter fun q : Fin 4 =>
            (![⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩] : Fin 2 → Fin 2) = y).card ≤ 1 := by
        decide
      exact hcard x)
    (fun g _ u _ v _ => by
      have hdist : ∀ a b : Fin 4,
          openLinfDist
            (![⟨a.val / 2, by omega⟩, ⟨a.val % 2, by omega⟩] : Fin 2 → Fin 2)
            (![⟨b.val / 2, by omega⟩, ⟨b.val % 2, by omega⟩] : Fin 2 → Fin 2) ≤ 1 := by
        decide
      exact hdist u v)

/-- 2D Bravyi–Terhal and Bravyi–Poulin–Terhal witnesses on `code422Local2D`. -/
example :
    2 ≤ 2 * 1 * (1 + 1) * 2 ∧
      code422Local2D.code.logicalDim * 2 ^ 2 ≤ bptConst 2 1 1 * 4 ∧
      (code422Local2D.code.logicalDim : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ)) ≤
        ((1 * (2 * 2 * 1 + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ)) *
          ((192 * 2 * (2 - 1) * (1 + 1) ^ 2 : ℕ) : ℝ) * (4 : ℝ) :=
  ⟨bravyi_terhal_distance_bound_2d code422Local2D code422_logicalDim_pos code422_hasDistance_two,
    bpt_rate_distance_tradeoff_2d code422Local2D code422_hasDistance_two,
    bpt_rate_distance_tradeoff code422Local2D le_rfl code422_hasDistance_two⟩

/-- 1D embedding of `code422` (`L = 4`, `r = 3`, `ρ = 1`) exercising the 1D Bravyi–Terhal bound. -/
example :
    ∃ C : LocalStabilizerCode 1 4 3 1 4,
      0 < C.code.logicalDim ∧ C.code.HasDistance 2 ∧ 2 ≤ 2 * 1 * (3 + 1) := by
  let C : LocalStabilizerCode 1 4 3 1 4 :=
    LocalStabilizerCode.ofOpenBoundary code422.toStabilizerCode code422.pauliGenerators
      code422.toStabilizerCode_span_generators (fun q _ => q)
      (fun x => by
        have h : ∀ y : Fin 1 → Fin 4,
            (Finset.univ.filter fun q : Fin 4 => (fun _ : Fin 1 => q) = y).card ≤ 1 := by
          decide
        exact h x)
      (fun _ _ u _ v _ => by
        have h : ∀ a b : Fin 4, openLinfDist (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ≤ 3 := by
          decide
        exact h u v)
  exact ⟨C, code422_logicalDim_pos, code422_hasDistance_two,
    bravyi_terhal_distance_bound_1d C code422_logicalDim_pos code422_hasDistance_two⟩

/-- Non-empty `toricBox` witness for `isCorrectable_toricBox` on a 1D 0-local two-qubit
stabilizer code (`Z₀`, `Z₁` with `HasDistance 2`, `ρ = 1`, `r = 0`, `ℓ = 1`). -/
private theorem toricBox_correctability_witness :
    ∃ C : LocalStabilizerCode 1 2 0 1 2,
      (C.qubitsIn (toricBox (fun _ => (0 : Fin 2)) 1)).Nonempty ∧
      C.code.IsCorrectable (C.qubitsIn (toricBox (fun _ => (0 : Fin 2)) 1)) := by
  let g₀ : PauliVec 2 := (0, Pi.single 0 1)
  let g₁ : PauliVec 2 := (0, Pi.single 1 1)
  let G : Finset (PauliVec 2) := {g₀, g₁}
  let S : StabilizerCode 2 :=
    { stab := Submodule.span (ZMod 2) (G : Set (PauliVec 2))
      isotropic := fun p hp q hq => by
        refine Submodule.span_induction (p := fun p _ => pauliSymp p q = 0) ?_ ?_ ?_ ?_ hp
        · intro x hx
          refine Submodule.span_induction (p := fun q _ => pauliSymp x q = 0) ?_ ?_ ?_ ?_ hq
          · intro y hy
            simp only [G, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
          · exact pauliSymp_zero_right x
          · intro u w _ _ hu hw
            rw [pauliSymp_add_right, hu, hw, add_zero]
          · intro c u _ hu
            rw [pauliSymp_smul_right, hu, mul_zero]
        · exact pauliSymp_zero_left q
        · intro u w _ _ hu hw
          rw [pauliSymp_add_left, hu, hw, add_zero]
        · intro c u _ hu
          rw [pauliSymp_smul_left, hu, mul_zero] }
  have hD : S.HasDistance 2 := by
    intro p hpC hpnotS
    exfalso
    apply hpnotS
    have h0 : pauliSymp p g₀ = 0 := hpC g₀ (Submodule.subset_span (by simp [G]))
    have h1 : pauliSymp p g₁ = 0 := hpC g₁ (Submodule.subset_span (by simp [G]))
    have hp1 : p.fst = 0 := by
      have hdec : ∀ v : PauliVec 2, pauliSymp v g₀ = 0 → pauliSymp v g₁ = 0 → v.fst = 0 := by
        decide
      exact hdec p h0 h1
    have hcoeff : p = p.snd 0 • g₀ + p.snd 1 • g₁ := by
      refine Prod.ext (by ext j; simp [hp1, g₀, g₁]) (by ext j; fin_cases j <;> simp [g₀, g₁])
    rw [hcoeff]
    exact S.stab.add_mem (S.stab.smul_mem _ (Submodule.subset_span (by simp [G])))
      (S.stab.smul_mem _ (Submodule.subset_span (by simp [G])))
  let C : LocalStabilizerCode 1 2 0 1 2 :=
    LocalStabilizerCode.ofOpenBoundary S G rfl (fun q _ => q)
      (fun x => by
        have h : ∀ y : Fin 1 → Fin 2,
            (Finset.univ.filter fun q : Fin 2 => (fun _ : Fin 1 => q) = y).card ≤ 1 := by
          decide
        exact h x)
      (fun g hg u hu v hv => by
        simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl <;>
        · revert u v hu hv
          decide)
  have hne : (C.qubitsIn (toricBox (fun _ => (0 : Fin 2)) 1)).Nonempty :=
    ⟨0, by decide⟩
  exact ⟨C, hne, isCorrectable_toricBox C hD (fun _ => 0) 1 (by omega)⟩

private def bsX0 : PauliVec 4 := (![1, 1, 0, 0], 0)
private def bsX1 : PauliVec 4 := (![0, 0, 1, 1], 0)
private def bsZ0 : PauliVec 4 := (0, ![1, 0, 1, 0])
private def bsZ1 : PauliVec 4 := (0, ![0, 1, 0, 1])

private def baconShor4Gens : Finset (PauliVec 4) := {bsX0, bsX1, bsZ0, bsZ1}

private def baconShor4 : SubsystemCode 4 where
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
dimension law, even radical codimension, `HasDistance 2`, tight quantum Singleton bound, and
bare cleaning lemma on `{0}`. -/
private theorem baconShor4_subsystem_witness :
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

private def baconShor4Local2D : LocalSubsystemCode 2 2 1 1 4 :=
  LocalSubsystemCode.ofOpenBoundary baconShor4 baconShor4Gens rfl
    (fun q => ![⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩])
    (fun x => by
      have hcard : ∀ y : Fin 2 → Fin 2,
          (Finset.univ.filter fun q : Fin 4 =>
            (![⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩] : Fin 2 → Fin 2) = y).card ≤ 1 := by
        decide
      exact hcard x)
    (fun _ _ u _ v _ => by
      have hdist : ∀ a b : Fin 4,
          openLinfDist
            (![⟨a.val / 2, by omega⟩, ⟨a.val % 2, by omega⟩] : Fin 2 → Fin 2)
            (![⟨b.val / 2, by omega⟩, ⟨b.val % 2, by omega⟩] : Fin 2 → Fin 2) ≤ 1 := by
        decide
      exact hdist u v)

/-- 2D subsystem Bravyi–Terhal and Bravyi (2011) tradeoff witnesses on the non-stabilizer
2×2 Bacon–Shor local subsystem code. -/
example :
    0 < bravyiSubsystemConst 2 1 1 ∧
      2 ≤ 1 * (2 * 1 + 1) * 2 ^ (2 - 1) ∧
      baconShor4Local2D.code.logicalDim * 2 ≤ bravyiSubsystemConst 2 1 1 * 4 ∧
      (baconShor4Local2D.code.logicalDim : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / ((2 - 1 : ℕ) : ℝ)) ≤
        ((1 * (2 * 2 * 1 + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 - 1 : ℕ) : ℝ)) *
          ((8 * 2 * (1 + 1) : ℕ) : ℝ) * (4 : ℝ) := by
  have hBS := baconShor4_subsystem_witness
  have hk : 0 < baconShor4Local2D.code.logicalDim := hBS.2.1
  have hD : baconShor4Local2D.code.HasDistance 2 := hBS.2.2.2.2.1
  exact ⟨by dsimp [bravyiSubsystemConst]; omega,
    subsystem_bravyi_terhal_distance_bound baconShor4Local2D hk hD,
    bravyi_subsystem_tradeoff_2d baconShor4Local2D hD,
    bravyi_subsystem_tradeoff baconShor4Local2D le_rfl hD⟩

/-- Canonical stabilizer-to-subsystem embedding (`toLocalSubsystemCode`) and non-empty
`isBareCorrectable_toricBox` witness. -/
example :
    let sub422 := code422Local2D.toLocalSubsystemCode
    sub422.code.logicalDim = code422Local2D.code.logicalDim ∧
      ∃ C : LocalSubsystemCode 1 2 0 1 2,
        (C.qubitsIn (toricBox (fun _ => (0 : Fin 2)) 1)).Nonempty ∧
        C.code.IsBareCorrectable (C.qubitsIn (toricBox (fun _ => (0 : Fin 2)) 1)) := by
  intro sub422
  refine ⟨code422Local2D.code.toSubsystemCode_logicalDim, ?_⟩
  rcases toricBox_correctability_witness with ⟨C, hne, hcorr⟩
  refine ⟨C.toLocalSubsystemCode, hne, ?_⟩
  exact C.code.toSubsystemCode_isBareCorrectable_iff _ |>.mpr hcorr

end CslibFrontierTests.Foundations.Quantum.SubsystemLocality
