/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.GeometricLocality
import Mathlib.Tactic.FinCases

/-!
# Client Witnesses for `GeometricLocality`

Concrete finite-dimensional witnesses exercising `openCoordDist`, `toricCoordDist`,
`LocalStabilizerCode.ofOpenBoundary`, `bravyi_terhal_distance_bound`,
`bravyi_terhal_distance_bound_1d`, `bravyi_terhal_distance_bound_2d`, `isCorrectable_toricBox`,
`bpt_rate_distance_tradeoff_nat`, `bpt_rate_distance_tradeoff_2d`, and `bpt_rate_distance_tradeoff`
on the `[[4, 2, 2]]` code embedded on a `2 × 2` square lattice and a `1 × 4` chain, plus a 1D
single-site stabilizer code exercising hypercube correctability.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.GeometricLocality

open Cslib.Quantum

example : openCoordDist (0 : Fin 5) (3 : Fin 5) = 3 := rfl

example : toricCoordDist 5 (0 : Fin 5) (4 : Fin 5) = 1 := rfl

example : (Finset.univ.biUnion (toricWall1D 5 3 4 7)).card ≤ 4 * 7 := card_toricWallAll_le

/-- Exercising `tradeoff_nat_of_fixed_scale` in the non-small-distance branch when
`n > ρ * L ^ D` (`10 > 1 * 2 ^ 2`), witnessing removal of the redundant `hnL` hypothesis. -/
theorem tradeoff_nat_of_fixed_scale_without_site_cap :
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
def code422Local2D : LocalStabilizerCode 2 2 1 1 4 :=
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
theorem code422_2d_locality_witness :
    2 ≤ 2 * 1 * (1 + 1) * 2 ∧
      code422Local2D.code.logicalDim * 2 ^ 2 ≤ bptConst 2 1 1 * 4 ∧
      (code422Local2D.code.logicalDim : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ)) ≤
        ((1 * (2 * 2 * 1 + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ)) *
          ((192 * 2 * (2 - 1) * (1 + 1) ^ 2 : ℕ) : ℝ) * (4 : ℝ) :=
  ⟨bravyi_terhal_distance_bound_2d code422Local2D code422_logicalDim_pos code422_hasDistance_two,
    bpt_rate_distance_tradeoff_2d code422Local2D code422_hasDistance_two,
    bpt_rate_distance_tradeoff code422Local2D le_rfl code422_hasDistance_two⟩

/-- 1D embedding of `code422` (`L = 4`, `r = 3`, `ρ = 1`) exercising the 1D Bravyi–Terhal bound. -/
theorem code422_1d_distance_witness :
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
theorem toricBox_correctability_witness :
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

end CslibFrontierTests.Foundations.Quantum.GeometricLocality
