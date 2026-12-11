/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.SubsystemLocality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Client Witnesses for Geometric Locality, Subsystem Codes, and Subsystem Locality

Consolidated concrete finite-dimensional witnesses exercising `GeometricLocality`,
`SubsystemCode`, and `SubsystemLocality` on:
1. The `[[4, 2, 2]]` four-qubit CSS code embedded on 2D (`2 × 2`) and 1D (`1 × 4`) lattices and
   as a subsystem code (`toSubsystemCode`, `toLocalSubsystemCode`), with non-trivial correctability.
2. The parametric 2D `(m + 1) × (m + 1)` toric stabilizer code (`[[2 (m + 1)², 2, m + 1]]`) at
   `m = 30` (`L = 31`) directly exercising `isCorrectable_toricBox` on a non-degenerate
   (`logicalDim > 0`, `HasDistance 31`) local stabilizer code with a non-empty `toricBox`, plus
   the `n > ρ * L ^ D` branch of `tradeoff_nat_of_fixed_scale`.
3. The parametric 2D `m × m` non-stabilizer Bacon–Shor subsystem code (`gauge ≠ stab`,
   `logicalDim > 0`, `HasDistance m`), instantiated at `m = 2` (`[[4, 1, 1, 2]]`) for the exact
   dimension law, even radical codimension, subsystem quantum Singleton bound, bare cleaning,
   Bravyi–Terhal and Bravyi (2011) tradeoffs, and at `m = 16` (`[[256, 1, 225, 16]]`) directly
   exercising `isBareCorrectable_toricBox` on a non-empty `toricBox`.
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

/-! ### Shared symplectic and pigeonhole helpers -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide

private lemma mem_sympOrth_span_iff {n : ℕ} (G : Finset (PauliVec n)) (p : PauliVec n) :
    p ∈ sympOrth (Submodule.span (ZMod 2) (G : Set (PauliVec n))) ↔
      ∀ g ∈ G, pauliSymp p g = 0 := by
  refine ⟨fun hp g hg => hp g (Submodule.subset_span hg), fun h q hq => ?_⟩
  refine Submodule.span_induction (p := fun q _ => pauliSymp p q = 0) ?_ ?_ ?_ ?_ hq
  · intro g hg; exact h g hg
  · exact pauliSymp_zero_right p
  · intro u w _ _ hu hw; rw [pauliSymp_add_right, hu, hw, add_zero]
  · intro c u _ hu; rw [pauliSymp_smul_right, hu, mul_zero]

private lemma exists_zero_slice {n m : ℕ} {p : PauliVec n} (hwt : pauliVecWeight p < m)
    (f : Fin m → Fin m → Fin n) (hf : ∀ a a' b b', f a b = f a' b' → a = a')
    (proj : PauliVec n → Fin n → ZMod 2)
    (hproj : ∀ q, proj p q ≠ 0 → q ∈ pauliSupp p) :
    ∃ a : Fin m, ∀ b : Fin m, proj p (f a b) = 0 := by
  by_contra h
  push Not at h
  choose g hg using h
  have hinj : Function.Injective (fun a => f a (g a)) := fun _ _ heq => hf _ _ _ _ heq
  have hle : m ≤ pauliVecWeight p := by
    calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
      _ = ((Finset.univ : Finset (Fin m)).image fun a => f a (g a)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (pauliSupp p).card := Finset.card_le_card fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨a, _, rfl⟩
          exact hproj _ (hg a)
  omega

/-! ### 1. `[[4, 2, 2]]` local stabilizer code and `toLocalSubsystemCode` -/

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
    (fun _ _ u _ v _ => by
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

/-- Canonical stabilizer-to-subsystem embedding (`toLocalSubsystemCode`) on the non-degenerate
`[[4, 2, 2]]` code, witnessing preservation of `logicalDim`, non-trivial `{0}` correctability, and
non-correctability of `Finset.univ`. -/
example :
    let sub422 := code422Local2D.toLocalSubsystemCode
    sub422.code.logicalDim = code422Local2D.code.logicalDim ∧
      0 < sub422.code.logicalDim ∧
      code422Local2D.code.IsCorrectable {0} ∧
      sub422.code.IsBareCorrectable {0} ∧
      ¬ code422Local2D.code.IsCorrectable Finset.univ := by
  intro sub422
  have hdim : sub422.code.logicalDim = code422Local2D.code.logicalDim :=
    code422Local2D.code.toSubsystemCode_logicalDim
  have hcorr0 : code422Local2D.code.IsCorrectable {0} :=
    code422Local2D.code.isCorrectable_of_card_lt code422_hasDistance_two (by decide)
  have hnotUniv : ¬ code422Local2D.code.IsCorrectable Finset.univ := fun hall => by
    have hbare := (code422Local2D.code.toSubsystemCode_isBareCorrectable_iff _).mpr hall
    have hk0 := sub422.code.logicalDim_le_card_compl_of_isBareCorrectable hbare
    rw [Finset.compl_univ, Finset.card_empty, hdim] at hk0
    have hk : 0 < code422Local2D.code.logicalDim := code422_logicalDim_pos
    omega
  exact ⟨hdim, hdim ▸ code422_logicalDim_pos, hcorr0,
    (code422Local2D.code.toSubsystemCode_isBareCorrectable_iff _).mpr hcorr0, hnotUniv⟩

/-! ### 2. Parametric 2D `(m + 1) × (m + 1)` toric stabilizer code (`isCorrectable_toricBox`)

Any non-degenerate (`logicalDim > 0`) local stabilizer or subsystem code satisfying the hypercube
correctability hypothesis `ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d` on a non-empty
`toricBox` (`ℓ ≥ 1`) must have `D ≥ 2` (by `subsystem_bravyi_terhal_distance_bound`), `r ≥ 1`
(as `r = 0` decouples single sites of size `≤ ρ < d`, forcing `logicalDim = 0`), and therefore
`d > ρ * 5 * 3`. The 2D toric code (`ρ = 2`, `r = 1`, `k = 2`, `d = m + 1`) meets this at
`m = 30` (`L = 31`). -/

private def zmodToFin {m : ℕ} (a : ZMod (m + 1)) : Fin (m + 1) :=
  ⟨a.val, ZMod.val_lt a⟩

private lemma toricCoordDist_add_one {m : ℕ} (a : ZMod (m + 1)) :
    toricCoordDist (m + 1) (zmodToFin a) (zmodToFin (a + 1)) ≤ 1 := by
  have ha := ZMod.val_lt a
  have h1 : (a + 1).val = (a.val + 1) % (m + 1) := by
    rw [ZMod.val_add]
    have h1v : (1 : ZMod (m + 1)).val = 1 % (m + 1) := by
      simpa only [Nat.cast_one] using ZMod.val_natCast (n := m + 1) 1
    rw [h1v, Nat.add_mod_mod]
  unfold toricCoordDist openCoordDist zmodToFin
  dsimp only
  by_cases htop : a.val + 1 = m + 1
  · have h0 : (a + 1).val = 0 := by rw [h1, htop, Nat.mod_self]
    split_ifs <;> omega
  · have hs : (a + 1).val = a.val + 1 := by rw [h1, Nat.mod_eq_of_lt (by omega : a.val + 1 < m + 1)]
    split_ifs <;> omega

/-- Any `ZMod 2` 1-cycle `(h, v)` on `(ZMod (m + 1))²` having an empty `h`-column and an empty
`v`-row is the coboundary of a plaquette potential `p`. -/
private lemma toric_cycle_eq_boundary {m : ℕ}
    (h v : ZMod (m + 1) → ZMod (m + 1) → ZMod 2)
    (hcyc : ∀ i j, h i j + h i (j - 1) + v i j + v (i - 1) j = 0)
    (hj0 : ∃ j₀, ∀ i, h i j₀ = 0) (hi0 : ∃ i₀, ∀ j, v i₀ j = 0) :
    ∃ p : ZMod (m + 1) → ZMod (m + 1) → ZMod 2,
      (∀ i j, h i j = p i j + p (i - 1) j) ∧
      (∀ i j, v i j = p i j + p i (j - 1)) := by
  rcases hj0 with ⟨j₀, hj₀⟩
  rcases hi0 with ⟨i₀, hi₀⟩
  let p : ZMod (m + 1) → ZMod (m + 1) → ZMod 2 := fun a b =>
    ∑ s ∈ Finset.range (a - i₀).val, h (i₀ + ((s + 1 : ℕ) : ZMod (m + 1))) b
  have hcol : ∀ b : ZMod (m + 1), ∑ r : ZMod (m + 1), h r b = 0 := by
    have hstep : ∀ b, ∑ r, h r b = ∑ r, h r (b - 1) := fun b => by
      have htot : ∑ r, (h r b + h r (b - 1) + v r b + v (r - 1) b) = 0 :=
        Finset.sum_eq_zero fun r _ => hcyc r b
      simp only [Finset.sum_add_distrib] at htot
      have hv : ∑ r, v (r - 1) b = ∑ r, v r b :=
        Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ => rfl
      rw [hv, add_assoc, zmod2_add_self, add_zero] at htot
      exact zmod2_eq_of_add_eq_zero htot
    have hind : ∀ t : ℕ, ∑ r, h r (j₀ + (t : ZMod (m + 1))) = 0 := by
      intro t
      induction t with
      | zero =>
        simpa only [Nat.cast_zero, add_zero] using Finset.sum_eq_zero fun r _ => hj₀ r
      | succ t ih =>
        rw [Nat.cast_succ, ← add_assoc, hstep, add_sub_cancel_right, ih]
    intro b
    simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using hind (b - j₀).val
  refine ⟨p, fun a b => ?_, fun a b => ?_⟩
  · by_cases ha : a = i₀
    · subst a
      have hm1 : ((i₀ - 1) - i₀).val = m := by
        have hneg : (i₀ - 1) - i₀ = (m : ZMod (m + 1)) := by
          have h0 : (m : ZMod (m + 1)) + 1 = 0 := by
            rw [← Nat.cast_succ, ZMod.natCast_self]
          calc (i₀ - 1) - i₀ = (m : ZMod (m + 1)) - ((m : ZMod (m + 1)) + 1) := by ring
            _ = (m : ZMod (m + 1)) := by rw [h0, sub_zero]
        rw [hneg, ZMod.val_natCast_of_lt (Nat.lt_succ_self m)]
      have hbij : ∑ s ∈ Finset.range (m + 1), h (i₀ + (s : ZMod (m + 1))) b = 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun s => h (i₀ + (s : ZMod (m + 1))) b)]
        have heq : (∑ s : ZMod (m + 1), h (i₀ + (s.val : ZMod (m + 1))) b) =
            ∑ r : ZMod (m + 1), h r b :=
          Fintype.sum_equiv (Equiv.addLeft i₀) _ _ fun s => by
            change h (i₀ + (s.val : ZMod (m + 1))) b = h (i₀ + s) b
            rw [ZMod.natCast_zmod_val]
        change (∑ s : ZMod (m + 1), h (i₀ + (s.val : ZMod (m + 1))) b) = 0
        rw [heq, hcol]
      rw [Finset.sum_range_succ', Nat.cast_zero, add_zero] at hbij
      have hp0 : p i₀ b = 0 := by
        simp only [p, sub_self, ZMod.val_zero, Finset.range_zero, Finset.sum_empty]
      have hpm : p (i₀ - 1) b = ∑ s ∈ Finset.range m, h (i₀ + ((s + 1 : ℕ) : ZMod (m + 1))) b := by
        simp only [p, hm1]
      rw [hp0, zero_add, hpm]
      exact (zmod2_eq_of_add_eq_zero hbij).symm
    · have hpos : 0 < (a - i₀).val := by
        have hne : (a - i₀).val ≠ 0 := fun hv =>
          sub_ne_zero.mpr ha (by rw [← ZMod.natCast_zmod_val (a - i₀), hv, Nat.cast_zero])
        omega
      have hval : ((a - 1) - i₀).val = (a - i₀).val - 1 := by
        have hsub : (a - 1) - i₀ = (((a - i₀).val - 1 : ℕ) : ZMod (m + 1)) := by
          have hcast : (((a - i₀).val - 1 : ℕ) : ZMod (m + 1)) + 1 = a - i₀ := by
            rw [show (1 : ZMod (m + 1)) = ((1 : ℕ) : ZMod (m + 1)) from Nat.cast_one.symm,
              ← Nat.cast_add, Nat.sub_add_cancel hpos, ZMod.natCast_zmod_val]
          calc (a - 1) - i₀ = (a - i₀) - 1 := by ring
            _ = ((((a - i₀).val - 1 : ℕ) : ZMod (m + 1)) + 1) - 1 := by rw [hcast]
            _ = (((a - i₀).val - 1 : ℕ) : ZMod (m + 1)) := by ring
        rw [hsub, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (a - i₀); omega)]
      have hp_eq : p a b = p (a - 1) b + h a b := by
        simp only [p]
        conv_lhs => rw [show (a - i₀).val = ((a - 1) - i₀).val + 1 by omega]
        rw [Finset.sum_range_succ, hval, Nat.sub_add_cancel hpos, ZMod.natCast_zmod_val,
          add_sub_cancel]
      rw [hp_eq, add_comm (p (a - 1) b), add_assoc, zmod2_add_self, add_zero]
  · have htel : ∀ t : ℕ,
        ∑ s ∈ Finset.range t,
          (h (i₀ + ((s + 1 : ℕ) : ZMod (m + 1))) b +
            h (i₀ + ((s + 1 : ℕ) : ZMod (m + 1))) (b - 1)) =
          v (i₀ + (t : ZMod (m + 1))) b := by
      intro t
      induction t with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, hi₀]
      | succ t ih =>
        rw [Finset.sum_range_succ, ih]
        have hc := hcyc (i₀ + ((t + 1 : ℕ) : ZMod (m + 1))) b
        have hprev : i₀ + ((t + 1 : ℕ) : ZMod (m + 1)) - 1 = i₀ + (t : ZMod (m + 1)) := by
          rw [Nat.cast_succ]; ring
        rw [hprev] at hc
        have hadd : v (i₀ + (t : ZMod (m + 1))) b +
            (h (i₀ + ((t + 1 : ℕ) : ZMod (m + 1))) b +
              h (i₀ + ((t + 1 : ℕ) : ZMod (m + 1))) (b - 1)) +
            v (i₀ + ((t + 1 : ℕ) : ZMod (m + 1))) b = 0 := by
          calc _ = h (i₀ + ((t + 1 : ℕ) : ZMod (m + 1))) b +
                h (i₀ + ((t + 1 : ℕ) : ZMod (m + 1))) (b - 1) +
                v (i₀ + ((t + 1 : ℕ) : ZMod (m + 1))) b +
                v (i₀ + (t : ZMod (m + 1))) b := by ring
            _ = 0 := hc
        exact zmod2_eq_of_add_eq_zero hadd
    have hsum := htel (a - i₀).val
    rw [Finset.sum_add_distrib, ZMod.natCast_zmod_val, add_sub_cancel] at hsum
    exact hsum.symm

private def tcEquiv (m : ℕ) :
    (ZMod (m + 1) × ZMod (m + 1)) × Fin 2 ≃ Fin ((m + 1) * (m + 1) * 2) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

private def tcStar (m : ℕ) (i j : ZMod (m + 1)) : PauliVec ((m + 1) * (m + 1) * 2) :=
  (Pi.single (tcEquiv m ((i, j), 0)) 1 + Pi.single (tcEquiv m ((i, j - 1), 0)) 1 +
    Pi.single (tcEquiv m ((i, j), 1)) 1 + Pi.single (tcEquiv m ((i - 1, j), 1)) 1, 0)

private def tcPlaq (m : ℕ) (i j : ZMod (m + 1)) : PauliVec ((m + 1) * (m + 1) * 2) :=
  (0, Pi.single (tcEquiv m ((i, j), 0)) 1 + Pi.single (tcEquiv m ((i + 1, j), 0)) 1 +
    Pi.single (tcEquiv m ((i, j), 1)) 1 + Pi.single (tcEquiv m ((i, j + 1), 1)) 1)

private def toricCodeGens (m : ℕ) : Finset (PauliVec ((m + 1) * (m + 1) * 2)) :=
  (Finset.univ.image fun p : ZMod (m + 1) × ZMod (m + 1) => tcStar m p.1 p.2) ∪
    (Finset.univ.image fun p : ZMod (m + 1) × ZMod (m + 1) => tcPlaq m p.1 p.2)

private lemma pauliSymp_tcStar {m : ℕ} (p : PauliVec ((m + 1) * (m + 1) * 2)) (i j : ZMod (m + 1)) :
    pauliSymp p (tcStar m i j) =
      p.snd (tcEquiv m ((i, j), 0)) + p.snd (tcEquiv m ((i, j - 1), 0)) +
        p.snd (tcEquiv m ((i, j), 1)) + p.snd (tcEquiv m ((i - 1, j), 1)) := by
  unfold pauliSymp tcStar
  simp only [Pi.zero_apply, mul_zero, zero_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma pauliSymp_tcPlaq {m : ℕ} (p : PauliVec ((m + 1) * (m + 1) * 2)) (i j : ZMod (m + 1)) :
    pauliSymp p (tcPlaq m i j) =
      p.fst (tcEquiv m ((i, j), 0)) + p.fst (tcEquiv m ((i + 1, j), 0)) +
        p.fst (tcEquiv m ((i, j), 1)) + p.fst (tcEquiv m ((i, j + 1), 1)) := by
  unfold pauliSymp tcPlaq
  simp only [Pi.zero_apply, mul_zero, add_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma pauliSymp_tcStar_tcPlaq {m : ℕ} (i j a b : ZMod (m + 1)) :
    pauliSymp (tcStar m i j) (tcPlaq m a b) = 0 := by
  rw [pauliSymp_tcPlaq]
  have h1 : ∀ x y : ZMod (m + 1), (x + 1 = y) ↔ (x = y - 1) := fun _ _ => eq_sub_iff_add_eq.symm
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [tcStar, Pi.add_apply, Pi.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
    Fin.zero_ne_one, h10, and_false, and_true, ↓reduceIte, add_zero, h1]
  have hcomm : ∀ x y : ZMod (m + 1), (x = y) ↔ (y = x) := fun _ _ => eq_comm
  simp only [hcomm a i, hcomm b j, hcomm a (i - 1), hcomm b (j - 1)]
  set u1 : ZMod 2 := if i = a ∧ j = b then 1 else 0
  set u2 : ZMod 2 := if i = a ∧ j - 1 = b then 1 else 0
  set u3 : ZMod 2 := if i - 1 = a ∧ j = b then 1 else 0
  set u4 : ZMod 2 := if i - 1 = a ∧ j - 1 = b then 1 else 0
  calc (u1 + u2) + (u3 + u4) + (0 + u1 + u3) + (0 + u2 + u4)
      = (u1 + u2 + u3 + u4) + (u1 + u2 + u3 + u4) := by ring
    _ = 0 := zmod2_add_self _

private lemma tcStar_mem_gens (m : ℕ) (i j : ZMod (m + 1)) :
    tcStar m i j ∈ toricCodeGens m :=
  Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)

private lemma tcPlaq_mem_gens (m : ℕ) (i j : ZMod (m + 1)) :
    tcPlaq m i j ∈ toricCodeGens m :=
  Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)

private def toricCode (m : ℕ) : StabilizerCode ((m + 1) * (m + 1) * 2) where
  stab := Submodule.span (ZMod 2) (toricCodeGens m : Set (PauliVec ((m + 1) * (m + 1) * 2)))
  isotropic p hp :=
    (mem_sympOrth_span_iff (toricCodeGens m) p).mpr fun g₂ hg₂ => by
      rw [pauliSymp_comm]
      exact (mem_sympOrth_span_iff (toricCodeGens m) g₂).mpr (fun g₁ hg₁ => by
        rw [pauliSymp_comm]
        simp only [toricCodeGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and] at hg₁ hg₂
        rcases hg₁ with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩ <;>
          rcases hg₂ with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
        · simp only [pauliSymp, tcStar, Pi.zero_apply, mul_zero, zero_mul, add_zero,
            Finset.sum_const_zero]
        · exact pauliSymp_tcStar_tcPlaq i j a b
        · rw [pauliSymp_comm]; exact pauliSymp_tcStar_tcPlaq a b i j
        · simp only [pauliSymp, tcPlaq, Pi.zero_apply, mul_zero, zero_mul, add_zero,
            Finset.sum_const_zero]) p hp

private lemma toricCode_hasDistance (m : ℕ) : (toricCode m).HasDistance (m + 1) := by
  intro p hpC hpS
  by_contra hlt
  push Not at hlt
  have hstar : ∀ i j, p.snd (tcEquiv m ((i, j), 0)) + p.snd (tcEquiv m ((i, j - 1), 0)) +
      p.snd (tcEquiv m ((i, j), 1)) + p.snd (tcEquiv m ((i - 1, j), 1)) = 0 := fun i j => by
    rw [← pauliSymp_tcStar]
    exact hpC _ (Submodule.subset_span (tcStar_mem_gens m i j))
  have hplaq : ∀ i j, p.fst (tcEquiv m ((i, j), 0)) + p.fst (tcEquiv m ((i + 1, j), 0)) +
      p.fst (tcEquiv m ((i, j), 1)) + p.fst (tcEquiv m ((i, j + 1), 1)) = 0 := fun i j => by
    rw [← pauliSymp_tcPlaq]
    exact hpC _ (Submodule.subset_span (tcPlaq_mem_gens m i j))
  obtain ⟨cZ, hcZh, hcZv⟩ := toric_cycle_eq_boundary
    (fun i j => p.snd (tcEquiv m ((i, j), 0))) (fun i j => p.snd (tcEquiv m ((i, j), 1))) hstar
    (exists_zero_slice hlt (fun j i => tcEquiv m ((i, j), 0))
      (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj (Equiv.injective _ h)).1).2)
      (fun v => v.snd) (fun _ h => mem_pauliSupp.mpr (Or.inr h)))
    (exists_zero_slice hlt (fun i j => tcEquiv m ((i, j), 1))
      (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj (Equiv.injective _ h)).1).1)
      (fun v => v.snd) (fun _ h => mem_pauliSupp.mpr (Or.inr h)))
  obtain ⟨cX', hcXh', hcXv'⟩ := toric_cycle_eq_boundary
    (fun i j => p.fst (tcEquiv m ((-i, -j), 1))) (fun i j => p.fst (tcEquiv m ((-i, -j), 0)))
    (fun i j => by
      have h := hplaq (-i) (-j)
      have hi : -(i - 1) = -i + 1 := by ring
      have hj : -(j - 1) = -j + 1 := by ring
      rw [hi, hj]
      calc _ = p.fst (tcEquiv m ((-i, -j), 0)) + p.fst (tcEquiv m ((-i + 1, -j), 0)) +
            p.fst (tcEquiv m ((-i, -j), 1)) + p.fst (tcEquiv m ((-i, -j + 1), 1)) := by ring
        _ = 0 := h)
    (exists_zero_slice hlt (fun j i => tcEquiv m ((-i, -j), 1))
      (fun _ _ _ _ h => neg_inj.mp (Prod.mk.inj (Prod.mk.inj (Equiv.injective _ h)).1).2)
      (fun v => v.fst) (fun _ h => mem_pauliSupp.mpr (Or.inl h)))
    (exists_zero_slice hlt (fun i j => tcEquiv m ((-i, -j), 0))
      (fun _ _ _ _ h => neg_inj.mp (Prod.mk.inj (Prod.mk.inj (Equiv.injective _ h)).1).1)
      (fun v => v.fst) (fun _ h => mem_pauliSupp.mpr (Or.inl h)))
  let cX : ZMod (m + 1) → ZMod (m + 1) → ZMod 2 := fun i j => cX' (-i) (-j)
  have hpeq : p = (∑ r, ∑ s, cX r s • tcStar m r s) + (∑ r, ∑ s, cZ r s • tcPlaq m r s) := by
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
    · rw [← (tcEquiv m).apply_symm_apply q]
      rcases (tcEquiv m).symm q with ⟨⟨i, j⟩, b⟩
      simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, tcPlaq, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero, tcStar, Pi.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hs : ∀ x y : ZMod (m + 1), (x = y - 1) ↔ (y = x + 1) := fun _ _ =>
        ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
      fin_cases b
      · simp only [Fin.zero_eta, Fin.zero_ne_one, and_false, and_true, ↓reduceIte, add_zero,
          mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, hs, ite_and,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
          Finset.mem_univ]
        simpa only [cX, neg_neg, show -j - 1 = -(j + 1) by ring] using hcXv' (-i) (-j)
      · simp only [Fin.mk_one, h10, and_false, and_true, ↓reduceIte, zero_add,
          mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, hs, ite_and,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
          Finset.mem_univ]
        simpa only [cX, neg_neg, show -i - 1 = -(i + 1) by ring] using hcXh' (-i) (-j)
    · rw [← (tcEquiv m).apply_symm_apply q]
      rcases (tcEquiv m).symm q with ⟨⟨i, j⟩, b⟩
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, tcStar, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add, tcPlaq, Pi.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hp : ∀ x y : ZMod (m + 1), (x = y + 1) ↔ (y = x - 1) := fun _ _ =>
        ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
      fin_cases b
      · simp only [Fin.zero_eta, Fin.zero_ne_one, and_false, and_true, ↓reduceIte, add_zero,
          mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, hp, ite_and,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
          Finset.mem_univ]
        exact hcZh i j
      · simp only [Fin.mk_one, h10, and_false, and_true, ↓reduceIte, zero_add,
          mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, hp, ite_and,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
          Finset.mem_univ]
        exact hcZv i j
  exact hpS (hpeq ▸ (toricCode m).stab.add_mem
    (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
      (Submodule.subset_span (tcStar_mem_gens m r s)))
    (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
      (Submodule.subset_span (tcPlaq_mem_gens m r s))))

private lemma toricCode_logicalDim_pos (m : ℕ) : 0 < (toricCode m).logicalDim := by
  let lZ : PauliVec ((m + 1) * (m + 1) * 2) :=
    (0, fun q => if ((tcEquiv m).symm q).1.1 = 0 ∧ ((tcEquiv m).symm q).2 = 0 then 1 else 0)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlC : lZ ∈ (toricCode m).centralizer :=
    (mem_sympOrth_span_iff _ lZ).mpr fun g hg => by
      simp only [toricCodeGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
      rcases hg with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
      · rw [pauliSymp_tcStar]
        simp only [lZ, Equiv.symm_apply_apply, h10, and_false, and_true, ↓reduceIte,
          add_zero, zmod2_add_self]
      · rw [pauliSymp_tcPlaq]
        simp only [lZ, Pi.zero_apply, add_zero]
  have hlnotS : lZ ∉ (toricCode m).stab := fun hmem => by
    have hinv : ∀ s ∈ (toricCode m).stab, ∑ i : ZMod (m + 1), s.snd (tcEquiv m ((i, 0), 0)) = 0 :=
      fun s hs => by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
        · intro g hg
          simp only [Finset.mem_coe, toricCodeGens, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and] at hg
          rcases hg with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
          · simp only [tcStar, Pi.zero_apply, Finset.sum_const_zero]
          · simp only [tcPlaq, Pi.add_apply, Pi.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
              Fin.zero_ne_one, and_false, and_true, ↓reduceIte, add_zero, Finset.sum_add_distrib]
            by_cases hb : (0 : ZMod (m + 1)) = b
            · subst hb
              simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zmod2_add_self]
            · simp only [hb, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
        · simp only [Prod.snd_zero, Pi.zero_apply, Finset.sum_const_zero]
        · intro _ _ _ _ hu hw
          simp only [Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib, hu, hw, add_zero]
        · intro _ _ _ hu
          simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu, mul_zero]
    have hsum := hinv lZ hmem
    simp only [lZ, Equiv.symm_apply_apply, and_true, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hsum
    exact one_ne_zero hsum
  by_contra h0
  set N : ℕ := (m + 1) * (m + 1) * 2
  have hdimC : Module.finrank (ZMod 2) (toricCode m).centralizer +
      Module.finrank (ZMod 2) (toricCode m).stab = 2 * N :=
    finrank_sympOrth_add_finrank (toricCode m).stab
  have hle : (toricCode m).stab ≤ (toricCode m).centralizer :=
    fun p hp q hq => (toricCode m).isotropic p hp q hq
  have hle_rank := Submodule.finrank_mono hle
  have hld : (toricCode m).logicalDim = N - Module.finrank (ZMod 2) (toricCode m).stab := rfl
  exact hlnotS ((Submodule.eq_of_le_of_finrank_eq hle (by omega)) ▸ hlC)

private def toricCodeLocal2D (m : ℕ) :
    LocalStabilizerCode 2 (m + 1) 1 2 ((m + 1) * (m + 1) * 2) where
  code := toricCode m
  gens := toricCodeGens m
  span_gens := rfl
  pos q := ![zmodToFin ((tcEquiv m).symm q).1.1, zmodToFin ((tcEquiv m).symm q).1.2]
  site_cap x := by
    have hsub : (Finset.univ.filter fun q =>
        (![zmodToFin ((tcEquiv m).symm q).1.1, zmodToFin ((tcEquiv m).symm q).1.2] :
          Fin 2 → Fin (m + 1)) = x) ⊆
        {tcEquiv m ((x 0, x 1), 0), tcEquiv m ((x 0, x 1), 1)} := by
      intro q hq
      have hpos := (Finset.mem_filter.mp hq).2
      have h0 : ((tcEquiv m).symm q).1.1 = x 0 :=
        ZMod.val_injective (m + 1) (congrArg Fin.val (congrFun hpos 0))
      have h1 : ((tcEquiv m).symm q).1.2 = x 1 :=
        ZMod.val_injective (m + 1) (congrArg Fin.val (congrFun hpos 1))
      have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases h2 ((tcEquiv m).symm q).2 with hb | hb
      · left; exact (tcEquiv m).symm.injective (by
          rw [Equiv.symm_apply_apply]; exact Prod.ext (Prod.ext h0 h1) hb)
      · right; exact (tcEquiv m).symm.injective (by
          rw [Equiv.symm_apply_apply]; exact Prod.ext (Prod.ext h0 h1) hb)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  local_gens g hg u hu v hv := by
    have hpair : ∀ (a x y δ : ZMod (m + 1)),
        toricCoordDist (m + 1) (zmodToFin a) (zmodToFin (a + δ)) ≤ 1 →
        (x = a ∨ x = a + δ) → (y = a ∨ y = a + δ) →
        toricCoordDist (m + 1) (zmodToFin x) (zmodToFin y) ≤ 1 := by
      intro a x y δ hd hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp only [toricCoordDist_self, Nat.zero_le]
      · exact hd
      · rw [toricCoordDist_comm]; exact hd
      · simp only [toricCoordDist_self, Nat.zero_le]
    have hprev : ∀ a : ZMod (m + 1),
        toricCoordDist (m + 1) (zmodToFin a) (zmodToFin (a + (-1))) ≤ 1 := fun a => by
      rw [toricCoordDist_comm]
      have h := toricCoordDist_add_one (a + (-1))
      rwa [show a + (-1) + 1 = a by ring] at h
    simp only [toricCodeGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rw [toricLinfDist_le_iff]
    rcases hg with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
    · have hsupp : ∀ q ∈ pauliSupp (tcStar m a b),
          (((tcEquiv m).symm q).1.1 = a ∨ ((tcEquiv m).symm q).1.1 = a + (-1)) ∧
          (((tcEquiv m).symm q).1.2 = b ∨ ((tcEquiv m).symm q).1.2 = b + (-1)) := fun q hq => by
        rw [mem_pauliSupp] at hq
        simp only [tcStar, Pi.zero_apply, ne_eq, not_true_eq_false, or_false, Pi.add_apply,
          Pi.single_apply] at hq
        by_contra hnot
        apply hq
        have hne : ∀ r c d, (r = a ∨ r = a + (-1)) → (c = b ∨ c = b + (-1)) →
            q ≠ tcEquiv m ((r, c), d) := fun r c d hr hc hqeq =>
          hnot ⟨by rw [hqeq, Equiv.symm_apply_apply]; exact hr,
            by rw [hqeq, Equiv.symm_apply_apply]; exact hc⟩
        simp only [sub_eq_add_neg, hne a b 0 (Or.inl rfl) (Or.inl rfl),
          hne a (b + (-1)) 0 (Or.inl rfl) (Or.inr rfl),
          hne a b 1 (Or.inl rfl) (Or.inl rfl),
          hne (a + (-1)) b 1 (Or.inr rfl) (Or.inl rfl), ↓reduceIte, add_zero]
      intro k; fin_cases k
      · exact hpair a _ _ (-1) (hprev a) (hsupp u hu).1 (hsupp v hv).1
      · exact hpair b _ _ (-1) (hprev b) (hsupp u hu).2 (hsupp v hv).2
    · have hsupp : ∀ q ∈ pauliSupp (tcPlaq m a b),
          (((tcEquiv m).symm q).1.1 = a ∨ ((tcEquiv m).symm q).1.1 = a + 1) ∧
          (((tcEquiv m).symm q).1.2 = b ∨ ((tcEquiv m).symm q).1.2 = b + 1) := fun q hq => by
        rw [mem_pauliSupp] at hq
        simp only [tcPlaq, Pi.zero_apply, ne_eq, not_true_eq_false, false_or, Pi.add_apply,
          Pi.single_apply] at hq
        by_contra hnot
        apply hq
        have hne : ∀ r c d, (r = a ∨ r = a + 1) → (c = b ∨ c = b + 1) →
            q ≠ tcEquiv m ((r, c), d) := fun r c d hr hc hqeq =>
          hnot ⟨by rw [hqeq, Equiv.symm_apply_apply]; exact hr,
            by rw [hqeq, Equiv.symm_apply_apply]; exact hc⟩
        simp only [hne a b 0 (Or.inl rfl) (Or.inl rfl),
          hne (a + 1) b 0 (Or.inr rfl) (Or.inl rfl),
          hne a b 1 (Or.inl rfl) (Or.inl rfl),
          hne a (b + 1) 1 (Or.inl rfl) (Or.inr rfl), ↓reduceIte, add_zero]
      intro k; fin_cases k
      · exact hpair a _ _ 1 (toricCoordDist_add_one a) (hsupp u hu).1 (hsupp v hv).1
      · exact hpair b _ _ 1 (toricCoordDist_add_one b) (hsupp u hu).2 (hsupp v hv).2

/-- Non-degenerate `isCorrectable_toricBox` witness on the 2D `31 × 31` toric stabilizer code
(`logicalDim > 0`, `HasDistance 31`, `ρ = 2`, `r = 1`, `ℓ = 1`, `2 * 5 * 3 = 30 < 31`), with
non-empty `toricBox` and non-correctable `Finset.univ`. -/
example :
    let C := toricCodeLocal2D 30
    0 < C.code.logicalDim ∧
      C.code.HasDistance 31 ∧
      (C.qubitsIn (toricBox (fun _ => (0 : Fin 31)) 1)).Nonempty ∧
      C.code.IsCorrectable (C.qubitsIn (toricBox (fun _ => (0 : Fin 31)) 1)) ∧
      ¬ C.code.IsCorrectable Finset.univ := by
  intro C
  have hk : 0 < C.code.logicalDim := toricCode_logicalDim_pos 30
  have hD : C.code.HasDistance 31 := toricCode_hasDistance 30
  have hne : (C.qubitsIn (toricBox (fun _ => (0 : Fin 31)) 1)).Nonempty := by
    refine ⟨tcEquiv 30 ((0, 0), 0), ?_⟩
    rw [LocalStabilizerCode.mem_qubitsIn, toricBox, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    fin_cases i <;> simp [C, toricCodeLocal2D, zmodToFin, ZMod.val_zero]
  have hnotUniv : ¬ C.code.IsCorrectable Finset.univ := fun hall => by
    have hbare := (C.code.toSubsystemCode_isBareCorrectable_iff _).mpr hall
    have hk0 := C.code.toSubsystemCode.logicalDim_le_card_compl_of_isBareCorrectable hbare
    rw [Finset.compl_univ, Finset.card_empty, C.code.toSubsystemCode_logicalDim] at hk0
    omega
  exact ⟨hk, hD, hne, isCorrectable_toricBox C hD (fun _ => 0) 1 (by omega), hnotUniv⟩

/-! ### 3. Parametric 2D `m × m` Bacon–Shor subsystem code (`isBareCorrectable_toricBox`) -/

/-- Any zero-sum vector over `ZMod 2` is a linear combination of adjacent pairs. -/
private lemma zmod2_vec_eq_sum_adj {m : ℕ} (v : Fin m → ZMod 2) (hsum : ∑ j : Fin m, v j = 0) :
    ∀ j : Fin m,
      v j = ∑ k : Fin (m - 1),
        (∑ t ∈ Finset.univ.filter fun t : Fin m => t.val ≤ k.val, v t) *
          ((if j.val = k.val then (1 : ZMod 2) else 0) +
            (if j.val = k.val + 1 then (1 : ZMod 2) else 0)) := by
  intro j
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  let pref : ℕ → ZMod 2 := fun r => ∑ t ∈ Finset.univ.filter fun t : Fin m => t.val ≤ r, v t
  have hs1 : ∑ k : Fin (m - 1), (if j.val = k.val then pref k.val else 0) =
      if j.val < m - 1 then pref j.val else 0 := by
    split_ifs with hlt
    · rw [Finset.sum_eq_single ⟨j.val, hlt⟩]
      · simp only [↓reduceIte]
      · intro k _ hk
        have hne : j.val ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp only [hne, ↓reduceIte]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun k _ => by
        have hne : j.val ≠ k.val := by omega
        simp only [hne, ↓reduceIte]
  have hs2 : ∑ k : Fin (m - 1), (if j.val = k.val + 1 then pref k.val else 0) =
      if 0 < j.val then pref (j.val - 1) else 0 := by
    split_ifs with hpos
    · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · have htrue : (j.val = (⟨j.val - 1, by omega⟩ : Fin (m - 1)).val + 1) = True :=
          eq_true (by dsimp only; omega)
        simp only [htrue, ↓reduceIte]
      · intro k _ hk
        have hne : j.val ≠ k.val + 1 := fun h => hk (Fin.ext (by dsimp only; omega))
        simp only [hne, ↓reduceIte]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun k _ => by
        have hne : j.val ≠ k.val + 1 := by omega
        simp only [hne, ↓reduceIte]
  rw [hs1, hs2]
  have hj := j.isLt
  by_cases h0 : j.val = 0
  · have hnp : ¬ (0 < j.val) := by omega
    simp only [hnp, ↓reduceIte, add_zero]
    by_cases hlt : j.val < m - 1
    · simp only [hlt, ↓reduceIte]
      have hf : (Finset.univ.filter fun t : Fin m => t.val ≤ j.val) = {j} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      simp only [pref, hf, Finset.sum_singleton]
    · simp only [hlt, ↓reduceIte]
      have hfv : (Finset.univ : Finset (Fin m)) = {j} := by
        ext t
        have ht := t.isLt
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
        omega
      rw [hfv, Finset.sum_singleton] at hsum
      exact hsum
  · have hpos : 0 < j.val := by omega
    simp only [hpos, ↓reduceIte]
    have hsplit : pref j.val = pref (j.val - 1) + v j := by
      have hf : (Finset.univ.filter fun t : Fin m => t.val ≤ j.val) =
          insert j (Finset.univ.filter fun t : Fin m => t.val ≤ j.val - 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : j ∉ Finset.univ.filter fun t : Fin m => t.val ≤ j.val - 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp only [pref, hf, Finset.sum_insert hnot, add_comm]
    by_cases hlt : j.val < m - 1
    · simp only [hlt, ↓reduceIte]
      rw [hsplit, add_comm (pref (j.val - 1)), add_assoc, zmod2_add_self, add_zero]
    · simp only [hlt, ↓reduceIte, zero_add]
      have hall : pref j.val = 0 := by
        have hf : (Finset.univ.filter fun t : Fin m => t.val ≤ j.val) = Finset.univ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        simp only [pref, hf, hsum]
      rw [hall] at hsplit
      exact (zmod2_eq_of_add_eq_zero hsplit.symm).symm

private def bsXGen (m : ℕ) (i : Fin m) (j : Fin (m - 1)) : PauliVec (m * m) :=
  (Pi.single (finProdFinEquiv (i, ⟨j.val, by omega⟩)) 1 +
    Pi.single (finProdFinEquiv (i, ⟨j.val + 1, by omega⟩)) 1, 0)

private def bsZGen (m : ℕ) (i : Fin (m - 1)) (j : Fin m) : PauliVec (m * m) :=
  (0, Pi.single (finProdFinEquiv (⟨i.val, by omega⟩, j)) 1 +
    Pi.single (finProdFinEquiv (⟨i.val + 1, by omega⟩, j)) 1)

private def baconShorGens (m : ℕ) : Finset (PauliVec (m * m)) :=
  (Finset.univ.image fun p : Fin m × Fin (m - 1) => bsXGen m p.1 p.2) ∪
    (Finset.univ.image fun p : Fin (m - 1) × Fin m => bsZGen m p.1 p.2)

private def baconShor (m : ℕ) : SubsystemCode (m * m) where
  gauge := Submodule.span (ZMod 2) (baconShorGens m : Set (PauliVec (m * m)))

private lemma mem_baconShor_gauge_iff (m : ℕ) (p : PauliVec (m * m)) :
    p ∈ (baconShor m).gauge ↔
      (∀ i : Fin m, ∑ j : Fin m, p.fst (finProdFinEquiv (i, j)) = 0) ∧
      (∀ j : Fin m, ∑ i : Fin m, p.snd (finProdFinEquiv (i, j)) = 0) := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro g hg
      simp only [Finset.mem_coe, baconShorGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hg
      rcases hg with ⟨⟨i₀, j₀⟩, rfl⟩ | ⟨⟨i₀, j₀⟩, rfl⟩
      · refine ⟨fun i => ?_, fun _ => by simp only [bsXGen, Pi.zero_apply, Finset.sum_const_zero]⟩
        simp only [bsXGen, Pi.add_apply, Pi.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
          Finset.sum_add_distrib]
        by_cases hi : i = i₀
        · subst hi
          simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zmod2_add_self]
        · simp only [hi, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero]
      · refine ⟨fun _ => by simp only [bsZGen, Pi.zero_apply, Finset.sum_const_zero], fun j => ?_⟩
        simp only [bsZGen, Pi.add_apply, Pi.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
          Finset.sum_add_distrib]
        by_cases hj : j = j₀
        · subst hj
          simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zmod2_add_self]
        · simp only [hj, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
    · exact ⟨fun _ => by simp only [Prod.fst_zero, Pi.zero_apply, Finset.sum_const_zero],
        fun _ => by simp only [Prod.snd_zero, Pi.zero_apply, Finset.sum_const_zero]⟩
    · intro _ _ _ _ hu hw
      exact ⟨fun _ => by simp only [Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib, hu.1, hw.1,
          add_zero],
        fun _ => by simp only [Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib, hu.2, hw.2,
          add_zero]⟩
    · intro _ _ _ hu
      exact ⟨fun _ => by simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          hu.1, mul_zero],
        fun _ => by simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          hu.2, mul_zero]⟩
  · rintro ⟨hX, hZ⟩
    let cX : Fin m → Fin (m - 1) → ZMod 2 := fun i k =>
      ∑ t ∈ Finset.univ.filter fun t : Fin m => t.val ≤ k.val, p.fst (finProdFinEquiv (i, t))
    let cZ : Fin m → Fin (m - 1) → ZMod 2 := fun j k =>
      ∑ t ∈ Finset.univ.filter fun t : Fin m => t.val ≤ k.val, p.snd (finProdFinEquiv (t, j))
    have hpeq : p = (∑ i, ∑ k, cX i k • bsXGen m i k) + (∑ j, ∑ k, cZ j k • bsZGen m k j) := by
      refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
      · rw [← finProdFinEquiv.apply_symm_apply q]
        rcases finProdFinEquiv.symm q with ⟨i, j⟩
        simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, bsZGen, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero, bsXGen, Pi.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
        rw [Finset.sum_eq_single i]
        · simpa only [true_and, Fin.ext_iff] using
            zmod2_vec_eq_sum_adj (fun t => p.fst (finProdFinEquiv (i, t))) (hX i) j
        · intro r _ hr
          exact Finset.sum_eq_zero fun k _ => by
            simp only [hr.symm, false_and, ↓reduceIte, add_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      · rw [← finProdFinEquiv.apply_symm_apply q]
        rcases finProdFinEquiv.symm q with ⟨i, j⟩
        simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, bsXGen, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          zero_add, bsZGen, Pi.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
        rw [Finset.sum_eq_single j]
        · simpa only [and_true, Fin.ext_iff] using
            zmod2_vec_eq_sum_adj (fun t => p.snd (finProdFinEquiv (t, j))) (hZ j) i
        · intro c _ hc
          exact Finset.sum_eq_zero fun k _ => by
            simp only [hc.symm, and_false, ↓reduceIte, add_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
    exact hpeq ▸ (baconShor m).gauge.add_mem
      (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_union_left _
          (Finset.mem_image_of_mem (fun x : Fin m × Fin (m - 1) => bsXGen m x.1 x.2)
            (Finset.mem_univ (i, k))))))
      (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun x : Fin (m - 1) × Fin m => bsZGen m x.1 x.2)
            (Finset.mem_univ (k, j))))))

private lemma baconShor_stab_pairs (m : ℕ) (i₁ i₂ j₁ j₂ : Fin m) :
    ((0 : Fin (m * m) → ZMod 2),
      fun q => (if (finProdFinEquiv.symm q).1 = i₁ then 1 else 0) +
        (if (finProdFinEquiv.symm q).1 = i₂ then 1 else 0)) ∈ (baconShor m).stab ∧
    ((fun q => (if (finProdFinEquiv.symm q).2 = j₁ then 1 else 0) +
        (if (finProdFinEquiv.symm q).2 = j₂ then 1 else 0)),
      (0 : Fin (m * m) → ZMod 2)) ∈ (baconShor m).stab := by
  refine ⟨⟨(mem_baconShor_gauge_iff m _).mpr ⟨fun _ => Finset.sum_const_zero, fun _ => by
      simp only [Equiv.symm_apply_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, zmod2_add_self]⟩,
    (mem_sympOrth_span_iff _ _).mpr fun g hg => ?_⟩,
    ⟨(mem_baconShor_gauge_iff m _).mpr ⟨fun _ => by
      simp only [Equiv.symm_apply_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, zmod2_add_self],
      fun _ => Finset.sum_const_zero⟩,
    (mem_sympOrth_span_iff _ _).mpr fun g hg => ?_⟩⟩
  · simp only [baconShorGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · unfold pauliSymp bsXGen
      simp only [Pi.zero_apply, zero_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Equiv.symm_apply_apply, zmod2_add_self]
    · simp only [pauliSymp, bsZGen, Pi.zero_apply, zero_mul, mul_zero, add_zero,
        Finset.sum_const_zero]
  · simp only [baconShorGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · simp only [pauliSymp, bsXGen, Pi.zero_apply, zero_mul, mul_zero, add_zero,
        Finset.sum_const_zero]
    · unfold pauliSymp bsZGen
      simp only [Pi.zero_apply, add_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Equiv.symm_apply_apply, zmod2_add_self]

private lemma baconShor_hasDistance (m : ℕ) : (baconShor m).HasDistance m := by
  intro p hpD hpnotG
  by_contra hlt
  push Not at hlt
  have hnotBoth : ¬ ((∀ i : Fin m, ∑ j : Fin m, p.fst (finProdFinEquiv (i, j)) = 0) ∧
      (∀ j : Fin m, ∑ i : Fin m, p.snd (finProdFinEquiv (i, j)) = 0)) :=
    fun h => hpnotG ((mem_baconShor_gauge_iff m p).mpr h)
  rw [not_and_or, not_forall, not_forall] at hnotBoth
  rcases hnotBoth with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · obtain ⟨i, hi⟩ := exists_zero_slice hlt (fun a b => finProdFinEquiv (a, b))
      (fun _ _ _ _ h => (Prod.mk.inj (Equiv.injective _ h)).1)
      (fun v => v.fst) (fun _ h => mem_pauliSupp.mpr (Or.inl h))
    have hcomm := hpD _ (baconShor_stab_pairs m i₀ i i₀ i).1
    rw [pauliSymp, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right] at hcomm
    simp only [Pi.zero_apply, mul_zero, add_zero, Equiv.symm_apply_apply, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hcomm
    have h0 : ∑ j : Fin m, p.fst (finProdFinEquiv (i, j)) = 0 := Finset.sum_eq_zero fun j _ => hi j
    rw [h0, add_zero] at hcomm
    exact hi₀ hcomm
  · obtain ⟨j, hj⟩ := exists_zero_slice hlt (fun b a => finProdFinEquiv (a, b))
      (fun _ _ _ _ h => (Prod.mk.inj (Equiv.injective _ h)).2)
      (fun v => v.snd) (fun _ h => mem_pauliSupp.mpr (Or.inr h))
    have hcomm := hpD _ (baconShor_stab_pairs m j₀ j j₀ j).2
    rw [pauliSymp, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type] at hcomm
    simp only [Pi.zero_apply, mul_zero, zero_add, Equiv.symm_apply_apply, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hcomm
    have h0 : ∑ i : Fin m, p.snd (finProdFinEquiv (i, j)) = 0 := Finset.sum_eq_zero fun i _ => hj i
    rw [h0, add_zero] at hcomm
    exact hj₀ hcomm

private lemma baconShor_logicalDim_pos (m : ℕ) (hm : 0 < m) :
    0 < (baconShor m).logicalDim := by
  let z0 : Fin m := ⟨0, hm⟩
  let lX : PauliVec (m * m) := (fun q => if (finProdFinEquiv.symm q).2 = z0 then 1 else 0, 0)
  have hlD : lX ∈ (baconShor m).dressedLogical := fun s hs => by
    have hcol := ((mem_baconShor_gauge_iff m s).mp hs.1).2 z0
    rw [pauliSymp, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simpa only [lX, Pi.zero_apply, zero_mul, add_zero, Equiv.symm_apply_apply, ite_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hcol
  have hlnotG : lX ∉ (baconShor m).gauge := fun hmem => by
    have hrow := ((mem_baconShor_gauge_iff m lX).mp hmem).1 z0
    simp only [lX, Equiv.symm_apply_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow
    exact one_ne_zero hrow
  by_contra h0
  have hdim := (baconShor m).two_mul_logicalDim_add_finrank_gauge_add_finrank_stab
  have hdimD : Module.finrank (ZMod 2) (baconShor m).dressedLogical +
      Module.finrank (ZMod 2) (baconShor m).stab = 2 * (m * m) :=
    finrank_sympOrth_add_finrank (baconShor m).stab
  exact hlnotG ((Submodule.eq_of_le_of_finrank_eq
    (baconShor m).gauge_le_dressedLogical (by omega)).ge hlD)

private lemma baconShor_gauge_ne_stab (m : ℕ) (hm : 2 ≤ m) :
    (baconShor m).gauge ≠ (baconShor m).stab := fun h => by
  let gX := bsXGen m ⟨0, by omega⟩ ⟨0, by omega⟩
  let gZ := bsZGen m ⟨0, by omega⟩ ⟨0, by omega⟩
  have hX : gX ∈ (baconShor m).gauge := Submodule.subset_span (Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun x : Fin m × Fin (m - 1) => bsXGen m x.1 x.2)
      (Finset.mem_univ (⟨0, by omega⟩, ⟨0, by omega⟩))))
  have hZ : gZ ∈ (baconShor m).gauge := Submodule.subset_span (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun x : Fin (m - 1) × Fin m => bsZGen m x.1 x.2)
      (Finset.mem_univ (⟨0, by omega⟩, ⟨0, by omega⟩))))
  have hcomm : pauliSymp gX gZ = 0 := (h ▸ hX).2 gZ hZ
  have h1 : pauliSymp gX gZ = 1 := by
    unfold pauliSymp gX gZ bsXGen bsZGen
    simp only [Pi.zero_apply, add_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, Fin.ext_iff, zero_add, Nat.zero_ne_one,
      Nat.one_ne_zero, and_false, false_and, ↓reduceIte, add_zero]
  exact one_ne_zero (h1.symm.trans hcomm)

private lemma openCoordDist_le_one_of_pair {m : ℕ} {a b : Fin m} {k : ℕ}
    (ha : a.val = k ∨ a.val = k + 1) (hb : b.val = k ∨ b.val = k + 1) :
    openCoordDist a b ≤ 1 := by
  unfold openCoordDist; split_ifs <;> omega

private def baconShorLocal2D (m : ℕ) : LocalSubsystemCode 2 m 1 1 (m * m) :=
  LocalSubsystemCode.ofOpenBoundary (baconShor m) (baconShorGens m) rfl
    (fun q => ![(finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2])
    (fun x => by
      have hsub : (Finset.univ.filter fun q : Fin (m * m) =>
          (![(finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2] : Fin 2 → Fin m) = x) ⊆
          {finProdFinEquiv (x 0, x 1)} := by
        intro q hq
        have hpos := (Finset.mem_filter.mp hq).2
        rw [Finset.mem_singleton]
        exact finProdFinEquiv.symm.injective (by
          rw [Equiv.symm_apply_apply]; exact Prod.ext (congrFun hpos 0) (congrFun hpos 1))
      exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl]))
    (fun g hg u hu v hv => by
      simp only [baconShorGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
      refine Finset.sup_le fun k _ => ?_
      rcases hg with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
      · have hsupp : ∀ q ∈ pauliSupp (bsXGen m a b),
            (finProdFinEquiv.symm q).1 = a ∧
              ((finProdFinEquiv.symm q).2.val = b.val ∨
                (finProdFinEquiv.symm q).2.val = b.val + 1) := fun q hq => by
          rw [mem_pauliSupp] at hq
          simp only [bsXGen, Pi.zero_apply, ne_eq, not_true_eq_false, or_false, Pi.add_apply,
            Pi.single_apply] at hq
          by_contra hnot
          apply hq
          have h1 : q ≠ finProdFinEquiv (a, ⟨b.val, by omega⟩) := fun h =>
            hnot ⟨by rw [h, Equiv.symm_apply_apply], Or.inl (by rw [h, Equiv.symm_apply_apply])⟩
          have h2 : q ≠ finProdFinEquiv (a, ⟨b.val + 1, by omega⟩) := fun h =>
            hnot ⟨by rw [h, Equiv.symm_apply_apply], Or.inr (by rw [h, Equiv.symm_apply_apply])⟩
          simp only [h1, h2, ↓reduceIte, add_zero]
        fin_cases k
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, (hsupp u hu).1, (hsupp v hv).1,
            openCoordDist, le_refl, ↓reduceIte, Nat.sub_self, Nat.zero_le]
        · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] using
            openCoordDist_le_one_of_pair (hsupp u hu).2 (hsupp v hv).2
      · have hsupp : ∀ q ∈ pauliSupp (bsZGen m a b),
            ((finProdFinEquiv.symm q).1.val = a.val ∨
              (finProdFinEquiv.symm q).1.val = a.val + 1) ∧
              (finProdFinEquiv.symm q).2 = b := fun q hq => by
          rw [mem_pauliSupp] at hq
          simp only [bsZGen, Pi.zero_apply, ne_eq, not_true_eq_false, false_or, Pi.add_apply,
            Pi.single_apply] at hq
          by_contra hnot
          apply hq
          have h1 : q ≠ finProdFinEquiv (⟨a.val, by omega⟩, b) := fun h =>
            hnot ⟨Or.inl (by rw [h, Equiv.symm_apply_apply]), by rw [h, Equiv.symm_apply_apply]⟩
          have h2 : q ≠ finProdFinEquiv (⟨a.val + 1, by omega⟩, b) := fun h =>
            hnot ⟨Or.inr (by rw [h, Equiv.symm_apply_apply]), by rw [h, Equiv.symm_apply_apply]⟩
          simp only [h1, h2, ↓reduceIte, add_zero]
        fin_cases k
        · simpa only [Fin.zero_eta, Matrix.cons_val_zero] using
            openCoordDist_le_one_of_pair (hsupp u hu).1 (hsupp v hv).1
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, (hsupp u hu).2,
            (hsupp v hv).2, openCoordDist, le_refl, ↓reduceIte, Nat.sub_self, Nat.zero_le])

/-- Genuine non-stabilizer witness for the 2×2 Bacon–Shor `[[4, 1, 1, 2]]` code (`baconShor 2`):
`gauge ≠ stab`, `logicalDim > 0`, exact dimension law, even radical codimension, `HasDistance 2`,
subsystem quantum Singleton bound (`logicalDim + 2 * (d - 1) ≤ 4`, strictly loose here since
`k = 1`, `r_gauge = 1`, `1 + 2 = 3 < 4`), and bare cleaning lemma on `{0}`. -/
example :
    (baconShor 2).gauge ≠ (baconShor 2).stab ∧
      0 < (baconShor 2).logicalDim ∧
      2 * (baconShor 2).logicalDim +
        Module.finrank (ZMod 2) (baconShor 2).gauge +
        Module.finrank (ZMod 2) (baconShor 2).stab = 2 * 4 ∧
      Even (Module.finrank (ZMod 2) (baconShor 2).gauge -
        Module.finrank (ZMod 2) (baconShor 2).stab) ∧
      (baconShor 2).HasDistance 2 ∧
      (baconShor 2).logicalDim + 2 * (2 - 1) ≤ 4 ∧
      (∀ p ∈ (baconShor 2).dressedLogical, ∃ g ∈ (baconShor 2).gauge,
        pauliSupp (p + g) ⊆ ({0} : Finset (Fin 4))ᶜ) := by
  have hD : (baconShor 2).HasDistance 2 := baconShor_hasDistance 2
  have hk : 0 < (baconShor 2).logicalDim := baconShor_logicalDim_pos 2 (by omega)
  have h0 : (baconShor 2).IsBareCorrectable {0} :=
    (baconShor 2).isBareCorrectable_of_isCorrectable
      ((baconShor 2).isCorrectable_of_card_lt hD (by decide))
  exact ⟨baconShor_gauge_ne_stab 2 le_rfl, hk,
    (baconShor 2).two_mul_logicalDim_add_finrank_gauge_add_finrank_stab,
    even_finrank_sub_radical (baconShor 2).gauge, hD, (baconShor 2).quantum_singleton_bound hk hD,
    fun _ hp => (baconShor 2).bare_cleaning_lemma h0 hp⟩

/-- 2D subsystem Bravyi–Terhal and Bravyi (2011) tradeoff witnesses on the non-stabilizer
2×2 Bacon–Shor local subsystem code. -/
example :
    let C := baconShorLocal2D 2
    0 < bravyiSubsystemConst 2 1 1 ∧
      2 ≤ 1 * (2 * 1 + 1) * 2 ^ (2 - 1) ∧
      C.code.logicalDim * 2 ≤ bravyiSubsystemConst 2 1 1 * 4 ∧
      (C.code.logicalDim : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / ((2 - 1 : ℕ) : ℝ)) ≤
        ((1 * (2 * 2 * 1 + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 - 1 : ℕ) : ℝ)) *
          ((8 * 2 * (1 + 1) : ℕ) : ℝ) * (4 : ℝ) := by
  intro C
  have hk : 0 < C.code.logicalDim := baconShor_logicalDim_pos 2 (by omega)
  have hD : C.code.HasDistance 2 := baconShor_hasDistance 2
  exact ⟨by dsimp [bravyiSubsystemConst]; omega,
    subsystem_bravyi_terhal_distance_bound C hk hD,
    bravyi_subsystem_tradeoff_2d C hD,
    bravyi_subsystem_tradeoff C le_rfl hD⟩

/-- Direct non-degenerate `isBareCorrectable_toricBox` witness on the non-stabilizer 2D `16 × 16`
Bacon–Shor local subsystem code (`gauge ≠ stab`, `logicalDim > 0`, `HasDistance 16`, `ρ = 1`,
`r = 1`, `ℓ = 1`, `1 * 5 * 3 = 15 < 16`), with non-empty `toricBox` and non-bare-correctable
`Finset.univ`. -/
example :
    let C := baconShorLocal2D 16
    C.code.gauge ≠ C.code.stab ∧
      0 < C.code.logicalDim ∧
      C.code.HasDistance 16 ∧
      (C.qubitsIn (toricBox (fun _ => (0 : Fin 16)) 1)).Nonempty ∧
      C.code.IsBareCorrectable (C.qubitsIn (toricBox (fun _ => (0 : Fin 16)) 1)) ∧
      ¬ C.code.IsBareCorrectable Finset.univ := by
  intro C
  have hne_gs : C.code.gauge ≠ C.code.stab := baconShor_gauge_ne_stab 16 (by omega)
  have hk : 0 < C.code.logicalDim := baconShor_logicalDim_pos 16 (by omega)
  have hD : C.code.HasDistance 16 := baconShor_hasDistance 16
  have hne : (C.qubitsIn (toricBox (fun _ => (0 : Fin 16)) 1)).Nonempty := by
    refine ⟨finProdFinEquiv (0, 0), ?_⟩
    rw [LocalSubsystemCode.mem_qubitsIn, toricBox, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    fin_cases i <;> simp [C, baconShorLocal2D, LocalSubsystemCode.ofOpenBoundary]
  have hnotUniv : ¬ C.code.IsBareCorrectable Finset.univ := fun hall => by
    have hk0 := C.code.logicalDim_le_card_compl_of_isBareCorrectable hall
    rw [Finset.compl_univ, Finset.card_empty] at hk0
    omega
  exact ⟨hne_gs, hk, hD, hne, isBareCorrectable_toricBox C hD (fun _ => 0) 1 (by omega), hnotUniv⟩

end CslibFrontierTests.Foundations.Quantum.SubsystemLocality
