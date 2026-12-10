/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.RingTheory.VasconcelosKrullIntersectionAndArtinianStructure
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

assert_not_exists Real
assert_not_exists Complex
assert_not_exists CategoryTheory.Category

/-!
# Tests for Vasconcelos Inverses, Local Minimal Generators, Krull Intersection, & Artinian Rings

Concrete non-vacuous witnesses exercising every conjunct of all 5 public theorems in
`Cslib.RingTheory.VasconcelosKrullAndArtinian` across `ZMod 1`, `ZMod 6`, `ZMod 8`, `ZMod 9`,
`ZMod 72`, and `K[X] ⧸ (X ^ 2 * (X - 1) ^ 3)` over `ZMod 2`, `ZMod 3`, and `ℚ`, together with
`#print axioms` guards on all 5 public theorems.
-/

namespace Cslib.RingTheory.VasconcelosKrullAndArtinian.Tests

/-! ### 1. `vasconcelos_surjective_endomorphism_bijective` on `Fin 2 → ZMod 6` -/

example :
    let f : (Fin 2 → ZMod 6) →ₗ[ZMod 6] (Fin 2 → ZMod 6) :=
      { toFun := fun v => ![v 0 + 2 * v 1, 5 * v 1]
        map_add' := fun u v => by
          funext i; fin_cases i
          · change u 0 + v 0 + 2 * (u 1 + v 1) = (u 0 + 2 * u 1) + (v 0 + 2 * v 1)
            ring
          · change 5 * (u 1 + v 1) = 5 * u 1 + 5 * v 1
            ring
        map_smul' := fun r v => by
          funext i; fin_cases i
          · change r * v 0 + 2 * (r * v 1) = r * (v 0 + 2 * v 1)
            ring
          · change 5 * (r * v 1) = r * (5 * v 1)
            ring }
    Function.Injective f ∧ Function.Surjective f ∧
      ∃ q : Polynomial (ZMod 6),
        f.comp (Polynomial.aeval f q) = LinearMap.id ∧
          (Polynomial.aeval f q).comp f = LinearMap.id ∧
          f (Polynomial.aeval f q ![1, 3]) = ![1, 3] ∧
          Polynomial.aeval f q (f ![1, 3]) = ![1, 3] := by
  intro f
  have hsurj : Function.Surjective f := by
    intro w
    refine ⟨![w 0 + 2 * w 1, 5 * w 1], ?_⟩
    funext i; fin_cases i
    · change (w 0 + 2 * w 1) + 2 * (5 * w 1) = w 0
      have h12 : (2 : ZMod 6) + 2 * 5 = 0 := by decide
      calc
        (w 0 + 2 * w 1) + 2 * (5 * w 1) = w 0 + (2 + 2 * 5) * w 1 := by ring
        _ = w 0 := by rw [h12, zero_mul, add_zero]
    · change 5 * (5 * w 1) = w 1
      have h25 : (5 : ZMod 6) * 5 = 1 := by decide
      rw [← mul_assoc, h25, one_mul]
  obtain ⟨⟨hinj, hsurj'⟩, q, hfg, hgf⟩ := vasconcelos_surjective_endomorphism_bijective hsurj
  have hfg13 : f (Polynomial.aeval f q ![1, 3]) = ![1, 3] :=
    congrArg (fun L : (Fin 2 → ZMod 6) →ₗ[ZMod 6] (Fin 2 → ZMod 6) => L ![1, 3]) hfg
  have hgf13 : Polynomial.aeval f q (f ![1, 3]) = ![1, 3] :=
    congrArg (fun L : (Fin 2 → ZMod 6) →ₗ[ZMod 6] (Fin 2 → ZMod 6) => L ![1, 3]) hgf
  exact ⟨hinj, hsurj', q, hfg, hgf, hfg13, hgf13⟩

/-! ### 2. `nakayama_local_min_gen_eq_finrank` on `Fin 2 → ZMod 8` over `[IsLocalRing (ZMod 8)]` -/

example :
    ∃ (hLoc8 : IsLocalRing (ZMod 8)),
      letI : IsLocalRing (ZMod 8) := hLoc8
      let 𝔪 : Ideal (ZMod 8) := IsLocalRing.maximalIdeal (ZMod 8)
      let M := Fin 2 → ZMod 8
      let v' : Fin 2 → M := ![![1, 2], ![2, 1]]
      𝔪 = Ideal.span {(2 : ZMod 8)} ∧
        (Ideal.Quotient.mk 𝔪 (3 : ZMod 8) •
          Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule (ZMod 8) M)) (![1, 2] : M) =
          Submodule.Quotient.mk ((3 : ZMod 8) • (![1, 2] : M))) ∧
        Submodule.span (ZMod 8) (Set.range v') = ⊤ ∧
        Submodule.span (ZMod 8 ⧸ 𝔪)
          (Set.range (Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule (ZMod 8) M)) ∘ v')) = ⊤ ∧
        Module.finrank (ZMod 8 ⧸ 𝔪) (M ⧸ (𝔪 • (⊤ : Submodule (ZMod 8) M))) = 2 ∧
        (¬ ∃ v : Fin 1 → M, Submodule.span (ZMod 8) (Set.range v) = ⊤) ∧
        (∃ v : Fin (Module.finrank (ZMod 8 ⧸ 𝔪) (M ⧸ (𝔪 • (⊤ : Submodule (ZMod 8) M)))) → M,
          Submodule.span (ZMod 8) (Set.range v) = ⊤) := by
  have hLoc8 : IsLocalRing (ZMod 8) :=
    (artinian_structure_zmod72_and_poly_examples (ZMod 2)).left.right.right.right.right.left
  refine ⟨hLoc8, ?_⟩
  let : IsLocalRing (ZMod 8) := hLoc8
  let 𝔪 : Ideal (ZMod 8) := IsLocalRing.maximalIdeal (ZMod 8)
  let M := Fin 2 → ZMod 8
  let v' : Fin 2 → M := ![![1, 2], ![2, 1]]
  have hm_eq : 𝔪 = Ideal.span {(2 : ZMod 8)} := by
    refine (IsLocalRing.eq_maximalIdeal ?_).symm
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, ?_⟩
    · rw [Ideal.mem_span_singleton]
      rintro ⟨r, hr⟩
      have h4 : (4 : ZMod 8) * 1 = 4 * (2 * r) := congrArg ((4 : ZMod 8) * ·) hr
      have h8 : (4 : ZMod 8) * 2 = 0 := by decide
      rw [mul_one, ← mul_assoc, h8, zero_mul] at h4
      exact absurd h4 (by decide)
    · intro J x hle hx hxJ
      let q : ZMod 8 := (x.val / 2 : ℕ)
      have hdiv := Nat.div_add_mod x.val 2
      have hx_cast : ((2 * (x.val / 2) + x.val % 2 : ℕ) : ZMod 8) = x := by
        rw [hdiv, ZMod.natCast_zmod_val]
      have hmod_lt : x.val % 2 < 2 := Nat.mod_lt x.val (by omega)
      have hmod_ne0 : x.val % 2 ≠ 0 := by
        intro h0
        rw [h0, add_zero, Nat.cast_mul, Nat.cast_ofNat] at hx_cast
        exact hx (Ideal.mem_span_singleton.mpr ⟨q, hx_cast.symm⟩)
      have hmod1 : x.val % 2 = 1 := by omega
      rw [hmod1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hx_cast
      have hxq : 2 * q + 1 = x := hx_cast
      have h1 : (1 : ZMod 8) = x - 2 * q := by
        rw [← hxq]; ring
      rw [h1]
      exact J.sub_mem hxJ (hle (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩))
  obtain ⟨hspan_iff, hgen_d, hmin_d⟩ := nakayama_local_min_gen_eq_finrank (ZMod 8) M
  have hv'_top : Submodule.span (ZMod 8) (Set.range v') = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (5 * (x 0 - 2 * x 1)) • v' 0 + (5 * (x 1 - 2 * x 0)) • v' 1 := by
      funext i; fin_cases i
      · change x 0 = 5 * (x 0 - 2 * x 1) * 1 + 5 * (x 1 - 2 * x 0) * 2
        have h16 : (16 : ZMod 8) = 0 := by decide
        calc
          x 0 = x 0 - 16 * x 0 := by rw [h16, zero_mul, sub_zero]
          _ = 5 * (x 0 - 2 * x 1) * 1 + 5 * (x 1 - 2 * x 0) * 2 := by ring
      · change x 1 = 5 * (x 0 - 2 * x 1) * 2 + 5 * (x 1 - 2 * x 0) * 1
        have h16 : (16 : ZMod 8) = 0 := by decide
        calc
          x 1 = x 1 - 16 * x 1 := by rw [h16, zero_mul, sub_zero]
          _ = 5 * (x 0 - 2 * x 1) * 2 + 5 * (x 1 - 2 * x 0) * 1 := by ring
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hv'_res : Submodule.span (ZMod 8 ⧸ 𝔪)
      (Set.range (Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule (ZMod 8) M)) ∘ v')) = ⊤ :=
    (hspan_iff v').mp hv'_top
  have hv'_lift : Submodule.span (ZMod 8) (Set.range v') = ⊤ := (hspan_iff v').mpr hv'_res
  have hno1 : ¬ ∃ v : Fin 1 → M, Submodule.span (ZMod 8) (Set.range v) = ⊤ := by
    rintro ⟨v, hv⟩
    have h10 : (![1, 0] : M) ∈ Submodule.span (ZMod 8) (Set.range v) := by rw [hv]; trivial
    have h01 : (![0, 1] : M) ∈ Submodule.span (ZMod 8) (Set.range v) := by rw [hv]; trivial
    obtain ⟨c1, hc1⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 8)).mp h10
    obtain ⟨c2, hc2⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 8)).mp h01
    have ha0 : c1 0 * v 0 0 = 1 := by
      have h := congrFun hc1 0
      rwa [Fin.sum_univ_one] at h
    have ha1 : c1 0 * v 0 1 = 0 := by
      have h := congrFun hc1 1
      rwa [Fin.sum_univ_one] at h
    have hb1 : c2 0 * v 0 1 = 1 := by
      have h := congrFun hc2 1
      rwa [Fin.sum_univ_one] at h
    have hc10 : c1 0 = 0 := by
      calc
        c1 0 = c1 0 * (c2 0 * v 0 1) := by rw [hb1, mul_one]
        _ = c2 0 * (c1 0 * v 0 1) := by ring
        _ = 0 := by rw [ha1, mul_zero]
    rw [hc10, zero_mul] at ha0
    exact absurd ha0 (by decide)
  have hno0 : ¬ ∃ v : Fin 0 → M, Submodule.span (ZMod 8) (Set.range v) = ⊤ := by
    rintro ⟨v, hv⟩
    have h10 : (![1, 0] : M) ∈ Submodule.span (ZMod 8) (Set.range v) := by rw [hv]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 8)).mp h10
    have h01 : (0 : ZMod 8) = 1 := by
      have h := congrFun hc 0
      rwa [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact absurd h01 (by decide)
  have hfin2 : Module.finrank (ZMod 8 ⧸ 𝔪) (M ⧸ (𝔪 • (⊤ : Submodule (ZMod 8) M))) = 2 := by
    have hle2 : Module.finrank (ZMod 8 ⧸ 𝔪) (M ⧸ (𝔪 • (⊤ : Submodule (ZMod 8) M))) ≤ 2 :=
      hmin_d 2 ⟨v', hv'_lift⟩
    by_contra hne2
    have hlt2 : Module.finrank (ZMod 8 ⧸ 𝔪) (M ⧸ (𝔪 • (⊤ : Submodule (ZMod 8) M))) < 2 := by omega
    obtain ⟨w, hw⟩ := hgen_d
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt2) with h1 | h0
    · exact hno1 ⟨fun i => w (Fin.cast h1.symm i), by
        convert hw using 2; ext x; constructor <;> rintro ⟨i, rfl⟩
        · exact ⟨Fin.cast h1.symm i, rfl⟩
        · exact ⟨Fin.cast h1 i, congrArg w (Fin.ext rfl)⟩⟩
    · have h0' :
          Module.finrank (ZMod 8 ⧸ 𝔪) (M ⧸ (𝔪 • (⊤ : Submodule (ZMod 8) M))) = 0 := by omega
      exact hno0 ⟨fun i => w (Fin.cast h0'.symm i), by
        convert hw using 2; ext x; constructor <;> rintro ⟨i, rfl⟩
        · exact ⟨Fin.cast h0'.symm i, rfl⟩
        · exact ⟨Fin.cast h0' i, congrArg w (Fin.ext rfl)⟩⟩
  exact ⟨hm_eq, Module.Quotient.mk_smul_mk M 𝔪 3 ![1, 2], hv'_lift, hv'_res, hfin2, hno1, hgen_d⟩

/-! ### 3. `krull_module_intersection_eq` on `ZMod 6 × ZMod 6` -/

example :
    let I6 : Ideal (ZMod 6) := Ideal.span {(2 : ZMod 6)}
    let M := ZMod 6 × ZMod 6
    let E : Submodule (ZMod 6) M := ⨅ n : ℕ, I6 ^ n • (⊤ : Submodule (ZMod 6) M)
    (((2 : ZMod 6), (4 : ZMod 6)) ∈ E) ∧
      (((3 : ZMod 6), (0 : ZMod 6)) ∉ E) ∧
      (E ≠ ⊥ ∧ E ≠ ⊤) ∧
      ∃ a : ZMod 6, a ∈ I6 ∧
        (∀ m : M, m ∈ E ↔ (1 - a) • m = 0) ∧
        (1 - a) • ((2 : ZMod 6), (4 : ZMod 6)) = 0 ∧
        (1 - a) • ((3 : ZMod 6), (0 : ZMod 6)) ≠ 0 := by
  intro I6 M E
  obtain ⟨hset, a, haI, hunif⟩ := krull_module_intersection_eq (M := M) I6
  have h24_mem : ((2 : ZMod 6), (4 : ZMod 6)) ∈ E := by
    change ((2 : ZMod 6), (4 : ZMod 6)) ∈ (E : Set M)
    rw [hset]
    exact ⟨4, Ideal.mem_span_singleton.mpr ⟨2, by decide⟩, Prod.ext (by decide) (by decide)⟩
  have h30_notMem : ((3 : ZMod 6), (0 : ZMod 6)) ∉ E := by
    intro hmem
    change ((3 : ZMod 6), (0 : ZMod 6)) ∈ (E : Set M) at hmem
    rw [hset] at hmem
    obtain ⟨b, hbI, hb0⟩ := hmem
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hbI
    have hfst : (1 - 2 * r) * (3 : ZMod 6) = 0 := congrArg Prod.fst hb0
    fin_cases r <;> exact absurd hfst (by decide)
  have hne_bot : E ≠ ⊥ := fun hbot => by
    have h0 : ((2 : ZMod 6), (4 : ZMod 6)) = 0 :=
      (Submodule.mem_bot (ZMod 6)).mp (hbot ▸ h24_mem)
    exact absurd (congrArg Prod.fst h0) (by decide)
  have hne_top : E ≠ ⊤ := fun htop => h30_notMem (htop ▸ Submodule.mem_top)
  have ha24 : (1 - a) • ((2 : ZMod 6), (4 : ZMod 6)) = 0 := (hunif (2, 4)).mp h24_mem
  have ha30 : (1 - a) • ((3 : ZMod 6), (0 : ZMod 6)) ≠ 0 :=
    fun h0 => h30_notMem ((hunif (3, 0)).mpr h0)
  exact ⟨h24_mem, h30_notMem, ⟨hne_bot, hne_top⟩, a, haI, hunif, ha24, ha30⟩

/-! ### 4. `artinian_structure_crt_local_decomp` on nontrivial `ZMod 72` (`s = 2`) & `ZMod 1` -/

example :
    ∃ (hArt72 : IsArtinianRing (ZMod 72)),
      letI : IsArtinianRing (ZMod 72) := hArt72
      ∃ (s k : ℕ) (𝔪 : Fin s → Ideal (ZMod 72))
        (e : ZMod 72 ≃+* (∀ i : Fin s, ZMod 72 ⧸ (𝔪 i ^ k))),
        s = 2 ∧
          1 ≤ k ∧
          Function.Injective 𝔪 ∧
          Set.range 𝔪 = {M : Ideal (ZMod 72) | M.IsMaximal} ∧
          (s = 0 ↔ Subsingleton (ZMod 72)) ∧
          Ring.jacobson (ZMod 72) ^ k = ⊥ ∧
          nilradical (ZMod 72) ^ k = ⊥ ∧
          (∀ i : Fin s,
            IsArtinianRing (ZMod 72 ⧸ (𝔪 i ^ k)) ∧
              IsLocalRing (ZMod 72 ⧸ (𝔪 i ^ k)) ∧
              Nontrivial (ZMod 72 ⧸ (𝔪 i ^ k))) ∧
          (∃ i₂ i₃ : Fin s, i₂ ≠ i₃ ∧
            𝔪 i₂ = Ideal.span {(2 : ZMod 72)} ∧
            𝔪 i₃ = Ideal.span {(3 : ZMod 72)} ∧
            e 17 i₂ = Ideal.Quotient.mk (𝔪 i₂ ^ k) 17 ∧
            e 17 i₃ = Ideal.Quotient.mk (𝔪 i₃ ^ k) 17) ∧
          e 17 ≠ e 0 := by
  have hArt72 : IsArtinianRing (ZMod 72) :=
    (artinian_structure_zmod72_and_poly_examples (ZMod 2)).left.right.left
  refine ⟨hArt72, ?_⟩
  let : IsArtinianRing (ZMod 72) := hArt72
  obtain ⟨s, k, 𝔪, e, hk1, h𝔪_inj, hrange, hs0, hJacNil, hNilNil, hfactors, heval⟩ :=
    artinian_structure_crt_local_decomp (ZMod 72)
  have hmax2 : (Ideal.span {(2 : ZMod 72)}).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, ?_⟩
    · rw [Ideal.mem_span_singleton]
      rintro ⟨r, hr⟩
      have h36 : (36 : ZMod 72) * 1 = 36 * (2 * r) := congrArg ((36 : ZMod 72) * ·) hr
      have h72 : (36 : ZMod 72) * 2 = 0 := by decide
      rw [mul_one, ← mul_assoc, h72, zero_mul] at h36
      exact absurd h36 (by decide)
    · intro J x hle hx hxJ
      let q : ZMod 72 := (x.val / 2 : ℕ)
      have hdiv := Nat.div_add_mod x.val 2
      have hx_cast : ((2 * (x.val / 2) + x.val % 2 : ℕ) : ZMod 72) = x := by
        rw [hdiv, ZMod.natCast_zmod_val]
      have hmod_lt : x.val % 2 < 2 := Nat.mod_lt x.val (by omega)
      have hmod_ne0 : x.val % 2 ≠ 0 := by
        intro h0
        rw [h0, add_zero, Nat.cast_mul, Nat.cast_ofNat] at hx_cast
        exact hx (Ideal.mem_span_singleton.mpr ⟨q, hx_cast.symm⟩)
      have hmod1 : x.val % 2 = 1 := by omega
      rw [hmod1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hx_cast
      have hxq : 2 * q + 1 = x := hx_cast
      have h1 : (1 : ZMod 72) = x - 2 * q := by
        rw [← hxq]; ring
      rw [h1]
      exact J.sub_mem hxJ (hle (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩))
  have hmax3 : (Ideal.span {(3 : ZMod 72)}).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, ?_⟩
    · rw [Ideal.mem_span_singleton]
      rintro ⟨r, hr⟩
      have h24 : (24 : ZMod 72) * 1 = 24 * (3 * r) := congrArg ((24 : ZMod 72) * ·) hr
      have h72 : (24 : ZMod 72) * 3 = 0 := by decide
      rw [mul_one, ← mul_assoc, h72, zero_mul] at h24
      exact absurd h24 (by decide)
    · intro J x hle hx hxJ
      let q : ZMod 72 := (x.val / 3 : ℕ)
      have hdiv := Nat.div_add_mod x.val 3
      have hx_cast : ((3 * (x.val / 3) + x.val % 3 : ℕ) : ZMod 72) = x := by
        rw [hdiv, ZMod.natCast_zmod_val]
      have hmod_lt : x.val % 3 < 3 := Nat.mod_lt x.val (by omega)
      have hmod_ne0 : x.val % 3 ≠ 0 := by
        intro h0
        rw [h0, add_zero, Nat.cast_mul, Nat.cast_ofNat] at hx_cast
        exact hx (Ideal.mem_span_singleton.mpr ⟨q, hx_cast.symm⟩)
      rcases (show x.val % 3 = 1 ∨ x.val % 3 = 2 by omega) with h1 | h2
      · rw [h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hx_cast
        have hxq : 3 * q + 1 = x := hx_cast
        have heq1 : (1 : ZMod 72) = x - 3 * q := by
          rw [← hxq]; ring
        rw [heq1]
        exact J.sub_mem hxJ (hle (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩))
      · rw [h2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hx_cast
        have hxq : 3 * q + 2 = x := hx_cast
        have heq1 : (1 : ZMod 72) = 2 * x - 3 * (2 * q + 1) := by
          rw [← hxq]; ring
        rw [heq1]
        exact J.sub_mem (J.mul_mem_left 2 hxJ) (hle (Ideal.mem_span_singleton.mpr ⟨2 * q + 1, rfl⟩))
  have hne23 : Ideal.span {(2 : ZMod 72)} ≠ Ideal.span {(3 : ZMod 72)} := by
    intro heq
    have h3in2 : (3 : ZMod 72) ∈ Ideal.span {(2 : ZMod 72)} := by
      rw [heq]; exact Ideal.subset_span rfl
    have h1in2 : (1 : ZMod 72) ∈ Ideal.span {(2 : ZMod 72)} := by
      have hsub := (Ideal.span {(2 : ZMod 72)}).sub_mem h3in2 (Ideal.subset_span rfl)
      have h32 : (3 : ZMod 72) - 2 = 1 := by decide
      rwa [h32] at hsub
    exact hmax2.ne_top ((Ideal.eq_top_iff_one _).mpr h1in2)
  have hmaxSet : {M : Ideal (ZMod 72) | M.IsMaximal} =
      {Ideal.span {(2 : ZMod 72)}, Ideal.span {(3 : ZMod 72)}} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hM
      have h0 : ((2 : ZMod 72) * 3) ^ 3 ∈ M := by
        have h216 : ((2 : ZMod 72) * 3) ^ 3 = 0 := by decide
        rw [h216]
        exact M.zero_mem
      have h23 : (2 : ZMod 72) * 3 ∈ M := hM.isPrime.mem_of_pow_mem 3 h0
      rcases hM.isPrime.mem_or_mem h23 with h2 | h3
      · left
        exact (hmax2.eq_of_le hM.ne_top
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2))).symm
      · right
        exact (hmax3.eq_of_le hM.ne_top
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h3))).symm
    · rintro (rfl | rfl)
      · exact hmax2
      · exact hmax3
  have hmem2 : Ideal.span {(2 : ZMod 72)} ∈ Set.range 𝔪 := by
    rw [hrange, hmaxSet]; exact Or.inl rfl
  have hmem3 : Ideal.span {(3 : ZMod 72)} ∈ Set.range 𝔪 := by
    rw [hrange, hmaxSet]; exact Or.inr rfl
  obtain ⟨i₂, hi₂⟩ := hmem2
  obtain ⟨i₃, hi₃⟩ := hmem3
  have hi23 : i₂ ≠ i₃ := fun heq => hne23 (hi₂.symm.trans (congrArg 𝔪 heq |>.trans hi₃))
  have huniv : (Finset.univ : Finset (Fin s)) = {i₂, i₃} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hmi : 𝔪 i ∈ ({Ideal.span {(2 : ZMod 72)}, Ideal.span {(3 : ZMod 72)}} :
        Set (Ideal (ZMod 72))) := by
      rw [← hmaxSet, ← hrange]
      exact ⟨i, rfl⟩
    rcases hmi with h2 | h3
    · exact Or.inl (h𝔪_inj (h2.trans hi₂.symm))
    · exact Or.inr (h𝔪_inj (h3.trans hi₃.symm))
  have hs2 : s = 2 := by
    calc
      s = Fintype.card (Fin s) := (Fintype.card_fin s).symm
      _ = (Finset.univ : Finset (Fin s)).card := rfl
      _ = ({i₂, i₃} : Finset (Fin s)).card := congrArg Finset.card huniv
      _ = 2 := Finset.card_pair hi23
  have he17 : e 17 ≠ e 0 := fun h => absurd (e.injective h) (by decide)
  refine ⟨s, k, 𝔪, e, hs2, hk1, h𝔪_inj, hrange, hs0, hJacNil, hNilNil, ?_,
    ⟨i₂, i₃, hi23, hi₂, hi₃, heval 17 i₂, heval 17 i₃⟩, he17⟩
  intro i
  obtain ⟨hArtF, hLocF⟩ := hfactors i
  let : IsLocalRing (ZMod 72 ⧸ (𝔪 i ^ k)) := hLocF
  exact ⟨hArtF, hLocF, inferInstance⟩

example :
    ∃ (s k : ℕ) (𝔪 : Fin s → Ideal (ZMod 1))
      (e : ZMod 1 ≃+* (∀ i : Fin s, ZMod 1 ⧸ (𝔪 i ^ k))),
      s = 0 ∧ 1 ≤ k ∧ Function.Injective 𝔪 ∧
        Set.range 𝔪 = {M : Ideal (ZMod 1) | M.IsMaximal} ∧
        Ring.jacobson (ZMod 1) ^ k = ⊥ ∧ nilradical (ZMod 1) ^ k = ⊥ ∧
        (∀ i : Fin s,
          IsArtinianRing (ZMod 1 ⧸ (𝔪 i ^ k)) ∧ IsLocalRing (ZMod 1 ⧸ (𝔪 i ^ k))) ∧
        e 0 = fun i => Ideal.Quotient.mk (𝔪 i ^ k) 0 := by
  obtain ⟨s, k, 𝔪, e, hk1, h𝔪_inj, hrange, hs0, hJk, hNk, hfactors, heval⟩ :=
    artinian_structure_crt_local_decomp (ZMod 1)
  exact ⟨s, k, 𝔪, e, hs0.mpr inferInstance, hk1, h𝔪_inj, hrange, hJk, hNk, hfactors,
    funext (heval 0)⟩

/-! ### 5. `artinian_structure_zmod72_and_poly_examples` across `ZMod 2`, `ZMod 3`, and `ℚ` -/

example :
    (Nonempty (ZMod 72 ≃+* ZMod 8 × ZMod 9) ∧
      IsArtinianRing (ZMod 72) ∧ ¬ IsLocalRing (ZMod 72) ∧
      IsArtinianRing (ZMod 8) ∧ IsLocalRing (ZMod 8) ∧
      IsArtinianRing (ZMod 9) ∧ IsLocalRing (ZMod 9) ∧
      Module.length (ZMod 8) (ZMod 8) = 3 ∧
      Module.length (ZMod 9) (ZMod 9) = 2 ∧
      Module.length (ZMod 72) (ZMod 72) = 5 ∧
      Ring.jacobson (ZMod 72) = Ideal.span {(6 : ZMod 72)} ∧
      Ring.jacobson (ZMod 72) ^ 2 ≠ ⊥ ∧
      Ring.jacobson (ZMod 72) ^ 3 = ⊥) ∧
    (let p₀ : Polynomial (ZMod 2) := Polynomial.X ^ 2
     let p₁ : Polynomial (ZMod 2) := (Polynomial.X - 1) ^ 3
     let Q := Polynomial (ZMod 2) ⧸ Ideal.span ({p₀ * p₁} : Set (Polynomial (ZMod 2)))
     let Q₀ := Polynomial (ZMod 2) ⧸ Ideal.span ({p₀} : Set (Polynomial (ZMod 2)))
     let Q₁ := Polynomial (ZMod 2) ⧸ Ideal.span ({p₁} : Set (Polynomial (ZMod 2)))
     Nonempty (Q ≃ₐ[ZMod 2] Q₀ × Q₁) ∧ IsArtinianRing Q ∧ ¬ IsLocalRing Q ∧
       IsArtinianRing Q₀ ∧ IsLocalRing Q₀ ∧ IsArtinianRing Q₁ ∧ IsLocalRing Q₁ ∧
       Module.length Q₀ Q₀ = 2 ∧ Module.length Q₁ Q₁ = 3 ∧ Module.length Q Q = 5 ∧
       Ring.jacobson Q ^ 2 ≠ ⊥ ∧ Ring.jacobson Q ^ 3 = ⊥) ∧
    (let p₀ : Polynomial (ZMod 3) := Polynomial.X ^ 2
     let p₁ : Polynomial (ZMod 3) := (Polynomial.X - 1) ^ 3
     let Q := Polynomial (ZMod 3) ⧸ Ideal.span ({p₀ * p₁} : Set (Polynomial (ZMod 3)))
     let Q₀ := Polynomial (ZMod 3) ⧸ Ideal.span ({p₀} : Set (Polynomial (ZMod 3)))
     let Q₁ := Polynomial (ZMod 3) ⧸ Ideal.span ({p₁} : Set (Polynomial (ZMod 3)))
     Nonempty (Q ≃ₐ[ZMod 3] Q₀ × Q₁) ∧ IsArtinianRing Q ∧ ¬ IsLocalRing Q ∧
       IsArtinianRing Q₀ ∧ IsLocalRing Q₀ ∧ IsArtinianRing Q₁ ∧ IsLocalRing Q₁ ∧
       Module.length Q₀ Q₀ = 2 ∧ Module.length Q₁ Q₁ = 3 ∧ Module.length Q Q = 5 ∧
       Ring.jacobson Q ^ 2 ≠ ⊥ ∧ Ring.jacobson Q ^ 3 = ⊥) ∧
    (let p₀ : Polynomial ℚ := Polynomial.X ^ 2
     let p₁ : Polynomial ℚ := (Polynomial.X - 1) ^ 3
     let Q := Polynomial ℚ ⧸ Ideal.span ({p₀ * p₁} : Set (Polynomial ℚ))
     let Q₀ := Polynomial ℚ ⧸ Ideal.span ({p₀} : Set (Polynomial ℚ))
     let Q₁ := Polynomial ℚ ⧸ Ideal.span ({p₁} : Set (Polynomial ℚ))
     Nonempty (Q ≃ₐ[ℚ] Q₀ × Q₁) ∧ IsArtinianRing Q ∧ ¬ IsLocalRing Q ∧
       IsArtinianRing Q₀ ∧ IsLocalRing Q₀ ∧ IsArtinianRing Q₁ ∧ IsLocalRing Q₁ ∧
       Module.length Q₀ Q₀ = 2 ∧ Module.length Q₁ Q₁ = 3 ∧ Module.length Q Q = 5 ∧
       Ring.jacobson Q ^ 2 ≠ ⊥ ∧ Ring.jacobson Q ^ 3 = ⊥) :=
  ⟨(artinian_structure_zmod72_and_poly_examples (ZMod 2)).left,
   (artinian_structure_zmod72_and_poly_examples (ZMod 2)).right,
   (artinian_structure_zmod72_and_poly_examples (ZMod 3)).right,
   (artinian_structure_zmod72_and_poly_examples ℚ).right⟩

/-! ### 6. Standard-axiom audit across all 5 public theorems -/

/--
info: 'Cslib.RingTheory.VasconcelosKrullAndArtinian.vasconcelos_surjective_endomorphism_bijective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vasconcelos_surjective_endomorphism_bijective

/--
info: 'Cslib.RingTheory.VasconcelosKrullAndArtinian.nakayama_local_min_gen_eq_finrank' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nakayama_local_min_gen_eq_finrank

/--
info: 'Cslib.RingTheory.VasconcelosKrullAndArtinian.krull_module_intersection_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms krull_module_intersection_eq

/--
info: 'Cslib.RingTheory.VasconcelosKrullAndArtinian.artinian_structure_crt_local_decomp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms artinian_structure_crt_local_decomp

/--
info: 'Cslib.RingTheory.VasconcelosKrullAndArtinian.artinian_structure_zmod72_and_poly_examples'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms artinian_structure_zmod72_and_poly_examples

end Cslib.RingTheory.VasconcelosKrullAndArtinian.Tests
