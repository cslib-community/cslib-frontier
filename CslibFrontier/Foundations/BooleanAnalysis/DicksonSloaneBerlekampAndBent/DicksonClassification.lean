/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonNormalForm
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Dickson Symplectic Classification and Flat Walsh Spectrum of `RM(2, n)`

This module proves Dickson's normal-form theorem for quadratic Boolean functions over `𝔽₂` with
complete uniqueness of the invariant triple `(h, ε, c)`, and deduces the exact flat-on-support
Walsh–Hadamard spectrum of every codeword in `RM(2, n)`.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.existsUnique_dicksonNormalForm`: every Boolean function `f`
  with `boolAlgDeg f ≤ 2` is affinely equivalent to `dicksonNormalForm n h ε c` for a unique
  admissible triple `(h, ε, c)`.
* `Cslib.BooleanAnalysis.DicksonBent.quadratic_boolWalshSum_spectrum`: for `boolAlgDeg f ≤ 2` and
  `2 * h + Module.finrank (ZMod 2) (polarRadical f hf) = n`, `boolWalshSum f α ≠ 0` holds precisely
  on the affine `2 * h`-subspace `{α | ∀ u ∈ polarRadical f hf, f u + f 0 = dotProduct u α}` of
  cardinality `2 ^ (2 * h)`, where `boolWalshSum f α ^ 2 = 2 ^ (2 * n - 2 * h)`; in particular,
  `IsBent f ↔ polarRadical f hf = ⊥`.

## Implementation notes

* `exists_dicksonNormalForm` proceeds by strong induction on `n`: when the polar form vanishes, `f`
  is affine (`h = 0`); otherwise a hyperbolic pair `(u, v)` with `quadPolarForm f u v = 1` splits
  off a symplectic plane and reduces the problem to its codimension-`2` orthogonal complement
  `LinearMap.ker φ`.
* Uniqueness (`existsUnique_dicksonNormalForm`) recovers `h` from `finrank (polarRadical f hf)`,
  `ε` from constancy of `f` on `polarRadical f hf`, and `c` from `boolHammingWeight f` (or `f 0`
  when `n = 0`).
* `quadratic_boolWalshSum_spectrum` first evaluates the support, cardinality, and flat squared
  magnitude on `dicksonNormalForm`, then transports them to `f` via `dualLinearEquiv`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Existence and uniqueness of Dickson normal form -/

private theorem exists_dicksonNormalForm (n : ℕ) :
    ∀ f : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg f ≤ 2 →
      ∃ t : ℕ × Bool × ZMod 2,
        ValidDicksonTriple n t.fst t.snd.fst t.snd.snd ∧
        IsAffineEquiv f (dicksonNormalForm n t.fst t.snd.fst t.snd.snd) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf
    by_cases hzero : ∀ u v : Fin n → ZMod 2, quadPolarForm f u v = 0
    · -- Case 1: The polar form vanishes identically, so `f` is affine.
      obtain ⟨α, hα⟩ := eq_dotProduct_add_of_quadPolarForm_eq_zero hzero
      by_cases hα0 : α = 0
      · refine ⟨(0, false, f 0), ⟨by simp, by simp⟩, LinearEquiv.refl _ _, 0, fun x => ?_⟩
        simp [dicksonNormalForm, hα x, hα0]
      · have hex : ∃ i₀ : Fin n, α i₀ ≠ 0 := by
          by_contra h
          push Not at h
          exact hα0 (funext h)
        obtain ⟨i₀, hi₀⟩ := hex
        let u₀ : Fin n → ZMod 2 := Pi.single i₀ 1
        let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
          { toFun := fun w _ => dotProduct w α
            map_add' := fun _ _ => funext fun _ => add_dotProduct _ _ _
            map_smul' := fun _ _ => funext fun _ => smul_dotProduct _ _ _ }
        have hφu : ∀ i : Fin 1, φ u₀ = Pi.single i 1 := fun i => by
          ext j
          have hij : i = j := Subsingleton.elim i j
          subst hij
          have hα1 : α i₀ = 1 := ZMod.eq_one_of_ne_zero hi₀
          simp [φ, u₀, dotProduct, Pi.single_apply, hα1]
        have hn : 1 ≤ n := le_of_section φ (fun _ => u₀) hφu
        let Meq := (finSplitLinearEquiv hn).trans (kerSplitEquiv φ (fun _ => u₀) hφu)
        refine ⟨(0, true, 0), ⟨by simpa using hn, fun _ => rfl⟩,
          Meq.symm, f 0 • Pi.single ⟨0, by omega⟩ 1, fun x => ?_⟩
        have hy0 : Meq.symm x ⟨0, by omega⟩ = dotProduct x α := by
          have hfst := kerSplitEquiv_symm_fst φ (fun _ => u₀) hφu x
          have h0 : (0 : ℕ) < 1 := by omega
          simpa [Meq, finSplitLinearEquiv, h0, φ] using congrFun hfst 0
        have h0lt : 0 < n := by omega
        simp [dicksonNormalForm, h0lt, hα x, hy0]
    · -- Case 2: Nonzero polar form; pick a hyperbolic pair `(u, v)` and split off `⟨u, v⟩ ⊕ W`.
      push Not at hzero
      obtain ⟨u, v, huv_ne⟩ := hzero
      have huv : quadPolarForm f u v = 1 := ZMod.eq_one_of_ne_zero huv_ne
      have hB := quadPolarForm_isAltSymBilin hf
      have hn2 : 2 ≤ n := two_le_of_sympPair hB huv
      let eW := sympOrthoEquiv hB huv
      let K := sympSplitEquiv hB huv
      let Meq := (finSplitLinearEquiv hn2).trans K
      -- Apply the induction hypothesis to the shifted restriction `g` on the orthogonal complement.
      let α : ZMod 2 := f u + f 0
      let β : ZMod 2 := f v + f 0
      let g : (Fin (n - 2) → ZMod 2) → ZMod 2 := fun z => f (eW z).val + α * β
      have hg_deg : boolAlgDeg g ≤ 2 := by
        let iW : (Fin (n - 2) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
          (LinearMap.ker (sympPairMap hB u v)).subtype.comp eW.toLinearMap
        have h1 : boolAlgDeg (fun z => f (iW z + 0)) ≤ 2 :=
          (boolAlgDeg_affine_le f iW 0).trans hf
        have h2 : g = (fun z => f (iW z + 0)) + (fun _ => α * β) := funext fun z => by
          simp [g, iW]
        rw [h2]
        refine (boolAlgDeg_add_le _ _).trans (max_le h1 ?_)
        rw [boolAlgDeg_const]
        exact Nat.zero_le 2
      obtain ⟨⟨h', ε, c⟩, hv', L', b', hgb⟩ := ih (n - 2) (by omega) g hg_deg
      have hv_new : ValidDicksonTriple n (h' + 1) ε c :=
        ⟨by
          have := hv'.rank_le
          cases ε <;> simp at this ⊢ <;> omega, hv'.const_zero_of_linear⟩
      let P : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
        ((finSplitLinearEquiv hn2).trans
          ((LinearEquiv.refl (ZMod 2) _).prodCongr L')).trans (finSplitLinearEquiv hn2).symm
      let b_new : Fin n → ZMod 2 :=
        (finSplitLinearEquiv hn2).symm (fun i : Fin 2 => if i = 0 then β else α, b')
      refine ⟨(h' + 1, ε, c), hv_new, Meq.symm.trans P, b_new, fun x => ?_⟩
      -- Split `x = a • u + b • v + w` with `w ∈ ker φ` and match `dicksonNormalForm_succ`.
      let p := K.symm x
      let a := p.fst 0
      let b := p.fst 1
      let z := p.snd
      let w := (eW z).val
      have hxy : a • u + b • v + w = x := sympSplitEquiv_decomp hB huv x
      have horth := sympOrthoEquiv_orth hB huv z
      have hpol_w : quadPolarForm f (a • u + b • v) w = 0 := by
        rw [quadPolarForm_add_left hf, quadPolarForm_smul_left, quadPolarForm_smul_left,
          quadPolarForm_symm f u w, quadPolarForm_symm f v w, horth.1, horth.2, mul_zero,
          mul_zero, add_zero]
      have hfx1 : f x = f (a • u + b • v) + f w + f 0 := by
        rw [← hxy]
        exact CharTwo.add_eq_zero.mp (by simpa [quadPolarForm, add_assoc] using hpol_w)
      have hfab : f (a • u + b • v) = a * b + a * α + b * β + f 0 := by
        rcases ZMod.eq_zero_or_one a with ha | ha <;> rcases ZMod.eq_zero_or_one b with hb | hb
        · simp [ha, hb]
        · simp [ha, hb, β, CharTwo.add_cancel_right]
        · simp [ha, hb, α, CharTwo.add_cancel_right]
        · rw [ha, hb, one_smul, one_smul, one_mul, one_mul, one_mul]
          apply CharTwo.add_eq_zero.mp
          calc f (u + v) + (1 + α + β + f 0)
              = (f (u + v) + f u + f v + f 0) + 1 + (f 0 + f 0) := by
                  dsimp [α, β]
                  ring
            _ = 0 := by
                rw [← quadPolarForm, huv, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
                  add_zero]
      have hfx : f x = (a + β) * (b + α) + g z := by
        rw [hfx1, hfab]
        dsimp only [g, w]
        calc a * b + a * α + b * β + f 0 + f (eW z).val + f 0
            = a * b + a * α + b * β + (f 0 + f 0) + f (eW z).val := by ring
          _ = a * b + a * α + b * β + (α * β + α * β) + f (eW z).val := by
              rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
          _ = (a + β) * (b + α) + (f (eW z).val + α * β) := by ring
      have hY : (Meq.symm.trans P) x + b_new =
          (finSplitLinearEquiv hn2).symm
            (p.fst + (fun i : Fin 2 => if i = 0 then β else α), L' z + b') := by
        change P ((finSplitLinearEquiv hn2).symm p) + b_new = _
        dsimp only [P, b_new]
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
          (finSplitLinearEquiv hn2).apply_symm_apply, ← map_add]
        rfl
      rw [hfx, hgb z, hY, dicksonNormalForm_succ hn2]
      have h0 : (finSplitLinearEquiv hn2).symm
          (p.fst + (fun i : Fin 2 => if i = 0 then β else α), L' z + b') ⟨0, by omega⟩ = a + β :=
        finSplitLinearEquiv_symm_fst hn2 _ _ 0
      have h1 : (finSplitLinearEquiv hn2).symm
          (p.fst + (fun i : Fin 2 => if i = 0 then β else α), L' z + b') ⟨1, by omega⟩ = b + α :=
        finSplitLinearEquiv_symm_fst hn2 _ _ 1
      have htail : (fun j : Fin (n - 2) => ((finSplitLinearEquiv hn2).symm
          (p.fst + (fun i : Fin 2 => if i = 0 then β else α), L' z + b')) ⟨j.val + 2, by omega⟩) =
          L' z + b' := funext fun j => by
        have hidx : (⟨j.val + 2, by omega⟩ : Fin n) = ⟨2 + j.val, by omega⟩ :=
          Fin.ext (add_comm j.val 2)
        rw [hidx]
        exact finSplitLinearEquiv_symm_snd hn2 _ _ j
      rw [h0, h1, htail]

/-- **Dickson's symplectic classification with complete uniqueness (`∃!`):** every Boolean function
`f` with `boolAlgDeg f ≤ 2` is affinely equivalent to `dicksonNormalForm n h ε c` for a unique
admissible triple `(h, ε, c)`. -/
theorem existsUnique_dicksonNormalForm {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (hf : boolAlgDeg f ≤ 2) :
    ∃! t : ℕ × Bool × ZMod 2,
      let (h, ε, c) := t
      ValidDicksonTriple n h ε c ∧ IsAffineEquiv f (dicksonNormalForm n h ε c) := by
  obtain ⟨t, ht_valid, ht_eq⟩ := exists_dicksonNormalForm n f hf
  refine ⟨t, ⟨ht_valid, ht_eq⟩, ?_⟩
  rintro ⟨h₂, ε₂, c₂⟩ ⟨hv₂, heq₂⟩
  rcases t with ⟨h₁, ε₁, c₁⟩
  obtain ⟨hrank₁, hconst₁, hwt₁⟩ := dickson_invariants_and_weight hf ht_valid ht_eq
  obtain ⟨hrank₂, hconst₂, hwt₂⟩ := dickson_invariants_and_weight hf hv₂ heq₂
  have hh : h₂ = h₁ := by omega
  subst hh
  have hε : ε₂ = ε₁ := by
    cases h1 : ε₁ <;> cases h2 : ε₂
    · rfl
    · exfalso
      have hfalse := hconst₂.mpr (hconst₁.mp h1)
      rw [h2] at hfalse
      exact Bool.noConfusion hfalse
    · exfalso
      have hfalse := hconst₁.mpr (hconst₂.mp h2)
      rw [h1] at hfalse
      exact Bool.noConfusion hfalse
    · rfl
  subst hε
  have hc : c₂ = c₁ := by
    cases hε : ε₂
    · by_cases hn : 1 ≤ n
      · have hw₁ := hwt₁ hn
        have hw₂ := hwt₂ hn
        rw [hε] at hw₁ hw₂
        simp only [Bool.false_eq_true, ↓reduceIte] at hw₁ hw₂
        have hpos : 0 < 2 ^ (n - 1 - h₂) := Nat.pow_pos (by omega)
        have hle : 2 ^ (n - 1 - h₂) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rcases ZMod.eq_zero_or_one c₁ with rfl | rfl <;>
          rcases ZMod.eq_zero_or_one c₂ with rfl | rfl
        · rfl
        · exfalso
          simp only [↓reduceIte, one_ne_zero] at hw₁ hw₂
          omega
        · exfalso
          simp only [↓reduceIte, one_ne_zero] at hw₁ hw₂
          omega
        · rfl
      · have hn0 : n = 0 := by omega
        subst hn0
        have hh0 : h₂ = 0 := by
          have := ht_valid.two_mul_le
          omega
        subst hh0
        obtain ⟨_, _, hfg₁⟩ := ht_eq
        obtain ⟨_, _, hfg₂⟩ := heq₂
        have h1 : f 0 = c₁ := by simpa [dicksonNormalForm, hε] using hfg₁ 0
        have h2 : f 0 = c₂ := by simpa [dicksonNormalForm, hε] using hfg₂ 0
        exact h2.symm.trans h1
    · exact (hv₂.const_zero_of_linear hε).trans (ht_valid.const_zero_of_linear hε).symm
  simp [hc]

/-! ### Exact flat-on-support Walsh spectrum of `RM(2, n)` -/

/-- **Exact flat-on-support Walsh spectrum of `RM(2, n)`:** for `boolAlgDeg f ≤ 2` and
`2 * h + finrank (polarRadical f hf) = n`, `boolWalshSum f α ≠ 0` holds precisely on the affine
`2 * h`-subspace `{α | ∀ u ∈ polarRadical f hf, f u + f 0 = dotProduct u α}` of cardinality
`2 ^ (2 * h)`, where `boolWalshSum f α ^ 2 = 2 ^ (2 * n - 2 * h)`. In particular, `f` is bent
iff `polarRadical f hf = ⊥`. -/
theorem quadratic_boolWalshSum_spectrum {n h : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (hrank : 2 * h + Module.finrank (ZMod 2) (polarRadical f hf) = n) :
    (∀ α : Fin n → ZMod 2,
      boolWalshSum f α ≠ 0 ↔ ∀ u ∈ polarRadical f hf, f u + f 0 = dotProduct u α) ∧
    (univ.filter fun α : Fin n → ZMod 2 => boolWalshSum f α ≠ 0).card = 2 ^ (2 * h) ∧
    (∀ α : Fin n → ZMod 2,
      boolWalshSum f α ≠ 0 → boolWalshSum f α ^ 2 = (2 : ℤ) ^ (2 * n - 2 * h)) ∧
    (IsBent f ↔ polarRadical f hf = ⊥) := by
  -- Step 1: Reduce `f` to an affinely equivalent canonical Dickson form `g`.
  obtain ⟨⟨h', ε, c⟩, hv, heq⟩ := exists_dicksonNormalForm n f hf
  dsimp only at hv heq
  obtain ⟨hrank', _, _⟩ := dickson_invariants_and_weight hf hv heq
  have hh_eq : h' = h := by omega
  subst h'
  let g := dicksonNormalForm n h ε c
  have hg : boolAlgDeg g ≤ 2 := boolAlgDeg_dicksonNormalForm_le n h ε c
  obtain ⟨L, b, hfg⟩ := heq
  obtain ⟨hg_nz, hg_card, hg_sq⟩ := dicksonNormalForm_walsh_spectrum hv
  -- Step 2: Transport the Walsh support, cardinality, magnitude, and bentness back to `f`.
  have hsign_ne : ∀ β : Fin n → ZMod 2, zmod2Sign (dotProduct b β) ≠ 0 := fun β => by
    rcases ZMod.eq_zero_or_one (dotProduct b β) with h' | h' <;> rw [h'] <;> decide
  have hwf_eq : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α =
        zmod2Sign (dotProduct b ((dualLinearEquiv L).symm α)) *
          boolWalshSum g ((dualLinearEquiv L).symm α) := fun α => by
    simpa using boolWalshSum_affine L b hfg ((dualLinearEquiv L).symm α)
  have hf_nz : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α ≠ 0 ↔ ∀ u ∈ polarRadical f hf, f u + f 0 = dotProduct u α := fun α => by
    let β := (dualLinearEquiv L).symm α
    have hα : dualLinearEquiv L β = α := (dualLinearEquiv L).apply_symm_apply α
    rw [hwf_eq α, mul_ne_zero_iff, and_iff_right (hsign_ne β), hg_nz β]
    constructor
    · intro hall u hu
      have hLu : L u ∈ polarRadical g hg := (mem_polarRadical_of_affine hf hg L b hfg u).mp hu
      rw [radical_val_eq_of_affine hf hg L b hfg hu, hall (L u) hLu, ← hα]
      exact (dotProduct_dualLinearMap L.toLinearMap u β).symm
    · intro hall v hv'
      let u := L.symm v
      have hu : u ∈ polarRadical f hf := by
        rw [mem_polarRadical_of_affine hf hg L b hfg]
        simpa [u] using hv'
      have hLu : L u = v := L.apply_symm_apply v
      have hval := radical_val_eq_of_affine hf hg L b hfg hu
      rw [hLu] at hval
      rw [← hval, hall u hu, ← hα]
      change dotProduct u (dualLinearMap L.toLinearMap β) = dotProduct v β
      rw [dotProduct_dualLinearMap L.toLinearMap u β]
      exact congrArg (· ⬝ᵥ β) hLu
  have hf_card :
      (univ.filter fun α : Fin n → ZMod 2 => boolWalshSum f α ≠ 0).card = 2 ^ (2 * h) := by
    rw [← hg_card]
    refine Finset.card_bij (fun α _ => (dualLinearEquiv L).symm α)
      (fun α hα => mem_filter.mpr ⟨mem_univ _, fun h0 =>
        (mem_filter.mp hα).2 (by rw [hwf_eq α, h0, mul_zero])⟩)
      (fun _ _ _ _ h => (dualLinearEquiv L).symm.injective h)
      fun β hβ => ⟨dualLinearEquiv L β, mem_filter.mpr ⟨mem_univ _, by
        rw [boolWalshSum_affine L b hfg β]
        exact mul_ne_zero (hsign_ne β) (mem_filter.mp hβ).2⟩,
        (dualLinearEquiv L).symm_apply_apply β⟩
  have hf_sq : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α ≠ 0 → boolWalshSum f α ^ 2 = (2 : ℤ) ^ (2 * n - 2 * h) := fun α hne => by
    have hβne : boolWalshSum g ((dualLinearEquiv L).symm α) ≠ 0 := fun h0 =>
      hne (by rw [hwf_eq α, h0, mul_zero])
    rw [hwf_eq α, mul_pow, zmod2Sign_sq, one_mul]
    exact hg_sq _ hβne
  refine ⟨hf_nz, hf_card, hf_sq, ?_⟩
  constructor
  · intro hbent
    have hall : ∀ α : Fin n → ZMod 2, boolWalshSum f α ≠ 0 := fun α h0 => by
      have hsq := hbent α
      rw [h0, zero_pow (by decide)] at hsq
      exact (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0)) hsq.symm
    have hfilt : (univ.filter fun α : Fin n → ZMod 2 => boolWalshSum f α ≠ 0) = univ :=
      Finset.filter_true_of_mem fun α _ => hall α
    rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hf_card
    have h2hn : 2 * h = n := Nat.pow_right_injective (by omega : 1 < 2) hf_card.symm
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Submodule.finrank_eq_zero.mp (by omega)
  · intro hbot
    have hfr0 : Module.finrank (ZMod 2) (polarRadical f hf) = 0 := by
      rw [hbot]
      exact finrank_bot _ _
    intro α
    have hne : boolWalshSum f α ≠ 0 := (hf_nz α).mpr fun u hu => by
      rw [hbot, Submodule.mem_bot] at hu
      subst hu
      simp [CharTwo.add_self_eq_zero]
    simpa [show 2 * n - 2 * h = n by omega] using hf_sq α hne

end

end Cslib.BooleanAnalysis.DicksonBent
