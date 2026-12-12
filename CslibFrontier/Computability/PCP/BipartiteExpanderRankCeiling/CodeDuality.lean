/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear code restrictions and coordinate-evaluation duality

Dual-space dimension accounting for restrictions `C|_S` of a linear code `C ≤ (V → F)` to subsets
`S : Finset V`, together with the local-distance spanning lemma (`codeEvalSpan_eq_of_localDist`):
any subset `T ⊆ S` of size exceeding `δ_loc |S|` spans the same dual subspace as `S` whenever
nonzero codewords in `C|_S` have Hamming weight at least `(1 - δ_loc) |S|`.

## Main definitions

* `Cslib.PCP.codeRestrictMap`, `Cslib.PCP.codeRestrict`: linear restriction of `C` to `S`.
* `Cslib.PCP.codeEval`, `Cslib.PCP.codeEvalSpan`: coordinate-evaluation functionals and their span.
* `Cslib.PCP.hammingWeight`: Hamming weight of a coordinate vector.

## Main results

* `Cslib.PCP.finrank_codeRestrict_eq_finrank_evalSpan`: `dim (C|_S) = dim (codeEvalSpan C S)`.
* `Cslib.PCP.codeEvalSpan_eq_of_localDist`: local-distance spanning criterion.
-/

public section

namespace Cslib.PCP

open Finset

/-! ### Linear code restrictions and coordinate-evaluation duality -/

section LinearCodeDuality

variable {F V : Type*} [Field F]

/-- Restriction linear map `c ↦ (c_v)_{v ∈ S}` from a linear code `C ≤ (V → F)` to `S → F`. -/
def codeRestrictMap (C : Submodule F (V → F)) (S : Finset V) : C →ₗ[F] (S → F) where
  toFun c v := c.val v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restricted code `C|_S := {(c_v)_{v ∈ S} : c ∈ C} ≤ (S → F)`. -/
def codeRestrict (C : Submodule F (V → F)) (S : Finset V) : Submodule F (S → F) :=
  LinearMap.range (codeRestrictMap C S)

/-- Coordinate evaluation linear functional `ev_v : C →ₗ[F] F` given by `c ↦ c v`. -/
def codeEval (C : Submodule F (V → F)) (v : V) : Module.Dual F C where
  toFun c := c.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Span of coordinate evaluation functionals `{ev_v : v ∈ S}` in `C*`. -/
@[expose]
def codeEvalSpan (C : Submodule F (V → F)) (S : Finset V) : Submodule F (Module.Dual F C) :=
  Submodule.span F (codeEval C '' (S : Set V))

/-- Hamming weight `|{i : w i ≠ 0}|` of a vector `w : I → F`. -/
def hammingWeight {I : Type*} [Fintype I] [DecidableEq F] (w : I → F) : ℕ :=
  (Finset.univ.filter fun i : I => w i ≠ 0).card

theorem codeEvalSpan_mono (C : Submodule F (V → F)) {S T : Finset V} (h : S ⊆ T) :
    codeEvalSpan C S ≤ codeEvalSpan C T :=
  Submodule.span_mono (Set.image_mono h)

theorem codeEval_mem_span (C : Submodule F (V → F)) {S : Finset V} {v : V} (hv : v ∈ S) :
    codeEval C v ∈ codeEvalSpan C S :=
  Submodule.subset_span ⟨v, hv, rfl⟩

theorem codeEvalSpan_biUnion (C : Submodule F (V → F)) {ι : Type*} [DecidableEq V]
    (I : Finset ι) (f : ι → Finset V) :
    codeEvalSpan C (I.biUnion f) = ⨆ i ∈ I, codeEvalSpan C (f i) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    exact le_iSup₂ (f := fun i _ => codeEvalSpan C (f i)) i hi (codeEval_mem_span C hvi)
  · refine iSup₂_le fun i hi => codeEvalSpan_mono C (Finset.subset_biUnion_of_mem f hi)

theorem finrank_sup_le_add {R M : Type*} [DivisionRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (p q : Submodule R M) :
    Module.finrank R (p ⊔ q : Submodule R M) ≤ Module.finrank R p + Module.finrank R q := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq p q
  omega

theorem finrank_codeRestrict_eq_finrank_evalSpan (C : Submodule F (V → F)) (S : Finset V) :
    Module.finrank F (codeRestrict C S) = Module.finrank F (codeEvalSpan C S) := by
  classical
  let q : C →ₗ[F] codeRestrict C S := LinearMap.rangeRestrict (codeRestrictMap C S)
  let Φ : Module.Dual F (codeRestrict C S) →ₗ[F] Module.Dual F C :=
    { toFun := fun ℓ => ℓ.comp q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ_inj : Function.Injective Φ := by
    intro ℓ₁ ℓ₂ h
    ext y
    obtain ⟨c, hc⟩ := y.property
    have hy : q c = y := Subtype.ext hc
    rw [← hy]
    exact LinearMap.congr_fun h c
  have hΦ_range : LinearMap.range Φ = codeEvalSpan C S := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨ℓ, rfl⟩
      obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := codeRestrict C S) ℓ
      have hdecomp : ∀ x : S → F, L x = ∑ v : S, L (Pi.single v 1) * x v := fun x => by
        have hx : x = ∑ v : S, x v • (Pi.single v (1 : F)) := by
          ext w
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        conv_lhs => rw [hx, map_sum]
        refine Finset.sum_congr rfl fun v _ => by
          rw [map_smul, smul_eq_mul, mul_comm]
      have heq : Φ ℓ = ∑ v : S, L (Pi.single v 1) • codeEval C v.val := by
        ext c
        rw [LinearMap.sum_apply]
        have hlhs : Φ ℓ c = L (codeRestrictMap C S c) :=
          (LinearMap.congr_fun hL (q c)).symm
        rw [hlhs, hdecomp (codeRestrictMap C S c)]
        refine Finset.sum_congr rfl fun v _ => rfl
      rw [heq]
      exact Submodule.sum_mem _ fun v _ =>
        Submodule.smul_mem _ _ (codeEval_mem_span C v.property)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨{ toFun := fun w => w.val ⟨v, hv⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }, ?_⟩
      ext c; rfl
  have hdual : Module.finrank F (codeRestrict C S) =
      Module.finrank F (Module.Dual F (codeRestrict C S)) :=
    (Subspace.dual_finrank_eq).symm
  rw [hdual, ← hΦ_range]
  exact (LinearEquiv.ofInjective Φ hΦ_inj).finrank_eq

theorem finrank_codeEvalSpan_univ [Fintype V] (C : Submodule F (V → F)) :
    Module.finrank F (codeEvalSpan C Finset.univ) = Module.finrank F C := by
  rw [← finrank_codeRestrict_eq_finrank_evalSpan]
  refine (LinearEquiv.ofBijective (LinearMap.rangeRestrict (codeRestrictMap C univ)) ⟨?_, ?_⟩)
    |>.finrank_eq.symm
  · intro c₁ c₂ h
    ext v
    exact congrArg (fun x => x.val ⟨v, Finset.mem_univ v⟩) h
  · intro y
    obtain ⟨c, hc⟩ := y.property
    exact ⟨c, Subtype.ext hc⟩

theorem finrank_codeEvalSpan_le_card (C : Submodule F (V → F)) (S : Finset V) :
    Module.finrank F (codeEvalSpan C S) ≤ S.card := by
  classical
  have hle : Module.finrank F (codeRestrict C S) ≤ Module.finrank F (S → F) :=
    Submodule.finrank_le _
  rw [finrank_codeRestrict_eq_finrank_evalSpan, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at hle
  exact hle

/-- Local-distance spanning lemma: if every nonzero codeword in `C|_S` has Hamming weight at least
`(1 - δ_loc) * |S|`, then every subset `T ⊆ S` with `|T| > δ_loc * |S|` already spans the entire
coordinate-evaluation space `codeEvalSpan C S`. -/
theorem codeEvalSpan_eq_of_localDist [Finite V] [DecidableEq F] (C : Submodule F (V → F))
    {S T : Finset V}
    (hTS : T ⊆ S) {δ_loc : ℝ}
    (hdist : ∀ w ∈ codeRestrict C S, w ≠ 0 →
      (1 - δ_loc) * (S.card : ℝ) ≤ (hammingWeight w : ℝ))
    (hTbig : δ_loc * (S.card : ℝ) < (T.card : ℝ)) :
    codeEvalSpan C T = codeEvalSpan C S := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm (codeEvalSpan_mono C hTS) ?_
  by_contra hnot
  obtain ⟨ℓ₀, hℓ₀S, hℓ₀T⟩ : ∃ v ∈ S, codeEval C v ∉ codeEvalSpan C T := by
    by_contra hall; push Not at hall
    exact hnot (Submodule.span_le.mpr fun x ⟨v, hv, hxv⟩ => hxv ▸ hall v hv)
  let q : Module.Dual F C →ₗ[F] (Module.Dual F C ⧸ codeEvalSpan C T) :=
    Submodule.mkQ (codeEvalSpan C T)
  have hqne : q (codeEval C ℓ₀) ≠ 0 := by
    intro h0; exact hℓ₀T ((Submodule.Quotient.mk_eq_zero _).mp h0)
  let b := Module.finBasis F (Module.Dual F C ⧸ codeEvalSpan C T)
  obtain ⟨i₀, hi₀⟩ : ∃ i, b.coord i (q (codeEval C ℓ₀)) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hqne (b.ext_elem fun i => by
      change b.coord i (q (codeEval C ℓ₀)) = b.coord i 0
      rw [hall i, map_zero])
  let L : Module.Dual F (Module.Dual F C) := (b.coord i₀).comp q
  let c : C := (Module.evalEquiv F C).symm L
  have hc_eval : ∀ ℓ : Module.Dual F C, ℓ c = L ℓ := fun ℓ =>
    LinearMap.congr_fun ((Module.evalEquiv F C).apply_symm_apply L) ℓ
  have hzeroT : ∀ v ∈ T, c.val v = 0 := fun v hv => by
    change codeEval C v c = 0
    rw [hc_eval]
    change b.coord i₀ (Submodule.mkQ (codeEvalSpan C T) (codeEval C v)) = 0
    have hq0 : Submodule.mkQ (codeEvalSpan C T) (codeEval C v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (codeEval_mem_span C hv)
    rw [hq0, map_zero]
  have hneℓ : c.val ℓ₀ ≠ 0 := by
    change codeEval C ℓ₀ c ≠ 0
    rw [hc_eval]; exact hi₀
  let w : S → F := codeRestrictMap C S c
  have hw_mem : w ∈ codeRestrict C S := ⟨c, rfl⟩
  have hw_ne : w ≠ 0 := fun hw0 => hneℓ (congrFun hw0 ⟨ℓ₀, hℓ₀S⟩)
  have hwt_lb := hdist w hw_mem hw_ne
  have hwt_ub : hammingWeight w ≤ S.card - T.card := by
    rw [← Finset.card_sdiff_of_subset hTS]
    refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
    · intro x hx
      rw [mem_coe, mem_filter] at hx
      exact mem_coe.mpr (mem_sdiff.mpr ⟨x.property, fun hxT => hx.2 (hzeroT x.val hxT)⟩)
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
  have hwt_cast : (hammingWeight w : ℝ) ≤ (S.card : ℝ) - (T.card : ℝ) := by
    calc (hammingWeight w : ℝ) ≤ ((S.card - T.card : ℕ) : ℝ) := by exact_mod_cast hwt_ub
      _ = (S.card : ℝ) - (T.card : ℝ) := Nat.cast_sub (Finset.card_le_card hTS)
  linarith

end LinearCodeDuality

end Cslib.PCP
