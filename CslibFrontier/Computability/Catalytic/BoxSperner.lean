/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.AbelianShiftSocleCrux
public import CslibFrontier.Computability.Catalytic.MixedRadixSperner
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Prime-Power Box Sperner Cotangent Bound for Group-Algebra Ideals

Proves the prime-power initial-ideal cotangent bound
`cotangentDim F J ≤ middleLevelWidth (fun i => p ^ e i)` for every ideal `J` of
`F[Π_{i : Fin m} ZMod (p ^ e i)]` over a characteristic-`p` field `F`, using the mixed-radix
Sperner theorem from `CslibFrontier.Computability.Catalytic.MixedRadixSperner` and a deglex
leading-monomial basis in the `x_i = [e_i] - 1` coordinates.

## Main results

- `Cslib.Catalytic.BoxSperner.cotangentDim_ideal_le_middleLevelWidth`: for every prime `p`,
  characteristic-`p` field `F`, and ideal `J ≤ F[Π_{i : Fin m} ZMod (p ^ e i)]`,
  `cotangentDim F J ≤ middleLevelWidth (fun i => p ^ e i)`.
-/

public section

namespace Cslib.Catalytic.BoxSperner

open AddMonoidAlgebra Submodule Cslib.Catalytic.AbelianShiftSocleCrux

/-! ### Prime-Power Group-Algebra Monomial Basis and Ascending Deglex Initial Ideals -/

private def deglexKey {m : ℕ} {q : Fin m → ℕ} (α : Box q) : Lex (ℕ × Lex (Fin m → ℕ)) :=
  toLex (boxWeight α, toLex fun i => (α i).val)

private theorem deglexKey_injective {m : ℕ} {q : Fin m → ℕ} :
    Function.Injective (@deglexKey m q) := by
  intro α β h
  have hpi : (fun i : Fin m => (α i).val) = fun i => (β i).val :=
    toLex.injective (congrArg (fun x => (ofLex x).2) h)
  exact funext fun i => Fin.ext (congr_fun hpi i)

private def deglexLT {m : ℕ} {q : Fin m → ℕ} (α β : Box q) : Prop :=
  deglexKey α < deglexKey β

private theorem deglexLT_add {m : ℕ} {q : Fin m → ℕ} {α β γ α' β' : Box q}
    (h : deglexLT α β) (hα : ∀ i, (α' i).val = (α i).val + (γ i).val)
    (hβ : ∀ i, (β' i).val = (β i).val + (γ i).val) : deglexLT α' β' := by
  have hwα : boxWeight α' = boxWeight α + boxWeight γ := by
    simp only [boxWeight, hα, Finset.sum_add_distrib]
  have hwβ : boxWeight β' = boxWeight β + boxWeight γ := by
    simp only [boxWeight, hβ, Finset.sum_add_distrib]
  rw [deglexLT, deglexKey, deglexKey, Prod.Lex.lt_iff] at h ⊢
  simp only [ofLex_toLex] at h ⊢
  rcases h with hw | ⟨hw, hpi⟩
  · exact Or.inl (by omega)
  · refine Or.inr ⟨by omega, ?_⟩
    change ∃ i, (∀ j < i, (α j).val = (β j).val) ∧ (α i).val < (β i).val at hpi
    change ∃ i, (∀ j < i, (α' j).val = (β' j).val) ∧ (α' i).val < (β' i).val
    rcases hpi with ⟨i, hpre, hi⟩
    exact ⟨i, fun j hj => by rw [hα, hβ, hpre j hj], by rw [hα, hβ]; omega⟩

private theorem exists_deglex_min {m : ℕ} {q : Fin m → ℕ} (s : Finset (Box q)) (hs : s.Nonempty) :
    ∃ α ∈ s, ∀ β ∈ s, ¬deglexLT β α := by
  obtain ⟨α, hα, hmin⟩ := s.exists_min_image deglexKey hs
  exact ⟨α, hα, fun β hβ hlt => not_le_of_gt hlt (hmin β hβ)⟩

private theorem charP_addMonoidAlgebra (F : Type*) [Field F] (G : Type*) [AddCommGroup G]
    (p : ℕ) [CharP F p] : CharP (AddMonoidAlgebra F G) p :=
  ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff F p n]
    constructor
    · intro h
      have := congrArg (fun a : AddMonoidAlgebra F G => a.coeff 0) h
      simpa [AddMonoidAlgebra.one_def, Finsupp.single_apply] using this
    · intro h
      rw [← map_natCast (algebraMap F (AddMonoidAlgebra F G)), h, map_zero]⟩

private noncomputable def xGen (F : Type*) [Field F] {m : ℕ} (q : Fin m → ℕ)
    (i : Fin m) : AddMonoidAlgebra F (∀ j : Fin m, ZMod (q j)) :=
  single (Pi.single i 1) 1 - 1

private noncomputable def boxMonom (F : Type*) [Field F] {m : ℕ} (q : Fin m → ℕ)
    (α : Box q) : AddMonoidAlgebra F (∀ j : Fin m, ZMod (q j)) :=
  ∏ i : Fin m, xGen F q i ^ (α i).val

private theorem xGen_pow_eq_zero (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ) (i : Fin m) :
    xGen F (fun j => p ^ e j) i ^ (p ^ e i) = 0 := by
  classical
  have : CharP (AddMonoidAlgebra F (∀ j : Fin m, ZMod (p ^ e j))) p :=
    charP_addMonoidAlgebra F _ p
  dsimp only [xGen]
  rw [sub_pow_char_pow, one_pow, AddMonoidAlgebra.single_pow, one_pow]
  have hns : (p ^ e i) • (Pi.single i (1 : ZMod (p ^ e i)) : ∀ j, ZMod (p ^ e j)) = 0 := by
    ext j
    simp only [Pi.smul_apply, Pi.zero_apply]
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Pi.single_eq_of_ne hji]
  rw [hns, ← AddMonoidAlgebra.one_def, sub_self]

private theorem boxMonom_mul (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ) (α β : Box (fun i => p ^ e i)) :
    boxMonom F (fun i => p ^ e i) α * boxMonom F (fun i => p ^ e i) β =
      if h : ∀ i, (α i).val + (β i).val < p ^ e i then
        boxMonom F (fun i => p ^ e i) (fun i => ⟨(α i).val + (β i).val, h i⟩)
      else 0 := by
  classical
  dsimp only [boxMonom]
  rw [← Finset.prod_mul_distrib]
  simp_rw [← pow_add]
  split_ifs with h
  · rfl
  · push Not at h
    rcases h with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [← Nat.add_sub_of_le hi₀, pow_add, xGen_pow_eq_zero F p e i₀, zero_mul]

private theorem span_boxMonom_eq_top (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ) :
    Submodule.span F (Set.range (boxMonom F (fun i => p ^ e i))) = ⊤ := by
  classical
  let q : Fin m → ℕ := fun i => p ^ e i
  have hqpos : ∀ i, 0 < q i := fun i => pow_pos (Fact.out : p.Prime).pos _
  have : ∀ i, NeZero (q i) := fun i => ⟨(hqpos i).ne'⟩
  have hclosed : ∀ x ∈ Submodule.span F (Set.range (boxMonom F q)),
      ∀ y ∈ Submodule.span F (Set.range (boxMonom F q)),
      x * y ∈ Submodule.span F (Set.range (boxMonom F q)) := fun x hx y hy => by
    refine Submodule.span_induction (fun _ ⟨α, hα⟩ => ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ => by rw [add_mul]; exact add_mem h₁ h₂)
      (fun r _ _ ih => by rw [smul_mul_assoc]; exact smul_mem _ r ih) hx
    subst hα
    refine Submodule.span_induction (fun _ ⟨β, hβ⟩ => ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ => by rw [mul_add]; exact add_mem h₁ h₂)
      (fun r _ _ ih => by rw [mul_smul_comm]; exact smul_mem _ r ih) hy
    subst hβ
    rw [boxMonom_mul F p e]
    split_ifs with h
    · exact subset_span ⟨_, rfl⟩
    · exact zero_mem _
  have hone : (1 : AddMonoidAlgebra F (∀ i, ZMod (q i))) ∈
      Submodule.span F (Set.range (boxMonom F q)) :=
    subset_span ⟨fun i => ⟨0, hqpos i⟩, by simp [boxMonom]⟩
  have hxmem : ∀ i : Fin m, xGen F q i ∈ Submodule.span F (Set.range (boxMonom F q)) := fun i => by
    by_cases hqi : q i = 1
    · have hpow1 : xGen F q i ^ q i = 0 := xGen_pow_eq_zero F p e i
      have h0 : xGen F q i = 0 := by simpa [hqi] using hpow1
      rw [h0]
      exact zero_mem _
    · refine subset_span ⟨fun j => if hji : j = i then ⟨1, hji ▸ by have := hqpos i; omega⟩
        else ⟨0, hqpos j⟩, ?_⟩
      dsimp only [boxMonom]
      rw [Finset.prod_eq_single i (fun j _ hji => by simp [hji]) (by simp)]
      simp
  have hpow_mem : ∀ {x}, x ∈ Submodule.span F (Set.range (boxMonom F q)) →
      ∀ n : ℕ, x ^ n ∈ Submodule.span F (Set.range (boxMonom F q)) := fun hx n => by
    induction n with
    | zero => simpa using hone
    | succ n ih =>
      rw [pow_succ]
      exact hclosed _ ih _ hx
  rw [eq_top_iff]
  intro a _
  refine induction_linear a (zero_mem _) (fun _ _ h₁ h₂ => add_mem h₁ h₂) fun g c => ?_
  rw [show single g c = c • single g (1 : F) by rw [smul_single, smul_eq_mul, mul_one]]
  refine smul_mem _ c ?_
  have hsg : single g (1 : F) = ∏ i : Fin m, (1 + xGen F q i) ^ (g i).val := by
    have h1 : ∀ i, 1 + xGen F q i = single (Pi.single i (1 : ZMod (q i))) (1 : F) := fun i => by
      dsimp only [xGen]
      abel
    simp_rw [h1, AddMonoidAlgebra.single_pow, one_pow]
    have hprod : ∀ s : Finset (Fin m),
        ∏ i ∈ s, single ((g i).val • Pi.single i (1 : ZMod (q i))) (1 : F) =
          single (∑ i ∈ s, (g i).val • Pi.single i (1 : ZMod (q i))) (1 : F) := fun s =>
      Finset.induction_on s (by simp [AddMonoidAlgebra.one_def]) fun i s his ih => by
        rw [Finset.prod_insert his, Finset.sum_insert his, ih, single_mul_single, one_mul]
    rw [hprod]
    congr 1
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun i _ hij => by simp [Pi.smul_apply, Pi.single_eq_of_ne hij.symm]) (by simp)]
    simp [Pi.smul_apply, Pi.single_eq_same]
  rw [hsg]
  exact Finset.prod_induction _ (fun x => x ∈ Submodule.span F (Set.range (boxMonom F q)))
    (fun _ _ h₁ h₂ => hclosed _ h₁ _ h₂) hone fun i _ => hpow_mem (add_mem hone (hxmem i)) _

private noncomputable def boxMonomLin (F : Type*) [Field F] {m : ℕ} (q : Fin m → ℕ) :
    (Box q → F) →ₗ[F] AddMonoidAlgebra F (∀ i : Fin m, ZMod (q i)) :=
  ⟨⟨fun c => ∑ α : Box q, c α • boxMonom F q α, fun _ _ => by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩,
    fun _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]⟩

private theorem boxMonomLin_bijective (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ) :
    Function.Bijective (boxMonomLin F (fun i => p ^ e i)) := by
  classical
  let q : Fin m → ℕ := fun i => p ^ e i
  have : ∀ i, NeZero (q i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  let P := ∀ i : Fin m, ZMod (q i)
  let A := AddMonoidAlgebra F P
  have : FiniteDimensional F A := Module.Finite.of_basis (AddMonoidAlgebra.basis P F)
  have hsurj : Function.Surjective (boxMonomLin F q) := fun a => by
    have ha : a ∈ Submodule.span F (Set.range (boxMonom F q)) :=
      span_boxMonom_eq_top F p e ▸ trivial
    refine Submodule.span_induction (fun _ ⟨α, hα⟩ => ⟨fun β => if β = α then 1 else 0, by
        subst hα
        simp [boxMonomLin]⟩) ⟨0, by simp [boxMonomLin]⟩
      (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, by rw [map_add, h₁, h₂]⟩)
      (fun r _ _ ⟨c, hc⟩ => ⟨r • c, by rw [map_smul, hc]⟩) ha
  have hcard : Module.finrank F (Box q → F) = Module.finrank F A := by
    rw [Module.finrank_pi_fintype, Module.finrank_eq_card_basis (AddMonoidAlgebra.basis P F)]
    simp [P, Fintype.card_pi, ZMod.card]
  have hinj : Function.Injective (boxMonomLin F q) := by
    have h := LinearMap.finrank_range_add_finrank_ker (boxMonomLin F q)
    dsimp only [A, P] at hcard
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hcard] at h
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp (by omega)
  exact ⟨hinj, hsurj⟩

private noncomputable def boxMonomCoord (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ) :
    AddMonoidAlgebra F (∀ i : Fin m, ZMod (p ^ e i)) ≃ₗ[F] (Box (fun i => p ^ e i) → F) :=
  (LinearEquiv.ofBijective (boxMonomLin F (fun i => p ^ e i))
    (boxMonomLin_bijective F p e)).symm

private theorem boxMonomCoord_symm_sum (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ)
    (f : AddMonoidAlgebra F (∀ i : Fin m, ZMod (p ^ e i))) :
    f = ∑ α : Box (fun i => p ^ e i),
      boxMonomCoord F p e f α • boxMonom F (fun i => p ^ e i) α :=
  ((boxMonomCoord F p e).symm_apply_apply f).symm

private theorem boxMonomCoord_monom (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ)
    (α β : Box (fun i => p ^ e i)) :
    boxMonomCoord F p e (boxMonom F (fun i => p ^ e i) α) β = if β = α then 1 else 0 := by
  classical
  have h : (boxMonomCoord F p e).symm (fun γ => if γ = α then 1 else 0) =
      boxMonom F (fun i => p ^ e i) α := by
    change ∑ γ : Box (fun i => p ^ e i),
      (if γ = α then (1 : F) else 0) • boxMonom F (fun i => p ^ e i) γ = _
    simp
  have h2 := (boxMonomCoord F p e).apply_symm_apply (fun γ => if γ = α then 1 else 0)
  rw [h] at h2
  exact congr_fun h2 β

private def isLM {F : Type*} [Field F] {m : ℕ} {q : Fin m → ℕ} {A : Type*}
    (coord : A → Box q → F) (f : A) (α : Box q) : Prop :=
  coord f α ≠ 0 ∧ ∀ β : Box q, deglexLT β α → coord f β = 0

private noncomputable def lmSet {F : Type*} [Field F] {m : ℕ} {q : Fin m → ℕ}
    {A : Type*} [AddCommGroup A] [Module F A]
    (coord : A → Box q → F) (U : Submodule F A) : Finset (Box q) :=
  open scoped Classical in
  Finset.univ.filter fun α => ∃ f ∈ U, isLM coord f α

private theorem finrank_eq_card_lmSet {F : Type*} [Field F] {m : ℕ} {q : Fin m → ℕ}
    {A : Type*} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    (coord : A ≃ₗ[F] (Box q → F)) :
    ∀ (n : ℕ) (U : Submodule F A), (lmSet coord U).card = n → Module.finrank F U = n := by
  classical
  have hexLM : ∀ f : A, f ≠ 0 → ∃ α : Box q, isLM coord f α := fun f hf => by
    let supp := Finset.univ.filter fun α : Box q => coord f α ≠ 0
    have hne : supp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hf
      apply coord.injective
      rw [map_zero]
      funext α
      by_contra h0
      exact Finset.notMem_empty α (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    rcases exists_deglex_min supp hne with ⟨α, hαs, hαmin⟩
    refine ⟨α, (Finset.mem_filter.mp hαs).2, fun β hβα => ?_⟩
    by_contra h0
    exact hαmin β (Finset.mem_filter.mpr ⟨Finset.mem_univ β, h0⟩) hβα
  intro n
  induction n with
  | zero =>
    intro U hU
    have hbot : U = ⊥ := eq_bot_iff.mpr fun f hf => by
      by_contra hne
      rcases hexLM f hne with ⟨α, hα⟩
      have hmem : α ∈ lmSet coord U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hα⟩
      rw [Finset.card_eq_zero.mp hU] at hmem
      exact Finset.notMem_empty α hmem
    rw [hbot, finrank_bot]
  | succ n ih =>
    intro U hU
    have hne : (lmSet coord U).Nonempty := Finset.card_pos.mp (by omega)
    rcases exists_deglex_min (lmSet coord U) hne with ⟨α₀, hα₀, hα₀min⟩
    rcases (Finset.mem_filter.mp hα₀).2 with ⟨f₀, hf₀U, hf₀ne, _⟩
    let evα : U →ₗ[F] F := ⟨⟨fun x => coord x.val α₀, fun _ _ => by simp⟩, fun _ _ => by simp⟩
    let U' : Submodule F A := (LinearMap.ker evα).map U.subtype
    have hU'eq : lmSet coord U' = (lmSet coord U).erase α₀ := by
      ext α
      simp only [lmSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨⟨x, hxU⟩, hx0, rfl⟩, hfne, hflt⟩
        exact ⟨fun h => hfne (h ▸ hx0), x, hxU, hfne, hflt⟩
      · rintro ⟨hneα, f, hfU, hfne, hflt⟩
        have hαgt : deglexLT α₀ α := by
          rcases lt_trichotomy (deglexKey α₀) (deglexKey α) with h | h | h
          · exact h
          · exact absurd (deglexKey_injective h).symm hneα
          · exact absurd h
              (hα₀min α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hfU, hfne, hflt⟩))
        exact ⟨f, ⟨⟨f, hfU⟩, hflt α₀ hαgt, rfl⟩, hfne, hflt⟩
    have hfinU' : Module.finrank F U' = n :=
      ih U' (by rw [hU'eq, Finset.card_erase_of_mem hα₀, hU]; omega)
    have hsurj : Function.Surjective evα := fun r =>
      ⟨⟨(r * (coord f₀ α₀)⁻¹) • f₀, smul_mem U _ hf₀U⟩, by
        change coord ((r * (coord f₀ α₀)⁻¹) • f₀) α₀ = r
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hf₀ne,
          mul_one]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker evα
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      (Submodule.finrank_map_subtype_eq U (LinearMap.ker evα)).symm, hfinU'] at hrk
    omega

open scoped Classical in
private theorem boxMonom_mul_coord (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (e : Fin m → ℕ)
    (γ : Box (fun i => p ^ e i))
    (f : AddMonoidAlgebra F (∀ i : Fin m, ZMod (p ^ e i)))
    (δ : Box (fun i => p ^ e i)) :
    boxMonomCoord F p e (boxMonom F (fun i => p ^ e i) γ * f) δ =
      if boxLE γ δ then
        boxMonomCoord F p e f
          fun i => ⟨(δ i).val - (γ i).val, lt_of_le_of_lt (Nat.sub_le _ _) (δ i).isLt⟩
      else 0 := by
  conv_lhs => rw [boxMonomCoord_symm_sum F p e f, Finset.mul_sum]
  rw [map_sum, Finset.sum_apply]
  have hterm : ∀ τ : Box (fun i => p ^ e i),
      boxMonomCoord F p e (boxMonom F (fun i => p ^ e i) γ *
        (boxMonomCoord F p e f τ • boxMonom F (fun i => p ^ e i) τ)) δ =
        if (∀ i, (γ i).val + (τ i).val = (δ i).val) then boxMonomCoord F p e f τ else 0 := by
    intro τ
    rw [mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul, boxMonom_mul F p e γ τ]
    split_ifs with h1 h2 h2
    · have heq : (fun i => (⟨(γ i).val + (τ i).val, h1 i⟩ : Fin (p ^ e i))) = δ :=
        funext fun i => Fin.ext (h2 i)
      rw [boxMonomCoord_monom]
      simp only [heq, ↓reduceIte, mul_one]
    · have hne : δ ≠ fun i => (⟨(γ i).val + (τ i).val, h1 i⟩ : Fin (p ^ e i)) :=
        fun h3 => h2 fun i => (congrArg Fin.val (congr_fun h3 i)).symm
      rw [boxMonomCoord_monom]
      simp only [hne, ↓reduceIte, mul_zero]
    · exact absurd (fun i => h2 i ▸ (δ i).isLt) h1
    · simp
  simp_rw [hterm]
  split_ifs with hle
  · let τ₀ : Box (fun i => p ^ e i) :=
      fun i => ⟨(δ i).val - (γ i).val, lt_of_le_of_lt (Nat.sub_le _ _) (δ i).isLt⟩
    have hτ₀ : ∀ i, (γ i).val + (τ₀ i).val = (δ i).val := fun i => Nat.add_sub_of_le (hle i)
    rw [Finset.sum_eq_single τ₀ (fun τ _ hne => by
      have hnot : ¬∀ i, (γ i).val + (τ i).val = (δ i).val := fun h =>
        hne (funext fun i => Fin.ext (by
          have hi := h i
          have hli := hle i
          dsimp only [τ₀]
          omega))
      simp only [hnot, ↓reduceIte]) (by simp)]
    simp only [hτ₀, implies_true, ↓reduceIte]
    rfl
  · refine Finset.sum_eq_zero fun τ _ => ?_
    have hnot : ¬∀ i, (γ i).val + (τ i).val = (δ i).val := fun h =>
      hle fun i => Nat.le.intro (h i)
    simp only [hnot, ↓reduceIte]

private theorem lmSet_augIdeal_smul_of_boxLT (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] {m : ℕ} (e : Fin m → ℕ)
    (J : Ideal (AddMonoidAlgebra F (∀ i : Fin m, ZMod (p ^ e i))))
    {α β : Box (fun i => p ^ e i)} (hα : α ∈ lmSet (boxMonomCoord F p e) (J.restrictScalars F))
    (hle : boxLE α β) (hne : α ≠ β) :
    β ∈ lmSet (boxMonomCoord F p e)
      ((augIdeal F (∀ i : Fin m, ZMod (p ^ e i)) • J).restrictScalars F) := by
  classical
  let q : Fin m → ℕ := fun i => p ^ e i
  let P := ∀ i : Fin m, ZMod (q i)
  rcases (Finset.mem_filter.mp hα).2 with ⟨f, hfJ, hfne, hflt⟩
  let γ : Box q := fun i => ⟨(β i).val - (α i).val, by have : (β i).val < q i := (β i).isLt; omega⟩
  have hγne : ∃ i, 0 < (γ i).val := by
    by_contra hall
    push Not at hall
    refine hne (funext fun i => Fin.ext ?_)
    have h1 := hall i
    dsimp only [γ] at h1
    have h2 := hle i
    omega
  have hmem_aug : boxMonom F q γ ∈ augIdeal F P := by
    rcases hγne with ⟨i₀, hi₀⟩
    rw [mem_augIdeal_iff]
    dsimp only [boxMonom]
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [map_pow, show AddMonoidAlgebra.lift F F P (1 : Multiplicative P →* F) (xGen F q i₀) = 0 by
      simp [xGen, AddMonoidAlgebra.lift_single], zero_pow (by omega)]
  have hprod_mem : boxMonom F q γ * f ∈ augIdeal F P • J := smul_mem_smul hmem_aug hfJ
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ β, boxMonom F q γ * f, hprod_mem, ?_, ?_⟩
  · have hγβ : boxLE γ β := fun i => Nat.sub_le _ _
    rw [boxMonom_mul_coord F p e γ f β]
    simp only [hγβ, ↓reduceIte]
    convert hfne using 2
    exact funext fun i => Fin.ext (by have := hle i; dsimp only [γ]; omega)
  · intro δ hδβ
    rw [boxMonom_mul_coord F p e γ f δ]
    split_ifs with hγδ
    · let τ : Box q :=
        fun i => ⟨(δ i).val - (γ i).val, lt_of_le_of_lt (Nat.sub_le _ _) (δ i).isLt⟩
      have hτα : deglexLT τ α := by
        rcases lt_trichotomy (deglexKey τ) (deglexKey α) with h1 | h1 | h1
        · exact h1
        · exfalso
          have hτeq : τ = α := deglexKey_injective h1
          have hδeq : δ = β := funext fun i => Fin.ext (by
            have hti : (τ i).val = (α i).val := congrArg (fun x : Box q => (x i).val) hτeq
            have h1i := hγδ i
            have h2i := hle i
            dsimp only [τ, γ] at hti h1i
            omega)
          exact lt_irrefl _ (hδeq ▸ hδβ)
        · exfalso
          have hβδ : deglexLT β δ := deglexLT_add (γ := γ) h1
            (fun i => by dsimp only [γ]; have := hle i; omega)
            (fun i => by dsimp only [τ]; have := hγδ i; omega)
          exact lt_irrefl _ (lt_trans hδβ hβδ)
      exact hflt τ hτα
    · rfl

/-- **Prime-Power Box Sperner Cotangent Bound:** for every prime `p`, characteristic-`p` field `F`,
exponents `e : Fin m → ℕ`, and ideal `J ≤ F[∏_{i : Fin m} ZMod (p ^ e i)]` (not necessarily
monomial), `cotangentDim F J ≤ middleLevelWidth (fun i => p ^ e i)`. -/
theorem cotangentDim_ideal_le_middleLevelWidth (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] {m : ℕ} (e : Fin m → ℕ)
    (J : Ideal (AddMonoidAlgebra F (∀ i : Fin m, ZMod (p ^ e i)))) :
    cotangentDim F J ≤ middleLevelWidth (fun i => p ^ e i) := by
  classical
  let q : Fin m → ℕ := fun i => p ^ e i
  have hqpos : ∀ i, 0 < q i := fun i => pow_pos (Fact.out : p.Prime).pos _
  have : ∀ i, NeZero (q i) := fun i => ⟨(hqpos i).ne'⟩
  let P := ∀ i : Fin m, ZMod (q i)
  let coord := boxMonomCoord F p e
  let D := lmSet coord (J.restrictScalars F) \ lmSet coord ((augIdeal F P • J).restrictScalars F)
  have hsub : lmSet coord ((augIdeal F P • J).restrictScalars F) ⊆
      lmSet coord (J.restrictScalars F) := fun α hα => by
    rcases (Finset.mem_filter.mp hα).2 with ⟨f, hf, hlm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f,
      smul_le_right (I := augIdeal F P) (N := J) hf, hlm⟩
  have hanti : ∀ α ∈ D, ∀ β ∈ D, boxLE α β → α = β := fun α hα β hβ hle => by
    by_contra hne
    exact (Finset.mem_sdiff.mp hβ).2
      (lmSet_augIdeal_smul_of_boxLT F p e J (Finset.mem_sdiff.mp hα).1 hle hne)
  have hcardD : D.card ≤ middleLevelWidth (fun i => p ^ e i) :=
    antichain_card_le_middleLevelWidth q hqpos D hanti
  have : FiniteDimensional F (AddMonoidAlgebra F P) :=
    Module.Finite.of_basis (AddMonoidAlgebra.basis P F)
  have hq := cotangentDim_add_finrank_augIdeal_smul F J
  have hdJ := finrank_eq_card_lmSet coord _ (J.restrictScalars F) rfl
  have hdM := finrank_eq_card_lmSet coord _ ((augIdeal F P • J).restrictScalars F) rfl
  have hsdiff : D.card = (lmSet coord (J.restrictScalars F)).card -
      (lmSet coord ((augIdeal F P • J).restrictScalars F)).card :=
    Finset.card_sdiff_of_subset hsub
  have hcard_le := Finset.card_le_card hsub
  rw [hdJ, hdM] at hq
  omega

end Cslib.Catalytic.BoxSperner
