/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.SymmetricSubdirect
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! # Tests for `CslibFrontier.Logics.Polymorphism.SymmetricSubdirect` -/

public section

namespace CslibFrontierTests.Logics.Polymorphism.SymmetricSubdirect

open Cslib.Logic.Polymorphism

/-- Concrete Boolean join-semilattice `SymAlg Bool`. -/
def joinBoolAlg : SymAlg Bool where
  op r _ x := decide (∃ i : Fin r, x i = true)
  op_perm _ x σ := decide_eq_decide.mpr
    ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
  op_idem hr a := by
    have : Nonempty (Fin _) := ⟨⟨0, hr⟩⟩
    cases a <;> simp

/-- Concrete nontrivial instantiation of `helly2_ternary_absorbing` on four coordinate-absorbing
subalgebras of `Fin 4 → joinBoolAlg` absorbed by the ternary join term. -/
example :
    let F : Fin 4 → Set (Fin 4 → Bool) := fun k => {f | f k = true}
    (⋂ k : Fin 4, F k).Nonempty := by
  intro F
  let P := SymAlg.pi fun _ : Fin 4 => joinBoolAlg
  let t : SymTerm 3 := SymTerm.op 3 (by decide) ![.var 0, .var 1, .var 2]
  have habs : ∀ k : Fin 4, IsAbsorbingInBy P t (F k) Set.univ := fun k =>
    ⟨fun hr x hx =>
        decide_eq_true (p := ∃ i, x i k = true) ⟨⟨0, hr⟩, hx _⟩,
      isSubalg_univ P, Set.subset_univ _, fun x j _ hx => by
        let i₀ : Fin 3 := if j = 0 then 1 else 0
        have hne : i₀ ≠ j := by fin_cases j <;> decide
        change decide (∃ i : Fin 3, x i k = true) = true
        exact decide_eq_true (p := ∃ i : Fin 3, x i k = true) ⟨i₀, hx i₀ hne⟩⟩
  exact helly2_ternary_absorbing (by decide : 0 < 4) F habs fun _ _ =>
    ⟨fun _ => true, rfl, rfl⟩

/-- Concrete 3-element cyclic tournament `SymAlg (Fin 3)` in which `a + 1` absorbs `{a, a + 1}` and
full 3-element subsets map to `0`. -/
def tourAlg : SymAlg (Fin 3) where
  op r hr x :=
    let S : Finset (Fin 3) := Finset.univ.image x
    if S = {0, 1} then 1 else if S = {1, 2} then 2 else if S = {0, 2} then 0
    else if S.card = 1 then x ⟨0, hr⟩ else 0
  op_perm hr x σ := by
    have hS : Finset.univ.image (x ∘ σ) = Finset.univ.image x := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
    simp only [hS]
    split_ifs with _ _ _ hc
    · rfl
    · rfl
    · rfl
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
      have hmem : ∀ i, x i = v := fun i =>
        Finset.mem_singleton.mp (hv ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
      exact (hmem (σ ⟨0, hr⟩)).trans (hmem ⟨0, hr⟩).symm
    · rfl
  op_idem hr a := by
    have hS : (Finset.univ.image fun _ : Fin _ => a) = {a} :=
      Finset.image_const ⟨⟨0, hr⟩, Finset.mem_univ _⟩ a
    simp only [hS]
    fin_cases a <;> decide

private theorem tourAlg_op_edge (a : Fin 3) {k : ℕ} (hk : 0 < k) (z : Fin k → Fin 3)
    (hz : ∀ i, z i = a ∨ z i = a + 1) (hex : ∃ i, z i = a + 1) :
    tourAlg.op k hk z = a + 1 := by
  obtain ⟨i₁, hi₁⟩ := hex
  by_cases hza : ∃ i, z i = a
  · obtain ⟨i₀, hi₀⟩ := hza
    have hS : Finset.univ.image z = {a, a + 1} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ hz i, fun h => h.elim (fun h => ⟨i₀, hi₀.trans h.symm⟩)
        (fun h => ⟨i₁, hi₁.trans h.symm⟩)⟩
    simp only [tourAlg, hS]
    fin_cases a
    · simp
    · rw [ite_eq_right (by decide), ite_eq_left (by decide)]; rfl
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; rfl
  · have hall : z = fun _ => a + 1 := funext fun i => (hz i).resolve_left fun h => hza ⟨i, h⟩
    simpa [hall] using tourAlg.op_idem hk (a + 1)

private theorem tourAlg_exists_var {r : ℕ} (t : SymTerm r) :
    ∃ j : Fin r, ∀ (a : Fin 3) (y : Fin r → Fin 3),
      (∀ i, y i = a ∨ y i = a + 1) → y j = a + 1 → t.eval tourAlg y = a + 1 := by
  have hsub : ∀ a : Fin 3, IsSubalg tourAlg ({a, a + 1} : Set (Fin 3)) := fun a _ hs z hz => by
    by_cases hex : ∃ m, z m = a + 1
    · exact Or.inr (tourAlg_op_edge a hs z hz hex)
    · have hall : z = fun _ => a := funext fun m => (hz m).resolve_right fun h => hex ⟨m, h⟩
      simpa [hall] using Or.inl (tourAlg.op_idem hs a)
  have hmem : ∀ (a : Fin 3) {r : ℕ} (s : SymTerm r) (y : Fin r → Fin 3),
      (∀ i, y i = a ∨ y i = a + 1) → s.eval tourAlg y ∈ ({a, a + 1} : Set (Fin 3)) := by
    intro a _ s y hy
    induction s with
    | var i => exact hy i
    | op k hk ts ih => exact hsub a hk _ ih
  induction t with
  | var j => exact ⟨j, fun _ _ _ hj => hj⟩
  | op k hk ts ih =>
    obtain ⟨j, hj⟩ := ih ⟨0, hk⟩
    exact ⟨j, fun a y hy hyj =>
      tourAlg_op_edge a hk _ (fun i => hmem a (ts i) y hy) ⟨⟨0, hk⟩, hj a y hy hyj⟩⟩

theorem tourAlg_isAbsFree23 : IsAbsFree23 tourAlg := fun _ _ B ⟨a₀, ha₀⟩ hne ⟨t, hB⟩ => by
  obtain ⟨j, hj⟩ := tourAlg_exists_var t
  have hsucc : ∀ a ∈ B, a + 1 ∈ B := fun a ha => by
    let y := fun i => if i = j then a + 1 else a
    have hmem : t.eval tourAlg y ∈ B :=
      hB.2.2.2 y j (fun _ => trivial) fun i hi => by simp [y, hi, ha]
    rwa [hj a y (fun i => by by_cases h : i = j <;> simp [y, h]) (by simp [y])] at hmem
  refine hne (Set.eq_univ_of_forall fun b => ?_)
  have h1 := hsucc a₀ ha₀
  have h2 := hsucc (a₀ + 1) h1
  fin_cases a₀ <;> fin_cases b <;> assumption

/-- The 3-element cyclic tournament algebra `tourAlg` is congruence-simple. -/
theorem tourAlg_isSimple : SymCong.IsSimple tourAlg := by
  refine ⟨⟨0, 1, by decide⟩, fun θ => ?_⟩
  by_cases h : ∃ a b : Fin 3, a ≠ b ∧ θ.r a b
  · refine Or.inr ?_; ext x y; refine ⟨fun _ => trivial, fun _ => ?_⟩
    obtain ⟨a, b, hab, hr⟩ := h
    have hop : ∀ u v w : Fin 3, θ.r u v → θ.r (tourAlg.op2 u w) (tourAlg.op2 v w) :=
      fun u v w huv => θ.op_rel (by decide : 0 < 2) ![u, w] ![v, w] fun i => by
        fin_cases i
        · exact huv
        · exact θ.refl w
    have h01_02 : θ.r 0 1 → θ.r 0 2 := fun h01 => by
      have := hop 0 1 2 h01
      rwa [show tourAlg.op2 0 2 = 0 by decide, show tourAlg.op2 1 2 = 2 by decide] at this
    have h12_10 : θ.r 1 2 → θ.r 1 0 := fun h12 => by
      have := hop 1 2 0 h12
      rwa [show tourAlg.op2 1 0 = 1 by decide, show tourAlg.op2 2 0 = 0 by decide] at this
    have h20_21 : θ.r 2 0 → θ.r 2 1 := fun h20 => by
      have := hop 2 0 1 h20
      rwa [show tourAlg.op2 2 1 = 2 by decide, show tourAlg.op2 0 1 = 1 by decide] at this
    have ⟨h01, h02⟩ : θ.r 0 1 ∧ θ.r 0 2 := by
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact ⟨hr, h01_02 hr⟩
      · exact ⟨θ.trans hr (h20_21 (θ.symm hr)), hr⟩
      · exact ⟨θ.symm hr, h01_02 (θ.symm hr)⟩
      · exact (hab rfl).elim
      · have h01' := θ.symm (h12_10 hr); exact ⟨h01', h01_02 h01'⟩
      · exact ⟨θ.trans (θ.symm hr) (h20_21 hr), θ.symm hr⟩
      · have h01' := θ.symm (h12_10 (θ.symm hr)); exact ⟨h01', h01_02 h01'⟩
      · exact (hab rfl).elim
    have h0 : ∀ z : Fin 3, θ.r 0 z := fun z => by
      fin_cases z
      · exact θ.refl 0
      · exact h01
      · exact h02
    exact θ.trans (θ.symm (h0 x)) (h0 y)
  · refine Or.inl ?_; ext x y; refine ⟨fun hxy => ?_, fun hxy => hxy ▸ θ.refl x⟩
    by_contra hne
    exact h ⟨x, y, hne, hxy⟩

/-- Concrete nontrivial instantiation of `cong_prod_simple_eq_proj`,
`exists_subdirect_pi_simple_basis`, `subdirect_pi_simple_mem_iff`, and `chinese_remainder_surj` on
finite products of the 3-element simple absorption-free algebra `tourAlg` (including the 9-element
subdirect subalgebra `Z = {z : Fin 3 → Fin 3 | z 2 = z 0} ⊊ Fin 3 → Fin 3` and the 9-element
non-simple product `tourAlg.prod tourAlg`). -/
example :
    let Z : Set (Fin 3 → Fin 3) := {z | z 2 = z 0}
    (∃ S : Finset (Fin 3),
      Function.Bijective (fun (w : Z) (i : ↥S) => w.val i.val) ∧
      ∀ i : Fin 3, ∃ j ∈ S, {p : Fin 3 × Fin 3 | ∃ w ∈ Z, w i = p.1 ∧ w j = p.2} ≠ Set.univ) ∧
    (∀ z : Fin 3 → Fin 3, z ∈ Z ↔ ∀ i j : Fin 3, ∃ w ∈ Z, w i = z i ∧ w j = z j) ∧
    (∀ θ : SymCong (tourAlg.prod tourAlg),
      θ = SymCong.bot _ ∨ θ = SymCong.top _ ∨
        (∀ p q, θ.r p q ↔ p.1 = q.1) ∨ (∀ p q, θ.r p q ↔ p.2 = q.2)) ∧
    Function.Surjective (fun (p : Fin 3 × Fin 3)
      (θ : {θ : SymCong (tourAlg.prod tourAlg) // SymCong.IsMaxCong θ}) =>
        θ.val.mkHom.toFun p) := by
  intro Z
  have hZ : IsSubalg (SymAlg.pi fun _ : Fin 3 => tourAlg) Z := fun hr x hx => by
    simp only [Z, Set.mem_ofPred_eq, SymAlg.pi_op]
    exact congrArg (tourAlg.op _ hr) (funext hx)
  have hSub : ∀ (i : Fin 3) (b : Fin 3), ∃ z ∈ Z, z i = b := fun _ b =>
    ⟨fun _ => b, rfl, rfl⟩
  exact ⟨exists_subdirect_pi_simple_basis (fun _ => tourAlg_isAbsFree23)
      (fun _ => tourAlg_isSimple) hZ ⟨fun _ => 0, rfl⟩ hSub,
    subdirect_pi_simple_mem_iff (fun _ => tourAlg_isAbsFree23) (fun _ => tourAlg_isSimple)
      hZ ⟨fun _ => 0, rfl⟩ hSub,
    cong_prod_simple_eq_proj tourAlg_isAbsFree23 tourAlg_isSimple tourAlg_isAbsFree23
      tourAlg_isSimple,
    chinese_remainder_surj (tourAlg_isAbsFree23.prod tourAlg_isAbsFree23)⟩

/--
info: 'Cslib.Logic.Polymorphism.helly2_ternary_absorbing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Logic.Polymorphism.helly2_ternary_absorbing

/--
info: 'Cslib.Logic.Polymorphism.diag_inter_nonempty_of_abs3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Logic.Polymorphism.diag_inter_nonempty_of_abs3

/--
info: 'Cslib.Logic.Polymorphism.cong_pi_simple_eq_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Logic.Polymorphism.cong_pi_simple_eq_proj

/--
info: 'Cslib.Logic.Polymorphism.subdirect_pi_simple_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Logic.Polymorphism.subdirect_pi_simple_mem_iff

/--
info: 'Cslib.Logic.Polymorphism.chinese_remainder_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Logic.Polymorphism.chinese_remainder_surj

end CslibFrontierTests.Logics.Polymorphism.SymmetricSubdirect
