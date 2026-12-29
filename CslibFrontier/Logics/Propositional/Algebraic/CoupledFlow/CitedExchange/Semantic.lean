/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Guards

/-!
# Cited Res(⊕) exchange: `Semantic`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority
variable {I J : Type} [Fintype I] {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}


variable {V : Type} [Fintype V]
open Classical in
/-- Compose every factor of the product term `T` with `φ`, turning a product term over `V`
into one over the lifted variables. -/
def restrictTerm (φ : Word w I → V → Bool) (T : PiSigmaPi V) : PiSigmaPi (Raw w I) :=
  T.map fun p => p ∘ φ

omit [Fintype I] [Fintype V] in
open Classical in
theorem restrictTerm_eval (φ : Word w I → V → Bool) (f : PiSigmaPi V) :
    PiSigmaPi.eval (restrictTerm φ f) = f.eval ∘ φ := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    simp only [restrictTerm,List.map_cons,PiSigmaPi.eval,List.prod_cons] at ih ⊢
    rw [ih]
    rfl
open Classical in
/-- Apply `restrictTerm φ` to every product term of the line `g`. -/
def restrictLine (φ : Word w I → V → Bool) (g : SigmaPiSigmaPi V) : SigmaPiSigmaPi (Raw w I) :=
  g.map (restrictTerm φ)

omit [Fintype I] [Fintype V] in
open Classical in
theorem restrictLine_eval (φ : Word w I → V → Bool) (g : SigmaPiSigmaPi V) :
    (restrictLine φ g).eval = g.eval ∘ φ := by
  induction g with
  | nil => rfl
  | cons T g ih =>
    simp only [restrictLine,List.map_cons,SigmaPiSigmaPi.eval_cons,restrictTerm_eval] at ih ⊢
    rw [ih]
    rfl

omit [Fintype I] [Fintype V] in
open Classical in
theorem restrict_degree (φ : Word w I → V → Bool) {l : ℕ} (π : Fin l → SigmaPiSigmaPi V)
    (lin : ∀ i, (fun z => bitVal K₂ (φ z i)) ∈ lowDegree K₂ (Raw w I) 1)
    (hw : ∀ i, Degree w (π i)) : Bottom (fun j => restrictLine φ (π j)) := by
  intro j T ht p hp
  obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact comp_mem_lowDegree lin (hw j U hu q hq)

omit [Fintype I] in
omit [Fintype V] in
open Classical in
theorem restrict_cost [Finite V] (φ : Word w I → V → Bool) {l : ℕ}
    (π : Fin l → SigmaPiSigmaPi V) :
    (topProductTerms (fun j => restrictLine φ (π j))).ncard ≤ (topProductTerms π).ncard := by
  let := Fintype.ofFinite V
  let f (g : Fn V) := g ∘ φ
  have sub : topProductTerms (fun j => restrictLine φ (π j)) ⊆ f '' topProductTerms π := by
    rintro g ⟨ne,j,T,mem,eq⟩
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp mem
    rw [restrictTerm_eval] at eq
    refine ⟨U.eval,⟨?_,j,U,hu,rfl⟩,eq⟩
    intro bad
    exact ne (by rw [← eq,bad]; rfl)
  exact (Set.ncard_le_ncard sub ((Set.toFinite (topProductTerms π)).image f)).trans
    (Set.ncard_image_le (Set.toFinite (topProductTerms π)))


open Classical in
/-- The extra certificate case under the same restriction used by the
triangle DAG and PCR proof. Its private computation needs no extra pruning. -/
theorem semantic_step (st : Stable H F) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ b) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I)
    {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Bit I b)) (hw : ∀ i, Degree w (π i))
    (valid : IsSemanticRefutation (Initial H Γ P C) fun j => Z (π j).eval)
    (ha : a ∉ F) (sz : #a.vars ≤ 2 * t) (av : a.vars = SwitchedIndex.scope (P ∪ C))
    (v : I → Block b) (eq : a.bits = bit v) (hit : Holds (P ∪ C) (place ρ v))
    (hp : Short ρ t P) (bank : Bank F ρ t P Γ) :
    Real.exp (loss w * mass w (Fintype.card I) t) ≤ 4 * (topProductTerms π).ncard := by
  let φ := ψ wide ρ a v
  have pins (z) : Holds (P ∪ C) (φ z) :=
    transfer hit fun i hi => by simp [patch,av,hi]
  let L := fun i => restrictLine φ (π i)
  have der : IsSemanticRefutation (Set.preimage φ '' Initial H Γ P C)
      (fun i => Z (L i).eval) := by
    simp only [L,restrictLine_eval,Z,Function.comp_apply]
    exact valid.preimage φ
  have room := (scale_min w t).trans hd
  have prior := fun T => row_safe (t := t) st hc hr (by omega) hp bank (T := T)
  obtain ⟨low,proj⟩ := licensed wide v sz (by omega) av eq hit prior
  obtain ⟨m,σ,degree,ref,cost⟩ := strengthen L
    (restrict_degree φ π (ψ_degree wide ρ a v) hw) der (input_cover (H := H) (Γ := Γ) pins)
    (simple wide pos v)
  have lower := term_bound pos proj (local_hard st ha (by omega)) low hd (by omega) hn
    σ degree ref
  refine lower.trans ?_
  have le := cost.trans (Nat.mul_le_mul_left 2 (restrict_cost φ π))
  exact_mod_cast (show 2 * (topProductTerms σ).ncard ≤ 4 * (topProductTerms π).ncard by omega)

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
