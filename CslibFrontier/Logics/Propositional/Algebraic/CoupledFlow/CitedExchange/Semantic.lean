/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Guards
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Basis

/-!
# Cited Res(⊕) exchange: `Semantic`
-/

public section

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
omit [Fintype I] [Fintype V] in
open Classical in
theorem restrict_degree (φ : Word w I → V → Bool) {l : ℕ} (π : Fin l → SigmaPiSigmaPi V)
    (lin : ∀ i, (fun z => bitVal K₂ (φ z i)) ∈ lowDegree K₂ (Raw w I) 1)
    (hw : ∀ i, Degree w (π i)) : Bottom (fun j => pullbackSigmaPiSigmaPi φ (π j)) := by
  intro j T ht p hp
  obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact comp_mem_lowDegree lin (hw j U hu q hq)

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
    (hp : Short ρ t P) (bank : Valid F ρ t P Γ) :
    Real.exp (loss w * mass w (Fintype.card I) t) ≤ 4 * (topProductTerms π).ncard := by
  let φ := ψ wide ρ a v
  have pins (z) : Holds (P ∪ C) (φ z) :=
    transfer hit fun i hi => by simp [patch,av,hi]
  let L := fun i => pullbackSigmaPiSigmaPi φ (π i)
  have der : IsSemanticRefutation (Set.preimage φ '' Initial H Γ P C)
      (fun i => Z (L i).eval) := by
    simp only [L,Z,eval_pullbackSigmaPiSigmaPi]
    exact valid.preimage φ
  have room := (scale_min w t).trans hd
  have prior := fun T => row_safe (t := t) st hc hr (by omega) hp bank (T := T)
  obtain ⟨low,proj⟩ := licensed wide v sz (by omega) av eq hit prior
  obtain ⟨m,σ,degree,ref,cost⟩ := strengthen L
    (restrict_degree φ π (ψ_degree wide ρ a v) hw) der (input_cover (H := H) (Γ := Γ) pins)
    (simple wide pos v)
  have lower := term_bound pos proj (local_hard st ha) low hd hn
    σ degree ref
  refine lower.trans ?_
  have le := cost.trans (Nat.mul_le_mul_left 2 (ncard_topProductTerms_pullback_le φ π))
  exact_mod_cast (show 2 * (topProductTerms σ).ncard ≤ 4 * (topProductTerms π).ncard by omega)

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
