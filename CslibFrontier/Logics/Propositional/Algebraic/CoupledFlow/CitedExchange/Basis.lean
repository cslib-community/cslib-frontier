/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Derive

/-!
# Cited Res(⊕) exchange: `Basis`
-/

public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.Majority

variable {V : Type} [Fintype V] {w l : ℕ} {G U : Set (Fn V)}

omit [Fintype V] in
open Classical in
private theorem span_line {p : SigmaPiSigmaPi V} (ok : Uses w U p) :
    p.eval ∈ Submodule.span K₂ U := by
  induction p with
  | nil => exact (Submodule.span K₂ U).zero_mem
  | cons T p ih =>
    rw [SigmaPiSigmaPi.eval_cons]
    apply Submodule.add_mem
    · by_cases e : T.eval = 0
      · rw [e]; exact Submodule.zero_mem _
      exact Submodule.subset_span (ok.2 T List.mem_cons_self e)
    · apply ih
      exact ⟨fun T h => ok.1 _ (List.mem_cons_of_mem _ h),
        fun T h => ok.2 _ (List.mem_cons_of_mem _ h)⟩
omit [Fintype V] in
open Classical in
private theorem basis_size [Finite V] {E : Set (Fn V)}
    (ind : LinearIndependent K₂ (Subtype.val : E → Fn V)) (le : E ⊆ Submodule.span K₂ U) :
    E.ncard ≤ U.ncard := by
  let := Fintype.ofFinite V
  have he : Set.range (Subtype.val : E → Fn V) = E := by ext; simp
  have m : Submodule.span K₂ E ≤ Submodule.span K₂ U := Submodule.span_le.mpr le
  have card := (Submodule.finrank_mono m).trans (finrank_span_le_card U)
  have eq := finrank_span_eq_card ind
  rw [he] at eq
  rw [eq, Set.toFinset_card] at card
  simpa only [Set.fintypeCard_eq_ncard] using card

omit [Fintype V] in
open Classical in
/-- Strengthen arbitrary individually weakened axioms. Pay for at most one
additional product per dimension of the initial functions, independently of
the number of lines or the widths of the weakened clauses. -/
theorem strengthen [Finite V] (π : Fin l → SigmaPiSigmaPi V)
    (hw : ∀ i, Degree w (π i))
    {init : Set (Set (V → Bool))}
    (valid : IsSemanticRefutation init (fun j => Z (π j).eval))
    (cover : ∀ B ∈ init, ∃ f ∈ G, Z f ⊆ B)
    (simple : ∀ f ∈ G, ∀ U, f ∈ U → Repr w U f) :
    ∃ (m : ℕ) (σ : Fin m → SigmaPiSigmaPi V), (∀ i, Degree w (σ i)) ∧
      IsSemanticRefutation (Z '' G) (fun j => Z (σ j).eval) ∧
      (topProductTerms σ).ncard ≤ 2 * (topProductTerms π).ncard := by
  let := Fintype.ofFinite V
  let R := topProductTerms π
  let E : Set (Fn V) := {f | (∃ i, (π i).eval = f) ∧ Z f ∈ init}
  have uses (j) : Uses w R (π j) :=
    ⟨hw j,fun T ht ne => ⟨ne,j,T,ht,rfl⟩⟩
  obtain ⟨B,sub,eq,ind⟩ := exists_linearIndependent K₂ E
  have card : B.ncard ≤ R.ncard := by
    apply basis_size ind
    intro f hf
    obtain ⟨⟨j,rfl⟩,_⟩ := sub hf
    exact span_line (uses j)
  choose g legal withg using fun f : B => cover _ (sub f.property).2
  let U := R ∪ Set.range g
  have ub : U.ncard ≤ 2 * R.ncard := by
    have rb : (Set.range g).ncard ≤ B.ncard := by
      have h := Set.ncard_image_le (f := g) (Set.toFinite Set.univ)
      simpa only [Set.image_univ, Set.ncard_univ, Nat.card_coe_set_eq] using h
    exact (Set.ncard_union_le _ _).trans
      ((Nat.add_le_add_left (rb.trans card) _).trans (by omega))
  have rep (i) : Repr w U (π i).eval :=
    ⟨π i,⟨hw i,fun T ht ne => .inl ((uses i).2 T ht ne)⟩,rfl⟩
  have basis (f) (hf : f ∈ B) : Build w G U f := by
    let x : B := ⟨f,hf⟩
    have p : Build w G U (g x) :=
      Build.axiom (legal x) (simple _ (legal x) U (.inr ⟨x,rfl⟩))
    obtain ⟨j,e⟩ := (sub hf).1
    exact p.infer p (e ▸ rep j) (fun _ hx => withg x hx.1)
  have built (j : Fin l) : Build w G U (π j).eval := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rcases valid.1 j with h | h | ⟨i,k,il,kl,e⟩
      · apply build_span basis
        rw [eq]
        exact Submodule.subset_span ⟨⟨j,rfl⟩,h⟩
      · exact fun A => A.push (π j) ⟨hw j,fun T ht ne => .inl ((uses j).2 _ ht ne)⟩
          (.inr (.inl h))
      exact (ih i il).infer (ih k kl) (rep j) e
  obtain ⟨j,hj⟩ := valid.2
  obtain ⟨D,_,i,hi⟩ := built j ⟨0,Fin.elim0,fun j => j.elim0,fun j => j.elim0⟩
  refine ⟨D.n,D.line,fun i => (D.ok i).1,⟨D.valid,i,?_⟩,?_⟩
  · exact (congrArg Z hi).trans hj
  refine (Set.ncard_le_ncard ?_ (Set.toFinite U)).trans ub
  rintro f ⟨ne,k,T,ht,rfl⟩
  exact (D.ok k).2 T ht ne

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
