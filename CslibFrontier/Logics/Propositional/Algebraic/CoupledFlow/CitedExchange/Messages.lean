/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Counting

/-!
# Cited Res(⊕) exchange: `Messages`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
variable {I J : Type} {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}
open Cslib.Communication.Lifting
variable [Fintype I] {D : Domain I b}

open Classical in
/-- The domain includes *all* parity facts in force. Even the intermediate
inferences of a comparison certificate can be conditional on this domain. -/
inductive Proof (w : ℕ) (H : I → Finset J) (Γ : Set (Term I b)) (D : Domain I b) : ℕ → Prop
  | count {s : ℕ} (p : Counter H Γ D s) : Proof w H Γ D s
  | poly {K : Type} [Field K] {G ls : List (MvPolynomial (Literal (Bit I b)) K)}
      (input : ∀ p ∈ G, InputPoly H Γ D p) (pr : PC.IsProof G ls) (one : 1 ∈ ls) :
      Proof w H Γ D (PC.size ls)
  | alg {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Bit I b)) (hw : ∀ i, Degree w (π i))
      (ref : IsSemanticRefutation (Assumptions H Γ D) fun j => Z (π j).eval) :
      Proof w H Γ D (topProductTerms π).ncard
open Classical in
/-- The part of the domain `D` on which the path term `P` holds. -/
def onPath (P : Term I b) (D : Domain I b) : Domain I b := {z | z ∈ D ∧ Holds P z}

open Classical in
/-- Clauses and parity equations persist down the branch. A parity
publication refutes its opposite under every existing assumption. -/
inductive Exchange (w : ℕ) (H : I → Finset J) :
    Term I b → Set (Term I b) → Domain I b → ℕ → Prop
  | stop {P Γ D : _} (done : ∅ ∈ Γ) : Exchange w H P Γ D 0
  | query {P Γ D s t : _} (i : Bit I b)
      (left : Exchange w H (insert (i, false) P) Γ D s)
      (right : Exchange w H (insert (i, true) P) Γ D t) :
      Exchange w H P Γ D (s+t + 1)
  | clause {P C Γ D k s : _}
      (proof : Proof w H Γ (onPath (P ∪ C) D) k)
      (tail : Exchange w H P (insert C Γ) D s) : Exchange w H P Γ D (k + 2+s)
  | parity {P Γ D k s : _} (q : Equation I b)
      (proof : Proof w H Γ (onPath P D \ q.set) k)
      (tail : Exchange w H P Γ (D ∩ q.set) s) : Exchange w H P Γ D (k + 2+s)
open Classical in
private theorem Proof.hit (proof : Proof w H Γ D s) {z : Bit I b → Bool}
    (hz : z ∈ D) : ∃ T, Available H Γ T ∧ Holds T z := by
  cases proof with
  | poly input pr one =>
    obtain ⟨p,hp,miss⟩ := pr.exists_eval_ne_zero one (Literal.toPolyAssignment _ z)
    rcases input p hp with h | ⟨T,ht,c,eval⟩
    · exact (miss (h z hz)).elim
    exact ⟨T,ht,by by_contra bad; exact miss ((eval z hz).trans (ite_eq_right bad))⟩
  | alg π _ ref =>
    by_contra miss
    apply ref.not_exists_forall_mem
    refine ⟨z,fun B hB => ?_⟩
    obtain ⟨T,hT⟩ := hB
    by_contra bad
    exact miss ⟨T,hT z hz bad⟩
  | count pr =>
    let x := z ∘ Sum.inl
    let y := z ∘ Sum.inr
    have eq : Sum.elim x y = z := by ext i; cases i <;> rfl
    have h : Sum.elim x y ∈ D := eq.symm ▸ hz
    rw [← eq]
    suffices ∀ j, (pr.score j).test x y → ∃ T, Answer H Γ x y T from
      this _ (pr.top x y h)
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro e
      rcases pr.step j with ⟨T,leaf⟩ | ⟨i,k,step⟩
      · exact ⟨T,leaf x y h e⟩
      exact (step x y h e).elim (ih _ i.isLt) (ih _ k.isLt)
open Classical in
theorem Proof.reject (p : Proof w H Γ D s) {z : Bit I b → Bool}
    (cover : Cover H (read z)) (good : ∀ T ∈ Γ, ¬ Holds T z) : z ∉ D := by
  intro hz
  obtain ⟨T,h|⟨_,j,hj,bad⟩,ht⟩ := p.hit hz
  · exact good T h ht
  exact bad z ht (cover j hj)
open Classical in
theorem Exchange.sound (pr : Exchange w H P Γ D s) {z : Bit I b → Bool}
    (cover : Cover H (read z)) (hp : Holds P z) (good : ∀ T ∈ Γ, ¬ Holds T z) (hz : z ∈ D) :
    False := by
  induction pr with
  | stop done => exact good ∅ done (by simp [Holds])
  | @query P Γ D s t i _ _ il ir =>
    have step : Holds (insert (i,z i) P) z := by
      intro l hl
      rcases mem_insert.mp hl with rfl | hm
      · rfl
      exact hp l hm
    cases h : z i
    · exact il (h ▸ step) good hz
    · exact ir (h ▸ step) good hz
  | clause proof _ ih =>
    refine ih hp (Set.forall_mem_insert.mpr ⟨fun hit => ?_,good⟩) hz
    exact proof.reject cover good ⟨hz,fun l hl => (mem_union.mp hl).elim (hp l) (hit l)⟩
  | parity q proof _ ih =>
    exact ih hp good ⟨hz,by by_contra h; exact proof.reject cover good ⟨⟨hz,hp⟩,h⟩⟩

open Classical in
/-- Embedding of the earlier CP, parity-resolution and PCR certificate
with unchanged cost, even under an additional public domain. -/
theorem of_cert (p : Combined.Cert w H Γ P C s) :
    Proof w H Γ (onPath (P ∪ C) D) s := by
  have pins {z} (h : z ∈ onPath (P ∪ C) D) : Holds P z ∧ Holds C z :=
    ⟨fun l m => h.2 l (mem_union_left _ m), fun l m => h.2 l (mem_union_right _ m)⟩
  cases p with
  | old p =>
    cases p with
    | pcr input pr one =>
      refine .poly ?_ pr one
      intro p hp
      rcases input p hp with h | ⟨T,ht,c,eval⟩
      · exact .inl fun z hz => h z (pins hz).1 (pins hz).2
      exact .inr ⟨T,ht,c,fun z hz => eval z (pins hz).1 (pins hz).2⟩
    | dag dag =>
      refine .count ⟨fun j => ⟨dag.aliceWeight j,dag.bobWeight j⟩,dag.root,
        fun x y _ => dag.rootUniv x y,fun j => ?_⟩
      rcases dag.step j with ⟨T,h⟩ | ⟨i,k,h⟩
      · exact .inl ⟨T, fun x y hz e => h x y e (pins hz).1 (pins hz).2⟩
      exact .inr ⟨i,k,fun x y _ => h x y⟩
  | alg π hw ref =>
    refine .alg π hw ⟨fun j => ?_,ref.2⟩
    rcases ref.1 j with h | h
    · obtain ⟨T,ht⟩ := h
      exact .inl ⟨T,fun z hz bad => ht z bad (pins hz).1 (pins hz).2⟩
    exact .inr h
open Classical in
theorem of_tree (pr : Combined.Tree w H P Γ s) : Exchange w H P Γ D s := by
  induction pr with
  | stop done => exact .stop done
  | query i _ _ il ir => exact .query i il ir
  | publish cert _ ih => exact .clause (of_cert cert) ih
open Classical in
theorem refutable_iff (hc : Cubic H) :
    (∃ s, Exchange w (b := b) H ∅ ∅ Set.univ s) ↔ ¬ ∃ x, Cover H x := by
  constructor
  · rintro ⟨s,pr⟩ ⟨x,hx⟩
    apply pr.sound (z := place (fun _ => (false, false)) (plain b x)) _
      (by simp [Holds]) (by simp) (Set.mem_univ _)
    rwa [lookup]
  intro h
  obtain ⟨s,p⟩ := (tree_iff (w := w) (b := b) hc).mpr h
  exact ⟨s,of_tree p⟩

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
