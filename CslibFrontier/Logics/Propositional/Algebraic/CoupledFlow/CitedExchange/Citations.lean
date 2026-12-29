/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.CitedCounting

/-!
# Cited Res(⊕) exchange: `Citations`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
open Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
open Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined ResLin
variable {I J : Type} {w b d t s m : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)} {Q : Set (Message I b)}
  {D R : Domain I b} {U : Finset I}
open Cslib.Communication.Lifting
variable [Fintype I]
variable {ok : Policy I b}

open Classical in
/-- D contains only the current path and the falsifier being tested.
Every nontrivial initial line or leaf cites a single source. -/
inductive Cert (w : ℕ) (H : I → Finset J) (Γ : Set (Term I b))
    (Q : Set (Message I b)) (D : Domain I b) : ℕ → Prop
  | count {s : ℕ} (p : Counter H Γ Q D s) : Cert w H Γ Q D s
  | poly {K : Type} [Field K] {G ls : List (MvPolynomial (Literal (Bit I b)) K)}
      (input : ∀ p ∈ G, Polynomial H Γ Q D p) (pr : PC.IsProof G ls) (one : 1 ∈ ls) :
      Cert w H Γ Q D (PC.size ls)
  | alg {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Bit I b)) (hw : ∀ i, Degree w (π i))
      (ref : IsSemanticRefutation (Inputs H Γ Q D) fun j => Z (π j).eval) :
      Cert w H Γ Q D (topProductTerms π).ncard
open Classical in
/-- The raw assignments on which the path term `P` holds. -/
def pins (P : Term I b) : Domain I b := {z | Holds P z}

open Classical in
/-- After a publication only its syntax enters the bank. In particular
the next certificate gets no assumption of joint satisfiability. -/
inductive Tree (ok : Policy I b) (w : ℕ) (H : I → Finset J) :
    Term I b → Set (Term I b) → Set (Message I b) → ℕ → Prop
  | stop {P Γ Q : _} (done : ∅ ∈ Γ) : Tree ok w H P Γ Q 0
  | query {P Γ Q s t : _} (i : Bit I b)
      (left : Tree ok w H (insert (i, false) P) Γ Q s)
      (right : Tree ok w H (insert (i, true) P) Γ Q t) :
      Tree ok w H P Γ Q (s+t + 1)
  | clause {P C Γ Q k s : _}
      (proof : Cert w H Γ Q (pins (P ∪ C)) k)
      (tail : Tree ok w H P (insert C Γ) Q s) : Tree ok w H P Γ Q (k + 2+s)
  | send {P Γ Q k s : _} (q : Message I b) (allow : ok q)
      (proof : Cert w H Γ Q (pins P \ region q) k)
      (tail : Tree ok w H P Γ (insert q Q) s) : Tree ok w H P Γ Q (k + 2+s)
open Classical in
theorem Tree.mono {ok' : Policy I b} (le : ∀ q, ok q → ok' q) (pr : Tree ok w H P Γ Q s) :
    Tree ok' w H P Γ Q s := by
  induction pr with
  | stop h => exact .stop h
  | query i _ _ l r => exact .query i l r
  | clause p _ t => exact .clause p t
  | send q a p _ t => exact .send q (le q a) p t
open Classical in
theorem Cert.hit (proof : Cert w H Γ Q D s) {z : Bit I b → Bool}
    (hz : z ∈ D) : ∃ R ∈ Pool H Γ Q, z ∈ R := by
  cases proof with
  | poly input pr one =>
    obtain ⟨p,hp,miss⟩ := pr.exists_eval_ne_zero one (Literal.toPolyAssignment _ z)
    rcases input p hp with h | ⟨R,mem,h⟩
    · exact (miss (h z hz)).elim
    exact ⟨R,mem,by by_contra bad; exact miss (h z hz bad)⟩
  | alg π _ ref =>
    by_contra miss
    apply ref.not_exists_forall_mem
    refine ⟨z,fun B hB => ?_⟩
    rcases hB with h | ⟨R,mem,h⟩
    · exact h hz
    by_contra bad
    exact miss ⟨R,mem,h z hz bad⟩
  | count pr =>
    let x := z ∘ Sum.inl
    let y := z ∘ Sum.inr
    have eq : Sum.elim x y = z := by ext i; cases i <;> rfl
    have h : Sum.elim x y ∈ D := eq.symm ▸ hz
    rw [← eq]
    suffices ∀ j, (pr.score j).test x y → ∃ R, Answer H Γ Q x y R from
      this _ (pr.top x y h)
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro e
      rcases pr.step j with ⟨T,leaf⟩ | ⟨i,k,step⟩
      · exact ⟨T,leaf x y h e⟩
      exact (step x y h e).elim (ih _ i.isLt) (ih _ k.isLt)
open Classical in
theorem Cert.reject (p : Cert w H Γ Q D s) {z : Bit I b → Bool}
    (cover : Cover H (read z)) (good : ∀ T ∈ Γ, ¬ Holds T z)
    (bank : ∀ q ∈ Q, z ∈ region q) : z ∉ D := by
  intro hz
  obtain ⟨R,h,hit⟩ := p.hit hz
  rcases h with ⟨T,h,rfl⟩ | ⟨q,h,rfl⟩
  · rcases h with m | ⟨_,j,hj,bad⟩
    · exact good T m hit
    exact bad z hit (cover j hj)
  exact hit (bank q h)
open Classical in
theorem Tree.sound (pr : Tree ok w H P Γ Q s) {z : Bit I b → Bool}
    (cover : Cover H (read z)) (hp : Holds P z) (good : ∀ T ∈ Γ, ¬ Holds T z)
    (bank : ∀ q ∈ Q, z ∈ region q) : False := by
  induction pr with
  | stop done => exact good ∅ done (by simp [Holds])
  | @query P Γ Q s t i _ _ il ir =>
    have step : Holds (insert (i,z i) P) z := by
      intro l hl
      rcases mem_insert.mp hl with rfl | hm
      · rfl
      exact hp l hm
    cases h : z i
    · exact il (h ▸ step) good bank
    · exact ir (h ▸ step) good bank
  | clause proof _ ih =>
    refine ih hp (Set.forall_mem_insert.mpr ⟨fun hit => ?_,good⟩) bank
    exact proof.reject cover good bank (fun l hl => (mem_union.mp hl).elim (hp l) (hit l))
  | send q _ proof _ ih =>
    refine ih hp good (Set.forall_mem_insert.mpr ⟨?_,bank⟩)
    by_contra h
    exact proof.reject cover good bank ⟨hp,h⟩

open Classical in
/-- Existing private certificates still work without reading any public
parity clause. -/
theorem of_private (p : Persistent.Proof w H Γ D s) : Cert w H Γ Q D s := by
  cases p with
  | poly input pr one =>
    refine .poly ?_ pr one
    intro p hp
    rcases input p hp with h|⟨T,av,c,h⟩
    · exact .inl h
    exact .inr ⟨_,.inl ⟨T,av,rfl⟩,fun z hz no => (h _ hz).trans (ite_eq_right no)⟩
  | count p =>
    refine .count ⟨p.score,p.root,p.top,fun j => ?_⟩
    rcases p.step j with ⟨T,h⟩|step
    · refine .inl ⟨{z | Holds T z},fun x y hz e => ?_⟩
      exact ⟨.inl ⟨T,(h x y hz e).1,rfl⟩,(h x y hz e).2⟩
    exact .inr step
  | alg π hw ref =>
    refine .alg π hw ⟨fun j => ?_,ref.2⟩
    rcases ref.1 j with h|other
    · obtain ⟨T,hT⟩ := h
      by_cases av : Available H Γ T
      · exact .inl (.inr ⟨_,.inl ⟨T,av,rfl⟩,fun z hz no => (hT z hz no).2⟩)
      exact .inl (.inl (fun z hz => by by_contra bad; exact av (hT z hz bad).1))
    exact .inr other
open Classical in
theorem of_combined (pr : Combined.Tree w H P Γ s) : Tree ok w H P Γ Q s := by
  induction pr with
  | stop done => exact .stop done
  | query i _ _ il ir => exact .query i il ir
  | publish cert _ ih =>
    have p := Persistent.of_cert (D := Set.univ) cert
    have e (U : Term I b) : onPath U Set.univ = pins U := by ext; simp [onPath,pins]
    rw [e] at p
    exact .clause (of_private p) ih
open Classical in
theorem iff_unsat (hc : Cubic H) :
    (∃ s, Tree ok w (b := b) H ∅ ∅ ∅ s) ↔ ¬ ∃ x, Cover H x := by
  constructor
  · rintro ⟨s,pr⟩ ⟨x,hx⟩
    apply pr.sound (z := place (fun _ => (false, false)) (plain b x)) _
      (by simp [Holds]) (by simp) (by simp)
    rwa [lookup]
  intro h
  obtain ⟨s,p⟩ := (tree_iff (w := w) (b := b) hc).mpr h
  exact ⟨s,of_combined p⟩
open Classical in
theorem one_citation {q} (hq : q ∈ Q) : region q ∈ Inputs H Γ Q D :=
  .inr ⟨_,.inr ⟨q,hq,rfl⟩,fun _ _ h => h⟩

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
