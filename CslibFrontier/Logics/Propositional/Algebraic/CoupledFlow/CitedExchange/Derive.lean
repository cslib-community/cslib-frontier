/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Count
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaPiSize
public import Mathlib.Algebra.Field.ZMod

/-!
# Cited Res(⊕) exchange: `Derive`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.Majority

variable {V : Type} {w : ℕ}
open Classical in
/-- Functions from the Boolean cube on `V` to `K₂`. -/
abbrev Fn (V : Type) := (V → Bool) → K₂
open Classical in
/-- The zero set of `f`. -/
def Z (f : Fn V) : Set (V → Bool) := {x | f x = 0}
open Classical in
/-- Every factor of every product term of the line `g` has degree at most `w`. -/
def Degree (w : ℕ) (g : SigmaPiSigmaPi V) :=
  ∀ T ∈ g, ∀ p ∈ T, p ∈ lowDegree K₂ V w
open Classical in
/-- The line `g` has bottom degree at most `w`, and each of its product terms with a nonzero
value lies in the pool `U`. -/
def Uses (w : ℕ) (U : Set (Fn V)) (g : SigmaPiSigmaPi V) :=
  Degree w g ∧ ∀ T ∈ g, T.eval ≠ 0 → T.eval ∈ U

open Classical in
/-- Finite semantic derivation using only functions in the specified product pool. -/
structure Book (w : ℕ) (G U : Set (Fn V)) where
  /-- Number of lines. -/
  n : ℕ
  /-- The lines of the derivation. -/
  line : Fin n → SigmaPiSigmaPi V
  ok : ∀ i, Uses w U (line i)
  valid : IsSemanticDerivation (Z '' G) fun i => Z (line i).eval

variable {G U : Set (Fn V)} {f g h : Fn V}
open Classical in
/-- Some line of `A` evaluates to `f`. -/
def Book.Has (A : Book w G U) (f : Fn V) := ∃ i, (A.line i).eval = f
open Classical in
/-- `B` has every function that `A` has. -/
def Book.Keep (A B : Book w G U) := ∀ f, A.Has f → B.Has f

open Classical in
/-- Append one line preserving all earlier functions. -/
theorem Book.push (A : Book w G U) (p : SigmaPiSigmaPi V) (ok : Uses w U p)
    (step : Z p.eval ∈ Z '' G ∨ Z p.eval = Set.univ ∨
      ∃ i j, Z (A.line i).eval ∩ Z (A.line j).eval ⊆ Z p.eval) :
    ∃ B : Book w G U, A.Keep B ∧ B.Has p.eval := by
  let L : Fin (A.n + 1) → SigmaPiSigmaPi V := Fin.snoc A.line p
  have old (j : Fin A.n) : L j.castSucc = A.line j := Fin.snoc_castSucc _ _ _
  have last : L (Fin.last A.n) = p := Fin.snoc_last _ _
  refine ⟨⟨A.n + 1,L,?_,?_⟩,?_,?_⟩
  · intro j
    cases j using Fin.lastCases with
    | last => rwa [last]
    | cast j => rw [old]; exact A.ok j
  · intro j
    cases j using Fin.lastCases with
    | last =>
      simp only [last]
      rcases step with r | r | ⟨i,j,e⟩
      · exact .inl r
      · exact .inr (.inl r)
      exact .inr (.inr ⟨i.castSucc,j.castSucc,Fin.castSucc_lt_last _,Fin.castSucc_lt_last _,
        by simpa only [old] using e⟩)
    | cast j =>
      simp only [old]
      rcases A.valid j with r | r | ⟨i,k,il,kl,e⟩
      · exact .inl r
      · exact .inr (.inl r)
      exact .inr (.inr ⟨i.castSucc,k.castSucc,Fin.castSucc_lt_castSucc_iff.mpr il,
        Fin.castSucc_lt_castSucc_iff.mpr kl,by simpa only [old] using e⟩)
  · rintro f ⟨i,rfl⟩
    exact ⟨i.castSucc,congrArg SigmaPiSigmaPi.eval (old i)⟩
  exact ⟨Fin.last A.n, congrArg SigmaPiSigmaPi.eval last⟩
open Classical in
/-- Every book extends to a book that has `f`. -/
def Build (w : ℕ) (G U : Set (Fn V)) (f : Fn V) :=
  ∀ A : Book w G U, ∃ B : Book w G U, A.Keep B ∧ B.Has f
open Classical in
/-- `f` is the value of a line that uses the pool `U` with bottom degree at most `w`. -/
def Repr (w : ℕ) (U : Set (Fn V)) (f : Fn V) :=
  ∃ p, Uses w U p ∧ p.eval = f
open Classical in
theorem Build.infer (hf : Build w G U f) (hg : Build w G U g)
    (rep : Repr w U h) (le : Z f ∩ Z g ⊆ Z h) : Build w G U h := by
  obtain ⟨p,hp,rfl⟩ := rep
  intro A
  obtain ⟨B,ab,i⟩ := hf A
  obtain ⟨C,bc,j⟩ := hg B
  obtain ⟨u,eu⟩ := bc _ i
  obtain ⟨v,ev⟩ := j
  obtain ⟨D,cd,m⟩ := C.push p hp (.inr (.inr ⟨u,v,by rwa [eu,ev]⟩))
  exact ⟨D,fun _ e => cd _ (bc _ (ab _ e)),m⟩
open Classical in
theorem Build.axiom (hf : f ∈ G) (rep : Repr w U f) : Build w G U f := by
  obtain ⟨p,hp,rfl⟩ := rep
  exact fun A => A.push p hp (.inl (Set.mem_image_of_mem _ hf))
open Classical in
theorem Build.zero : Build w G U 0 :=
  fun A => A.push [] (by simp [Uses,Degree]) (.inr (.inl (by ext; simp [Z])))
open Classical in
private theorem Build.repr (h : Build w G U f) : Repr w U f := by
  obtain ⟨B,_,i,e⟩ := h ⟨0,Fin.elim0,fun j => j.elim0,fun j => j.elim0⟩
  exact ⟨_,B.ok i,e⟩
open Classical in
theorem Build.add (hf : Build w G U f) (hg : Build w G U g) : Build w G U (f+g) := by
  apply hf.infer hg
  · obtain ⟨p,hp,rfl⟩ := hf.repr
    obtain ⟨q,hq,rfl⟩ := hg.repr
    refine ⟨p ++ q, ⟨?_,?_⟩,by simp [SigmaPiSigmaPi.eval]⟩
    · intro T ht
      exact (List.mem_append.mp ht).elim (hp.1 T) (hq.1 T)
    · intro T ht
      exact (List.mem_append.mp ht).elim (hp.2 T) (hq.2 T)
  rintro x ⟨(a : f x = 0),(b : g x = 0)⟩
  simp [Z,a,b]
open Classical in
theorem build_span {E : Set (Fn V)} (ok : ∀ g ∈ E, Build w G U g)
    (h : f ∈ Submodule.span K₂ E) : Build w G U f := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ok x hx
  | zero => exact Build.zero
  | add _ _ _ _ p q => exact p.add q
  | smul a x _ p =>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with e|e
    · rw [e,zero_smul]; exact Build.zero
    rw [e,one_smul]; exact p

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
