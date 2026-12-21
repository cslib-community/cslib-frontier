/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.CountLaw

/-!
# Views that read one coordinate of a mask: their law under a non-uniform mask law

A view `V ma pa mb pb` of two consecutive evaluations of a masked gadget reads the input masks
`ma`, `mb` and the fresh randomness `pa`, `pb` of the two evaluations. Under fresh inputs all four
are uniform. In a composed design the masks have some other law; this file gives conditions under
which the view's law is still its fresh law, when the view depends on the masks only through one
coordinate each (a lens into the mask, `Cslib.Probability.Lens`):

* `Cslib.Probability.ExactB`: for fixed `ma`, `pa`, the law of the view over `pb` depends on `mb`
  only through the coordinate;
* `Cslib.Probability.ExactA`: for fixed `mb`, the law of the view over `(pa, pb)` depends on `ma`
  only through the coordinate.

## Main results

* `Cslib.Probability.sameLaw_exact`: if the A coordinate of the true `ma` is uniform, and the B
  coordinate of the true `mb` is uniform over some extra randomness `r` for every value of the
  rest (and of `pa`), a view that is exact in A and in B has its fresh law.
* `Cslib.Probability.sameLaw_exactB`: if the true `ma` is uniform (all of it), exactness in B
  suffices.
* `Cslib.Probability.sameLaw_exactA`: if the true `(mb, pb)` is uniform and independent of the
  A side, exactness in A suffices.

Distances between laws are those of `Cslib.Probability.FinDist`
(`Cslib.Probability.sameLaw_iff_map_uniform_eq`).
-/

@[expose] public section

namespace Cslib.Probability

open Finset

variable {Ω Ω' α γ : Type*}

section Helpers

variable [Fintype Ω] [Fintype α] [DecidableEq α] [DecidableEq γ]

/-- A function that factors through a uniform map has the law of the second factor. -/
private theorem sameLaw_of_uniform {F : Ω → γ} {G : α → γ} (φ : Ω → α) (hφ : IsUniform φ)
    (h : ∀ ω, F ω = G (φ ω)) : SameLaw F G := by
  have : F = fun ω => G (φ ω) := funext h
  rw [this]
  exact hφ.sameLaw_comp G

omit [DecidableEq γ] in
/-- A dependent pair `(u, φ u y)` with every `φ u` uniform is uniform. -/
private theorem isUniform_dep {U Y : Type*} [Fintype U] [DecidableEq U] [Fintype Y] {φ : U → Y → α}
    (hφ : ∀ u, IsUniform (φ u)) : IsUniform fun p : U × Y => (p.1, φ p.1 p.2) := by
  rintro ⟨u₀, b⟩
  have : lawCount (fun p : U × Y => (p.1, φ p.1 p.2)) (u₀, b) = lawCount (φ u₀) b := by
    rw [lawCount_prod, Finset.sum_eq_single u₀]
    · simp [lawCount]
    · intro u _ hu
      simp [lawCount, hu]
    · simp
  rw [this, Fintype.card_prod, Fintype.card_prod, ← hφ u₀ b]
  ring

end Helpers

section Exact

variable {Ω₁ R PA PB MA MB K : Type*} [Fintype Ω₁] [Fintype R] [Fintype PA] [Fintype PB]
  [Fintype MA] [Fintype MB] [Fintype K] [DecidableEq γ]

/-- **Exact in B**: for fixed A side, the law of the view over the B randomness depends on the B
mask only through the coordinate `LB`. -/
def ExactB (LB : Lens MB K) (V : MA → PA → MB → PB → γ) : Prop :=
  ∀ ma pa mb mb', LB.get mb = LB.get mb' → SameLaw (V ma pa mb) (V ma pa mb')

/-- **Exact in A**: for fixed B mask, the law of the view over the randomness of both
evaluations depends on the A mask only through the coordinate `LA`. -/
def ExactA (LA : Lens MA K) (V : MA → PA → MB → PB → γ) : Prop :=
  ∀ ma ma' mb, LA.get ma = LA.get ma' →
    SameLaw (fun y : PA × PB => V ma y.1 mb y.2) (fun y : PA × PB => V ma' y.1 mb y.2)

omit [Fintype Ω₁] [Fintype R] [Fintype PA] [Fintype MA] [Fintype K] in
/-- Resampling the B mask within its class. -/
private theorem ExactB.resample [Nonempty MB] [Nonempty PB] {LB : Lens MB K}
    {V : MA → PA → MB → PB → γ}
    (hB : ExactB LB V)
    (ma : MA) (pa : PA) (mb : MB) :
    SameLaw (V ma pa mb) (fun y : MB × PB => V ma pa (LB.set y.1 (LB.get mb)) y.2) :=
  (sameLaw_snd (Ω' := MB) (V ma pa mb)).symm.trans
    (sameLaw_prod_of_forall (F := fun _ pb => V ma pa mb pb)
      (F' := fun mb' pb => V ma pa (LB.set mb' (LB.get mb)) pb)
      fun mb' => hB ma pa mb _ (by simp))

omit [Fintype Ω₁] [Fintype R] [Fintype MB] [Fintype K] in
/-- Resampling the A mask within its class. -/
private theorem ExactA.resample [Nonempty MA] [Nonempty PA] [Nonempty PB] {LA : Lens MA K}
    {V : MA → PA → MB → PB → γ} (hA : ExactA LA V)
    (ma : MA) (mb : MB) :
    SameLaw (fun y : PA × PB => V ma y.1 mb y.2)
      (fun ((m, pa, pb) : MA × (PA × PB)) => V (LA.set m (LA.get ma)) pa mb pb) :=
  (sameLaw_snd (Ω' := MA) (fun y : PA × PB => V ma y.1 mb y.2)).symm.trans
    (sameLaw_prod_of_forall (F := fun (_ : MA) (y : PA × PB) => V ma y.1 mb y.2)
      (F' := fun (ma' : MA) (y : PA × PB) => V (LA.set ma' (LA.get ma)) y.1 mb y.2)
      fun ma' => hA ma _ mb (by simp))

omit [Fintype Ω₁] [Fintype R] in
/-- The last step: with both masks rebuilt from a uniform coordinate and a uniform rest, the view
has its fresh law. -/
private theorem sameLaw_rebuild (LA : Lens MA K) (LB : Lens MB K) (V : MA → PA → MB → PB → γ) :
    SameLaw (fun ((((ka, kb), mb), m, pa, pb) : ((K × K) × MB) × (MA × (PA × PB))) =>
        V (LA.set m ka) pa (LB.set mb kb) pb)
      (fun ((ma, pa, mb, pb) : MA × PA × MB × PB) => V ma pa mb pb) := by
  classical
  let e : ((K × K) × MB) × (MA × (PA × PB)) ≃ (MA × K) × (PA × ((MB × K) × PB)) :=
    { toFun := fun w => ((w.2.1, w.1.1.1), (w.2.2.1, ((w.1.2, w.1.1.2), w.2.2.2)))
      invFun := fun z => (((z.1.2, z.2.2.1.2), z.2.2.1.1), (z.1.1, (z.2.1, z.2.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hf : IsUniform fun z : (MA × K) × (PA × ((MB × K) × PB)) =>
      (LA.set z.1.1 z.1.2, z.2.1, LB.set z.2.2.1.1 z.2.2.1.2, z.2.2.2) :=
    LA.isUniform_set.prodMap ((isUniform_equiv (Equiv.refl PA)).prodMap
      (LB.isUniform_set.prodMap (isUniform_equiv (Equiv.refl PB))))
  exact sameLaw_of_uniform _ (hf.comp_equiv e) fun _ => rfl

omit [Fintype MA] in
/-- The B side: resample the B mask within its class, then replace its coordinate, uniform given
`(ω, pa)`, by a fresh one. -/
private theorem sameLaw_resampleB [DecidableEq K] [Nonempty Ω₁] [Nonempty PA] [Nonempty R]
    [Nonempty MB] [Nonempty PB] (LB : Lens MB K) (mA : Ω₁ → MA) (mB : Ω₁ → PA → R → MB)
    (hmB : ∀ ω pa, IsUniform fun r => LB.get (mB ω pa r)) (V : MA → PA → MB → PB → γ)
    (hB : ExactB LB V) :
    SameLaw (fun ((((ω, pa), r), pb) : ((Ω₁ × PA) × R) × PB) => V (mA ω) pa (mB ω pa r) pb)
      (fun ((((ω, pa), k), mb, pb) : ((Ω₁ × PA) × K) × (MB × PB)) =>
        V (mA ω) pa (LB.set mb k) pb) := by
  classical
  have s1 := sameLaw_prod_of_forall
    (F := fun (u : (Ω₁ × PA) × R) pb => V (mA u.1.1) u.1.2 (mB u.1.1 u.1.2 u.2) pb)
    (F' := fun (u : (Ω₁ × PA) × R) (y : MB × PB) =>
      V (mA u.1.1) u.1.2 (LB.set y.1 (LB.get (mB u.1.1 u.1.2 u.2))) y.2)
    fun u => hB.resample _ _ _
  have s2 : SameLaw (fun w : ((Ω₁ × PA) × R) × (MB × PB) =>
        V (mA w.1.1.1) w.1.1.2 (LB.set w.2.1 (LB.get (mB w.1.1.1 w.1.1.2 w.1.2))) w.2.2)
      (fun w : ((Ω₁ × PA) × K) × (MB × PB) => V (mA w.1.1.1) w.1.1.2 (LB.set w.2.1 w.1.2) w.2.2) :=
    sameLaw_of_uniform (fun w => ((w.1.1, LB.get (mB w.1.1.1 w.1.1.2 w.1.2)), w.2))
      ((isUniform_dep (φ := fun (u : Ω₁ × PA) r => LB.get (mB u.1 u.2 r))
        fun u => hmB u.1 u.2).prodMap (isUniform_equiv (Equiv.refl _))) fun _ => rfl
  exact s1.trans s2

/-- **A view exact in A and in B has its fresh law** when the A coordinate of the true A mask is
uniform and the B coordinate of the true B mask is uniform over extra randomness `r`, for every
value of the rest and of the A randomness. The true randomness is `((ω, pa), r), pb`. -/
theorem sameLaw_exact [DecidableEq K] (LA : Lens MA K) (LB : Lens MB K) (mA : Ω₁ → MA)
    (hmA : IsUniform fun ω => LA.get (mA ω)) (mB : Ω₁ → PA → R → MB)
    (hmB : ∀ ω pa, IsUniform fun r => LB.get (mB ω pa r)) (V : MA → PA → MB → PB → γ)
    (hA : ExactA LA V) (hB : ExactB LB V) :
    SameLaw (fun ((((ω, pa), r), pb) : ((Ω₁ × PA) × R) × PB) => V (mA ω) pa (mB ω pa r) pb)
      (fun ((ma, pa, mb, pb) : MA × PA × MB × PB) => V ma pa mb pb) := by
  classical
  rcases isEmpty_or_nonempty (((Ω₁ × PA) × R) × PB) with h | h
  · exact sameLaw_of_isEmpty _ _
  obtain ⟨⟨⟨ω, pa⟩, r⟩, pb⟩ := h.some
  rcases isEmpty_or_nonempty (MA × PA × MB × PB) with h | h
  · exact (sameLaw_of_isEmpty _ _).symm
  obtain ⟨ma, -, mb, -⟩ := h.some
  have : Nonempty Ω₁ := ⟨ω⟩
  have : Nonempty PA := ⟨pa⟩
  have : Nonempty R := ⟨r⟩
  have : Nonempty PB := ⟨pb⟩
  have : Nonempty MA := ⟨ma⟩
  have : Nonempty MB := ⟨mb⟩
  have : Nonempty K := ⟨LA.get ma⟩
  have s12 := sameLaw_resampleB LB mA mB hmB V hB
  -- reorder, then resample the A mask within its class
  let e : ((Ω₁ × PA) × K) × (MB × PB) ≃ ((Ω₁ × K) × MB) × (PA × PB) :=
    { toFun := fun w => (((w.1.1.1, w.1.2), w.2.1), (w.1.1.2, w.2.2))
      invFun := fun w => (((w.1.1.1, w.2.1), w.1.1.2), (w.1.2, w.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have s3a : SameLaw (fun w : ((Ω₁ × PA) × K) × (MB × PB) =>
        V (mA w.1.1.1) w.1.1.2 (LB.set w.2.1 w.1.2) w.2.2)
      (fun w : ((Ω₁ × K) × MB) × (PA × PB) => V (mA w.1.1.1) w.2.1 (LB.set w.1.2 w.1.1.2) w.2.2) :=
    sameLaw_of_uniform e (isUniform_equiv e) fun _ => rfl
  have s3b := sameLaw_prod_of_forall
    (F := fun (u : (Ω₁ × K) × MB) (y : PA × PB) => V (mA u.1.1) y.1 (LB.set u.2 u.1.2) y.2)
    (F' := fun (u : (Ω₁ × K) × MB) (z : MA × (PA × PB)) =>
      V (LA.set z.1 (LA.get (mA u.1.1))) z.2.1 (LB.set u.2 u.1.2) z.2.2)
    fun u => hA.resample _ _
  -- the A coordinate is uniform
  have s4 : SameLaw (fun w : ((Ω₁ × K) × MB) × (MA × (PA × PB)) =>
        V (LA.set w.2.1 (LA.get (mA w.1.1.1))) w.2.2.1 (LB.set w.1.2 w.1.1.2) w.2.2.2)
      (fun w : ((K × K) × MB) × (MA × (PA × PB)) =>
        V (LA.set w.2.1 w.1.1.1) w.2.2.1 (LB.set w.1.2 w.1.1.2) w.2.2.2) :=
    sameLaw_of_uniform (fun w => (((LA.get (mA w.1.1.1), w.1.1.2), w.1.2), w.2))
      (((hmA.prodMap (isUniform_equiv (Equiv.refl K))).prodMap
        (isUniform_equiv (Equiv.refl MB))).prodMap (isUniform_equiv (Equiv.refl _))) fun _ => rfl
  exact s12.trans (s3a.trans (s3b.trans (s4.trans (sameLaw_rebuild LA LB V))))

/-- **A view exact in B has its fresh law** when the true A mask is uniform (all of it) and the B
coordinate of the true B mask is uniform over extra randomness `r` given the rest. -/
theorem sameLaw_exactB [DecidableEq K] [DecidableEq MA] (LB : Lens MB K) (mA : Ω₁ → MA)
    (hmA : IsUniform mA) (mB : Ω₁ → PA → R → MB)
    (hmB : ∀ ω pa, IsUniform fun r => LB.get (mB ω pa r)) (V : MA → PA → MB → PB → γ)
    (hB : ExactB LB V) :
    SameLaw (fun ((((ω, pa), r), pb) : ((Ω₁ × PA) × R) × PB) => V (mA ω) pa (mB ω pa r) pb)
      (fun ((ma, pa, mb, pb) : MA × PA × MB × PB) => V ma pa mb pb) := by
  classical
  rcases isEmpty_or_nonempty (((Ω₁ × PA) × R) × PB) with h | h
  · exact sameLaw_of_isEmpty _ _
  obtain ⟨⟨⟨ω, pa⟩, r⟩, pb⟩ := h.some
  rcases isEmpty_or_nonempty MB with h | h
  · have : IsEmpty (MA × PA × MB × PB) := ⟨fun w => isEmptyElim w.2.2.1⟩
    exact (sameLaw_of_isEmpty _ _).symm
  obtain ⟨mb⟩ := h
  have : Nonempty Ω₁ := ⟨ω⟩
  have : Nonempty PA := ⟨pa⟩
  have : Nonempty R := ⟨r⟩
  have : Nonempty PB := ⟨pb⟩
  have : Nonempty MB := ⟨mb⟩
  have : Nonempty K := ⟨LB.get mb⟩
  have s12 := sameLaw_resampleB LB mA mB hmB V hB
  have hφ : IsUniform fun w : ((Ω₁ × PA) × K) × (MB × PB) =>
      (mA w.1.1.1, w.1.1.2, LB.set w.2.1 w.1.2, w.2.2) := by
    let e : ((Ω₁ × PA) × K) × (MB × PB) ≃ Ω₁ × (PA × ((MB × K) × PB)) :=
      { toFun := fun w => (w.1.1.1, (w.1.1.2, ((w.2.1, w.1.2), w.2.2)))
        invFun := fun z => (((z.1, z.2.1), z.2.2.1.2), (z.2.2.1.1, z.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (hmA.prodMap ((isUniform_equiv (Equiv.refl PA)).prodMap
      (LB.isUniform_set.prodMap (isUniform_equiv (Equiv.refl PB))))).comp_equiv e
  exact s12.trans (sameLaw_of_uniform _ hφ fun _ => rfl)

omit [Fintype R] in
/-- **A view exact in A has its fresh law** when the B side `(mb, pb)` is fresh (uniform and
independent of the A side) and the A coordinate of the true A mask is uniform. -/
theorem sameLaw_exactA [DecidableEq K] (LA : Lens MA K) (mA : Ω₁ → MA)
    (hmA : IsUniform fun ω => LA.get (mA ω)) (V : MA → PA → MB → PB → γ) (hA : ExactA LA V) :
    SameLaw (fun (((ω, pa), mb, pb) : (Ω₁ × PA) × (MB × PB)) => V (mA ω) pa mb pb)
      (fun ((ma, pa, mb, pb) : MA × PA × MB × PB) => V ma pa mb pb) := by
  classical
  rcases isEmpty_or_nonempty ((Ω₁ × PA) × (MB × PB)) with h | h
  · exact sameLaw_of_isEmpty _ _
  obtain ⟨⟨ω, pa⟩, mb, pb⟩ := h.some
  rcases isEmpty_or_nonempty MA with h | h
  · have : IsEmpty (MA × PA × MB × PB) := ⟨fun w => isEmptyElim w.1⟩
    exact (sameLaw_of_isEmpty _ _).symm
  obtain ⟨ma⟩ := h
  have : Nonempty Ω₁ := ⟨ω⟩
  have : Nonempty PA := ⟨pa⟩
  have : Nonempty MA := ⟨ma⟩
  have : Nonempty MB := ⟨mb⟩
  have : Nonempty PB := ⟨pb⟩
  let e : (Ω₁ × PA) × (MB × PB) ≃ (Ω₁ × MB) × (PA × PB) :=
    { toFun := fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
      invFun := fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have s1 : SameLaw (fun w : (Ω₁ × PA) × (MB × PB) => V (mA w.1.1) w.1.2 w.2.1 w.2.2)
      (fun w : (Ω₁ × MB) × (PA × PB) => V (mA w.1.1) w.2.1 w.1.2 w.2.2) :=
    sameLaw_of_uniform e (isUniform_equiv e) fun _ => rfl
  have s2 := sameLaw_prod_of_forall
    (F := fun (u : Ω₁ × MB) (y : PA × PB) => V (mA u.1) y.1 u.2 y.2)
    (F' := fun (u : Ω₁ × MB) (z : MA × (PA × PB)) =>
      V (LA.set z.1 (LA.get (mA u.1))) z.2.1 u.2 z.2.2)
    fun u => hA.resample _ _
  have hφ : IsUniform fun w : (Ω₁ × MB) × (MA × (PA × PB)) =>
      (LA.set w.2.1 (LA.get (mA w.1.1)), w.2.2.1, w.1.2, w.2.2.2) := by
    let e' : (Ω₁ × MB) × (MA × (PA × PB)) ≃ (MA × Ω₁) × (PA × (MB × PB)) :=
      { toFun := fun w => ((w.2.1, w.1.1), (w.2.2.1, (w.1.2, w.2.2.2)))
        invFun := fun z => ((z.1.2, z.2.2.1), (z.1.1, (z.2.1, z.2.2.2)))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hset : IsUniform fun z : MA × Ω₁ => LA.set z.1 (LA.get (mA z.2)) := by
      have := (isUniform_equiv (Equiv.refl MA)).prodMap hmA
      exact this.comp LA.isUniform_set
    exact (hset.prodMap ((isUniform_equiv (Equiv.refl PA)).prodMap
      (isUniform_equiv (Equiv.refl (MB × PB))))).comp_equiv e'
  exact s1.trans (s2.trans (sameLaw_of_uniform _ hφ fun _ => rfl))

end Exact


/-! Clients. -/

/-- A toy view of two evaluations that reads only the first bit of each two-bit mask, `xor`ed
with the fresh bit of its evaluation. -/
private def toyView (ma : Fin 2 → Bool) (pa : Bool) (mb : Fin 2 → Bool) (pb : Bool) :
    Bool × Bool :=
  (xor (ma 0) pa, xor (mb 0) pb)

/-- The toy view reads `mb` only through `mb 0`, so it is exact in B. -/
private theorem toyView_exactB : ExactB (Lens.pi 0) toyView := by
  intro ma pa mb mb' h
  have h0 : mb 0 = mb' 0 := h
  have : toyView ma pa mb = toyView ma pa mb' := funext fun pb => by simp [toyView, h0]
  rw [this]
  exact SameLaw.refl _

/-- The toy view reads `ma` only through `ma 0`, so it is exact in A. -/
private theorem toyView_exactA : ExactA (Lens.pi 0) toyView := by
  intro ma ma' mb h
  have h0 : ma 0 = ma' 0 := h
  have : (fun y : Bool × Bool => toyView ma y.1 mb y.2) = fun y => toyView ma' y.1 mb y.2 :=
    funext fun y => by simp [toyView, h0]
  rw [this]
  exact SameLaw.refl _

/-- With a uniform A mask and a B coordinate that is uniform given the rest, the toy view has its
fresh law, here with a B mask built as `![r, false]` from one extra random bit `r`. -/
private example : SameLaw
    (fun w : (((Fin 2 → Bool) × Bool) × Bool) × Bool =>
      toyView w.1.1.1 w.1.1.2 ![w.1.2, false] w.2)
    (fun v : (Fin 2 → Bool) × Bool × (Fin 2 → Bool) × Bool => toyView v.1 v.2.1 v.2.2.1 v.2.2.2) :=
  sameLaw_exactB (Lens.pi 0) (fun ma => ma) isUniform_id (fun _ _ r => ![r, false])
    (fun _ _ => isUniform_id) toyView toyView_exactB

/-- Exact in A and in B: the A mask `![ω 0, ω 0 && ω 1]` is not uniform, only its coordinate `0`
is, and the toy view still has its fresh law. -/
private example : SameLaw
    (fun w : (((Fin 2 → Bool) × Bool) × Bool) × Bool =>
      toyView ![w.1.1.1 0, w.1.1.1 0 && w.1.1.1 1] w.1.1.2 ![w.1.2, false] w.2)
    (fun v : (Fin 2 → Bool) × Bool × (Fin 2 → Bool) × Bool =>
      toyView v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  have hmA : IsUniform fun ω : Fin 2 → Bool => (Lens.pi (X := Bool) 0).get ![ω 0, ω 0 && ω 1] := by
    have h : (fun ω : Fin 2 → Bool => (Lens.pi (X := Bool) 0).get ![ω 0, ω 0 && ω 1]) =
        (Lens.pi 0).get := rfl
    rw [h]
    exact (Lens.pi 0).isUniform_get
  have h := sameLaw_exact (R := Bool) (PA := Bool) (PB := Bool) (Lens.pi 0) (Lens.pi 0)
    (fun ω : Fin 2 → Bool => ![ω 0, ω 0 && ω 1]) hmA (fun _ _ r => ![r, false])
    (fun _ _ => isUniform_id) toyView toyView_exactA toyView_exactB
  exact h

end Cslib.Probability
