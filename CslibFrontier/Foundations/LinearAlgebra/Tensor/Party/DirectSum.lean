/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Spectrum

/-!
# Block direct sums of party tensors

Each party receives the direct sum of the two local spaces. The two old arrays occupy the
all-left and all-right blocks. Mixed blocks are zero. Spectral points in the sense of
[OpenAI2026EuclideanSpectrum, §2.1] are additive on these sums on sets of at least two sites.
-/

public section

namespace Cslib.PartyTensor

variable {K I : Type} [Fintype I]

/-- The block direct sum at every party. With no parties both blocks contribute to the scalar. -/
@[expose] def directSum [AddZeroClass K] (s t : PartyTensor K I) : PartyTensor K I where
  Index i := s.Index i ⊕ t.Index i
  entry x :=
    (if h : ∀ i, (x i).isLeft then s.entry (fun i => (x i).getLeft (h i)) else 0) +
    (if h : ∀ i, (x i).isRight then t.entry (fun i => (x i).getRight (h i)) else 0)

/-- The all-left block of a direct sum contains the first tensor. -/
@[simp] theorem directSum_entry_inl [AddZeroClass K] [Nonempty I] (s t : PartyTensor K I)
    (x : ∀ i, s.Index i) : (s.directSum t).entry (fun i => Sum.inl (x i)) = s.entry x := by
  simp [directSum]

/-- The all-right block of a direct sum contains the second tensor. -/
@[simp] theorem directSum_entry_inr [AddZeroClass K] [Nonempty I] (s t : PartyTensor K I)
    (x : ∀ i, t.Index i) : (s.directSum t).entry (fun i => Sum.inr (x i)) = t.entry x := by
  simp [directSum]

/-- A tuple with both left and right indices lies outside the two occupied blocks. -/
theorem directSum_entry_mixed [AddZeroClass K] (s t : PartyTensor K I)
    (x : ∀ i, s.Index i ⊕ t.Index i) {a b : I} (ha : (x a).isLeft) (hb : (x b).isRight) :
    (s.directSum t).entry x = 0 := by
  simp [directSum, show ¬ ∀ i, (x i).isLeft from fun h => Sum.not_isLeft.mpr hb (h b),
    show ¬ ∀ i, (x i).isRight from fun h => Sum.not_isRight.mpr ha (h a)]

/-- A spectral point is additive when it adds values on block direct sums. -/
@[expose] def SpectralPoint.IsAdditive [CommSemiring K] [DecidableEq I]
    (F : SpectralPoint K I) : Prop :=
  ∀ s t, F (s.directSum t) = F s + F t

end Cslib.PartyTensor
