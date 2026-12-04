/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.HashChain

/-!
# Batch reports under a chart

Each stage has a batch of letters and a report of the same length. A layout reads the bits of
an initial segment of the batch and pads the report with zeros. A chart selects one layout per
stage. The batches can come from any sequence of words or from the successive images of an
initial word under a hash chain.

## Main definitions

* `Cslib.Probability.LampChart.readRep`: read a batch under one layout.
* `Cslib.Probability.LampChart.repOf`: read a sequence of batches under a chart.
* `Cslib.Probability.LampChart.chainB`: collect the batches of the hash chain of a word.
-/

public section

namespace Cslib.Probability.LampChart

/-- A batch of stage `a`: a word of `r a` letters. -/
abbrev Batch (n : ℕ) (r : ℕ → ℕ) (a : ℕ) : Type := Fin (r a) → Fin n

/-- The reports of a chart: one bit string per batch. -/
abbrev Reports (r : ℕ → ℕ) (P : ℕ) : Type := ∀ a : Fin P, Fin (r a) → Bool

/-- The batches of all stages. -/
abbrev Batches (n : ℕ) (r : ℕ → ℕ) (P : ℕ) : Type := ∀ a : Fin P, Batch n r a

variable {n : ℕ} {r : ℕ → ℕ} {ι : Type} {P : ℕ} (b : ι → Fin n → Bool) (cut : ℕ → ι → ℕ)

/-- **The report of a batch** under a layout: the layout bits of its first `cut` letters, then
zeros. -/
@[expose] def readRep (a : ℕ) (ℓ : ι) (y : Batch n r a) : Fin (r a) → Bool :=
  fun k => decide ((k : ℕ) < cut a ℓ) && b ℓ (y k)

/-- The reports of batches under a chart. -/
@[expose] def repOf (θ : Fin P → ι) (y : Batches n r P) : Reports r P :=
  fun a => readRep b cut a (θ a) (y a)

/-- The batches of the hash chain of a word. -/
@[expose] def chainB (σ : ∀ a, Batch n r a → Batch n r (a + 1)) (x : Batch n r 0) :
    Batches n r P :=
  fun a => HashChain.chain σ x a

end Cslib.Probability.LampChart
