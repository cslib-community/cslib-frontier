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

* `Cslib.Probability.LampChart.Report.read`: read a batch with a layout and prefix length.
* `Cslib.Probability.LampChart.readRep`: read one stage under the corresponding layout.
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

namespace Report

variable {n r : ℕ}

/-- Read the layout bits of the first `count` letters and pad the report with zeros. -/
@[expose] def read (layout : Fin n → Bool) (count : ℕ) (y : Fin r → Fin n) : Fin r → Bool :=
  fun k => decide ((k : ℕ) < count) && layout (y k)

/-- At a coordinate inside the read prefix a report equals the layout bit, and it is zero
outside that prefix. -/
@[simp] theorem read_apply (layout : Fin n → Bool) (count : ℕ) (y : Fin r → Fin n) (k : Fin r) :
    read layout count y k = (decide ((k : ℕ) < count) && layout (y k)) := rfl

end Report

variable {n : ℕ} {r : ℕ → ℕ} {ι : Type} {P : ℕ} (b : ι → Fin n → Bool) (cut : ℕ → ι → ℕ)

/-- **The report of a batch** under a layout: the layout bits of its first `cut` letters, then
zeros. -/
@[expose] def readRep (a : ℕ) (ℓ : ι) (y : Batch n r a) : Fin (r a) → Bool :=
  Report.read (b ℓ) (cut a ℓ) y

/-- The reports of batches under a chart. -/
@[expose] def repOf (θ : Fin P → ι) (y : Batches n r P) : Reports r P :=
  fun a => readRep b cut a (θ a) (y a)

/-- The batches of the hash chain of a word. -/
@[expose] def chainB (σ : ∀ a, Batch n r a → Batch n r (a + 1)) (x : Batch n r 0) :
    Batches n r P :=
  fun a => HashChain.chain σ x a

end Cslib.Probability.LampChart
