/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Footprint

/-!
# Hirsch construction: `Modules`

Formalizes the `Modules` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `device`, `Modules`, `ModuleTheorem`.

## Main results

* `schedules`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Modules` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Forest

variable {client : Program} {A : Type} [Nonempty A] {B V h H N : ℕ}
  (tree : Forest client.Coord (Upgrade V A) (h + 2 * H))

/-- Definition `device` in the `Modules` stage of [OpenAI2026Hirsch]. -/
-- mono-type: Package bundles Row and Program.Coord in Type
abbrev device {Row : Type} [Fintype Row] (block : Blocking (Port client.Coord B V) Row) : Package
    where
  prog := (tree.compiled B).program
  Row := Row
  block := block

/-- `Modules` in the `Modules` stage of [OpenAI2026Hirsch]. -/
-- mono-type: Packages Forest.device into Type-bundled Package
structure Modules (ep : Episodes N) (B overhead : ℕ) where
  /-- Field `Row` of `Modules`. -/
  Row : Type
  [finiteRow : Fintype Row]
  /-- Field `block` of `Modules`. -/
  block : Blocking (Port client.Coord B V) Row
  /-- Field `paint` of `Modules`. -/
  paint : Coloring (tree.device block) client B
  /-- Field `time` of `Modules`. -/
  time : Fin N → Fin B → ℝ
  /-- Field `interior` of `Modules`. -/
  interior : ∀ idx b, time idx b ∈ Ioo (ep.left idx) (ep.right idx)
  /-- Field `eps` of `Modules`. -/
  eps : ℝ
  /-- Field `positive` of `Modules`. -/
  positive : 0 < eps
  /-- Field `probe` of `Modules`. -/
  probe : ∀ delta : Row → ℝ, (∀ row, 0 ≤ delta row ∧ delta row < eps) →
    ∀ idx b usable,
      let sys := block.restriction usable ((block.slice (time idx b)).rhs + paint.vary true delta)
      ∀ pt ∈ sys.body.extremePoints ℝ,
        tree.physical.Descent usable b (paint.represented b (Subtype.val '' sys.active pt))
  /-- Field `anchor` of `Modules`. -/
  anchor : ∀ idx pt, pt = ep.left idx ∨ pt = ep.right idx →
    paint.Anchor pt (2 * eps) (2 * V * Fintype.card client.Coord)
  /-- Field `groupBound` of `Modules`. -/
  groupBound : ∀ b i, (paint.group b i).ncard ≤ 2 * V
  /-- Field `red` of `Modules`. -/
  red : ∀ b i row, row ∈ paint.group b i → tree.physical.Footprint b b i 3 (block.support row)
  /-- Field `support` of `Modules`. -/
  support : ∀ row, ∃ b d i, tree.physical.Footprint b d i (6 * V) (block.support row)
  /-- Field `rows` of `Modules`. -/
  rows : Fintype.card Row ≤ overhead * N * (B * Fintype.card client.Coord) ^ 3

attribute [instance] Modules.finiteRow

/-- Theorem `schedules` in the `Modules` stage of [OpenAI2026Hirsch]. -/
-- mono-type: Bank bundles Program.Coord and alphabet A in Type
theorem schedules [Nonempty (Upgrade V A)] {overhead : ℕ} (ho : 4 * V ≤ overhead)
    (supply : ∀ (prog : Program) (tree : Forest prog.Coord (Upgrade V A) (h + 2 * H)),
      0 < Fintype.card prog.Coord → ∀ B, 0 < B → ∀ ep : Episodes N,
      Nonempty (tree.Modules ep B overhead)) :
    (bank A H).Schedules (bank (Upgrade V A) (h + 2 * H)) N V overhead
      (6 * V + 2 * (h + 2 * H + 1)) := by
  rintro prog ⟨src, hv, ha⟩ hm B hb ep
  obtain ⟨mod⟩ := supply prog src hm B hb ep
  have he : prog.closure = src.program.closure := by
    funext s
    unfold Program.closure
    rw [ha]
  let samples : Samples prog ep B V := {
    pkg := src.device mod.block, paint := mod.paint, time := mod.time, interior := mod.interior,
    eps := mod.eps, positive := mod.positive, anchor := mod.anchor, groupBound := mod.groupBound,
    probe := by
      intro delta hd idx b usable hu sys pt hp
      rw [hv]
      exact src.compile_viable usable b _ hu (mod.probe delta hd idx b usable pt hp),
    spanBound := by
      intro b coords pick hp
      rw [he]
      exact src.compile_union b coords _ (fun i hi => mod.red b i _ (hp i hi)) }
  apply samples.schedule
  refine ⟨(src.compiled B).accepts, ?_, mod.rows, ?_⟩
  · change Fintype.card (Port prog.Coord B V) ≤ _
    simp only [Port, Position, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_bool]
    calc
      _ ≤ Fintype.card prog.Coord * ((2 * B) * (2 * V)) := by gcongr; omega
      _ = 4 * V * (B * Fintype.card prog.Coord) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ho
  · intro row
    obtain ⟨b, d, i, hf⟩ := mod.support row
    exact src.compile_span b d i hf

/-- Definition `ModuleTheorem` in the `Modules` stage of [OpenAI2026Hirsch]. -/
def ModuleTheorem : Prop :=
  ∀ rate : ℕ, ∃ L V overhead : ℕ, 2 ≤ L ∧ 0 < V ∧ (2 * V) ^ rate ≤ L ∧ 4 * V ≤ overhead ∧
    ∀ (h H : ℕ), 0 < h → ∀ (A : Type) [Nonempty A] (prog : Program)
      (tree : Forest prog.Coord (Upgrade V A) (h + 2 * H)), 0 < Fintype.card prog.Coord →
      ∀ B, 0 < B → ∀ ep : Episodes (L ^ h), Nonempty (tree.Modules ep B overhead)

end Cslib.Polyhedra.Hirsch.Forest
