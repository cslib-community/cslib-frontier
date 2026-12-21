/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefreshNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRouting

/-!
# Composing numbered vertex placements within a block

Each shrinking history retains the selected layout and the numbered level at
every step. Its reload at refresh is a bijection on positions. The cardinality
of each terminal fiber is the product of the individual shrinking ratios.

## Main results

* `ShrinkVertexHistory.card_fiber` counts the positions assigned before refresh.
* `BlockVertexHistory.card_fiber` gives the same multiplicity after the port bits move.
* `finalBases_eq` relates the two base counts.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace VertexPlacement

open Finset

/-- Composing two uniform vertex placements multiplies their exact multiplicities. -/
theorem card_comp {X Y Z : Type*} [Finite X] [Finite Y] {f : X → Y} {g : Y → Z}
    {a b : ℕ} (hf : ∀ y, Nat.card {x // f x = y} = a)
    (hg : ∀ z, Nat.card {y // g y = z} = b) (z : Z) :
    Nat.card {x // (g ∘ f) x = z} = a * b := by
  classical
  let := Fintype.ofFinite {y // g y = z}
  rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype f (q := fun y => g y = z)
    (p := fun x => (g ∘ f) x = z) fun _ => Iff.rfl), Nat.card_sigma]
  rw [← hg z]
  simp only [hf, sum_const, card_univ, Nat.nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.mul_comm]

/-- An equivalence places exactly one original tensor at each target position. -/
theorem card_equiv {X Y : Type*} (e : X ≃ Y) (v : Y) : Nat.card {u // e u = v} = 1 := by
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨e.symm v, e.apply_symm_apply v⟩,
    fun u => Subtype.ext (e.eq_symm_apply.mpr u.property)⟩

end VertexPlacement

open PortRefresh RotationMap

/-- Move the reserved port into the base index without changing the suffix. -/
@[expose] def RefreshNumbering.vertices (n p r : ℕ) :
    Fin n × BitString (p + r) ≃ Fin (n * 2 ^ p) × BitString r :=
  ((Equiv.refl (Fin n)).prodCongr (portSplit p r)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl _)))

/-- The physical input and output numberings induce exactly this position map. -/
theorem RefreshNumbering.nodes_trans {n p r d₀ pad : ℕ} {D : Type}
    (A : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀) :
    (input A).nodes.trans (output A ports hn nl slots).nodes = vertices n p r := by
  ext x <;> rfl

/-- Number of base vertices after the shrinking prefix and before the port bits are moved. -/
@[expose] def beforeRefresh : List ℕ → ℕ → ℕ
  | [], n => n
  | j :: js, n => beforeRefresh js (n * 2 ^ tagBits (2 ^ j))

/-- Scaling the initial number of bases scales every shrinking stage by the same factor. -/
theorem beforeRefresh_scale (js : List ℕ) (u n : ℕ) :
    beforeRefresh js (u * n) = u * beforeRefresh js n := by
  induction js generalizing n with
  | nil => rfl
  | cons j js ih => simp only [beforeRefresh, Nat.mul_assoc, ih]

/-- Refresh absorbs the sole remaining port coordinate after the shrinking prefix. -/
theorem finalBases_eq (p : ℕ) (js : List ℕ) (n : ℕ) :
    finalBases p js n = beforeRefresh js n * 2 ^ p := by
  induction js generalizing n with
  | nil => rfl
  | cons j js ih => exact ih _

/-- The selected shrinking layouts along one history, indexed by its actual
numbered input and terminal levels. -/
inductive ShrinkVertexHistory (port suffix : ℕ) :
    (js : List ℕ) → {n : ℕ} →
      Level n (2 ^ js.headD port) (laneBits port suffix js) →
      Level (beforeRefresh js n) (2 ^ port) (port + suffix) → Type
  /-- No shrinking means the terminal phase has the same positions. -/
  | nil {n : ℕ} (A : Level n (2 ^ port) (port + suffix)) :
      ShrinkVertexHistory port suffix [] A A
  /-- Retain the actual layout and continue from the numbered level it produces. -/
  | cons {n j : ℕ} {js : List ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
      (step : ShrinkVertexStep A B) (rest : ShrinkVertexHistory port suffix js B C) :
      ShrinkVertexHistory port suffix (j :: js) A C

namespace ShrinkVertexHistory

/-- Assign each initial vertex to its terminal owner before refresh. -/
@[expose] def place {port suffix n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {B : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (history : ShrinkVertexHistory port suffix js A B) :
    (Fin n × BitString (laneBits port suffix js)) →
    Fin (beforeRefresh js n) × BitString (port + suffix) :=
  match history with
  | .nil _ => id
  | .cons step rest =>
    let next := place rest
    next ∘ step.place
termination_by structural history

variable {port suffix n : ℕ} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {B : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  (history : ShrinkVertexHistory port suffix js A B)

/-- Every pre-refresh vertex owns exactly one block divisor's worth of initial tensors. -/
theorem card_fiber : ∀ v, Nat.card {u // history.place u = v} = divisor js := by
  induction history with
  | nil A =>
    intro v
    exact VertexPlacement.card_equiv (Equiv.refl _) v
  | cons step rest ih =>
    intro v
    exact VertexPlacement.card_comp step.card_fiber ih v

end ShrinkVertexHistory

/-- One complete placement history, retaining the chosen shrinking layouts and the
physical refresh that produces its stated numbered terminal graph. -/
structure BlockVertexHistory {D : Type} {port d₀ pad suffix : ℕ}
    (ports : RotationMap (Fin (2 ^ port)) D) (hn : 2 ≤ 2 ^ port)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (js : List ℕ) {n : ℕ} (A : Level n (2 ^ js.headD port) (laneBits port suffix js))
    (F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix) where
  /-- The pre-refresh graph, including precisely the reserved port coordinates. -/
  middle : Level (beforeRefresh js n) (2 ^ port) (port + suffix)
  /-- The actual shrinking sequence that reaches the pre-refresh graph. -/
  shrinking : ShrinkVertexHistory port suffix js A middle
  /-- The terminal numbered graph is the refresh of the preceding graph. -/
  restored : middle.refresh ports hn nl slots = F

namespace BlockVertexHistory

variable {D : Type} {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (history : BlockVertexHistory ports hn nl slots js A F)

/-- Assign every original position to the numbered restored position containing it. -/
@[expose] def place : (Fin n × BitString (laneBits port suffix js)) →
    Fin (beforeRefresh js n * 2 ^ port) × BitString suffix :=
  RefreshNumbering.vertices (beforeRefresh js n) port suffix ∘ history.shrinking.place

/-- A completed block has precisely the shrinking divisor in every terminal fiber. -/
theorem card_fiber (v : Fin (beforeRefresh js n * 2 ^ port) × BitString suffix) :
    Nat.card {u // history.place u = v} = divisor js := by
  let refresh := RefreshNumbering.vertices (beforeRefresh js n) port suffix
  have h := VertexPlacement.card_comp history.shrinking.card_fiber
    (fun w => VertexPlacement.card_equiv refresh w) v
  exact h.trans (Nat.mul_one _)

end BlockVertexHistory

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
