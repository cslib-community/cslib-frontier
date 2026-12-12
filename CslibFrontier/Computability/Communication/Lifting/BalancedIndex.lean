/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.BalancedCorrelation
public import CslibFrontier.Computability.Communication.Lifting.RealProtocol
public import CslibFrontier.Computability.Communication.Protocol
import CslibFrontier.Computability.Communication.Lifting.PromiseSimulation

/-!
# Constant-overhead lifting for balanced index gadgets

For even `q`, Alice has a letter in `[q]` and Bob a subset of `[q]` of size `q/2`.
The balanced index gadget `B_q` outputs the membership bit. Each coordinate of a
finite Boolean vector is replaced by a separate copy of this gadget.

For every search relation `R` on `n` bits, the original theorem
`exists_balanced_index_protocol` gives
`D(R ∘ B₈ⁿ) ≤ 22768 · CC_ℝ(R ∘ B₅₁₂ⁿ)`.
Here `D` counts communicated bits and `CC_ℝ` counts real comparisons.

The larger alphabet consists of two copies of every eight-bit address. Given
an arbitrary Boolean table, Bob selects exactly one copy per address according
to its bit. On the smaller side, repeating a balanced eight-entry table twice
gives a sixteen-entry table with the same lookup bits on the first copy.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.Logic.PL.StabbingPlanes

variable {ι Z : Type*} [Finite ι]

/-- A real protocol on balanced 512-entry tables solving `r` yields a deterministic
protocol on balanced eight-entry tables solving `r`, using at most `22768` bits per
comparison. The bound is independent of the number of coordinates. -/
theorem exists_balanced_index_protocol (r : (ι → Bool) → Z → Prop)
    (p : RealProtocol (ι → Fin 512) (ι → BalancedTable (Fin 512)) Z)
    (hp : ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (p.run x y)) :
    ∃ q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z,
      q.depth ≤ 22768 * p.depth ∧
      ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (q.run x y) := by
  have hc : Fintype.card IndexAddress = 256 := by
    unfold IndexAddress
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    decide
  let e : IndexAddress × Bool ≃ Fin 512 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, hc, Fintype.card_bool])
  let graph (t : IndexAddress → Bool) : IndexAddress ↪ Fin 512 :=
    ⟨fun a => e (a, t a), fun _ _ h => congrArg Prod.fst (e.injective h)⟩
  let a (x : ι → IndexAddress) (i : ι) := e (x i, true)
  let b (y : ι → IndexAddress → Bool) (i : ι) : BalancedTable (Fin 512) :=
    ⟨univ.map (graph (y i)), by rw [card_map, card_univ, hc, Fintype.card_fin]⟩
  have h (x y) : r (fun i => y i (x i)) ((p.comap a b).run x y) := by
    have he : (fun i => decide (a x i ∈ (b y i).val)) = fun i => y i (x i) := by
      funext i
      simp only [a, b, mem_map, mem_univ, true_and]
      change decide (∃ j, e (j, y i j) = e (x i, true)) = _
      simp
    rw [RealProtocol.run_comap, ← he]
    exact hp _ _
  obtain ⟨q, hd, hq⟩ := exists_constant_index_protocol r (p.comap a b) h
  let d : Fin 8 × Bool ≃ Fin 16 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool])
  let c (x : ι → Fin 8) (i : ι) := d (x i, false)
  let t (y : ι → BalancedTable (Fin 8)) (i : ι) (j : Fin 16) :=
    decide ((d.symm j).1 ∈ (y i).val)
  refine ⟨q.comap c t, ?_, fun x y => ?_⟩
  · simpa only [Protocol.depth_comap, RealProtocol.depth_comap] using hd
  · simpa only [Protocol.run_comap, c, t, Equiv.symm_apply_apply] using hq (c x) (t y)

end Cslib.Communication.Lifting
