/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Internal
import CslibFrontier.Algorithms.WordRAM.ResidualBfs.Semantics
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Residual-graph breadth-first search semantics for `ekProg`

Internal invariants (`MatLoaded`, `FlowStored`) and correctness specifications (`readResCap_spec`,
`bfsProg_spec`) for the layered breadth-first search subroutine of
`Cslib.Algorithms.WordRAM.EdmondsKarp`. Imported privately by
`CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Spec`.
-/

public section

namespace Cslib.Algorithms.WordRAM.EdmondsKarp

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.EdmondsKarp.Internal
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

namespace Internal

/-! ### Semantics: residual capacities and the breadth-first search -/

section Semantics

variable {n mb sb B : ℕ} {W : Fin n → Fin n → ℕ} {src snk : Fin n}

/-- The state holds the capacities `W` at `mb`. -/
@[expose] def MatLoaded (n mb : ℕ) (W : Fin n → Fin n → ℕ) (t : Memory.State) : Prop :=
  ∀ u v : Fin n, t.mem (mb + u.val * n + v.val) = W u v

/-- The state holds the flow `f` at `sb`. -/
@[expose] def FlowStored {N : Network (Fin n)} (sb : ℕ) (f : N.Flow) (t : Memory.State) : Prop :=
  ∀ x y : Fin n, t.mem (sb + x.val * n + y.val) = f x y

theorem MatLoaded.congr {t t' : Memory.State} (hlay : mb + n * n ≤ sb)
    (hW : MatLoaded n mb W t) (h : ∀ a < sb + n * n, t'.mem a = t.mem a) :
    MatLoaded n mb W t' := fun u v => by
  rw [h _ (by have := List.mul_add_lt_sq u.isLt v.isLt; omega)]
  exact hW u v

theorem FlowStored.congr {N : Network (Fin n)} {f : N.Flow} {t t' : Memory.State}
    (hf : FlowStored sb f t) (h : ∀ a < sb + n * n, t'.mem a = t.mem a) :
    FlowStored sb f t' := fun x y => by
  rw [h _ (by have := List.mul_add_lt_sq x.isLt y.isLt; omega)]
  exact hf x y

theorem readResCap_spec (hB : ∀ u v, W u v ≤ B) {t : Memory.State}
    (hW : MatLoaded n mb W t) {f : (Network.mk W src snk).Flow} (hf : FlowStored sb f t)
    (u v : Fin n) :
    (Memory.spec 0).clientResult t (readResCap ((⟨n, mb, sb, B⟩, u.val), v.val)) =
      f.resCap u v := by
  unfold readResCap
  dsimp only [capAddr, flowAddr]
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read, hW u v, hf u v,
    hf v u]
  have hc : W u v ≤ B ∧ f u v ≤ W u v ∧ f v u ≤ B :=
    ⟨hB u v, f.le_cap u v, (f.le_cap v u).trans (hB v u)⟩
  rw [ite_eq_left hc, clientResult_pure]
  rfl

theorem bfsProg_spec (hB : ∀ u v, W u v ≤ B) (hlay : mb + n * n ≤ sb)
    {s : Memory.State} (hW : MatLoaded n mb W s)
    (f : (Network.mk W src snk).Flow) (hf : FlowStored sb f s) :
    let t := (Memory.spec 0).clientState s (bfsProg (⟨n, mb, sb, B⟩, src.val))
    (∀ a < sb + n * n, t.mem a = s.mem a) ∧
      (∀ x : Fin n, t.mem (distAddr ⟨n, mb, sb, B⟩ x.val) = f.resDist x) ∧
      (∀ x : Fin n, 0 < f.resDist x → f.resDist x < n →
        ∃ u : Fin n,
          t.mem (predAddr ⟨n, mb, sb, B⟩ x.val) = u.val ∧
          f.resDist u + 1 = f.resDist x ∧
          0 < f.resCap u x) :=
  ResidualBfs.search_spec Ctx.n (fun c => distAddr c 0) (fun c => predAddr c 0)
    readResCap fillRange (c := ⟨n, mb, sb, B⟩) (N := Network.mk W src snk) f (by rfl)
    (fun t ht u v => ⟨readResCap_spec hB (hW.congr hlay ht) (hf.congr ht) u v,
      readResCap_state _ t⟩)
    (let h := fillRange_spec (distAddr ⟨n, mb, sb, B⟩ 0) n n s
     ⟨h.1, fun a ha => h.2 a (Or.inl ha)⟩)

end Semantics

end Internal

end Cslib.Algorithms.WordRAM.EdmondsKarp
