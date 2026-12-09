/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatBound

/-!
# Streaming fold combinator for paired framed lists

Provides `Turing.MultiTapeTM.ComputableInTimeAndSpace.streamFold_pair_list`, a quantitative
single-pass streaming fold wrapper over `(init x, elems x)` with polynomial-time callbacks and a
uniform encoded state/element size bound. Placed in its own module rather than
`Complexity.Streaming` to avoid triggering rebuilds across unrelated importers of `Streaming`.
-/

namespace Turing.MultiTapeTM

open Encodings Internal.NativeCompiler

public section

/-- Single-pass streaming fold over a framed pair-encoded list `(init x, elems x)` with
polynomial-time step/emit callbacks and uniform encoded state/element size bound `lMax x`. -/
theorem ComputableInTimeAndSpace.streamFold_pair_list {α σ β γ : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool}
    (init : γ → σ) (elems : γ → List α)
    (hL : ∀ x, encIn x = encProd encS (encList encA) (init x, elems x))
    {next : σ × α → σ} {emit : σ × α → List β} {g : γ → List β}
    (hnext : ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : ComputableInPolyTime emit (encProd encS encA) (encList encB))
    (hg : ∀ x, encList encB (g x) =
      streamEmit next (fun p => encList encB (emit p)) (init x) (elems x))
    {lMax : γ → ℕ}
    (hS : ∀ x j, j ≤ (elems x).length →
      (encS (streamState (init x) next (elems x) j)).length ≤ lMax x)
    (hA : ∀ x j (hj : j < (elems x).length), (encA (elems x)[j]).length ≤ lMax x) :
    ∃ c d, ComputableInTimeAndSpace g encIn (encList encB)
      (fun x => c * ((encIn x).length + ((elems x).length + 1) * (lMax x + 1) ^ d + 1))
      (fun x => c * ((lMax x + 1) ^ d + 1)) := by
  have commonBounds {β : Type} {e : β ↪ List Bool} {f : σ × α → β}
      (h : ComputableInPolyTime f (encProd encS encA) e) :
      ∃ c d, ComputableInTimeAndSpace f (encProd encS encA) e
        (fun a => c * ((encProd encS encA a).length + 1) ^ d)
        (fun a => c * ((encProd encS encA a).length + 1) ^ d) := by
    obtain ⟨d, _, ⟨⟨t, s, ⟨ct, ht⟩, ⟨cs, hs⟩, hm⟩, _⟩⟩ := h.exists_degree
    exact ⟨ct + cs, d, hm.mono
      (fun a => (ht a).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ct cs)))
      (fun a => (hs a).trans (Nat.mul_le_mul_right _ (Nat.le_add_left cs ct)))⟩
  obtain ⟨cn, dn, hn⟩ := commonBounds hnext
  obtain ⟨ce, de, he⟩ := commonBounds hemit
  obtain ⟨cf, hf⟩ := computableInTimeAndSpace_of_const (encIn := encS) (encOut := encUnit) ()
  let d := max dn de + 1
  let K := 3 ^ d * (cn + ce + 1) + 4
  have hstep_pow (x : γ) (j : ℕ) (hj : j < (elems x).length) :
      cn * ((encProd encS encA (streamState (init x) next (elems x) j, (elems x)[j])).length +
          1) ^ dn ≤ cn * (3 ^ d * (lMax x + 1) ^ d) ∧
        ce * ((encProd encS encA (streamState (init x) next (elems x) j, (elems x)[j])).length +
            1) ^ de ≤ ce * (3 ^ d * (lMax x + 1) ^ d) := by
    have hs0 := hS x j hj.le
    have ha := hA x j hj
    have hlen_p : (encProd encS encA (streamState (init x) next (elems x) j,
        (elems x)[j])).length + 1 ≤ 3 * (lMax x + 1) := by enc_len
    exact ⟨by nat_bound, by nat_bound⟩
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (g := g) (encOut := encList encB) (encF := encUnit)
    frameValueReader (fun a => delimit (encA a)) (fun a => delimit_ne_nil (encA a))
    (fun a rest => read_frameValueReader (encA a) rest)
    init elems
    (fun x => by rw [hL x, encProd_apply]; rfl)
    hn he hf
    (fun x => by simp [hg x, encUnit_apply])
    (roundCost := fun x _ => K * (lMax x + 1) ^ d)
    (sMax := fun x => K * (lMax x + 1) ^ d)
    (lMax := lMax)
    (fun x j hj => by
      obtain ⟨h1, h2⟩ := hstep_pow x j hj
      dsimp only [K]
      nat_bound [hS x j hj.le, hS x (j + 1) hj, hA x j hj])
    (fun x j hj => by
      obtain ⟨h1, h2⟩ := hstep_pow x j hj
      dsimp only [K]
      nat_bound)
    hS hA
  refine ⟨c * (cf + K + 4), d, hc.mono (fun x => ?_) (fun x => ?_)⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    nat_bound
  · nat_bound

end

end Turing.MultiTapeTM
