/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Combinatorics.Pigeonhole

/-!
# Overlap of address fibers after eliminating selector inputs

This original counting argument starts *after* elimination. A path is indexed by the answers
to the data pivots. Its residual code specifies the surviving signals and the output on every
address. Its reconstruction rows are linear in those signals, including the constant coordinate.
A formal challenge may assign inconsistent values to gate slots.

For a fixed code, every data coordinate whose address fiber spans the challenge is determined
at that challenge. The remaining coordinates must distinguish all paths with the given code.
One code therefore has small overlap simultaneously at every allowed challenge.

The hypotheses expose the two obligations of a circuit application, agreement on actual
addresses and injectivity on formal challenges. No random choice of the routing map is needed.
-/

open Finset

namespace Cslib.Circuits.Boolean.Zhegalkin

variable {m : ℕ} {Y V : Type*} [AddCommGroup V] [Module Bool V]

open scoped Classical in
/-- Data labels whose signal vectors on the corresponding address fiber span `v`.
A routing value of `none` denotes a fixed reference bit. -/
@[expose] public noncomputable def spanningLabels (route : Y → Option (Fin m))
    (signals : Y → V) (v : V) : Finset (Fin m) :=
  univ.filter fun i => v ∈ Submodule.span Bool (signals '' {y | route y = some i})

/-- A code of `d` bits leaves some residual whose fiber spans overlap at most `d` times
at every challenge where the paths can be distinguished. The chosen code occurs on a path. -/
public theorem exists_spanningLabels_card_le_of_reconstruction {d : ℕ}
    (route : Y → Option (Fin m)) (code : BitString m → BitString d)
    (signals : BitString d → Y → V) (output : BitString d → Y → Bool)
    (row : BitString m → Fin m → V →ₗ[Bool] Bool) (challenges : Set V)
    (agree : ∀ p y i, route y = some i → row p i (signals (code p) y) = output (code p) y)
    (separate : ∀ v ∈ challenges, ∀ p q, code p = code q →
      (∀ i, row p i v = row q i v) → p = q) :
    ∃ p, ∀ v ∈ challenges, (spanningLabels route (signals (code p)) v).card ≤ d := by
  classical
  by_cases hd : m ≤ d
  · exact ⟨0, fun _ _ => (card_le_univ _).trans (by simpa using hd)⟩
  have bound : Fintype.card (BitString d) * 2 ^ (m - d) ≤ Fintype.card (BitString m) := by
    rw [BitString.card, BitString.card, ← pow_add, Nat.add_sub_of_le (by omega)]
  obtain ⟨c, hc⟩ := Fintype.exists_le_card_fiber_of_mul_le_card code bound
  let P := univ.filter fun p => code p = c
  have hp (p : P) : code p.val = c := (mem_filter.mp p.property).2
  obtain ⟨p, hpc⟩ := card_pos.mp (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hc)
  refine ⟨p, fun v hv => ?_⟩
  rw [(mem_filter.mp hpc).2]
  let S := spanningLabels route (signals c) v
  have inj : Function.Injective (fun q : P => fun i : ↥(Sᶜ) => row q.val i.val v) := by
    intro q t eq
    apply Subtype.ext
    apply separate v hv _ _ ((hp q).trans (hp t).symm)
    intro i
    by_cases hi : i ∈ S
    · have he : Set.EqOn (row q.val i) (row t.val i) (signals c '' {y | route y = some i}) := by
        rintro _ ⟨y, hy, rfl⟩
        have hq := agree q.val y i hy
        have ht := agree t.val y i hy
        rw [hp q] at hq
        rw [hp t] at ht
        exact hq.trans ht.symm
      exact LinearMap.eqOn_span he (mem_filter.mp hi).2
    · exact congrFun eq ⟨i, mem_compl.mpr hi⟩
  have hcard := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_compl,
    Fintype.card_fin] at hcard
  have hle := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (hc.trans hcard)
  change S.card ≤ d
  omega

end Cslib.Circuits.Boolean.Zhegalkin
