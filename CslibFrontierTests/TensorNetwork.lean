/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BatchSubstitution
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Compression
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-! Concrete tests for trivalent open bit networks: self-loop compression, single-call
substitution, and batch call substitution. -/

set_option linter.privateModule false

namespace CslibFrontierTests.TensorNetwork

open Cslib.Circuits.Frontier

private def loopWithLegs (I : Type) [Finite I] : OpenBitNetwork ℕ I Unit Unit where
  src _ := ()
  tgt _ := ()
  site _ := ()
  tensor _ _ _ := 1
  tensor_congr _ _ _ _ := rfl
  exterior_congr _ _ _ _ _ := rfl

example : (loopWithLegs Unit).Trivalent ∧ (loopWithLegs Unit).size = 2 ∧
    (loopWithLegs Unit).volume = 3 ∧ ¬ (loopWithLegs Bool).Trivalent := by
  simp [loopWithLegs, OpenBitNetwork.Trivalent, OpenBitNetwork.size, OpenBitNetwork.volume,
    Nat.card_eq_fintype_card]

example : ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
    (M : OpenBitNetwork ℕ Empty V E), M.Trivalent ∧ M.volume = 2 ∧
      M.contraction Empty.elim = 2 := by
  let N : OpenBitNetwork ℕ Empty (Empty ⊕ Unit) Unit :=
    { src _ := .inr (), tgt _ := .inr (), site := Empty.elim, tensor _ _ _ := 1,
      tensor_congr _ _ _ _ := rfl, exterior_congr _ _ _ _ _ := rfl }
  let D : OpenBitNetwork ℕ Bool Unit Empty :=
    { src := Empty.elim, tgt := Empty.elim, site _ := (),
      tensor _ _ x := if x false = x true then 1 else 0,
      tensor_congr _ _ _ _ := rfl,
      exterior_congr _ _ _ _ h := by rw [h false rfl, h true rfl] }
  let ports : N.Port (.inr ()) ≃ Bool :=
    { toFun p := Sum.elim (Sum.elim (fun _ => false) (fun _ => true)) Empty.elim p.val
      invFun b := if b then ⟨.inl (.inr ()), rfl⟩ else ⟨.inl (.inl ()), rfl⟩
      left_inv := by
        rintro ⟨(u | u) | i, _⟩
        · cases u; rfl
        · cases u; rfl
        · exact i.elim
      right_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl }
  have hd : D.Trivalent := by
    rintro ⟨⟩
    change Nat.card {e : Empty // _} + Nat.card {e : Empty // _} +
      Nat.card {i : Bool // () = ()} ≤ 3
    simp [Nat.card_eq_fintype_card]
  obtain ⟨V, E, hV, hE, dE, M, ht, hsize, hval⟩ :=
    OpenBitNetwork.exists_replace_calls N D (fun _ => ports) (fun o => o.elim) hd (by
      rintro ⟨⟩ α x; simp [TensorNetwork.contraction, D, ports, N])
  refine ⟨V, E, hV, hE, dE, M, ht, by simpa [Nat.card_eq_fintype_card] using hsize, ?_⟩
  rw [hval]; simp [TensorNetwork.contraction, N]

example : ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
    (M : OpenBitNetwork ℕ Empty V E), M.Trivalent ∧ M.volume = 4 ∧
      M.contraction Empty.elim = 5 := by
  let weight (b : Bool) : ℕ := if b then 2 else 1
  let N : OpenBitNetwork ℕ Empty (Empty ⊕ Bool) Unit :=
    { src _ := .inr false, tgt _ := .inr true, site := Empty.elim, tensor _ α _ := weight (α ()),
      tensor_congr := by
        rintro (o | b) α β h
        · exact o.elim
        · cases b
          · rw [h () (.inl rfl)]
          · rw [h () (.inr rfl)]
      exterior_congr _ _ _ _ _ := rfl }
  let D : OpenBitNetwork ℕ (Fin 3 × Unit) (Fin 3) Empty :=
    { src := Empty.elim, tgt := Empty.elim, site := Prod.fst,
      tensor t _ x := weight (x (t, ())), tensor_congr _ _ _ _ := rfl,
      exterior_congr t _ _ _ h := congrArg weight (h (t, ()) rfl) }
  let ports (c : Bool) : N.Port (.inr c) ≃ Unit :=
    { toFun _ := ()
      invFun _ := if hc : c = true then ⟨.inl (.inr ()), by simp [N, hc]⟩
        else ⟨.inl (.inl ()), by cases c <;> simp_all [N]⟩
      left_inv := by
        rintro ⟨(u | u) | i, h⟩
        · change Sum.inr false = Sum.inr c at h; cases Sum.inr.inj h; rfl
        · change Sum.inr true = Sum.inr c at h; cases Sum.inr.inj h; rfl
        · exact i.elim
      right_inv _ := rfl }
  have hd : D.Trivalent := by
    intro t
    change Nat.card {e : Empty // _} + Nat.card {e : Empty // _} +
      Nat.card {p : Fin 3 × Unit // p.1 = t} ≤ 3
    simp only [Nat.card_of_isEmpty, add_zero, zero_add]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (by simp [Nat.card_eq_fintype_card])
  let slots : {c : Bool // () = ()} ↪ Fin 3 :=
    ⟨fun c => (finTwoEquiv.symm c.val).castLE (by decide), fun _ _ h =>
      Subtype.ext (finTwoEquiv.symm.injective (Fin.castLE_injective _ h))⟩
  obtain ⟨V, E, hV, hE, dE, M, ht, hsize, heval⟩ := OpenBitNetwork.exists_replace_call_batches
    N D (fun _ => ()) (fun | () => slots) ports (fun x => weight (x ())) (fun _ => false) rfl
    (fun o => o.elim) hd (fun x => by simp [TensorNetwork.contraction, D]) (by
      rintro (⟨⟩ | ⟨⟩) α x <;> simp [N, ports])
  refine ⟨V, E, hV, hE, dE, M, ht, by simpa [Nat.card_eq_fintype_card] using hsize, ?_⟩
  rw [heval]
  change (∑ α : Unit → Bool, ∏ v : Empty ⊕ Bool, weight (α ())) = 5
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
  decide

end CslibFrontierTests.TensorNetwork
