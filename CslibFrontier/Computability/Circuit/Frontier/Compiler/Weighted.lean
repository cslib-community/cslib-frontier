/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import Cslib.Computability.Circuit.Basic
import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork

/-!
# Weighted Boolean circuits with a visible output

Keep a circuit's public input and payload visible, sum over private choices with unary
weights, and require its acceptance bit. Pairing the resulting tensor with any continuation
counts every accepting path, including collisions on the same payload.
-/

namespace Cslib.Circuits.Frontier.Compiler

variable {R : Type*} [CommSemiring R] {A G Y : Type*} {σ : Signature} {a b : ℕ}

private def legs (input : A ⊕ G ≃ Fin a) (output : Y ⊕ Unit ≃ Fin b) :
    (Y ⊕ A) ⊕ Unit ⊕ G ≃ Fin a ⊕ Fin b :=
  (Equiv.sumSumSumComm Y Unit A G).symm.trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr input output))

private theorem unpack (input : A ⊕ G ≃ Fin a) (output : Y ⊕ Unit ≃ Fin b)
    (y : Y → Bool) (x : A → Bool) (s : Unit → Bool) (g : G → Bool) :
    Sum.elim (Sum.elim y x) (Sum.elim s g) ∘ (legs input output).symm =
      Sum.elim (Sum.elim x g ∘ input.symm) (Sum.elim y s ∘ output.symm) := by
  apply ((legs input output).comp_symm_eq _ _).2
  funext i
  rcases i with ((y | x) | u | g) <;> simp [legs, Equiv.sumSumSumComm]

variable [Finite A] [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
private theorem cap_graph (c : Circuit σ a b) (I : Interpretation σ Bool)
    [Fintype (Vertex c)] [Fintype (Edge c)] [DecidableEq (Edge c)]
    (input : A ⊕ G ≃ Fin a) (output : Y ⊕ Unit ≃ Fin b) (wt : G → Bool → R)
    (y : Y → Bool) (x : A → Bool) :
    ((openGraphNetwork c I R).cap (legs input output)
      (Sum.elim (fun _ bit => if bit then 1 else 0) wt)).contraction (Sum.elim y x) =
        ∑ g : G → Bool, (∏ i, wt i (g i)) *
          if c.eval I (Sum.elim x g ∘ input.symm) ∘ output =
              Sum.elim y (fun _ => true) then 1 else 0 := by
  let : DecidableEq (Unit ⊕ G) := Classical.decEq _
  rw [OpenBitNetwork.contraction_cap,
    ← (Equiv.sumArrowEquivProdArrow Unit G Bool).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single (fun _ : Unit => true)]
  · refine Finset.sum_congr rfl fun g _ => ?_
    simp only [show ⇑(Equiv.sumArrowEquivProdArrow Unit G Bool).symm =
      (fun q => Sum.elim q.1 q.2) from rfl, Fintype.prod_sum_type,
      Fintype.prod_unique, Sum.elim_inl, Sum.elim_inr, ite_true, one_mul,
      unpack, openGraphNetwork_contraction, ← funext_iff]
    refine congrArg (_ * ·) (if_congr ?_ rfl rfl)
    exact eq_comm.trans ((output.comp_symm_eq _ _).trans eq_comm)
  · intro s _ hs
    have h : s () = false := Bool.eq_false_iff.mpr fun he =>
      hs (funext fun i => by simpa using he)
    simp [Fintype.prod_sum_type, h]
  · simp

/-- Compile a fan-in-at-most-two Boolean circuit with private choices, payload and acceptance bit.
For every continuation on the payload the contraction is the weighted path sum.
The cost counts each circuit gate once, regardless of the number of paths, and drops
the capped private-choice and acceptance wires from the exterior volume. -/
public theorem exists_weighted_output_network
    (c : Circuit σ a b) (I : Interpretation σ Bool) (hfan : c.FanInAtMost 2)
    (input : A ⊕ G ≃ Fin a) (output : Y ⊕ Unit ≃ Fin b) (wt : G → Bool → R)
    (payload : (A → Bool) → (G → Bool) → Y → Bool)
    (accept : (A → Bool) → (G → Bool) → Bool)
    (he : ∀ x g, c.eval I (Sum.elim x g ∘ input.symm) ∘ output =
      Sum.elim (payload x g) (fun _ => accept x g)) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Y ⊕ A) V E), N.Trivalent ∧
      N.volume + 1 + Fintype.card G ≤ 2 * a + 8 * c.size + 6 * b ∧
      ∀ (x : A → Bool) (H : (Y → Bool) → R),
        (∑ y, N.contraction (Sum.elim y x) * H y) =
          ∑ g, (∏ i, wt i (g i)) * if accept x g then H (payload x g) else 0 := by
  classical
  let := Fintype.ofFinite (Vertex c)
  let := Fintype.ofFinite (Edge c)
  let := Classical.decEq (Edge c)
  let M := openGraphNetwork c I R
  let w := Sum.elim (fun _ : Unit => fun bit : Bool => if bit then (1 : R) else 0) wt
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, M.cap (legs input output) w,
    (openGraphNetwork_trivalent c I R hfan).cap _ _, ?_, ?_⟩
  · have hvol := openGraphNetwork_volume_le c I R hfan
    have hcard := Nat.card_congr (legs input output)
    have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
    simp only [OpenBitNetwork.volume, Nat.card_sum, Nat.card_unique] at hvol hcard ⊢
    lia
  · intro x H
    simp only [M, w, cap_graph, he, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have test (y : Y → Bool) :
        Sum.elim (payload x g) (fun _ : Unit => accept x g) = Sum.elim y (fun _ => true) ↔
          y = payload x g ∧ accept x g = true := by
      constructor
      · exact fun e => ⟨funext fun i => (congrFun e (.inl i)).symm, congrFun e (.inr ())⟩
      · rintro ⟨rfl, hpass⟩
        rw [hpass]
    simp [test, ite_and]

end Cslib.Circuits.Frontier.Compiler
