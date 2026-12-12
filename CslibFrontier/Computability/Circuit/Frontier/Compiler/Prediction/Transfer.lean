/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TrivalentVolume
public import Cslib.Computability.Circuit.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork
import CslibFrontier.Computability.Circuit.Frontier.Compiler.Prediction.Circuit
import CslibFrontier.Computability.Circuit.Frontier.Compiler.Weighted
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.StateTransfer
import CslibFrontier.Computability.Circuit.InnerSize

/-!
# From partial Boolean predictions to joint trivalent volume

A full binary circuit predicts one bit per block. The predictions may depend on all the
inputs. For each block two internal bits choose a summand, and a register stores at most
`d` unresolved blocks. A signed sum cancels the differences at correct predictions.
Processing another batch requires a new predictor, but the whole chain needs just one
terminal product.

The bound is linear in the predictor size. The additional circuit work is linear in
the total input length for bounded error count, and includes a factor of `d` in general.
For one guaranteed agreement a prefix scan gives linear overhead even as `d` grows.
This is a finite transfer inequality. A lower bound for the joint volume is separate.
-/

namespace Cslib.Circuits.Frontier.Compiler.Prediction

variable {n k d L r : ℕ}

/-- Upper bound for one transition, after capping the `2 * k` private choice bits and the
acceptance output. The terms charge public and private inputs, the predictor and register
gates, and the exposed payload outputs. -/
@[expose] public def transitionBound (n k d L size : ℕ) : ℕ :=
  2 * n + 2 * k + 8 * (size + (d + 1 + d * L) * (1 + k * 7)) + 6 * (d * L) + 5

private def sign (R : Type*) [CommRing R] (i : Fin k × Bool) (b : Bool) : R :=
  if i.2 && b then -1 else 1

private theorem register_sum (R : Type*) [CommRing R] (f : (Fin L → Bool) → Bool)
    (pad : Fin L → Bool) (hf : f pad = true) (x : Fin k → Fin L → Bool) (p : Fin k → Bool)
    (hp : hammingDist (f ∘ x) p ≤ d) :
    (∑ g : Fin k × Bool → Bool, (∏ i, sign R i (g i)) *
      if fits p (Function.curry g) d then
        ∏ j : Fin d, if f (slot pad x (Function.curry g) j) then (1 : R) else 0
      else 0) = ∏ i, if f (x i) then (1 : R) else 0 := by
  refine Eq.trans ?_ (sum_shift f pad R hf x p d hp)
  refine Fintype.sum_equiv (M := R) (Equiv.curry (Fin k) Bool Bool) _ _ fun g => ?_
  rw [Fintype.prod_prod_type]
  refine congrArg₂ (· * ·) ?_ rfl
  simp [sign]

/-- Compile one predictor to a trivalent transition. Contracting its output with the
exact product on `d` slots gives the full exact product. No realization of the transition
or certificate of the errors is required as input. -/
public theorem exists_prediction_network (R : Type*) [CommRing R]
    (c : Circuit (fullSignature 2 Bool) n k) (d : ℕ) (index : Fin k → Fin L → Fin n)
    (f : (Fin L → Bool) → Bool) (pad : Fin L → Bool) (hf : f pad = true)
    (hp : ∀ x, hammingDist (fun j => f (x ∘ index j)) (c.eval fullInterpretation x) ≤ d) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin d × Fin L ⊕ Fin n) V E), N.Trivalent ∧
        N.volume ≤ transitionBound n k d L c.size ∧ ∀ x,
        (∑ y : Fin d × Fin L → Bool, N.contraction (Sum.elim y x) *
          ∏ j : Fin d, if f (fun i => y (j, i)) then (1 : R) else 0) =
            ∏ j, if f (x ∘ index j) then (1 : R) else 0 := by
  let input := Fintype.equivFin (Fin n ⊕ Fin k × Bool)
  let output := Fintype.equivFin (Fin d × Fin L ⊕ Unit)
  obtain ⟨v, hv, he⟩ := exists_shift_circuit c d pad index input output
  let payload := fun (x : Fin n → Bool) (g : Fin k × Bool → Bool) (ji : Fin d × Fin L) =>
    slot pad (fun j => x ∘ index j) (Function.curry g) ji.1 ji.2
  let accept := fun x (g : Fin k × Bool → Bool) =>
    fits (c.eval fullInterpretation x) (Function.curry g) d
  have hs (x g) : v.eval fullInterpretation (Sum.elim x g ∘ input.symm) ∘ output =
      Sum.elim (payload x g) (fun _ => accept x g) := by
    have h := he (Sum.elim x g ∘ input.symm)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at h
    exact h
  obtain ⟨_, _, _, _, _, N, hn, hvol, hc⟩ :=
    exists_weighted_output_network v fullInterpretation v.fanInAtMost_fullSignature
      input output (sign R) payload accept hs
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, N, hn, ?_, fun x => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_unit, transitionBound] at hv hvol ⊢
    lia
  · rw [hc]
    exact register_sum R f pad hf (fun j => x ∘ index j) _ (hp x)

/-- Position of each bit in a batch of old and fresh blocks. The two equivalences allow
arbitrary orderings of both the predictor's outputs and its input wires. -/
@[expose] public def blockIndex (order : Fin k ≃ Fin d ⊕ Fin r)
    (layout : Fin d × Fin L ⊕ Fin r × Fin L ≃ Fin n) (j : Fin k) (i : Fin L) : Fin n :=
  layout (Equiv.sumProdDistrib _ _ _ (order j, i))

private theorem split_product (R : Type*) [CommRing R] (f : (Fin L → Bool) → Bool)
    (order : Fin k ≃ Fin d ⊕ Fin r) (layout : Fin d × Fin L ⊕ Fin r × Fin L ≃ Fin n)
    (v : Fin d × Fin L → Bool) (x : Fin r × Fin L → Bool) :
    (∏ j, if f ((Sum.elim v x ∘ layout.symm) ∘ blockIndex order layout j)
      then (1 : R) else 0) =
      (∏ j, if f (fun i => v (j, i)) then (1 : R) else 0) *
        ∏ j, if f (fun i => x (j, i)) then (1 : R) else 0 := by
  let row (j : Fin d ⊕ Fin r) (i : Fin L) :=
    Sum.elim v x (Equiv.sumProdDistrib _ _ _ (j, i))
  have h (j) : (Sum.elim v x ∘ layout.symm) ∘ blockIndex order layout j = row (order j) := by
    funext i
    simp [blockIndex, row]
  simp only [h]
  rw [order.prod_comp (fun j => if f (row j) then (1 : R) else 0), Fintype.prod_sum_type]
  rfl

private theorem terminal (R : Type*) [CommRing R] (d : ℕ) (f : (Fin L → Bool) → Bool)
    (b : Circuit (fullSignature 2 Bool) L 1) (hb : ∀ x, b.eval fullInterpretation x 0 = f x) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq F)
      (B : OpenBitNetwork R (Fin d × Fin L) W F), B.Trivalent ∧
        B.volume ≤ d * (2 * L + 8 * b.size + 5) ∧
        ∀ v, B.contraction v = ∏ j, if f (fun i => v (j, i)) then (1 : R) else 0 := by
  obtain ⟨_, _, _, _, _, N, hn, hvol, hc⟩ :=
    exists_trivalent_openBitNetwork b fullInterpretation R b.fanInAtMost_fullSignature
  obtain ⟨_, _, _, _, _, B, ht, hv, he⟩ := N.exists_tensorPower hn d
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, B, ht,
    hv.trans (Nat.mul_le_mul_left _ hvol), fun v => ?_⟩
  simp only [he, hc, hb]

private theorem exists_tensorPower_of_transition (R : Type*) [CommRing R]
    (order : Fin k ≃ Fin d ⊕ Fin r) (layout : Fin d × Fin L ⊕ Fin r × Fin L ≃ Fin n)
    (f : (Fin L → Bool) → Bool) (pad : Fin L → Bool) (hf : f pad = true)
    (b : Circuit (fullSignature 2 Bool) L 1) (hb : ∀ x, b.eval fullInterpretation x 0 = f x)
    (t : ℕ) {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {budget : ℕ}
    (N : OpenBitNetwork R (Fin d × Fin L ⊕ Fin n) V E) (hn : N.Trivalent)
    (hv : N.volume ≤ budget) (hc : ∀ x,
      (∑ y : Fin d × Fin L → Bool, N.contraction (Sum.elim y x) *
        ∏ j : Fin d, if f (fun i => y (j, i)) then (1 : R) else 0) =
          ∏ j, if f (x ∘ blockIndex order layout j) then (1 : R) else 0) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (M : OpenBitNetwork R (Fin t × Fin r × Fin L) U G), M.Trivalent ∧
        M.volume + (t + 1) * (d * L) ≤
          t * budget + d * (2 * L + 8 * b.size + 5) ∧
        ∀ u, M.contraction u =
          ∏ a, ∏ j, if f (fun i => u (a, j, i)) then (1 : R) else 0 := by
  let e := Equiv.sumCongr (Equiv.refl (Fin d × Fin L)) layout
  obtain ⟨A, ha, va, ea⟩ := N.exists_reindex hn e
  obtain ⟨_, _, _, _, _, B, ht, vb, eb⟩ := terminal R d f b hb
  obtain ⟨_, _, _, _, _, M, hm, hvol, hM⟩ :=
    OpenBitNetwork.exists_tensorPower_of_state_transfer A B ha ht
      (fun x => ∏ j, if f (fun i => x (j, i)) then (1 : R) else 0)
      (by
        intro v x
        have h (y) : Sum.elim y (Sum.elim v x) ∘ e.symm =
            Sum.elim y (Sum.elim v x ∘ layout.symm) := by
          funext i
          cases i <;> rfl
        simp only [ea, h, eb]
        rw [hc, split_product])
      (fun z => pad z.2) (by simp [eb, hf]) t
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, M, hm, ?_, hM⟩
  rw [show Nat.card (Fin d × Fin L) = d * L by simp] at hvol
  rw [← va] at hv
  have := Nat.add_le_add (Nat.mul_le_mul_left t hv) vb
  lia

/-- Joint trivalent tensor-power realization from an actual predictor and one exact circuit.
A predictor on `d + r` blocks may err on any `d` of them. Each transition consumes `r` fresh
blocks, and only the last state needs the exact circuit on its `d` slots. -/
public theorem exists_tensorPower_of_predictor (R : Type*) [CommRing R]
    (c : Circuit (fullSignature 2 Bool) n k) (order : Fin k ≃ Fin d ⊕ Fin r)
    (layout : Fin d × Fin L ⊕ Fin r × Fin L ≃ Fin n)
    (f : (Fin L → Bool) → Bool) (pad : Fin L → Bool) (hf : f pad = true)
    (hp : ∀ x, hammingDist (fun j => f (x ∘ blockIndex order layout j))
      (c.eval fullInterpretation x) ≤ d)
    (b : Circuit (fullSignature 2 Bool) L 1) (hb : ∀ x, b.eval fullInterpretation x 0 = f x)
    (t : ℕ) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (N : OpenBitNetwork R (Fin t × Fin r × Fin L) U G), N.Trivalent ∧
        N.volume + (t + 1) * (d * L) ≤
          t * transitionBound n k d L c.size + d * (2 * L + 8 * b.size + 5) ∧
        ∀ u, N.contraction u =
          ∏ a, ∏ j, if f (fun i => u (a, j, i)) then (1 : R) else 0 := by
  obtain ⟨_, _, _, _, _, N, hn, hv, hc⟩ :=
    exists_prediction_network R c d (blockIndex order layout) f pad hf hp
  exact exists_tensorPower_of_transition R order layout f pad hf b hb t N hn hv hc

/-- Joint volume bound from an actual predictor and one exact circuit. A predictor
on `d + r` blocks may err on any `d` of them. Each transition consumes `r` fresh
blocks, and only the last state needs the exact circuit on its `d` slots. The minimum
on the left permits arbitrary sharing among all `t * r` instances. -/
public theorem minTrivalentVolume_le_of_predictor (R : Type*) [CommRing R]
    (c : Circuit (fullSignature 2 Bool) n k) (order : Fin k ≃ Fin d ⊕ Fin r)
    (layout : Fin d × Fin L ⊕ Fin r × Fin L ≃ Fin n)
    (f : (Fin L → Bool) → Bool) (pad : Fin L → Bool) (hf : f pad = true)
    (hp : ∀ x, hammingDist (fun j => f (x ∘ blockIndex order layout j))
      (c.eval fullInterpretation x) ≤ d)
    (b : Circuit (fullSignature 2 Bool) L 1) (hb : ∀ x, b.eval fullInterpretation x 0 = f x)
    (t : ℕ) :
    OpenBitNetwork.minTrivalentVolume (fun u : Fin t × Fin r × Fin L → Bool =>
      ∏ a, ∏ j, if f (fun i => u (a, j, i)) then (1 : R) else 0) + (t + 1) * (d * L) ≤
        t * transitionBound n k d L c.size + d * (2 * L + 8 * b.size + 5) := by
  obtain ⟨_, _, _, _, _, N, hn, hv, hN⟩ :=
    exists_tensorPower_of_predictor R c order layout f pad hf hp b hb t
  have hmin := OpenBitNetwork.minTrivalentVolume_le _ N hn hN
  lia

/-- Joint trivalent tensor-power realization with linear overhead from one guaranteed agreement.
A mask of predictions has one private bit per block. The circuit deletes its first mark and
leaves only `d` slots to be processed by the next transition. -/
public theorem exists_tensorPower_of_one_agreement (R : Type*) [CommRing R]
    (c : Circuit (fullSignature 2 Bool) n (d + 1)) (order : Fin (d + 1) ≃ Fin d ⊕ Fin 1)
    (layout : Fin d × Fin L ⊕ Fin 1 × Fin L ≃ Fin n)
    (f : (Fin L → Bool) → Bool)
    (hp : ∀ x, ∃ j, c.eval fullInterpretation x j = f (x ∘ blockIndex order layout j))
    (b : Circuit (fullSignature 2 Bool) L 1) (hb : ∀ x, b.eval fullInterpretation x 0 = f x)
    (t : ℕ) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (N : OpenBitNetwork R (Fin t × Fin L) U G), N.Trivalent ∧
        N.volume + (t + 1) * (d * L) ≤
          t * (8 * c.size + 2 * n + 38 * (d * L) + 25 * (d + 1) + 29) +
            d * (2 * L + 8 * b.size + 5) ∧
        ∀ u, N.contraction u =
          ∏ a : Fin t, if f (fun i => u (a, i)) then (1 : R) else 0 := by
  by_cases hpad : ∃ pad, f pad = true
  · obtain ⟨pad, hf⟩ := hpad
    let index := blockIndex order layout
    let input := Fintype.equivFin (Fin n ⊕ Fin (d + 1))
    let output := Fintype.equivFin (Fin d × Fin L ⊕ Unit)
    obtain ⟨v, hv, he⟩ := exists_eraseFirst_circuit c pad index input output
    let payload (x : Fin n → Bool) (g : Fin (d + 1) → Bool) (ji : Fin d × Fin L) :=
      eraseFirst pad (fun j => x ∘ index j) g ji.1 ji.2
    let accept (x : Fin n → Bool) (g : Fin (d + 1) → Bool) :=
      seen g (d + 1) && good (c.eval fullInterpretation x) g (d + 1)
    have hs (x g) : v.eval fullInterpretation (Sum.elim x g ∘ input.symm) ∘ output =
        Sum.elim (payload x g) (fun _ => accept x g) := by
      have h := he (Sum.elim x g ∘ input.symm)
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at h
      exact h
    obtain ⟨_, _, _, _, _, N, hn, hvol, hc⟩ :=
      exists_weighted_output_network v fullInterpretation v.fanInAtMost_fullSignature
        input output (maskSign R) payload accept hs
    obtain ⟨_, _, _, _, _, M, hm, hMv, hM⟩ :=
      exists_tensorPower_of_transition R order layout f pad hf b hb t
        (budget := 8 * c.size + 2 * n + 38 * (d * L) + 25 * (d + 1) + 29) N hn
        (by
          simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit]
            at hv hvol
          lia)
        (fun x => by rw [hc]; exact sum_eraseFirst R f pad (fun j => x ∘ index j) _ hf (hp x))
    let e : Fin t × Fin L ≃ Fin t × Fin 1 × Fin L :=
      ⟨fun p => (p.1, 0, p.2), fun p => (p.1, p.2.2), fun _ => rfl,
        fun ⟨_, j, _⟩ => by rw [Fin.eq_zero j]⟩
    obtain ⟨M', hm', hvm', hM'⟩ := M.exists_reindex hm e
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, M', hm', hvm'.symm ▸ hMv,
      fun u => (hM' u).trans ((hM _).trans (Finset.prod_congr rfl fun a _ => by simp [e]))⟩
  · have hfalse (x) : f x = false := Bool.eq_false_iff.mpr fun hx => hpad ⟨x, hx⟩
    cases t with
    | zero =>
      let N : OpenBitNetwork R (Fin 0 × Fin L) Empty Empty :=
        { src := Empty.elim, tgt := Empty.elim, site := fun a => a.1.elim0,
          tensor := Empty.elim, tensor_congr := fun v => v.elim,
          exterior_congr := fun v => v.elim }
      refine ⟨Empty, Empty, inferInstance, inferInstance, inferInstance, N, fun v => v.elim, ?_,
        fun _ => by simp [N, TensorNetwork.contraction]⟩
      simpa only [OpenBitNetwork.volume, Nat.card_eq_fintype_card, Fintype.card_empty,
        Fintype.card_prod, Fintype.card_fin, zero_mul, add_zero, zero_add, one_mul] using
        Nat.mul_le_mul_left d (show L ≤ 2 * L + 8 * b.size + 5 by omega)
    | succ t =>
      let N : OpenBitNetwork R (Fin (t + 1) × Fin L) (Option (Fin (t + 1) × Fin L)) Empty :=
        { src := Empty.elim, tgt := Empty.elim, site := some,
          tensor := fun v _ _ => match v with | none => 0 | some _ => 1,
          tensor_congr := fun _ _ _ _ => rfl, exterior_congr := fun _ _ _ _ _ => rfl }
      have htriv : N.Trivalent := fun v => by
        have hsite : {i : Fin (t + 1) × Fin L | some i = v}.ncard ≤ 1 := by
          cases v with
          | none => simp
          | some p => rw [show {i | some i = some p} = {p} by ext i; simp, Set.ncard_singleton]
        simp only [N, Set.eq_empty_of_isEmpty (s := {e : Empty | Empty.elim e = v}),
          Set.ncard_empty, zero_add]
        exact hsite.trans (by decide)
      refine ⟨_, _, inferInstance, inferInstance, inferInstance, N, htriv, ?_, fun u => ?_⟩
      · have hn : n = d * L + L := by
          simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, one_mul] using
            (Fintype.card_congr layout).symm
        have h1 := Nat.mul_le_mul_left (t + 1) (show 2 * L + 1 + d * L ≤
          8 * c.size + 2 * n + 38 * (d * L) + 25 * (d + 1) + 29 by omega)
        have h2 := Nat.mul_le_mul_left d (show L ≤ 2 * L + 8 * b.size + 5 by omega)
        have hvol : N.volume = (t + 1) * L + 1 + (t + 1) * L := by
          simp [OpenBitNetwork.volume, Nat.card_eq_fintype_card, Fintype.card_option,
            Fintype.card_prod, Fintype.card_fin]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, two_mul, Nat.mul_add, Nat.add_assoc] at h1
        rw [hvol, Nat.add_mul (t + 1) 1 (d * L), Nat.one_mul]
        omega
      · have hrhs : (∏ a : Fin (t + 1), if f (fun i => u (a, i)) then (1 : R) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (t + 1))) (by simp [hfalse])
        simp [N, TensorNetwork.contraction, hrhs]

/-- One agreement suffices for linear overhead in the input length and block count.
A mask of predictions has one private bit per block. The circuit deletes its first
mark and leaves only `d` slots to be processed by the next transition. -/
public theorem minTrivalentVolume_le_of_one_agreement (R : Type*) [CommRing R]
    (c : Circuit (fullSignature 2 Bool) n (d + 1)) (order : Fin (d + 1) ≃ Fin d ⊕ Fin 1)
    (layout : Fin d × Fin L ⊕ Fin 1 × Fin L ≃ Fin n)
    (f : (Fin L → Bool) → Bool)
    (hp : ∀ x, ∃ j, c.eval fullInterpretation x j = f (x ∘ blockIndex order layout j))
    (b : Circuit (fullSignature 2 Bool) L 1) (hb : ∀ x, b.eval fullInterpretation x 0 = f x)
    (t : ℕ) :
    OpenBitNetwork.minTrivalentVolume (fun u : Fin t × Fin L → Bool =>
      ∏ a : Fin t, if f (fun i => u (a, i)) then (1 : R) else 0) + (t + 1) * (d * L) ≤
        t * (8 * c.size + 2 * n + 38 * (d * L) + 25 * (d + 1) + 29) +
          d * (2 * L + 8 * b.size + 5) := by
  obtain ⟨_, _, _, _, _, N, hn, hv, hN⟩ :=
    exists_tensorPower_of_one_agreement R c order layout f hp b hb t
  have hmin := OpenBitNetwork.minTrivalentVolume_le _ N hn hN
  lia

end Cslib.Circuits.Frontier.Compiler.Prediction
