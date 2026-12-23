/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Entropy.Definitions
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Joint
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.ChangeOfMeasure
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.KullbackLeibler
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Foundations.CryptoNotes.Probability.Uniform
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Channels that contract relative entropy

This is Lemma 3.2(b): if each of several channels shrinks relative entropy by the factor `η`, then
so do all of them together. We
allow an additive term `ζ`, and these terms add up. Shearer's lemma, part (a), is needed only for a
set that contains each
coordinate independently. That is the case of part (b) in which the channels erase their inputs
(`contracts_erase`).

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching.Removal

open Law

variable {X X' Z Z' : Type} {P : Law X} {P' : Law X'} {T : X → Law Z} {T' : X'
    → Law Z'} {η ζ ζ' : ℝ}

/-- The pair `(P, T)` has contraction coefficient at most `η`, up to the additive term `ζ`. -/
def Contracts (P : Law X) (T : X → Law Z) (η ζ : ℝ) : Prop :=
  ∀ Q : Law X, Q.support ⊆ P.support → klDiv (Q.bind T) (P.bind T) ≤ η * klDiv Q P + ζ

/-- A determined input has nothing to contract. -/
theorem contracts_pure (x : X) (T : X → Law Z) (η : ℝ) : Contracts (.pure x) T η 0 := by
  intro Q hQ
  obtain rfl : Q = .pure x := by
    rw [← Q.map_const x, ← Q.map_congr_support (f := fun a =>
        a) fun a ha => by simpa using hQ ha, map_id]
  simp

/-- A channel that gives a constant with probability `1/2` has contraction coefficient at most
`1/2`, by convexity. -/
theorem contracts_erase (P : Law X) (f : X → Z) (z : Z) :
    Contracts P (fun x => law fun keep : Bool => if keep then f x else z) (1 / 2) 0 := by
  intro Q hQ
  have mixture (Q : Law X) : (Q.bind fun x => law fun keep : Bool => if keep then f x else z) =
      (unif Bool).bind fun keep => Q.map fun x => if keep then f x else z := Q.bind_comm _ _
  rw [mixture, mixture]
  refine (klDiv_bind_le_ex _ fun _ _ => support_map_mono hQ _).trans ?_
  simp only [ex_unif_bool, Bool.false_eq_true, ite_false, ite_true, Law.map_const, klDiv_self]
  linarith [klDiv_map_le hQ f]

/-- The inputs can be renamed, and a function can be applied to the output. -/
theorem Contracts.map (h : Contracts P T η ζ) {e : X → X'} (he : e.Injective) (f : Z → Z') (hP : P'
    = P.map e)
    (hT : ∀ x, T' (e x) = (T x).map f) : Contracts P' T' η ζ := by
  subst hP
  intro Q' hQ'
  have := P.nonempty
  obtain ⟨back, hback⟩ := he.hasLeftInverse
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : Law X, Q.support ⊆ P.support ∧ Q.map e = Q' := by
    refine ⟨Q'.map back, by
        simpa only [map_map, hback _, map_id] using support_map_mono hQ' back, ?_⟩
    refine Q'.map_congr_support (f := fun x' => e (back x')) (g := id) fun x' hx' => ?_
    obtain ⟨x, -, rfl⟩ := mem_support_map.1 (hQ' hx')
    exact congrArg e (hback x)
  have output (Q : Law X) : (Q.map e).bind T' = (Q.bind T).map f := Q.bind_congr hT
  rw [output, output, klDiv_map_of_injective _ _ he]
  exact (klDiv_map_le (support_bind_mono hQ fun _ _ => subset_rfl) f).trans (h Q hQ)

/-- Tensorization for two channels. -/
theorem Contracts.prod (h : Contracts P T η ζ) (h' : Contracts P' T' η ζ') :
    Contracts (P.prod P') (fun x => (T x.1).prod (T' x.2)) η (ζ + ζ') := by
  intro Q₀ hQ₀
  obtain ⟨Q, Q', rfl⟩ := exists_eq_joint Q₀
  obtain ⟨hQ, hQ'⟩ := support_joint_subset (C := fun _ => P') hQ₀
  -- Given the first output `z`, the first input has the law `D z`, and the law of the second output
  -- is an average over it.
  obtain ⟨D, hD⟩ := exists_isReverse Q T
  have output : ((joint Q Q').bind fun x => (T x.1).prod (T' x.2)) =
      joint (Q.bind T) fun z => (D z).bind fun x => (Q' x).bind T' :=
    Law.ext' fun φ =>
        (Q.ex_congr fun x => (Q' x).ex_comm (T x) fun x' z => (T' x').ex fun z' => φ (z, z')).trans
      (hD.ex_eq _).symm
  have sub (z) (hz : z ∈ (Q.bind T).support) (x) (hx : x ∈ (D z).support) :
      ((Q' x).bind T').support ⊆ (P'.bind T').support :=
    support_bind_mono (hQ' x (hD.mem_support hz hx)) fun _ _ => subset_rfl
  -- So by convexity the second output contributes no more than it would if the first input were
  -- known.
  have second (z) (hz : z ∈ (Q.bind T).support) :
      KLAtMost ((D z).bind fun x =>
          (Q' x).bind T') (P'.bind T') ((D z).ex fun x => η * klDiv (Q' x) P' + ζ') := by
    simpa only [bind_const, zero_add] using
      (KLAtMost.refl (D z)).bind fun x hx => ⟨sub z hz x hx, h' _ (hQ' x (hD.mem_support hz hx))⟩
  have first : KLAtMost (Q.bind T) (P.bind T) (η * klDiv Q P + ζ) :=
      ⟨support_bind_mono hQ fun _ _ => subset_rfl, h Q hQ⟩
  have reference : ((P.prod P').bind fun x =>
      (T x.1).prod (T' x.2)) = (P.bind T).prod (P'.bind T') := by
    simp only [prod_bind, bind_prod_right, bind_prod_left]
  rw [output, reference, show klDiv (joint Q Q') (P.prod P') = _ from klDiv_joint hQ₀]
  refine (first.bind fun z hz => (second z hz).map fun z' => (z, z')).2.trans_eq ?_
  simp only [hD.ex_eq, ex_const, ex_add, ex_const_mul]
  ring

private theorem Contracts.pi_fin {n : ℕ} {X Z : Fin n → Type} {P : ∀ u, Law (X u)} {T : ∀ u,
    X u → Law (Z u)}
    (h : ∀ u, Contracts (P u) (T u) η ζ) : Contracts (.pi P) (fun x =>
        .pi fun u => T u (x u)) η (n * ζ) := by
  induction n with
  | zero =>
    rw [pi_of_isEmpty P fun u => u.elim0, Nat.cast_zero, zero_mul]
    exact contracts_pure _ _ _
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) * ζ = ζ + n * ζ by push_cast; ring]
    exact ((h 0).prod (ih fun u =>
        h u.succ)).map (Fin.consEquiv X).injective (Fin.consEquiv Z) (pi_finCons P)
      fun x => pi_finCons _

/-- **Lemma 3.2(b).** The contraction coefficient of a product is at most the largest one of the
factors. -/
theorem Contracts.pi {V : Type} [Fintype V] {X Z : V → Type} {P : ∀ u, Law (X u)} {T : ∀ u,
    X u → Law (Z u)}
    (h : ∀ u, Contracts (P u) (T u) η ζ) : Contracts (.pi P) (fun x =>
        .pi fun u => T u (x u)) η (Fintype.card V * ζ) := by
  let e := Fintype.equivFin V
  have renumber {A : V → Type} (μ : ∀ u, Law (A u)) :
      Law.pi μ = (Law.pi fun i => μ (e.symm i)).map (Equiv.piCongrLeft' A e).symm := by
    rw [← pi_map_comp μ e.symm.injective]
    exact (Law.pi μ).map_congr (f := id) fun x => ((Equiv.piCongrLeft' A e).symm_apply_apply x).symm
  refine (Contracts.pi_fin fun i =>
      h (e.symm i)).map (Equiv.piCongrLeft' X e).symm.injective (Equiv.piCongrLeft' Z e).symm
    (renumber P) fun x => ?_
  obtain ⟨x, rfl⟩ := (Equiv.piCongrLeft' X e).surjective x
  rw [Equiv.symm_apply_apply]
  exact renumber _

end MonotoneMatching.Removal

end Cslib.CryptoNotes
