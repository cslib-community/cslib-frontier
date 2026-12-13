/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.ActiveSplit
public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.Observables
import CslibFrontier.Tactic.SumRing

/-!
# Single-cut transition-amplitude, phase-state fidelity, and output-support bounds

Transition-amplitude cut factorization (`exists_run_glue_cut_factorization`), quadratic phase-state
preparation fidelity bound (`sq_fidelity_phaseState_mul_le_of_capped`), and the single-cut
output-support fooling-set bound (`card_le_of_output_support_cut`) for basis outputs with
unrestricted ancilla garbage and input-dependent phases.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix
open scoped Finset Kronecker

private theorem card_cut_prod_bool {E_fin : Type} (Ecut : Set E_fin) [Fintype Ecut]
    [DecidableEq Ecut] :
    (Fintype.card ((Ecut → Bool) × Bool) : ℝ) = 2 * (2 : ℝ) ^ Ecut.ncard := by
  have hE : Fintype.card Ecut = Ecut.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, hE, mul_comm]
  push_cast; rfl

open Classical in
/-- Transition-amplitude cut factorization across any vertex cut `P` of a `CappedWireNet`. -/
private theorem exists_run_glue_cut_factorization {n N : ℕ}
    {C : Quantum.Circuit N} {e : Fin n ↪ Fin N} (x₀ : Fin N → Bool)
    {A : Set (Fin N)} (heA : Set.range e ⊆ A)
    {L : List (ActiveGate ↥A)} {inactU : {q : Fin N // q ∉ A} → unitaryGroup Bool ℂ}
    (hsplit : ∀ y x : Fin N → Bool,
      (C.matrix : Matrix _ _ ℂ) y x =
        (evalAct L : Matrix (↥A → Bool) (↥A → Bool) ℂ) (A.domRestrict y) (A.domRestrict x) *
          ∏ q : {q : Fin N // q ∉ A}, (inactU q : Matrix Bool Bool ℂ) (y q.val) (x q.val))
    {V_fin E_fin : Type} [Fintype V_fin] [Fintype E_fin] [DecidableEq E_fin]
    (G : Multigraph V_fin E_fin) (inVert outVert : ↥A ↪ V_fin)
    (F : V_fin → (↥A → Bool) → (↥A → Bool) → (E_fin → Bool) → ℂ)
    (hcontract : ∀ y x : ↥A → Bool, evalAct L y x = ∑ γ : E_fin → Bool, ∏ v : V_fin, F v x y γ)
    (hloc_in : ∀ v x₁ x₂ y γ, (∀ q, inVert q = v → x₁ q = x₂ q) → F v x₁ y γ = F v x₂ y γ)
    (hloc_out : ∀ v x y₁ y₂ γ, (∀ q, outVert q = v → y₁ q = y₂ q) → F v x y₁ γ = F v x y₂ γ)
    (hloc_edge : ∀ v x y γ₁ γ₂, Set.EqOn γ₁ γ₂ (G.incidenceSet v) → F v x y γ₁ = F v x y γ₂)
    (P : Set V_fin) :
    let X : Set (Fin n) := {i | inVert ⟨e i, heA ⟨i, rfl⟩⟩ ∈ P}
    let Y : Set (Fin n) := {j | outVert ⟨e j, heA ⟨j, rfl⟩⟩ ∈ P}
    let Ecut : Set E_fin := G.edgeCut P
    ∃ (Φ' : (X → Bool) → (Y → Bool) → (Ecut → Bool) → ℂ)
      (Ψ' : (↥Xᶜ → Bool) → (↥Yᶜ → Bool) → (Ecut → Bool) → ℂ),
      ∀ (xP : X → Bool) (xPc : ↥Xᶜ → Bool) (yP : Y → Bool) (yPc : ↥Yᶜ → Bool),
        (C.run (Quantum.glue e
            ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (xP, xPc)) x₀)).ofLp
          (Quantum.glue e
            ((Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool).symm (yP, yPc)) x₀) =
        ∑ τ : Ecut → Bool, Φ' xP yP τ * Ψ' xPc yPc τ := by
  classical
  intro X Y Ecut
  obtain ⟨Φ, Ψ, hamp⟩ := amplitude_cut_factorization G inVert outVert F
    hcontract hloc_in hloc_out hloc_edge P
  let c_inact : ℂ :=
    ∏ q : {q : Fin N // q ∉ A}, (inactU q : Matrix Bool Bool ℂ) (x₀ q.val) (x₀ q.val)
  obtain ⟨liftXP, liftXPc, hdom_XP, hdom_XPc⟩ :=
    exists_lift_domRestrict_glue e x₀ heA {q | inVert q ∈ P}
  obtain ⟨liftYP, liftYPc, hdom_YP, hdom_YPc⟩ :=
    exists_lift_domRestrict_glue e x₀ heA {q | outVert q ∈ P}
  refine ⟨fun xP yP τ => c_inact * Φ (liftXP xP) (liftYP yP) τ,
    fun xPc yPc τ => Ψ (liftXPc xPc) (liftYPc yPc) τ, fun xP xPc yP yPc => ?_⟩
  have hamp1 := hamp
    (A.domRestrict (Quantum.glue e
      ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (xP, xPc)) x₀))
    (A.domRestrict (Quantum.glue e
      ((Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool).symm (yP, yPc)) x₀))
  erw [hdom_XP xP xPc, hdom_XPc xP xPc, hdom_YP yP yPc, hdom_YPc yP yPc] at hamp1
  rw [Quantum.Circuit.run, Quantum.Circuit.eval_ket_apply, hsplit, hamp1]
  have hcin : (∏ q : {q : Fin N // q ∉ A}, (inactU q : Matrix Bool Bool ℂ)
      (Quantum.glue e ((Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool).symm (yP, yPc))
        x₀ q.val)
      (Quantum.glue e ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (xP, xPc))
        x₀ q.val)) = c_inact :=
    Finset.prod_congr rfl fun q _ => by
      rw [Quantum.glue_of_not e _ x₀ (fun i hi => q.property (heA ⟨i, hi⟩)),
        Quantum.glue_of_not e _ x₀ (fun i hi => q.property (heA ⟨i, hi⟩))]
  sum_ring [hcin]

open Classical in
private theorem signMatrix_quadForm_ofReal {n : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (Y : Set (Fin n)) (a : Y → Bool) (b : ↥Yᶜ → Bool) :
    ((Communication.signMatrix ℝ
        (fun a' b' => BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool).symm (a', b'))) a b : ℝ) : ℂ) =
      if BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool).symm (a, b)) then -1 else 1 := by
  simp only [Communication.signMatrix_apply]
  cases BitString.quadForm Q ((Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool).symm (a, b)) <;>
    simp

open Classical in
/-- Complex single-cut Frobenius inequality against the `±1` quadratic-form sign matrix on `Y`. -/
private theorem sq_norm_sum_sign_cutFactor_le {n : ℕ} {E_fin : Type}
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (Y : Set (Fin n))
    (Ecut : Set E_fin) [Fintype Ecut] [DecidableEq Ecut]
    (Φ : (Y → Bool) → (Ecut → Bool) → ℂ) (Ψ : (↥Yᶜ → Bool) → (Ecut → Bool) → ℂ) :
    let glueY := (Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool).symm
    let S := Communication.signMatrix ℝ (fun a b => BitString.quadForm Q (glueY (a, b)))
    ‖∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool,
        ((S a b : ℝ) : ℂ) * ∑ τ : Ecut → Bool, Φ a τ * Ψ b τ‖ ^ 2 *
        (2 : ℝ) ^ (Q + Qᵀ).cutRank Y ≤
      2 * (2 : ℝ) ^ Ecut.ncard * (2 : ℝ) ^ n *
        ∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool, ‖∑ τ : Ecut → Bool, Φ a τ * Ψ b τ‖ ^ 2 := by
  intro glueY S
  let U_re := realCutLeft Φ
  let V_re := realCutRight Ψ
  let U_im := realCutLeft (fun a τ => -Complex.I * Φ a τ)
  let V_im := realCutRight Ψ
  set S_re : ℝ := ∑ a, ∑ b, S a b * (U_re * V_re) a b
  set S_im : ℝ := ∑ a, ∑ b, S a b * (U_im * V_im) a b
  have hsum_eq : (∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool,
        ((S a b : ℝ) : ℂ) * ∑ τ : Ecut → Bool, Φ a τ * Ψ b τ) =
      (S_re : ℂ) + Complex.I * (S_im : ℂ) := by
    dsimp only [S_re, S_im]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.re_add_im (∑ τ, Φ a τ * Ψ b τ),
      ← realCutLeft_mul_realCutRight_apply Φ Ψ a b,
      ← realCutLeft_neg_I_mul_realCutRight_apply Φ Ψ a b]
    ring
  have hnorm_lhs : ‖∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool,
        ((S a b : ℝ) : ℂ) * ∑ τ : Ecut → Bool, Φ a τ * Ψ b τ‖ ^ 2 = S_re ^ 2 + S_im ^ 2 := by
    rw [hsum_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hnorm_rhs (a : Y → Bool) (b : ↥Yᶜ → Bool) :
      ‖∑ τ : Ecut → Bool, Φ a τ * Ψ b τ‖ ^ 2 = (U_re * V_re) a b ^ 2 + (U_im * V_im) a b ^ 2 := by
    rw [realCutLeft_mul_realCutRight_apply, realCutLeft_neg_I_mul_realCutRight_apply,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hfrob (U_m : Matrix (Y → Bool) ((Ecut → Bool) × Bool) ℝ)
      (V_m : Matrix ((Ecut → Bool) × Bool) (↥Yᶜ → Bool) ℝ) :
      (∑ a, ∑ b, S a b * (U_m * V_m) a b) ^ 2 * (2 : ℝ) ^ (Q + Qᵀ).cutRank Y ≤
        2 * (2 : ℝ) ^ Ecut.ncard * (2 : ℝ) ^ n * ∑ a, ∑ b, (U_m * V_m) a b ^ 2 :=
    (Communication.sq_sum_mul_signMatrix_quadForm_le_card_of_mul Q Y U_m V_m).trans_eq
      (by rw [Fintype.card_fin, card_cut_prod_bool Ecut])
  rw [hnorm_lhs, add_mul]
  calc _ ≤ 2 * (2 : ℝ) ^ Ecut.ncard * (2 : ℝ) ^ n * ∑ a, ∑ b, (U_re * V_re) a b ^ 2 +
          2 * (2 : ℝ) ^ Ecut.ncard * (2 : ℝ) ^ n * ∑ a, ∑ b, (U_im * V_im) a b ^ 2 :=
        add_le_add (hfrob U_re V_re) (hfrob U_im V_im)
    _ = 2 * (2 : ℝ) ^ Ecut.ncard * (2 : ℝ) ^ n *
          ∑ a, ∑ b, ‖∑ τ : Ecut → Bool, Φ a τ * Ψ b τ‖ ^ 2 := by
        rw [← mul_add]
        simp_rw [← Finset.sum_add_distrib, ← hnorm_rhs]

open Classical in
/-- Single-cut state-preparation fidelity inequality for `phaseState Q e x₀`: across any cut `P`
inducing `Y = {i | outVert ⟨e i, _⟩ ∈ P}`,
`‖inner ℂ (phaseState Q e x₀) (C.run x₀)‖ ^ 2 * 2 ^ (Q + Qᵀ).cutRank Y ≤ 4 * 2 ^ |G.edgeCut P|`. -/
theorem sq_fidelity_phaseState_mul_le_of_capped {n N : ℕ}
    {C : Quantum.Circuit N} {e : Fin n ↪ Fin N} {x₀ : Fin N → Bool}
    {A : Set (Fin N)} (heA : Set.range e ⊆ A)
    {L : List (ActiveGate ↥A)} {inactU : {q : Fin N // q ∉ A} → unitaryGroup Bool ℂ}
    (hsplit : ∀ y x : Fin N → Bool,
      (C.matrix : Matrix _ _ ℂ) y x =
        (evalAct L : Matrix (↥A → Bool) (↥A → Bool) ℂ) (A.domRestrict y) (A.domRestrict x) *
          ∏ q : {q : Fin N // q ∉ A}, (inactU q : Matrix Bool Bool ℂ) (y q.val) (x q.val))
    {V_fin E_fin : Type} [Fintype V_fin] [Fintype E_fin] [DecidableEq E_fin]
    (G : Multigraph V_fin E_fin) (inVert outVert : ↥A ↪ V_fin)
    (F : V_fin → (↥A → Bool) → (↥A → Bool) → (E_fin → Bool) → ℂ)
    (hcontract : ∀ y x : ↥A → Bool, evalAct L y x = ∑ γ : E_fin → Bool, ∏ v : V_fin, F v x y γ)
    (hloc_in : ∀ v x₁ x₂ y γ, (∀ q, inVert q = v → x₁ q = x₂ q) → F v x₁ y γ = F v x₂ y γ)
    (hloc_out : ∀ v x y₁ y₂ γ, (∀ q, outVert q = v → y₁ q = y₂ q) → F v x y₁ γ = F v x y₂ γ)
    (hloc_edge : ∀ v x y γ₁ γ₂, Set.EqOn γ₁ γ₂ (G.incidenceSet v) → F v x y γ₁ = F v x y γ₂)
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (P : Set V_fin) :
    let Y : Set (Fin n) := {i | outVert ⟨e i, heA ⟨i, rfl⟩⟩ ∈ P}
    ‖inner ℂ (phaseState Q e x₀) (C.run x₀)‖ ^ 2 * (2 : ℝ) ^ (Q + Qᵀ).cutRank Y ≤
      4 * (2 : ℝ) ^ (G.edgeCut P).ncard := by
  intro Y
  let X : Set (Fin n) := {i | inVert ⟨e i, heA ⟨i, rfl⟩⟩ ∈ P}
  let Ecut : Set E_fin := G.edgeCut P
  let glueY := (Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool).symm
  obtain ⟨Φ', Ψ', hrun_cut⟩ := exists_run_glue_cut_factorization x₀ heA hsplit G inVert outVert F
    hcontract hloc_in hloc_out hloc_edge P
  let p₀ := (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool) (x₀ ∘ e)
  let amp (z : Fin n → Bool) : ℂ := (C.run x₀).ofLp (Quantum.glue e z x₀)
  have hamp_z (a : Y → Bool) (b : ↥Yᶜ → Bool) :
      amp (glueY (a, b)) = ∑ τ : Ecut → Bool, Φ' p₀.1 a τ * Ψ' p₀.2 b τ := by
    have hx₀ : Quantum.glue e ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm p₀) x₀ =
        x₀ := by
      rw [Equiv.symm_apply_apply]
      ext q
      by_cases h : ∃ i, e i = q
      · obtain ⟨i, rfl⟩ := h
        exact Quantum.glue_apply_emb e (x₀ ∘ e) x₀ i
      · exact Quantum.glue_of_not e (x₀ ∘ e) x₀ fun i hi => h ⟨i, hi⟩
    have hrc := hrun_cut p₀.1 p₀.2 a b
    dsimp only [amp, glueY]
    rwa [Prod.mk.eta, hx₀] at hrc
  have hnorm_sum_le :
      (∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool, ‖∑ τ : Ecut → Bool, Φ' p₀.1 a τ * Ψ' p₀.2 b τ‖ ^ 2) ≤
        1 := by
    simp_rw [← hamp_z]
    rw [show (∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool, ‖amp (glueY (a, b))‖ ^ 2) =
        ∑ z : Fin n → Bool, ‖amp z‖ ^ 2 by
          rw [← Fintype.sum_equiv glueY (fun p => ‖amp (glueY p)‖ ^ 2) _ (fun _ => rfl),
            Fintype.sum_prod_type]
          rfl,
      ← Finset.sum_image (f := fun y => ‖(C.run x₀).ofLp y‖ ^ 2)
        (fun _ _ _ _ h => Function.LeftInverse.injective (g := (· ∘ e))
          (Quantum.glue_comp e · x₀) h)]
    calc _ ≤ Quantum.measureProb (C.run x₀) Finset.univ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = ‖C.run x₀‖ ^ 2 := Quantum.measureProb_univ _
      _ = 1 := by rw [Quantum.Circuit.norm_run, one_pow]
  set S_mat := Communication.signMatrix ℝ (fun a' b' => BitString.quadForm Q (glueY (a', b')))
  have hinner_eq : inner ℂ (phaseState Q e x₀) (C.run x₀) =
      (((1 / √2) ^ n : ℝ) : ℂ) *
        ∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool,
          ((S_mat a b : ℝ) : ℂ) * ∑ τ : Ecut → Bool, Φ' p₀.1 a τ * Ψ' p₀.2 b τ := by
    rw [PiLp.inner_apply]
    have hite (y : Fin N → Bool) :
        inner ℂ ((phaseState Q e x₀).ofLp y) ((C.run x₀).ofLp y) =
          if Quantum.AgreeOff e y x₀ then
            inner ℂ ((((1 / √2) ^ n : ℝ) : ℂ) * (if BitString.quadForm Q (y ∘ e) then -1 else 1))
              ((C.run x₀).ofLp y) else 0 := by
      rw [phaseState, Quantum.embedState_apply]
      split_ifs <;> simp_all
    simp_rw [hite]
    rw [Quantum.sum_agreeOff e x₀, ← Fintype.sum_equiv glueY _ _ (fun _ => rfl),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Quantum.glue_comp, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
      signMatrix_quadForm_ofReal, ← hamp_z]
    cases BitString.quadForm Q (glueY (a, b)) <;> simp [amp] <;> ring
  have hnorm_inner : ‖inner ℂ (phaseState Q e x₀) (C.run x₀)‖ ^ 2 =
      (1 / (2 : ℝ) ^ n) *
        ‖∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool,
          ((S_mat a b : ℝ) : ℂ) * ∑ τ : Ecut → Bool, Φ' p₀.1 a τ * Ψ' p₀.2 b τ‖ ^ 2 := by
    rw [hinner_eq, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / √2) ^ n),
      sq_one_div_sqrt_two_pow, div_pow, one_pow]
  have hfrob := (sq_norm_sum_sign_cutFactor_le Q Y Ecut (Φ' p₀.1) (Ψ' p₀.2)).trans
    ((mul_le_mul_of_nonneg_left hnorm_sum_le (by positivity)).trans_eq (mul_one _))
  calc ‖inner ℂ (phaseState Q e x₀) (C.run x₀)‖ ^ 2 * (2 : ℝ) ^ (Q + Qᵀ).cutRank Y
      = 1 / (2 : ℝ) ^ n *
          (‖∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool,
              ((S_mat a b : ℝ) : ℂ) * ∑ τ : Ecut → Bool, Φ' p₀.1 a τ * Ψ' p₀.2 b τ‖ ^ 2 *
            (2 : ℝ) ^ (Q + Qᵀ).cutRank Y) := by rw [hnorm_inner]; ring
    _ ≤ 1 / (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ Ecut.ncard * (2 : ℝ) ^ n) := by gcongr
    _ = 2 * (2 : ℝ) ^ Ecut.ncard := by field_simp
    _ ≤ 4 * (2 : ℝ) ^ Ecut.ncard := by linarith [pow_pos (two_pos : (0 : ℝ) < 2) Ecut.ncard]

open Classical in
/-- Single-cut fooling-set bound for basis outputs with unrestricted ancilla garbage and phases.
Suppose every basis string `y` with nonzero amplitude in `C.run (Quantum.glue e x x₀)` agrees with
`f x` on the designated wires `e`. If crossing two inputs `x, x' ∈ S` across the input cut matches
crossing `f x` and `f x'` across the output cut only when `x = x'`, then
`S.ncard ≤ 2 ^ (G.edgeCut P).ncard`. -/
theorem card_le_of_output_support_cut {n N : ℕ}
    {C : Quantum.Circuit N} {e : Fin n ↪ Fin N} {x₀ : Fin N → Bool}
    {A : Set (Fin N)} (heA : Set.range e ⊆ A)
    {L : List (ActiveGate ↥A)} {inactM : {q : Fin N // q ∉ A} → Matrix Bool Bool ℂ}
    (hsplit : ∀ y x : Fin N → Bool,
      (C.matrix : Matrix _ _ ℂ) y x =
        (evalAct L : Matrix (↥A → Bool) (↥A → Bool) ℂ) (A.domRestrict y) (A.domRestrict x) *
          ∏ q : {q : Fin N // q ∉ A}, inactM q (y q.val) (x q.val))
    {V_fin E_fin : Type} [Fintype V_fin] [Fintype E_fin] [DecidableEq E_fin]
    (G : Multigraph V_fin E_fin) (inVert outVert : ↥A ↪ V_fin)
    (F : V_fin → (↥A → Bool) → (↥A → Bool) → (E_fin → Bool) → ℂ)
    (hcontract : ∀ y x : ↥A → Bool, evalAct L y x = ∑ γ : E_fin → Bool, ∏ v : V_fin, F v x y γ)
    (hloc_in : ∀ v x₁ x₂ y γ, (∀ q, inVert q = v → x₁ q = x₂ q) → F v x₁ y γ = F v x₂ y γ)
    (hloc_out : ∀ v x y₁ y₂ γ, (∀ q, outVert q = v → y₁ q = y₂ q) → F v x y₁ γ = F v x y₂ γ)
    (hloc_edge : ∀ v x y γ₁ γ₂, Set.EqOn γ₁ γ₂ (G.incidenceSet v) → F v x y γ₁ = F v x y γ₂)
    (P : Set V_fin) {f : (Fin n → Bool) → (Fin n → Bool)}
    (hcorrect : ∀ x y, (C.run (Quantum.glue e x x₀)).ofLp y ≠ 0 → y ∘ e = f x)
    (S : Set (Fin n → Bool))
    (hsep : ∀ x ∈ S, ∀ x' ∈ S,
      f (fun k => if inVert ⟨e k, heA ⟨k, rfl⟩⟩ ∈ P then x k else x' k) =
        (fun k => if outVert ⟨e k, heA ⟨k, rfl⟩⟩ ∈ P then f x k else f x' k) →
      x = x') :
    S.ncard ≤ 2 ^ (G.edgeCut P).ncard := by
  classical
  let X : Set (Fin n) := {k | inVert ⟨e k, heA ⟨k, rfl⟩⟩ ∈ P}
  let Y : Set ↥A := {q | outVert q ∈ P}
  let E := G.edgeCut P
  let mix (i j : ↥S) (k : Fin n) := if k ∈ X then i.val k else j.val k
  let input (i j : ↥S) := Quantum.glue e (mix i j) x₀
  have hnonzero (i : ↥S) : ∃ y, (C.run (Quantum.glue e i.val x₀)).ofLp y ≠ 0 := by
    by_contra! h
    have hz : C.run (Quantum.glue e i.val x₀) = 0 := PiLp.ext h
    have hn := C.norm_run (Quantum.glue e i.val x₀)
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  choose y hy using hnonzero
  let output (i j : ↥S) (q : Fin N) :=
    if ∀ h : q ∈ A, (⟨q, h⟩ : ↥A) ∈ Y then y i q else y j q
  have hdiag (i : ↥S) : (C.run (input i i)).ofLp (output i i) ≠ 0 := by
    have hx : mix i i = i.val := funext fun k => by simp [mix]
    have hout : output i i = y i := funext fun q => by simp [output]
    simpa only [input, hx, hout] using hy i
  have hoff (i j : ↥S) (hij : i ≠ j) : (C.run (input i j)).ofLp (output i j) = 0 := by
    by_contra h
    apply hij ∘ Subtype.ext
    apply hsep i.val i.property j.val j.property
    change f (mix i j) = _
    rw [← hcorrect (mix i j) (output i j) h]
    funext k
    have hyk (t : ↥S) : y t (e k) = f t.val k := congrFun (hcorrect _ _ (hy t)) k
    have he : e k ∈ A := heA ⟨k, rfl⟩
    simp only [Function.comp_apply, output, forall_prop_of_true he, Y, mem_ofPred_eq, hyk]
  obtain ⟨Φ, Ψ, hamp⟩ := amplitude_cut_factorization G inVert outVert F
    hcontract hloc_in hloc_out hloc_edge P
  obtain ⟨lf, rt, hlf, hrt⟩ := exists_lift_domRestrict_glue e x₀ heA {q | inVert q ∈ P}
  let c (i : ↥S) := ∏ q : {q : Fin N // q ∉ A}, inactM q (y i q.val) (x₀ q.val)
  let B : Matrix ↥S (E → Bool) ℂ := fun i τ =>
    Φ (lf (X.domRestrict i.val)) (Y.domRestrict (A.domRestrict (y i))) τ * c i
  let D : Matrix (E → Bool) ↥S ℂ := fun τ j =>
    Ψ (rt (Xᶜ.domRestrict j.val)) (Yᶜ.domRestrict (A.domRestrict (y j))) τ
  have hmul (i j : ↥S) : (B * D) i j = (C.run (input i j)).ofLp (output i j) := by
    have hx : mix i j = (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm
        (X.domRestrict i.val, Xᶜ.domRestrict j.val) :=
      funext fun k => by
        by_cases hk : k ∈ X <;> simp [mix, Equiv.piEquivPiSubtypeProd_symm_apply, hk]
    have hout : Y.domRestrict (A.domRestrict (output i j)) =
        Y.domRestrict (A.domRestrict (y i)) :=
      funext fun q => ite_eq_left fun _ => q.property
    have hout' : Yᶜ.domRestrict (A.domRestrict (output i j)) =
        Yᶜ.domRestrict (A.domRestrict (y j)) :=
      funext fun q => ite_eq_right fun h => q.property (h q.val.property)
    have hc : (∏ q : {q : Fin N // q ∉ A}, inactM q (output i j q.val) (input i j q.val)) =
        c i :=
      Finset.prod_congr rfl fun q _ => by
        have hyq : output i j q.val = y i q.val := ite_eq_left fun h => (q.property h).elim
        rw [hyq, show input i j q.val = x₀ q.val from
          Quantum.glue_of_not e _ x₀ (fun k hk => q.property (heA ⟨k, hk⟩))]
    have h := hamp (A.domRestrict (input i j)) (A.domRestrict (output i j))
    dsimp only [input] at h
    rw [hx] at h
    erw [hlf, hrt, hout, hout'] at h
    rw [Quantum.Circuit.run, Quantum.Circuit.eval_ket_apply, hsplit, hc]
    dsimp only [input]
    rw [hx, h, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  have heq : B * D = Matrix.diagonal (fun i => (C.run (input i i)).ofLp (output i i)) := by
    ext i j
    rw [hmul, Matrix.diagonal_apply]
    split
    · subst j; rfl
    · exact hoff i j (by assumption)
  have hdet : (B * D).det ≠ 0 := by
    rw [heq, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hdiag i
  have hbound := (Matrix.rank_mul_le_left B D).trans B.rank_le_card_width
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fun, Fintype.card_bool,
    ← Nat.card_eq_fintype_card (α := ↥S), Nat.card_coe_set_eq,
    ← Nat.card_eq_fintype_card (α := ↥E), Nat.card_coe_set_eq] at hbound
  exact hbound

end Cslib.Circuits.Frontier
