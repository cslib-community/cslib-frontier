/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import Mathlib.Tactic.FinCases

/-!
# Non-vacuity and boundary tests for `PermOBDDAndAffineSubspace`

Exercises:
1. Boundary cases (`n = 0`, `threshold = 0`, constant functions, empty truth tables).
2. Explicit separation between layered OBDD width (`PermOBDDWidthMCSP`) and Bryant reduced decision
   node count (`PermOBDDReducedNodeMCSP`) on the projection function `f(x₀, x₁) = x₀` and `n = 0`,
   plus a concrete `MUX₃` variable-ordering witness (`width ≤ 3`).
3. Positive and negative concrete witnesses for `AffineSubspaceMCSP` (codimension-1 hyperplane vs.
   3-point non-affine `OR₂`) and `LinearJuntaDimMCSP` (`parity 2` of dim `1` vs. `AND₂` of dim `2`).
4. Direct concrete-witness instantiations of all four checked Word-RAM deciders,
   `affineSubspaceMCSP_uniformLinearTime`, all four `Complexity.P MCSP.encInstance` memberships,
   and both constructive `levinKt` upper bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.MCSP.PermOBDDAndAffineSubspace

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Circuits.Boolean
open Cslib.Kolmogorov Cslib.MCSP Cslib.MCSP.PermOBDDAndAffineSubspace
open Cslib.WordRAM Cslib.Complexity Turing.MultiTapeTM

/-! ### Section 1: Boundary instances (`n = 0`, `threshold = 0`, constant functions) -/

private abbrev constTrue0 : MCSP.Instance := ⟨0, fun _ => true, 0⟩
private abbrev constTrue0W1 : MCSP.Instance := ⟨0, fun _ => true, 1⟩
private abbrev constFalse0 : MCSP.Instance := ⟨0, fun _ => false, 0⟩

/-- Width `0` has no starting state (`Fin 0` is empty), so `constTrue0 ∉ PermOBDDWidthMCSP`. -/
example : constTrue0 ∉ PermOBDDWidthMCSP := by
  rintro ⟨_, P, _⟩
  exact Fin.elim0 P.start

/-- Constant `true` on `0` variables has a width-`1` read-once branching program. -/
example : constTrue0W1 ∈ PermOBDDWidthMCSP :=
  ⟨Equiv.refl _, ⟨⟨0, by decide⟩, fun i => Fin.elim0 i, fun _ => true⟩, fun _ => rfl⟩

/-- On `0` variables, `reducedOBDDNodes = 0`, separating `PermOBDDReducedNodeMCSP` from
`PermOBDDWidthMCSP` at `threshold = 0`. -/
example : constTrue0 ∈ PermOBDDReducedNodeMCSP := by
  refine ⟨Equiv.refl _, ?_⟩
  simp [reducedOBDDNodes]

/-- Entire `BitString 0` is a nonempty affine subspace of codimension `0`. -/
example : constTrue0 ∈ AffineSubspaceMCSP :=
  ⟨⊤, ⟨fun i => Fin.elim0 i, trivial⟩, by simp, fun _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩

/-- The empty set `{a | false = true}` is not a nonempty affine subspace. -/
example : constFalse0 ∉ AffineSubspaceMCSP := by
  rintro ⟨A, ⟨a, ha⟩, _, hiff⟩
  exact Bool.noConfusion ((hiff a).mpr ha)

/-- Constant functions have linear-junta dimension `0`. -/
example : constTrue0 ∈ LinearJuntaDimMCSP := by
  simp [LinearJuntaDimMCSP]

/-! ### Section 2: Width vs. reduced-node separation and `MUX₃` variable-ordering witness -/

/-- Projection `f(x₀, x₁) = x₀`: has `1` reduced OBDD node, yet requires layered width `≥ 2`. -/
private def proj2Fun : BooleanFunction 2 := fun a => a 0
private abbrev proj2Inst : MCSP.Instance := ⟨2, truthTable 2 proj2Fun, 1⟩

private theorem proj2Inst_mem_permOBDDReducedNodeMCSP : proj2Inst ∈ PermOBDDReducedNodeMCSP := by
  refine ⟨Equiv.refl _, ?_⟩
  have hfun : (fun a => proj2Inst.function (a ∘ (Equiv.refl (Fin 2)).symm)) = proj2Fun := by
    funext a
    simp [MCSP.Instance.function]
  rw [hfun]
  unfold reducedOBDDNodes
  rw [Fin.sum_univ_two]
  have h0 : ((subfunctions proj2Fun (Finset.univ.filter fun j : Fin 2 =>
      (0 : Fin 2).val ≤ j.val)).filter
      fun h => ∃ x : BitString 2,
        h (Function.update x 0 false) ≠ h (Function.update x 0 true)).card ≤ 1 := by
    have hall : (Finset.univ.filter fun j : Fin 2 => (0 : Fin 2).val ≤ j.val) = Finset.univ := by
      ext j
      simp
    rw [hall]
    have hsub : subfunctions proj2Fun Finset.univ ⊆ {proj2Fun} := by
      intro h hh
      obtain ⟨z, rfl⟩ := mem_subfunctions.mp hh
      simp only [Finset.mem_singleton]
      funext a
      simp
    exact (Finset.card_filter_le _ _).trans ((Finset.card_le_card hsub).trans (by simp))
  have h1 : ((subfunctions proj2Fun (Finset.univ.filter fun j : Fin 2 =>
      (1 : Fin 2).val ≤ j.val)).filter
      fun h => ∃ x : BitString 2,
        h (Function.update x 1 false) ≠ h (Function.update x 1 true)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h hh
    obtain ⟨z, rfl⟩ := mem_subfunctions.mp hh
    rintro ⟨x, hx⟩
    apply hx
    simp [proj2Fun, Finset.piecewise]
  exact Nat.add_le_add h0 h1.le

private abbrev proj2Inst0 : MCSP.Instance := ⟨2, truthTable 2 proj2Fun, 0⟩

private theorem proj2Inst0_notMem_permOBDDReducedNodeMCSP :
    proj2Inst0 ∉ PermOBDDReducedNodeMCSP := by
  rintro ⟨π, hle⟩
  have hfun : ∀ a : BitString 2, proj2Inst0.function (a ∘ π.symm) = a (π.symm 0) := fun a => by
    simp [MCSP.Instance.function, proj2Fun]
  have hpos : 0 < reducedOBDDNodes (fun a => proj2Inst0.function (a ∘ π.symm)) := by
    unfold reducedOBDDNodes
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨π.symm 0, Finset.mem_univ _, ?_⟩
    rw [Finset.card_pos]
    let g := fun a : BitString 2 =>
      proj2Inst0.function (Finset.piecewise (Finset.univ.filter fun j : Fin 2 =>
        (π.symm 0).val ≤ j.val) a (fun _ => false) ∘ π.symm)
    refine ⟨g, Finset.mem_filter.mpr ⟨mem_subfunctions.mpr ⟨fun _ => false, rfl⟩,
      ⟨fun _ => false, ?_⟩⟩⟩
    simp [g, hfun, Finset.piecewise]
  change _ ≤ 0 at hle
  omega

private theorem proj2Inst_notMem_permOBDDWidthMCSP : proj2Inst ∉ PermOBDDWidthMCSP := by
  rintro ⟨π, P, hP⟩
  have hconst : ∀ a b : BitString 2, P.eval a = P.eval b := by
    intro a b
    have hfin : P.finalState a = P.finalState b :=
      Fin.ext (by
        have h1 : (P.finalState a).val < 1 := (P.finalState a).isLt
        have h2 : (P.finalState b).val < 1 := (P.finalState b).isLt
        omega)
    simp only [ReadOnceProgram.eval, hfin]
  have h0 := hP (fun _ => false)
  have h1 := hP (fun _ => true)
  have heq : proj2Inst.function (fun _ => false) = proj2Inst.function (fun _ => true) := by
    rw [← h0, ← h1]
    exact hconst _ _
  simp [MCSP.Instance.function, proj2Fun] at heq

/-- 3-variable multiplexer `MUX₃(s, a, b) = if s then b else a`. -/
private def mux3Fun : BooleanFunction 3 := fun x => if x 0 then x 2 else x 1
private abbrev mux3Inst : MCSP.Instance := ⟨3, truthTable 3 mux3Fun, 3⟩

/-- `MUX₃` admits a width-`3` read-once branching program in order `(s, a, b)`. -/
private theorem mux3Inst_mem_permOBDDWidthMCSP : mux3Inst ∈ PermOBDDWidthMCSP := by
  let P : ReadOnceProgram 3 (Fin 3) Bool :=
    { start := 0
      step := fun i s b =>
        match i.val with
        | 0 => if b then 2 else 1
        | 1 => if s.val = 1 then (if b then 1 else 0) else 2
        | _ => if s.val = 2 then (if b then 1 else 0) else s
      accept := fun s => s.val = 1 }
  refine ⟨Equiv.refl _, P, fun a => ?_⟩
  have hfun : mux3Inst.function a = mux3Fun a := by
    simp [MCSP.Instance.function]
  rw [hfun]
  change P.accept (Fin.foldl 3 (fun s i => P.step i s (a i)) P.start) = mux3Fun a
  simp only [Fin.foldl_succ_last, Fin.foldl_zero, P, mux3Fun]
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases ha2 : a 2 <;>
    simp [ha0, ha1, ha2]

/-! ### Section 3: Affine-subspace and linear-junta YES/NO separations (`n = 2`) -/

/-- Codimension-1 affine hyperplane `H = {a : BitString 2 | a 0 = a 1}` (`{00, 11}`). -/
private def eq2Fun : BooleanFunction 2 := fun a => a 0 == a 1
private abbrev eq2Inst : MCSP.Instance := ⟨2, truthTable 2 eq2Fun, 1⟩

private theorem eq2Inst_mem_affineSubspaceMCSP : eq2Inst ∈ AffineSubspaceMCSP := by
  let V : Submodule Bool (BitString 2) :=
    { carrier := {a | a 0 = a 1}
      zero_mem' := rfl
      add_mem' := fun {u v} hu hv => by
        change (u 0 ^^ v 0) = (u 1 ^^ v 1)
        rw [hu, hv]
      smul_mem' := fun c {u} hu => by
        cases c
        · change ((0 : Bool) • u) 0 = ((0 : Bool) • u) 1
          simp
        · change ((1 : Bool) • u) 0 = ((1 : Bool) • u) 1
          simpa using hu }
  let A : AffineSubspace Bool (BitString 2) := AffineSubspace.mk' 0 V
  have eV : Bool ≃ V :=
    { toFun := fun b => ⟨fun _ => b, rfl⟩
      invFun := fun v => v.val 0
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext (funext fun i => by
        fin_cases i <;> [rfl; exact v.property]) }
  have hcard : Nat.card V = 2 := by
    rw [← Nat.card_congr eV, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hdim : Module.finrank Bool V = 1 := by
    have hpow : 2 ^ Module.finrank Bool V = 2 ^ 1 := by
      rw [← BitString.natCard_submodule_bool V, hcard, pow_one]
    exact Nat.pow_right_injective le_rfl hpow
  refine ⟨A, ⟨0, AffineSubspace.self_mem_mk' 0 V⟩, ?_, fun a => ?_⟩
  · change 2 - Module.finrank Bool A.direction ≤ 1
    rw [AffineSubspace.direction_mk', hdim]
  · have hfun : eq2Inst.function a = (a 0 == a 1) := by
      simp [MCSP.Instance.function, eq2Fun]
    rw [hfun, beq_iff_eq]
    change a 0 = a 1 ↔ a ∈ AffineSubspace.mk' 0 V
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
    rfl

/-- `OR₂(x, y) = x || y` has 3 `true` points `{01, 10, 11}` and fails 3-point affine closure. -/
private def or2Fun : BooleanFunction 2 := fun a => a 0 || a 1
private abbrev or2Inst : MCSP.Instance := ⟨2, truthTable 2 or2Fun, 2⟩

private theorem or2Inst_notMem_affineSubspaceMCSP : or2Inst ∉ AffineSubspaceMCSP := by
  rintro ⟨A, _, _, hiff⟩
  let a : BitString 2 := fun i => decide (i = 0)
  let b : BitString 2 := fun i => decide (i = 1)
  let c : BitString 2 := fun _ => true
  have hfun : ∀ x : BitString 2, or2Inst.function x = or2Fun x := fun x => by
    simp [MCSP.Instance.function]
  have ha : a ∈ A := (hiff a).mp (by
    rw [hfun]
    decide)
  have hb : b ∈ A := (hiff b).mp (by
    rw [hfun]
    decide)
  have hc : c ∈ A := (hiff c).mp (by
    rw [hfun]
    decide)
  have hmem : (a -ᵥ b) +ᵥ c ∈ A :=
    AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction ha hb) hc
  have hzero : (a -ᵥ b) +ᵥ c = 0 := by
    funext i
    fin_cases i <;> decide
  rw [hzero] at hmem
  have ht : or2Inst.function 0 = true := (hiff 0).mpr hmem
  rw [hfun] at ht
  exact Bool.noConfusion ht

/-- `parity 2` (`a 0 ^^ a 1`) has linear-junta dimension `1`. -/
private def xor2Fun : BooleanFunction 2 := fun a => a 0 ^^ a 1
private abbrev xor2Inst : MCSP.Instance := ⟨2, truthTable 2 xor2Fun, 1⟩

private theorem xor2Inst_mem_linearJuntaDimMCSP : xor2Inst ∈ LinearJuntaDimMCSP := by
  have hf : xor2Inst.function = xor2Fun := by
    funext a
    simp [MCSP.Instance.function]
  change 2 - Module.finrank Bool (invarianceSubspace xor2Inst.function) ≤ 1
  rw [hf]
  have hpos : 1 ≤ Module.finrank Bool (invarianceSubspace xor2Fun) := by
    have hmem : (fun _ : Fin 2 => true) ∈ invarianceSubspace xor2Fun := by
      intro x
      change ((x 0 ^^ true) ^^ (x 1 ^^ true)) = (x 0 ^^ x 1)
      cases x 0 <;> cases x 1 <;> decide
    have hcard : 2 ≤ Nat.card (invarianceSubspace xor2Fun) := by
      let emb : Bool → invarianceSubspace xor2Fun := fun b =>
        ⟨fun _ => b, by
          cases b
          · exact (invarianceSubspace xor2Fun).zero_mem
          · exact hmem⟩
      have hinj : Function.Injective emb := fun b₁ b₂ h =>
        congrFun (congrArg Subtype.val h) 0
      calc 2 = Nat.card Bool := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
        _ ≤ Nat.card (invarianceSubspace xor2Fun) := Nat.card_le_card_of_injective emb hinj
    rw [BitString.natCard_submodule_bool] at hcard
    by_contra h0
    have hz : Module.finrank Bool (invarianceSubspace xor2Fun) = 0 := by omega
    rw [hz] at hcard
    omega
  exact Nat.sub_le_iff_le_add.mpr (by
    rw [add_comm]
    exact Nat.succ_le_succ hpos)

/-- `AND₂(x, y) = x && y` has trivial invariance subspace `⊥`, so linear-junta dimension is `2`. -/
private def and2Fun : BooleanFunction 2 := fun a => a 0 && a 1
private abbrev and2Inst : MCSP.Instance := ⟨2, truthTable 2 and2Fun, 1⟩

private theorem and2Inst_notMem_linearJuntaDimMCSP : and2Inst ∉ LinearJuntaDimMCSP := by
  have hf : and2Inst.function = and2Fun := by
    funext a
    simp [MCSP.Instance.function]
  change ¬(2 - Module.finrank Bool (invarianceSubspace and2Inst.function) ≤ 1)
  rw [hf]
  have hbot : invarianceSubspace and2Fun = ⊥ := by
    rw [eq_bot_iff]
    intro δ hδ
    rw [Submodule.mem_bot]
    have h1 := hδ (fun _ => true)
    have h2 : and2Fun (fun _ => true) = true := rfl
    rw [h2] at h1
    funext i
    fin_cases i
    · have h0 := h1
      change ((true ^^ δ 0) && (true ^^ δ 1)) = true at h0
      cases hδ0 : δ 0 <;> simp [hδ0, Bool.zero_eq_false] at h0 ⊢
    · have h0 := h1
      change ((true ^^ δ 0) && (true ^^ δ 1)) = true at h0
      cases hδ1 : δ 1 <;> simp [hδ1, Bool.zero_eq_false] at h0 ⊢
  rw [hbot, finrank_bot]
  omega

/-! ### Section 4: Direct concrete-witness checks of all 11 headline theorems -/

example : (permOBDDWidthCode.program outReg).Answers 10 (encodeMCSPWords mux3Inst)
    True (64 * (3 + 1) * 3 ^ 3 + 256) :=
  (permOBDDWidthCode_answers mux3Inst 10 (by decide) (by rw [fits_iff]; decide)).congr
    (iff_true_intro mux3Inst_mem_permOBDDWidthMCSP)

example : (permOBDDReducedNodeCode.program outReg).Answers 10 (encodeMCSPWords proj2Inst)
    True (80 * (2 + 1) * 3 ^ 2 + 256) :=
  (permOBDDReducedNodeCode_answers proj2Inst 10 (by decide) (by rw [fits_iff]; decide)).congr
    (iff_true_intro proj2Inst_mem_permOBDDReducedNodeMCSP)

example : (affineSubspaceCosetCode.program outReg).Answers 6 (encodeMCSPWords eq2Inst)
    True (36 * 2 ^ 2 + 64) :=
  (affineSubspaceCosetCode_answers eq2Inst 6 (by decide) (by rw [fits_iff]; decide)).congr
    (iff_true_intro eq2Inst_mem_affineSubspaceMCSP)

example :
    ∃ (c r : ℕ) (p : Program .standard r) (w : ℕ),
      p.Answers w (encodeMCSPWords eq2Inst) True (c * (2 ^ 2 + 1)) ∧
      p.Answers w (encodeMCSPWords or2Inst) False (c * (2 ^ 2 + 1)) := by
  obtain ⟨c, k, _, r, p, hp, hadm⟩ := affineSubspaceMCSP_uniformLinearTime
  obtain ⟨w, hallow, hfit⟩ := hadm eq2Inst
  have hfit_or : InputFits w (encodeMCSPWords or2Inst) := by
    refine ⟨hfit.1, fun v hv => ?_⟩
    simp only [encodeMCSPWords, List.mem_cons, List.mem_ofFn] at hv
    rcases hv with rfl | rfl | ⟨i, rfl⟩
    · exact hfit.2 2 (by simp [encodeMCSPWords])
    · exact hfit.2 2 (by simp [encodeMCSPWords])
    · exact fits_iff.mpr (by
        have h2 := fits_iff.mp (hfit.2 2 (by simp [encodeMCSPWords]))
        have hb : (truthTable 2 or2Fun i).toNat ≤ 1 := by cases truthTable 2 or2Fun i <;> decide
        omega)
  exact ⟨c, r, p, w,
    (hp eq2Inst w hallow hfit).congr (iff_true_intro eq2Inst_mem_affineSubspaceMCSP),
    (hp or2Inst w hallow hfit_or).congr (iff_false_intro or2Inst_notMem_affineSubspaceMCSP)⟩

example : (linearJuntaFWHTCode.program outReg).Answers 8 (encodeMCSPWords xor2Inst)
    True (44 * (2 + 1) * 2 ^ 2 + 128) :=
  (linearJuntaFWHTCode_answers xor2Inst 8 (by decide) (by rw [fits_iff]; decide)).congr
    (iff_true_intro xor2Inst_mem_linearJuntaDimMCSP)

example : ∃ f : MCSP.Instance → Bool,
    ComputableInPolyTime f MCSP.encInstance encBool ∧
    f mux3Inst = true ∧ f proj2Inst = false := by
  obtain ⟨f, hf, hiff⟩ := permOBDDWidthMCSP_mem_P
  exact ⟨f, hf, (hiff mux3Inst).mp mux3Inst_mem_permOBDDWidthMCSP,
    Bool.eq_false_iff.mpr fun h => proj2Inst_notMem_permOBDDWidthMCSP ((hiff proj2Inst).mpr h)⟩

example : ∃ f : MCSP.Instance → Bool,
    ComputableInPolyTime f MCSP.encInstance encBool ∧
    f proj2Inst = true ∧ f proj2Inst0 = false := by
  obtain ⟨f, hf, hiff⟩ := permOBDDReducedNodeMCSP_mem_P
  exact ⟨f, hf, (hiff proj2Inst).mp proj2Inst_mem_permOBDDReducedNodeMCSP,
    Bool.eq_false_iff.mpr fun h =>
      proj2Inst0_notMem_permOBDDReducedNodeMCSP ((hiff proj2Inst0).mpr h)⟩

example : ∃ f : MCSP.Instance → Bool,
    ComputableInPolyTime f MCSP.encInstance encBool ∧
    f eq2Inst = true ∧ f or2Inst = false := by
  obtain ⟨f, hf, hiff⟩ := affineSubspaceMCSP_mem_P
  exact ⟨f, hf, (hiff eq2Inst).mp eq2Inst_mem_affineSubspaceMCSP,
    Bool.eq_false_iff.mpr fun h => or2Inst_notMem_affineSubspaceMCSP ((hiff or2Inst).mpr h)⟩

example : ∃ f : MCSP.Instance → Bool,
    ComputableInPolyTime f MCSP.encInstance encBool ∧
    f xor2Inst = true ∧ f and2Inst = false := by
  obtain ⟨f, hf, hiff⟩ := linearJuntaDimMCSP_mem_P
  exact ⟨f, hf, (hiff xor2Inst).mp xor2Inst_mem_linearJuntaDimMCSP,
    Bool.eq_false_iff.mpr fun h => and2Inst_notMem_linearJuntaDimMCSP ((hiff and2Inst).mpr h)⟩

example : ∃ C : ℕ,
    levinKt (List.ofFn mux3Inst.table) ≤ (C * (3 * Nat.clog 2 5 * 4 + 16) : ℕ) := by
  obtain ⟨C, hC⟩ := exists_const_levinKt_le_of_mem_permOBDDWidthMCSP
  exact ⟨C, hC mux3Inst mux3Inst_mem_permOBDDWidthMCSP⟩

example : ∃ C : ℕ, levinKt (List.ofFn eq2Inst.table) ≤ (C * 2 * 3 : ℕ) := by
  obtain ⟨C, hC⟩ := exists_const_levinKt_le_of_mem_affineSubspaceMCSP
  exact ⟨C, hC eq2Inst eq2Inst_mem_affineSubspaceMCSP⟩

end CslibFrontierTests.Computability.MCSP.PermOBDDAndAffineSubspace
