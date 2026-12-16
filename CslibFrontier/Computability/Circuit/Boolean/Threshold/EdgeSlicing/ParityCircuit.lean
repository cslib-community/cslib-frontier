/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.EdgeSlicing.ParityDepthTwo
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Parity

/-!
# The depth-two parity wire bound for CSLib's weighted threshold circuits

Prototype. Transfers `D2.inputWires_ge` to the leveled circuits of
`ImpagliazzoPaturiSaks.LeveledCircuit` and to CSLib's weighted threshold circuits
(`Circuit` over `WeightedThreshold.signature`): a circuit of depth at most two computing parity on
`N + 1` bits has `(N + 1) · N ≤ 2 (20 ⌊log₃ N⌋ + 8) · wireCount`, i.e. `Ω(n² / log n)` active
wires. Skip wires from the inputs to the output are allowed. The `{0,1}` inputs of `gateValue` are
rewritten in the `±1` form of `D2` by `[b] w = w/2 - (w/2) · signVal b`.
-/

@[expose] public section

namespace Cslib.EdgeSlicing

open Finset Cslib.BitString Cslib.Circuits.Boolean ImpagliazzoPaturiSaks

variable {n : ℕ}

/-- `[b] w = w / 2 - (w / 2) · signVal b`. -/
theorem ite_eq_half_sub (b : Bool) (w : ℝ) :
    (if b then w else 0) = w / 2 + -(w / 2) * signVal b := by
  cases b <;> simp [signVal]

/-- The depth-two circuit of `D2` read off a leveled circuit at its gate `j`: the bottom gates are
the level-one gates, the output is gate `j`. -/
noncomputable def ofLeveled (C : LeveledCircuit n ℝ) (j : Fin C.N) : D2 n C.N where
  w g k := if C.level g = 1 then -(C.w g k / 2) else 0
  θ g := C.b g - ∑ k, C.w g k / 2
  β k := -(C.w j k / 2)
  γ g := C.v j g
  θ₀ := C.b j - ∑ k, C.w j k / 2

theorem sum_ite_eq (w : Fin n → ℝ) (x : Fin n → Bool) :
    (∑ k, if x k then w k else 0) = ∑ k, w k / 2 + ∑ k, -(w k / 2) * signVal (x k) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => ite_eq_half_sub _ _

theorem gate_ofLeveled (C : LeveledCircuit n ℝ) (j : Fin C.N) {g : Fin C.N} (hg : C.level g = 1)
    (x : Fin n → Bool) : (ofLeveled C j).gate g x = C.eval x g := by
  rw [C.eval_gate x g]
  have hv : ∀ i, C.v g i = 0 := fun i => C.v_eq_zero g i (by have := C.one_le_level i; omega)
  have h0 : (∑ i, if C.eval x i then C.v g i else 0) = 0 := by simp [hv]
  unfold gateValue D2.gate D2.act
  rw [h0, add_zero, sum_ite_eq]
  simp only [ofLeveled, hg, ↓reduceIte]
  apply decide_eq_decide.2
  constructor <;> intro h <;> linarith

theorem out_ofLeveled (C : LeveledCircuit n ℝ) (j : Fin C.N) (hj : C.level j ≤ 2)
    (x : Fin n → Bool) : (ofLeveled C j).out x = C.eval x j := by
  rw [C.eval_gate x j]
  have hS : (∑ g, if C.eval x g then C.v j g else 0) =
      ∑ g, (ofLeveled C j).γ g * (if (ofLeveled C j).gate g x then 1 else 0) := by
    refine sum_congr rfl fun g _ => ?_
    by_cases hz : C.v j g = 0
    · simp [ofLeveled, hz]
    · have hlt : C.level g < C.level j := by
        by_contra h
        exact hz (C.v_eq_zero j g h)
      have h1 : C.level g = 1 := by have := C.one_le_level g; omega
      rw [gate_ofLeveled C j h1 x]
      simp only [ofLeveled]
      cases C.eval x g <;> simp
  unfold gateValue D2.out D2.outSum
  rw [hS, sum_ite_eq]
  simp only [ofLeveled]
  apply decide_eq_decide.2
  constructor <;> intro h <;> linarith

theorem inputWires_ofLeveled_le (C : LeveledCircuit n ℝ) (j : Fin C.N) :
    (ofLeveled C j).inputWires ≤ C.wires univ := by
  unfold D2.inputWires D2.readers LeveledCircuit.wires
  calc ∑ i, #(univ.filter fun g => (ofLeveled C j).w g i ≠ 0)
      = ∑ g, #(univ.filter fun i => (ofLeveled C j).w g i ≠ 0) := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ g, (#(univ.filter fun i => C.w g i ≠ 0) + #(univ.filter fun i => C.v g i ≠ 0)) := by
        refine sum_le_sum fun g _ => le_add_right (card_le_card fun i hi => ?_)
        rw [mem_filter] at hi ⊢
        refine ⟨mem_univ _, fun h0 => hi.2 ?_⟩
        simp [ofLeveled, h0]

/-- **Depth-two parity wire bound, leveled form**: if gate `j` of level at most two of a leveled
real threshold circuit computes parity on `N + 1` bits, the circuit has
`(N + 1) · N ≤ 2 (20 ⌊log₃ N⌋ + 8) · wires`. -/
theorem mul_le_wires_of_parity {N : ℕ} (C : LeveledCircuit (N + 1) ℝ) (j : Fin C.N)
    (hj : C.level j ≤ 2) (hpar : ∀ x, C.eval x j = parity (N + 1) x) :
    (N + 1) * N ≤ 2 * (20 * Nat.log 3 N + 8) * C.wires univ := by
  have hC : ∀ x k, (ofLeveled C j).out (flip k x) = !(ofLeveled C j).out x := by
    intro x k
    rw [out_ofLeveled C j hj, out_ofLeveled C j hj, hpar, hpar]
    exact parity_update_not x k
  exact ((ofLeveled C j).inputWires_ge hC).trans
    (Nat.mul_le_mul_left _ (inputWires_ofLeveled_le C j))

end Cslib.EdgeSlicing

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString ImpagliazzoPaturiSaks

/-- **Depth-two parity wire bound** for CSLib's weighted threshold circuits: a circuit of depth at
most two computing parity on `N + 1` bits has `(N + 1) · N ≤ 2 (20 ⌊log₃ N⌋ + 8) · wireCount`,
so `Ω(n² / log n)` active wires; `n²` wires suffice. The edge-slicing bound is Wang–Zhang
(arXiv 2612.20555), the reduction Paturi–Saks Lemma 1. -/
theorem mul_le_wireCount_of_computes_parity_of_depth_le_two {N : ℕ}
    (c : Circuit signature (N + 1) 1) (hc : c.Computes interpretation (single (parity (N + 1))))
    (hd : c.depth ≤ 2) : (N + 1) * N ≤ 2 * (20 * Nat.log 3 N + 8) * c.wireCount := by
  have hpar : ∀ x, c.program.trace interpretation x (c.outputs 0) = parity (N + 1) x :=
    fun x => congrFun (hc x) 0
  cases ho : c.outputs 0 with
  | input i =>
    rw [ho] at hpar
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · exfalso
      obtain ⟨i', hi'⟩ : ∃ i' : Fin (N + 1), i' ≠ i :=
        Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
      have hp : ∀ x : BitString (N + 1), x i = parity (N + 1) x := hpar
      have h1 := hp (Function.update (fun _ => false) i' (!false))
      rw [parity_update_not, Function.update_of_ne hi'.symm, ← hp (fun _ => false)] at h1
      simp at h1
  | gate j =>
    rw [ho] at hpar
    have hout : c.program.wireDepths (c.outputs 0) ≤ 2 := (c.outputDepths_le_depth 0).trans hd
    rw [ho, Program.wireDepths_gateWire] at hout
    have hlev : (toLeveled c.program 2).level j ≤ 2 := by
      change (if c.program.depths j ≤ 2 then c.program.depths j else 1) ≤ 2
      simp [hout]
    have hval : ∀ x, (toLeveled c.program 2).eval x j = parity (N + 1) x := fun x => by
      rw [eval_toLeveled c.program 2 x _ j rfl hout]
      exact hpar x
    exact (Cslib.EdgeSlicing.mul_le_wires_of_parity _ j hlev hval).trans
      (Nat.mul_le_mul_left _ (wires_toLeveled_le c.program 2))

end Cslib.Circuits.Boolean.WeightedThreshold
