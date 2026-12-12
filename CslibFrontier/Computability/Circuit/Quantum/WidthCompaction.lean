/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Computability.Circuit.Quantum.Input

/-!
# Active-qubit width compaction for quantum circuits

This module proves active-qubit register-width compaction for the library's native
`{H, NOT, CNOT, Toffoli}` gate codes (`Cslib.Quantum.compactGateCodes_exists`): any well-formed
circuit of `S` gates on arbitrary positive register width `width ≥ 1` can be relabelled off qubits
`0, …, max N 1 - 1` into width `width'` satisfying `max N 1 ≤ width' ≤ max N 1 + 3 * S` while
preserving gate count, well-formedness, and acceptance probabilities on all inputs of length `≤ N`.

## Main results

* `Cslib.Quantum.compactGateCodes_exists`: active-qubit width compaction for `GateCode` circuits
  from arbitrary register width `width ≥ 1` to `max N 1 ≤ width' ≤ max N 1 + 3 * gs.length`.
-/

public section

namespace Cslib.Quantum

open scoped Finset

private theorem onesProb_eq_of_mapWires {w₁ w₂ : ℕ} (h1 : 0 < w₁) (h2 : 0 < w₂)
    (e : Fin w₁ ↪ Fin w₂) (he0 : e ⟨0, h1⟩ = ⟨0, h2⟩)
    {gs₁ gs₂ : List GateCode}
    (hmap : Circuit.ofCodes w₂ gs₂ = Circuit.mapWires e (Circuit.ofCodes w₁ gs₁))
    {u : List Bool} (hinp : inputState w₂ u ∘ e = inputState w₁ u) :
    onesProb w₂ gs₂ [0] u = onesProb w₁ gs₁ [0] u := by
  rw [onesProb, onesProb, Circuit.run, Circuit.run, hmap]
  conv_lhs => rw [← glue_self e (inputState w₂ u), hinp]
  rw [← embedState_ket, Circuit.eval_mapWires_embedState, measureProb, measureProb]
  have hsum_ones {w : ℕ} (f : (Fin w → Bool) → ℝ) :
      ∑ y ∈ onesAt w [0], f y = ∑ y : Fin w → Bool, if y ∈ onesAt w [0] then f y else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum_ones, hsum_ones]
  have hacc (y : Fin w₂ → Bool) : (y ∈ onesAt w₂ [0]) ↔ (y ∘ e ∈ onesAt w₁ [0]) := by
    simp only [onesAt, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton,
      forall_eq, h1, h2, exists_true_left, Function.comp_apply, he0]
  trans ∑ y : Fin w₂ → Bool, if AgreeOff e y (inputState w₂ u) then
      (if y ∘ e ∈ onesAt w₁ [0] then ‖(Circuit.eval (Circuit.ofCodes w₁ gs₁)
        (ket (inputState w₁ u))).ofLp (y ∘ e)‖ ^ 2 else 0) else 0
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [embedState_apply, hacc y]
    split_ifs <;> simp
  · exact sum_agreeOff_comp e (inputState w₂ u) fun z =>
      if z ∈ onesAt w₁ [0] then ‖(Circuit.eval (Circuit.ofCodes w₁ gs₁)
        (ket (inputState w₁ u))).ofLp z‖ ^ 2 else 0

/-- **Active-qubit width compaction for `GateCode` circuits:** any well-formed `GateCode` circuit
`gs` on arbitrary width `width ≥ 1` can be relabelled off qubits `0, …, max N 1 - 1` into a compact
register of width `max N 1 ≤ width' ≤ max N 1 + 3 * gs.length` with identical gate count and
identical acceptance probability `onesProb width' gs' [0] u` on every input `u` of length `≤ N`. -/
theorem compactGateCodes_exists {N width : ℕ} (hw : 1 ≤ width) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed width) :
    ∃ (width' : ℕ) (gs' : List GateCode),
      max N 1 ≤ width' ∧
      width' ≤ max N 1 + 3 * gs.length ∧
      gs'.length = gs.length ∧
      (∀ g ∈ gs', g.WellFormed width') ∧
      ∀ u : List Bool, u.length ≤ N → onesProb width' gs' [0] u = onesProb width gs [0] u := by
  set M := max N 1
  by_cases hlt : width < M
  · refine ⟨M, gs, le_rfl, Nat.le_add_right _ _, rfl, fun g hg => (hgs g hg).mono hlt.le,
      fun u _ => ?_⟩
    have hmap : Circuit.ofCodes M gs =
        Circuit.mapWires (Fin.castLEEmb hlt.le) (Circuit.ofCodes width gs) := by
      simp only [Circuit.ofCodes, Circuit.mapWires, List.map_filterMap]
      refine List.filterMap_congr rfl fun g hg => ?_
      have hrel := GateCode.toPlacedGate?_relabel (Fin.castLEEmb hlt.le) id (fun _ => rfl)
        (hgs g hg)
      have hid : g.relabel id = g := by obtain ⟨_, _, _⟩ := g; simp [GateCode.relabel]
      rwa [hid] at hrel
    exact onesProb_eq_of_mapWires hw (by omega) (Fin.castLEEmb hlt.le) rfl hmap rfl
  let extras : List ℕ := ((gs.flatMap GateCode.qubits).filter fun q => decide (M ≤ q)).dedup
  have hex_ge : ∀ q ∈ extras, M ≤ q := fun q hq =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp hq)).2
  have hex_lt : ∀ q ∈ extras, q < width := fun q hq => by
    obtain ⟨g, hg, hqg⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_dedup.mp hq)).1
    exact (hgs g hg).lt_of_mem_qubits hqg
  have hex_len : extras.length ≤ 3 * gs.length :=
    ((List.Sublist.length_le (List.dedup_sublist _)).trans (List.length_filter_le _ _)).trans <| by
      rw [List.length_flatMap]
      calc (gs.map fun g => g.qubits.length).sum
          ≤ (gs.map fun _ => 3).sum := List.sum_le_sum fun g hg => (hgs g hg).length_qubits_le
        _ = 3 * gs.length := by simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  set width' := M + extras.length
  let e : Fin width' ↪ Fin width :=
    ⟨fun i => if h : i.val < M then ⟨i.val, by omega⟩
      else ⟨extras[i.val - M]'(by omega), hex_lt _ (List.getElem_mem _)⟩, fun a b hab => by
      have hv := congrArg Fin.val hab
      dsimp only at hv
      have hcontra {x y : Fin width'} (hx : x.val < M) (hy : ¬y.val < M)
          (h : x.val = extras[y.val - M]'(by omega)) : False := by
        have := hex_ge _ (List.getElem_mem (show y.val - M < extras.length by omega))
        omega
      split_ifs at hv with ha hb hb
      · exact Fin.ext hv
      · exact absurd hv (hcontra ha hb)
      · exact absurd hv.symm (hcontra hb ha)
      · have := (List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp hv
        exact Fin.ext (by omega)⟩
  have he_val (i : Fin width') :
      (e i).val = if h : i.val < M then i.val else extras[i.val - M]'(by omega) := by
    change (if h : i.val < M then (⟨i.val, by omega⟩ : Fin width) else _).val = _
    split_ifs <;> rfl
  let f : ℕ → ℕ := fun q => if q < M then q else M + extras.idxOf q
  let ρ : ℕ → ℕ := fun i => if h : i < width' then (e ⟨i, h⟩ : ℕ) else 0
  let gs' : List GateCode := gs.map (GateCode.relabel f)
  have hf_ok : ∀ g ∈ gs, ∀ q ∈ g.qubits, ∃ hlt' : f q < width', (e ⟨f q, hlt'⟩ : ℕ) = q := by
    intro g hg q hq
    by_cases hqM : q < M
    · have hf : f q = q := ite_eq_left hqM
      exact ⟨by omega, by rw [he_val, dite_eq_left (by simp only [hf]; exact hqM)]; exact hf⟩
    · have hidx : extras.idxOf q < extras.length := List.idxOf_lt_length_iff.mpr <|
        List.mem_dedup.mpr (List.mem_filter.mpr
          ⟨List.mem_flatMap.mpr ⟨g, hg, hq⟩, decide_eq_true (by omega)⟩)
      have hf : f q = M + extras.idxOf q := ite_eq_right hqM
      refine ⟨by omega, ?_⟩
      rw [he_val, dite_eq_right (by simp only [hf]; omega)]
      simp only [hf, Nat.add_sub_cancel_left]
      exact List.getElem_idxOf hidx
  have hwf' : ∀ g ∈ gs', g.WellFormed width' := fun g' hg' => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    exact (hgs g hg).relabel (fun q hq => (hf_ok g hg q hq).1) fun q₁ h1 q₂ h2 heq => by
      rw [← (hf_ok g hg _ h1).2, ← (hf_ok g hg _ h2).2]
      exact congrArg (fun x : Fin width' => (e x : ℕ)) (Fin.ext heq)
  have hmap : Circuit.ofCodes width gs = Circuit.mapWires e (Circuit.ofCodes width' gs') := by
    simp only [Circuit.ofCodes, Circuit.mapWires, gs', List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr rfl fun g hg => ?_
    have hq : ∀ q ∈ g.qubits, ρ (f q) = q := fun q hq => by
      simp [ρ, (hf_ok g hg q hq).1, (hf_ok g hg q hq).2]
    have hinv : (g.relabel f).relabel ρ = g := by
      obtain ⟨_, t, cs⟩ := g
      simp only [GateCode.relabel, List.map_map, Prod.mk.injEq, true_and]
      exact ⟨hq t List.mem_cons_self,
        (List.map_congr_left fun c hc => hq c (List.mem_cons_of_mem _ hc)).trans (List.map_id _)⟩
    have hrel := GateCode.toPlacedGate?_relabel e ρ (fun i => by simp [ρ])
      (hwf' _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
    rwa [hinv] at hrel
  refine ⟨width', gs', by omega, by omega, List.length_map .., hwf', fun u hu => ?_⟩
  have he0 : e ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by rw [he_val, dite_eq_left (by simp only [M]; omega)])
  have hinp : inputState width u ∘ e = inputState width' u := funext fun i => by
    simp only [Function.comp_apply, inputState]
    by_cases hi : i.val < M
    · rw [he_val, dite_eq_left hi]
    · have hge := hex_ge _ (List.getElem_mem (show i.val - M < extras.length by omega))
      rw [he_val, dite_eq_right hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  exact (onesProb_eq_of_mapWires (by omega) hw e he0 hmap hinp).symm

end Cslib.Quantum
