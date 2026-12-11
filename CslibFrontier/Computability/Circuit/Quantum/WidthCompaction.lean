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
circuit of `S` gates on arbitrary register width `width ≥ max N 1` can be relabelled off qubits
`0, …, max N 1 - 1` into width `width' ≤ max N 1 + 3 * S` while preserving gate count,
well-formedness, and acceptance probabilities on all `N`-bit inputs.

## Main results

* `Cslib.Quantum.compactGateCodes_exists`: active-qubit width compaction for `GateCode` circuits
  from arbitrary register width `width ≥ max N 1` to `width' ≤ max N 1 + 3 * gs.length`.
-/

public section

namespace Cslib.Quantum

open scoped Finset

/-- **Active-qubit width compaction for `GateCode` circuits:** any well-formed `GateCode` circuit
`gs` on arbitrary width `width ≥ max N 1` can be relabelled off qubits `0, …, max N 1 - 1` into a
compact register of width `width' ≤ max N 1 + 3 * gs.length` with identical gate count and
identical acceptance probability `onesProb width' gs' [0] u` on every `N`-bit input `u`. -/
theorem compactGateCodes_exists {N width : ℕ} (hN : max N 1 ≤ width) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed width) :
    ∃ (width' : ℕ) (gs' : List GateCode),
      max N 1 ≤ width' ∧
      width' ≤ max N 1 + 3 * gs.length ∧
      gs'.length = gs.length ∧
      (∀ g ∈ gs', g.WellFormed width') ∧
      ∀ u : List Bool, u.length = N → onesProb width' gs' [0] u = onesProb width gs [0] u := by
  set M := max N 1
  let extras : List ℕ := ((gs.flatMap GateCode.wires).filter fun q => decide (M ≤ q)).dedup
  have hex_ge : ∀ q ∈ extras, M ≤ q := fun q hq =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp hq)).2
  have hex_lt : ∀ q ∈ extras, q < width := fun q hq => by
    obtain ⟨g, hg, hqg⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_dedup.mp hq)).1
    exact (hgs g hg).lt_of_mem_wires hqg
  have hex_len : extras.length ≤ 3 * gs.length :=
    ((List.Sublist.length_le (List.dedup_sublist _)).trans (List.length_filter_le _ _)).trans <| by
      rw [List.length_flatMap]
      calc (gs.map fun g => g.wires.length).sum
          ≤ (gs.map fun _ => 3).sum := List.sum_le_sum fun g hg => (hgs g hg).length_wires_le
        _ = 3 * gs.length := by simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  set width' := M + extras.length
  let e : Fin width' ↪ Fin width :=
    ⟨fun i => if h : i.val < M then ⟨i.val, by omega⟩
      else ⟨extras[i.val - M]'(by omega), hex_lt _ (List.getElem_mem _)⟩, fun a b hab => by
      have hv := congrArg Fin.val hab
      dsimp only at hv
      split_ifs at hv with ha hb hb
      · exact Fin.ext hv
      · have := hex_ge _ (List.getElem_mem (show b.val - M < extras.length by omega))
        exact absurd (show a.val = extras[b.val - M]'(by omega) from hv) (by omega)
      · have := hex_ge _ (List.getElem_mem (show a.val - M < extras.length by omega))
        exact absurd (show extras[a.val - M]'(by omega) = b.val from hv) (by omega)
      · have hidx := (List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp hv
        exact Fin.ext (by omega)⟩
  have he_val (i : Fin width') :
      (e i).val = if h : i.val < M then i.val else extras[i.val - M]'(by omega) := by
    change (if h : i.val < M then (⟨i.val, by omega⟩ : Fin width) else _).val = _
    split_ifs <;> rfl
  let f : ℕ → ℕ := fun q => if q < M then q else M + extras.idxOf q
  let ρ : ℕ → ℕ := fun i => if h : i < width' then (e ⟨i, h⟩ : ℕ) else 0
  let gs' : List GateCode := gs.map (GateCode.relabel f)
  have hf_ok : ∀ g ∈ gs, ∀ q ∈ g.wires, ∃ hlt : f q < width', (e ⟨f q, hlt⟩ : ℕ) = q := by
    intro g hg q hq
    by_cases hqM : q < M
    · have hf : f q = q := ite_eq_left hqM
      refine ⟨by omega, ?_⟩
      rw [he_val, dite_eq_left (by simp only [hf]; exact hqM)]
      exact hf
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
    have hq : ∀ q ∈ g.wires, ρ (f q) = q := fun q hq => by
      simp [ρ, (hf_ok g hg q hq).1, (hf_ok g hg q hq).2]
    have hinv : (g.relabel f).relabel ρ = g := by
      obtain ⟨b, t, cs⟩ := g
      simp only [GateCode.relabel, List.map_map, Prod.mk.injEq, true_and]
      exact ⟨hq t List.mem_cons_self,
        (List.map_congr_left fun c hc => hq c (List.mem_cons_of_mem _ hc)).trans (List.map_id _)⟩
    have hrel := GateCode.toPlacedGate?_relabel e ρ (fun i => by simp [ρ])
      (hwf' _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
    rwa [hinv] at hrel
  refine ⟨width', gs', by omega, by omega, List.length_map .., hwf', fun u hu => ?_⟩
  have he0 : e ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by rw [he_val, dite_eq_left (by simp only [M]; omega)])
  have hinp : inputState width u = glue e (inputState width' u) (fun _ => false) := by
    funext j
    by_cases hj : j.val < M
    · have hej : e ⟨j.val, by omega⟩ = j := Fin.ext (by rw [he_val, dite_eq_left hj])
      rw [← hej, glue_apply_emb]
      simp only [inputState, hej]
    · have hnone (k : ℕ) (hk : ¬k < M) : u.getD k false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [inputState, hnone j.val hj]
      by_cases hex : ∃ i : Fin width', e i = j
      · obtain ⟨i, rfl⟩ := hex
        rw [glue_apply_emb, inputState]
        refine (hnone i.val fun hlt => hj ?_).symm
        rw [he_val, dite_eq_left hlt]
        exact hlt
      · rw [glue_of_not e _ _ (forall_not_of_not_exists hex)]
  rw [onesProb, onesProb, Circuit.run, Circuit.run, hmap, hinp, ← embedState_ket,
    Circuit.eval_mapWires_embedState, measureProb, measureProb]
  simp only [embedState_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ← Finset.sum_filter]
  refine (Finset.sum_nbij' (· ∘ e) (fun z => glue e z (fun _ => false))
    (fun y hy => ?_) (fun z hz => ?_)
    (fun y hy => glue_comp_of_agreeOff (Finset.mem_filter.mp hy).2)
    (fun z _ => glue_comp e z (fun _ => false)) (fun _ _ => rfl)).symm
  · simp only [Finset.mem_filter, onesAt, Finset.mem_univ, true_and, List.mem_singleton,
      forall_eq] at hy ⊢
    refine ⟨by omega, ?_⟩
    change y (e ⟨0, by omega⟩) = true
    rw [he0]
    exact hy.1.2
  · simp only [Finset.mem_filter, onesAt, Finset.mem_univ, true_and, List.mem_singleton,
      forall_eq] at hz ⊢
    refine ⟨⟨by omega, ?_⟩, agreeOff_glue e z (fun _ => false)⟩
    rw [← he0, glue_apply_emb]
    exact hz.2

end Cslib.Quantum
