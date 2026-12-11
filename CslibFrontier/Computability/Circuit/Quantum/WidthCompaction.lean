/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.Input
import Mathlib.Tactic.FinCases

/-!
# Active-qubit width compaction for quantum circuits

This module proves active-qubit register-width compaction theorems for arbitrary arity-`≤ 3`
gate-code families (`Cslib.Quantum.compactCircuitCodes_exists`) and for the library's native
`{H, NOT, CNOT, Toffoli}` gate codes (`Cslib.Quantum.compactGateCodes_exists`): any well-formed
circuit of `S` gates on arbitrary register width `width ≥ max N 1` can be relabelled off qubits
`0, …, max N 1 - 1` into width `width' ≤ max N 1 + 3 * S` while preserving gate count,
well-formedness, and acceptance probabilities on all `N`-bit inputs.

## Main results

* `Cslib.Quantum.compactCircuitCodes_exists`: generic active-qubit width compaction
  from arbitrary register width `width ≥ max N 1` to `width' ≤ max N 1 + 3 * gs.length`.
* `Cslib.Quantum.compactGateCodes_exists`: specialization to native `GateCode`
  circuits preserving gate count, well-formedness, and `onesProb _ _ [0] u` on all `N`-bit inputs.
-/

public section

namespace Cslib.Quantum

open scoped Finset

/-- **Generic active-qubit width compaction:** for any gate-code type `G` whose well-formed gates
have at most `3` wires, any well-formed circuit `gs : List G` on arbitrary width
`width ≥ max N 1` can be relabelled off qubits `0, …, max N 1 - 1` into width
`width' ≤ max N 1 + 3 * gs.length` with identical gate count and identical acceptance probability
on every `N`-bit input `u`. -/
theorem compactCircuitCodes_exists {G : Type*} {N width : ℕ} (hN : max N 1 ≤ width)
    (wires : G → List ℕ) (relabel : (ℕ → ℕ) → G → G) (wf : ℕ → G → Prop)
    (toPlaced : (m : ℕ) → G → Option (PlacedGate m))
    (hwires_len : ∀ {w g}, wf w g → (wires g).length ≤ 3)
    (hwires_lt : ∀ {w g}, wf w g → ∀ q ∈ wires g, q < w)
    (hrelabel : ∀ {w' w : ℕ} (e : Fin w' ↪ Fin w) (f : ℕ → ℕ) {g : G}, wf w g →
      (hf_lt : ∀ q ∈ wires g, f q < w') →
      (∀ q (hq : q ∈ wires g), (e ⟨f q, hf_lt q hq⟩ : ℕ) = q) →
      wf w' (relabel f g) ∧
        toPlaced w g = (toPlaced w' (relabel f g)).map (PlacedGate.mapWires e))
    {gs : List G} (hgs : ∀ g ∈ gs, wf width g) :
    ∃ (width' : ℕ) (gs' : List G),
      max N 1 ≤ width' ∧
      width' ≤ max N 1 + 3 * gs.length ∧
      gs'.length = gs.length ∧
      (∀ g ∈ gs', wf width' g) ∧
      ∀ u : List Bool, u.length = N →
        measureProb (Cslib.Quantum.Circuit.run (gs'.filterMap (toPlaced width'))
          (inputState width' u)) (onesAt width' [0]) =
        measureProb (Cslib.Quantum.Circuit.run (gs.filterMap (toPlaced width))
          (inputState width u)) (onesAt width [0]) := by
  let M := max N 1
  let allWires : List ℕ := gs.flatMap wires
  let extras : List ℕ := (allWires.filter fun q => decide (M ≤ q)).dedup
  have hex_nodup : extras.Nodup := List.nodup_dedup _
  have hex_ge : ∀ q ∈ extras, M ≤ q := by
    intro q hq
    rw [List.mem_dedup, List.mem_filter, decide_eq_true_eq] at hq
    exact hq.2
  have hex_lt : ∀ q ∈ extras, q < width := by
    intro q hq
    rw [List.mem_dedup, List.mem_filter] at hq
    obtain ⟨g, hg, hqg⟩ := List.mem_flatMap.mp hq.1
    exact hwires_lt (hgs g hg) q hqg
  have hex_len : extras.length ≤ 3 * gs.length := by
    have h1 : extras.length ≤ allWires.length :=
      (List.Sublist.length_le (List.dedup_sublist _)).trans (List.length_filter_le _ _)
    have hflat : ∀ l : List G, (∀ g ∈ l, (wires g).length ≤ 3) →
        (l.flatMap wires).length ≤ 3 * l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons g rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have hg := hl g List.mem_cons_self
        have hrest := ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
        omega
    exact h1.trans (hflat gs fun g hg => hwires_len (hgs g hg))
  let width' := M + extras.length
  let e : Fin width' ↪ Fin width :=
    ⟨fun i =>
      if h : i.val < M then ⟨i.val, by omega⟩
      else ⟨extras[i.val - M]'(by omega), hex_lt _ (List.getElem_mem _)⟩, by
      intro a b hab
      have hv := congrArg Fin.val hab
      dsimp only at hv
      by_cases ha : a.val < M <;> by_cases hb : b.val < M
      · rw [dite_eq_left ha, dite_eq_left hb] at hv
        exact Fin.ext hv
      · rw [dite_eq_left ha, dite_eq_right hb] at hv
        have hge := hex_ge _ (List.getElem_mem (show b.val - M < extras.length by omega))
        change a.val = extras[b.val - M]'(by omega) at hv
        omega
      · rw [dite_eq_right ha, dite_eq_left hb] at hv
        have hge := hex_ge _ (List.getElem_mem (show a.val - M < extras.length by omega))
        change extras[a.val - M]'(by omega) = b.val at hv
        omega
      · rw [dite_eq_right ha, dite_eq_right hb] at hv
        change extras[a.val - M]'(by omega) = extras[b.val - M]'(by omega) at hv
        have hidx := (List.Nodup.getElem_inj_iff hex_nodup).mp hv
        exact Fin.ext (by omega)⟩
  have he_lt (i : Fin width') (hi : i.val < M) : (e i).val = i.val := by
    change (if h : i.val < M then (⟨i.val, by omega⟩ : Fin width) else _).val = i.val
    rw [dite_eq_left hi]
  have he_ge (i : Fin width') (hi : ¬i.val < M) :
      (e i).val = extras[i.val - M]'(by omega) := by
    change (if h : i.val < M then (⟨i.val, by omega⟩ : Fin width) else _).val = _
    rw [dite_eq_right hi]
  let f : ℕ → ℕ := fun q => if q < M then q else M + extras.idxOf q
  let gs' : List G := gs.map (relabel f)
  have hf_ok : ∀ g ∈ gs, ∀ q ∈ wires g, ∃ hlt : f q < width', (e ⟨f q, hlt⟩ : ℕ) = q := by
    intro g hg q hq
    by_cases hqM : q < M
    · have hfq : f q = q := ite_eq_left hqM
      have hlt : f q < width' := by dsimp only [width']; omega
      refine ⟨hlt, ?_⟩
      have hv : (⟨f q, hlt⟩ : Fin width').val = f q := rfl
      rw [he_lt ⟨f q, hlt⟩ (by omega), hv, hfq]
    · have hmem : q ∈ extras := by
        rw [List.mem_dedup, List.mem_filter]
        exact ⟨List.mem_flatMap.mpr ⟨g, hg, hq⟩, by simp only [decide_eq_true_eq]; omega⟩
      have hidx : extras.idxOf q < extras.length := List.idxOf_lt_length_iff.mpr hmem
      have hfq : f q = M + extras.idxOf q := ite_eq_right hqM
      have hlt : f q < width' := by dsimp only [width']; omega
      refine ⟨hlt, ?_⟩
      rw [he_ge ⟨f q, hlt⟩ (by dsimp only; omega)]
      simp only [hfq, Nat.add_sub_cancel_left]
      exact List.getElem_idxOf hidx
  have hwf' : ∀ g ∈ gs', wf width' g := by
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    exact (hrelabel e f (hgs g hg)
      (fun q hq => (hf_ok g hg q hq).1) (fun q hq => (hf_ok g hg q hq).2)).1
  have hmap : gs.filterMap (toPlaced width) =
      Cslib.Quantum.Circuit.mapWires e (gs'.filterMap (toPlaced width')) := by
    simp only [Cslib.Quantum.Circuit.mapWires, gs', List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr rfl fun g hg =>
      (hrelabel e f (hgs g hg)
        (fun q hq => (hf_ok g hg q hq).1) (fun q hq => (hf_ok g hg q hq).2)).2
  refine ⟨width', gs', by dsimp only [width']; omega, by dsimp only [width']; omega,
    List.length_map .., hwf', fun u hu => ?_⟩
  have hM0 : 0 < M := by dsimp only [M]; omega
  have he0 : e ⟨0, by dsimp only [width']; omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (he_lt ⟨0, by dsimp only [width']; omega⟩ hM0)
  have hinp : inputState width u = glue e (inputState width' u) (fun _ => false) := by
    funext j
    by_cases hj : j.val < M
    · have hjw' : j.val < width' := by dsimp only [width']; omega
      have hej : e ⟨j.val, hjw'⟩ = j := Fin.ext (he_lt ⟨j.val, hjw'⟩ hj)
      rw [← hej, glue_apply_emb]
      simp only [inputState, hej]
    · have hget : u.getD j.val false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by dsimp only [M] at hj; omega)]
        rfl
      rw [inputState, hget]
      by_cases hex : ∃ i : Fin width', e i = j
      · obtain ⟨i, rfl⟩ := hex
        rw [glue_apply_emb, inputState]
        have hiM : ¬(i.val < M) := fun hlt => by
          have := he_lt i hlt
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by dsimp only [M] at hiM; omega)]
        rfl
      · rw [glue_of_not e _ _ (forall_not_of_not_exists hex)]
  rw [Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.run, hmap, hinp,
    ← embedState_ket, Cslib.Quantum.Circuit.eval_mapWires_embedState, measureProb, measureProb]
  simp only [embedState_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  let glueEmb : (Fin width' → Bool) ↪ (Fin width → Bool) :=
    ⟨fun z => glue e z (fun _ => false), fun z₁ z₂ h => by
      have := congrArg (· ∘ e) h
      simpa only [glue_comp] using this⟩
  have hglueEmb (z : Fin width' → Bool) : glueEmb z = glue e z (fun _ => false) := rfl
  have hflt : (Finset.univ.filter fun y : Fin width → Bool =>
      y ∈ onesAt width [0] ∧ AgreeOff e y (fun _ => false)) =
      (onesAt width' [0]).map glueEmb := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hy1, hyoff⟩
      refine ⟨y ∘ e, ?_, glue_comp_of_agreeOff hyoff⟩
      simp only [onesAt, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton,
        forall_eq] at hy1 ⊢
      obtain ⟨_, h0⟩ := hy1
      refine ⟨by dsimp only [width']; omega, ?_⟩
      change y (e ⟨0, _⟩) = true
      rw [he0]
      exact h0
    · rintro ⟨z, hz, rfl⟩
      rw [hglueEmb]
      refine ⟨?_, agreeOff_glue e z (fun _ => false)⟩
      simp only [onesAt, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton,
        forall_eq] at hz ⊢
      obtain ⟨_, hz0⟩ := hz
      refine ⟨by omega, ?_⟩
      rw [← he0, glue_apply_emb]
      exact hz0
  have hsum_eq :
      (∑ x ∈ onesAt width [0],
          if AgreeOff e x (fun _ => false) then
            ‖(Cslib.Quantum.Circuit.eval (gs'.filterMap (toPlaced width'))
                (ket (inputState width' u))).ofLp (x ∘ e)‖ ^ 2
          else 0) =
      ∑ x ∈ (Finset.univ.filter fun y : Fin width → Bool =>
          y ∈ onesAt width [0] ∧ AgreeOff e y (fun _ => false)),
        ‖(Cslib.Quantum.Circuit.eval (gs'.filterMap (toPlaced width'))
            (ket (inputState width' u))).ofLp (x ∘ e)‖ ^ 2 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  symm
  rw [hsum_eq, hflt, Finset.sum_map]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hglueEmb, glue_comp]

private def gateWires (g : GateCode) : List ℕ :=
  g.2.1 :: g.2.2

private def relabelGate (f : ℕ → ℕ) (g : GateCode) : GateCode :=
  (g.1, f g.2.1, g.2.2.map f)

private lemma toPlacedGate?_relabel {w' w : ℕ} (e : Fin w' ↪ Fin w) (f : ℕ → ℕ)
    {g : GateCode} (hg : g.WellFormed w)
    (hf_lt : ∀ q ∈ gateWires g, f q < w')
    (hf_inv : ∀ q (hq : q ∈ gateWires g), (e ⟨f q, hf_lt q hq⟩ : ℕ) = q) :
    (relabelGate f g).WellFormed w' ∧
      GateCode.toPlacedGate? w g =
        (GateCode.toPlacedGate? w' (relabelGate f g)).map (PlacedGate.mapWires e) := by
  have hf_inj : ∀ {q₁ q₂ : ℕ}, q₁ ∈ gateWires g → q₂ ∈ gateWires g → f q₁ = f q₂ → q₁ = q₂ := by
    intro q₁ q₂ h1 h2 heq
    have hfin : (⟨f q₁, hf_lt q₁ h1⟩ : Fin w') = ⟨f q₂, hf_lt q₂ h2⟩ := Fin.ext heq
    rw [← hf_inv q₁ h1, ← hf_inv q₂ h2, hfin]
  have key {k : ℕ} (U : Gate k) (A : Fin k ↪ Fin w') (A' : Fin k ↪ Fin w)
      (hA : ∀ i, (A' i : ℕ) = (e (A i) : ℕ)) :
      (⟨k, U, A'⟩ : PlacedGate w) = PlacedGate.mapWires e ⟨k, U, A⟩ := by
    simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun i => Fin.ext (hA i)
  match g, hg with
  | (true, t, []), hg =>
    have ht : t < w := hg.1
    have hft : f t < w' := hf_lt t (List.mem_cons_self ..)
    refine ⟨⟨hft, rfl⟩, ?_⟩
    simp only [relabelGate, List.map_nil, GateCode.toPlacedGate?, ht, hft, ↓reduceDIte,
      Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i => by fin_cases i; exact (hf_inv t (List.mem_cons_self ..)).symm
  | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < w := hg.2.2 t (List.mem_cons_self ..)
    have hft : f t < w' := hf_lt t (List.mem_cons_self ..)
    refine ⟨⟨by simp, by simp, by simp [hft]⟩, ?_⟩
    simp only [relabelGate, List.map_nil, GateCode.toPlacedGate?, ht, hft, ↓reduceDIte,
      Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i => by fin_cases i; exact (hf_inv t (List.mem_cons_self ..)).symm
  | (false, t, [c]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < w := hlt t (by simp)
    have hc : c < w := hlt c (by simp)
    have hct : c ≠ t := by simp at hnd; omega
    have hft : f t < w' := hf_lt t (by simp [gateWires])
    have hfc : f c < w' := hf_lt c (by simp [gateWires])
    have hfct : f c ≠ f t := fun heq =>
      hct (hf_inj (by simp [gateWires]) (by simp [gateWires]) heq)
    refine ⟨⟨by simp, by simp [Ne.symm hfct], by simp [hft, hfc]⟩, ?_⟩
    simp only [relabelGate, List.map_cons, List.map_nil, GateCode.toPlacedGate?,
      dite_eq_left (show c < w ∧ t < w ∧ c ≠ t from ⟨hc, ht, hct⟩),
      dite_eq_left (show f c < w' ∧ f t < w' ∧ f c ≠ f t from ⟨hfc, hft, hfct⟩),
      Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i => by
      fin_cases i
      · exact (hf_inv c (by simp [gateWires])).symm
      · exact (hf_inv t (by simp [gateWires])).symm
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < w := hlt t (by simp)
    have hc₁ : c₁ < w := hlt c₁ (by simp)
    have hc₂ : c₂ < w := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true] at hnd
    have hft : f t < w' := hf_lt t (by simp [gateWires])
    have hfc₁ : f c₁ < w' := hf_lt c₁ (by simp [gateWires])
    have hfc₂ : f c₂ < w' := hf_lt c₂ (by simp [gateWires])
    have h12 : f c₁ ≠ f c₂ := fun heq =>
      hnd.2 (hf_inj (by simp [gateWires]) (by simp [gateWires]) heq)
    have h1t : f c₁ ≠ f t := fun heq =>
      hnd.1 (Or.inl (hf_inj (by simp [gateWires]) (by simp [gateWires]) heq).symm)
    have h2t : f c₂ ≠ f t := fun heq =>
      hnd.1 (Or.inr (hf_inj (by simp [gateWires]) (by simp [gateWires]) heq).symm)
    refine ⟨⟨by simp, by simp [Ne.symm h1t, Ne.symm h2t, h12], by simp [hft, hfc₁, hfc₂]⟩, ?_⟩
    simp only [relabelGate, List.map_cons, List.map_nil, GateCode.toPlacedGate?,
      dite_eq_left (show c₁ < w ∧ c₂ < w ∧ t < w ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t by omega),
      dite_eq_left (show f c₁ < w' ∧ f c₂ < w' ∧ f t < w' ∧ f c₁ ≠ f c₂ ∧ f c₁ ≠ f t ∧ f c₂ ≠ f t
        from ⟨hfc₁, hfc₂, hft, h12, h1t, h2t⟩),
      Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i => by
      fin_cases i
      · exact (hf_inv c₁ (by simp [gateWires])).symm
      · exact (hf_inv c₂ (by simp [gateWires])).symm
      · exact (hf_inv t (by simp [gateWires])).symm
  | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)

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
      ∀ u : List Bool, u.length = N → onesProb width' gs' [0] u = onesProb width gs [0] u :=
  compactCircuitCodes_exists hN gateWires relabelGate (fun w g => g.WellFormed w)
    GateCode.toPlacedGate?
    (fun {w g} hwf => by
      obtain ⟨_ | _, t, cs⟩ := g
      · have := hwf.1; simp only [gateWires, List.length_cons]; omega
      · rw [hwf.2]; simp only [gateWires, List.length_cons, List.length_nil]; omega)
    (fun {w g} hwf q hqg => by
      obtain ⟨_ | _, t, cs⟩ := g
      · exact hwf.2.2 q hqg
      · rcases List.mem_cons.mp hqg with rfl | hcs
        · exact hwf.1
        · rw [hwf.2] at hcs; cases hcs)
    (fun {_ _} e f {_} h hf_lt hf_inv => toPlacedGate?_relabel e f h hf_lt hf_inv) hgs

end Cslib.Quantum
