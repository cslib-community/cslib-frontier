/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.PSPACE
import CslibFrontier.Computability.Complexity.Classes.QIP.UniformOracle
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import Mathlib.Tactic.NormNum

/-!
# External-module witnesses for `QIP = PSPACE`

Concrete positive, negative, and boundary witnesses exercising the exported API of
`CslibFrontier.Computability.Complexity.Classes.QIP.PSPACE` (and the newly exposed entry lemmas of
`QIP.PerfectCompleteness` and `QIP.UniformOracle`) without `import all`:

* executable `decide` checks of oracle metadata and accepting-state indices across `0`-message
  (padded to `2` then `4` messages) and `4`-message (lifted to `6` messages, past `QIP(3)`) uniform
  verifiers;
* positive and negative exact matrix-entry checks for early, middle (flag-XOR and `v`/`w` swap), and
  final (`±1 / √2` Hadamard rotation) steps of `toPerfectCompletenessHalf`, plus `0`-message
  identity padding and `PhaseGateCode.matrix_apply_eq_entryNum`;
* positive class-membership witnesses (`TQBF ∈ QIP encQBF`, a direct `4`-message uniform verifier
  for first-bit acceptance lifted to `PSPACE`, and a strict promise problem with an off-promise
  instance);
* negative class-membership witness: a language outside `QIP encBits` (and its promise problem
  outside `PromiseQIP encBits`) via `QIP_subset_PSPACE` and countability of decidable sets.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.PSPACE

open Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM

/-- Uniform verifier with `r` empty exchange turns, an empty final turn, `n + 1` private qubits, and
`w` message qubits; it accepts iff input bit `0` is `true`, regardless of the prover's strategy. -/
private def idleVerifier (r w : ℕ) : UniformInteractiveVerifier where
  privateWidth n := n + 1
  messageWidth _ := w
  exchangeTurns _ := List.replicate r []
  finalTurn _ := []
  computableInPolyTime_privateWidth :=
    ComputableInPolyTime.unary_add' (.of_eq fun _ => rfl) (.const 1)
  computableInPolyTime_messageWidth := .const w
  computableInPolyTime_exchangeTurns := .const (List.replicate r [])
  computableInPolyTime_finalTurn := .const []
  le_privateWidth n := Nat.le_succ n
  privateWidth_pos n := Nat.succ_pos n
  wellFormed _ gs hgs g hg := by
    rcases List.mem_append.mp hgs with hmem | hmem
    · simp [List.eq_of_mem_replicate hmem] at hg
    · simp [List.mem_singleton.mp hmem] at hg

private theorem idleVerifier_toPadded_step_apply (r w : ℕ) (x : List Bool)
    (t : Fin (2 * (idleVerifier r w).paddedRounds x.length / 2 + 1))
    (u c : Fin (2 ^ (idleVerifier r w).privateWidth x.length) ×
      Fin (2 ^ (idleVerifier r w).messageWidth x.length)) :
    (((idleVerifier r w).toPaddedVerifierFin x).step t : Matrix _ _ ℂ) u c =
      if u = c then 1 else 0 := by
  have hget : ((idleVerifier r w).exchangeTurns x.length ++
      [(idleVerifier r w).finalTurn x.length]).getD t.val [] = [] := by
    rw [List.getD_eq_getElem?_getD]
    cases h : ((idleVerifier r w).exchangeTurns x.length ++
        [(idleVerifier r w).finalTurn x.length])[t.val]? with
    | none => rfl
    | some gs =>
      have hmem := List.mem_of_getElem? h
      rcases List.mem_append.mp hmem with hm | hm
      · exact List.eq_of_mem_replicate hm
      · exact List.mem_singleton.mp hm
  rw [UniformInteractiveVerifier.toPaddedVerifierFin_step_apply, hget]
  simp only [Circuit.ofPhaseCodes, List.filterMap_nil, Circuit.matrix_nil, OneMemClass.coe_one,
    Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    have h1 : (Cslib.BitString.equivFin _).symm u.1 = (Cslib.BitString.equivFin _).symm c.1 :=
      funext fun i => by simpa [Fin.append_left] using congrFun h (Fin.castAdd _ i)
    have h2 : (Cslib.BitString.equivFin _).symm u.2 = (Cslib.BitString.equivFin _).symm c.2 :=
      funext fun j => by simpa [Fin.append_right] using congrFun h (Fin.natAdd _ j)
    exact Prod.ext (Equiv.injective _ h1) (Equiv.injective _ h2)
  · rintro rfl
    rfl

private theorem idleVerifier_acceptProb (r w : ℕ) (x : List Bool) {p : ℕ}
    (strategy : (idleVerifier r w).Strategy x.length p) :
    (idleVerifier r w).acceptProb x strategy = if x.getD 0 false then 1 else 0 := by
  let N := x.length + 1 + w + p
  let e : Fin (w + p) ↪ Fin N := (idleVerifier r w).proverWires x.length p
  have hpres (U : Gate (w + p)) (φ : Qubits N) :
      measureProb (unitaryEquiv (place e U) φ) (accepting N) = measureProb φ (accepting N) := by
    refine measureProb_unitaryEquiv_place_of_agreeOff e U φ fun y z hyz => ?_
    have h0 : 0 < N := by omega
    rw [mem_accepting h0, mem_accepting h0]
    have hne : ∀ i : Fin (w + p), e i ≠ ⟨0, h0⟩ := fun i hi => by
      have hv := congrArg Fin.val hi
      simp only [e, UniformInteractiveVerifier.proverWires, idleVerifier,
        blockEmb_apply_val] at hv
      omega
    rw [hyz ⟨0, h0⟩ hne]
  have hlist : ∀ (C : Circuit N), (∀ g ∈ C, ∃ U : Gate (w + p), g = ⟨w + p, U, e⟩) →
      ∀ φ : Qubits N, measureProb (Circuit.eval C φ) (accepting N) =
        measureProb φ (accepting N) := by
    intro C hC
    induction C with
    | nil =>
      intro φ
      rw [Circuit.eval_nil]
    | cons g C ih =>
      intro φ
      obtain ⟨U, rfl⟩ := hC g List.mem_cons_self
      rw [Circuit.eval_cons, ih (fun g' hg' => hC g' (List.mem_cons_of_mem _ hg'))]
      exact hpres U φ
  have hmem : ∀ g ∈ (idleVerifier r w).interaction x.length strategy,
      ∃ U : Gate (w + p), g = ⟨w + p, U, e⟩ := by
    intro g hg
    unfold UniformInteractiveVerifier.interaction at hg
    rcases List.mem_append.mp hg with hfl | hfin
    · obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hfl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      have hi : ((idleVerifier r w).exchangeTurns x.length)[i] = [] :=
        List.eq_of_mem_replicate (List.getElem_mem i.isLt)
      rw [hi] at hgl
      simp only [Circuit.ofPhaseCodes, List.filterMap_nil, Circuit.mapWires, List.map_nil,
        List.nil_append, List.mem_singleton] at hgl
      exact ⟨strategy i, hgl⟩
    · simp only [idleVerifier, Circuit.ofPhaseCodes, List.filterMap_nil, Circuit.mapWires,
        List.map_nil] at hfin
      exact absurd hfin List.not_mem_nil
  refine (hlist ((idleVerifier r w).interaction x.length strategy) hmem
    (ket (inputState N x))).trans ?_
  rw [measureProb_ket]
  simp only [mem_accepting (show 0 < N by omega), inputState]

/-- Executable metadata and accepting-predicate checks for `0`-message (padded) and `4`-message
(unpadded, above `QIP(3)`) verifiers under `toMultiRoundOracle` and `toPerfectCompletenessHalf`. -/
example :
    let O0 := (idleVerifier 0 0).toMultiRoundOracle encBits
    let P0 := O0.toPerfectCompletenessHalf
    let O2 := (idleVerifier 2 1).toMultiRoundOracle encBits
    let P2 := O2.toPerfectCompletenessHalf
    O0.messages [] = 2 ∧ P0.messages [] = 4 ∧
    P0.dimV [] = 8 ∧ P0.dimM [] = 4 ∧
    P0.v0 [true] = 4 ∧ P0.m0 [true] = 2 ∧
    O2.messages [true] = 4 ∧ P2.messages [true] = 6 ∧
    P2.dimV [true] = 16 ∧ P2.dimM [true] = 16 ∧
    P2.acc [true] 0 = true ∧ P2.acc [true] 4 = true ∧
    P2.acc [true] 1 = false ∧ P2.acc [true] 2 = false ∧ P2.acc [true] 3 = false := by
  decide

/-- Positive and negative exact oracle-entry checks on the `0`-message padded identity step
(`t = 1`) and on the `6`-message `toPerfectCompletenessHalf` oracle across early (`t = 0`), middle
(`t = 2`, flag-XOR and `v`/`w` swap), and final (`t = 3`, `±1 / √2` Hadamard rotation) steps. -/
example :
    let O0 := (idleVerifier 0 0).toMultiRoundOracle encBits
    let P2 := ((idleVerifier 2 1).toMultiRoundOracle encBits).toPerfectCompletenessHalf
    (O0.step [] ⟨1, 0, 0, 0, 0⟩).toComplex = 1 ∧
    (O0.step [] ⟨1, 1, 0, 0, 0⟩).toComplex = 0 ∧
    (P2.step [true] ⟨0, 4, 9, 4, 9⟩).toComplex = 1 ∧
    (P2.step [true] ⟨0, 5, 9, 4, 9⟩).toComplex = 0 ∧
    (P2.step [true] ⟨2, 1, 11, 4, 9⟩).toComplex = 1 ∧
    (P2.step [true] ⟨2, 0, 11, 4, 9⟩).toComplex = 0 ∧
    (P2.step [true] ⟨3, 1, 8, 1, 9⟩).toComplex = -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) ∧
    (P2.step [true] ⟨3, 0, 8, 1, 9⟩).toComplex = 1 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
    (P2.step [true] ⟨3, 2, 8, 1, 9⟩).toComplex = 0 := by
  have h0 := (idleVerifier 0 0).toMultiRoundOracle_represents encBits []
  have h2base := (idleVerifier 2 1).toMultiRoundOracle_represents encBits [true]
  have h2 := ((idleVerifier 2 1).toMultiRoundOracle encBits).toPerfectCompletenessHalf_represents
    h2base
  let V2 : QIPVerifier 4 (Fin 4) (Fin 2) := (idleVerifier 2 1).toPaddedVerifierFin [true]
  have hV2_step (t : Fin (4 / 2 + 1)) (u c : Fin 4 × Fin 2) :
      (V2.step t : Matrix _ _ ℂ) u c = if u = c then 1 else 0 :=
    idleVerifier_toPadded_step_apply 2 1 [true] t u c
  have hacc1 : (1 : Fin 4) ∈ V2.acc := by
    have ha := h2base.acc_eq ⟨1, by decide⟩
    have ht : ((idleVerifier 2 1).toMultiRoundOracle encBits).acc [true] 1 = true := by decide
    dsimp only at ha
    rw [ht] at ha
    exact @of_decide_eq_true _ _ ha.symm
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hsqrt : ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [one_div, Real.sqrt_inv, Complex.ofReal_inv, one_div]
  have hle (t : Fin ((4 + 2) / 2 + 1)) (ht : t.val ≤ 4 / 2)
      (rV : Fin (4 * 4)) (rM : Fin (2 * (4 * 2)))
      (cV : Fin (4 * 4)) (cM : Fin (2 * (4 * 2))) :=
    (h2.step_eq t (rV, rM) (cV, cM)).trans <| by
      change ((toPerfectCompletenessHalfFin V2).step t : Matrix _ _ ℂ) (rV, rM) (cV, cM) = _
      simp only [toPerfectCompletenessHalfFin, QIPVerifier.reindex, reindexUnitary_coe,
        Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
        perfectCompletenessVEquiv_symm_apply, perfectCompletenessMEquiv_symm_apply]
      exact toPerfectCompleteness_step_le_apply V2 (1 / 2) _ _ t ht _ _ _ _ _ _ _ _ _ _ _ _
  have hlast (rV : Fin (4 * 4)) (rM : Fin (2 * (4 * 2)))
      (cV : Fin (4 * 4)) (cM : Fin (2 * (4 * 2))) :=
    (h2.step_eq ⟨3, by decide⟩ (rV, rM) (cV, cM)).trans <| by
      change ((toPerfectCompletenessHalfFin V2).step ⟨3, by decide⟩ : Matrix _ _ ℂ)
        (rV, rM) (cV, cM) = _
      simp only [toPerfectCompletenessHalfFin, QIPVerifier.reindex, reindexUnitary_coe,
        Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
        perfectCompletenessVEquiv_symm_apply, perfectCompletenessMEquiv_symm_apply]
      exact toPerfectCompleteness_step_last_apply V2 (1 / 2) _ _ ⟨3, by decide⟩ (by decide)
        _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h0.step_eq ⟨1, by decide⟩ (⟨0, by decide⟩, ⟨0, by decide⟩)
      (⟨0, by decide⟩, ⟨0, by decide⟩)).trans
      ((idleVerifier_toPadded_step_apply 0 0 [] ⟨1, by decide⟩
        (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨0, by decide⟩)).trans
        (ite_eq_left rfl))
  · exact (h0.step_eq ⟨1, by decide⟩ (⟨1, by decide⟩, ⟨0, by decide⟩)
      (⟨0, by decide⟩, ⟨0, by decide⟩)).trans
      ((idleVerifier_toPadded_step_apply 0 0 [] ⟨1, by decide⟩
        (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨0, by decide⟩)).trans
        (ite_eq_right fun h => absurd (congrArg (fun p => p.1.val) h) (by decide)))
  · exact (hle 0 (by decide) 4 9 4 9).trans (by simp [hV2_step])
  · exact (hle 0 (by decide) 5 9 4 9).trans (by simp)
  · exact (hle 2 (by decide) 1 11 4 9).trans (by simp [hacc1, hV2_step])
  · exact (hle 2 (by decide) 0 11 4 9).trans (by simp [hacc1])
  · refine (hlast 1 8 1 9).trans ?_
    rw [hsub, hsqrt]
    simp
  · refine (hlast 0 8 1 9).trans ?_
    rw [hsub, hsqrt]
    simp
  · exact (hlast 2 8 1 9).trans (by simp)

/-- External-module check of `PhaseGateCode.matrix_apply_eq_entryNum` on diagonal and off-diagonal
entries of the 1-qubit empty circuit. -/
example :
    (PhaseGateCode.entryNum 1 [] [false] [false] : ℂ) /
        ((Real.sqrt 2 : ℝ) : ℂ) ^ PhaseGateCode.entrySqrt2Exp 1 [] = 1 ∧
    (PhaseGateCode.entryNum 1 [] [true] [false] : ℂ) /
        ((Real.sqrt 2 : ℝ) : ℂ) ^ PhaseGateCode.entrySqrt2Exp 1 [] = 0 := by
  have hd := (PhaseGateCode.matrix_apply_eq_entryNum (m := 1) (gs := []) (by simp)
    (fun _ => false) (fun _ => false)).symm
  have ho := (PhaseGateCode.matrix_apply_eq_entryNum (m := 1) (gs := []) (by simp)
    (fun _ => true) (fun _ => false)).symm
  refine ⟨by simpa [Circuit.ofPhaseCodes] using hd, ?_⟩
  have hne : (fun _ : Fin 1 => true) ≠ fun _ => false := fun h =>
    Bool.noConfusion (congrFun h 0)
  simpa [Circuit.ofPhaseCodes, hne] using ho

/-- Positive witnesses: `TQBF ∈ QIP encQBF`, a `4`-message uniform verifier for first-bit acceptance
placed in `PSPACE encBits` via `QIP_subset_PSPACE`, and a strict promise problem with an off-promise
instance (`[]`) in both `PromiseQIP encBits` and `promiseClass (PSPACE encBits)`. -/
example :
    let firstBit : Set (List Bool) := {x | x.getD 0 false = true}
    let X : PromiseProblem (List Bool) :=
      ⟨{[true]}, {[false]}, Set.disjoint_singleton.mpr (by decide)⟩
    TQBF ∈ QIP encQBF ∧
    firstBit ∈ QIP encBits ∧
    firstBit ∈ PSPACE encBits ∧
    ([] : List Bool) ∉ X.promise ∧
    X ∈ PromiseQIP encBits ∧
    X ∈ promiseClass (PSPACE encBits) := by
  intro firstBit X
  have hfb_qip : firstBit ∈ QIP encBits := by
    refine ⟨idleVerifier 2 1, fun x hx => ⟨0, fun _ => 1, ?_⟩, fun x hx _ s => ?_⟩
    · change x.getD 0 false = true at hx
      rw [encBits_apply, idleVerifier_acceptProb, hx]
      norm_num
    · have hf : x.getD 0 false = false := Bool.eq_false_iff.mpr hx
      rw [idleVerifier_acceptProb, encBits_apply, hf]
      norm_num
  have hfb_ps : firstBit ∈ PSPACE encBits := QIP_subset_PSPACE hfb_qip
  have hX_ps : X ∈ promiseClass (PSPACE encBits) :=
    ⟨firstBit, hfb_ps, by simp [X, firstBit], by simp [X, firstBit]⟩
  exact ⟨QIP_eq_PSPACE.symm ▸ TQBF_mem_PSPACE, hfb_qip, hfb_ps,
    by simp [X, PromiseProblem.promise],
    PromiseQIP_eq_promiseClass_PSPACE.symm ▸ hX_ps, hX_ps⟩

/-- Negative witness: `QIP encBits` is countable (via `QIP_subset_PSPACE` and countability of
decidable sets), so some language lies outside `QIP encBits` and its promise problem lies outside
`PromiseQIP encBits`. -/
example :
    ∃ A : Set (List Bool), A ∉ QIP encBits ∧ PromiseProblem.ofSet A ∉ PromiseQIP encBits := by
  have hcnt : (QIP encBits).Countable := by
    refine (countable_setOf_isDecidable encBits).mono fun A hA => ?_
    obtain ⟨f, ⟨_, _, _, hf, _⟩, hAf⟩ := QIP_subset_PSPACE hA
    exact isDecidable_iff.mpr ⟨f, hf.isComputable, hAf⟩
  have hempty : (∅ : Set (List Bool)) ∈ QIP encBits := by
    rw [QIP_eq_PSPACE]
    exact ⟨fun _ => false, .of_polyTime (.const false), fun _ => by simp⟩
  obtain ⟨g, hg⟩ := hcnt.exists_eq_range ⟨∅, hempty⟩
  let D : Set (List Bool) := {w | w ∉ g w.length}
  have hD : D ∉ QIP encBits := by
    intro hmem
    rw [hg] at hmem
    obtain ⟨n, hn⟩ := hmem
    have hiff : List.replicate n false ∈ D ↔ List.replicate n false ∉ D := by
      conv_lhs => change List.replicate n false ∉ g (List.replicate n false).length
      rw [List.length_replicate, hn]
    exact iff_not_self hiff
  exact ⟨D, hD, hD⟩

end CslibFrontierTests.Computability.Complexity.Classes.QIP.PSPACE
