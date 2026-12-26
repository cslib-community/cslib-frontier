/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Foundations.Data.BitString.List.BinaryMin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Ring

/-!
# Generic `Σ₃^P` Verifier for Lexicographically-First Hard Truth Tables

This module factors the common `Σ₃^P` verifier pattern shared by `HardTable`, `PH/Kannan`, and
`AvgKannan` (both polynomial-scale and exponentially padded):

* `Cslib.Complexity.firstHardSigma3Verifier`: given a guard `chk`, truth-table length `tableLen`,
  block-size polynomials `tablePoly` and `certPoly`, input projection `proj`, and sound/complete
  append-monotone refuter `refuter`, checks that a guessed truth table `T` is not refuted, every
  lexicographically earlier table `T'` is refuted, and `MCSP.tableValue T (proj x) = true`.
* `Cslib.Complexity.isAlternatingVerifier_firstHardSigma3`,
  `Cslib.Complexity.computableInPolyTime_firstHardSigma3`,
  `Cslib.Complexity.firstHardSigma3_mem_SigmaP_three`: alternating-verifier correctness,
  polynomial-time computability, and `SigmaP 3 enc` membership.
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM

/-- Generic `Σ₃^P` verifier for the lexicographically-first hard truth table language guarded by
`chk x = true`, slicing `w₁` (`tb` bits), `w₂` (`tb + cb` bits), and `w₃` (`cb` bits) from `z.2`. -/
@[expose] noncomputable def firstHardSigma3Verifier {α : Type} (enc : α ↪ List Bool)
    (chk : α → Bool) (tableLen : α → ℕ) (tablePoly certPoly : Polynomial ℕ)
    (proj : α → List Bool) (refuter : α → List Bool → List Bool → Bool)
    (z : α × List Bool) : Bool :=
  let x := z.1
  let w := z.2
  let tb := tablePoly.eval (enc x).length
  let cb := certPoly.eval (enc x).length
  let T := w.take (tableLen x)
  let T' := (w.drop tb).take (tableLen x)
  chk x &&
    (!refuter x T (w.drop (2 * tb)) &&
      (!decide (BitString.binaryValue T' < BitString.binaryValue T) ||
        refuter x T' (w.drop (2 * tb + cb)))) &&
    MCSP.tableValue T (proj x)

private theorem firstHardSigma3Verifier_append {α : Type} (enc : α ↪ List Bool)
    (chk : α → Bool) (tableLen : α → ℕ) (tablePoly certPoly : Polynomial ℕ)
    (proj : α → List Bool) (refuter : α → List Bool → List Bool → Bool)
    (x : α) (hlen : tableLen x ≤ tablePoly.eval (enc x).length)
    {w₁ w₂ : List Bool} (h₁ : w₁.length = tablePoly.eval (enc x).length)
    (h₂ : w₂.length = tablePoly.eval (enc x).length + certPoly.eval (enc x).length)
    (w₃ : List Bool) :
    firstHardSigma3Verifier enc chk tableLen tablePoly certPoly proj refuter
        (x, w₁ ++ (w₂ ++ w₃)) = true ↔
      chk x = true ∧ refuter x (w₁.take (tableLen x))
        (w₂.drop (tablePoly.eval (enc x).length) ++ w₃) = false ∧
      (BitString.binaryValue (w₂.take (tableLen x)) < BitString.binaryValue (w₁.take (tableLen x)) →
        refuter x (w₂.take (tableLen x)) w₃ = true) ∧
      MCSP.tableValue (w₁.take (tableLen x)) (proj x) = true := by
  have hw₁ : (w₁ ++ (w₂ ++ w₃)).take (tableLen x) = w₁.take (tableLen x) :=
    List.take_append_of_le_length (by rw [h₁]; exact hlen)
  have hw₂ : ((w₁ ++ (w₂ ++ w₃)).drop (tablePoly.eval (enc x).length)).take (tableLen x) =
      w₂.take (tableLen x) := by
    rw [← h₁, List.drop_left]
    exact List.take_append_of_le_length (by rw [h₂]; exact hlen.trans (Nat.le_add_right _ _))
  have hc : (w₁ ++ (w₂ ++ w₃)).drop (2 * tablePoly.eval (enc x).length) =
      w₂.drop (tablePoly.eval (enc x).length) ++ w₃ := by
    rw [Nat.two_mul, ← List.drop_drop, ← h₁, List.drop_left, h₁,
      List.drop_append_of_le_length (by rw [h₂]; exact Nat.le_add_right _ _)]
  have hc' : (w₁ ++ (w₂ ++ w₃)).drop
      (2 * tablePoly.eval (enc x).length + certPoly.eval (enc x).length) = w₃ := by
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, h₁, h₂]; ring)
  simp only [firstHardSigma3Verifier, hw₁, hw₂, hc, hc', Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, decide_eq_false_iff_not, ← imp_iff_not_or, and_assoc]

/-- Alternating-verifier correctness for `firstHardSigma3Verifier`. -/
theorem isAlternatingVerifier_firstHardSigma3 {α : Type} {enc : α ↪ List Bool}
    {chk : α → Bool} {tableLen : α → ℕ} {tablePoly certPoly : Polynomial ℕ}
    {proj : α → List Bool} {refuter : α → List Bool → List Bool → Bool}
    {Hard : α → List Bool → Prop} {L : Set α}
    (hL : ∀ x, x ∈ L ↔ chk x = true ∧
      ∃ T, BitString.IsLeastBinary (Hard x) T ∧
        MCSP.tableValue T (proj x) = true)
    (hlen_le : ∀ x, chk x = true → tableLen x ≤ tablePoly.eval (enc x).length)
    (hHard_len : ∀ x T, chk x = true → Hard x T → T.length = tableLen x)
    (hsound : ∀ x T w, chk x = true → T.length = tableLen x →
      refuter x T w = true → ¬ Hard x T)
    (hcomplete : ∀ x T, chk x = true → T.length = tableLen x → ¬ Hard x T →
      ∃ u : List Bool, u.length ≤ certPoly.eval (enc x).length ∧
        ∀ extra, refuter x T (u ++ extra) = true) :
    IsAlternatingVerifier enc true [tablePoly, tablePoly + certPoly, certPoly]
      (firstHardSigma3Verifier enc chk tableLen tablePoly certPoly proj refuter) L := by
  intro x
  simp only [List.map_cons, List.map_nil, Polynomial.eval_add, alternation_true_cons,
    alternation_false_cons, alternation_nil, List.append_nil]
  rw [hL x]
  set tb := tablePoly.eval (enc x).length
  set cb := certPoly.eval (enc x).length
  set M := tableLen x
  have pad (u : List Bool) {n : ℕ} (hu : u.length ≤ n) :
      (u ++ List.replicate (n - u.length) false).length = n := by
    simp only [List.length_append, List.length_replicate]; omega
  constructor
  · rintro ⟨hchk, T, ⟨hT, hmin⟩, hval⟩
    have hM : M ≤ tb := hlen_le x hchk
    have hTlen : T.length = M := hHard_len x T hchk hT
    have h₁ := pad T (hTlen.le.trans hM)
    refine ⟨_, h₁, fun w₂ h₂ => ?_⟩
    have hlen : (w₂.take M).length = M := List.length_take_of_le (by omega)
    suffices ∃ w₃ : List Bool, w₃.length = cb ∧
        (BitString.binaryValue (w₂.take M) < BitString.binaryValue T →
          refuter x (w₂.take M) w₃ = true) by
      obtain ⟨w₃, h₃, hw₃⟩ := this
      refine ⟨w₃, h₃, ?_⟩
      rw [firstHardSigma3Verifier_append enc chk tableLen tablePoly certPoly proj refuter x hM
        h₁ h₂, List.take_left' hTlen]
      exact ⟨hchk, Bool.eq_false_iff.mpr fun h => hsound x T _ hchk hTlen h hT, hw₃, hval⟩
    by_cases h : Hard x (w₂.take M)
    · exact ⟨List.replicate cb false, by simp, fun hlt => absurd (hmin _ h) (not_le.mpr hlt)⟩
    obtain ⟨u, hu, hV⟩ := hcomplete x _ hchk hlen h
    exact ⟨_, pad u hu, fun _ => hV _⟩
  · rintro ⟨w₁, h₁, h⟩
    obtain ⟨_, _, hV⟩ := h (List.replicate (tb + cb) false) (by simp)
    simp only [firstHardSigma3Verifier, Bool.and_eq_true] at hV
    obtain ⟨⟨hchk, _⟩, hval⟩ := hV
    have hM : M ≤ tb := hlen_le x hchk
    have key (w₂ : List Bool) (h₂ : w₂.length = tb + cb) :=
      (h w₂ h₂).imp fun w₃ hv => (firstHardSigma3Verifier_append enc chk tableLen tablePoly
        certPoly proj refuter x hM h₁ h₂ w₃).mp hv.2
    rw [List.take_append_of_le_length (hM.trans h₁.ge)] at hval
    have hTlen : (w₁.take M).length = M := List.length_take_of_le (by omega)
    refine ⟨hchk, w₁.take M, ⟨?_, fun T' hT' => ?_⟩, hval⟩
    · by_contra hnot
      obtain ⟨u, hu, hV⟩ := hcomplete x _ hchk hTlen hnot
      have hlen : (List.replicate tb false ++ u).length ≤ tb + cb := by simp [cb, hu]
      obtain ⟨_, _, hw, _, _⟩ := key _ (pad _ hlen)
      rw [List.append_assoc, List.drop_left' (by simp [tb]), List.append_assoc, hV] at hw
      exact Bool.noConfusion hw
    · have hlen : T'.length = M := hHard_len x T' hchk hT'
      obtain ⟨w₃, _, _, hw, _⟩ := key _ (pad T' (by omega))
      rw [List.take_left' hlen] at hw
      exact not_lt.mp fun hlt => hsound x T' w₃ hchk hlen (hw hlt) hT'

/-- Polynomial-time computability of `firstHardSigma3Verifier`. -/
theorem computableInPolyTime_firstHardSigma3 {α : Type} {enc : α ↪ List Bool}
    {chk : α → Bool} {tableLen : α → ℕ} (tablePoly certPoly : Polynomial ℕ)
    {proj : α → List Bool} {refuter : α → List Bool → List Bool → Bool}
    (hchk_pt : ComputableInPolyTime chk enc encBool)
    (htableLen_pt : ComputableInPolyTime tableLen enc encUnary)
    (hproj_pt : ComputableInPolyTime proj enc encBits)
    (hrefuter_pt : ∀ {T c : α × List Bool → List Bool},
      ComputableInPolyTime T (encProd enc encBits) encBits →
      ComputableInPolyTime c (encProd enc encBits) encBits →
      ComputableInPolyTime (fun z : α × List Bool => refuter z.1 (T z) (c z))
        (encProd enc encBits) encBool) :
    ComputableInPolyTime
      (firstHardSigma3Verifier enc chk tableLen tablePoly certPoly proj refuter)
      (encProd enc encBits) encBool := by
  open ComputableInPolyTime in
  have hx : ComputableInPolyTime (fun z : α × List Bool => z.1) (encProd enc encBits) enc :=
    fst enc encBits
  have hw : ComputableInPolyTime (fun z : α × List Bool => z.2) (encProd enc encBits) encBits :=
    snd enc encBits
  have hlen := (encoding_length enc).comp hx
  have htb : ComputableInPolyTime (fun z : α × List Bool => tablePoly.eval (enc z.1).length)
      (encProd enc encBits) encUnary := (unary_eval tablePoly).comp hlen
  have hcb : ComputableInPolyTime (fun z : α × List Bool => certPoly.eval (enc z.1).length)
      (encProd enc encBits) encUnary := (unary_eval certPoly).comp hlen
  have hM : ComputableInPolyTime (fun z : α × List Bool => tableLen z.1)
      (encProd enc encBits) encUnary := htableLen_pt.comp hx
  have hT := bitsTakeWithInput hw hM
  have hT' := bitsTakeWithInput (bitsDropWithInput hw htb) hM
  have hc := bitsDropWithInput hw (unary_mul' (const 2) htb)
  have hc' := bitsDropWithInput hw (unary_add' (unary_mul' (const 2) htb) hcb)
  have hnotV := bool_not.comp' (hrefuter_pt hT hc)
  have hlt := bool_not.comp' (binary_lt' (bitsBinaryValue.comp' hT') (bitsBinaryValue.comp' hT))
  have hV' := hrefuter_pt hT' hc'
  have hval := MCSP.computableInPolyTime_tableValue.comp (hT.prod (hproj_pt.comp hx))
  unfold firstHardSigma3Verifier
  exact bool_and' (bool_and' (hchk_pt.comp hx) (bool_and' hnotV (bool_or' hlt hV'))) hval

/-- **`SigmaP 3 enc` membership via `firstHardSigma3Verifier`**: packages
`computableInPolyTime_firstHardSigma3` and `isAlternatingVerifier_firstHardSigma3`. -/
theorem firstHardSigma3_mem_SigmaP_three {α : Type} {enc : α ↪ List Bool}
    {chk : α → Bool} {tableLen : α → ℕ} {tablePoly certPoly : Polynomial ℕ}
    {proj : α → List Bool} {refuter : α → List Bool → List Bool → Bool}
    {Hard : α → List Bool → Prop} {L : Set α}
    (hL : ∀ x, x ∈ L ↔ chk x = true ∧
      ∃ T, BitString.IsLeastBinary (Hard x) T ∧
        MCSP.tableValue T (proj x) = true)
    (hchk_pt : ComputableInPolyTime chk enc encBool)
    (htableLen_pt : ComputableInPolyTime tableLen enc encUnary)
    (hproj_pt : ComputableInPolyTime proj enc encBits)
    (hrefuter_pt : ∀ {T c : α × List Bool → List Bool},
      ComputableInPolyTime T (encProd enc encBits) encBits →
      ComputableInPolyTime c (encProd enc encBits) encBits →
      ComputableInPolyTime (fun z : α × List Bool => refuter z.1 (T z) (c z))
        (encProd enc encBits) encBool)
    (hlen_le : ∀ x, chk x = true → tableLen x ≤ tablePoly.eval (enc x).length)
    (hHard_len : ∀ x T, chk x = true → Hard x T → T.length = tableLen x)
    (hsound : ∀ x T w, chk x = true → T.length = tableLen x →
      refuter x T w = true → ¬ Hard x T)
    (hcomplete : ∀ x T, chk x = true → T.length = tableLen x → ¬ Hard x T →
      ∃ u : List Bool, u.length ≤ certPoly.eval (enc x).length ∧
        ∀ extra, refuter x T (u ++ extra) = true) :
    L ∈ SigmaP 3 enc :=
  ⟨_, firstHardSigma3Verifier enc chk tableLen tablePoly certPoly proj refuter, rfl,
    computableInPolyTime_firstHardSigma3 tablePoly certPoly hchk_pt htableLen_pt hproj_pt
      hrefuter_pt,
    isAlternatingVerifier_firstHardSigma3 hL hlen_le hHard_len hsound hcomplete⟩

end Cslib.Complexity
