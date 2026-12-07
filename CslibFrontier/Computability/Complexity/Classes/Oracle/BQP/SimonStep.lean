/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.Simon
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.ReplayGates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Walsh–Hadamard layers and one-hot query steps for Simon's oracle language

Foundational definitions and per-query circuit lemmas for Simon's relativized quantum advantage:

* `Cslib.Quantum.eval_hadamardCodes_ket_signVal`: action of `hadamardCodes` on an arbitrary basis
  state, introducing Walsh–Hadamard signs `signVal ((X ∘ blockEmb o h) ⬝ᵥ z)`;
* `Cslib.Complexity.simonQueryWord`, `Cslib.Complexity.oracleSimonFun`,
  `Cslib.Complexity.IsSimonOracle`, `Cslib.Complexity.simonLanguage`: one-hot bit-query encoding of
  functions `{0, 1}^n → {0, 1}^n` at disjoint even word lengths `2 * n` and the unary decision
  language testing non-injectivity;
* `Cslib.Complexity.simonStepCodes`, `Cslib.Complexity.eval_simonStepCodes_ket`: reversible loading,
  coherent `.query`, uncomputation, and reply storage for a single bit query `(r, j)`.

## References

* [D. R. Simon, *On the Power of Quantum Computation*][Simon1997]
-/

public section

namespace Cslib.Quantum

open Finset GateCode

private theorem update_glue_blockEmb_snoc {W o p : ℕ} (h : o + (p + 1) ≤ W)
    (X : Fin W → Bool) (z : Fin p → Bool) (c : Bool) :
    Function.update (glue (blockEmb o (by omega : o + p ≤ W)) z X) ⟨o + p, by omega⟩ c =
      glue (blockEmb o h) (Fin.snoc z c) X := by
  funext i
  by_cases h1 : i = ⟨o + p, by omega⟩
  · subst i
    rw [Function.update_self, glue_blockEmb_apply, dite_eq_left (by dsimp; omega)]
    have hlast : (⟨o + p - o, by omega⟩ : Fin (p + 1)) = Fin.last p :=
      Fin.ext (Nat.add_sub_cancel_left o p)
    rw [hlast, Fin.snoc_last]
  · have hi_ne : (i : ℕ) ≠ o + p := Fin.val_ne_of_ne h1
    rw [Function.update_of_ne h1, glue_blockEmb_apply, glue_blockEmb_apply]
    by_cases h2 : o ≤ (i : ℕ) ∧ (i : ℕ) < o + p
    · rw [dite_eq_left h2, dite_eq_left ⟨h2.1, by omega⟩]
      have hidx : (⟨(i : ℕ) - o, by omega⟩ : Fin (p + 1)) =
          Fin.castSucc (⟨(i : ℕ) - o, by omega⟩ : Fin p) := rfl
      rw [hidx, Fin.snoc_castSucc]
    · rw [dite_eq_right h2, dite_eq_right (by omega)]

/-- **General Walsh–Hadamard action of `hadamardCodes` on any computational basis state**:
applying Hadamard gates to `o, …, o + p - 1` on `|X⟩` produces the uniform superposition over
`z : Fin p → Bool` weighted by `(-1)^{(X ∘ blockEmb o h) ⬝ᵥ z} · 2^{-p/2}`. -/
theorem eval_hadamardCodes_ket_signVal {W o p : ℕ} (h : o + p ≤ W) (X : Fin W → Bool) :
    Circuit.eval (Circuit.ofCodes W (hadamardCodes o p)) (ket X) =
      ∑ z : Fin p → Bool,
        (((BitString.signVal ((X ∘ blockEmb o h) ⬝ᵥ z) : ℝ) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p) • ket (glue (blockEmb o h) z X) := by
  induction p with
  | zero =>
    have hg (z : Fin 0 → Bool) : glue (blockEmb o h) z X = X := by
      funext i
      rw [glue_blockEmb_apply]
      exact dite_eq_right_iff.mpr fun h' => by omega
    simp [hadamardCodes, hg, dotProduct, Bool.zero_eq_false]
  | succ p ih =>
    have h' : o + p ≤ W := by omega
    have ht : o + p < W := by omega
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Circuit.eval_append,
      show (List.range p).map (fun j => ((true, o + j, []) : GateCode)) = hadamardCodes o p
        from rfl,
      ih h']
    obtain ⟨g, hg⟩ : ∃ g, toPlacedGate? W (true, o + p, []) = some g :=
      Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
    have hC : Circuit.ofCodes W [(true, o + p, [])] = [g] := by simp [Circuit.ofCodes, hg]
    simp only [List.map_cons, List.map_nil, hC, map_sum, map_smul, Circuit.eval_cons,
      Circuit.eval_nil, eval_toPlacedGate_hadamard_ket hg ht]
    have hlast (z : Fin p → Bool) : glue (blockEmb o h') z X ⟨o + p, ht⟩ = X ⟨o + p, ht⟩ := by
      rw [glue_blockEmb_apply, dite_eq_right (by simp)]
    have hsign (z : Fin p → Bool) (c : Bool) :
        (((BitString.signVal ((X ∘ blockEmb o h') ⬝ᵥ z) : ℝ) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p) *
          ((if X ⟨o + p, ht⟩ && c then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
        ((BitString.signVal ((X ∘ blockEmb o h) ⬝ᵥ Fin.snoc z c) : ℝ) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1) := by
      have hdot : (X ∘ blockEmb o h) ⬝ᵥ Fin.snoc z c =
          (((X ∘ blockEmb o h') ⬝ᵥ z) ^^ (X ⟨o + p, ht⟩ && c)) := by
        rw [dotProduct, Fin.sum_univ_castSucc, Bool.add_eq_xor]
        congr 1
        · rw [dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Fin.snoc_castSucc, Function.comp_apply]
          congr 2
        · simp only [Fin.snoc_last, Function.comp_apply, Bool.mul_eq_and]
          congr 2
          exact Fin.ext (by simp; omega)
      have hc_eq : (if X ⟨o + p, ht⟩ && c then (-1 : ℂ) else 1) =
          ((BitString.signVal (X ⟨o + p, ht⟩ && c) : ℝ) : ℂ) := by
        cases X ⟨o + p, ht⟩ <;> cases c <;> simp [BitString.signVal]
      rw [hdot, BitString.signVal_xor, Complex.ofReal_mul, hc_eq, pow_succ]
      ring
    simp only [hlast, update_glue_blockEmb_snoc h, smul_sum, smul_smul, hsign]
    rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, sum_comm]
    rfl

end Cslib.Quantum

namespace Cslib.Complexity

open Finset Quantum Quantum.GateCode

/-! ### One-hot word encoding and Simon's unary decision language -/

/-- Encode `(a, j) ∈ (Fin n → Bool) × Fin n` as a word of length `2 * n`: `a` followed by the
one-hot vector of `j`. Distinct input lengths `n` occupy disjoint even word lengths `2 * n`. -/
@[expose] def simonQueryWord {n : ℕ} (a : Fin n → Bool) (j : Fin n) : List Bool :=
  List.ofFn a ++ List.ofFn fun i : Fin n => decide (i = j)

@[simp] theorem length_simonQueryWord {n : ℕ} (a : Fin n → Bool) (j : Fin n) :
    (simonQueryWord a j).length = 2 * n := by
  simp [simonQueryWord, two_mul]

theorem simonQueryWord_inj {n : ℕ} {a₁ a₂ : Fin n → Bool} {j₁ j₂ : Fin n} :
    simonQueryWord a₁ j₁ = simonQueryWord a₂ j₂ ↔ a₁ = a₂ ∧ j₁ = j₂ := by
  refine ⟨fun h => ?_, fun ⟨rfl, rfl⟩ => rfl⟩
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp)
  refine ⟨List.ofFn_injective h₁, ?_⟩
  have hj := congrFun (List.ofFn_injective h₂) j₁
  simpa using hj

/-- The function `(Fin n → Bool) → Fin n → Bool` encoded in `B` at word length `2 * n`. -/
@[expose] noncomputable def oracleSimonFun (B : Set (List Bool)) (n : ℕ) (a : Fin n → Bool)
    (j : Fin n) : Bool :=
  open Classical in decide (simonQueryWord a j ∈ B)

/-- `B` is a **Simon promise oracle** when for every `n ≥ 1`, its slice `oracleSimonFun B n`
satisfies `Cslib.QueryComplexity.SimonPromise` for some hidden period `s : Fin n → Bool`. -/
@[expose] def IsSimonOracle (B : Set (List Bool)) : Prop :=
  ∀ n ≥ 1, ∃ s : Fin n → Bool, QueryComplexity.SimonPromise (oracleSimonFun B n) s

/-- **Simon's unary decision language** relative to `B`: unary words `1^n` (`n ≥ 1`) for which
`oracleSimonFun B n` is not injective (under `IsSimonOracle B`, equivalently has nonzero hidden
period `s ≠ 0`). -/
@[expose] def simonLanguage (B : Set (List Bool)) : Set (List Bool) :=
  {x | (∀ b ∈ x, b = true) ∧ 1 ≤ x.length ∧ ¬Function.Injective (oracleSimonFun B x.length)}

theorem not_injective_iff_ne_zero_of_simonPromise {n : ℕ} {f : (Fin n → Bool) → Fin n → Bool}
    {s : Fin n → Bool} (h : QueryComplexity.SimonPromise f s) :
    ¬Function.Injective f ↔ s ≠ 0 := by
  rw [← QueryComplexity.simonPromise_zero_iff]
  exact ⟨fun h0 heq => h0 (heq ▸ h), fun hne h0 => hne (h.eq h0)⟩

/-! ### Coherent single-bit query step for Simon's algorithm -/

/-- Classical gates loading `simonQueryWord (block a r) j ++ [true]` onto wires `0 .. 2 * ℓ`. -/
private def simonLoadCodes (ℓ xsBase r j : ℕ) : List GateCode :=
  ((List.range ℓ).map fun i => (false, i, [xsBase + (r * ℓ + i)])) ++
    [(false, ℓ + j, []), (false, 2 * ℓ, [])]

/-- Gates loading `simonQueryWord (block a r) j ++ [true]` onto wires `0 .. 2 * ℓ`, issuing
`.query` into wire `2 * ℓ + 1`, uncomputing `0 .. 2 * ℓ`, and moving the reply bit to
`ysBase + (r * ℓ + j)`. -/
@[expose] def simonStepCodes (ℓ xsBase ysBase r j : ℕ) : OracleCircuit :=
  let loadG : List GateCode :=
    ((List.range ℓ).map fun i => (false, i, [xsBase + (r * ℓ + i)])) ++
      [(false, ℓ + j, []), (false, 2 * ℓ, [])]
  let storeG : List GateCode :=
    [(false, ysBase + (r * ℓ + j), [2 * ℓ + 1]),
     (false, 2 * ℓ + 1, [ysBase + (r * ℓ + j)])]
  (loadG.map fun g => OracleGateCode.gate (false, g)) ++ [.query] ++
    ((loadG.reverse ++ storeG).map fun g => OracleGateCode.gate (false, g))

theorem computableInPolyTime_simonStepCodes {γ : Type} {enc : γ ↪ List Bool}
    {ℓ xsB ysB r j : γ → ℕ}
    (hℓ : _root_.Turing.MultiTapeTM.ComputableInPolyTime ℓ enc _root_.Turing.MultiTapeTM.encUnary)
    (hxsB : _root_.Turing.MultiTapeTM.ComputableInPolyTime xsB enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hysB : _root_.Turing.MultiTapeTM.ComputableInPolyTime ysB enc
      _root_.Turing.MultiTapeTM.encUnary)
    (hr : _root_.Turing.MultiTapeTM.ComputableInPolyTime r enc _root_.Turing.MultiTapeTM.encUnary)
    (hj : _root_.Turing.MultiTapeTM.ComputableInPolyTime j enc _root_.Turing.MultiTapeTM.encUnary) :
    _root_.Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => simonStepCodes (ℓ c) (xsB c) (ysB c) (r c) (j c))
      enc (_root_.Cslib.Encoding.encList encOracleGateCode) := by
  open _root_.Turing.MultiTapeTM in
  have hp1 := ComputableInPolyTime.fst enc encUnary
  have hp2 := ComputableInPolyTime.snd enc encUnary
  have hload1 := ComputableInPolyTime.mapWithInput
    (f := fun c i => (false, i, [xsB c + (r c * ℓ c + i)]))
    (ComputableInPolyTime.range.comp hℓ)
    (computableInPolyTime_cnotGate hp2
      (ComputableInPolyTime.unary_add' (hxsB.comp hp1)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (hr.comp hp1) (hℓ.comp hp1)) hp2)))
  have hload2 := (computableInPolyTime_notGate (ComputableInPolyTime.unary_add' hℓ hj)).cons'
    ((computableInPolyTime_notGate (ComputableInPolyTime.unary_mul' (.const 2) hℓ)).cons'
      (.const []))
  have hload := ComputableInPolyTime.listAppend' hload1 hload2
  have hidx := ComputableInPolyTime.unary_add' hysB
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hr hℓ) hj)
  have hq := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hℓ)
    (.const 1)
  have hstore := computableInPolyTime_swapStoreCodes hidx hq
  have hpost := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listReverseWithInput hload) hstore
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (computableInPolyTime_toOracleGates hload)
      (.const [OracleGateCode.query]))
    (computableInPolyTime_toOracleGates hpost)

theorem isClassical_simonStepCodes {W ℓ xsBase ysBase r j : ℕ}
    (hr : r < ℓ + 2) (hj : j < ℓ)
    (hxs : 2 * ℓ + 2 ≤ xsBase)
    (hys_lo : xsBase + (ℓ + 2) * ℓ ≤ ysBase)
    (hys_hi : ysBase + (ℓ + 2) * ℓ ≤ W) :
    let loadG : List GateCode :=
      ((List.range ℓ).map fun i => (false, i, [xsBase + (r * ℓ + i)])) ++
        [(false, ℓ + j, []), (false, 2 * ℓ, [])]
    let storeG : List GateCode :=
      [(false, ysBase + (r * ℓ + j), [2 * ℓ + 1]),
       (false, 2 * ℓ + 1, [ysBase + (r * ℓ + j)])]
    IsClassical W loadG ∧ IsClassical W (loadG.reverse ++ storeG) := by
  have hrℓ : r * ℓ + ℓ ≤ (ℓ + 2) * ℓ := by
    have : (r + 1) * ℓ ≤ (ℓ + 2) * ℓ := Nat.mul_le_mul_right ℓ hr
    linarith
  dsimp only
  have hload : IsClassical W
      (((List.range ℓ).map fun i => (false, i, [xsBase + (r * ℓ + i)])) ++
        [(false, ℓ + j, []), (false, 2 * ℓ, [])]) := by
    refine IsClassical.append.mpr ⟨fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hi
      exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  have hstore : IsClassical W
      [(false, ysBase + (r * ℓ + j), [2 * ℓ + 1]),
       (false, 2 * ℓ + 1, [ysBase + (r * ℓ + j)])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  exact ⟨hload, IsClassical.append.mpr ⟨hload.reverse, hstore⟩⟩

private theorem target_le_of_mem_simonLoadCodes {ℓ xsBase r j : ℕ} (hj : j < ℓ)
    {g : GateCode} (hg : g ∈ simonLoadCodes ℓ xsBase r j) :
    target g ≤ 2 * ℓ := by
  rcases List.mem_append.mp hg with hg₁ | hg₂
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg₁
    have := List.mem_range.mp hi
    dsimp only [target_mk]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
    rcases hg₂ with rfl | rfl <;> (dsimp only [target_mk]; omega)

private theorem controls_ge_of_mem_simonLoadCodes {ℓ xsBase r j : ℕ}
    {g : GateCode} (hg : g ∈ simonLoadCodes ℓ xsBase r j) {c : ℕ} (hc : c ∈ controls g) :
    xsBase ≤ c := by
  rcases List.mem_append.mp hg with hg₁ | hg₂
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg₁
    simp only [controls_mk, List.mem_singleton] at hc
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
    rcases hg₂ with rfl | rfl <;> simp at hc

private theorem readBit_classicalRun_simonLoadCodes {W ℓ xsBase r j : ℕ}
    (hj : j < ℓ) (hxs : 2 * ℓ + 2 ≤ xsBase) (hQW : 2 * ℓ + 1 < W)
    {Y : Fin W → Bool} (hlow : ∀ p ≤ 2 * ℓ + 1, readBit Y p = false) :
    let Y₁ := classicalRun (simonLoadCodes ℓ xsBase r j) Y
    readBit Y₁ (2 * ℓ + 1) = false ∧
      (List.ofFn fun p : Fin (2 * ℓ + 1) => readBit Y₁ p.val) =
        simonQueryWord (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ⟨j, hj⟩ ++
          [true] := by
  dsimp only
  set loadG := simonLoadCodes ℓ xsBase r j
  set Y₁ := classicalRun loadG Y
  have hlt (g : GateCode) (hg : g ∈ loadG) : target g < W :=
    Nat.lt_of_le_of_lt (target_le_of_mem_simonLoadCodes hj hg) (by omega)
  have hnd : (loadG.map target).Nodup := by
    simp only [loadG, simonLoadCodes, List.map_append, List.map_map, Function.comp_def, target_mk,
      List.map_id', List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨List.nodup_range, ?_, fun a ha b hb hab => ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      omega
    · have ha' := List.mem_range.mp ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> omega
  have hrd (g : GateCode) (hg : g ∈ loadG) (g' : GateCode) (hg' : g' ∈ loadG) :
      target g ∉ controls g' := fun hmem => by
    have h1 := target_le_of_mem_simonLoadCodes hj hg
    have h2 := controls_ge_of_mem_simonLoadCodes hg' hmem
    omega
  refine ⟨?_, ?_⟩
  · rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        have := target_le_of_mem_simonLoadCodes hj hg; omega), hlow _ le_rfl]
  · refine List.ext_getElem (by simp) fun p hp1 hp2 => ?_
    have hp : p < 2 * ℓ + 1 := by simpa using hp1
    rw [List.getElem_ofFn]
    have hget : (simonQueryWord (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ⟨j, hj⟩ ++
        [true])[p]'hp2 =
        (simonQueryWord (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ⟨j, hj⟩ ++
          [true]).getD p false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some]
    rw [hget]
    by_cases hp1' : p < ℓ
    · have hg : ((false, p, [xsBase + (r * ℓ + p)]) : GateCode) ∈ loadG :=
        List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp1', rfl⟩)
      have hrw := readBit_classicalRun_of_mem hlt hnd hrd Y hg
      simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
        hlow p (by omega), Bool.false_xor] at hrw
      rw [hrw]
      simp only [simonQueryWord, List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [hp1']), List.getElem?_ofFn, dite_eq_left hp1',
        Option.getD_some]
    · by_cases hp2' : p < 2 * ℓ
      · by_cases hpj : p = ℓ + j
        · have hg : ((false, ℓ + j, []) : GateCode) ∈ loadG :=
            List.mem_append_right _ List.mem_cons_self
          have hrw := readBit_classicalRun_of_mem hlt hnd hrd Y hg
          simp only [target_mk, controls_mk, List.all_nil, hlow (ℓ + j) (by omega),
            Bool.false_xor] at hrw
          change readBit Y₁ p = _
          rw [hpj, hrw]
          simp only [simonQueryWord, List.append_assoc, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
            List.getElem?_append_left (by simp [hj]), List.getElem?_ofFn, dite_eq_left hj,
            Option.getD_some]
          simp
        · have hne : ∀ g ∈ loadG, target g ≠ p := by
            intro g hg
            rcases List.mem_append.mp hg with hg₁ | hg₂
            · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg₁
              have := List.mem_range.mp hi
              dsimp only [target_mk]
              omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
              rcases hg₂ with rfl | rfl <;> (dsimp only [target_mk]; omega)
          rw [readBit_classicalRun_of_forall_ne hne, hlow p (by omega)]
          have hij_ne : (⟨p - ℓ, by omega⟩ : Fin ℓ) ≠ ⟨j, hj⟩ :=
            Fin.ne_of_val_ne (by dsimp; omega)
          simp only [simonQueryWord, List.append_assoc, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp; omega), List.length_ofFn,
            List.getElem?_append_left (by simp; omega), List.getElem?_ofFn,
            dite_eq_left (by omega), Option.getD_some]
          exact (decide_eq_false hij_ne).symm
      · have hp_eq : p = 2 * ℓ := by omega
        have hg : ((false, 2 * ℓ, []) : GateCode) ∈ loadG :=
          List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hrw := readBit_classicalRun_of_mem hlt hnd hrd Y hg
        simp only [target_mk, controls_mk, List.all_nil, hlow (2 * ℓ) (by omega),
          Bool.false_xor] at hrw
        change readBit Y₁ p = _
        rw [hp_eq, hrw]
        simp only [simonQueryWord, List.getD_eq_getElem?_getD]
        have hlen_sq :
            (List.ofFn (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ++
              List.ofFn fun i : Fin ℓ => decide (i = ⟨j, hj⟩)).length = 2 * ℓ := by
          simp [two_mul]
        rw [List.getElem?_append_right (by omega), hlen_sq, Nat.sub_self]
        rfl

theorem eval_simonStepCodes_ket (B : Set (List Bool))
    {W ℓ xsBase ysBase r j : ℕ} (hr : r < ℓ + 2) (hj : j < ℓ)
    (hxs : 2 * ℓ + 2 ≤ xsBase)
    (hys_lo : xsBase + (ℓ + 2) * ℓ ≤ ysBase)
    (hys_hi : ysBase + (ℓ + 2) * ℓ ≤ W)
    {Y : Fin W → Bool}
    (hlow : ∀ p ≤ 2 * ℓ + 1, readBit Y p = false)
    (hy0 : readBit Y (ysBase + (r * ℓ + j)) = false) :
    Circuit.eval
      (OracleCircuit.toCircuit W (languageOracleTable B (2 * ℓ + 1) 1)
        (simonStepCodes ℓ xsBase ysBase r j))
      (ket Y) =
      ket (Function.update Y
        ⟨ysBase + (r * ℓ + j), by
          have : (r + 1) * ℓ ≤ (ℓ + 2) * ℓ := Nat.mul_le_mul_right ℓ hr
          linarith⟩
        (oracleSimonFun B ℓ
          (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ⟨j, hj⟩)) := by
  have hrℓ : r * ℓ + ℓ ≤ (ℓ + 2) * ℓ := by
    have : (r + 1) * ℓ ≤ (ℓ + 2) * ℓ := Nat.mul_le_mul_right ℓ hr
    linarith
  have hQW : 2 * ℓ + 1 < W := by omega
  have hysW : ysBase + (r * ℓ + j) < W := by omega
  set loadG := simonLoadCodes ℓ xsBase r j
  set storeG : List GateCode :=
    [(false, ysBase + (r * ℓ + j), [2 * ℓ + 1]),
     (false, 2 * ℓ + 1, [ysBase + (r * ℓ + j)])]
  obtain ⟨hload_cls, hpost_cls⟩ :
      IsClassical W loadG ∧ IsClassical W (loadG.reverse ++ storeG) :=
    isClassical_simonStepCodes hr hj hxs hys_lo hys_hi
  have hcodes_eq : simonStepCodes ℓ xsBase ysBase r j =
      (loadG.map fun g => OracleGateCode.gate (false, g)) ++ [.query] ++
        ((loadG.reverse ++ storeG).map fun g => OracleGateCode.gate (false, g)) := rfl
  obtain ⟨hY₁_resp, hofFn_eq⟩ := readBit_classicalRun_simonLoadCodes (r := r) hj hxs hQW hlow
  rw [hcodes_eq, OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append,
    Circuit.eval_append, Circuit.eval_append,
    OracleCircuit.toCircuit_map_gateCode, OracleCircuit.toCircuit_map_gateCode,
    Circuit.eval_ofCodes_ket hload_cls,
    eval_query_ket_of_response_false B (by omega) hY₁_resp,
    Circuit.eval_ofCodes_ket hpost_cls]
  congr 1
  have hdec : decodeQueryWord (List.ofFn fun p : Fin (2 * ℓ + 1) =>
        readBit (classicalRun loadG Y) p.val) =
      some (simonQueryWord (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ⟨j, hj⟩) := by
    rw [hofFn_eq]
    exact decodeQueryWord_append_true_replicate _ 0
  rw [languageOracleBit_eq_of_decodeQueryWord hdec, ← oracleSimonFun, classicalRun_append,
    classicalRun_update_of_disjoint hQW
      (fun g hg => by
        have := target_le_of_mem_simonLoadCodes hj (List.mem_reverse.mp hg); omega)
      (fun g hg hc => by
        have := controls_ge_of_mem_simonLoadCodes (List.mem_reverse.mp hg) hc; omega),
    ← classicalUnrun_eq_classicalRun_reverse, classicalUnrun_classicalRun hload_cls Y]
  exact classicalRun_moveBit (by omega) hysW hQW hy0 (hlow _ le_rfl) _

end Cslib.Complexity
