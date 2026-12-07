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
    have hupd (z : Fin p → Bool) (c : Bool) :
        Function.update (glue (blockEmb o h') z X) ⟨o + p, ht⟩ c =
          glue (blockEmb o h) (Fin.snoc z c) X := by
      funext i
      by_cases hi : (i : ℕ) = o + p
      · rw [show i = ⟨o + p, ht⟩ from Fin.ext hi, Function.update_self, glue_blockEmb_apply,
          dite_eq_left (by simp)]
        simp [Fin.snoc]
      · rw [Function.update_of_ne (fun heq => hi (congrArg Fin.val heq)),
          glue_blockEmb_apply, glue_blockEmb_apply]
        by_cases hi' : o ≤ (i : ℕ) ∧ (i : ℕ) < o + p
        · rw [dite_eq_left hi', dite_eq_left ⟨hi'.1, by omega⟩,
            show (⟨i - o, by omega⟩ : Fin (p + 1)) = Fin.castSucc ⟨i - o, by omega⟩ from rfl,
            Fin.snoc_castSucc]
        · rw [dite_eq_right hi', dite_eq_right (by omega)]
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
    simp only [hlast, hupd, smul_sum, smul_smul, hsign]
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
  exact ⟨hload, IsClassical.append.mpr ⟨isClassical_reverse hload, hstore⟩⟩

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
  obtain ⟨hload_cls, hpost_cls⟩ := isClassical_simonStepCodes hr hj hxs hys_lo hys_hi
  set loadG : List GateCode :=
    ((List.range ℓ).map fun i => (false, i, [xsBase + (r * ℓ + i)])) ++
      [(false, ℓ + j, []), (false, 2 * ℓ, [])]
  set storeG : List GateCode :=
    [(false, ysBase + (r * ℓ + j), [2 * ℓ + 1]),
     (false, 2 * ℓ + 1, [ysBase + (r * ℓ + j)])]
  have hcodes_eq : simonStepCodes ℓ xsBase ysBase r j =
      (loadG.map fun g => OracleGateCode.gate (false, g)) ++ [.query] ++
        ((loadG.reverse ++ storeG).map fun g => OracleGateCode.gate (false, g)) := rfl
  rw [hcodes_eq, OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append,
    Circuit.eval_append, Circuit.eval_append,
    OracleCircuit.toCircuit_map_gateCode, OracleCircuit.toCircuit_map_gateCode,
    Circuit.eval_ofCodes_ket hload_cls]
  have hlt_load (g : GateCode) (hg : g ∈ loadG) : target g < W := by
    rcases List.mem_append.mp hg with hg₁ | hg₂
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg₁
      have := List.mem_range.mp hi; dsimp only [target_mk]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
      rcases hg₂ with rfl | rfl <;> (dsimp only [target_mk]; omega)
  have hnd_load : (loadG.map target).Nodup := by
    simp only [loadG, List.map_append, List.map_map, Function.comp_def, target_mk, List.map_id',
      List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨List.nodup_range, ?_, fun a ha b hb hab => ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]; omega
    · have ha' := List.mem_range.mp ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> omega
  have hrd_load (g : GateCode) (hg : g ∈ loadG) (g' : GateCode) (hg' : g' ∈ loadG) :
      target g ∉ controls g' := by
    have ht : target g ≤ 2 * ℓ := by
      rcases List.mem_append.mp hg with hg₁ | hg₂
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg₁
        have := List.mem_range.mp hi; dsimp only [target_mk]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
        rcases hg₂ with rfl | rfl <;> (dsimp only [target_mk]; omega)
    rcases List.mem_append.mp hg' with hg₁' | hg₂'
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg₁'
      simp only [controls_mk, List.mem_singleton]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂'
      rcases hg₂' with rfl | rfl <;> simp
  set Y₁ := classicalRun loadG Y
  have hY₁_resp : readBit Y₁ (2 * ℓ + 1) = false := by
    rw [readBit_classicalRun_of_forall_ne (fun g hg => ?_), hlow _ le_rfl]
    rcases List.mem_append.mp hg with hg₁ | hg₂
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg₁
      have := List.mem_range.mp hi; dsimp only [target_mk]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
      rcases hg₂ with rfl | rfl <;> (dsimp only [target_mk]; omega)
  have hY₁_q (p : Fin (2 * ℓ + 1)) :
      readBit Y₁ p.val =
        (simonQueryWord (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ⟨j, hj⟩ ++
          [true]).getD p.val false := by
    by_cases hp1 : p.val < ℓ
    · have hg : ((false, p.val, [xsBase + (r * ℓ + p.val)]) : GateCode) ∈ loadG :=
        List.mem_append_left _ (List.mem_map.mpr ⟨p.val, List.mem_range.mpr hp1, rfl⟩)
      have hrw := readBit_classicalRun_of_mem hlt_load hnd_load hrd_load Y hg
      dsimp only [target_mk, controls_mk] at hrw
      rw [List.all_cons, List.all_nil, Bool.and_true, hlow p.val (by omega), Bool.false_xor] at hrw
      rw [hrw]
      simp only [simonQueryWord, List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [hp1]), List.getElem?_ofFn, dite_eq_left hp1,
        Option.getD_some]
    · by_cases hp2 : p.val < 2 * ℓ
      · by_cases hpj : p.val = ℓ + j
        · have hg : ((false, ℓ + j, []) : GateCode) ∈ loadG :=
            List.mem_append_right _ List.mem_cons_self
          have hrw := readBit_classicalRun_of_mem hlt_load hnd_load hrd_load Y hg
          dsimp only [target_mk, controls_mk] at hrw
          rw [List.all_nil, hlow (ℓ + j) (by omega), Bool.false_xor] at hrw
          rw [hpj, hrw]
          simp only [simonQueryWord, List.append_assoc, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
            List.getElem?_append_left (by simp [hj]), List.getElem?_ofFn, dite_eq_left hj,
            Option.getD_some]
          simp
        · have hne : ∀ g ∈ loadG, target g ≠ p.val := by
            intro g hg
            rcases List.mem_append.mp hg with hg₁ | hg₂
            · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg₁
              have := List.mem_range.mp hi; dsimp only [target_mk]; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
              rcases hg₂ with rfl | rfl <;> (dsimp only [target_mk]; omega)
          rw [readBit_classicalRun_of_forall_ne hne, hlow p.val (by omega)]
          have hij_ne : (⟨p.val - ℓ, by omega⟩ : Fin ℓ) ≠ ⟨j, hj⟩ :=
            Fin.ne_of_val_ne (by dsimp; omega)
          simp only [simonQueryWord, List.append_assoc, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp; omega), List.length_ofFn,
            List.getElem?_append_left (by simp; omega), List.getElem?_ofFn,
            dite_eq_left (by omega), Option.getD_some]
          exact (decide_eq_false hij_ne).symm
      · have hp_eq : p.val = 2 * ℓ := by omega
        have hg : ((false, 2 * ℓ, []) : GateCode) ∈ loadG :=
          List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hrw := readBit_classicalRun_of_mem hlt_load hnd_load hrd_load Y hg
        dsimp only [target_mk, controls_mk] at hrw
        rw [List.all_nil, hlow (2 * ℓ) (by omega), Bool.false_xor] at hrw
        rw [hp_eq, hrw]
        simp only [simonQueryWord, List.getD_eq_getElem?_getD]
        have hlen_sq :
            (List.ofFn (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ++
              List.ofFn fun i : Fin ℓ => decide (i = ⟨j, hj⟩)).length = 2 * ℓ := by
          simp [two_mul]
        rw [List.getElem?_append_right (by omega), hlen_sq, Nat.sub_self]; rfl
  rw [eval_query_ket_of_response_false B (by omega) hY₁_resp,
    Circuit.eval_ofCodes_ket hpost_cls]
  congr 1
  have hofFn_eq :
      (List.ofFn fun p : Fin (2 * ℓ + 1) => readBit Y₁ p.val) =
        simonQueryWord (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ⟨j, hj⟩ ++
          [true] := by
    apply List.ext_getElem (by simp)
    intro p hp1 hp2
    rw [List.getElem_ofFn, hY₁_q ⟨p, by simpa using hp1⟩, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hp2, Option.getD_some]
  have hbit_eq :
      languageOracleBit B (fun p : Fin (2 * ℓ + 1) => readBit Y₁ p.val) =
        oracleSimonFun B ℓ (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ⟨j, hj⟩ := by
    have hdec : decodeQueryWord (List.ofFn fun p : Fin (2 * ℓ + 1) => readBit Y₁ p.val) =
        some (simonQueryWord (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ⟨j, hj⟩) := by
      rw [hofFn_eq]; exact decodeQueryWord_append_true_replicate _ 0
    rw [languageOracleBit_eq_of_decodeQueryWord hdec, oracleSimonFun]
  rw [hbit_eq]
  set bit := oracleSimonFun B ℓ (fun i : Fin ℓ => readBit Y (xsBase + (r * ℓ + i.val))) ⟨j, hj⟩
  rw [classicalRun_append]
  let eQ : Fin 1 ↪ Fin W := ⟨fun _ => ⟨2 * ℓ + 1, hQW⟩, fun u v _ => Subsingleton.elim u v⟩
  have heQ (u : Fin 1) : (eQ u : ℕ) = 2 * ℓ + 1 := rfl
  have hupd (Z : Fin W → Bool) :
      Function.update Z ⟨2 * ℓ + 1, hQW⟩ bit = glue eQ (fun _ => bit) Z := by
    funext k
    by_cases hk : k = ⟨2 * ℓ + 1, hQW⟩
    · subst hk
      rw [Function.update_self]
      exact (glue_apply_emb eQ (fun _ => bit) Z 0).symm
    · rw [Function.update_of_ne hk, glue_of_not eQ _ Z]
      intro u hu
      exact hk (by rw [← hu, Subsingleton.elim u 0]; rfl)
  have ht_ne : ∀ g ∈ loadG.reverse, ∀ u, (eQ u : ℕ) ≠ g.2.1 := by
    intro g hg u
    rw [heQ u]
    rcases List.mem_append.mp (List.mem_reverse.mp hg) with hg₁ | hg₂
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg₁
      have := List.mem_range.mp hi; dsimp only; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
      rcases hg₂ with rfl | rfl <;> (dsimp only; omega)
  have hc_ne : ∀ g ∈ loadG.reverse, ∀ u, (eQ u : ℕ) ∉ g.2.2 := by
    intro g hg u hmem
    rw [heQ u] at hmem
    rcases List.mem_append.mp (List.mem_reverse.mp hg) with hg₁ | hg₂
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg₁
      simp only [List.mem_singleton] at hmem; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
      rcases hg₂ with rfl | rfl <;> simp at hmem
  rw [hupd Y₁, classicalRun_glue eQ ht_ne hc_ne, classicalRun_reverse,
    classicalUnrun_classicalRun hload_cls Y, ← hupd Y]
  set Y₀' := Function.update Y ⟨2 * ℓ + 1, hQW⟩ bit
  have hne_qy : 2 * ℓ + 1 ≠ ysBase + (r * ℓ + j) := by omega
  have hY₀'_q : readBit Y₀' (2 * ℓ + 1) = bit := by
    rw [readBit_of_lt _ hQW]; dsimp only [Y₀']; rw [Function.update_self]
  have hY₀'_ys : readBit Y₀' (ysBase + (r * ℓ + j)) = false := by
    rw [readBit_of_lt _ hysW]
    dsimp only [Y₀']
    rw [Function.update_of_ne
        (show (⟨ysBase + (r * ℓ + j), hysW⟩ : Fin W) ≠ ⟨2 * ℓ + 1, hQW⟩
          from Fin.ne_of_val_ne hne_qy.symm),
      ← readBit_of_lt Y hysW, hy0]
  set Z₁ := classicalStep (false, ysBase + (r * ℓ + j), [2 * ℓ + 1]) Y₀'
  have hZ₁_ys : readBit Z₁ (ysBase + (r * ℓ + j)) = bit := by
    rw [readBit_classicalStep]
    simp [hysW, hY₀'_ys, hY₀'_q]
  have hZ₁_q : readBit Z₁ (2 * ℓ + 1) = bit := by
    rw [readBit_classicalStep]
    simp [hne_qy, hY₀'_q]
  refine funext_readBit fun p => ?_
  have hstore_run : classicalRun storeG Y₀' =
      classicalStep (false, 2 * ℓ + 1, [ysBase + (r * ℓ + j)]) Z₁ := rfl
  rw [hstore_run, readBit_classicalStep]
  dsimp only [target_mk, controls_mk]
  simp only [List.all_cons, List.all_nil, Bool.and_true, hZ₁_ys]
  by_cases hp_ys : p = ysBase + (r * ℓ + j)
  · subst p
    rw [hZ₁_ys, readBit_of_lt _ hysW, Function.update_self]
    simp [hne_qy.symm]
  · by_cases hp_q : p = 2 * ℓ + 1
    · subst p
      rw [hZ₁_q, readBit_of_lt _ hQW,
        Function.update_of_ne
          (show (⟨2 * ℓ + 1, hQW⟩ : Fin W) ≠ ⟨ysBase + (r * ℓ + j), _⟩
            from Fin.ne_of_val_ne hne_qy),
        ← readBit_of_lt Y hQW, hlow _ le_rfl]
      simp [hQW]
    · have hZ₁_p : readBit Z₁ p = readBit Y p := by
        rw [readBit_classicalStep]
        simp only [target_mk, hp_ys, false_and, decide_false, Bool.false_and, Bool.xor_false]
        by_cases hpW : p < W
        · rw [readBit_of_lt Y₀' hpW, readBit_of_lt Y hpW]
          dsimp only [Y₀']
          exact Function.update_of_ne
            (show (⟨p, hpW⟩ : Fin W) ≠ ⟨2 * ℓ + 1, hQW⟩ from Fin.ne_of_val_ne hp_q) bit Y
        · rw [readBit_of_le _ (not_lt.mp hpW), readBit_of_le _ (not_lt.mp hpW)]
      rw [hZ₁_p]
      simp only [hp_q, false_and, decide_false, Bool.false_and, Bool.xor_false]
      by_cases hpW : p < W
      · rw [readBit_of_lt Y hpW, readBit_of_lt _ hpW,
          Function.update_of_ne
            (show (⟨p, hpW⟩ : Fin W) ≠ ⟨ysBase + (r * ℓ + j), _⟩ from Fin.ne_of_val_ne hp_ys)]
      · rw [readBit_of_le _ (not_lt.mp hpW), readBit_of_le _ (not_lt.mp hpW)]

end Cslib.Complexity
