/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.JuntaReductionTime
public import CslibFrontier.MachineLearning.UniformLearning.MOSJunta
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListHead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ZipFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native multi-tape Turing machine complexity of the MOS relevant-coordinate finder

Certifies `ComputableInOWithOutput` bounds for the sample-chunking and relevant-coordinate-finding
phases of the Mossel–O'Donnell–Servedio exact `k`-junta learning algorithm
[O'Donnell, Theorem 6.36, p. 156][ODonnell2014]:

* `computableInO_chunkBlocks`: splitting a flat sample into `2 ^ (k + 1) - 1` disjoint heap blocks.
* `computableInO_mosFourierFind`: Branch 1 empirical Fourier scan over `exactMasks n ⌈3k/4⌉`.
* `computableInO_mosF2Find`: Branch 2 `𝔽₂`-polynomial solver via `exactMasks n ⌊k/4⌋`,
  `f2MonomialSystem`, `XORSAT.Dense.solve`, and `firstRelevantMask`.
* `computableInO_mosRelevantFinder` and `mosRelevantFinder_lt`: combined relevant-coordinate finder.

The companion module `MOSJuntaTime` composes these bounds with `computableInO_juntaTreeNodes` to
certify the end-to-end `mosJuntaLearner` and its `O(n ^ ((3/4) * k) * poly(n, log (1 / δ)))`
asymptotic running time.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.5, Theorem 6.36, p. 156][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Turing.MultiTapeTM Complexity.XORSAT Finset
open scoped Complexity.XORSAT.Dense

/-! ### Section 1: Encoding helpers and linear transducers -/

private theorem polyTime_inO {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (h : ComputableInPolyTime f encA encB) :
    ∃ d : ℕ, ComputableInOWithOutput f encA encB
      (fun a => ((encA a).length + 1) ^ d) (fun a => ((encA a).length + 1) ^ d) := by
  obtain ⟨T, S, hTb, hSb, hO⟩ := h.exists_computableInO
  obtain ⟨c₁, d₁, h₁⟩ := hTb.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hSb.exists_le
  refine ⟨max d₁ d₂, hO.mono (c₁ + c₂ + 1) (fun a => ?_) (fun a => ?_)⟩
  · have ha := h₁ a
    have hp : ((encA a).length + 1) ^ d₁ ≤ ((encA a).length + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hm := Nat.mul_le_mul_left c₁ hp
    have hc : c₁ * ((encA a).length + 1) ^ max d₁ d₂ ≤
        (c₁ + c₂ + 1) * ((encA a).length + 1) ^ max d₁ d₂ :=
      Nat.mul_le_mul_right _ (by omega)
    exact (ha.trans (hm.trans hc)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  · have ha := h₂ a
    have hp : ((encA a).length + 1) ^ d₂ ≤ ((encA a).length + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hm := Nat.mul_le_mul_left c₂ hp
    have hc : c₂ * ((encA a).length + 1) ^ max d₁ d₂ ≤
        (c₁ + c₂ + 1) * ((encA a).length + 1) ^ max d₁ d₂ :=
      Nat.mul_le_mul_right _ (by omega)
    exact (ha.trans (hm.trans hc)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

private theorem length_fst_le_encProd {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (a : α) (b : β) : (e₁ a).length ≤ (encProd e₁ e₂ (a, b)).length := by
  rw [length_encProd]; dsimp only; omega

private theorem length_snd_le_encProd {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (a : α) (b : β) : (e₂ b).length ≤ (encProd e₁ e₂ (a, b)).length := by
  rw [length_encProd]; dsimp only; omega

private theorem length_encList_le_mul {α : Type} (enc : α ↪ List Bool) {l : List α} {m b : ℕ}
    (hlen : l.length ≤ m) (helem : ∀ x ∈ l, (enc x).length ≤ b) :
    (encList enc l).length ≤ m * (2 * b + 1) := by
  induction l generalizing m with
  | nil => simp
  | cons a t ih =>
    cases m with
    | zero => simp at hlen
    | succ m =>
      have ha : (enc a).length ≤ b := helem a List.mem_cons_self
      have ht : (encList enc t).length ≤ m * (2 * b + 1) :=
        ih (by simpa using hlen) fun x hx => helem x (List.mem_cons_of_mem a hx)
      rw [encList_cons, List.length_append, length_delimit]
      calc 2 * (enc a).length + 1 + (encList enc t).length
          ≤ (2 * b + 1) + m * (2 * b + 1) := by omega
        _ = (m + 1) * (2 * b + 1) := by ring

private theorem length_encList_drop_le {α : Type} (enc : α ↪ List Bool) (k : ℕ) (l : List α) :
    (encList enc (l.drop k)).length ≤ (encList enc l).length := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, encList_cons, List.length_append]
      exact (ih k).trans (Nat.le_add_left _ _)

private theorem length_encList_take_le {α : Type} (enc : α ↪ List Bool) (k : ℕ) (l : List α) :
    (encList enc (l.take k)).length ≤ (encList enc l).length := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, encList_cons, List.length_append]
      exact Nat.add_le_add_left (ih k) _

private theorem maxRowWidth_le_of_forall {rows : Dense.System} {w : ℕ}
    (h : ∀ r ∈ rows, r.coeffs.length ≤ w) : Dense.maxRowWidth rows ≤ w := by
  have hfold : ∀ (acc : ℕ) (l : Dense.System),
      acc ≤ w → (∀ r ∈ l, r.coeffs.length ≤ w) →
      l.foldl (fun a r => max a r.coeffs.length) acc ≤ w := by
    intro acc l hacc hl
    induction l generalizing acc with
    | nil => exact hacc
    | cons r t ih =>
      exact ih (max acc r.coeffs.length) (max_le hacc (hl r List.mem_cons_self))
        fun r' hr' => hl r' (List.mem_cons_of_mem r hr')
  exact hfold 0 rows (Nat.zero_le w) h

private theorem maxRowWidth_take_le (m : ℕ) (rows : Dense.System) :
    Dense.maxRowWidth (rows.take m) ≤ Dense.maxRowWidth rows :=
  maxRowWidth_le_of_forall fun _ hr =>
    Dense.length_coeffs_le_maxRowWidth (List.mem_of_mem_take hr)

private theorem maxRowWidth_drop_le (m : ℕ) (rows : Dense.System) :
    Dense.maxRowWidth (rows.drop m) ≤ Dense.maxRowWidth rows :=
  maxRowWidth_le_of_forall fun _ hr =>
    Dense.length_coeffs_le_maxRowWidth (List.mem_of_mem_drop hr)

private theorem length_exactMasks_le (n d : ℕ) : (exactMasks n d).length ≤ (n + 1) ^ d := by
  rw [(exactMasks_perm n d).length_eq, List.length_map, Finset.length_toList]
  have hcard : #{S : Finset (Fin n) | #S ≤ d} = ∑ j ∈ Finset.range (d + 1), n.choose j := by
    simpa [Fintype.card_fin] using Finset.card_filter_card_le_eq_sum_choose (α := Fin n) d
  rw [hcard]
  calc ∑ j ∈ Finset.range (d + 1), n.choose j
      ≤ ∑ j ∈ Finset.range (d + 1), n ^ j * 1 ^ (d - j) * d.choose j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : n.choose j ≤ n ^ j :=
          (Nat.choose_le_descFactorial n j).trans (Nat.descFactorial_le_pow n j)
        have h2 : 1 ≤ d.choose j := Nat.choose_pos hjd
        simp only [one_pow, mul_one]
        exact h1.trans (Nat.le_mul_of_pos_right _ h2)
    _ = (n + 1) ^ d := (add_pow n 1 d).symm

private theorem length_of_mem_exactMasks' {n d : ℕ} {w : List Bool} (hw : w ∈ exactMasks n d) :
    w.length = n := by
  have hmem := (exactMasks_perm n d).mem_iff.mp hw
  obtain ⟨S, _, rfl⟩ := List.mem_map.mp hmem
  simp [BitString.indicatorList]

private def containsTrueT : Transducer Bool Bool where
  q₀ := false
  step q b := (q || b, [])
  final q := [q]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem containsTrueT_run (q : Bool) (w : List Bool) :
    containsTrueT.run q w = [q || w.contains true] := by
  induction w generalizing q with
  | nil => simp [containsTrueT, Transducer.run]
  | cons b t ih =>
    change [] ++ containsTrueT.run (q || b) t = _
    rw [List.nil_append, ih, List.contains_cons]
    cases b <;> cases q <;> simp

private theorem containsTrue_linear :
    ComputableInDegree (fun w : List Bool => w.contains true) encBits encBool 1 1 :=
  ComputableInDegree.of_transducer containsTrueT fun w => by
    change [w.contains true] = containsTrueT.run false w
    rw [containsTrueT_run, Bool.false_or]

/-! ### Section 2: Sample block chunking (`chunkBlocks`) -/

/-- Slice a flat system `rows` into `2 ^ (k + 1) - 1` heap blocks of length `N_node`. -/
@[expose] def chunkBlocks (k N_node : ℕ) (rows : Dense.System) : List Dense.System :=
  (List.range (2 ^ (k + 1) - 1)).map fun idx => (rows.drop (idx * N_node)).take N_node

/-- `chunkBlocks` applied to `(sampleSystem e).rows` equals `heapBlocks e`. -/
theorem chunkBlocks_sampleSystem_eq_heapBlocks {n k N_node : ℕ}
    (e : PACLearning.LabeledSample (BitString n) Bool ((2 ^ (k + 1) - 1) * N_node)) :
    chunkBlocks k N_node (sampleSystem e).rows = heapBlocks (k := k) (N_node := N_node) e :=
  rfl

private theorem computableInO_chunkRange :
    ∃ D : ℕ, 3 ≤ D ∧ ComputableInOWithOutput
      (fun q : ℕ × ℕ × Dense.System => List.range (2 ^ (q.1 + 1) - 1))
      (encProd encUnary (encProd encNat Dense.encSystem)) (encList encNat)
      (fun q => (encProd encUnary (encProd encNat Dense.encSystem) q).length +
        2 ^ (D * (q.1 + 1)))
      (fun q => (encProd encUnary (encProd encNat Dense.encSystem) q).length +
        2 ^ (D * (q.1 + 1))) := by
  let Q := ℕ × ℕ × Dense.System
  let encQ : Q ↪ List Bool := encProd encUnary (encProd encNat Dense.encSystem)
  have hsucc : ComputableInPolyTime (fun k : ℕ => k + 1) encUnary encUnary := by polytime
  obtain ⟨dSucc, hsucc_o⟩ := polyTime_inO hsucc
  have hrange_pred : ComputableInPolyTime (fun m : ℕ => List.range (m - 1))
      encUnary (encList encNat) :=
    ComputableInPolyTime.range_binary' (by polytime)
  obtain ⟨dRng, hrng_o⟩ := polyTime_inO hrange_pred
  let D := max dSucc (2 * dRng) + 3
  have hk_q := ComputableInOWithOutput.fst encUnary (encProd encNat Dense.encSystem)
  have hraw := hrng_o.comp (ComputableInOWithOutput.unary_two_pow.comp (hsucc_o.comp hk_q))
  refine ⟨D, by omega, (hraw.of_enc_eq fun _ => rfl).mono 10 (fun q => ?_) (fun q => ?_)⟩
  all_goals
    rcases q with ⟨k, N_node, rows⟩
    have h1u : (encUnary k).length = k := by simp [encUnary_apply]
    have h2u : (encUnary (2 ^ (k + 1))).length = 2 ^ (k + 1) := by simp [encUnary_apply]
    have hsuccT : (k + 1) ^ dSucc ≤ 2 ^ (D * (k + 1)) := by
      have h1 : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self (n := k + 1)).le
      have h2 := Nat.pow_le_pow_left h1 dSucc
      rw [← pow_mul, mul_comm] at h2
      exact h2.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (by omega : dSucc ≤ D)))
    have h22_le : 2 ^ (2 * (k + 1)) ≤ 2 ^ (D * (k + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : 2 ≤ D))
    have h2powT : (k + 1 + 1) * 2 ^ (k + 1) ≤ 2 ^ (D * (k + 1)) := by
      have h1 : k + 1 + 1 ≤ 2 ^ (k + 1) := by
        cases k with
        | zero => decide
        | succ k' => have := Nat.lt_two_pow_self (n := k' + 1); rw [pow_succ]; omega
      calc (k + 1 + 1) * 2 ^ (k + 1) ≤ 2 ^ (k + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (2 * (k + 1)) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ (D * (k + 1)) := h22_le
    have hrngT : (2 ^ (k + 1) + 1) ^ dRng ≤ 2 ^ (D * (k + 1)) := by
      have h1 : 2 ^ (k + 1) + 1 ≤ 2 ^ (2 * (k + 1)) := by
        have h2 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
        calc 2 ^ (k + 1) + 1 ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := by omega
          _ = 2 * 2 ^ (k + 1) := (two_mul _).symm
          _ ≤ 2 ^ (k + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ h2
          _ = 2 ^ (2 * (k + 1)) := by rw [← pow_add, two_mul]
      have h2 := Nat.pow_le_pow_left h1 dRng
      rw [← pow_mul] at h2
      exact h2.trans (Nat.pow_le_pow_right (by decide) (by
        have : 2 * dRng ≤ D := by omega
        calc 2 * (k + 1) * dRng = (2 * dRng) * (k + 1) := by ring
          _ ≤ D * (k + 1) := Nat.mul_le_mul_right _ this))
    have h2p_le : 2 ^ (k + 1) ≤ 2 ^ (D * (k + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left (k + 1) (by omega : 0 < D))
    dsimp only [Function.comp_apply, encQ] at *
    rw [h1u, h2u]
    omega

private theorem computableInO_chunkStep :
    ∃ D : ℕ, 1 ≤ D ∧ ComputableInOWithOutput
      (fun p : (ℕ × Dense.System) × ℕ => (p.1.2.drop (p.2 * p.1.1)).take p.1.1)
      (encProd (encProd encNat Dense.encSystem) encNat) Dense.encSystem
      (fun p => (encProd (encProd encNat Dense.encSystem) encNat p).length + (p.1.2.length + 1) *
        (p.2.size + p.1.1.size + p.1.2.length.size + Dense.maxRowWidth p.1.2 + 1) ^ D)
      (fun p => (encProd (encProd encNat Dense.encSystem) encNat p).length + (p.1.2.length + 1) *
        (p.2.size + p.1.1.size + p.1.2.length.size + Dense.maxRowWidth p.1.2 + 1) ^ D) := by
  let P := (ℕ × Dense.System) × ℕ
  let encP : P ↪ List Bool := encProd (encProd encNat Dense.encSystem) encNat
  obtain ⟨dMul, hmul_o⟩ := polyTime_inO ComputableInPolyTime.binary_mul
  obtain ⟨dSl, hsl_o⟩ := computableInO_sliceRows
  let D := max dMul dSl + 1
  have hp1 := ComputableInOWithOutput.fst (encProd encNat Dense.encSystem) encNat
  have hidx := ComputableInOWithOutput.snd (encProd encNat Dense.encSystem) encNat
  have hN := (ComputableInOWithOutput.fst encNat Dense.encSystem).comp_linear hp1
  have hrows := (ComputableInOWithOutput.snd encNat Dense.encSystem).comp_linear hp1
  have hraw := hsl_o.comp (((hmul_o.comp (hidx.prod hN)).prod hN).prod hrows)
  refine ⟨D, by omega, (hraw.of_enc_eq fun _ => rfl).mono (20 * 4 ^ D + 20)
    (fun p => ?_) (fun p => ?_)⟩
  all_goals
    rcases p with ⟨⟨N_node, rows⟩, idx⟩
    set Wp := idx.size + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1
    have hnat (m : ℕ) : (encNat m).length = m.size := by rw [encNat_apply, Nat.size_eq_bits_len]
    have hmul_sz : (idx * N_node).size ≤ idx.size + N_node.size := by
      refine Nat.size_le.mpr ?_
      calc idx * N_node < 2 ^ idx.size * 2 ^ N_node.size :=
            Nat.mul_lt_mul'' (Nat.lt_size_self idx) (Nat.lt_size_self N_node)
        _ = 2 ^ (idx.size + N_node.size) := (pow_add 2 _ _).symm
    have hrowsL : (Dense.encSystem rows).length ≤ (encP ((N_node, rows), idx)).length :=
      (length_snd_le_encProd encNat Dense.encSystem N_node rows).trans
        (length_fst_le_encProd (encProd encNat Dense.encSystem) encNat (N_node, rows) idx)
    have hmulP : ((encProd encNat encNat (idx, N_node)).length + 1) ^ dMul ≤
        4 ^ D * ((rows.length + 1) * Wp ^ D) := by
      have h1 : (encProd encNat encNat (idx, N_node)).length + 1 ≤ 4 * Wp := by
        rw [length_encProd, hnat, hnat]; dsimp only [Wp]; omega
      have h2 := (Nat.pow_le_pow_left h1 dMul).trans
        ((Nat.pow_le_pow_right (by dsimp only [Wp]; omega) (by omega : dMul ≤ D)).trans_eq
          (Nat.mul_pow _ _ _))
      calc _ ≤ 4 ^ D * Wp ^ D := h2
        _ ≤ (rows.length + 1) * (4 ^ D * Wp ^ D) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        _ = 4 ^ D * ((rows.length + 1) * Wp ^ D) := by ring
    have hslIn : (encProd (encProd encNat encNat) Dense.encSystem
        ((idx * N_node, N_node), rows)).length ≤ 6 * Wp + (Dense.encSystem rows).length + 3 := by
      have h1 := length_encProd (encProd encNat encNat) Dense.encSystem
        ((idx * N_node, N_node), rows)
      have h2 := length_encProd encNat encNat (idx * N_node, N_node)
      dsimp only [Wp] at h1 h2 ⊢; rw [hnat, hnat] at h2; omega
    have hslP : (rows.length + 1) * ((idx * N_node).size + N_node.size + rows.length.size +
        Dense.maxRowWidth rows + 1) ^ dSl ≤ 4 ^ D * ((rows.length + 1) * Wp ^ D) := by
      have hbase : (idx * N_node).size + N_node.size + rows.length.size +
          Dense.maxRowWidth rows + 1 ≤ 4 * Wp := by
        dsimp only [Wp]; omega
      have h1 := (Nat.pow_le_pow_left hbase dSl).trans
        ((Nat.pow_le_pow_right (by dsimp only [Wp]; omega) (by omega : dSl ≤ D)).trans_eq
          (Nat.mul_pow _ _ _))
      calc _ ≤ (rows.length + 1) * (4 ^ D * Wp ^ D) := Nat.mul_le_mul_left _ h1
        _ = 4 ^ D * ((rows.length + 1) * Wp ^ D) := by ring
    have hWp_le : Wp ≤ (rows.length + 1) * Wp ^ D :=
      (Nat.le_self_pow (by omega) Wp).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hstep_fin (A B C : ℕ) (hA : A ≤ 10 * (encP ((N_node, rows), idx)).length +
        (2 * C + 10) * B + 10) :
        A ≤ (20 * C + 20) * ((encP ((N_node, rows), idx)).length + B + 1) := by
      have hring : (20 * C + 20) * ((encP ((N_node, rows), idx)).length + B + 1) =
          (20 * C + 20) * (encP ((N_node, rows), idx)).length + (20 * C + 20) * B +
            (20 * C + 20) := by ring
      have h1 : 10 * (encP ((N_node, rows), idx)).length ≤
          (20 * C + 20) * (encP ((N_node, rows), idx)).length := Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * C + 10) * B ≤ (20 * C + 20) * B := Nat.mul_le_mul_right _ (by omega)
      rw [hring]; omega
    dsimp only [Function.comp_apply, encP] at *
    have hring : (2 * 4 ^ D + 10) * ((rows.length + 1) * Wp ^ D) =
        4 ^ D * ((rows.length + 1) * Wp ^ D) + 4 ^ D * ((rows.length + 1) * Wp ^ D) +
          10 * ((rows.length + 1) * Wp ^ D) := by ring
    exact hstep_fin _ _ (4 ^ D) (by rw [hring]; omega)

/-- **Native multi-tape Turing machine complexity of `chunkBlocks`**: splits a flat sample into
`2 ^ (k + 1) - 1` disjoint heap blocks in time linear in `rows.length` times
`poly(2 ^ k, log |rows|, log N_node, maxRowWidth rows)`. -/
theorem computableInO_chunkBlocks :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun q : ℕ × ℕ × Dense.System => chunkBlocks q.1 q.2.1 q.2.2)
      (encProd encUnary (encProd encNat Dense.encSystem)) (encList Dense.encSystem)
      (fun q =>
        (encProd encUnary (encProd encNat Dense.encSystem) q).length +
        2 ^ (D * (q.1 + 1)) +
        2 ^ (2 * (q.1 + 1)) * ((Dense.encSystem q.2.2).length + 1) +
        2 ^ (q.1 + 1) * (q.2.2.length + 1) *
          (q.1 + q.2.1.size + q.2.2.length.size + Dense.maxRowWidth q.2.2 + 1) ^ D)
      (fun q =>
        (encProd encUnary (encProd encNat Dense.encSystem) q).length +
        2 ^ (D * (q.1 + 1)) +
        2 ^ (q.1 + 1) * ((Dense.encSystem q.2.2).length + 1) +
        (q.2.2.length + 1) *
          (q.1 + q.2.1.size + q.2.2.length.size + Dense.maxRowWidth q.2.2 + 1) ^ D) := by
  obtain ⟨dR, hdR, hlist⟩ := computableInO_chunkRange
  obtain ⟨dS, hdS, hstep⟩ := computableInO_chunkStep
  let P := (ℕ × Dense.System) × ℕ
  let encP : P ↪ List Bool := encProd (encProd encNat Dense.encSystem) encNat
  let D := max dR dS
  have hD3 : 3 ≤ D := le_trans hdR (le_max_left _ _)
  have hpar_q := ComputableInOWithOutput.snd encUnary (encProd encNat Dense.encSystem)
  have hmap := ComputableInOWithOutput.mapWith hstep hpar_q hlist
  refine ⟨D, (hmap.of_enc_eq fun _ => rfl).mono (20 * 2 ^ D + 40) (fun q => ?_) (fun q => ?_)⟩
  all_goals
    rcases q with ⟨k, N_node, rows⟩
    dsimp only [Function.comp_apply, chunkBlocks]
    set E := (encProd encUnary (encProd encNat Dense.encSystem) (k, N_node, rows)).length
    set M := 2 ^ (k + 1) - 1
    set W := k + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1
    set P2 := 2 ^ (D * (k + 1))
    set R1 := (Dense.encSystem rows).length + 1
    set X := (rows.length + 1) * W ^ D
    have hR_P2 : 2 ^ (dR * (k + 1)) ≤ P2 :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _))
    have hM_le : M ≤ 2 ^ (k + 1) := Nat.sub_le _ _
    have hM1_le : M + 1 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; dsimp only [M]; omega
    have hnat (m : ℕ) : (encNat m).length = m.size := by rw [encNat_apply, Nat.size_eq_bits_len]
    have hparL : (encProd encNat Dense.encSystem (N_node, rows)).length ≤ E :=
      length_snd_le_encProd encUnary (encProd encNat Dense.encSystem) k (N_node, rows)
    have hrngL : (encList encNat (List.range M)).length ≤ 4 * 2 ^ (2 * (k + 1)) := by
      have h1 : (encList encNat (List.range M)).length ≤ 2 ^ (k + 1) * (2 * (k + 1) + 1) := by
        refine length_encList_le_mul encNat (by simp [M]) fun i hi => ?_
        rw [hnat]; exact Nat.size_le.mpr ((List.mem_range.mp hi).trans_le hM_le)
      have h2 : 2 * (k + 1) + 1 ≤ 4 * 2 ^ (k + 1) := by
        have := Nat.lt_two_pow_self (n := k + 1); omega
      calc _ ≤ 2 ^ (k + 1) * (4 * 2 ^ (k + 1)) := h1.trans (Nat.mul_le_mul_left _ h2)
        _ = 4 * 2 ^ (2 * (k + 1)) := by rw [two_mul, pow_add]; ring
    have houtL : (encList Dense.encSystem ((List.range M).map fun idx =>
        (rows.drop (idx * N_node)).take N_node)).length ≤
        2 * (2 ^ (k + 1) * R1) := by
      have h1 : (encList Dense.encSystem ((List.range M).map fun idx =>
          (rows.drop (idx * N_node)).take N_node)).length ≤
          2 ^ (k + 1) * (2 * (Dense.encSystem rows).length + 1) := by
        refine length_encList_le_mul Dense.encSystem (by simp [M]) fun blk hblk => ?_
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hblk
        exact (length_encList_take_le Dense.encRow _ _).trans
          (length_encList_drop_le Dense.encRow _ _)
      have h2 : 2 * (2 ^ (k + 1) * R1) = 2 ^ (k + 1) * (2 * (Dense.encSystem rows).length + 2) := by
        dsimp only [R1]; ring
      rw [h2]; exact h1.trans (Nat.mul_le_mul_left _ (by omega))
    have hE_le : E ≤ 4 * W + (Dense.encSystem rows).length + 2 := by
      have h1 := length_encProd encUnary (encProd encNat Dense.encSystem) (k, N_node, rows)
      have h2 := length_encProd encNat Dense.encSystem (N_node, rows)
      have h1u : (encUnary k).length = k := by simp [encUnary_apply]
      dsimp only [E, W] at h1 h2 ⊢
      rw [h1u] at h1
      rw [hnat] at h2
      omega
    have hW_X : W ≤ X :=
      (Nat.le_self_pow (by omega : D ≠ 0) W).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hstepM : listMax (fun idx =>
        (encProd (encProd encNat Dense.encSystem) encNat ((N_node, rows), idx)).length +
        (rows.length + 1) *
          (idx.size + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1) ^ dS)
        (List.range M) ≤
        2 * (Dense.encSystem rows).length + (2 ^ D + 10) * X + 10 := by
      refine listMax_le fun idx hidx => ?_
      have hisz : idx.size ≤ k + 1 := Nat.size_le.mpr ((List.mem_range.mp hidx).trans_le hM_le)
      have hP : (encProd (encProd encNat Dense.encSystem) encNat ((N_node, rows), idx)).length ≤
          2 * E + W + 2 := by
        rw [length_encProd, hnat]; dsimp only [W] at *; omega
      have hbase : idx.size + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1 ≤
          2 * W := by
        dsimp only [W]; omega
      have hpow : (idx.size + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1) ^ dS ≤
          2 ^ D * W ^ D :=
        (Nat.pow_le_pow_left hbase dS).trans
          ((Nat.pow_le_pow_right (by dsimp only [W]; omega) (le_max_right dR dS)).trans_eq
            (Nat.mul_pow _ _ _))
      have hmul : (rows.length + 1) *
            (idx.size + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1) ^ dS ≤
          2 ^ D * X := by
        calc (rows.length + 1) *
              (idx.size + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1) ^ dS
            ≤ (rows.length + 1) * (2 ^ D * W ^ D) := Nat.mul_le_mul_left _ hpow
          _ = 2 ^ D * X := by dsimp only [X]; ring
      have hring : (2 ^ D + 10) * X = 2 ^ D * X + 10 * X := by ring
      rw [hring]; omega
    have h2p_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have h22_le : 2 ^ (2 * (k + 1)) ≤ P2 :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : 2 ≤ D))
    have h23_le : 2 ^ (k + 1) * 2 ^ (2 * (k + 1)) ≤ P2 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide)
        (calc k + 1 + 2 * (k + 1) = 3 * (k + 1) := by ring
          _ ≤ D * (k + 1) := Nat.mul_le_mul_right _ hD3)
    have h2p_P2 : 2 ^ (k + 1) ≤ P2 :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left (k + 1) (by omega : 0 < D))
    have hR_le : (Dense.encSystem rows).length ≤ 2 ^ (k + 1) * R1 :=
      (Nat.le_mul_of_pos_left _ h2p_pos).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ (Dense.encSystem rows).length))
  · rw [List.length_range]
    have hinner : (encProd encNat Dense.encSystem (N_node, rows)).length +
        (encList encNat (List.range M)).length +
        (encList Dense.encSystem ((List.range M).map fun idx =>
          (rows.drop (idx * N_node)).take N_node)).length +
        listMax (fun idx =>
          (encProd (encProd encNat Dense.encSystem) encNat ((N_node, rows), idx)).length +
          (rows.length + 1) *
            (idx.size + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1) ^ dS)
          (List.range M) ≤
        4 * 2 ^ (2 * (k + 1)) + 6 * (2 ^ (k + 1) * R1) + (2 ^ D + 15) * X + 15 := by
      have hring : (2 ^ D + 15) * X = (2 ^ D + 10) * X + 5 * X := by ring
      rw [hring]; omega
    have hmul : (M + 1) * (4 * 2 ^ (2 * (k + 1)) + 6 * (2 ^ (k + 1) * R1) +
        (2 ^ D + 15) * X + 15) ≤
        20 * P2 + 6 * (2 ^ (2 * (k + 1)) * R1) + (2 ^ D + 15) * (2 ^ (k + 1) * X) := by
      have h1 := Nat.mul_le_mul_right
        (4 * 2 ^ (2 * (k + 1)) + 6 * (2 ^ (k + 1) * R1) + (2 ^ D + 15) * X + 15) hM1_le
      have h2 : 2 ^ (k + 1) * (4 * 2 ^ (2 * (k + 1)) + 6 * (2 ^ (k + 1) * R1) +
          (2 ^ D + 15) * X + 15) =
          4 * (2 ^ (k + 1) * 2 ^ (2 * (k + 1))) + 6 * ((2 ^ (k + 1) * 2 ^ (k + 1)) * R1) +
            (2 ^ D + 15) * (2 ^ (k + 1) * X) + 15 * 2 ^ (k + 1) := by ring
      have hsq : 2 ^ (k + 1) * 2 ^ (k + 1) = 2 ^ (2 * (k + 1)) := by rw [← pow_add, two_mul]
      rw [h2, hsq] at h1; omega
    have hprod := (Nat.mul_le_mul_left (M + 1) hinner).trans hmul
    have hfin (A C : ℕ) (hA : A ≤ 4 * E + 25 * P2 + 6 * (2 ^ (2 * (k + 1)) * R1) +
        (C + 15) * (2 ^ (k + 1) * X)) :
        A ≤ (20 * C + 40) * (E + P2 + 2 ^ (2 * (k + 1)) * R1 + 2 ^ (k + 1) * X + 1) := by
      have hring : (20 * C + 40) * (E + P2 + 2 ^ (2 * (k + 1)) * R1 + 2 ^ (k + 1) * X + 1) =
          (20 * C + 40) * E + (20 * C + 40) * P2 + (20 * C + 40) * (2 ^ (2 * (k + 1)) * R1) +
            (20 * C + 40) * (2 ^ (k + 1) * X) + (20 * C + 40) := by ring
      have h1 : 4 * E ≤ (20 * C + 40) * E := Nat.mul_le_mul_right _ (by omega)
      have h2 : 25 * P2 ≤ (20 * C + 40) * P2 := Nat.mul_le_mul_right _ (by omega)
      have h3 : 6 * (2 ^ (2 * (k + 1)) * R1) ≤ (20 * C + 40) * (2 ^ (2 * (k + 1)) * R1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : (C + 15) * (2 ^ (k + 1) * X) ≤ (20 * C + 40) * (2 ^ (k + 1) * X) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hring]; omega
    have hX_mul : 2 ^ (k + 1) * (rows.length + 1) * W ^ D = 2 ^ (k + 1) * X := by
      dsimp only [X]; ring
    rw [hX_mul]; exact hfin _ (2 ^ D) (by omega)
  · have hfin (A C : ℕ) (hA : A ≤ 5 * E + 10 * P2 + 6 * (2 ^ (k + 1) * R1) +
        (C + 10) * X + 15) :
        A ≤ (20 * C + 40) * (E + P2 + 2 ^ (k + 1) * R1 + X + 1) := by
      have hring : (20 * C + 40) * (E + P2 + 2 ^ (k + 1) * R1 + X + 1) =
          (20 * C + 40) * E + (20 * C + 40) * P2 + (20 * C + 40) * (2 ^ (k + 1) * R1) +
            (20 * C + 40) * X + (20 * C + 40) := by ring
      have h1 : 5 * E ≤ (20 * C + 40) * E := Nat.mul_le_mul_right _ (by omega)
      have h2 : 10 * P2 ≤ (20 * C + 40) * P2 := Nat.mul_le_mul_right _ (by omega)
      have h3 : 6 * (2 ^ (k + 1) * R1) ≤ (20 * C + 40) * (2 ^ (k + 1) * R1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : (C + 10) * X ≤ (20 * C + 40) * X := Nat.mul_le_mul_right _ (by omega)
      rw [hring]; omega
    exact hfin _ (2 ^ D) (by omega)

/-! ### Section 3: Branch 1 (`mosFourierFind`) -/

/-- Encoding for a single MOS branch input `(n, k, rows)`. -/
abbrev encBranchIn : (ℕ × ℕ × Dense.System) ↪ List Bool :=
  encProd encUnary (encProd encUnary Dense.encSystem)

open ComputableInPolyTime in
private theorem computableInPolyTime_mosFourierStep :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × Dense.System) × List Bool =>
        if mosFourierHit p.1.2.1 p.1.2.2 p.2 then [p.2.idxOf true] else [])
      (encProd encBranchIn encBits) (encList encNat) := by
  let e := encProd encBranchIn encBits
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ × Dense.System) × List Bool => p.1.2.1)
      e encUnary := by
    unfold e encBranchIn; polytime
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ × Dense.System) × List Bool => p.1.2.2.length)
      e encUnary := by
    unfold e encBranchIn; polytime
  have hr : ComputableInPolyTime
      (fun p : (ℕ × ℕ × Dense.System) × List Bool =>
        coefficientTally (p.2, p.1.2.2.map fun r => (r.coeffs, r.rhs))) e encUnary := by
    unfold e encBranchIn coefficientTally
    simp only [List.map_map, Function.comp_def]
    polytime
  have hm_bin := unary_to_binary.comp hm
  have hm_int := intBin_natCast_unary.comp hm
  have hr_int := intBin_natCast_unary.comp hr
  have hdiff := intBin_sub' hm_int (intBin_mul' (const (2 : ℤ)) hr_int)
  have habs := intBin_natAbs.comp hdiff
  have hpow := binary_two_pow.comp hk
  have hprod := binary_mul.comp (hpow.prod habs)
  have hle : ComputableInPolyTime
      (fun p : (ℕ × ℕ × Dense.System) × List Bool =>
        decide (p.1.2.2.length ≤ 2 ^ p.1.2.1 *
          ((p.1.2.2.length : ℤ) - 2 *
            (coefficientTally (p.2, p.1.2.2.map fun r => (r.coeffs, r.rhs)) : ℤ)).natAbs))
      e encBool :=
    binary_le' hm_bin hprod
  have hpos : ComputableInPolyTime
      (fun p : (ℕ × ℕ × Dense.System) × List Bool => decide (0 < p.1.2.2.length)) e encBool :=
    binary_lt' (const (0 : ℕ)) hm_bin
  have hw_list : ComputableInPolyTime (fun p : (ℕ × ℕ × Dense.System) × List Bool => p.2)
      e (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (snd encBranchIn encBits)
  have hcont : ComputableInPolyTime
      (fun p : (ℕ × ℕ × Dense.System) × List Bool => p.2.contains true) e encBool := by
    have := containsTrue_linear.inO_one.computableInPolyTime .self .self
    exact this.comp (snd encBranchIn encBits)
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × ℕ × Dense.System) × List Bool => mosFourierHit p.1.2.1 p.1.2.2 p.2)
      e encBool := by
    unfold mosFourierHit
    polytime
  have hidx : ComputableInPolyTime
      (fun p : (ℕ × ℕ × Dense.System) × List Bool => [p.2.idxOf true]) e (encList encNat) :=
    (unary_to_binary.comp (idxOfWithInput_beq hw_list (const true))).cons' (const [])
  exact ite' hcond hidx (const [])

/-- **Native multi-tape Turing machine complexity of `mosFourierFind`** (Branch 1 of Theorem 6.36):
scans all masks of degree at most `mosDegree k = ⌈3k/4⌉` in time and space
`O((n + 1) ^ ⌈3k/4⌉ * (|enc(n, k, rows)| + (k + 1) * (n + 1) + 1) ^ D)`. -/
theorem computableInO_mosFourierFind :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun q : ℕ × ℕ × Dense.System => mosFourierFind q.1 q.2.1 q.2.2)
      encBranchIn (encSilentOption encNat)
      (fun q => (q.1 + 1) ^ mosDegree q.2.1 *
        ((encBranchIn q).length + (q.2.1 + 1) * (q.1 + 1) + 1) ^ D)
      (fun q => (q.1 + 1) ^ mosDegree q.2.1 *
        ((encBranchIn q).length + (q.2.1 + 1) * (q.1 + 1) + 1) ^ D) := by
  have hdim : ComputableInPolyTime (fun q : ℕ × ℕ × Dense.System => q.1) encBranchIn encUnary := by
    unfold encBranchIn; polytime
  have hdeg : ComputableInPolyTime (fun q : ℕ × ℕ × Dense.System => mosDegree q.2.1)
      encBranchIn encUnary := by
    unfold mosDegree encBranchIn
    have hk : ComputableInPolyTime (fun q : ℕ × ℕ × Dense.System => q.2.1)
        encBranchIn encUnary := by
      polytime
    have hdiv : ComputableInPolyTime (fun q : ℕ × ℕ × Dense.System => q.2.1 / 4)
        encBranchIn encUnary :=
      (ComputableInPolyTime.unary_div_const 4).comp hk
    exact ComputableInPolyTime.unary_sub.comp (hk.prod hdiv)
  obtain ⟨d, hd⟩ := computableInO_exactMasks_flatMap hdim hdeg computableInPolyTime_mosFourierStep
  have hfind := (ComputableInOWithOutput.head? (encB := encNat)).comp hd
  refine ⟨d + 2, (hfind.of_enc_eq fun _ => rfl).mono 40 (fun q => ?_) (fun q => ?_)⟩
  all_goals
    set N := (q.1 + 1) ^ mosDegree q.2.1
    set B := (encBranchIn q).length + (q.2.1 + 1) * (q.1 + 1) + 1
    have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hB_pos : 1 ≤ B := by dsimp only [B]; omega
    have hdeg_le : mosDegree q.2.1 ≤ q.2.1 := Nat.sub_le _ _
    have hW1_le : (encBranchIn q).length + (mosDegree q.2.1 + 1) * (q.1 + 1) + 1 ≤ B := by
      have : (mosDegree q.2.1 + 1) * (q.1 + 1) ≤ (q.2.1 + 1) * (q.1 + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hdeg_le 1)
      dsimp only [B]; omega
    have hbox : linearPolyBox 0 N ((encBranchIn q).length + (mosDegree q.2.1 + 1) * (q.1 + 1)) d ≤
        2 * (N * B ^ (d + 2)) := by
      unfold linearPolyBox
      rw [zero_add]
      have hp1 : ((encBranchIn q).length + (mosDegree q.2.1 + 1) * (q.1 + 1) + 1) ^ d ≤
          B ^ (d + 2) :=
        (Nat.pow_le_pow_left hW1_le d).trans (Nat.pow_le_pow_right hB_pos (by omega))
      calc (N + 1) * ((encBranchIn q).length + (mosDegree q.2.1 + 1) * (q.1 + 1) + 1) ^ d
          ≤ (2 * N) * B ^ (d + 2) := Nat.mul_le_mul (by omega) hp1
        _ = 2 * (N * B ^ (d + 2)) := by ring
    have hhits_len : (mosFourierHits q.1 q.2.1 q.2.2).length ≤ N := by
      have hfm : ∀ l : List (List Bool),
          (l.flatMap fun w => if mosFourierHit q.2.1 q.2.2 w then [w.idxOf true] else []).length ≤
            l.length := by
        intro l; induction l with
        | nil => simp
        | cons w t ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
      exact (hfm _).trans (length_exactMasks_le _ _)
    have hhits_enc : (encList encNat (mosFourierHits q.1 q.2.1 q.2.2)).length ≤
        3 * (N * B ^ (d + 2)) := by
      have h1 : (encList encNat (mosFourierHits q.1 q.2.1 q.2.2)).length ≤ N * (2 * B + 1) := by
        refine length_encList_le_mul encNat hhits_len fun idx hidx => ?_
        obtain ⟨w, hw, hmem⟩ := List.mem_flatMap.mp hidx
        split_ifs at hmem with hc
        · simp only [List.mem_singleton] at hmem
          subst hmem
          have hlt : w.idxOf true ≤ q.1 := by
            have hwlen := length_of_mem_exactMasks' hw
            exact (List.idxOf_le_length).trans hwlen.le
          have hns := (length_encNat_le_self (w.idxOf true)).trans hlt
          have hq1B : q.1 ≤ B := by
            have : q.1 + 1 ≤ (q.2.1 + 1) * (q.1 + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            dsimp only [B]; omega
          omega
        · simp at hmem
      have h2 : 2 * B + 1 ≤ 3 * B ^ (d + 2) := by
        have : B ≤ B ^ (d + 2) := Nat.le_self_pow (by omega) B
        omega
      calc (encList encNat (mosFourierHits q.1 q.2.1 q.2.2)).length
          ≤ N * (2 * B + 1) := h1
        _ ≤ N * (3 * B ^ (d + 2)) := Nat.mul_le_mul_left N h2
        _ = 3 * (N * B ^ (d + 2)) := by ring
    have hdef : (encNat default).length = 0 := by rfl
    have hNB_pos : 1 ≤ N * B ^ (d + 2) := Nat.mul_pos hN_pos (Nat.one_le_pow _ _ hB_pos)
    dsimp only [Function.comp_apply, mosFourierHits] at hhits_enc ⊢
    rw [hdef]
    omega

/-! ### Section 4: Branch 2 (`mosF2Find`) -/

private theorem computableInO_exactMasks_mosF2 :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun p : ℕ × ℕ => exactMasks p.1 (mosF2Degree p.2))
      (encProd encUnary encUnary) (encList encBits)
      (fun p => (p.1 + 1) ^ mosF2Degree p.2 * (p.1 + p.2 + 1) ^ D)
      (fun p => (p.1 + 1) ^ mosF2Degree p.2 * (p.1 + p.2 + 1) ^ D) := by
  let e : (ℕ × ℕ) ↪ List Bool := encProd encUnary encUnary
  have hdim : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) e encUnary := by unfold e; polytime
  have hdeg : ComputableInPolyTime (fun p : ℕ × ℕ => mosF2Degree p.2) e encUnary := by
    unfold mosF2Degree e
    have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encProd encUnary encUnary) encUnary := by
      polytime
    exact (ComputableInPolyTime.unary_div_const 4).comp hk
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => [q.2])
      (encProd e encBits) (encList encBits) :=
    (ComputableInPolyTime.snd e encBits).cons' (ComputableInPolyTime.const [])
  obtain ⟨d, hd⟩ := computableInO_exactMasks_flatMap hdim hdeg hstep
  have heq : ∀ p : ℕ × ℕ, (exactMasks p.1 (mosF2Degree p.2)).flatMap (fun w => [w]) =
      exactMasks p.1 (mosF2Degree p.2) := fun _ => by simp
  refine ⟨2 * d + 2, (hd.of_enc_eq fun p => congrArg (encList encBits) (heq p).symm).mono
    (2 * 6 ^ d + 1) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    set N := (p.1 + 1) ^ mosF2Degree p.2
    set B := p.1 + p.2 + 1
    have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hB_pos : 1 ≤ B := by dsimp only [B]; omega
    have hE : (e p).length = 2 * p.1 + 1 + p.2 := by
      dsimp only [e]; rw [length_encProd]; simp [encUnary_apply]
    have hdeg_le : mosF2Degree p.2 ≤ p.2 := Nat.div_le_self _ _
    have hW : (e p).length + (mosF2Degree p.2 + 1) * (p.1 + 1) + 1 ≤ 6 * B ^ 2 := by
      have h1 : (mosF2Degree p.2 + 1) * (p.1 + 1) ≤ B ^ 2 := by
        have ha : mosF2Degree p.2 + 1 ≤ B := by dsimp only [B]; omega
        have hb : p.1 + 1 ≤ B := by dsimp only [B]; omega
        calc (mosF2Degree p.2 + 1) * (p.1 + 1) ≤ B * B := Nat.mul_le_mul ha hb
          _ = B ^ 2 := (sq B).symm
      have h2 : B ≤ B ^ 2 := Nat.le_self_pow (by decide) B
      dsimp only [B] at *; omega
    unfold linearPolyBox
    rw [zero_add]
    have hpow : ((e p).length + (mosF2Degree p.2 + 1) * (p.1 + 1) + 1) ^ d ≤
        6 ^ d * B ^ (2 * d + 2) := by
      have h1 := (Nat.pow_le_pow_left hW d).trans_eq (by rw [Nat.mul_pow, ← pow_mul])
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_pos (by omega)))
    have hmul : (N + 1) * ((e p).length + (mosF2Degree p.2 + 1) * (p.1 + 1) + 1) ^ d ≤
        (2 * 6 ^ d) * (N * B ^ (2 * d + 2)) := by
      calc (N + 1) * _ ^ d ≤ (2 * N) * (6 ^ d * B ^ (2 * d + 2)) :=
            Nat.mul_le_mul (by omega) hpow
        _ = (2 * 6 ^ d) * (N * B ^ (2 * d + 2)) := by ring
    have hC : (2 * 6 ^ d) * (N * B ^ (2 * d + 2)) ≤
        (2 * 6 ^ d + 1) * (N * B ^ (2 * d + 2) + 1) :=
      (Nat.mul_le_mul_right _ (by omega : 2 * 6 ^ d ≤ 2 * 6 ^ d + 1)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _))
    exact hmul.trans hC

open ComputableInPolyTime in
private theorem computableInPolyTime_listAllMask :
    ComputableInPolyTime (fun p : Dense.Row × List Bool => listAllMask p.2 p.1.coeffs)
      (encProd Dense.encRow encBits) encBool := by
  let e := encProd Dense.encRow encBits
  have hw : ComputableInPolyTime (fun p : Dense.Row × List Bool => p.2) e (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (snd Dense.encRow encBits)
  have hx : ComputableInPolyTime (fun p : Dense.Row × List Bool => p.1.coeffs) e
      (encList encBool) := by
    have h1 : ComputableInPolyTime (fun p : Dense.Row × List Bool => p.1.coeffs) e encBits := by
      unfold e; polytime
    exact (bits_encList_polyTime encBool).1.comp h1
  unfold listAllMask
  polytime

private theorem computableInO_f2MonomialRow :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun q : List (List Bool) × Dense.Row =>
        Dense.Row.mk (q.1.map fun w => listAllMask w q.2.coeffs) q.2.rhs)
      (encProd (encList encBits) Dense.encRow) Dense.encRow
      (fun q => (encProd (encList encBits) Dense.encRow q).length +
        (q.1.length + 1) * ((Dense.encRow q.2).length + listMax List.length q.1 + 1) ^ d)
      (fun q => (encProd (encList encBits) Dense.encRow q).length +
        (q.1.length + 1) * ((Dense.encRow q.2).length + listMax List.length q.1 + 1) ^ d) := by
  obtain ⟨d, hmap⟩ := computableInO_streamMapWith
    (fun p : Dense.Row × List Bool => listAllMask p.2 p.1.coeffs) computableInPolyTime_listAllMask
  let e := encProd (encList encBits) Dense.encRow
  have hmasks := ComputableInOWithOutput.fst (encList encBits) Dense.encRow
  have hrow := ComputableInOWithOutput.snd (encList encBits) Dense.encRow
  have hcoeffs := ComputableInDegree.listToBits.inO_one.comp_linear (hmap.comp (hrow.prod hmasks))
  have hrhs := (ComputableInOWithOutput.snd encBits encBool).comp_linear
    (hrow.of_enc_eq (encOut := encProd encBits encBool) fun _ => rfl)
  refine ⟨d + 1, ((hcoeffs.prod hrhs).of_enc_eq (encOut := Dense.encRow) fun _ => rfl).mono 12
    (fun q => ?_) (fun q => ?_)⟩
  all_goals
    rcases q with ⟨masks, r⟩
    have hE1 : (encProd Dense.encRow (encList encBits) (r, masks)).length ≤
        2 * (encProd (encList encBits) Dense.encRow (masks, r)).length + 1 := by
      have h1 := length_encProd (encList encBits) Dense.encRow (masks, r)
      have h2 := length_encProd Dense.encRow (encList encBits) (r, masks)
      dsimp only at h1 h2; omega
    have hpow : ((Dense.encRow r).length + listMax List.length masks + 1) ^ d ≤
        ((Dense.encRow r).length + listMax List.length masks + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
    have hmul := Nat.mul_le_mul_left (masks.length + 1) hpow
    have hmax : listMax (fun a => (encBits a).length) masks = listMax List.length masks := rfl
    dsimp only [Function.comp_apply] at *
    rw [hmax]
    omega

/-- **Native multi-tape Turing machine complexity of `f2MonomialSystem`**. -/
theorem computableInO_f2MonomialSystem :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun q : List (List Bool) × Dense.System => f2MonomialSystem q.1 q.2)
      (encProd (encList encBits) Dense.encSystem) Dense.encSystem
      (fun q => (encProd (encList encBits) Dense.encSystem q).length +
        (q.2.length + 1) *
          ((encList encBits q.1).length + (Dense.encSystem q.2).length +
            q.2.length * (q.1.length + 1) +
            (q.1.length + 1) * (Dense.maxRowWidth q.2 + listMax List.length q.1 + 1) ^ D))
      (fun q => (encProd (encList encBits) Dense.encSystem q).length +
        (q.2.length + 1) * (q.1.length + 1) +
        (q.1.length + 1) * (Dense.maxRowWidth q.2 + listMax List.length q.1 + 1) ^ D) := by
  obtain ⟨d, hrow⟩ := computableInO_f2MonomialRow
  have hmap := ComputableInOWithOutput.mapWith hrow
    (ComputableInOWithOutput.fst (encList encBits) Dense.encSystem)
    (ComputableInOWithOutput.snd (encList encBits) Dense.encSystem)
  let D := d + 1
  refine ⟨D, (hmap.of_enc_eq fun _ => rfl).mono (20 * (3 ^ D + 12)) (fun q => ?_) (fun q => ?_)⟩
  all_goals
    rcases q with ⟨masks, rows⟩
    set E := (encProd (encList encBits) Dense.encSystem (masks, rows)).length
    set W := Dense.maxRowWidth rows + listMax List.length masks + 1
    have hM_le : (encList encBits masks).length ≤ E :=
      length_fst_le_encProd (encList encBits) Dense.encSystem masks rows
    have hR_le : (Dense.encSystem rows).length ≤ E :=
      length_snd_le_encProd (encList encBits) Dense.encSystem masks rows
    have houtL : (Dense.encSystem (f2MonomialSystem masks rows)).length ≤
        6 * (rows.length * (masks.length + 1)) := by
      have h1 : (Dense.encSystem (f2MonomialSystem masks rows)).length ≤
          rows.length * (2 * (2 * masks.length + 2) + 1) := by
        refine length_encList_le_mul Dense.encRow (by simp [f2MonomialSystem]) fun r hr => ?_
        obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
        have hl : (Dense.encRow ⟨masks.map fun w => listAllMask w r₀.coeffs, r₀.rhs⟩).length =
            2 * masks.length + 2 := by
          change (encProd encBits encBool
            (masks.map fun w => listAllMask w r₀.coeffs, r₀.rhs)).length = _
          rw [length_encProd]; dsimp only; simp [encBits_apply, encBool]
        omega
      calc _ ≤ rows.length * (2 * (2 * masks.length + 2) + 1) := h1
        _ ≤ rows.length * (6 * (masks.length + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (rows.length * (masks.length + 1)) := by ring
    have hstepMax : listMax (fun r =>
        (encProd (encList encBits) Dense.encRow (masks, r)).length +
          (masks.length + 1) * ((Dense.encRow r).length + listMax List.length masks + 1) ^ d) rows ≤
        2 * (encList encBits masks).length + (3 ^ D + 2) * ((masks.length + 1) * W ^ D) + 10 := by
      refine listMax_le fun r hr => ?_
      have hrW : (Dense.encRow r).length ≤ 2 * Dense.maxRowWidth rows + 2 :=
        Dense.length_encRow_le_of_mem hr
      have hP : (encProd (encList encBits) Dense.encRow (masks, r)).length ≤
          2 * (encList encBits masks).length + 2 * W + 1 := by
        rw [length_encProd]; dsimp only [W]; omega
      have hbase : (Dense.encRow r).length + listMax List.length masks + 1 ≤ 3 * W := by
        dsimp only [W]; omega
      have hpow : ((Dense.encRow r).length + listMax List.length masks + 1) ^ d ≤
          3 ^ D * W ^ D :=
        (Nat.pow_le_pow_left hbase d).trans
          ((Nat.pow_le_pow_right (by dsimp only [W]; omega) (by omega : d ≤ D)).trans_eq
            (Nat.mul_pow _ _ _))
      have hmul : (masks.length + 1) *
            ((Dense.encRow r).length + listMax List.length masks + 1) ^ d ≤
          3 ^ D * ((masks.length + 1) * W ^ D) := by
        calc (masks.length + 1) * ((Dense.encRow r).length + listMax List.length masks + 1) ^ d
            ≤ (masks.length + 1) * (3 ^ D * W ^ D) := Nat.mul_le_mul_left _ hpow
          _ = 3 ^ D * ((masks.length + 1) * W ^ D) := by ring
      have hW_le : W ≤ (masks.length + 1) * W ^ D :=
        (Nat.le_self_pow (by omega) W).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have h2W : 2 * W ≤ 2 * ((masks.length + 1) * W ^ D) := Nat.mul_le_mul_left 2 hW_le
      have hring : (3 ^ D + 2) * ((masks.length + 1) * W ^ D) =
          3 ^ D * ((masks.length + 1) * W ^ D) + 2 * ((masks.length + 1) * W ^ D) := by ring
      rw [hring]; omega
    have hmul_pos : 1 ≤ (masks.length + 1) * W ^ D :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (by dsimp only [W]; omega))
    dsimp only [Function.comp_apply, f2MonomialSystem, Dense.encSystem] at hR_le houtL ⊢
  · have hinner : (encList encBits masks).length + (encList Dense.encRow rows).length +
        (encList Dense.encRow (rows.map fun r =>
          ⟨masks.map fun w => listAllMask w r.coeffs, r.rhs⟩)).length +
        listMax (fun r => (encProd (encList encBits) Dense.encRow (masks, r)).length +
          (masks.length + 1) * ((Dense.encRow r).length + listMax List.length masks + 1) ^ d)
          rows ≤
        3 * (encList encBits masks).length + (encList Dense.encRow rows).length +
          6 * (rows.length * (masks.length + 1)) +
          (3 ^ D + 12) * ((masks.length + 1) * W ^ D) := by
      have hring : (3 ^ D + 12) * ((masks.length + 1) * W ^ D) =
          (3 ^ D + 2) * ((masks.length + 1) * W ^ D) + 10 * ((masks.length + 1) * W ^ D) := by ring
      rw [hring]; omega
    have hprod := Nat.mul_le_mul_left (rows.length + 1) hinner
    have hmain (A C : ℕ) (hA : A ≤ (rows.length + 1) *
        (3 * (encList encBits masks).length + (encList Dense.encRow rows).length +
          6 * (rows.length * (masks.length + 1)) + (C + 12) * ((masks.length + 1) * W ^ D))) :
        E + E + E + A ≤ (20 * (C + 12)) * (E + (rows.length + 1) *
          ((encList encBits masks).length + (encList Dense.encRow rows).length +
            rows.length * (masks.length + 1) + (masks.length + 1) * W ^ D) + 1) := by
      have h1 : (rows.length + 1) *
          (3 * (encList encBits masks).length + (encList Dense.encRow rows).length +
            6 * (rows.length * (masks.length + 1)) + (C + 12) * ((masks.length + 1) * W ^ D)) ≤
          (C + 12) * ((rows.length + 1) * ((encList encBits masks).length +
            (encList Dense.encRow rows).length + rows.length * (masks.length + 1) +
            (masks.length + 1) * W ^ D)) := by
        have : (C + 12) * ((rows.length + 1) * ((encList encBits masks).length +
            (encList Dense.encRow rows).length + rows.length * (masks.length + 1) +
            (masks.length + 1) * W ^ D)) =
          (rows.length + 1) * ((C + 12) * (encList encBits masks).length +
            (C + 12) * (encList Dense.encRow rows).length +
            (C + 12) * (rows.length * (masks.length + 1)) +
            (C + 12) * ((masks.length + 1) * W ^ D)) := by ring
        rw [this]
        refine Nat.mul_le_mul_left _ ?_
        have h1a : 3 * (encList encBits masks).length ≤
            (C + 12) * (encList encBits masks).length := Nat.mul_le_mul_right _ (by omega)
        have h1b : (encList Dense.encRow rows).length ≤
            (C + 12) * (encList Dense.encRow rows).length :=
          Nat.le_mul_of_pos_left _ (by omega : 0 < C + 12)
        have h1c : 6 * (rows.length * (masks.length + 1)) ≤
            (C + 12) * (rows.length * (masks.length + 1)) := Nat.mul_le_mul_right _ (by omega)
        omega
      have h2 : (20 * (C + 12)) * (E + (rows.length + 1) *
            ((encList encBits masks).length + (encList Dense.encRow rows).length +
              rows.length * (masks.length + 1) + (masks.length + 1) * W ^ D) + 1) =
          (20 * C + 240) * E + (20 * C + 240) * ((rows.length + 1) *
            ((encList encBits masks).length + (encList Dense.encRow rows).length +
              rows.length * (masks.length + 1) + (masks.length + 1) * W ^ D)) +
            (20 * C + 240) := by ring
      have h3 : 3 * E ≤ (20 * C + 240) * E := Nat.mul_le_mul_right _ (by omega)
      have h4 : (C + 12) * ((rows.length + 1) * ((encList encBits masks).length +
            (encList Dense.encRow rows).length + rows.length * (masks.length + 1) +
            (masks.length + 1) * W ^ D)) ≤
          (20 * C + 240) * ((rows.length + 1) * ((encList encBits masks).length +
            (encList Dense.encRow rows).length + rows.length * (masks.length + 1) +
            (masks.length + 1) * W ^ D)) := Nat.mul_le_mul_right _ (by omega)
      rw [h2]; omega
    exact hmain _ (3 ^ D) hprod
  · have hrm : rows.length * (masks.length + 1) ≤ (rows.length + 1) * (masks.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hmain (A C : ℕ) (hA : A ≤ 10 * E + 6 * ((rows.length + 1) * (masks.length + 1)) +
        (C + 2) * ((masks.length + 1) * W ^ D) + 20) :
        A ≤ (20 * (C + 12)) * (E + (rows.length + 1) * (masks.length + 1) +
          (masks.length + 1) * W ^ D + 1) := by
      have h2 : (20 * (C + 12)) * (E + (rows.length + 1) * (masks.length + 1) +
            (masks.length + 1) * W ^ D + 1) =
          (20 * C + 240) * E + (20 * C + 240) * ((rows.length + 1) * (masks.length + 1)) +
            (20 * C + 240) * ((masks.length + 1) * W ^ D) + (20 * C + 240) := by ring
      have ha : 10 * E ≤ (20 * C + 240) * E := Nat.mul_le_mul_right _ (by omega)
      have hb : 6 * ((rows.length + 1) * (masks.length + 1)) ≤
          (20 * C + 240) * ((rows.length + 1) * (masks.length + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have hc : (C + 2) * ((masks.length + 1) * W ^ D) ≤
          (20 * C + 240) * ((masks.length + 1) * W ^ D) := Nat.mul_le_mul_right _ (by omega)
      rw [h2]; omega
    exact hmain _ (3 ^ D) (by omega)

private def firstRelevantMaskStep (_ : Unit) (w : List Bool) (ob : Option Bool) :
    Option (List Bool) :=
  ob.elim none fun b => if b && w.contains true then some w else none

private theorem zipFold_firstRelevantMaskStep_sublist (masks : List (List Bool))
    (sol : List Bool) :
    (zipFold firstRelevantMaskStep () masks sol).Sublist masks := by
  induction masks generalizing sol with
  | nil => simp [zipFold]
  | cons w t ih =>
    simp only [zipFold]
    cases sol with
    | nil =>
      simp only [List.head?_nil, firstRelevantMaskStep, Option.elim_none, Option.toList_none,
        List.nil_append, List.tail_nil]
      exact (ih []).trans (List.sublist_cons_self _ _)
    | cons b st =>
      simp only [List.head?_cons, firstRelevantMaskStep, Option.elim_some, List.tail_cons]
      split_ifs
      · simpa using List.Sublist.cons_cons w (ih st)
      · simpa using (ih st).trans (List.sublist_cons_self _ _)

private theorem zipFold_firstRelevantMaskStep_nil (masks : List (List Bool)) :
    zipFold firstRelevantMaskStep () masks [] = [] := by
  induction masks with
  | nil => rfl
  | cons w t ih =>
    simp [zipFold, firstRelevantMaskStep, ih]

private theorem firstRelevantMask_eq_zipFold_head (masks : List (List Bool)) (sol : List Bool) :
    firstRelevantMask masks sol =
      (zipFold firstRelevantMaskStep () masks sol).head?.map fun w => w.idxOf true := by
  unfold firstRelevantMask
  induction masks generalizing sol with
  | nil => simp [zipFold]
  | cons w t ih =>
    cases sol with
    | nil =>
      simp [zipFold_firstRelevantMaskStep_nil]
    | cons b st =>
      simp only [List.zip_cons_cons, List.flatMap_cons, zipFold, List.head?_cons,
        firstRelevantMaskStep, Option.elim_some, List.tail_cons]
      split_ifs with hc
      · simp
      · simp only [List.nil_append, Option.toList_none]
        exact ih st

private theorem length_encList_sublist {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (encList enc l₁).length ≤ (encList enc l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [encList_cons, List.length_append]
    exact ih.trans (Nat.le_add_left _ _)
  | cons_cons a _ ih =>
    rw [encList_cons, encList_cons, List.length_append, List.length_append]
    exact Nat.add_le_add_left ih _

private theorem computableInO_firstRelevantMask :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun q : List (List Bool) × List Bool => firstRelevantMask q.1 q.2)
      (encProd (encList encBits) encBits) (encSilentOption encNat)
      (fun q => (q.1.length + 1) * ((encList encBits q.1).length + q.2.length + 1) +
        (listMax List.length q.1 + 1) ^ D)
      (fun q => (encList encBits q.1).length + q.2.length +
        (listMax List.length q.1 + 1) ^ D) := by
  -- Step 1: linear `firstRelevantMaskStep`
  let A := Unit × List Bool × Option Bool
  let encA : A ↪ List Bool := encProd encUnit (encProd encBits (encSilentOption encBool))
  have hw := (ComputableInOWithOutput.fst encBits (encSilentOption encBool)).comp_linear
    (ComputableInOWithOutput.snd encUnit (encProd encBits (encSilentOption encBool)))
  have hob := (ComputableInOWithOutput.snd encBits (encSilentOption encBool)).comp_linear
    (ComputableInOWithOutput.snd encUnit (encProd encBits (encSilentOption encBool)))
  have hstep : ComputableInOWithOutput
      (fun p : A => firstRelevantMaskStep p.1 p.2.1 p.2.2) encA (encSilentOption encBits)
      (fun p => (encA p).length) (fun p => (encA p).length) := by
    let A1 := A × Bool
    let encA1 : A1 ↪ List Bool := encProd encA encBool
    have hnone := ComputableInOWithOutput.constZero (encIn := encA)
      (encMid := encSilentOption encBits) (none : Option (List Bool))
    have hb1 := ComputableInOWithOutput.snd encA encBool
    have hw1 := hw.comp_linear (ComputableInOWithOutput.fst encA encBool)
    have hcont1 := containsTrue_linear.inO_one.comp_linear hw1
    have hcond1 : ComputableInOWithOutput (fun p : A1 => p.2 && p.1.2.1.contains true) encA1 encBool
        (fun p => (encA1 p).length) (fun p => (encA1 p).length) := by
      have h := ComputableInOWithOutput.ite hb1 hcont1
        (ComputableInOWithOutput.constZero (encIn := encA1) false)
      refine (h.of_enc_eq fun p => congrArg encBool (by cases p.2 <;> simp)).mono 4
        (fun p => by dsimp only [encA1]; split_ifs <;> omega)
        (fun p => by dsimp only [encA1]; split_ifs <;> omega)
    have hsome1 := (ComputableInDegree.optionSome (enc₁ := encBits)
      (enc := encSilentOption encBits)).inO_one.comp_linear hw1
    have hbody1 := ComputableInOWithOutput.ite hcond1 hsome1
      (ComputableInOWithOutput.constZero (encIn := encA1) (encMid := encSilentOption encBits) none)
    have hcomb := ComputableInOWithOutput.optionElimWithInput
      (body := fun (p : A) (b : Bool) => if b && p.2.1.contains true then some p.2.1 else none)
      hob hnone (hbody1.of_enc_eq fun _ => rfl)
    refine (hcomb.of_enc_eq fun _ => rfl).mono 20 (fun p => ?_) (fun p => ?_)
    all_goals
      rcases p with ⟨u, w, ob⟩
      dsimp only [Function.comp_apply]
      cases ob with
      | none => simp only [Option.elim_none]; dsimp only [encA]; omega
      | some b =>
        simp only [Option.elim_some]
        have h1 : (encA1 ((u, w, some b), b)).length ≤ 2 * (encA (u, w, some b)).length + 2 := by
          dsimp only [encA1]; rw [length_encProd]; dsimp only
          have : (encBool b).length = 1 := by enc_len
          omega
        dsimp only [encA, encA1] at h1 ⊢
        split_ifs <;> omega
  -- Step 2: `zipFold` over `((), masks, sol_as_list)`
  have hzip := ComputableInOWithOutput.zipFold hstep 1 fun u l r i => by
    rcases u with ⟨⟩
    have hsub : (zipFold firstRelevantMaskStep () (l.take i) r).Sublist l :=
      (zipFold_firstRelevantMaskStep_sublist (l.take i) r).trans (List.take_sublist i l)
    have h1 := length_encList_sublist encBits hsub
    have h2 : (encList encBits l).length ≤
        (encProd encUnit (encProd (encList encBits) (encList encBool)) ((), l, r)).length :=
      (length_fst_le_encProd (encList encBits) (encList encBool) l r).trans
        (length_snd_le_encProd encUnit (encProd (encList encBits) (encList encBool)) () (l, r))
    exact ((h1.trans h2).trans (Nat.le_succ _)).trans_eq (one_mul _).symm
  -- Step 3: Compose with `ComputableInDegree.bitsToList` and `head?`
  let Q := List (List Bool) × List Bool
  let encQ : Q ↪ List Bool := encProd (encList encBits) encBits
  have hmasks_q := ComputableInOWithOutput.fst (encList encBits) encBits
  have hsol_q := ComputableInDegree.bitsToList.inO_one.comp_linear
    (ComputableInOWithOutput.snd (encList encBits) encBits)
  have hpack_q := (ComputableInOWithOutput.constZero (encIn := encQ) (encMid := encUnit) ()).prod
    (hmasks_q.prod hsol_q)
  have hhead := (ComputableInOWithOutput.head? (encB := encBits)).comp (hzip.comp hpack_q)
  -- Step 4: `optionElimWithInput` to compute `w.idxOf true` on the single winning mask `w`
  have hidx_pt : ComputableInPolyTime (fun w : List Bool => some (w.idxOf true))
      encBits (encSilentOption encNat) := by
    have h1 : ComputableInPolyTime (fun w : List Bool => w.idxOf true) encBits encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.idxOfWithInput_beq
          (bits_encList_polyTime encBool).1 (ComputableInPolyTime.const true))
    exact (ComputableInDegree.optionSome (enc₁ := encNat)
      (enc := encSilentOption encNat)).inO_one.computableInPolyTime .self .self |>.comp h1
  obtain ⟨dIdx, hidx_o⟩ := polyTime_inO hidx_pt
  have hidx_body := hidx_o.comp (ComputableInOWithOutput.snd encQ encBits)
  have hfinal := ComputableInOWithOutput.optionElimWithInput
    (body := fun (_ : Q) (w : List Bool) => some (w.idxOf true))
    hhead
    (ComputableInOWithOutput.constZero (encIn := encQ) (encMid := encSilentOption encNat) none)
    hidx_body
  refine ⟨dIdx + 1, (hfinal.of_enc_eq fun q => congrArg (encSilentOption encNat) ?_).mono 60
    (fun q => ?_) (fun q => ?_)⟩
  · rcases q with ⟨masks, sol⟩
    dsimp only [Function.comp_apply]
    rw [firstRelevantMask_eq_zipFold_head]
    cases (zipFold firstRelevantMaskStep () masks sol).head? <;> rfl
  all_goals
    rcases q with ⟨masks, sol⟩
    have hsolL : (encList encBool sol).length = 3 * sol.length := by
      induction sol with
      | nil => simp
      | cons b t ih =>
        rw [encList_cons, List.length_append, length_delimit, List.length_cons, ih]
        have : (encBool b).length = 1 := by enc_len
        omega
    have hE : (encProd (encList encBits) encBits (masks, sol)).length =
        2 * (encList encBits masks).length + 1 + sol.length := by
      rw [length_encProd]; rfl
    have hpackL : (encProd encUnit (encProd (encList encBits) (encList encBool))
        ((), masks, sol)).length ≤ 2 * (encList encBits masks).length + 3 * sol.length + 3 := by
      have h1 := length_encProd encUnit
        (encProd (encList encBits) (encList encBool)) ((), masks, sol)
      have h2 := length_encProd (encList encBits) (encList encBool) (masks, sol)
      have hu : (encUnit ()).length = 0 := by rfl
      dsimp only at h1 h2; omega
    have hhitsL : (encList encBits (zipFold firstRelevantMaskStep () masks sol)).length ≤
        (encList encBits masks).length :=
      length_encList_sublist encBits (zipFold_firstRelevantMaskStep_sublist masks sol)
    have hdef : (encBits default).length = 0 := by rfl
    have hopt_bnd :
        ((zipFold firstRelevantMaskStep () masks sol).head?.elim 0 fun w =>
          ((encProd (encProd (encList encBits) encBits) encBits ((masks, sol), w)).length +
            ((encBits w).length + 1) ^ dIdx)) ≤
        6 * ((encList encBits masks).length + sol.length + 1) +
          (listMax List.length masks + 1) ^ (dIdx + 1) := by
      cases hh : (zipFold firstRelevantMaskStep () masks sol).head? with
      | none => simp
      | some w =>
        simp only [Option.elim_some]
        have hw_mem : w ∈ masks :=
          (zipFold_firstRelevantMaskStep_sublist masks sol).subset (List.mem_of_head? hh)
        have hw_len : w.length ≤ listMax List.length masks := le_listMax hw_mem
        have hw_enc : (encBits w).length ≤ (encList encBits masks).length :=
          length_le_encList_of_mem encBits hw_mem
        have hP : (encProd (encProd (encList encBits) encBits) encBits ((masks, sol), w)).length ≤
            5 * (encList encBits masks).length + 2 * sol.length + 3 := by
          rw [length_encProd]; dsimp only; omega
        have hpow : (w.length + 1) ^ dIdx ≤ (listMax List.length masks + 1) ^ (dIdx + 1) :=
          (Nat.pow_le_pow_left (Nat.add_le_add_right hw_len 1) dIdx).trans
            (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dIdx))
        change _ + (w.length + 1) ^ dIdx ≤ _
        omega
    have helim :
        ((zipFold firstRelevantMaskStep () masks sol).head?.elim
          (encProd (encList encBits) encBits (masks, sol)).length fun w =>
            ((encProd (encProd (encList encBits) encBits) encBits ((masks, sol), w)).length +
              ((encBits w).length + 1) ^ dIdx)) ≤
        (encProd (encList encBits) encBits (masks, sol)).length +
          ((zipFold firstRelevantMaskStep () masks sol).head?.elim 0 fun w =>
            ((encProd (encProd (encList encBits) encBits) encBits ((masks, sol), w)).length +
              ((encBits w).length + 1) ^ dIdx)) := by
      cases (zipFold firstRelevantMaskStep () masks sol).head? <;> simp
    have hmul0 : (masks.length + 1) *
        ((encProd encUnit (encProd (encList encBits) (encList encBool))
          ((), masks, sol)).length + 1) ≤
        (masks.length + 1) * (2 * (encList encBits masks).length + 3 * sol.length + 4) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hpackL 1)
    have hmul : (masks.length + 1) *
        (2 * (encList encBits masks).length + 3 * sol.length + 4) ≤
        4 * ((masks.length + 1) * ((encList encBits masks).length + sol.length + 1)) := by
      have : 4 * ((masks.length + 1) * ((encList encBits masks).length + sol.length + 1)) =
          (masks.length + 1) * (4 * (encList encBits masks).length + 4 * sol.length + 4) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    have h1 : (encList encBits masks).length + sol.length + 1 ≤
        (masks.length + 1) * ((encList encBits masks).length + sol.length + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [Function.comp_apply, encQ] at *
    rw [hdef]
    omega

private theorem computableInO_mosF2Solve :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun q : ℕ × ℕ × Dense.System =>
        Dense.solve ⟨(exactMasks q.1 (mosF2Degree q.2.1)).length,
          f2MonomialSystem (exactMasks q.1 (mosF2Degree q.2.1)) q.2.2⟩)
      encBranchIn (encSilentOption encBits)
      (fun q =>
        let M := (q.1 + 1) ^ mosF2Degree q.2.1
        (encBranchIn q).length * (q.2.2.length + 1) +
        M ^ 3 + M ^ 2 * (q.2.2.length + q.1 + 1) +
        M * (q.2.2.length + 1) ^ 2 +
        M * (q.2.2.length + 1) * (q.1 + q.2.1 + Dense.maxRowWidth q.2.2 + 1) ^ D)
      (fun q =>
        let M := (q.1 + 1) ^ mosF2Degree q.2.1
        (encBranchIn q).length +
        M ^ 2 + M * (q.2.2.length + 1) +
        M * (q.1 + q.2.1 + Dense.maxRowWidth q.2.2 + 1) ^ D) := by
  obtain ⟨dMask, hMask⟩ := computableInO_exactMasks_mosF2
  obtain ⟨dSys, hSys⟩ := computableInO_f2MonomialSystem
  have hn := ComputableInOWithOutput.fst encUnary (encProd encUnary Dense.encSystem)
  have hkr := ComputableInOWithOutput.snd encUnary (encProd encUnary Dense.encSystem)
  have hk := (ComputableInOWithOutput.fst encUnary Dense.encSystem).comp_linear hkr
  have hrows := (ComputableInOWithOutput.snd encUnary Dense.encSystem).comp_linear hkr
  have hmasks := hMask.comp (hn.prod hk)
  have hsys := hSys.comp (hmasks.prod hrows)
  have hwidth := (ComputableInOWithOutput.listLengthUnary encBits).comp_linear hmasks
  have hsolve := Dense.computableInO_solve.comp
    ((hwidth.prod hsys).of_enc_eq (g := fun q : ℕ × ℕ × Dense.System =>
      Dense.Input.mk (exactMasks q.1 (mosF2Degree q.2.1)).length
        (f2MonomialSystem (exactMasks q.1 (mosF2Degree q.2.1)) q.2.2))
      (encOut := Dense.encInput) fun _ => rfl)
  let D := max dMask dSys + 2
  refine ⟨D, (hsolve.of_enc_eq fun _ => rfl).mono 100 (fun q => ?_) (fun q => ?_)⟩
  all_goals
    rcases q with ⟨n, k, rows⟩
    dsimp only [Function.comp_apply, encBranchIn]
    set E := (encProd encUnary (encProd encUnary Dense.encSystem) (n, k, rows)).length
    set M := (n + 1) ^ mosF2Degree k
    set m := rows.length
    set W := n + k + Dense.maxRowWidth rows + 1
    set masks := exactMasks n (mosF2Degree k)
    set sys := f2MonomialSystem masks rows
    have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hW_pos : 1 ≤ W := by dsimp only [W]; omega
    have hmlen : masks.length ≤ M := length_exactMasks_le _ _
    have hmaxM : listMax List.length masks ≤ n :=
      listMax_le fun w hw => (length_of_mem_exactMasks' hw).le
    have hmEnc : (encList encBits masks).length ≤ 3 * (M * (n + 1)) := by
      have h1 : (encList encBits masks).length ≤ M * (2 * n + 1) :=
        length_encList_le_mul encBits hmlen fun w hw => (length_of_mem_exactMasks' hw).le
      calc _ ≤ M * (2 * n + 1) := h1
        _ ≤ M * (3 * (n + 1)) := Nat.mul_le_mul_left M (by omega)
        _ = 3 * (M * (n + 1)) := by ring
    have hsysLen : sys.length = m := by simp [sys, f2MonomialSystem, m]
    have hsysW : Dense.maxRowWidth sys ≤ M :=
      maxRowWidth_le_of_forall fun r hr => by
        obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
        simpa using hmlen
    have hrowsL : (Dense.encSystem rows).length ≤ E :=
      (length_snd_le_encProd encUnary Dense.encSystem k rows).trans
        (length_snd_le_encProd encUnary (encProd encUnary Dense.encSystem) n (k, rows))
    have hMaskP : M * (n + k + 1) ^ dMask ≤ M * W ^ D :=
      Nat.mul_le_mul_left M
        ((Nat.pow_le_pow_left (by dsimp only [W]; omega) dMask).trans
          (Nat.pow_le_pow_right hW_pos (by omega : dMask ≤ D)))
    have hSysP : (masks.length + 1) *
        (Dense.maxRowWidth rows + listMax List.length masks + 1) ^ dSys ≤
        2 * (M * W ^ D) := by
      have h1 : (Dense.maxRowWidth rows + listMax List.length masks + 1) ^ dSys ≤ W ^ D :=
        (Nat.pow_le_pow_left (by dsimp only [W]; omega) dSys).trans
          (Nat.pow_le_pow_right hW_pos (by omega : dSys ≤ D))
      calc _ ≤ (2 * M) * W ^ D := Nat.mul_le_mul (by omega) h1
        _ = 2 * (M * W ^ D) := by ring
    have hsolveT : (masks.length + 1) * (sys.length + masks.length + 1) *
        (masks.length + Dense.maxRowWidth sys + 1) ≤ 12 * M ^ 3 + 12 * (M ^ 2 * (m + n + 1)) := by
      have h1 : masks.length + 1 ≤ 2 * M := by omega
      have h2 : sys.length + masks.length + 1 ≤ (m + n + 1) + M := by rw [hsysLen]; omega
      have h3 : masks.length + Dense.maxRowWidth sys + 1 ≤ 3 * M := by omega
      calc _ ≤ (2 * M) * ((m + n + 1) + M) * (3 * M) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = 6 * M ^ 3 + 6 * (M ^ 2 * (m + n + 1)) := by ring
        _ ≤ 12 * M ^ 3 + 12 * (M ^ 2 * (m + n + 1)) := by omega
    have hsolveS : (sys.length + masks.length + 1) * (Dense.maxRowWidth sys + 1) + masks.length ≤
        4 * M ^ 2 + 4 * (M * (m + 1)) := by
      have h1 : sys.length + masks.length + 1 ≤ (m + 1) + M := by rw [hsysLen]; omega
      have h2 : Dense.maxRowWidth sys + 1 ≤ 2 * M := by omega
      calc _ ≤ ((m + 1) + M) * (2 * M) + M := Nat.add_le_add (Nat.mul_le_mul h1 h2) hmlen
        _ = 2 * M ^ 2 + 2 * (M * (m + 1)) + M := by ring
        _ ≤ 4 * M ^ 2 + 4 * (M * (m + 1)) := by
            have : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M; omega
    have hMs_le : (encProd (encList encBits) Dense.encSystem (masks, rows)).length ≤
        6 * (M * (n + 1)) + E + 1 := by
      rw [length_encProd]; dsimp only; omega
    have hMn_MW : M * (n + 1) ≤ M * W ^ D :=
      Nat.mul_le_mul_left M ((by dsimp only [W]; omega : n + 1 ≤ W).trans
        (Nat.le_self_pow (by omega : D ≠ 0) W))
    have hMM1 : M * (m + 1) ≤ M * (m + 1) ^ 2 :=
      Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) (m + 1))
    have hE_Em : E ≤ E * (m + 1) := Nat.le_mul_of_pos_right E (Nat.succ_pos _)
    have hMW_m : M * W ^ D ≤ M * (m + 1) * W ^ D :=
      (Nat.le_mul_of_pos_right (M * W ^ D) (Nat.succ_pos m)).trans_eq
        (by rw [Nat.succ_eq_add_one]; ring)
    have hM_M2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
    have hM2_M3 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM_pos (by decide)
    have hSysT_bnd : (m + 1) * ((encList encBits masks).length + (Dense.encSystem rows).length +
        m * (masks.length + 1) +
        (masks.length + 1) * (Dense.maxRowWidth rows + listMax List.length masks + 1) ^ dSys) ≤
        E * (m + 1) + 2 * (M * (m + 1) ^ 2) + 5 * (M * (m + 1) * W ^ D) := by
      have h1 : (encList encBits masks).length + (Dense.encSystem rows).length +
          m * (masks.length + 1) +
          (masks.length + 1) * (Dense.maxRowWidth rows + listMax List.length masks + 1) ^ dSys ≤
          E + 2 * (M * (m + 1)) + 5 * (M * W ^ D) := by
        have hmm : m * (masks.length + 1) ≤ 2 * (M * (m + 1)) := by
          calc m * (masks.length + 1) ≤ (m + 1) * (2 * M) :=
                Nat.mul_le_mul (Nat.le_succ m) (by omega)
            _ = 2 * (M * (m + 1)) := by ring
        omega
      calc (m + 1) * _ ≤ (m + 1) * (E + 2 * (M * (m + 1)) + 5 * (M * W ^ D)) :=
            Nat.mul_le_mul_left _ h1
        _ = E * (m + 1) + 2 * (M * (m + 1) ^ 2) + 5 * (M * (m + 1) * W ^ D) := by ring
    have hSysS_bnd : (m + 1) * (masks.length + 1) ≤ 2 * (M * (m + 1)) := by
      calc (m + 1) * (masks.length + 1) ≤ (m + 1) * (2 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (M * (m + 1)) := by ring
  · have hstep1 : E + (E + (E + E + M * (n + k + 1) ^ dMask)) +
        (E + (E + (E + E + M * (n + k + 1) ^ dMask)) + E +
          ((encProd (encList encBits) Dense.encSystem (masks, rows)).length +
            (m + 1) * ((encList encBits masks).length + (Dense.encSystem rows).length +
              m * (masks.length + 1) +
              (masks.length + 1) *
                (Dense.maxRowWidth rows + listMax List.length masks + 1) ^ dSys))) ≤
        11 * (E * (m + 1)) + 2 * (M * (m + 1) ^ 2) + 13 * (M * (m + 1) * W ^ D) + 1 := by
      omega
    have hfin : 11 * (E * (m + 1)) + 2 * (M * (m + 1) ^ 2) + 13 * (M * (m + 1) * W ^ D) + 1 +
        (masks.length + 1) * (sys.length + masks.length + 1) *
          (masks.length + Dense.maxRowWidth sys + 1) ≤
        100 * (E * (m + 1) + M ^ 3 + M ^ 2 * (m + n + 1) + M * (m + 1) ^ 2 +
          M * (m + 1) * W ^ D + 1) := by
      omega
    omega
  · omega

/-- **Native multi-tape Turing machine complexity of `mosF2Find`** (Branch 2 of Theorem 6.36). -/
theorem computableInO_mosF2Find :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun q : ℕ × ℕ × Dense.System => mosF2Find q.1 q.2.1 q.2.2)
      encBranchIn (encSilentOption encNat)
      (fun q =>
        let M := (q.1 + 1) ^ mosF2Degree q.2.1
        (encBranchIn q).length * (q.2.2.length + 1) +
        M ^ 3 + M ^ 2 * (q.2.2.length + q.1 + 1) +
        M * (q.2.2.length + 1) ^ 2 +
        M * (q.2.2.length + 1) * (q.1 + q.2.1 + Dense.maxRowWidth q.2.2 + 1) ^ D)
      (fun q =>
        let M := (q.1 + 1) ^ mosF2Degree q.2.1
        (encBranchIn q).length +
        M ^ 2 + M * (q.2.2.length + 1) +
        M * (q.1 + q.2.1 + Dense.maxRowWidth q.2.2 + 1) ^ D) := by
  obtain ⟨dSolve, hsolve⟩ := computableInO_mosF2Solve
  obtain ⟨dMask, hMask⟩ := computableInO_exactMasks_mosF2
  obtain ⟨dFirst, hFirst⟩ := computableInO_firstRelevantMask
  let e := encBranchIn
  have hn := ComputableInOWithOutput.fst encUnary (encProd encUnary Dense.encSystem)
  have hkr := ComputableInOWithOutput.snd encUnary (encProd encUnary Dense.encSystem)
  have hk := (ComputableInOWithOutput.fst encUnary Dense.encSystem).comp_linear hkr
  have hmasks := hMask.comp (hn.prod hk)
  have hbody := hFirst.comp
    ((hmasks.comp (ComputableInOWithOutput.fst e encBits)).prod
      (ComputableInOWithOutput.snd e encBits))
  have hcomb := ComputableInOWithOutput.optionElimWithInput
    (body := fun (q : ℕ × ℕ × Dense.System) (sol : List Bool) =>
      firstRelevantMask (exactMasks q.1 (mosF2Degree q.2.1)) sol)
    hsolve
    (ComputableInOWithOutput.constZero (encIn := e) (encMid := encSilentOption encNat) none)
    hbody
  let D := max (max dSolve dMask) dFirst + 2
  refine ⟨D, (hcomb.of_enc_eq fun q => congrArg (encSilentOption encNat) ?_).mono 40
    (fun q => ?_) (fun q => ?_)⟩
  · rcases q with ⟨n, k, rows⟩
    dsimp only [mosF2Find, Function.comp_apply]
    cases Dense.solve ⟨(exactMasks n (mosF2Degree k)).length,
        f2MonomialSystem (exactMasks n (mosF2Degree k)) rows⟩ <;> rfl
  all_goals
    rcases q with ⟨n, k, rows⟩
    dsimp only [Function.comp_apply, e, encBranchIn]
    set E := (encProd encUnary (encProd encUnary Dense.encSystem) (n, k, rows)).length
    set M := (n + 1) ^ mosF2Degree k
    set m := rows.length
    set W := n + k + Dense.maxRowWidth rows + 1
    set masks := exactMasks n (mosF2Degree k)
    set sys := f2MonomialSystem masks rows
    have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hW_pos : 1 ≤ W := by dsimp only [W]; omega
    have hmlen : masks.length ≤ M := length_exactMasks_le _ _
    have hmaxM : listMax List.length masks ≤ n :=
      listMax_le fun w hw => (length_of_mem_exactMasks' hw).le
    have hmEnc : (encList encBits masks).length ≤ 3 * (M * (n + 1)) := by
      have h1 : (encList encBits masks).length ≤ M * (2 * n + 1) :=
        length_encList_le_mul encBits hmlen fun w hw => (length_of_mem_exactMasks' hw).le
      calc _ ≤ M * (2 * n + 1) := h1
        _ ≤ M * (3 * (n + 1)) := Nat.mul_le_mul_left M (by omega)
        _ = 3 * (M * (n + 1)) := by ring
    have hSolveP : M * (m + 1) * W ^ dSolve ≤ M * (m + 1) * W ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW_pos (by omega : dSolve ≤ D))
    have hSolvePS : M * W ^ dSolve ≤ M * W ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW_pos (by omega : dSolve ≤ D))
    have hMaskP : M * (n + k + 1) ^ dMask ≤ M * W ^ D :=
      Nat.mul_le_mul_left M
        ((Nat.pow_le_pow_left (by dsimp only [W]; omega) dMask).trans
          (Nat.pow_le_pow_right hW_pos (by omega : dMask ≤ D)))
    have hFirstP : (listMax List.length masks + 1) ^ dFirst ≤ M * W ^ D := by
      have h1 : (listMax List.length masks + 1) ^ dFirst ≤ W ^ D :=
        (Nat.pow_le_pow_left (by dsimp only [W]; omega) dFirst).trans
          (Nat.pow_le_pow_right hW_pos (by omega : dFirst ≤ D))
      exact h1.trans (Nat.le_mul_of_pos_left _ hM_pos)
    have hMn_MW : M * (n + 1) ≤ M * W ^ D :=
      Nat.mul_le_mul_left M ((by dsimp only [W]; omega : n + 1 ≤ W).trans
        (Nat.le_self_pow (by omega : D ≠ 0) W))
    have hE_Em : E ≤ E * (m + 1) := Nat.le_mul_of_pos_right E (Nat.succ_pos _)
    have hMW_m : M * W ^ D ≤ M * (m + 1) * W ^ D :=
      (Nat.le_mul_of_pos_right (M * W ^ D) (Nat.succ_pos m)).trans_eq
        (by rw [Nat.succ_eq_add_one]; ring)
    have hM_M2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
    have hM_M2m : M ≤ M ^ 2 * (m + n + 1) :=
      hM_M2.trans (Nat.le_mul_of_pos_right (M ^ 2) (by omega : 0 < m + n + 1))
    cases hsol : Dense.solve ⟨masks.length, sys⟩ with
    | none =>
      simp only [Option.elim_none]
      omega
    | some sol =>
      simp only [Option.elim_some]
      have hsol_len : sol.length = masks.length := ((Dense.solve_eq_some_iff _ _).mp hsol).2.1
      have hsol_le : sol.length ≤ M := hsol_len ▸ hmlen
      have hQ1 : (encProd (encProd encUnary (encProd encUnary Dense.encSystem)) encBits
          ((n, k, rows), sol)).length ≤ 2 * E + M + 1 := by
        rw [length_encProd]; dsimp only [E]; simp only [encBits_apply]; omega
      have hF1 : (masks.length + 1) * ((encList encBits masks).length + sol.length + 1) ≤
          10 * (M ^ 2 * (m + n + 1)) := by
        have h1 : (encList encBits masks).length + sol.length + 1 ≤ 5 * (M * (n + 1)) := by
          have : M ≤ M * (n + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos _)
          omega
        calc _ ≤ (2 * M) * (5 * (M * (n + 1))) := Nat.mul_le_mul (by omega) h1
          _ = 10 * (M ^ 2 * (n + 1)) := by ring
          _ ≤ 10 * (M ^ 2 * (m + n + 1)) :=
              Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ (by omega))
      omega

/-! ### Section 5: Combined `mosRelevantFinder` and end-to-end `mosJuntaTreeNodes` -/

/-- **Native multi-tape Turing machine complexity of `mosRelevantFinder`**
[O'Donnell, Theorem 6.36, p. 156][ODonnell2014]. -/
theorem computableInO_mosRelevantFinder :
    ∃ D : ℕ, ComputableInOWithOutput mosRelevantFinder (encFindInput encNat)
      (encSilentOption encNat)
      (fun q =>
        let (m₁, n, k, rows) := q
        let m := rows.length
        let M₂ := (n + 1) ^ mosF2Degree k
        let W := n + k + m₁.size + m.size + Dense.maxRowWidth rows + 1
        (encFindInput encNat q).length * (m + 1) +
        (n + 1) ^ mosDegree k *
          ((encBranchIn (n, k, rows.take m₁)).length + (k + 1) * (n + 1) + 1) ^ D +
        M₂ ^ 3 + M₂ ^ 2 * (m + n + 1) + M₂ * (m + 1) ^ 2 + M₂ * (m + 1) * W ^ D)
      (fun q =>
        let (m₁, n, k, rows) := q
        let m := rows.length
        let M₂ := (n + 1) ^ mosF2Degree k
        let W := n + k + m₁.size + m.size + Dense.maxRowWidth rows + 1
        (encFindInput encNat q).length +
        (n + 1) ^ mosDegree k *
          ((encBranchIn (n, k, rows.take m₁)).length + (k + 1) * (n + 1) + 1) ^ D +
        M₂ ^ 2 + M₂ * (m + 1) + (m + 1) * W ^ D + M₂ * W ^ D) := by
  obtain ⟨dSl, hSl⟩ := computableInO_sliceRows
  obtain ⟨dB1, hB1⟩ := computableInO_mosFourierFind
  obtain ⟨dB2, hB2⟩ := computableInO_mosF2Find
  let Q := ℕ × ℕ × ℕ × Dense.System
  let encQ : Q ↪ List Bool := encFindInput encNat
  have hm₁ := ComputableInOWithOutput.fst encNat
    (encProd encUnary (encProd encUnary Dense.encSystem))
  have hrest := ComputableInOWithOutput.snd encNat
    (encProd encUnary (encProd encUnary Dense.encSystem))
  have hn := (ComputableInOWithOutput.fst encUnary
    (encProd encUnary Dense.encSystem)).comp_linear hrest
  have hkr := (ComputableInOWithOutput.snd encUnary
    (encProd encUnary Dense.encSystem)).comp_linear hrest
  have hk := (ComputableInOWithOutput.fst encUnary Dense.encSystem).comp_linear hkr
  have hrows := (ComputableInOWithOutput.snd encUnary Dense.encSystem).comp_linear hkr
  have hlen_rows := (ComputableInOWithOutput.listLengthBin Dense.encRow).comp_linear hrows
  -- `rows.take m₁ = (rows.drop 0).take m₁`
  have htake := hSl.comp
    (((ComputableInOWithOutput.constZero (encIn := encQ) (0 : ℕ)).prod hm₁).prod hrows)
  -- `rows.drop m₁ = (rows.drop m₁).take rows.length`
  have hdrop := hSl.comp ((hm₁.prod hlen_rows).prod hrows)
  have hbranch1 := hB1.comp (hn.prod (hk.prod htake))
  have hbranch2 := hB2.comp (hn.prod (hk.prod hdrop))
  have hsome := (ComputableInDegree.optionSome (enc₁ := encNat)
    (enc := encSilentOption encNat)).inO_one.comp_linear (ComputableInOWithOutput.snd encQ encNat)
  have hcomb := ComputableInOWithOutput.optionElimWithInput
    (body := fun (_ : Q) (j : ℕ) => some j) hbranch1 hbranch2 hsome
  let D := max (max dSl dB1) dB2 + 2
  refine ⟨D, (hcomb.of_enc_eq fun q => congrArg (encSilentOption encNat) ?_).mono
    (40 * (2 ^ D + 10)) (fun q => ?_) (fun q => ?_)⟩
  · rcases q with ⟨m₁, n, k, rows⟩
    have hdrop_eq : (rows.drop m₁).take rows.length = rows.drop m₁ :=
      List.take_of_length_le (by simp)
    simp only [mosRelevantFinder, Function.comp_apply, List.drop_zero, hdrop_eq]
    cases mosFourierFind n k (rows.take m₁) <;> rfl
  all_goals
    rcases q with ⟨m₁, n, k, rows⟩
    have hdrop_eq : (rows.drop m₁).take rows.length = rows.drop m₁ :=
      List.take_of_length_le (by simp)
    simp only [Function.comp_apply, List.drop_zero, hdrop_eq, encQ]
    set E := (encFindInput encNat (m₁, n, k, rows)).length
    set m := rows.length
    set M₂ := (n + 1) ^ mosF2Degree k
    set W := n + k + m₁.size + m.size + Dense.maxRowWidth rows + 1
    set B1 := (encBranchIn (n, k, rows.take m₁)).length + (k + 1) * (n + 1) + 1
    have hM₂_pos : 1 ≤ M₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hW_pos : 1 ≤ W := by dsimp only [W]; omega
    have hB1_pos : 1 ≤ B1 := by dsimp only [B1]; omega
    have hrowsL : (Dense.encSystem rows).length ≤ E :=
      (length_snd_le_encProd encUnary Dense.encSystem k rows).trans
        ((length_snd_le_encProd encUnary (encProd encUnary Dense.encSystem) n (k, rows)).trans
          (length_snd_le_encProd encNat (encProd encUnary (encProd encUnary Dense.encSystem))
            m₁ (n, k, rows)))
    have htakeL : (Dense.encSystem (rows.take m₁)).length ≤ E :=
      (length_encList_take_le Dense.encRow m₁ rows).trans hrowsL
    have hdropL : (Dense.encSystem (rows.drop m₁)).length ≤ E :=
      (length_encList_drop_le Dense.encRow m₁ rows).trans hrowsL
    have hdrop_len : (rows.drop m₁).length ≤ m := by simp [m]
    have hdrop_W : Dense.maxRowWidth (rows.drop m₁) ≤ Dense.maxRowWidth rows :=
      maxRowWidth_drop_le m₁ rows
    have hB2_enc : (encBranchIn (n, k, rows.drop m₁)).length ≤ 4 * W + E + 2 := by
      have h1 := length_encProd encUnary (encProd encUnary Dense.encSystem) (n, k, rows.drop m₁)
      have h2 := length_encProd encUnary Dense.encSystem (k, rows.drop m₁)
      have hn1 : (encUnary n).length = n := by simp [encUnary_apply]
      have hk1 : (encUnary k).length = k := by simp [encUnary_apply]
      dsimp only [encBranchIn, W] at h1 h2 ⊢; omega
    have htake_in : (encProd (encProd encNat encNat) Dense.encSystem ((0, m₁), rows)).length ≤
        2 * W + E + 3 := by
      have h1 := length_encProd (encProd encNat encNat) Dense.encSystem ((0, m₁), rows)
      have h2 := length_encProd encNat encNat (0, m₁)
      have h0 : (encNat 0).length = 0 := by rfl
      have hm1s : (encNat m₁).length = m₁.size := by rw [encNat_apply, Nat.size_eq_bits_len]
      dsimp only [W] at h1 h2 ⊢; omega
    have hdrop_in : (encProd (encProd encNat encNat) Dense.encSystem ((m₁, m), rows)).length ≤
        4 * W + E + 3 := by
      have h1 := length_encProd (encProd encNat encNat) Dense.encSystem ((m₁, m), rows)
      have h2 := length_encProd encNat encNat (m₁, m)
      have hm1s : (encNat m₁).length = m₁.size := by rw [encNat_apply, Nat.size_eq_bits_len]
      have hms : (encNat m).length = m.size := by rw [encNat_apply, Nat.size_eq_bits_len]
      dsimp only [W] at h1 h2 ⊢; omega
    have hSl1 : (m + 1) * ((0 : ℕ).size + m₁.size + m.size + Dense.maxRowWidth rows + 1) ^ dSl ≤
        (m + 1) * W ^ D :=
      Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (by simp [W]) dSl).trans
          (Nat.pow_le_pow_right hW_pos (by omega : dSl ≤ D)))
    have hSl2 : (m + 1) * (m₁.size + m.size + m.size + Dense.maxRowWidth rows + 1) ^ dSl ≤
        2 ^ D * ((m + 1) * W ^ D) := by
      have hbase : m₁.size + m.size + m.size + Dense.maxRowWidth rows + 1 ≤ 2 * W := by
        dsimp only [W]; omega
      have h1 : (m₁.size + m.size + m.size + Dense.maxRowWidth rows + 1) ^ dSl ≤ 2 ^ D * W ^ D :=
        (Nat.pow_le_pow_left hbase dSl).trans
          ((Nat.pow_le_pow_right (by dsimp only [W]; omega) (by omega : dSl ≤ D)).trans_eq
            (Nat.mul_pow _ _ _))
      calc _ ≤ (m + 1) * (2 ^ D * W ^ D) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ D * ((m + 1) * W ^ D) := by ring
    have hB1_pow : (n + 1) ^ mosDegree k * B1 ^ dB1 ≤ (n + 1) ^ mosDegree k * B1 ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1_pos (by omega : dB1 ≤ D))
    have hB2_pow : M₂ * ((rows.drop m₁).length + 1) *
        (n + k + Dense.maxRowWidth (rows.drop m₁) + 1) ^ dB2 ≤ M₂ * (m + 1) * W ^ D :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M₂ (Nat.add_le_add_right hdrop_len 1))
        ((Nat.pow_le_pow_left (by dsimp only [W]; omega) dB2).trans
          (Nat.pow_le_pow_right hW_pos (by omega : dB2 ≤ D)))
    have hB2_powS : M₂ * (n + k + Dense.maxRowWidth (rows.drop m₁) + 1) ^ dB2 ≤ M₂ * W ^ D :=
      Nat.mul_le_mul_left M₂
        ((Nat.pow_le_pow_left (by dsimp only [W]; omega) dB2).trans
          (Nat.pow_le_pow_right hW_pos (by omega : dB2 ≤ D)))
    have hopt_j : ∀ j, mosFourierFind n k (rows.take m₁) = some j →
        (encProd (encFindInput encNat) encNat ((m₁, n, k, rows), j)).length ≤ 2 * E + W + 1 := by
      intro j hj
      have hjlt : j < n := by
        have hmem : j ∈ mosFourierHits n k (rows.take m₁) := List.mem_of_head? hj
        obtain ⟨w, hw, hhit⟩ := List.mem_flatMap.mp hmem
        split_ifs at hhit with hc
        · simp only [List.mem_singleton] at hhit
          subst hhit
          have hcont : w.contains true = true := by
            simp only [mosFourierHit, Bool.and_eq_true] at hc; exact hc.1.1
          have hwlen := length_of_mem_exactMasks' hw
          exact hwlen ▸ List.idxOf_lt_length_of_mem (List.contains_iff_mem.mp hcont)
        · simp at hhit
      have hjL : (encNat j).length ≤ n := (length_encNat_le_self j).trans hjlt.le
      rw [length_encProd]; dsimp only [E, W]; omega
    have hE_Em : E ≤ E * (m + 1) := Nat.le_mul_of_pos_right E (Nat.succ_pos _)
    have hW_MW : W ≤ M₂ * W ^ D :=
      (Nat.le_self_pow (by omega) W).trans (Nat.le_mul_of_pos_left _ hM₂_pos)
    have hW_mW : (m + 1) * W ^ D ≤ M₂ * (m + 1) * W ^ D := by
      have := Nat.le_mul_of_pos_left ((m + 1) * W ^ D) hM₂_pos
      have hring : M₂ * ((m + 1) * W ^ D) = M₂ * (m + 1) * W ^ D := by ring
      omega
    have hB2_enc_mul : (encBranchIn (n, k, rows.drop m₁)).length * ((rows.drop m₁).length + 1) ≤
        E * (m + 1) + 4 * (M₂ * (m + 1) * W ^ D) + 2 * (M₂ * (m + 1) * W ^ D) := by
      have h1 : (encBranchIn (n, k, rows.drop m₁)).length * ((rows.drop m₁).length + 1) ≤
          (4 * W + E + 2) * (m + 1) :=
        Nat.mul_le_mul hB2_enc (Nat.add_le_add_right hdrop_len 1)
      have h2 : (4 * W + E + 2) * (m + 1) =
          E * (m + 1) + 4 * ((m + 1) * W) + 2 * (m + 1) := by ring
      have h3 : (m + 1) * W ≤ M₂ * (m + 1) * W ^ D :=
        (Nat.mul_le_mul_left (m + 1) (Nat.le_self_pow (by omega) W)).trans hW_mW
      have h4 : m + 1 ≤ M₂ * (m + 1) * W ^ D :=
        (Nat.le_mul_of_pos_right (m + 1) (Nat.one_le_pow _ _ hW_pos)).trans hW_mW
      omega
    have hB2_M2 : M₂ ^ 2 * ((rows.drop m₁).length + n + 1) ≤ M₂ ^ 2 * (m + n + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hB2_m2 : M₂ * ((rows.drop m₁).length + 1) ^ 2 ≤ M₂ * (m + 1) ^ 2 :=
      Nat.mul_le_mul_left M₂ (Nat.pow_le_pow_left (Nat.add_le_add_right hdrop_len 1) 2)
    have hB2_m1 : M₂ * ((rows.drop m₁).length + 1) ≤ M₂ * (m + 1) :=
      Nat.mul_le_mul_left M₂ (Nat.add_le_add_right hdrop_len 1)
    have hW_S : W ≤ (m + 1) * W ^ D :=
      (Nat.le_self_pow (by omega) W).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
    have h2D_pos : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  · have hmain (A C : ℕ) (hA' : A ≤ 40 * (E * (m + 1)) + 40 * ((n + 1) ^ mosDegree k * B1 ^ D) +
        40 * M₂ ^ 3 + 40 * (M₂ ^ 2 * (m + n + 1)) + 40 * (M₂ * (m + 1) ^ 2) +
        C * (M₂ * (m + 1) * W ^ D) + 40 * (M₂ * (m + 1) * W ^ D) + 40) :
        A ≤ (40 * (C + 10)) * (E * (m + 1) + (n + 1) ^ mosDegree k * B1 ^ D +
          M₂ ^ 3 + M₂ ^ 2 * (m + n + 1) + M₂ * (m + 1) ^ 2 + M₂ * (m + 1) * W ^ D + 1) := by
      have hring : (40 * (C + 10)) * (E * (m + 1) + (n + 1) ^ mosDegree k * B1 ^ D +
            M₂ ^ 3 + M₂ ^ 2 * (m + n + 1) + M₂ * (m + 1) ^ 2 + M₂ * (m + 1) * W ^ D + 1) =
          (40 * C + 400) * (E * (m + 1)) + (40 * C + 400) * ((n + 1) ^ mosDegree k * B1 ^ D) +
            (40 * C + 400) * M₂ ^ 3 + (40 * C + 400) * (M₂ ^ 2 * (m + n + 1)) +
            (40 * C + 400) * (M₂ * (m + 1) ^ 2) + (40 * C + 400) * (M₂ * (m + 1) * W ^ D) +
            (40 * C + 400) := by ring
      have h1 : 40 * (E * (m + 1)) ≤ (40 * C + 400) * (E * (m + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : 40 * ((n + 1) ^ mosDegree k * B1 ^ D) ≤
          (40 * C + 400) * ((n + 1) ^ mosDegree k * B1 ^ D) := Nat.mul_le_mul_right _ (by omega)
      have h3 : 40 * M₂ ^ 3 ≤ (40 * C + 400) * M₂ ^ 3 := Nat.mul_le_mul_right _ (by omega)
      have h4 : 40 * (M₂ ^ 2 * (m + n + 1)) ≤ (40 * C + 400) * (M₂ ^ 2 * (m + n + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h5 : 40 * (M₂ * (m + 1) ^ 2) ≤ (40 * C + 400) * (M₂ * (m + 1) ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have h6 : (C + 40) * (M₂ * (m + 1) * W ^ D) ≤ (40 * C + 400) * (M₂ * (m + 1) * W ^ D) :=
        Nat.mul_le_mul_right _ (by omega)
      have h7 : (C + 40) * (M₂ * (m + 1) * W ^ D) =
          C * (M₂ * (m + 1) * W ^ D) + 40 * (M₂ * (m + 1) * W ^ D) := by ring
      rw [hring]; omega
    have hSl2' : 2 ^ D * ((m + 1) * W ^ D) ≤ 2 ^ D * (M₂ * (m + 1) * W ^ D) :=
      Nat.mul_le_mul_left _ hW_mW
    cases hj : mosFourierFind n k (rows.take m₁) with
    | none =>
      simp only [Option.elim_none]
      exact hmain _ (2 ^ D) (by omega)
    | some j =>
      simp only [Option.elim_some]
      have hjL := hopt_j j hj
      exact hmain _ (2 ^ D) (by omega)
  · have hmain (A C : ℕ) (hA' : A ≤ 40 * E + 40 * ((n + 1) ^ mosDegree k * B1 ^ D) +
        40 * M₂ ^ 2 + 40 * (M₂ * (m + 1)) + C * ((m + 1) * W ^ D) + 40 * ((m + 1) * W ^ D) +
        40 * (M₂ * W ^ D) + 40) :
        A ≤ (40 * (C + 10)) * (E + (n + 1) ^ mosDegree k * B1 ^ D +
          M₂ ^ 2 + M₂ * (m + 1) + (m + 1) * W ^ D + M₂ * W ^ D + 1) := by
      have hring : (40 * (C + 10)) * (E + (n + 1) ^ mosDegree k * B1 ^ D +
            M₂ ^ 2 + M₂ * (m + 1) + (m + 1) * W ^ D + M₂ * W ^ D + 1) =
          (40 * C + 400) * E + (40 * C + 400) * ((n + 1) ^ mosDegree k * B1 ^ D) +
            (40 * C + 400) * M₂ ^ 2 + (40 * C + 400) * (M₂ * (m + 1)) +
            (40 * C + 400) * ((m + 1) * W ^ D) + (40 * C + 400) * (M₂ * W ^ D) +
            (40 * C + 400) := by ring
      have h1 : 40 * E ≤ (40 * C + 400) * E := Nat.mul_le_mul_right _ (by omega)
      have h2 : 40 * ((n + 1) ^ mosDegree k * B1 ^ D) ≤
          (40 * C + 400) * ((n + 1) ^ mosDegree k * B1 ^ D) := Nat.mul_le_mul_right _ (by omega)
      have h3 : 40 * M₂ ^ 2 ≤ (40 * C + 400) * M₂ ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have h4 : 40 * (M₂ * (m + 1)) ≤ (40 * C + 400) * (M₂ * (m + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h5 : (C + 40) * ((m + 1) * W ^ D) ≤ (40 * C + 400) * ((m + 1) * W ^ D) :=
        Nat.mul_le_mul_right _ (by omega)
      have h6 : 40 * (M₂ * W ^ D) ≤ (40 * C + 400) * (M₂ * W ^ D) :=
        Nat.mul_le_mul_right _ (by omega)
      have h7 : (C + 40) * ((m + 1) * W ^ D) =
          C * ((m + 1) * W ^ D) + 40 * ((m + 1) * W ^ D) := by ring
      rw [hring]; omega
    cases hj : mosFourierFind n k (rows.take m₁) with
    | none =>
      simp only [Option.elim_none]
      exact hmain _ (2 ^ D) (by omega)
    | some j =>
      simp only [Option.elim_some]
      have hjL := hopt_j j hj
      exact hmain _ (2 ^ D) (by omega)

end Cslib.MachineLearning.UniformLearning

