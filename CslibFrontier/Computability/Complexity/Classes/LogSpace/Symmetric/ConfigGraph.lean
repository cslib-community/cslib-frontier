/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Symmetric
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Tactic.LogSpace
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
# Configuration-graph encoding for symmetric logspace Turing machines

Base-4 fixed-window encoding of `Turing.MultiTapeSTM` configurations within a space bound
`c * (Nat.log2 n + 1)`, together with logspace-computable edge predicates and equivalence between
configuration-graph reachability and machine acceptance [LewisPapadimitriou1982].

## Main definitions

* `Cslib.Complexity.SymCfgGraph.sBound`, `Cslib.Complexity.SymCfgGraph.vBound`: space window and
  configuration-code vertex count.
* `Cslib.Complexity.SymCfgGraph.stateIdx`, `Cslib.Complexity.SymCfgGraph.encodeCfg`: state index
  extractor and base-4 configuration encoder.
* `Cslib.Complexity.SymCfgGraph.cfgEdgeBool`: logspace-decidable directed configuration-graph edge
  predicate with a sink acceptance vertex `vBound`.

## Main results

* `Cslib.Complexity.SymCfgGraph.encodeCfg_lt`: bounded configurations encode strictly below
  `vBound`.
* `Cslib.Complexity.SymCfgGraph.computableInLogSpace_vBound`,
  `Cslib.Complexity.SymCfgGraph.computableInLogSpace_startCfg`,
  `Cslib.Complexity.SymCfgGraph.computableInLogSpace_cfgEdgeBool`: logspace computability of the
  vertex bound, start vertex, and edge predicate.
* `Cslib.Complexity.SymCfgGraph.cfgGraph_eqvGen_of_accepts`,
  `Cslib.Complexity.SymCfgGraph.cfgGraph_accepts_of_eqvGen`: equivalence between machine acceptance
  and undirected reachability to the sink vertex in the configuration graph.

## References

* [H. R. Lewis, C. H. Papadimitriou, *Symmetric space-bounded computation*, Theoretical Computer
  Science 19(2):161–187, 1982][LewisPapadimitriou1982]
-/

public section

namespace Cslib.Complexity.SymCfgGraph

open Relation Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInLogSpace

/-! ### Base-4 work-tape encoding and logspace predicates -/

section Base4Tape

private def encodeSym : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private def decodeSym : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

private theorem decodeSym_encodeSym (x : Option Bool) : decodeSym (encodeSym x) = x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

private def cellCode (t j : ℕ) : ℕ :=
  (if t.testBit (2 * j) then 1 else 0) + (if t.testBit (2 * j + 1) then 2 else 0)

private def validTape (W t : ℕ) : Bool :=
  decide (t.size ≤ 2 * W) &&
    (List.range W).all fun j => !(t.testBit (2 * j) && t.testBit (2 * j + 1))

private def encodeTape (S : ℕ) (tape : ℤ → Option Bool) : ℕ :=
  ∑ j : Fin (2 * S + 1), encodeSym (tape ((j.val : ℤ) - (S : ℤ))) * 4 ^ j.val

private def decodeTape (S t : ℕ) (z : ℤ) : Option Bool :=
  if -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) then decodeSym (cellCode t (z + (S : ℤ)).toNat) else none

private theorem sum_four_pow_lt {W : ℕ} (d : Fin W → ℕ) (hd : ∀ j, d j < 4) :
    ∑ j : Fin W, d j * 4 ^ j.val < 4 ^ W := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Fin.sum_univ_succ]
    have hrest : ∑ j : Fin W, d j.succ * 4 ^ (j.succ : ℕ) =
        4 * ∑ j : Fin W, d j.succ * 4 ^ j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, pow_succ']; ring
    rw [hrest, Fin.val_zero, pow_zero, mul_one, pow_succ']
    have := ih (fun j => d j.succ) (fun j => hd j.succ)
    have := hd 0
    omega

private theorem cellCode_sum_four_pow {W : ℕ} (d : Fin W → ℕ) (hd : ∀ j, d j < 4)
    (j : Fin W) : cellCode (∑ i : Fin W, d i * 4 ^ i.val) j.val = d j := by
  induction W with
  | zero => exact j.elim0
  | succ W ih =>
    rw [Fin.sum_univ_succ]
    set rest := ∑ i : Fin W, d i.succ * 4 ^ i.val
    have hsum : d 0 * 4 ^ (0 : Fin (W + 1)).val + ∑ i : Fin W, d i.succ * 4 ^ i.succ.val =
        d 0 + 4 * rest := by
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, rest, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
    rw [hsum]
    have h0 := hd 0
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.val_zero, cellCode, Nat.mul_zero, Nat.zero_add,
        Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, Nat.pow_one]
      have hm1 : (d 0 + 4 * rest) % 2 = d 0 % 2 := by omega
      have hm2 : (d 0 + 4 * rest) / 2 % 2 = d 0 / 2 % 2 := by omega
      rw [hm1, hm2]
      interval_cases (d 0) <;> decide
    · simp only [Fin.val_succ, cellCode]
      have htb (b : ℕ) : (d 0 + 4 * rest).testBit (2 * (j'.val + 1) + b) =
          rest.testBit (2 * j'.val + b) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ (2 * (j'.val + 1) + b) = 4 * 2 ^ (2 * j'.val + b) := by
          rw [show 2 * (j'.val + 1) + b = (2 * j'.val + b) + 2 by omega, pow_add]; ring
        rw [hpow, ← Nat.div_div_eq_div_mul, show (d 0 + 4 * rest) / 4 = rest by omega]
      have h1 := htb 0
      have h2 := htb 1
      simp only [Nat.add_zero] at h1
      simp only [h1, h2]
      exact ih (fun i => d i.succ) (fun i => hd i.succ) j'

private theorem encodeSym_lt_three (x : Option Bool) : encodeSym x < 3 := by
  cases x with
  | none => decide
  | some b => cases b <;> decide

private theorem encodeTape_lt (S : ℕ) (tape : ℤ → Option Bool) :
    encodeTape S tape < 4 ^ (2 * S + 1) :=
  sum_four_pow_lt _ fun _ => (encodeSym_lt_three _).trans (by omega)

private theorem cellCode_encodeTape (S : ℕ) (tape : ℤ → Option Bool) {j : ℕ} (hj : j < 2 * S + 1) :
    cellCode (encodeTape S tape) j = encodeSym (tape ((j : ℤ) - (S : ℤ))) :=
  cellCode_sum_four_pow _ (fun _ => (encodeSym_lt_three _).trans (by omega)) ⟨j, hj⟩

private theorem validTape_encodeTape (S : ℕ) (tape : ℤ → Option Bool) :
    validTape (2 * S + 1) (encodeTape S tape) = true := by
  have hlt : encodeTape S tape < 2 ^ (2 * (2 * S + 1)) := by
    calc encodeTape S tape < 4 ^ (2 * S + 1) := encodeTape_lt S tape
      _ = 2 ^ (2 * (2 * S + 1)) := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
  simp only [validTape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_false_iff]
  refine ⟨Nat.size_le.mpr hlt, fun j hj => ?_⟩
  have hcc := cellCode_encodeTape S tape hj
  have h3 := encodeSym_lt_three (tape ((j : ℤ) - (S : ℤ)))
  unfold cellCode at hcc
  cases h1 : (encodeTape S tape).testBit (2 * j) <;>
    cases h2 : (encodeTape S tape).testBit (2 * j + 1) <;>
    simp_all

private theorem decodeTape_encodeTape (S : ℕ) (tape : ℤ → Option Bool)
    (hsupp : ∀ z : ℤ, S < z.natAbs → tape z = none) :
    decodeTape S (encodeTape S tape) = tape := by
  funext z
  unfold decodeTape
  split_ifs with hz
  · have hlt : (z + (S : ℤ)).toNat < 2 * S + 1 := by omega
    rw [cellCode_encodeTape S tape hlt, show ((z + (S : ℤ)).toNat : ℤ) - (S : ℤ) = z by omega,
      decodeSym_encodeSym]
  · exact (hsupp z (by omega)).symm

private theorem cellCode_lt_three_of_validTape {W t j : ℕ} (hv : validTape W t = true)
    (hj : j < W) : cellCode t j < 3 := by
  simp only [validTape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_false_iff] at hv
  have hnot := hv.2 j hj
  unfold cellCode
  cases h1 : t.testBit (2 * j) <;> cases h2 : t.testBit (2 * j + 1) <;> simp_all

private theorem encodeSym_decodeSym_of_lt_three {v : ℕ} (hv : v < 3) :
    encodeSym (decodeSym v) = v := by
  interval_cases v <;> rfl

private theorem decodeSym_inj_of_lt_three {u v : ℕ} (hu : u < 3) (hv : v < 3)
    (h : decodeSym u = decodeSym v) : u = v := by
  rw [← encodeSym_decodeSym_of_lt_three hu, ← encodeSym_decodeSym_of_lt_three hv, h]

private def twoCellWorkCheck (W : ℕ) (a b c d : Option Bool) (h₁ t₁ h₂ t₂ : ℕ) : Bool :=
  decide (cellCode t₁ h₁ = encodeSym a) && decide (cellCode t₁ h₂ = encodeSym b) &&
    decide (cellCode t₂ h₁ = encodeSym c) && decide (cellCode t₂ h₂ = encodeSym d) &&
    (List.range W).all fun j =>
      decide (j = h₁) || decide (j = h₂) || decide (cellCode t₂ j = cellCode t₁ j)

private def workMoveCheck (W : ℕ) (m : WorkMove Bool) (h₁ t₁ h₂ t₂ : ℕ) : Bool :=
  m.casesOn
    (fun a b => decide (h₂ = h₁) && twoCellWorkCheck W a a b b h₁ t₁ h₁ t₂)
    (fun a b c d => decide (h₂ = h₁ + 1) && twoCellWorkCheck W a b c d h₁ t₁ h₂ t₂)
    (fun a b c d => decide (h₁ = h₂ + 1) && twoCellWorkCheck W a b c d h₁ t₁ h₂ t₂)

private theorem decodeTape_cell {S t j : ℕ} (hj : j < 2 * S + 1) :
    decodeTape S t ((j : ℤ) - S) = decodeSym (cellCode t j) := by
  unfold decodeTape
  rw [ite_eq_left (by omega), show ((j : ℤ) - S + S).toNat = j by omega]

private theorem cellCode_eq_encodeSym_iff {S t j : ℕ} (hv : validTape (2 * S + 1) t = true)
    (hj : j < 2 * S + 1) (x : Option Bool) :
    cellCode t j = encodeSym x ↔ decodeTape S t ((j : ℤ) - S) = x := by
  rw [decodeTape_cell hj]
  exact ⟨fun h => by rw [h, decodeSym_encodeSym],
    fun h => decodeSym_inj_of_lt_three (cellCode_lt_three_of_validTape hv hj)
      (encodeSym_lt_three x) (h.trans (decodeSym_encodeSym x).symm)⟩

private theorem decodeTape_frame_iff {S h₁ t₁ h₂ t₂ : ℕ}
    (hv₁ : validTape (2 * S + 1) t₁ = true) (hv₂ : validTape (2 * S + 1) t₂ = true) :
    (∀ j < 2 * S + 1, j ≠ h₁ → j ≠ h₂ → cellCode t₂ j = cellCode t₁ j) ↔
      ∀ z : ℤ, z ≠ (h₁ : ℤ) - S → z ≠ (h₂ : ℤ) - S → decodeTape S t₂ z = decodeTape S t₁ z := by
  constructor
  · intro hall z hz1 hz2
    unfold decodeTape
    split_ifs with hz
    · have hj : (z + S).toNat < 2 * S + 1 := by omega
      rw [hall (z + S).toNat hj (by omega) (by omega)]
    · rfl
  · intro hall j hj hj1 hj2
    have heq := hall ((j : ℤ) - S) (by omega) (by omega)
    rw [decodeTape_cell hj, decodeTape_cell hj] at heq
    exact decodeSym_inj_of_lt_three (cellCode_lt_three_of_validTape hv₂ hj)
      (cellCode_lt_three_of_validTape hv₁ hj) heq

private theorem twoCellWorkCheck_iff {S h₁ t₁ h₂ t₂ : ℕ} (a b c d : Option Bool)
    (hh₁ : h₁ < 2 * S + 1) (hh₂ : h₂ < 2 * S + 1)
    (hv₁ : validTape (2 * S + 1) t₁ = true) (hv₂ : validTape (2 * S + 1) t₂ = true) :
    twoCellWorkCheck (2 * S + 1) a b c d h₁ t₁ h₂ t₂ = true ↔
      decodeTape S t₁ ((h₁ : ℤ) - S) = a ∧ decodeTape S t₁ ((h₂ : ℤ) - S) = b ∧
        decodeTape S t₂ ((h₁ : ℤ) - S) = c ∧ decodeTape S t₂ ((h₂ : ℤ) - S) = d ∧
        ∀ z : ℤ, z ≠ (h₁ : ℤ) - S → z ≠ (h₂ : ℤ) - S → decodeTape S t₂ z = decodeTape S t₁ z := by
  have hfr := decodeTape_frame_iff (S := S) (h₁ := h₁) (h₂ := h₂) hv₁ hv₂
  simp only [twoCellWorkCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, cellCode_eq_encodeSym_iff hv₁ hh₁,
    cellCode_eq_encodeSym_iff hv₁ hh₂, cellCode_eq_encodeSym_iff hv₂ hh₁,
    cellCode_eq_encodeSym_iff hv₂ hh₂]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hall⟩
    exact ⟨h1, h2, h3, h4,
      hfr.mp fun j hj hj1 hj2 => (hall j hj).resolve_left (by simp [hj1, hj2])⟩
  · rintro ⟨h1, h2, h3, h4, hall⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun j hj => ?_⟩
    by_cases hj1 : j = h₁
    · exact Or.inl (Or.inl hj1)
    · by_cases hj2 : j = h₂
      · exact Or.inl (Or.inr hj2)
      · exact Or.inr (hfr.mpr hall j hj hj1 hj2)

private theorem workMoveCheck_iff {S h₁ t₁ h₂ t₂ : ℕ} (m : WorkMove Bool)
    (hh₁ : h₁ < 2 * S + 1) (hh₂ : h₂ < 2 * S + 1)
    (hv₁ : validTape (2 * S + 1) t₁ = true) (hv₂ : validTape (2 * S + 1) t₂ = true) :
    workMoveCheck (2 * S + 1) m h₁ t₁ h₂ t₂ = true ↔
      m.Applies (decodeTape S t₁) ((h₁ : ℤ) - S) (decodeTape S t₂) ((h₂ : ℤ) - S) := by
  cases m with
  | stay a b =>
    simp only [workMoveCheck, WorkMove.Applies, Bool.and_eq_true, decide_eq_true_eq,
      twoCellWorkCheck_iff _ _ _ _ hh₁ hh₁ hv₁ hv₂]
    exact ⟨fun ⟨hh, h1, _, h2, _, hf⟩ => ⟨by omega, h1, h2, fun z hz => hf z hz hz⟩,
      fun ⟨hh, h1, h2, hf⟩ => ⟨by omega, h1, h1, h2, h2, fun z hz _ => hf z hz⟩⟩
  | right a b c d | left a b c d =>
    simp only [workMoveCheck, WorkMove.Applies, Bool.and_eq_true, decide_eq_true_eq,
      twoCellWorkCheck_iff _ _ _ _ hh₁ hh₂ hv₁ hv₂]
    exact and_congr_left fun _ => by omega

private def inputSymAtNat (w : List Bool) (p : ℕ) : InputSym Bool :=
  if p = 0 then .leftEnd
  else match w[p - 1]? with
    | some b => .sym b
    | none => .rightEnd

private theorem inputSymAtNat_eq (w : List Bool) (p : Fin (w.length + 2)) :
    inputSymAtNat w p.val = inputSymAt w p := by
  unfold inputSymAtNat inputSymAt
  split_ifs with h0 hle
  · rfl
  · rw [List.getElem?_eq_getElem (by omega)]
  · rw [List.getElem?_eq_none (by omega)]

private def inputMoveCheck (w : List Bool) (m : InputMove Bool) (p₁ p₂ : ℕ) : Bool :=
  m.casesOn
    (fun a => decide (p₂ = p₁) && decide (inputSymAtNat w p₁ = a))
    (fun a b =>
      decide (p₂ = p₁ + 1) && decide (inputSymAtNat w p₁ = a) && decide (inputSymAtNat w p₂ = b))
    (fun a b =>
      decide (p₁ = p₂ + 1) && decide (inputSymAtNat w p₁ = a) && decide (inputSymAtNat w p₂ = b))

private theorem inputMoveCheck_iff (w : List Bool) (m : InputMove Bool)
    (p₁ p₂ : Fin (w.length + 2)) :
    inputMoveCheck w m p₁.val p₂.val = true ↔ m.Applies w p₁ p₂ := by
  cases m <;>
    simp only [inputMoveCheck, InputMove.Applies, Bool.and_eq_true, decide_eq_true_eq,
      inputSymAtNat_eq, Fin.ext_iff, and_assoc]

/-! ### Logspace computability of base-4 tape and move predicates -/

private theorem computableInLogSpace_testBit {γ : Type} {enc : γ ↪ List Bool}
    {t idx : γ → ℕ}
    (ht : ComputableInLogSpace t enc encUnary) (hidx : ComputableInLogSpace idx enc encUnary) :
    ComputableInLogSpace (fun x => (t x).testBit (idx x)) enc encBool := by
  have hbits : ComputableInLogSpace (fun x => (t x).bits) enc encBits :=
    (unaryToBinary ht).congr fun _ => rfl
  have hopt : ComputableInLogSpace (fun x => (t x).bits[idx x]?) enc (encSilentOption encBool) :=
    computableInLogSpace_bitsGetElem?.comp (pair hbits (unaryToBinary hidx))
  have hgetD : ComputableInLogSpace (fun o : Option Bool => o.getD false)
      (encSilentOption encBool) encBool := of_finite _
  refine (hgetD.comp hopt).congr_fun fun x => ?_
  change (t x).testBit (idx x) = (t x).bits[idx x]?.getD false
  rw [Nat.testBit_eq_inth]
  cases h : (t x).bits[idx x]? <;> simp [List.getI, List.getD, h]

private theorem computableInLogSpace_twoMul {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInLogSpace f enc encUnary) :
    ComputableInLogSpace (fun x => 2 * f x) enc encUnary := by logspace

private theorem computableInLogSpace_cellCode_eq {γ : Type} {enc : γ ↪ List Bool}
    {t j : γ → ℕ} (v : ℕ)
    (ht : ComputableInLogSpace t enc encUnary) (hj : ComputableInLogSpace j enc encUnary) :
    ComputableInLogSpace (fun x => decide (cellCode (t x) (j x) = v)) enc encBool := by
  have h2j := computableInLogSpace_twoMul hj
  have h2j1 : ComputableInLogSpace (fun x => 2 * j x + 1) enc encUnary := by logspace
  have hb0 := computableInLogSpace_testBit ht h2j
  have hb1 := computableInLogSpace_testBit ht h2j1
  exact ((of_finite (encIn := encProd encBool encBool) fun p : Bool × Bool =>
    decide ((if p.1 then 1 else 0) + (if p.2 then 2 else 0) = v)).comp
    (pair hb0 hb1)).congr_fun fun _ => rfl

private theorem computableInLogSpace_cellCode_eq_cellCode {γ : Type} {enc : γ ↪ List Bool}
    {t₁ t₂ j : γ → ℕ}
    (ht₁ : ComputableInLogSpace t₁ enc encUnary) (ht₂ : ComputableInLogSpace t₂ enc encUnary)
    (hj : ComputableInLogSpace j enc encUnary) :
    ComputableInLogSpace (fun x => decide (cellCode (t₂ x) (j x) = cellCode (t₁ x) (j x)))
      enc encBool := by
  have h2j := computableInLogSpace_twoMul hj
  have h2j1 : ComputableInLogSpace (fun x => 2 * j x + 1) enc encUnary := by logspace
  have hb0 := computableInLogSpace_testBit ht₁ h2j
  have hb1 := computableInLogSpace_testBit ht₁ h2j1
  have hc0 := computableInLogSpace_testBit ht₂ h2j
  have hc1 := computableInLogSpace_testBit ht₂ h2j1
  exact ((of_finite (encIn := encProd (encProd encBool encBool) (encProd encBool encBool))
    fun p : (Bool × Bool) × (Bool × Bool) =>
      decide ((if p.2.1 then 1 else 0) + (if p.2.2 then 2 else 0) =
        (if p.1.1 then 1 else 0) + (if p.1.2 then 2 else 0))).comp
    (pair (pair hb0 hb1) (pair hc0 hc1))).congr_fun fun _ => rfl

private theorem computableInLogSpace_validTape {γ : Type} {enc : γ ↪ List Bool}
    {W t : γ → ℕ}
    (hW : ComputableInLogSpace W enc encUnary) (ht : ComputableInLogSpace t enc encUnary) :
    ComputableInLogSpace (fun x => validTape (W x) (t x)) enc encBool := by
  have hcell : ComputableInLogSpace (fun p : γ × ℕ =>
      !((t p.1).testBit (2 * p.2) && (t p.1).testBit (2 * p.2 + 1)))
      (encProd enc encUnary) encBool := by
    have h2 := computableInLogSpace_twoMul (snd enc encUnary)
    have hb0 := computableInLogSpace_testBit (ht.comp' (fst enc encUnary)) h2
    have hb1 := computableInLogSpace_testBit (ht.comp' (fst enc encUnary)) (unaryAdd h2 (const 1))
    logspace
  have hall : ComputableInLogSpace (fun x => (List.range (W x)).all fun j =>
      !((t x).testBit (2 * j) && (t x).testBit (2 * j + 1))) enc encBool :=
    ((bitsAll id).comp' (hW.mapToBits_range hcell)).congr_fun fun x => by simp [List.all_map]
  have hsize : ComputableInLogSpace (fun x => decide ((t x).size ≤ 2 * W x)) enc encBool := by
    have h2W := computableInLogSpace_twoMul hW
    logspace
  logspace [validTape]

private theorem computableInLogSpace_twoCellWorkCheck {γ : Type} {enc : γ ↪ List Bool}
    {W h₁ t₁ h₂ t₂ : γ → ℕ} (a b c d : Option Bool)
    (hW : ComputableInLogSpace W enc encUnary)
    (hh₁ : ComputableInLogSpace h₁ enc encUnary) (ht₁ : ComputableInLogSpace t₁ enc encUnary)
    (hh₂ : ComputableInLogSpace h₂ enc encUnary) (ht₂ : ComputableInLogSpace t₂ enc encUnary) :
    ComputableInLogSpace (fun x => twoCellWorkCheck (W x) a b c d (h₁ x) (t₁ x) (h₂ x) (t₂ x))
      enc encBool := by
  have heqCell := computableInLogSpace_cellCode_eq_cellCode
    (ht₁.comp' (fst enc encUnary)) (ht₂.comp' (fst enc encUnary)) (snd enc encUnary)
  have hc1 := computableInLogSpace_cellCode_eq (encodeSym a) ht₁ hh₁
  have hc2 := computableInLogSpace_cellCode_eq (encodeSym b) ht₁ hh₂
  have hc3 := computableInLogSpace_cellCode_eq (encodeSym c) ht₂ hh₁
  have hc4 := computableInLogSpace_cellCode_eq (encodeSym d) ht₂ hh₂
  have hbody : ComputableInLogSpace (fun p : γ × ℕ =>
      decide (p.2 = h₁ p.1) || decide (p.2 = h₂ p.1) ||
        decide (cellCode (t₂ p.1) p.2 = cellCode (t₁ p.1) p.2))
      (encProd enc encUnary) encBool := by logspace
  have hall : ComputableInLogSpace (fun x => (List.range (W x)).all fun j =>
      decide (j = h₁ x) || decide (j = h₂ x) ||
        decide (cellCode (t₂ x) j = cellCode (t₁ x) j)) enc encBool :=
    ((bitsAll id).comp' (hW.mapToBits_range hbody)).congr_fun fun x => by simp [List.all_map]
  logspace [twoCellWorkCheck]

private theorem computableInLogSpace_workMoveCheck {γ : Type} {enc : γ ↪ List Bool}
    {W h₁ t₁ h₂ t₂ : γ → ℕ} (m : WorkMove Bool)
    (hW : ComputableInLogSpace W enc encUnary)
    (hh₁ : ComputableInLogSpace h₁ enc encUnary) (ht₁ : ComputableInLogSpace t₁ enc encUnary)
    (hh₂ : ComputableInLogSpace h₂ enc encUnary) (ht₂ : ComputableInLogSpace t₂ enc encUnary) :
    ComputableInLogSpace (fun x => workMoveCheck (W x) m (h₁ x) (t₁ x) (h₂ x) (t₂ x))
      enc encBool := by
  cases m with
  | stay a b =>
    have htc := computableInLogSpace_twoCellWorkCheck a a b b hW hh₁ ht₁ hh₁ ht₂
    logspace [workMoveCheck]
  | right a b c d =>
    have htc := computableInLogSpace_twoCellWorkCheck a b c d hW hh₁ ht₁ hh₂ ht₂
    logspace [workMoveCheck]
  | left a b c d =>
    have htc := computableInLogSpace_twoCellWorkCheck a b c d hW hh₁ ht₁ hh₂ ht₂
    logspace [workMoveCheck]

private theorem computableInLogSpace_inputSymAtNat_eq {γ : Type} {enc : γ ↪ List Bool}
    {w : γ → List Bool} {p : γ → ℕ} (s : InputSym Bool)
    (hw : ComputableInLogSpace w enc encBits)
    (hp : ComputableInLogSpace p enc encUnary) :
    ComputableInLogSpace (fun x => decide (inputSymAtNat (w x) (p x) = s)) enc encBool := by
  have hp0 : ComputableInLogSpace (fun x => decide (p x = 0)) enc encBool := by logspace
  have hsub : ComputableInLogSpace (fun x => p x - 1) enc encUnary := by logspace
  have hget : ComputableInLogSpace (fun x => (w x)[p x - 1]?) enc (encSilentOption encBool) :=
    computableInLogSpace_bitsGetElem?.comp (pair hw (unaryToBinary hsub))
  have hdec : ComputableInLogSpace (fun z : Bool × Option Bool =>
      decide ((if z.1 then InputSym.leftEnd
        else match z.2 with | some b => .sym b | none => .rightEnd) = s))
      (encProd encBool (encSilentOption encBool)) encBool := of_finite _
  refine (hdec.comp (pair hp0 hget)).congr_fun fun x => ?_
  simp only [Function.comp_apply, inputSymAtNat, decide_eq_true_eq]
  rfl

private theorem computableInLogSpace_inputMoveCheck {γ : Type} {enc : γ ↪ List Bool}
    {w : γ → List Bool} {p₁ p₂ : γ → ℕ} (m : InputMove Bool)
    (hw : ComputableInLogSpace w enc encBits)
    (hp₁ : ComputableInLogSpace p₁ enc encUnary)
    (hp₂ : ComputableInLogSpace p₂ enc encUnary) :
    ComputableInLogSpace (fun x => inputMoveCheck (w x) m (p₁ x) (p₂ x)) enc encBool := by
  cases m with
  | stay a =>
    have ha := computableInLogSpace_inputSymAtNat_eq a hw hp₁
    logspace [inputMoveCheck]
  | right a b =>
    have ha := computableInLogSpace_inputSymAtNat_eq a hw hp₁
    have hb := computableInLogSpace_inputSymAtNat_eq b hw hp₂
    logspace [inputMoveCheck]
  | left a b =>
    have ha := computableInLogSpace_inputSymAtNat_eq a hw hp₁
    have hb := computableInLogSpace_inputSymAtNat_eq b hw hp₂
    logspace [inputMoveCheck]

end Base4Tape

/-! ### Configuration codes, edge predicate, and reachability equivalence -/

section ConfigGraph

variable {k : ℕ} {State : Type} [Fintype State]

/-- Work-tape radius bound `c * (Nat.log2 n + 1)`. -/
@[expose] def sBound (c n : ℕ) : ℕ := c * (Nat.log2 n + 1)

private def wBound (c n : ℕ) : ℕ := 2 * sBound c n + 1
private def tBound (c n : ℕ) : ℕ := (2 * (n + 2)) ^ (4 * c + 2)
private def cellBound (c n : ℕ) : ℕ := wBound c n * tBound c n

/-- Total number of configuration-code vertices (excluding the sink vertex `vBound`). -/
def vBound (k qCard c n : ℕ) : ℕ := qCard * (n + 2) * cellBound c n ^ k

private theorem four_pow_wBound_le_tBound (c n : ℕ) : 4 ^ wBound c n ≤ tBound c n := by
  have hlog : 2 ^ (Nat.log2 n + 1) ≤ 2 * (n + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · decide
    · have h1 := Nat.log2_self_le hpos.ne'
      rw [pow_succ]; omega
  have hbase : 2 ^ (Nat.log2 n + 1) ≤ 2 * (n + 2) := hlog.trans (by omega)
  calc 4 ^ wBound c n = 4 ^ (2 * (c * (Nat.log2 n + 1)) + 1) := rfl
    _ = 4 * (2 ^ (Nat.log2 n + 1)) ^ (4 * c) := by
      rw [pow_succ, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul,
        show 2 * (2 * (c * (Nat.log2 n + 1))) = (Nat.log2 n + 1) * (4 * c) by ring]
      ring
    _ ≤ (2 * (n + 2)) ^ 2 * (2 * (n + 2)) ^ (4 * c) := by
      refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left hbase (4 * c))
      have : 2 ≤ 2 * (n + 2) := by omega
      nlinarith
    _ = tBound c n := by
      unfold tBound
      rw [← pow_add, show 2 + 4 * c = 4 * c + 2 by omega]

/-- Extract the state index modulo `qCard` from configuration code `u`. -/
@[expose] def stateIdx (qCard u : ℕ) : ℕ := u % qCard

private def inpIdx (qCard n u : ℕ) : ℕ := (u / qCard) % (n + 2)
private def tapePack (qCard c n u : ℕ) (i : Fin k) : ℕ :=
  (u / (qCard * (n + 2) * cellBound c n ^ i.val)) % cellBound c n
private def headIdx (qCard c n u : ℕ) (i : Fin k) : ℕ :=
  tapePack qCard c n u i % wBound c n
private def tapeVal (qCard c n u : ℕ) (i : Fin k) : ℕ :=
  tapePack qCard c n u i / wBound c n

/-- Base-4 fixed-window configuration code for a `SymCfg`. -/
def encodeCfg (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) {w : List Bool}
    (cfg : SymCfg k Bool State w) : ℕ :=
  (eQ cfg.state).val + Fintype.card State * (cfg.inputPos.val + (w.length + 2) *
    ∑ i : Fin k, ((cfg.workTapePos i + sBound c w.length).toNat +
      wBound c w.length * encodeTape (sBound c w.length) (cfg.workTapes i)) *
        cellBound c w.length ^ i.val)

private theorem pack_sum_lt {B : ℕ} (f : Fin k → ℕ) (hf : ∀ i, f i < B) :
    ∑ i : Fin k, f i * B ^ i.val < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin k, f i.succ * B ^ (i.succ : ℕ) =
        B * ∑ i : Fin k, f i.succ * B ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ']; ring
    rw [hrest, Fin.val_zero, pow_zero, mul_one, pow_succ']
    have := ih (fun i => f i.succ) (fun i => hf i.succ)
    have := hf 0
    nlinarith

private theorem pack_sum_div_mod {B : ℕ} (hB : 0 < B) (f : Fin k → ℕ) (hf : ∀ i, f i < B)
    (j : Fin k) : (∑ i : Fin k, f i * B ^ i.val) / B ^ j.val % B = f j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    set rest := ∑ i : Fin k, f i.succ * B ^ i.val
    have hsum : f 0 * B ^ (0 : Fin (k + 1)).val + ∑ i : Fin k, f i.succ * B ^ i.succ.val =
        f 0 + B * rest := by
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, rest, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
    rw [hsum]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0)]
    · simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      exact ih (fun i => f i.succ) (fun i => hf i.succ) j'

/-- Every configuration whose heads stay in `[-sBound, sBound]` encodes strictly below `vBound`. -/
theorem encodeCfg_lt (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) {w : List Bool}
    (cfg : SymCfg k Bool State w)
    (hhead : ∀ i, -(sBound c w.length : ℤ) ≤ cfg.workTapePos i ∧
      cfg.workTapePos i ≤ sBound c w.length) :
    encodeCfg eQ c cfg < vBound k (Fintype.card State) c w.length := by
  set Ssum := ∑ i : Fin k, ((cfg.workTapePos i + sBound c w.length).toNat +
      wBound c w.length * encodeTape (sBound c w.length) (cfg.workTapes i)) *
        cellBound c w.length ^ i.val
  have hsum : Ssum < cellBound c w.length ^ k := by
    refine pack_sum_lt _ fun i => ?_
    have hh : (cfg.workTapePos i + sBound c w.length).toNat < wBound c w.length := by
      have := hhead i; unfold wBound; omega
    have ht : encodeTape (sBound c w.length) (cfg.workTapes i) < tBound c w.length :=
      (encodeTape_lt _ _).trans_le (four_pow_wBound_le_tBound c w.length)
    unfold cellBound
    nlinarith
  have hq : (eQ cfg.state).val < Fintype.card State := (eQ cfg.state).isLt
  have hp : cfg.inputPos.val < w.length + 2 := cfg.inputPos.isLt
  have hmid : cfg.inputPos.val + (w.length + 2) * Ssum <
      (w.length + 2) * cellBound c w.length ^ k := by nlinarith
  unfold encodeCfg vBound
  change (eQ cfg.state).val + Fintype.card State * (cfg.inputPos.val + (w.length + 2) * Ssum) <
    Fintype.card State * (w.length + 2) * cellBound c w.length ^ k
  calc (eQ cfg.state).val + Fintype.card State * (cfg.inputPos.val + (w.length + 2) * Ssum)
      < Fintype.card State * ((cfg.inputPos.val + (w.length + 2) * Ssum) + 1) := by nlinarith
    _ ≤ Fintype.card State * ((w.length + 2) * cellBound c w.length ^ k) :=
        Nat.mul_le_mul_left _ hmid
    _ = Fintype.card State * (w.length + 2) * cellBound c w.length ^ k := by ring

private theorem decode_encodeCfg (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) {w : List Bool}
    (cfg : SymCfg k Bool State w)
    (hhead : ∀ i, -(sBound c w.length : ℤ) ≤ cfg.workTapePos i ∧
      cfg.workTapePos i ≤ sBound c w.length) :
    stateIdx (Fintype.card State) (encodeCfg eQ c cfg) = (eQ cfg.state).val ∧
    inpIdx (Fintype.card State) w.length (encodeCfg eQ c cfg) = cfg.inputPos.val ∧
    ∀ i : Fin k,
      headIdx (Fintype.card State) c w.length (encodeCfg eQ c cfg) i =
        (cfg.workTapePos i + sBound c w.length).toNat ∧
      tapeVal (Fintype.card State) c w.length (encodeCfg eQ c cfg) i =
        encodeTape (sBound c w.length) (cfg.workTapes i) := by
  have hqC : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨cfg.state⟩
  have hcb : 0 < cellBound c w.length := by unfold cellBound wBound tBound; positivity
  have hW : 0 < wBound c w.length := by unfold wBound; omega
  have hq : (eQ cfg.state).val < Fintype.card State := (eQ cfg.state).isLt
  have hp : cfg.inputPos.val < w.length + 2 := cfg.inputPos.isLt
  have hst : stateIdx (Fintype.card State) (encodeCfg eQ c cfg) = (eQ cfg.state).val := by
    simp [stateIdx, encodeCfg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  have hinp : inpIdx (Fintype.card State) w.length (encodeCfg eQ c cfg) = cfg.inputPos.val := by
    simp only [inpIdx, encodeCfg]
    rw [Nat.add_mul_div_left _ _ hqC, Nat.div_eq_of_lt hq, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  refine ⟨hst, hinp, fun i => ?_⟩
  have htp : tapePack (Fintype.card State) c w.length (encodeCfg eQ c cfg) i =
      (cfg.workTapePos i + sBound c w.length).toNat +
        wBound c w.length * encodeTape (sBound c w.length) (cfg.workTapes i) := by
    simp only [tapePack, encodeCfg]
    rw [Nat.mul_assoc, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hqC,
      Nat.div_eq_of_lt hq, Nat.zero_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by omega : 0 < w.length + 2), Nat.div_eq_of_lt hp, Nat.zero_add]
    refine pack_sum_div_mod hcb _ (fun j => ?_) i
    have hh : (cfg.workTapePos j + sBound c w.length).toNat < wBound c w.length := by
      have := hhead j; unfold wBound; omega
    have ht : encodeTape (sBound c w.length) (cfg.workTapes j) < tBound c w.length :=
      (encodeTape_lt _ _).trans_le (four_pow_wBound_le_tBound c w.length)
    unfold cellBound; nlinarith
  have hh : (cfg.workTapePos i + sBound c w.length).toNat < wBound c w.length := by
    have := hhead i; unfold wBound; omega
  exact ⟨by simp [headIdx, htp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh],
    by simp [tapeVal, htp, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hh]⟩

private def validCfg (qCard c n u : ℕ) : Bool :=
  decide (u < vBound k qCard c n) &&
    (List.finRange k).all fun i => validTape (wBound c n) (tapeVal qCard c n u i)

private def decodeCfg (eQ : State ≃ Fin (Fintype.card State)) (hq : 0 < Fintype.card State)
    (c : ℕ) (w : List Bool) (u : ℕ) : SymCfg k Bool State w where
  state := eQ.symm ⟨stateIdx (Fintype.card State) u, Nat.mod_lt _ hq⟩
  inputPos := ⟨inpIdx (Fintype.card State) w.length u, Nat.mod_lt _ (by omega)⟩
  workTapes i := decodeTape (sBound c w.length) (tapeVal (Fintype.card State) c w.length u i)
  workTapePos i := (headIdx (Fintype.card State) c w.length u i : ℤ) - sBound c w.length

private theorem decodeCfg_encodeCfg (eQ : State ≃ Fin (Fintype.card State))
    (hq : 0 < Fintype.card State) (c : ℕ) {w : List Bool} (cfg : SymCfg k Bool State w)
    (hhead : ∀ i, -(sBound c w.length : ℤ) ≤ cfg.workTapePos i ∧
      cfg.workTapePos i ≤ sBound c w.length)
    (hsupp : ∀ i (z : ℤ), sBound c w.length < z.natAbs → cfg.workTapes i z = none) :
    decodeCfg eQ hq c w (encodeCfg eQ c cfg) = cfg := by
  obtain ⟨hst, hinp, hwk⟩ := decode_encodeCfg eQ c cfg hhead
  refine SymCfg.ext ?_ (Fin.ext hinp) (funext fun i => ?_) (funext fun i => ?_)
  · simp [decodeCfg, hst]
  · simp only [decodeCfg, (hwk i).2]
    exact decodeTape_encodeTape _ _ (hsupp i)
  · simp only [decodeCfg, (hwk i).1]
    have := hhead i; omega

private theorem validCfg_encodeCfg (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) {w : List Bool}
    (cfg : SymCfg k Bool State w)
    (hhead : ∀ i, -(sBound c w.length : ℤ) ≤ cfg.workTapePos i ∧
      cfg.workTapePos i ≤ sBound c w.length) :
    validCfg (k := k) (Fintype.card State) c w.length (encodeCfg eQ c cfg) = true := by
  obtain ⟨_, _, hwk⟩ := decode_encodeCfg eQ c cfg hhead
  simp only [validCfg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const]
  refine ⟨encodeCfg_lt eQ c cfg hhead, fun i => ?_⟩
  rw [(hwk i).2]
  exact validTape_encodeTape _ _

private def transCheck (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) (w : List Bool)
    (t : SymTransition k Bool State) (u v : ℕ) : Bool :=
  decide (stateIdx (Fintype.card State) u = (eQ t.fromState).val) &&
    decide (stateIdx (Fintype.card State) v = (eQ t.toState).val) &&
    inputMoveCheck w t.inputMove (inpIdx (Fintype.card State) w.length u)
      (inpIdx (Fintype.card State) w.length v) &&
    (List.finRange k).all fun i =>
      workMoveCheck (wBound c w.length) (t.workMove i)
        (headIdx (Fintype.card State) c w.length u i)
        (tapeVal (Fintype.card State) c w.length u i)
        (headIdx (Fintype.card State) c w.length v i)
        (tapeVal (Fintype.card State) c w.length v i)

private theorem transCheck_iff (eQ : State ≃ Fin (Fintype.card State)) (hq : 0 < Fintype.card State)
    (c : ℕ) (w : List Bool) (t : SymTransition k Bool State) {u v : ℕ}
    (hu : validCfg (k := k) (Fintype.card State) c w.length u = true)
    (hv : validCfg (k := k) (Fintype.card State) c w.length v = true) :
    transCheck eQ c w t u v = true ↔ t.Step (decodeCfg eQ hq c w u) (decodeCfg eQ hq c w v) := by
  simp only [validCfg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hu hv
  have hW : 0 < wBound c w.length := by unfold wBound; omega
  have hst (x : ℕ) (q : State) :
      stateIdx (Fintype.card State) x = (eQ q).val ↔
        eQ.symm ⟨stateIdx (Fintype.card State) x, Nat.mod_lt _ hq⟩ = q :=
    ⟨fun h => eQ.injective (Fin.ext (by simpa using h)),
      fun h => congrArg Fin.val (by simpa using congrArg eQ h)⟩
  simp only [transCheck, SymTransition.Step, decodeCfg, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, forall_const, hst, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine and_congr (inputMoveCheck_iff w t.inputMove
    ⟨inpIdx (Fintype.card State) w.length u, Nat.mod_lt _ (by omega)⟩
    ⟨inpIdx (Fintype.card State) w.length v, Nat.mod_lt _ (by omega)⟩) (forall_congr' fun i => ?_)
  exact workMoveCheck_iff (t.workMove i) (Nat.mod_lt _ hW) (Nat.mod_lt _ hW) (hu.2 i) (hv.2 i)

private theorem computableInLogSpace_all_list {γ β : Type} {enc : γ ↪ List Bool}
    (l : List β) {f : β → γ → Bool}
    (hf : ∀ b ∈ l, ComputableInLogSpace (f b) enc encBool) :
    ComputableInLogSpace (fun x => l.all fun b => f b x) enc encBool := by
  induction l with
  | nil => exact const true
  | cons b bs ih =>
    have hb := hf b (List.mem_cons_self ..)
    have hbs := ih fun b' hb' => hf b' (List.mem_cons_of_mem b hb')
    exact ((of_finite (encIn := encProd encBool encBool) fun p : Bool × Bool => p.1 && p.2).comp
      (pair hb hbs)).congr_fun fun _ => rfl

private theorem computableInLogSpace_any_list {γ β : Type} {enc : γ ↪ List Bool}
    (l : List β) {f : β → γ → Bool}
    (hf : ∀ b ∈ l, ComputableInLogSpace (f b) enc encBool) :
    ComputableInLogSpace (fun x => l.any fun b => f b x) enc encBool := by
  induction l with
  | nil => exact const false
  | cons b bs ih =>
    have hb := hf b (List.mem_cons_self ..)
    have hbs := ih fun b' hb' => hf b' (List.mem_cons_of_mem b hb')
    exact ((of_finite (encIn := encProd encBool encBool) fun p : Bool × Bool => p.1 || p.2).comp
      (pair hb hbs)).congr_fun fun _ => rfl

private theorem computableInLogSpace_validCfg {γ : Type} {enc : γ ↪ List Bool}
    {n u : γ → ℕ} (qCard c : ℕ)
    (hn : ComputableInLogSpace n enc encUnary)
    (hu : ComputableInLogSpace u enc encUnary) :
    ComputableInLogSpace (fun x => validCfg (k := k) qCard c (n x) (u x)) enc encBool := by
  have hW : ComputableInLogSpace (fun x => wBound c (n x)) enc encUnary := by
    logspace [wBound, sBound]
  have hCB : ComputableInLogSpace (fun x => cellBound c (n x)) enc encUnary := by
    logspace [cellBound, wBound, sBound, tBound]
  have hV : ComputableInLogSpace (fun x => vBound k qCard c (n x)) enc encUnary := by
    logspace [vBound]
  have hall : ComputableInLogSpace (fun x =>
      (List.finRange k).all fun i => validTape (wBound c (n x)) (tapeVal qCard c (n x) (u x) i))
      enc encBool :=
    computableInLogSpace_all_list (List.finRange k) fun i _ =>
      computableInLogSpace_validTape hW (by logspace [tapeVal, tapePack])
  logspace [validCfg]

private theorem computableInLogSpace_transCheck {γ : Type} {enc : γ ↪ List Bool}
    (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ)
    {w : γ → List Bool} {u v : γ → ℕ} (t : SymTransition k Bool State)
    (hw : ComputableInLogSpace w enc encBits)
    (hu : ComputableInLogSpace u enc encUnary)
    (hv : ComputableInLogSpace v enc encUnary) :
    ComputableInLogSpace (fun x => transCheck eQ c (w x) t (u x) (v x)) enc encBool := by
  have hn : ComputableInLogSpace (fun x => (w x).length) enc encUnary := bitsLength.comp hw
  have hW : ComputableInLogSpace (fun x => wBound c (w x).length) enc encUnary := by
    logspace [wBound, sBound]
  have hCB : ComputableInLogSpace (fun x => cellBound c (w x).length) enc encUnary := by
    logspace [cellBound, wBound, sBound, tBound]
  have hiu : ComputableInLogSpace (fun x => inpIdx (Fintype.card State) (w x).length (u x))
      enc encUnary := by logspace [inpIdx]
  have hiv : ComputableInLogSpace (fun x => inpIdx (Fintype.card State) (w x).length (v x))
      enc encUnary := by logspace [inpIdx]
  have him := computableInLogSpace_inputMoveCheck t.inputMove hw hiu hiv
  have hall : ComputableInLogSpace (fun x => (List.finRange k).all fun i =>
      workMoveCheck (wBound c (w x).length) (t.workMove i)
        (headIdx (Fintype.card State) c (w x).length (u x) i)
        (tapeVal (Fintype.card State) c (w x).length (u x) i)
        (headIdx (Fintype.card State) c (w x).length (v x) i)
        (tapeVal (Fintype.card State) c (w x).length (v x) i)) enc encBool :=
    computableInLogSpace_all_list (List.finRange k) fun i _ =>
      computableInLogSpace_workMoveCheck (t.workMove i) hW
        (h₁ := fun x => headIdx (Fintype.card State) c (w x).length (u x) i)
        (t₁ := fun x => tapeVal (Fintype.card State) c (w x).length (u x) i)
        (h₂ := fun x => headIdx (Fintype.card State) c (w x).length (v x) i)
        (t₂ := fun x => tapeVal (Fintype.card State) c (w x).length (v x) i)
        (by logspace [headIdx, tapePack]) (by logspace [tapeVal, tapePack])
        (by logspace [headIdx, tapePack]) (by logspace [tapeVal, tapePack])
  logspace [transCheck, stateIdx]

/-- Directed configuration-graph edge predicate: `u → v` for valid configuration transitions when
`v < vBound`, and `u → vBound` when `u` is a valid accepting configuration. -/
def cfgEdgeBool (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ)
    (trList : List (SymTransition k Bool State)) (accList : List ℕ)
    (w : List Bool) (u v : ℕ) : Bool :=
  let V := vBound k (Fintype.card State) c w.length
  if decide (v < V) then
    validCfg (k := k) (Fintype.card State) c w.length u &&
      validCfg (k := k) (Fintype.card State) c w.length v &&
      trList.any fun t => transCheck eQ c w t u v
  else
    decide (v = V) && validCfg (k := k) (Fintype.card State) c w.length u &&
      accList.any fun q => decide (stateIdx (Fintype.card State) u = q)

/-- The configuration-graph vertex bound `vBound` is computable in logspace. -/
theorem computableInLogSpace_vBound {α : Type} {enc : α ↪ List Bool} (k qCard c : ℕ) :
    ComputableInLogSpace (fun a : α => vBound k qCard c (enc a).length) enc encUnary := by
  have hw : ComputableInLogSpace (fun a : α => enc a) enc encBits :=
    of_eq (f := enc) (encIn := enc) (encMid := encBits) fun _ => rfl
  have hn : ComputableInLogSpace (fun a : α => (enc a).length) enc encUnary := bitsLength.comp hw
  logspace [vBound, cellBound, wBound, sBound, tBound]

/-- The encoded initial configuration is computable in logspace. -/
theorem computableInLogSpace_startCfg {α : Type} {enc : α ↪ List Bool}
    (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ) (stm : MultiTapeSTM k Bool State) :
    ComputableInLogSpace (fun a => encodeCfg eQ c (stm.initCfg (enc a))) enc encUnary := by
  have hw : ComputableInLogSpace (fun a : α => enc a) enc encBits :=
    of_eq (f := enc) (encIn := enc) (encMid := encBits) fun _ => rfl
  have hn : ComputableInLogSpace (fun a : α => (enc a).length) enc encUnary := bitsLength.comp hw
  have hS : ComputableInLogSpace (fun a : α => sBound c (enc a).length) enc encUnary := by
    logspace [sBound]
  have hCB : ComputableInLogSpace (fun a : α => cellBound c (enc a).length) enc encUnary := by
    logspace [cellBound, wBound, sBound, tBound]
  have hsum : ComputableInLogSpace (fun a : α => ∑ i : Fin k,
      sBound c (enc a).length * cellBound c (enc a).length ^ i.val) enc encUnary := by
    have hfold (l : List (Fin k)) : ComputableInLogSpace (fun a : α =>
        (l.map fun i => sBound c (enc a).length * cellBound c (enc a).length ^ i.val).sum)
        enc encUnary := by
      induction l with
      | nil => exact const 0
      | cons i is ih =>
        simp only [List.map_cons, List.sum_cons]
        logspace
    exact (hfold (List.finRange k)).congr_fun fun a => by rw [← Fin.sum_univ_def]
  have hfn : ComputableInLogSpace (fun a : α => (eQ stm.q₀).val + Fintype.card State *
      (1 + ((enc a).length + 2) *
        ∑ i : Fin k, sBound c (enc a).length * cellBound c (enc a).length ^ i.val))
      enc encUnary := by logspace
  refine hfn.congr_fun fun a => ?_
  have hzero : encodeTape (sBound c (enc a).length) (fun _ => none) = 0 := by
    simp [encodeTape, encodeSym]
  simp [encodeCfg, hzero]

/-- The configuration-graph edge predicate `cfgEdgeBool` is computable in logspace. -/
theorem computableInLogSpace_cfgEdgeBool {α : Type} {enc : α ↪ List Bool}
    (eQ : State ≃ Fin (Fintype.card State)) (c : ℕ)
    (trList : List (SymTransition k Bool State)) (accList : List ℕ) :
    ComputableInLogSpace
      (fun z : α × ℕ × ℕ => cfgEdgeBool eQ c trList accList (enc z.1) z.2.1 z.2.2)
      (encProd enc (encProd encUnary encUnary)) encBool := by
  let encZ := encProd enc (encProd encUnary encUnary)
  have hza : ComputableInLogSpace (fun z : α × ℕ × ℕ => z.1) encZ enc := fst _ _
  have hzu : ComputableInLogSpace (fun z : α × ℕ × ℕ => z.2.1) encZ encUnary :=
    (fst encUnary encUnary).comp' (snd _ _)
  have hzv : ComputableInLogSpace (fun z : α × ℕ × ℕ => z.2.2) encZ encUnary :=
    (snd encUnary encUnary).comp' (snd _ _)
  have hw : ComputableInLogSpace (fun a : α => enc a) enc encBits :=
    of_eq (f := enc) (encIn := enc) (encMid := encBits) fun _ => rfl
  have hzw : ComputableInLogSpace (fun z : α × ℕ × ℕ => enc z.1) encZ encBits := hw.comp' hza
  have hzn : ComputableInLogSpace (fun z : α × ℕ × ℕ => (enc z.1).length) encZ encUnary :=
    (bitsLength.comp hw).comp' hza
  have hzV : ComputableInLogSpace (fun z : α × ℕ × ℕ => vBound k (Fintype.card State) c
      (enc z.1).length) encZ encUnary := (computableInLogSpace_vBound k _ c).comp' hza
  have hvu := computableInLogSpace_validCfg (k := k) (Fintype.card State) c hzn hzu
  have hvv := computableInLogSpace_validCfg (k := k) (Fintype.card State) c hzn hzv
  have htr : ComputableInLogSpace (fun z : α × ℕ × ℕ =>
      trList.any fun t => transCheck eQ c (enc z.1) t z.2.1 z.2.2) encZ encBool :=
    computableInLogSpace_any_list trList fun t _ =>
      computableInLogSpace_transCheck eQ c t hzw hzu hzv
  have hacc : ComputableInLogSpace (fun z : α × ℕ × ℕ =>
      accList.any fun q => decide (stateIdx (Fintype.card State) z.2.1 = q)) encZ encBool :=
    computableInLogSpace_any_list accList fun q _ => by logspace [stateIdx]
  exact (ComputableInLogSpace.ite (by logspace) (by logspace) (by logspace)).congr_fun fun _ => rfl

omit [Fintype State] in
private theorem computationPath_fit {c : ℕ} {stm : MultiTapeSTM k Bool State} {w : List Bool}
    (hsp_all : stm.RunsInSpace w (sBound c w.length)) (p : stm.ComputationPath w)
    (j : Fin (p.toRunPath.length + 1)) :
    (∀ i : Fin k, -(sBound c w.length : ℤ) ≤ (p.toRunPath j).workTapePos i ∧
      (p.toRunPath j).workTapePos i ≤ sBound c w.length) ∧
    (∀ i : Fin k, ∀ z : ℤ, sBound c w.length < z.natAbs →
      (p.toRunPath j).workTapes i z = none) := by
  let pj : stm.ComputationPath w :=
    ⟨p.toRunPath.take j, by rw [RelSeries.head_take]; exact p.head_eq⟩
  have hlast : pj.toRunPath.last = p.toRunPath j := RelSeries.last_take _ _
  have hle (i : Fin k) : PeekingMultiTapeNTM.RunPath.workTapeSpace pj.toRunPath i ≤
      sBound c w.length :=
    (Finset.single_le_sum (f := fun t => PeekingMultiTapeNTM.RunPath.workTapeSpace pj.toRunPath t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hsp_all pj)
  have hbd (i : Fin k) := PeekingMultiTapeNTM.RunPath.natAbs_lt_workTapeSpace pj.toRunPath i
    (fun _ => by rw [pj.head_eq]; rfl) (by rw [pj.head_eq]; rfl)
  exact ⟨fun i => by have := (hbd i).1.trans_le (hle i); rw [hlast] at this; omega,
    fun i z hz => by_contra fun hne => by
      have := (hbd i).2 z (hlast.symm ▸ hne); have := hle i; omega⟩

/-- Forward completeness: accepting computation paths induce equivalence-closure paths to
`vBound`. -/
theorem cfgGraph_eqvGen_of_accepts (eQ : State ≃ Fin (Fintype.card State))
    (hqPos : 0 < Fintype.card State) (c : ℕ) (stm : MultiTapeSTM k Bool State)
    {trList : List (SymTransition k Bool State)} (htrMem : ∀ t, t ∈ trList ↔ stm.Tr t)
    {accList : List ℕ}
    (haccMem : ∀ u, (accList.any fun q => decide (stateIdx (Fintype.card State) u = q)) =
      stm.accept (eQ.symm ⟨stateIdx (Fintype.card State) u, Nat.mod_lt _ hqPos⟩))
    {w : List Bool} (hsp_all : stm.RunsInSpace w (sBound c w.length)) (hacc_w : stm.Accepts w) :
    let V := vBound k (Fintype.card State) c w.length
    EqvGen (fun x y => x < V + 1 ∧ y < V + 1 ∧ cfgEdgeBool eQ c trList accList w x y = true)
      (encodeCfg eQ c (stm.initCfg w)) V := by
  intro V
  obtain ⟨cAcc, hreach, hacc⟩ := hacc_w
  obtain ⟨p, hp⟩ := PeekingMultiTapeNTM.exists_computationPath_of_reflTransGen hreach
  have hfit := computationPath_fit hsp_all p
  have hpath : ∀ m (hm : m < p.toRunPath.length + 1),
      EqvGen (fun x y => x < V + 1 ∧ y < V + 1 ∧ cfgEdgeBool eQ c trList accList w x y = true)
        (encodeCfg eQ c (stm.initCfg w)) (encodeCfg eQ c (p.toRunPath ⟨m, hm⟩)) := by
    intro m
    induction m with
    | zero => intro hm; rw [show p.toRunPath ⟨0, hm⟩ = stm.initCfg w from p.head_eq]; exact .refl _
    | succ m ih =>
      intro hm
      have hm' : m < p.toRunPath.length + 1 := by omega
      obtain ⟨h1h, h1s⟩ := hfit ⟨m, hm'⟩
      obtain ⟨h2h, h2s⟩ := hfit ⟨m + 1, hm⟩
      set u := encodeCfg eQ c (p.toRunPath ⟨m, hm'⟩)
      set v := encodeCfg eQ c (p.toRunPath ⟨m + 1, hm⟩)
      have huv : u < V ∧ v < V := ⟨encodeCfg_lt eQ c _ h1h, encodeCfg_lt eQ c _ h2h⟩
      have hv1 := validCfg_encodeCfg eQ c _ h1h
      have hv2 := validCfg_encodeCfg eQ c _ h2h
      obtain ⟨t, ht, hts⟩ := p.toRunPath.step ⟨m, by omega⟩
      have htc : transCheck eQ c w t u v = true := by
        rw [transCheck_iff eQ hqPos c w t hv1 hv2,
          decodeCfg_encodeCfg eQ hqPos c _ h1h h1s, decodeCfg_encodeCfg eQ hqPos c _ h2h h2s]
        exact hts
      refine (ih hm').trans _ _ _ (.rel _ _ ⟨huv.1.trans (Nat.lt_succ_self _),
        huv.2.trans (Nat.lt_succ_self _), ?_⟩)
      simp only [cfgEdgeBool, V, huv.2, decide_true, ↓reduceIte, Bool.and_eq_true, List.any_eq_true]
      exact ⟨⟨hv1, hv2⟩, t, (htrMem t).mpr ht, htc⟩
  have h1h : ∀ i, -(sBound c w.length : ℤ) ≤ cAcc.workTapePos i ∧
      cAcc.workTapePos i ≤ sBound c w.length := hp ▸ (hfit (Fin.last p.toRunPath.length)).1
  have hu_lt : encodeCfg eQ c cAcc < V := encodeCfg_lt eQ c cAcc h1h
  have hu_val := validCfg_encodeCfg eQ c cAcc h1h
  have hu_st := (decode_encodeCfg eQ c cAcc h1h).1
  have hreach_acc := (congrArg (encodeCfg eQ c) hp) ▸
    hpath p.toRunPath.length (Nat.lt_succ_self _)
  refine hreach_acc.trans _ _ _ (.rel _ _
    ⟨hu_lt.trans (Nat.lt_succ_self _), Nat.lt_succ_self _, ?_⟩)
  simp only [cfgEdgeBool, V, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
    hu_val, Bool.true_and, haccMem]
  have hdec_st : eQ.symm ⟨stateIdx (Fintype.card State) (encodeCfg eQ c cAcc),
      Nat.mod_lt _ hqPos⟩ = cAcc.state :=
    eQ.injective (Fin.ext (by simpa using hu_st))
  rwa [hdec_st]

/-- Soundness: undirected reachability to `vBound` in the configuration graph implies acceptance,
using syntactic symmetry of `stm` to orient reversed edges. -/
theorem cfgGraph_accepts_of_eqvGen (eQ : State ≃ Fin (Fintype.card State))
    (hqPos : 0 < Fintype.card State) (c : ℕ) (stm : MultiTapeSTM k Bool State)
    {trList : List (SymTransition k Bool State)} (htrMem : ∀ t, t ∈ trList ↔ stm.Tr t)
    {accList : List ℕ}
    (haccMem : ∀ u, (accList.any fun q => decide (stateIdx (Fintype.card State) u = q)) =
      stm.accept (eQ.symm ⟨stateIdx (Fintype.card State) u, Nat.mod_lt _ hqPos⟩))
    {w : List Bool}
    (heqv : EqvGen (fun x y => x < vBound k (Fintype.card State) c w.length + 1 ∧
        y < vBound k (Fintype.card State) c w.length + 1 ∧
        cfgEdgeBool eQ c trList accList w x y = true)
      (encodeCfg eQ c (stm.initCfg w)) (vBound k (Fintype.card State) c w.length)) :
    stm.Accepts w := by
  set V := vBound k (Fintype.card State) c w.length
  have hstart_head : ∀ i : Fin k, -(sBound c w.length : ℤ) ≤ (stm.initCfg w).workTapePos i ∧
      (stm.initCfg w).workTapePos i ≤ sBound c w.length := fun _ => ⟨by simp, by simp⟩
  have hedge : ∀ u v, cfgEdgeBool eQ c trList accList w u v = true →
      (v < V ∧ validCfg (k := k) (Fintype.card State) c w.length u = true ∧
        validCfg (k := k) (Fintype.card State) c w.length v = true ∧
        stm.Step (decodeCfg eQ hqPos c w u) (decodeCfg eQ hqPos c w v)) ∨
      (v = V ∧ validCfg (k := k) (Fintype.card State) c w.length u = true ∧
        stm.accept (decodeCfg (k := k) eQ hqPos c w u).state = true) := by
    intro u v huv
    by_cases hlt : v < V
    · simp only [cfgEdgeBool, V, hlt, decide_true, ↓reduceIte, Bool.and_eq_true,
        List.any_eq_true] at huv
      obtain ⟨⟨hvu, hvv⟩, t, ht, htc⟩ := huv
      exact Or.inl ⟨hlt, hvu, hvv, t, (htrMem t).mp ht,
        (transCheck_iff eQ hqPos c w t hvu hvv).mp htc⟩
    · simp only [cfgEdgeBool, V, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq, haccMem] at huv
      exact Or.inr ⟨huv.1.1, huv.1.2, huv.2⟩
  rw [← reflTransGen_symmGen] at heqv
  have hinv : ∀ x, ReflTransGen (SymmGen (fun x y => x < V + 1 ∧ y < V + 1 ∧
      cfgEdgeBool eQ c trList accList w x y = true)) (encodeCfg eQ c (stm.initCfg w)) x →
      stm.Accepts w ∨ (x < V ∧ validCfg (k := k) (Fintype.card State) c w.length x = true ∧
        ReflTransGen stm.Step (stm.initCfg w) (decodeCfg eQ hqPos c w x)) := by
    intro x hx
    induction hx with
    | refl =>
      refine Or.inr ⟨encodeCfg_lt eQ c _ hstart_head, validCfg_encodeCfg eQ c _ hstart_head, ?_⟩
      rw [decodeCfg_encodeCfg eQ hqPos c _ hstart_head fun _ _ _ => rfl]
    | @tail y z _ hyz ih =>
      rcases ih with hAcc | ⟨hy_lt, _, hy_reach⟩
      · exact Or.inl hAcc
      · rcases hyz with ⟨_, _, hyzE⟩ | ⟨_, _, hzyE⟩
        · rcases hedge y z hyzE with ⟨hz_lt, _, hz_val, hstep⟩ | ⟨_, _, hacc⟩
          · exact Or.inr ⟨hz_lt, hz_val, hy_reach.tail hstep⟩
          · exact Or.inl ⟨decodeCfg eQ hqPos c w y, hy_reach, hacc⟩
        · rcases hedge z y hzyE with ⟨_, hz_val, _, hstep⟩ | ⟨hyV, _, _⟩
          · have hz_lt : z < V := by
              simp only [validCfg, Bool.and_eq_true, decide_eq_true_eq] at hz_val
              exact hz_val.1
            exact Or.inr ⟨hz_lt, hz_val, hy_reach.tail (stm.symmetric.step_symm hstep)⟩
          · exact absurd hyV (Nat.ne_of_lt hy_lt)
  rcases hinv V heqv with hAcc | ⟨hVlt, _, _⟩
  · exact hAcc
  · exact absurd hVlt (lt_irrefl _)

end ConfigGraph

end Cslib.Complexity.SymCfgGraph
