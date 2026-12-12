/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.CutCNF
public import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.PackedLayout
public import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Branching CNF compilation for cut-bounded witness circuits

Internal module for `CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB`.
Compiles a `PackedSpec` instance and a cut-bounded `B₂` witness circuit into `poly(|x|)`
`(K_chk + 1)`-CNFs on at most `τ + 3 * |cut|` variables such that the packed formula is satisfied
by the witness circuit iff every branch CNF is unsatisfiable (`∉ KSAT (K_chk + 1)`), and
certifies polynomial-time computability of the compiler `allBranchCNFsOfSpec`.
-/

public section

namespace Cslib.Complexity.BoundedTreewidthCircuitLB

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Logic.PL Cslib.Circuits Cslib.BitonicSort
open Cslib.Complexity.CookLevin.Quasilinear

/-! ### Bit-string indexing and substitution primitives -/

/-- Big-endian `r`-bit encoding of `u : ℕ`, matching `BitString.binaryValue`. -/
def natToBitString (r u : ℕ) : BitString r :=
  fun i => u.testBit (r - 1 - i.val)

private theorem ofFn_natToBitString {r u : ℕ} (hu : u < 2 ^ r) :
    List.ofFn (natToBitString r u) = BitString.binaryWord r u := by
  have hrev := BitString.binaryWord_reverse_eq_lowBits hu
  have hbw : BitString.binaryWord r u = (BitString.lowBits r u).reverse := by
    rw [← hrev, List.reverse_reverse]
  rw [hbw]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_ofFn, natToBitString, List.getElem_reverse, BitString.lowBits,
    List.getElem_map, List.getElem_range, List.length_map, List.length_range]

/-- Evaluating `BitString.binaryValue` on `List.ofFn (natToBitString r u)` recovers `u`. -/
theorem binaryValue_ofFn_natToBitString {r u : ℕ} (hu : u < 2 ^ r) :
    BitString.binaryValue (List.ofFn (natToBitString r u)) = u := by
  rw [ofFn_natToBitString hu, BitString.binaryValue_binaryWord]

/-- Two assignments agreeing below `B` evaluate every CNF with variables `< B` identically. -/
theorem eval_congr_of_vars_lt {φ : CNF ℕ} {B : ℕ}
    (hB : ∀ cl ∈ φ, ∀ lit ∈ cl, lit.1 < B) {f g : ℕ → Bool} (hfg : ∀ w < B, f w = g w) :
    φ.eval f = φ.eval g := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  refine forall₂_congr fun cl hcl => ?_
  rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  exact exists_congr fun lit => and_congr_right fun hlit => by rw [hfg lit.1 (hB cl hcl lit hlit)]

private theorem testBit_partner (e w k : ℕ) :
    (partner e w).testBit k = (w.testBit k ^^ decide (k = e)) := by
  unfold partner
  split_ifs with hb
  · rw [Nat.testBit_sub_two_pow hb k]
    by_cases hke : k = e
    · subst hke; simp [hb]
    · simp [hke]
  · have hbf : w.testBit e = false := Bool.eq_false_iff.mpr hb
    have hset : (w + 2 ^ e).testBit e = true := by
      rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, hbf]; rfl
    have hsub := Nat.testBit_sub_two_pow hset k
    rw [Nat.add_sub_cancel] at hsub
    by_cases hke : k = e
    · subst hke; simp [hset, hbf]
    · simp only [hke, decide_false, Bool.bne_false, ne_eq, not_false_eq_true, decide_true,
        Bool.and_true] at hsub ⊢
      exact hsub.symm

private theorem testBit_low_eq (e w k : ℕ) :
    (low e w).testBit k = (w.testBit k && decide (k ≠ e)) := by
  unfold low
  split_ifs with hb
  · exact Nat.testBit_sub_two_pow hb k
  · have hbf : w.testBit e = false := Bool.eq_false_iff.mpr hb
    by_cases hke : k = e
    · subst hke; simp [hbf]
    · simp [hke]

private theorem testBit_add_two_pow_mul {τ lowVal high : ℕ} (hlow : lowVal < 2 ^ τ) (k : ℕ) :
    (lowVal + 2 ^ τ * high).testBit k =
      if k < τ then lowVal.testBit k else high.testBit (k - τ) := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlow]

private def bitsToNat : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, σ => bitsToNat n σ + if σ n then 2 ^ n else 0

private theorem bitsToNat_lt (τ : ℕ) (σ : ℕ → Bool) : bitsToNat τ σ < 2 ^ τ := by
  induction τ with
  | zero => simp [bitsToNat]
  | succ n ih => simp only [bitsToNat, pow_succ]; split_ifs <;> omega

private theorem testBit_bitsToNat (τ : ℕ) (σ : ℕ → Bool) (k : ℕ) :
    (bitsToNat τ σ).testBit k = if k < τ then σ k else false := by
  induction τ with
  | zero => simp [bitsToNat]
  | succ n ih =>
    unfold bitsToNat
    by_cases hσ : σ n = true
    · rw [ite_eq_left hσ]
      have hlt := bitsToNat_lt n σ
      have heq : bitsToNat n σ + 2 ^ n = bitsToNat n σ + 2 ^ n * 1 := by ring
      rw [heq, testBit_add_two_pow_mul hlt, ih]
      by_cases hkn : k < n
      · simp [hkn, show k < n + 1 by omega]
      · by_cases hke : k = n
        · subst hke; simp [hσ]
        · have hbit : (1 : ℕ).testBit (k - n) = false :=
            Nat.testBit_lt_two_pow
              ((by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hkn, show ¬ k < n + 1 by omega, hbit]
    · rw [ite_eq_right hσ, Nat.add_zero, ih]
      by_cases hkn : k < n
      · simp [hkn, show k < n + 1 by omega]
      · by_cases hke : k = n
        · subst hke; simp [Bool.eq_false_iff.mpr hσ]
        · simp [hkn, show ¬ k < n + 1 by omega]

private def wireIsConst (τ r mode param w : ℕ) : Bool :=
  decide (w < r) &&
    let k := r - 1 - w
    (decide (τ ≤ k) || (mode == 0) || ((mode == 2) && decide (k ≤ param)) ||
      ((mode == 4) && (k == param)))

private def wireConstVal (τ r mode param high constLow w : ℕ) : Bool :=
  let k := r - 1 - w
  if τ ≤ k then high.testBit (k - τ)
  else if mode == 0 then constLow.testBit k
  else if mode == 2 then k == param
  else false

private def wireFlip (τ r mode param w : ℕ) : Bool :=
  decide (w < r) &&
    let k := r - 1 - w
    (decide (k < τ) && (mode == 3) && (k == param))

private def wireVar (τ r copyIdx cutLen w : ℕ) : ℕ :=
  if w < r then r - 1 - w else τ + copyIdx * cutLen + (w - r)

private def substClauseBy (isC cVal flipF : ℕ → Bool) (varF : ℕ → ℕ) (cl : Clause ℕ) : CNF ℕ :=
  if cl.any fun lit => isC lit.1 && (cVal lit.1 == lit.2) then []
  else [cl.flatMap fun lit =>
    if isC lit.1 then [] else [(varF lit.1, lit.2 ^^ flipF lit.1)]]

private def substCNFBy (isC cVal flipF : ℕ → Bool) (varF : ℕ → ℕ) (φ : CNF ℕ) : CNF ℕ :=
  φ.flatMap (substClauseBy isC cVal flipF varF)

private theorem eval_substCNFBy (isC cVal flipF : ℕ → Bool) (varF : ℕ → ℕ)
    (φ : CNF ℕ) (σ : ℕ → Bool) :
    (substCNFBy isC cVal flipF varF φ).eval σ =
      φ.eval fun w => if isC w then cVal w else σ (varF w) ^^ flipF w := by
  rw [Bool.eq_iff_iff, substCNFBy, CNF.eval_flatMap_eq_true_iff, CNF.eval_eq_true_iff]
  refine forall₂_congr fun cl _ => ?_
  unfold substClauseBy
  split_ifs with hany
  · simp only [CNF.eval_nil, true_iff]
    obtain ⟨lit, hlit, hsat⟩ := List.any_eq_true.mp hany
    rw [Bool.and_eq_true, beq_iff_eq] at hsat
    rw [Clause.eval_eq_true_iff]
    exact ⟨lit, hlit, by simp [hsat.1, hsat.2]⟩
  · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_eq_true_iff,
      List.mem_flatMap]
    have hno : ∀ lit ∈ cl, isC lit.1 = true → cVal lit.1 ≠ lit.2 := fun lit hlit hc heq =>
      hany (List.any_eq_true.mpr ⟨lit, hlit, by simp [hc, heq]⟩)
    constructor
    · rintro ⟨lit', ⟨lit, hlit, hmem⟩, hev⟩
      split_ifs at hmem with hc
      · exact nomatch hmem
      · rw [List.mem_singleton] at hmem; subst hmem
        refine ⟨lit, hlit, ?_⟩; rw [ite_eq_right hc]
        cases hσ : σ (varF lit.1) <;> cases hf : flipF lit.1 <;> cases hs : lit.2 <;> simp_all
    · rintro ⟨lit, hlit, hev⟩
      by_cases hc : isC lit.1 = true
      · rw [ite_eq_left hc] at hev; exact absurd hev (hno lit hlit hc)
      · refine ⟨(varF lit.1, lit.2 ^^ flipF lit.1), ⟨lit, hlit, by simp [hc]⟩, ?_⟩
        rw [ite_eq_right hc] at hev
        cases hσ : σ (varF lit.1) <;> cases hf : flipF lit.1 <;> cases hs : lit.2 <;> simp_all

private theorem substCNFBy_width_and_vars (isC cVal flipF : ℕ → Bool) (varF : ℕ → ℕ)
    {φ : CNF ℕ} {K B : ℕ} (hK : ∀ cl ∈ φ, cl.length ≤ K)
    (hB : ∀ cl ∈ φ, ∀ lit ∈ cl, isC lit.1 = false → varF lit.1 < B) :
    (∀ cl ∈ substCNFBy isC cVal flipF varF φ, cl.length ≤ K) ∧
    (∀ cl ∈ substCNFBy isC cVal flipF varF φ, ∀ lit ∈ cl, lit.1 < B) := by
  have hflat_le : ∀ (cl : Clause ℕ),
      (cl.flatMap fun lit => if isC lit.1 then [] else
        [(varF lit.1, lit.2 ^^ flipF lit.1)]).length ≤ cl.length := by
    intro cl; induction cl with
    | nil => simp
    | cons lit rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega
  constructor
  · intro cl hcl
    obtain ⟨cl₀, hcl₀, hmem⟩ := List.mem_flatMap.mp hcl
    unfold substClauseBy at hmem; split_ifs at hmem
    · exact nomatch hmem
    · rw [List.mem_singleton] at hmem; subst hmem; exact (hflat_le cl₀).trans (hK cl₀ hcl₀)
  · intro cl hcl lit hlit
    obtain ⟨cl₀, hcl₀, hmem⟩ := List.mem_flatMap.mp hcl
    unfold substClauseBy at hmem; split_ifs at hmem
    · exact nomatch hmem
    · rw [List.mem_singleton] at hmem; subst hmem
      obtain ⟨lit₀, hlit₀, hmem'⟩ := List.mem_flatMap.mp hlit
      split_ifs at hmem' with hc
      · exact nomatch hmem'
      · rw [List.mem_singleton] at hmem'; subst hmem'
        exact hB cl₀ hcl₀ lit₀ hlit₀ (Bool.eq_false_iff.mpr hc)

private def substLitCopy (τ r copyIdx cutLen : ℕ) (cnfF cnfT : CNF ℕ)
    (mode param high constLow : ℕ) (sign : Bool) : CNF ℕ :=
  substCNFBy (wireIsConst τ r mode param) (wireConstVal τ r mode param high constLow)
    (wireFlip τ r mode param) (wireVar τ r copyIdx cutLen) (if sign then cnfF else cnfT)

private theorem substLitCopy_width_and_vars {τ r copyIdx cutLen K : ℕ} {cnfF cnfT : CNF ℕ}
    (hcopy : copyIdx < 3)
    (hF : (∀ cl ∈ cnfF, cl.length ≤ K) ∧ (∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < r + cutLen))
    (hT : (∀ cl ∈ cnfT, cl.length ≤ K) ∧ (∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < r + cutLen))
    (mode param high constLow : ℕ) (sign : Bool) :
    let φ := substLitCopy τ r copyIdx cutLen cnfF cnfT mode param high constLow sign
    (∀ cl ∈ φ, cl.length ≤ K) ∧ (∀ cl ∈ φ, ∀ lit ∈ cl, lit.1 < τ + 3 * cutLen) := by
  have hsrc : (∀ cl ∈ (if sign then cnfF else cnfT), cl.length ≤ K) ∧
      (∀ cl ∈ (if sign then cnfF else cnfT), ∀ lit ∈ cl, lit.1 < r + cutLen) := by
    cases sign
    · exact hT
    · exact hF
  refine substCNFBy_width_and_vars _ _ _ _ hsrc.1 fun cl hcl lit hlit hnc => ?_
  have hlt := hsrc.2 cl hcl lit hlit
  unfold wireVar; split_ifs with hwr
  · unfold wireIsConst at hnc
    simp only [hwr, decide_true, Bool.true_and, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hnc
    omega
  · have h1 : copyIdx * cutLen + cutLen ≤ 3 * cutLen := by
      rw [show 3 * cutLen = 2 * cutLen + cutLen by ring]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right cutLen (by omega)) cutLen
    omega

private def WireModeRel (τ t mode param constLow lowVal : ℕ) : Prop :=
  (mode = 0 ∧ lowVal = constLow ∧ constLow < 2 ^ τ) ∨
  (mode = 1 ∧ lowVal = t) ∨
  (mode = 2 ∧ lowVal = t + 1 ∧ param < τ ∧ (∀ j < param, t.testBit j = true) ∧
    t.testBit param = false) ∨
  (mode = 3 ∧ lowVal = partner param t ∧ param < τ) ∨
  (mode = 4 ∧ lowVal = low param t ∧ param < τ)

private theorem lowVal_lt_of_wireModeRel {τ t mode param constLow lowVal : ℕ}
    (ht : t < 2 ^ τ) (hm : WireModeRel τ t mode param constLow lowVal) : lowVal < 2 ^ τ := by
  rcases hm with ⟨_, rfl, hc⟩ | ⟨_, rfl⟩ | ⟨_, rfl, hp, _, hfp⟩ | ⟨_, rfl, hp⟩ | ⟨_, rfl, hp⟩
  · exact hc
  · exact ht
  · have hne : t ≠ 2 ^ τ - 1 := fun heq => by
      rw [heq, Nat.testBit_two_pow_sub_one, decide_eq_true hp] at hfp
      exact Bool.false_ne_true hfp.symm
    have : 1 ≤ 2 ^ τ := Nat.one_le_two_pow
    omega
  · exact partner_lt hp ht
  · exact (low_le param t).trans_lt ht

private theorem wireSubst_eq {τ r copyIdx cutLen t mode param high constLow lowVal : ℕ}
    (ht : t < 2 ^ τ) (hm : WireModeRel τ t mode param constLow lowVal)
    (σ : ℕ → Bool) (hσ : ∀ k < τ, σ k = t.testBit k)
    (z : Fin cutLen → Bool) (hz : ∀ i : Fin cutLen, σ (τ + copyIdx * cutLen + i.val) = z i)
    {w : ℕ} (hw : w < r + cutLen) :
    (if wireIsConst τ r mode param w then wireConstVal τ r mode param high constLow w
      else σ (wireVar τ r copyIdx cutLen w) ^^ wireFlip τ r mode param w) =
    (if hwr : w < r then natToBitString r (lowVal + 2 ^ τ * high) ⟨w, hwr⟩
      else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) := by
  have hlow_lt := lowVal_lt_of_wireModeRel ht hm
  by_cases hwr : w < r
  · simp only [hwr, ↓reduceDIte, natToBitString, testBit_add_two_pow_mul hlow_lt]
    set k := r - 1 - w with hk_def
    have hk_eq : r - 1 - w = k := hk_def.symm
    by_cases hkτ : τ ≤ k
    · simp only [wireIsConst, wireConstVal, hwr, decide_true, Bool.true_and, hk_eq, hkτ,
        Bool.true_or, ↓reduceIte, show ¬ k < τ by omega]
    · have hklt : k < τ := by omega
      rcases hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hp, hones, hfp⟩ |
        ⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, hp⟩
      · simp [wireIsConst, wireConstVal, hwr, hk_eq, hkτ, hklt]
      · simp [wireIsConst, wireFlip, wireVar, hwr, hk_eq, hkτ, hklt, hσ k hklt]
      · rw [Nat.testBit_add_one_of_lowest hfp hones k]
        by_cases hkp : k ≤ param
        · simp only [wireIsConst, wireConstVal, hwr, decide_true, Bool.true_and, hk_eq, hkτ,
            decide_false, Bool.false_or, beq_self_eq_true, hkp, Bool.and_self, Bool.or_true,
            ↓reduceIte, hklt, beq_iff_eq]
          by_cases hke : k = param
          · subst hke; simp [hfp]
          · simp [hke, hones k (by omega)]
        · simp only [wireIsConst, wireFlip, wireVar, hwr, decide_true, hk_eq, hkτ,
            decide_false, hkp, Bool.and_false, Bool.or_false,
            show (2 == 0) = false by decide, show (2 == 4) = false by decide,
            show (2 == 3) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Bool.xor_false, hklt]
          exact hσ k hklt
      · rw [testBit_partner]
        simp only [wireIsConst, wireFlip, wireVar, hwr, decide_true, Bool.true_and, hk_eq, hkτ,
          decide_false, show (3 == 0) = false by decide, show (3 == 2) = false by decide,
          show (3 == 4) = false by decide, Bool.false_and, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte, hklt, beq_self_eq_true]
        rw [hσ k hklt]
        by_cases hke : k = param
        · subst hke; simp
        · simp [hke, beq_eq_false_iff_ne.mpr hke]
      · rw [testBit_low_eq]
        by_cases hke : k = param
        · subst hke; simp [wireIsConst, wireConstVal, hwr, hk_eq, hkτ, hklt]
        · simp only [wireIsConst, wireFlip, wireVar, hwr, decide_true, hk_eq, hkτ,
            decide_false, show (4 == 0) = false by decide, show (4 == 2) = false by decide,
            show (4 == 3) = false by decide, Bool.false_and, beq_self_eq_true,
            beq_eq_false_iff_ne.mpr hke, Bool.and_false, Bool.or_false, Bool.false_eq_true,
            ↓reduceIte, Bool.xor_false, hklt, hke, ne_eq, not_false_eq_true, decide_true,
            Bool.and_true]
          exact hσ k hklt
  · have hwc : w - r < cutLen := by omega
    simp only [wireIsConst, wireFlip, wireVar, hwr, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hwc, Bool.xor_false]
    exact hz ⟨w - r, hwc⟩

/-! ### Carry and range unit-clause families -/

private def carryUnits (p : ℕ) : CNF ℕ :=
  ((List.range p).map fun k => [(k, true)]) ++ [[(p, false)]]

private theorem carryUnits_width_vars {K τ p : ℕ} (hK : 1 ≤ K) (hp : p < τ) :
    (∀ cl ∈ carryUnits p, cl.length ≤ K) ∧ (∀ cl ∈ carryUnits p, ∀ lit ∈ cl, lit.1 < τ) := by
  constructor
  · intro cl hcl
    simp only [carryUnits, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hcl
    rcases hcl with ⟨k, _, rfl⟩ | rfl <;> simp [hK]
  · intro cl hcl lit hlit
    simp only [carryUnits, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hcl
    rcases hcl with ⟨k, hk, rfl⟩ | rfl
    · rw [List.mem_singleton] at hlit; subst hlit; omega
    · rw [List.mem_singleton] at hlit; subst hlit; exact hp

private theorem eval_carryUnits_iff (p : ℕ) (σ : ℕ → Bool) :
    (carryUnits p).eval σ = true ↔ (∀ k < p, σ k = true) ∧ σ p = false := by
  simp [carryUnits, CNF.eval_append, CNF.eval_map_eq_true_iff]

private theorem exists_lowest_false_lt {τ t : ℕ} (ht : t < 2 ^ τ - 1) :
    ∃ p < τ, (∀ k < p, t.testBit k = true) ∧ t.testBit p = false := by
  classical
  have hex : ∃ p, t.testBit p = false ∧ p < τ := by
    by_contra hall; push Not at hall
    have heq : t = 2 ^ τ - 1 := by
      refine Nat.eq_of_testBit_eq fun k => ?_
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hk : k < τ
      · rw [decide_eq_true hk]
        exact Bool.eq_true_of_not_eq_false fun hf => by have := hall k hf; omega
      · rw [decide_eq_false hk]
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (show t < 2 ^ τ by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).2, fun k hk => ?_, (Nat.find_spec hex).1⟩
  have hnot := Nat.find_min hex hk
  exact Bool.eq_true_of_not_eq_false fun hf => hnot ⟨hf, hk.trans (Nat.find_spec hex).2⟩

private def geUnits (τ a d : ℕ) : CNF ℕ :=
  if d = τ then (List.range τ).map fun k => [(k, a.testBit k)]
  else if a.testBit d then [[]]
  else [(d, true)] :: (List.range (τ - (d + 1))).map fun i => [(d + 1 + i, a.testBit (d + 1 + i))]

private theorem geUnits_width_vars {K τ a d : ℕ} (hK : 1 ≤ K) (hd : d < τ + 1) :
    (∀ cl ∈ geUnits τ a d, cl.length ≤ K) ∧ (∀ cl ∈ geUnits τ a d, ∀ lit ∈ cl, lit.1 < τ) := by
  unfold geUnits; split_ifs with hdτ ha
  · refine ⟨fun cl hcl => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hcl; simp [hK],
      fun cl hcl lit hlit => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
        rw [List.mem_range] at hk; rw [List.mem_singleton] at hlit; subst hlit; exact hk⟩
  · exact ⟨fun cl hcl => by rw [List.mem_singleton] at hcl; subst hcl; simp,
      fun cl hcl _ hlit => by rw [List.mem_singleton] at hcl; subst hcl; exact nomatch hlit⟩
  · refine ⟨fun cl hcl => by
        rcases List.mem_cons.mp hcl with rfl | hcl
        · simp [hK]
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcl; simp [hK],
      fun cl hcl lit hlit => by
        rcases List.mem_cons.mp hcl with rfl | hcl
        · rw [List.mem_singleton] at hlit; subst hlit; omega
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcl
          rw [List.mem_range] at hi; rw [List.mem_singleton] at hlit; subst hlit; omega⟩

private theorem lt_of_high_bit_lt {τ a b d : ℕ} (ha : a < 2 ^ τ) (hb : b < 2 ^ τ)
    (_hd : d < τ) (had : a.testBit d = false) (hbd : b.testBit d = true)
    (hhi : ∀ k, d < k → k < τ → b.testBit k = a.testBit k) : a < b := by
  have hq : a / 2 ^ (d + 1) = b / 2 ^ (d + 1) := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.add_comm j (d + 1)]
    by_cases hj : d + 1 + j < τ
    · exact (hhi (d + 1 + j) (by omega) hj).symm
    · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  have ha_mod : a / 2 ^ d % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at had; omega
  have hb_mod : b / 2 ^ d % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbd; exact hbd
  have ha_div : a / 2 ^ d = 2 * (a / 2 ^ (d + 1)) := by
    have h1 := Nat.div_add_mod (a / 2 ^ d) 2
    rw [ha_mod, Nat.div_div_eq_div_mul, ← pow_succ] at h1; omega
  have hb_div : b / 2 ^ d = 2 * (b / 2 ^ (d + 1)) + 1 := by
    have h1 := Nat.div_add_mod (b / 2 ^ d) 2
    rw [hb_mod, Nat.div_div_eq_div_mul, ← pow_succ] at h1; omega
  have ha_lt := Nat.mod_lt a (Nat.two_pow_pos d)
  have ha_eq := Nat.div_add_mod a (2 ^ d)
  have hb_eq := Nat.div_add_mod b (2 ^ d)
  have hmul : 2 ^ d * (a / 2 ^ d + 1) ≤ 2 ^ d * (b / 2 ^ d) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmul; omega

private theorem eval_geUnits_sound {τ a d t : ℕ} (ha : a < 2 ^ τ) (ht : t < 2 ^ τ)
    (hd : d < τ + 1) {σ : ℕ → Bool} (hσ : ∀ k < τ, σ k = t.testBit k)
    (hev : (geUnits τ a d).eval σ = true) : a ≤ t := by
  unfold geUnits at hev; split_ifs at hev with hdτ had
  · simp only [CNF.eval_map_eq_true_iff, List.mem_range, Clause.eval_cons, Clause.eval_nil,
      Bool.or_false, Literal.eval_eq_true_iff] at hev
    have heq : a = t := Nat.eq_of_testBit_eq fun k => by
      by_cases hk : k < τ
      · rw [← hσ k hk, hev k hk]
      · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact heq.le
  · simp at hev
  · simp only [CNF.eval_cons, Bool.and_eq_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
      Literal.eval_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_range] at hev
    have hdlt : d < τ := by omega
    refine (lt_of_high_bit_lt ha ht hdlt (Bool.eq_false_iff.mpr had)
      (by rw [← hσ d hdlt]; exact hev.1) fun k hdk hkτ => ?_).le
    have hki := hev.2 (k - (d + 1)) (by omega)
    rw [show d + 1 + (k - (d + 1)) = k by omega, hσ k hkτ] at hki
    exact hki

private theorem exists_eval_geUnits_of_le {τ a t : ℕ} (ha : a < 2 ^ τ) (ht : t < 2 ^ τ)
    (hle : a ≤ t) {σ : ℕ → Bool} (hσ : ∀ k < τ, σ k = t.testBit k) :
    ∃ d < τ + 1, (geUnits τ a d).eval σ = true := by
  classical
  by_cases heq : a = t
  · refine ⟨τ, by omega, ?_⟩
    simp only [geUnits, ↓reduceIte, CNF.eval_map_eq_true_iff, List.mem_range, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff]
    intro k hk; rw [hσ k hk, heq]
  · have hlt : a < t := lt_of_le_of_ne hle heq
    set S := (Finset.range τ).filter fun k => a.testBit k ≠ t.testBit k
    have hS_ne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply heq; refine Nat.eq_of_testBit_eq fun k => ?_
      by_cases hk : k < τ
      · by_contra hne
        have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hne⟩
        rw [hempty] at hmem; exact Finset.notMem_empty k hmem
      · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    set d := S.max' hS_ne
    have hd_mem : d ∈ S := Finset.max'_mem S hS_ne
    have hd_lt : d < τ := Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1
    have hd_ne : a.testBit d ≠ t.testBit d := (Finset.mem_filter.mp hd_mem).2
    have hhi : ∀ k, d < k → k < τ → t.testBit k = a.testBit k := fun k hdk hkτ => by
      by_contra hne
      have := Finset.le_max' S k
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkτ, fun h => hne h.symm⟩)
      omega
    have had : a.testBit d = false := by
      cases ha_d : a.testBit d
      · rfl
      · have htd : t.testBit d = false := by
          cases ht_d : t.testBit d
          · rfl
          · exact absurd (ha_d.trans ht_d.symm) hd_ne
        have hta := lt_of_high_bit_lt ht ha hd_lt htd ha_d fun k hdk hkτ => (hhi k hdk hkτ).symm
        omega
    have htd : t.testBit d = true := by
      cases ht_d : t.testBit d
      · exact absurd (had.trans ht_d.symm) hd_ne
      · rfl
    refine ⟨d, by omega, ?_⟩
    simp only [geUnits, Nat.ne_of_lt hd_lt, ↓reduceIte, had, Bool.false_eq_true, CNF.eval_cons,
      Bool.and_eq_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff,
      CNF.eval_map_eq_true_iff, List.mem_range]
    refine ⟨by rw [hσ d hd_lt, htd], fun i hi => ?_⟩
    rw [hσ (d + 1 + i) (by omega)]; exact hhi (d + 1 + i) (by omega) (by omega)

/-! ### Branch CNF builders and unified three-literal soundness/completeness -/

private def pay0Field (Λ : Layout) (j b : ℕ) : ℕ :=
  if b < Λ.τ + Λ.W then Λ.offPos j + (b - Λ.τ)
  else if b < Λ.τ + Λ.W + 2 then Λ.offTape j + (b - (Λ.τ + Λ.W))
  else Λ.offTape j + 6 + (b - (Λ.τ + Λ.W + 2))

private theorem pay0Field_lt_RB (Λ : Layout) {j b : ℕ} (hj : j < Λ.k) (hb : b < Λ.P) :
    pay0Field Λ j b < Λ.RB := by
  have hP : Λ.P = Λ.τ + Λ.W + 4 := rfl
  have hW : 0 < Λ.W := by unfold Layout.W; omega
  have hC := Λ.C_le_RB
  have htape : Λ.offTape j + 8 ≤ Λ.C := by unfold Layout.offTape Layout.C; omega
  have hpos : Λ.offPos j + Λ.W ≤ Λ.RB := by
    have : Λ.W * j + Λ.W ≤ Λ.W * Λ.k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    unfold Layout.offPos Layout.RB; rw [Nat.mul_comm Λ.k] at *; omega
  unfold pay0Field; split_ifs <;> omega

private theorem packVar_pay0_of_ge (Λ : Layout) (R : ℕ) {j w b : ℕ} (hj : j < Λ.k) (hw : w < Λ.N)
    (hb1 : Λ.τ ≤ b) (hb2 : b < Λ.P) :
    packVar Λ R (Λ.pay0 j w b) = w + Λ.N * (1 + 8 * pay0Field Λ j b) := by
  have hnot : ¬ b < Λ.τ := by omega
  have hlt := pay0Field_lt_RB Λ hj hb2
  unfold Layout.pay0 pay0Field at *
  simp only [hnot, ↓reduceIte]
  split_ifs at hlt ⊢ <;> exact packVar_vRec Λ R hw hlt

private def blockClauseIdxAt (Λ : Layout) (R famIdx inst gIdx s : ℕ) : ℕ :=
  4 * Λ.count .switch + (((famIdx * Λ.MAXI + inst) * Λ.G R + gIdx) * 4 + s)

private theorem blockClauseIdxAt_eq (Λ : Layout) (R : ℕ) (fam : Family) (inst gIdx s : ℕ) :
    blockClauseIdxAt Λ R fam.index inst gIdx s = blockClauseIdx Λ R fam inst gIdx s := rfl

private theorem blockClauseIdx_lt_two_pow_addressBits (Λ : Layout) (R : ℕ) {fam : Family}
    (hsw : fam ≠ .switch) {inst gIdx s : ℕ} (hinst : inst < Λ.count fam) (hg : gIdx < Λ.G R)
    (hs : s < 4) :
    blockClauseIdx Λ R fam inst gIdx s < 2 ^ Λ.addressBits R := by
  have hfi : fam.index < 7 := by cases fam <;> first | decide | exact absurd rfl hsw
  have hM : inst < Λ.MAXI := lt_of_lt_of_le hinst (Λ.count_le_MAXI hsw)
  have h1 : fam.index * Λ.MAXI + inst < 7 * Λ.MAXI := mul_add_lt_mul' hfi hM
  have h2 : (fam.index * Λ.MAXI + inst) * Λ.G R + gIdx < 7 * Λ.MAXI * Λ.G R :=
    mul_add_lt_mul' h1 hg
  have h28 : 7 * Λ.MAXI * Λ.G R * 4 = 28 * Λ.MAXI * Λ.G R := by ring
  have h3 : blockClauseIdx Λ R fam inst gIdx s < 4 * Λ.count .switch + 28 * Λ.MAXI * Λ.G R := by
    unfold blockClauseIdx; omega
  exact h3.trans_le (Nat.le_pow_clog one_lt_two _)

private def fixedClauseBranchCNF (τ r N cutLen : ℕ) (cnfF cnfT : CNF ℕ) (cl : Clause ℕ) : CNF ℕ :=
  let litCopy (c : ℕ) : CNF ℕ :=
    let l := cl.getD c (0, true)
    substLitCopy τ r c cutLen cnfF cnfT 0 0 (l.1 / N) (l.1 % N) l.2
  litCopy 0 ++ litCopy 1 ++ litCopy 2

private def shiftedClauseBranchCNF (τ r N cutLen : ℕ) (cnfF cnfT : CNF ℕ) (units : CNF ℕ)
    (p : ℕ) (cl₀ : Clause ℕ) : CNF ℕ :=
  let litCopy (c : ℕ) : CNF ℕ :=
    let l := cl₀.getD c (0, true)
    let low₀ := l.1 % N
    let high₀ := l.1 / N
    let mode := if high₀ % 8 = 0 then 0 else if low₀ = 0 then 1 else 2
    substLitCopy τ r c cutLen cnfF cnfT mode p high₀ low₀ l.2
  units ++ litCopy 0 ++ litCopy 1 ++ litCopy 2

private def switchUnits (τ ℓ b : ℕ) (bBit : Bool) : CNF ℕ :=
  if ℓ = 0 ∧ b < τ then [[(b, bBit)]] else []

private def switchBranchCNF (Λ : Layout) (r cutLen : ℕ) (cnfF cnfT : CNF ℕ)
    (j ℓ b s : ℕ) (bBit : Bool) : CNF ℕ :=
  let τ := Λ.τ
  let e := Λ.expo ℓ
  let oHigh := 2 + 8 * ((j * Λ.L + ℓ) * Λ.P + b)
  let cHigh := 3 + 8 * (j * Λ.L + ℓ)
  let aMode := if ℓ = 0 ∧ b < τ then 0 else 3
  let aHigh :=
    if ℓ = 0 ∧ b < τ then (if bBit ^^ decide (b = e) then 0 else 8)
    else if ℓ = 0 then 1 + 8 * pay0Field Λ j b
    else 2 + 8 * ((j * Λ.L + (ℓ - 1)) * Λ.P + b)
  let bMode := if ℓ = 0 ∧ b < τ then 0 else 1
  let bHigh :=
    if ℓ = 0 ∧ b < τ then (if bBit then 0 else 8)
    else if ℓ = 0 then 1 + 8 * pay0Field Λ j b
    else 2 + 8 * ((j * Λ.L + (ℓ - 1)) * Λ.P + b)
  let mk (copyIdx mode param high : ℕ) (sign : Bool) : CNF ℕ :=
    substLitCopy τ r copyIdx cutLen cnfF cnfT mode param high 0 sign
  let body : CNF ℕ :=
    if s = 0 then
      mk 0 4 e cHigh false ++ mk 1 aMode e aHigh false ++ mk 2 1 0 oHigh true
    else if s = 1 then
      mk 0 4 e cHigh false ++ mk 1 aMode e aHigh true ++ mk 2 1 0 oHigh false
    else if s = 2 then
      mk 0 4 e cHigh true ++ mk 1 bMode 0 bHigh false ++ mk 2 1 0 oHigh true
    else
      mk 0 4 e cHigh true ++ mk 1 bMode 0 bHigh true ++ mk 2 1 0 oHigh false
  switchUnits τ ℓ b bBit ++ body

private def fixedInstPairs (Λ : Layout) (n : ℕ) : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0)] ++
    ((List.range n).map fun t => (4, t)) ++
    ((List.range Λ.k).map fun j => (6, j * Λ.N))

private def shiftedInstPairs (Λ : Layout) : List (ℕ × ℕ) :=
  [(3, 0)] ++
    ((List.range Λ.k).map fun j => (5, j)) ++
    ((List.range Λ.k).map fun j => (6, j * Λ.N + 1))

private def allBranchCNFsFromTemplates (spec : PackedSpec) (x : List Bool) (cnfF cnfT : CNF ℕ)
    (cutLen : ℕ) : List (CNF ℕ) :=
  let Λ := spec.layout x
  let R := spec.D.pairs.length
  let r := packedWidthR Λ R
  let fixedCNFs : List (CNF ℕ) :=
    (fixedInstPairs Λ x.length).flatMap fun fi =>
      (List.range (Λ.G R)).flatMap fun gIdx =>
        (List.range 4).map fun s =>
          fixedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT
            (packedClauseAt Λ spec.D (x[·]?) (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s))
  let shiftedCNFs : List (CNF ℕ) :=
    (shiftedInstPairs Λ).flatMap fun fi =>
      (List.range (Λ.G R)).flatMap fun gIdx =>
        (List.range 4).flatMap fun s =>
          let cl₀ := packedClauseAt Λ spec.D (fun _ => none)
            (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s)
          (List.range Λ.τ).map fun p =>
            shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT (carryUnits p) p cl₀
  let inSymGeCNFs : List (CNF ℕ) :=
    (List.range (Λ.G R)).flatMap fun gIdx =>
      (List.range 4).flatMap fun s =>
        let cl₀ := packedClauseAt Λ spec.D (fun _ => none) (blockClauseIdxAt Λ R 4 0 gIdx s)
        (List.range (Λ.τ + 1)).map fun d =>
          shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT (geUnits Λ.τ x.length d) 0 cl₀
  let switchCNFs : List (CNF ℕ) :=
    (List.range Λ.k).flatMap fun j =>
      (List.range Λ.L).flatMap fun ℓ =>
        (List.range Λ.P).flatMap fun b =>
          (List.range 4).flatMap fun s =>
            (if ℓ = 0 ∧ b < Λ.τ then [false, true] else [false]).map fun bBit =>
              switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s bBit
  fixedCNFs ++ shiftedCNFs ++ inSymGeCNFs ++ switchCNFs

private theorem numVars_le_of_forall_lit_lt {φ : CNF ℕ} {B : ℕ}
    (h : ∀ cl ∈ φ, ∀ lit ∈ cl, lit.1 < B) : φ.numVars ≤ B := by
  rw [← CNF.length_distinctVars, ← List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)]
  have hsub : φ.distinctVars.toFinset ⊆ Finset.range B := by
    intro v hv
    rw [Finset.mem_range]
    have hv' : v ∈ φ.vars := (CNF.mem_distinctVars).mp (List.mem_toFinset.mp hv)
    obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hv'
    obtain ⟨cl, hcl, hlit'⟩ := List.mem_flatten.mp hlit
    exact h cl hcl lit hlit'
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range B)

private def combineBranchAssign (τ cutLen t : ℕ) (z0 z1 z2 : Fin cutLen → Bool) (v : ℕ) : Bool :=
  if v < τ then t.testBit v
  else if h0 : v - τ < cutLen then z0 ⟨v - τ, h0⟩
  else if h1 : v - (τ + cutLen) < cutLen then z1 ⟨v - (τ + cutLen), h1⟩
  else if h2 : v - (τ + 2 * cutLen) < cutLen then z2 ⟨v - (τ + 2 * cutLen), h2⟩
  else false

private theorem combineBranchAssign_lt {τ cutLen t : ℕ} (z0 z1 z2 : Fin cutLen → Bool)
    {k : ℕ} (hk : k < τ) :
    combineBranchAssign τ cutLen t z0 z1 z2 k = t.testBit k := by
  simp [combineBranchAssign, hk]

private theorem combineBranchAssign_copy {τ cutLen t : ℕ} (z0 z1 z2 : Fin cutLen → Bool)
    (i : Fin cutLen) :
    combineBranchAssign τ cutLen t z0 z1 z2 (τ + 0 * cutLen + i.val) = z0 i ∧
    combineBranchAssign τ cutLen t z0 z1 z2 (τ + 1 * cutLen + i.val) = z1 i ∧
    combineBranchAssign τ cutLen t z0 z1 z2 (τ + 2 * cutLen + i.val) = z2 i := by
  refine ⟨?_, ?_, ?_⟩
  · have hnot : ¬ (τ + 0 * cutLen + i.val < τ) := by omega
    have h0 : τ + 0 * cutLen + i.val - τ < cutLen := by omega
    simp only [combineBranchAssign, hnot, ↓reduceIte, h0, ↓reduceDIte]
    congr 1; ext; dsimp only; omega
  · have hnot : ¬ (τ + 1 * cutLen + i.val < τ) := by omega
    have h0 : ¬ (τ + 1 * cutLen + i.val - τ < cutLen) := by omega
    have h1 : τ + 1 * cutLen + i.val - (τ + cutLen) < cutLen := by omega
    simp only [combineBranchAssign, hnot, ↓reduceIte, h0, h1, ↓reduceDIte]
    congr 1; ext; dsimp only; omega
  · have hnot : ¬ (τ + 2 * cutLen + i.val < τ) := by omega
    have h0 : ¬ (τ + 2 * cutLen + i.val - τ < cutLen) := by omega
    have h1 : ¬ (τ + 2 * cutLen + i.val - (τ + cutLen) < cutLen) := by omega
    have h2 : τ + 2 * cutLen + i.val - (τ + 2 * cutLen) < cutLen := by omega
    simp only [combineBranchAssign, hnot, ↓reduceIte, h0, h1, h2, ↓reduceDIte]
    congr 1; ext; dsimp only; omega

private theorem clause_eval_three_eq_false_iff (f : ℕ → Bool) {cl : Clause ℕ}
    (hlen : cl.length = 3) :
    cl.eval f = false ↔
      f (cl.getD 0 (0, true)).1 = !(cl.getD 0 (0, true)).2 ∧
      f (cl.getD 1 (0, true)).1 = !(cl.getD 1 (0, true)).2 ∧
      f (cl.getD 2 (0, true)).1 = !(cl.getD 2 (0, true)).2 := by
  rcases cl with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff,
      List.getD_cons_zero, List.getD_cons_succ, Literal.eval]
    cases f l0.1 <;> cases f l1.1 <;> cases f l2.1 <;>
      cases l0.2 <;> cases l1.2 <;> cases l2.2 <;> decide
  · simp at hlen

private theorem eval_substLitCopy_iff {τ r copyIdx cutLen t mode param high constLow lowVal : ℕ}
    {cnfF cnfT : CNF ℕ} {evalW : BitString r → Bool}
    (hF_vars : ∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (hT_vars : ∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (heval : ∀ (y : BitString r) (target : Bool), evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < r then y ⟨w, hw⟩
          else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) = true)
    (ht : t < 2 ^ τ) (hm : WireModeRel τ t mode param constLow lowVal) (sign : Bool) :
    (∀ (σ : ℕ → Bool), (∀ k < τ, σ k = t.testBit k) →
      (substLitCopy τ r copyIdx cutLen cnfF cnfT mode param high constLow sign).eval σ = true →
      evalW (natToBitString r (lowVal + 2 ^ τ * high)) = !sign) ∧
    (evalW (natToBitString r (lowVal + 2 ^ τ * high)) = !sign →
      ∃ z : Fin cutLen → Bool, ∀ (σ : ℕ → Bool), (∀ k < τ, σ k = t.testBit k) →
        (∀ i : Fin cutLen, σ (τ + copyIdx * cutLen + i.val) = z i) →
        (substLitCopy τ r copyIdx cutLen cnfF cnfT mode param high constLow sign).eval σ =
          true) := by
  have hsrc_eq : (if sign then cnfF else cnfT) = (if !sign then cnfT else cnfF) := by
    cases sign <;> rfl
  have hsrc_vars : ∀ cl ∈ (if !sign then cnfT else cnfF), ∀ lit ∈ cl, lit.1 < r + cutLen := by
    cases sign
    · exact hT_vars
    · exact hF_vars
  constructor
  · intro σ hσ hsat
    rw [heval]
    refine ⟨fun i => σ (τ + copyIdx * cutLen + i.val), ?_⟩
    rw [substLitCopy, hsrc_eq, eval_substCNFBy] at hsat
    exact (eval_congr_of_vars_lt hsrc_vars fun w hw =>
      (wireSubst_eq ht hm σ hσ (fun i => σ (τ + copyIdx * cutLen + i.val))
        (fun _ => rfl) hw).symm).trans hsat
  · intro hW
    obtain ⟨z, hz⟩ := (heval _ _).mp hW
    refine ⟨z, fun σ hσ hσz => ?_⟩
    rw [substLitCopy, hsrc_eq, eval_substCNFBy]
    exact (eval_congr_of_vars_lt hsrc_vars fun w hw => wireSubst_eq ht hm σ hσ z hσz hw).trans hz

/-- Unified soundness and completeness for any 3-literal branch CNF
`units ++ copy0 ++ copy1 ++ copy2` at a single `t < 2 ^ τ`. -/
private theorem threeCopyBranch_sat_iff {τ r cutLen t : ℕ} {cnfF cnfT : CNF ℕ}
    {evalW : BitString r → Bool}
    (hF_vars : ∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (hT_vars : ∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (heval : ∀ (y : BitString r) (target : Bool), evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < r then y ⟨w, hw⟩
          else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) = true)
    (ht : t < 2 ^ τ) {m0 p0 h0 c0 lv0 m1 p1 h1 c1 lv1 m2 p2 h2 c2 lv2 : ℕ}
    {s0 s1 s2 : Bool}
    (hr0 : WireModeRel τ t m0 p0 c0 lv0) (hr1 : WireModeRel τ t m1 p1 c1 lv1)
    (hr2 : WireModeRel τ t m2 p2 c2 lv2) :
    let v0 := lv0 + 2 ^ τ * h0; let v1 := lv1 + 2 ^ τ * h1; let v2 := lv2 + 2 ^ τ * h2
    let φ0 := substLitCopy τ r 0 cutLen cnfF cnfT m0 p0 h0 c0 s0
    let φ1 := substLitCopy τ r 1 cutLen cnfF cnfT m1 p1 h1 c1 s1
    let φ2 := substLitCopy τ r 2 cutLen cnfF cnfT m2 p2 h2 c2 s2
    (∀ σ : ℕ → Bool, (∀ k < τ, σ k = t.testBit k) →
      CNF.eval σ (φ0 ++ φ1 ++ φ2) = true →
      Clause.eval (fun v => evalW (natToBitString r v)) [(v0, s0), (v1, s1), (v2, s2)] =
        false) ∧
    (Clause.eval (fun v => evalW (natToBitString r v)) [(v0, s0), (v1, s1), (v2, s2)] =
        false →
      ∃ z0 z1 z2 : Fin cutLen → Bool,
        CNF.eval (combineBranchAssign τ cutLen t z0 z1 z2) (φ0 ++ φ1 ++ φ2) = true) := by
  intro v0 v1 v2 φ0 φ1 φ2
  constructor
  · intro σ hσ hsat
    simp only [CNF.eval_append, Bool.and_eq_true] at hsat
    have h0' := (eval_substLitCopy_iff hF_vars hT_vars heval ht hr0 s0).1 σ hσ hsat.1.1
    have h1' := (eval_substLitCopy_iff hF_vars hT_vars heval ht hr1 s1).1 σ hσ hsat.1.2
    have h2' := (eval_substLitCopy_iff hF_vars hT_vars heval ht hr2 s2).1 σ hσ hsat.2
    exact (clause_eval_three_eq_false_iff (fun v => evalW (natToBitString r v)) rfl).mpr
      (by simpa only [List.getD_cons_zero, List.getD_cons_succ] using ⟨h0', h1', h2'⟩)
  · intro hfalse
    have htrip :=
      (clause_eval_three_eq_false_iff (fun v => evalW (natToBitString r v)) rfl).mp hfalse
    simp only [List.getD_cons_zero, List.getD_cons_succ] at htrip
    obtain ⟨h0', h1', h2'⟩ := htrip
    obtain ⟨z0, hz0⟩ := (eval_substLitCopy_iff hF_vars hT_vars heval ht hr0 s0).2 h0'
    obtain ⟨z1, hz1⟩ := (eval_substLitCopy_iff hF_vars hT_vars heval ht hr1 s1).2 h1'
    obtain ⟨z2, hz2⟩ := (eval_substLitCopy_iff hF_vars hT_vars heval ht hr2 s2).2 h2'
    refine ⟨z0, z1, z2, ?_⟩
    simp only [CNF.eval_append, Bool.and_eq_true]
    exact ⟨⟨hz0 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
        (fun i => (combineBranchAssign_copy z0 z1 z2 i).1),
      hz1 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
        (fun i => (combineBranchAssign_copy z0 z1 z2 i).2.1)⟩,
      hz2 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
        (fun i => (combineBranchAssign_copy z0 z1 z2 i).2.2)⟩

private theorem eval_tautClause_relabel (f : ℕ → Bool) (g : ℕ → ℕ) :
    (Layout.tautClause.relabel g).eval f = true := by
  simp only [Layout.tautClause, Clause.relabel, List.map_cons, List.map_nil, Prod.map,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval]
  cases f (g 0) <;> rfl

/-! ### Per-family branch-equivalence specifications -/

private theorem switch_packedClauseAt_eq (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {j ℓ b s t : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L) (hb : b < Λ.P) (hs : s < 4) (ht : t < Λ.N) :
    let R := D.pairs.length
    let e := Λ.expo ℓ
    let o := t + Λ.N * (2 + 8 * ((j * Λ.L + ℓ) * Λ.P + b))
    let c := low e t + Λ.N * (3 + 8 * (j * Λ.L + ℓ))
    let a := packVar Λ R (Λ.arrAt j ℓ (partner e t) b)
    let bV := packVar Λ R (Λ.arrAt j ℓ t b)
    packedClauseAt Λ D X (4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s) =
      if s = 0 then [(c, false), (a, false), (o, true)]
      else if s = 1 then [(c, false), (a, true), (o, false)]
      else if s = 2 then [(c, true), (bV, false), (o, true)]
      else [(c, true), (bV, true), (o, false)] := by
  have hN0 := layout_N_pos Λ; have hL0 := layout_L_pos Λ; have hP0 := layout_P_pos Λ
  set R := D.pairs.length; set e := Λ.expo ℓ
  set inst := ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b
  have hinst_lt : inst < Λ.count .switch :=
    mul_add_lt_mul' (mul_add_lt_mul' (mul_add_lt_mul' hj hℓ) ht) hb
  have hi_lt : 4 * inst + s < 4 * Λ.countAt Family.switch.index := by rw [Λ.countAt_index]; omega
  have hdiv4 : (4 * inst + s) / 4 = inst := by
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hs, add_zero]
  have hmod4 : (4 * inst + s) % 4 = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have hmodP : inst % Λ.P = b := by
    dsimp only [inst]; rw [Nat.mul_comm _ Λ.P, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have hdivP : inst / Λ.P = (j * Λ.L + ℓ) * Λ.N + t := by
    dsimp only [inst]; rw [Nat.mul_comm _ Λ.P, Nat.mul_add_div hP0, Nat.div_eq_of_lt hb, add_zero]
  have hmodN : inst / Λ.P % Λ.N = t := by
    rw [hdivP, Nat.mul_comm _ Λ.N, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  have hdivN : inst / Λ.P / Λ.N = j * Λ.L + ℓ := by
    rw [hdivP, Nat.mul_comm _ Λ.N, Nat.mul_add_div hN0, Nat.div_eq_of_lt ht, add_zero]
  have hmodL : inst / Λ.P / Λ.N % Λ.L = ℓ := by
    rw [hdivN, Nat.mul_comm _ Λ.L, Nat.mul_add_mod, Nat.mod_eq_of_lt hℓ]
  have hdivL : inst / Λ.P / Λ.N / Λ.L = j := by
    rw [hdivN, Nat.mul_comm _ Λ.L, Nat.mul_add_div hL0, Nat.div_eq_of_lt hℓ, add_zero]
  have ho : packVar Λ R (Λ.arrAt j (ℓ + 1) t b) =
      t + Λ.N * (2 + 8 * ((j * Λ.L + ℓ) * Λ.P + b)) := by
    simp only [Layout.arrAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact packVar_vArr Λ R hj hℓ ht hb
  have hc : packVar Λ R (Λ.vFlag j ℓ (low e t)) = low e t + Λ.N * (3 + 8 * (j * Λ.L + ℓ)) :=
    packVar_vFlag Λ R hj hℓ ((low_le e t).trans_lt ht)
  unfold packedClauseAt Layout.clauseAt
  rw [ite_eq_left hi_lt, hdiv4, hmod4, Λ.famGatesAt_index]
  simp only [Layout.famGates, Layout.famDefs, Layout.famCons, List.nil_append,
    List.getD_cons_zero, hmodP, hmodN, hmodL, hdivL]
  unfold Gate.clause
  simp only [show Gate.Op.mux ≠ .and by decide, show Gate.Op.mux ≠ .or by decide,
    show Gate.Op.mux ≠ .xor by decide, show Gate.Op.mux ≠ .xnor by decide,
    show Gate.Op.mux ≠ .not by decide, ↓reduceIte]
  split_ifs <;>
    simp only [Clause.relabel, List.map_cons, List.map_nil, Prod.map, id_eq, ho, hc, e, R]

private theorem switch_arrAt_wireModeRel (Λ : Layout) (R : ℕ) {j ℓ b t : ℕ}
    (hj : j < Λ.k) (hℓ : ℓ < Λ.L) (hb : b < Λ.P) (ht : t < Λ.N) (bBit : Bool)
    (hbit : ℓ = 0 ∧ b < Λ.τ → t.testBit b = bBit) :
    let e := Λ.expo ℓ
    let aMode := if ℓ = 0 ∧ b < Λ.τ then 0 else 3
    let aHigh :=
      if ℓ = 0 ∧ b < Λ.τ then (if bBit ^^ decide (b = e) then 0 else 8)
      else if ℓ = 0 then 1 + 8 * pay0Field Λ j b
      else 2 + 8 * ((j * Λ.L + (ℓ - 1)) * Λ.P + b)
    let bMode := if ℓ = 0 ∧ b < Λ.τ then 0 else 1
    let bHigh :=
      if ℓ = 0 ∧ b < Λ.τ then (if bBit then 0 else 8)
      else if ℓ = 0 then 1 + 8 * pay0Field Λ j b
      else 2 + 8 * ((j * Λ.L + (ℓ - 1)) * Λ.P + b)
    (∃ lowVal, packVar Λ R (Λ.arrAt j ℓ (partner e t) b) = lowVal + 2 ^ Λ.τ * aHigh ∧
      WireModeRel Λ.τ t aMode e 0 lowVal) ∧
    (∃ lowVal, packVar Λ R (Λ.arrAt j ℓ t b) = lowVal + 2 ^ Λ.τ * bHigh ∧
      WireModeRel Λ.τ t bMode 0 0 lowVal) := by
  have hN0 := layout_N_pos Λ; have hN_eq : Λ.N = 2 ^ Λ.τ := rfl
  have he : Λ.expo ℓ < Λ.τ := Λ.expo_lt hℓ
  have hp_lt : partner (Λ.expo ℓ) t < Λ.N := partner_lt he ht
  constructor
  · by_cases h0b : ℓ = 0 ∧ b < Λ.τ
    · rcases h0b with ⟨rfl, hbτ⟩
      refine ⟨0, ?_, Or.inl ⟨by simp [hbτ], rfl, hN0⟩⟩
      have hpb : (partner (Λ.expo 0) t).testBit b = (bBit ^^ decide (b = Λ.expo 0)) := by
        rw [testBit_partner, hbit ⟨rfl, hbτ⟩]
      simp only [hbτ, and_self, ↓reduceIte, Layout.arrAt, Layout.pay0, hpb, zero_add]
      cases bBit ^^ decide (b = Λ.expo 0)
      · simp [Layout.vFF, packVar_one, hN_eq]
      · simp [Layout.vTT, packVar_zero]
    · refine ⟨partner (Λ.expo ℓ) t, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [h0b], rfl, he⟩)))⟩
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        simp only [↓reduceIte, show ¬ b < Λ.τ by omega, and_false, Layout.arrAt]
        exact packVar_pay0_of_ge Λ R hj hp_lt (by omega) hb
      · simp only [↓reduceIte, hℓ0, Layout.arrAt]
        exact packVar_vArr Λ R hj (by omega) hp_lt hb
  · by_cases h0b : ℓ = 0 ∧ b < Λ.τ
    · refine ⟨0, ?_, Or.inl ⟨by simp [h0b], rfl, hN0⟩⟩
      simp only [h0b.1, h0b.2, and_self, ↓reduceIte, Layout.arrAt, Layout.pay0, hbit h0b, zero_add]
      cases bBit
      · simp [Layout.vFF, packVar_one, hN_eq]
      · simp [Layout.vTT, packVar_zero]
    · refine ⟨t, ?_, Or.inr (Or.inl ⟨by simp [h0b], rfl⟩)⟩
      by_cases hℓ0 : ℓ = 0
      · simp only [↓reduceIte, hℓ0, show ¬ b < Λ.τ by omega, and_false, Layout.arrAt]
        exact packVar_pay0_of_ge Λ R hj ht (by omega) hb
      · simp only [↓reduceIte, hℓ0, Layout.arrAt]
        exact packVar_vArr Λ R hj (by omega) ht hb

private theorem switchBranchCNF_spec (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {r cutLen : ℕ} {cnfF cnfT : CNF ℕ} {evalW : BitString r → Bool}
    (hF_vars : ∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (hT_vars : ∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (heval : ∀ (y : BitString r) (target : Bool), evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < r then y ⟨w, hw⟩
          else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) = true)
    {j ℓ b s : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L) (hb : b < Λ.P) (hs : s < 4) :
    (∀ t < Λ.N, (packedClauseAt Λ D X
        (4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s)).eval
        (fun v => evalW (natToBitString r v)) = true) ↔
    ∀ bBit ∈ (if ℓ = 0 ∧ b < Λ.τ then [false, true] else [false]),
      ¬ (switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s bBit).Satisfiable := by
  have he : Λ.expo ℓ < Λ.τ := Λ.expo_lt hℓ
  have hstep (t : ℕ) (ht : t < Λ.N) (bBit : Bool) (hbit : ℓ = 0 ∧ b < Λ.τ → t.testBit b = bBit) :
      let fW : ℕ → Bool := fun v => evalW (natToBitString r v)
      let body := (switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s bBit).drop
        (switchUnits Λ.τ ℓ b bBit).length
      (∀ σ : ℕ → Bool, (∀ k < Λ.τ, σ k = t.testBit k) →
        CNF.eval σ body = true →
        (packedClauseAt Λ D X (4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s)).eval fW = false) ∧
      ((packedClauseAt Λ D X (4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s)).eval fW = false →
        ∃ z0 z1 z2 : Fin cutLen → Bool,
          CNF.eval (combineBranchAssign Λ.τ cutLen t z0 z1 z2) body = true) := by
    obtain ⟨⟨aLow, haEq, haRel⟩, ⟨bLow, hbEq, hbRel⟩⟩ :=
      switch_arrAt_wireModeRel Λ D.pairs.length hj hℓ hb ht bBit hbit
    have hoRel : WireModeRel Λ.τ t 1 0 0 t := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hcRel : WireModeRel Λ.τ t 4 (Λ.expo ℓ) 0 (low (Λ.expo ℓ) t) :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, he⟩)))
    have hcl := switch_packedClauseAt_eq Λ D X hj hℓ hb hs ht
    have hN_eq : Λ.N = 2 ^ Λ.τ := rfl
    dsimp only [switchBranchCNF]; rw [List.drop_left, hcl]
    interval_cases s
    · simpa only [↓reduceIte, hN_eq, haEq] using
        threeCopyBranch_sat_iff hF_vars hT_vars heval ht hcRel haRel hoRel (s0 := false)
          (s1 := false) (s2 := true)
    · simpa only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hN_eq, haEq] using
        threeCopyBranch_sat_iff hF_vars hT_vars heval ht hcRel haRel hoRel (s0 := false)
          (s1 := true) (s2 := false)
    · simpa only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hN_eq,
        hbEq] using
        threeCopyBranch_sat_iff hF_vars hT_vars heval ht hcRel hbRel hoRel (s0 := true)
          (s1 := false) (s2 := true)
    · simpa only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hN_eq, hbEq] using
        threeCopyBranch_sat_iff hF_vars hT_vars heval ht hcRel hbRel hoRel (s0 := true)
          (s1 := true) (s2 := false)
  constructor
  · intro hall bBit _ ⟨σ, hσ_sat⟩
    set t := bitsToNat Λ.τ σ
    have ht : t < Λ.N := bitsToNat_lt Λ.τ σ
    have hσ_t : ∀ k < Λ.τ, σ k = t.testBit k := fun k hk => by
      rw [testBit_bitsToNat, ite_eq_left hk]
    have hsplit : switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s bBit =
        switchUnits Λ.τ ℓ b bBit ++
          (switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s bBit).drop
            (switchUnits Λ.τ ℓ b bBit).length := by
      unfold switchBranchCNF; rw [List.drop_left]
    rw [hsplit, CNF.eval_append, Bool.and_eq_true] at hσ_sat
    have hbit : ℓ = 0 ∧ b < Λ.τ → t.testBit b = bBit := fun h0b => by
      have hu := hσ_sat.1
      simp only [switchUnits, h0b, and_self, ↓reduceIte, CNF.eval_cons, CNF.eval_nil,
        Bool.and_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
        Literal.eval_eq_true_iff] at hu
      rw [← hσ_t b h0b.2]; exact hu
    have hf := (hstep t ht bBit hbit).1 σ hσ_t hσ_sat.2
    rw [hall t ht] at hf; exact Bool.false_ne_true hf.symm
  · intro hunsat t ht
    by_contra hne
    set bBit : Bool := if ℓ = 0 ∧ b < Λ.τ then t.testBit b else false
    have hbBit_mem : bBit ∈ (if ℓ = 0 ∧ b < Λ.τ then [false, true] else [false]) := by
      split_ifs with h0b
      · cases t.testBit b <;> simp [bBit, h0b]
      · simp [bBit, h0b]
    have hbit : ℓ = 0 ∧ b < Λ.τ → t.testBit b = bBit := fun h0b => by simp [bBit, h0b]
    obtain ⟨z0, z1, z2, hbody⟩ := (hstep t ht bBit hbit).2 (Bool.eq_false_iff.mpr hne)
    apply hunsat bBit hbBit_mem ⟨combineBranchAssign Λ.τ cutLen t z0 z1 z2, ?_⟩
    have hsplit : switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s bBit =
        switchUnits Λ.τ ℓ b bBit ++
          (switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s bBit).drop
            (switchUnits Λ.τ ℓ b bBit).length := by
      unfold switchBranchCNF; rw [List.drop_left]
    rw [hsplit, CNF.eval_append, Bool.and_eq_true]
    refine ⟨?_, hbody⟩
    unfold switchUnits; split_ifs with h0b
    · simp [combineBranchAssign_lt z0 z1 z2 h0b.2, hbit h0b]
    · rfl

private theorem fixedClauseBranchCNF_spec {τ r cutLen : ℕ} {cnfF cnfT : CNF ℕ}
    {evalW : BitString r → Bool}
    (hF_vars : ∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (hT_vars : ∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (heval : ∀ (y : BitString r) (target : Bool), evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < r then y ⟨w, hw⟩
          else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) = true)
    {cl : Clause ℕ} (hlen : cl.length = 3) :
    cl.eval (fun v => evalW (natToBitString r v)) = true ↔
      ¬ (fixedClauseBranchCNF τ r (2 ^ τ) cutLen cnfF cnfT cl).Satisfiable := by
  have hN0 : 0 < 2 ^ τ := Nat.two_pow_pos τ
  have hcl_eq : cl = [cl.getD 0 (0, true), cl.getD 1 (0, true), cl.getD 2 (0, true)] := by
    rcases cl with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp_all
  have hsplit (c : ℕ) : (cl.getD c (0, true)).1 =
      (cl.getD c (0, true)).1 % 2 ^ τ + 2 ^ τ * ((cl.getD c (0, true)).1 / 2 ^ τ) := by
    have := Nat.div_add_mod (cl.getD c (0, true)).1 (2 ^ τ); omega
  have hlit_eq (c : ℕ) : cl.getD c (0, true) =
      ((cl.getD c (0, true)).1 % 2 ^ τ + 2 ^ τ * ((cl.getD c (0, true)).1 / 2 ^ τ),
        (cl.getD c (0, true)).2) := Prod.ext (hsplit c) rfl
  have hcl_rw : cl =
      [((cl.getD 0 (0, true)).1 % 2 ^ τ + 2 ^ τ * ((cl.getD 0 (0, true)).1 / 2 ^ τ),
          (cl.getD 0 (0, true)).2),
       ((cl.getD 1 (0, true)).1 % 2 ^ τ + 2 ^ τ * ((cl.getD 1 (0, true)).1 / 2 ^ τ),
          (cl.getD 1 (0, true)).2),
       ((cl.getD 2 (0, true)).1 % 2 ^ τ + 2 ^ τ * ((cl.getD 2 (0, true)).1 / 2 ^ τ),
          (cl.getD 2 (0, true)).2)] := by
    conv_lhs => rw [hcl_eq, hlit_eq 0, hlit_eq 1, hlit_eq 2]
  have hrel (t c : ℕ) : WireModeRel τ t 0 0 ((cl.getD c (0, true)).1 % 2 ^ τ)
      ((cl.getD c (0, true)).1 % 2 ^ τ) := Or.inl ⟨rfl, rfl, Nat.mod_lt _ hN0⟩
  constructor
  · intro hcl ⟨σ, hσ_sat⟩
    set t := bitsToNat τ σ
    have hf := (threeCopyBranch_sat_iff hF_vars hT_vars heval (bitsToNat_lt τ σ)
      (hrel t 0) (hrel t 1) (hrel t 2)
      (s0 := (cl.getD 0 (0, true)).2) (s1 := (cl.getD 1 (0, true)).2)
      (s2 := (cl.getD 2 (0, true)).2)).1 σ
      (fun k hk => by rw [testBit_bitsToNat, ite_eq_left hk]) hσ_sat
    rw [← hcl_rw, hcl] at hf; exact Bool.false_ne_true hf.symm
  · intro hunsat; by_contra hne
    rw [hcl_rw] at hne
    obtain ⟨z0, z1, z2, hsat⟩ := (threeCopyBranch_sat_iff hF_vars hT_vars heval hN0
      (hrel 0 0) (hrel 0 1) (hrel 0 2)
      (s0 := (cl.getD 0 (0, true)).2) (s1 := (cl.getD 1 (0, true)).2)
      (s2 := (cl.getD 2 (0, true)).2)).2 (Bool.eq_false_iff.mpr hne)
    exact hunsat ⟨combineBranchAssign τ cutLen 0 z0 z1 z2, hsat⟩

private theorem shiftLit_wireModeRel {τ : ℕ} {cl₀ : Clause ℕ} (hlen : cl₀.length = 3)
    (hlow : ∀ l ∈ cl₀, l.1 % 2 ^ τ ≤ 1) {t p : ℕ} (_ht : t < 2 ^ τ)
    (hcarry : (∃ l ∈ cl₀, (l.1 / 2 ^ τ) % 8 ≠ 0 ∧ l.1 % 2 ^ τ = 1) →
      p < τ ∧ (∀ j < p, t.testBit j = true) ∧ t.testBit p = false)
    {c : ℕ} (hc : c < 3) :
    let l := cl₀.getD c (0, true)
    let low₀ := l.1 % 2 ^ τ; let high₀ := l.1 / 2 ^ τ
    let mode := if high₀ % 8 = 0 then 0 else if low₀ = 0 then 1 else 2
    ∃ lowVal, shiftPacked (2 ^ τ) t l.1 = lowVal + 2 ^ τ * high₀ ∧
      WireModeRel τ t mode p low₀ lowVal := by
  have hN0 : 0 < 2 ^ τ := Nat.two_pow_pos τ
  have hmem : cl₀.getD c (0, true) ∈ cl₀ := List.getD_mem (0, true) (by omega)
  have hle1 : (cl₀.getD c (0, true)).1 % 2 ^ τ ≤ 1 := hlow _ hmem
  set v := (cl₀.getD c (0, true)).1 with hv_def
  have hv_eq : v % 2 ^ τ + 2 ^ τ * (v / 2 ^ τ) = v := by have := Nat.div_add_mod v (2 ^ τ); omega
  have hv_rw : (cl₀.getD c (0, true)).1 = v := hv_def.symm
  by_cases htag : (v / 2 ^ τ) % 8 = 0
  · refine ⟨v % 2 ^ τ, ?_, Or.inl ⟨by simp only [hv_rw, htag, ↓reduceIte], rfl, Nat.mod_lt _ hN0⟩⟩
    unfold shiftPacked; simp only [hv_rw, htag, ↓reduceIte]; exact hv_eq.symm
  · by_cases hl0 : v % 2 ^ τ = 0
    · refine ⟨t, ?_, Or.inr (Or.inl ⟨by simp only [hv_rw, htag, hl0, ↓reduceIte], rfl⟩)⟩
      unfold shiftPacked; simp only [hv_rw, htag, ↓reduceIte, hl0]; omega
    · have hl1 : v % 2 ^ τ = 1 := by omega
      obtain ⟨hp, hones, hfp⟩ := hcarry ⟨cl₀.getD c (0, true), hmem, htag, hl1⟩
      refine ⟨t + 1, ?_, Or.inr (Or.inr (Or.inl
        ⟨by simp only [hv_rw, htag, hl0, ↓reduceIte], rfl, hp, hones, hfp⟩))⟩
      unfold shiftPacked; simp only [hv_rw, htag, ↓reduceIte, hl1]

/-- Unified soundness and completeness for `shiftedClauseBranchCNF` parameterized by a branch
family `(B, unitsFn, pFn)` covering both `carryUnits` (`t < 2^τ - 1`) and `geUnits`
(`a ≤ t < 2^τ`). -/
private theorem shiftedClauseBranchCNF_spec {τ r cutLen B : ℕ} {cnfF cnfT : CNF ℕ}
    {evalW : BitString r → Bool}
    (hF_vars : ∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (hT_vars : ∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (heval : ∀ (y : BitString r) (target : Bool), evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < r then y ⟨w, hw⟩
          else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) = true)
    {P : ℕ → Prop} {unitsFn : ℕ → CNF ℕ} {pFn : ℕ → ℕ} {cl₀ : Clause ℕ}
    (hlen : cl₀.length = 3) (hlow : ∀ l ∈ cl₀, l.1 % 2 ^ τ ≤ 1)
    (hsound : ∀ b < B, ∀ (σ : ℕ → Bool), (unitsFn b).eval σ = true →
      let t := bitsToNat τ σ
      P t ∧ ((∃ l ∈ cl₀, (l.1 / 2 ^ τ) % 8 ≠ 0 ∧ l.1 % 2 ^ τ = 1) →
        pFn b < τ ∧ (∀ j < pFn b, t.testBit j = true) ∧ t.testBit (pFn b) = false))
    (hcomp : ∀ t < 2 ^ τ, P t →
      ∃ b < B,
        ((∃ l ∈ cl₀, (l.1 / 2 ^ τ) % 8 ≠ 0 ∧ l.1 % 2 ^ τ = 1) →
          pFn b < τ ∧ (∀ j < pFn b, t.testBit j = true) ∧ t.testBit (pFn b) = false) ∧
        ∀ σ : ℕ → Bool, (∀ k < τ, σ k = t.testBit k) → (unitsFn b).eval σ = true) :
    (∀ t < 2 ^ τ, P t → (cl₀.relabel (shiftPacked (2 ^ τ) t)).eval
        (fun v => evalW (natToBitString r v)) = true) ↔
    ∀ b < B, ¬ (shiftedClauseBranchCNF τ r (2 ^ τ) cutLen cnfF cnfT
        (unitsFn b) (pFn b) cl₀).Satisfiable := by
  have hrel_eq (t : ℕ) : cl₀.relabel (shiftPacked (2 ^ τ) t) =
      [(shiftPacked (2 ^ τ) t (cl₀.getD 0 (0, true)).1, (cl₀.getD 0 (0, true)).2),
       (shiftPacked (2 ^ τ) t (cl₀.getD 1 (0, true)).1, (cl₀.getD 1 (0, true)).2),
       (shiftPacked (2 ^ τ) t (cl₀.getD 2 (0, true)).1, (cl₀.getD 2 (0, true)).2)] := by
    rcases cl₀ with _ | ⟨⟨a1, a2⟩, _ | ⟨⟨b1, b2⟩, _ | ⟨⟨c1, c2⟩, _ | _⟩⟩⟩ <;>
      simp_all [Clause.relabel]
  constructor
  · intro hall b hb ⟨σ, hσ_sat⟩
    set t := bitsToNat τ σ
    have ht : t < 2 ^ τ := bitsToNat_lt τ σ
    have hσ_t : ∀ k < τ, σ k = t.testBit k := fun k hk => by rw [testBit_bitsToNat, ite_eq_left hk]
    simp only [shiftedClauseBranchCNF, CNF.eval_append, Bool.and_eq_true] at hσ_sat
    obtain ⟨hPt, hcarry⟩ := hsound b hb σ hσ_sat.1.1.1
    obtain ⟨lv0, heq0, hr0⟩ := shiftLit_wireModeRel hlen hlow ht hcarry (by decide : 0 < 3)
    obtain ⟨lv1, heq1, hr1⟩ := shiftLit_wireModeRel hlen hlow ht hcarry (by decide : 1 < 3)
    obtain ⟨lv2, heq2, hr2⟩ := shiftLit_wireModeRel hlen hlow ht hcarry (by decide : 2 < 3)
    have hf := (threeCopyBranch_sat_iff hF_vars hT_vars heval ht hr0 hr1 hr2
      (s0 := (cl₀.getD 0 (0, true)).2) (s1 := (cl₀.getD 1 (0, true)).2)
      (s2 := (cl₀.getD 2 (0, true)).2)).1 σ hσ_t (by
        simp only [CNF.eval_append, Bool.and_eq_true]
        exact ⟨⟨hσ_sat.1.1.2, hσ_sat.1.2⟩, hσ_sat.2⟩)
    rw [← heq0, ← heq1, ← heq2, ← hrel_eq t, hall t ht hPt] at hf
    exact Bool.false_ne_true hf.symm
  · intro hunsat t ht hPt
    by_contra hne
    obtain ⟨b, hb, hcarry, hunits⟩ := hcomp t ht hPt
    obtain ⟨lv0, heq0, hr0⟩ := shiftLit_wireModeRel hlen hlow ht hcarry (by decide : 0 < 3)
    obtain ⟨lv1, heq1, hr1⟩ := shiftLit_wireModeRel hlen hlow ht hcarry (by decide : 1 < 3)
    obtain ⟨lv2, heq2, hr2⟩ := shiftLit_wireModeRel hlen hlow ht hcarry (by decide : 2 < 3)
    rw [hrel_eq t, heq0, heq1, heq2] at hne
    obtain ⟨z0, z1, z2, hsat⟩ := (threeCopyBranch_sat_iff hF_vars hT_vars heval ht hr0 hr1 hr2
      (s0 := (cl₀.getD 0 (0, true)).2) (s1 := (cl₀.getD 1 (0, true)).2)
      (s2 := (cl₀.getD 2 (0, true)).2)).2 (Bool.eq_false_iff.mpr hne)
    simp only [CNF.eval_append, Bool.and_eq_true] at hsat
    apply hunsat b hb ⟨combineBranchAssign τ cutLen t z0 z1 z2, ?_⟩
    simp only [shiftedClauseBranchCNF, CNF.eval_append, Bool.and_eq_true]
    exact ⟨⟨⟨hunits _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk), hsat.1.1⟩, hsat.1.2⟩,
      hsat.2⟩

private theorem allBranchCNFsFromTemplates_width_vars (spec : PackedSpec) (x : List Bool)
    {K_chk cutLen : ℕ} {cnfF cnfT : CNF ℕ}
    (hF : (∀ cl ∈ cnfF, cl.length ≤ K_chk + 1) ∧
      (∀ cl ∈ cnfF, ∀ lit ∈ cl,
        lit.1 < packedWidthR (spec.layout x) spec.D.pairs.length + cutLen))
    (hT : (∀ cl ∈ cnfT, cl.length ≤ K_chk + 1) ∧
      (∀ cl ∈ cnfT, ∀ lit ∈ cl,
        lit.1 < packedWidthR (spec.layout x) spec.D.pairs.length + cutLen)) :
    ∀ φ ∈ allBranchCNFsFromTemplates spec x cnfF cnfT cutLen,
      (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧ φ.numVars ≤ (spec.layout x).τ + 3 * cutLen := by
  set Λ := spec.layout x; set R := spec.D.pairs.length; set r := packedWidthR Λ R
  have hApp {a b : CNF ℕ}
      (ha : (∀ cl ∈ a, cl.length ≤ K_chk + 1) ∧ (∀ cl ∈ a, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen))
      (hb : (∀ cl ∈ b, cl.length ≤ K_chk + 1) ∧ (∀ cl ∈ b, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen)) :
      (∀ cl ∈ a ++ b, cl.length ≤ K_chk + 1) ∧
      (∀ cl ∈ a ++ b, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen) :=
    ⟨fun cl hcl => (List.mem_append.mp hcl).elim (ha.1 cl) (hb.1 cl),
     fun cl hcl => (List.mem_append.mp hcl).elim (ha.2 cl) (hb.2 cl)⟩
  have hLit {c : ℕ} (hc : c < 3) (mode param high constLow : ℕ) (sign : Bool) :=
    substLitCopy_width_and_vars (τ := Λ.τ) hc hF hT mode param high constLow sign
  have h3_noU (m0 p0 h0 c0 m1 p1 h1 c1 m2 p2 h2 c2 : ℕ) (s0 s1 s2 : Bool) :
      let φ := substLitCopy Λ.τ r 0 cutLen cnfF cnfT m0 p0 h0 c0 s0 ++
        substLitCopy Λ.τ r 1 cutLen cnfF cnfT m1 p1 h1 c1 s1 ++
        substLitCopy Λ.τ r 2 cutLen cnfF cnfT m2 p2 h2 c2 s2
      (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧ φ.numVars ≤ Λ.τ + 3 * cutLen :=
    let h := hApp (hApp (hLit (by decide) m0 p0 h0 c0 s0)
      (hLit (by decide) m1 p1 h1 c1 s1)) (hLit (by decide) m2 p2 h2 c2 s2)
    ⟨h.1, numVars_le_of_forall_lit_lt h.2⟩
  have h3 {u : CNF ℕ}
      (hu : (∀ cl ∈ u, cl.length ≤ K_chk + 1) ∧ (∀ cl ∈ u, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen))
      (m0 p0 h0 c0 m1 p1 h1 c1 m2 p2 h2 c2 : ℕ) (s0 s1 s2 : Bool) :
      let φ := u ++ substLitCopy Λ.τ r 0 cutLen cnfF cnfT m0 p0 h0 c0 s0 ++
        substLitCopy Λ.τ r 1 cutLen cnfF cnfT m1 p1 h1 c1 s1 ++
        substLitCopy Λ.τ r 2 cutLen cnfF cnfT m2 p2 h2 c2 s2
      (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧ φ.numVars ≤ Λ.τ + 3 * cutLen :=
    let h := hApp (hApp (hApp hu (hLit (by decide) m0 p0 h0 c0 s0))
      (hLit (by decide) m1 p1 h1 c1 s1)) (hLit (by decide) m2 p2 h2 c2 s2)
    ⟨h.1, numVars_le_of_forall_lit_lt h.2⟩
  have h3r {u : CNF ℕ}
      (hu : (∀ cl ∈ u, cl.length ≤ K_chk + 1) ∧ (∀ cl ∈ u, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen))
      (m0 p0 h0 c0 m1 p1 h1 c1 m2 p2 h2 c2 : ℕ) (s0 s1 s2 : Bool) :
      let φ := u ++ (substLitCopy Λ.τ r 0 cutLen cnfF cnfT m0 p0 h0 c0 s0 ++
        substLitCopy Λ.τ r 1 cutLen cnfF cnfT m1 p1 h1 c1 s1 ++
        substLitCopy Λ.τ r 2 cutLen cnfF cnfT m2 p2 h2 c2 s2)
      (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧ φ.numVars ≤ Λ.τ + 3 * cutLen :=
    let h := hApp hu (hApp (hApp (hLit (by decide) m0 p0 h0 c0 s0)
      (hLit (by decide) m1 p1 h1 c1 s1)) (hLit (by decide) m2 p2 h2 c2 s2))
    ⟨h.1, numVars_le_of_forall_lit_lt h.2⟩
  intro φ hφ
  simp only [allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range] at hφ
  rcases hφ with (((⟨fi, _, gIdx, _, s, _, rfl⟩ | ⟨fi, _, gIdx, _, s, _, p, hp, rfl⟩) |
      ⟨gIdx, _, s, _, d, hd, rfl⟩) | ⟨j, _, ℓ, _, b, _, s, _, bBit, _, rfl⟩)
  · unfold fixedClauseBranchCNF; dsimp only
    exact h3_noU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · unfold shiftedClauseBranchCNF; dsimp only
    have hu := carryUnits_width_vars (K := K_chk + 1) (by omega) hp
    exact h3 ⟨hu.1, fun cl hcl lit hlit => (hu.2 cl hcl lit hlit).trans_le (Nat.le_add_right _ _)⟩
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · unfold shiftedClauseBranchCNF; dsimp only
    have hu := geUnits_width_vars (K := K_chk + 1) (a := x.length) (by omega) hd
    exact h3 ⟨hu.1, fun cl hcl lit hlit => (hu.2 cl hcl lit hlit).trans_le (Nat.le_add_right _ _)⟩
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · have hu : (∀ cl ∈ switchUnits Λ.τ ℓ b bBit, cl.length ≤ K_chk + 1) ∧
        (∀ cl ∈ switchUnits Λ.τ ℓ b bBit, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen) := by
      by_cases h0b : ℓ = 0 ∧ b < Λ.τ
      · dsimp only [switchUnits]; rw [ite_eq_left h0b]
        exact ⟨fun cl hcl => by rw [List.mem_singleton] at hcl; subst hcl; simp,
          fun cl hcl lit hlit => by
            rw [List.mem_singleton] at hcl; subst hcl; rw [List.mem_singleton] at hlit; subst hlit
            omega⟩
      · dsimp only [switchUnits]; rw [ite_eq_right h0b]
        exact ⟨fun _ h => (by cases h), fun _ h _ _ => (by cases h)⟩
    unfold switchBranchCNF; dsimp only; split_ifs
    all_goals exact h3r hu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem shifted_carry_iff (Λ : Layout) {r cutLen : ℕ} {cnfF cnfT : CNF ℕ}
    {evalW : BitString r → Bool}
    (hF_vars : ∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (hT_vars : ∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (heval : ∀ (y : BitString r) (target : Bool), evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < r then y ⟨w, hw⟩
          else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) = true)
    {cl₀ : Clause ℕ} (hlen : cl₀.length = 3) (hlow : ∀ l ∈ cl₀, l.1 % Λ.N ≤ 1) :
    (∀ t < Λ.N - 1, (cl₀.relabel (shiftPacked Λ.N t)).eval
        (fun v => evalW (natToBitString r v)) = true) ↔
    ∀ p < Λ.τ, ¬ (shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT
        (carryUnits p) p cl₀).Satisfiable := by
  have h := shiftedClauseBranchCNF_spec (τ := Λ.τ) (B := Λ.τ) hF_vars hT_vars heval
    (P := fun t => t < Λ.N - 1) (unitsFn := carryUnits) (pFn := id) hlen hlow
    (fun p hp σ hsat => by
      obtain ⟨ho, hf⟩ := (eval_carryUnits_iff p σ).mp hsat
      have hσ_t (k : ℕ) (hk : k < Λ.τ) : σ k = (bitsToNat Λ.τ σ).testBit k := by
        rw [testBit_bitsToNat, ite_eq_left hk]
      have hones : ∀ k < p, (bitsToNat Λ.τ σ).testBit k = true := fun k hk => by
        rw [← hσ_t k (hk.trans hp)]; exact ho k hk
      have hfp : (bitsToNat Λ.τ σ).testBit p = false := by rw [← hσ_t p hp]; exact hf
      have ht := bitsToNat_lt Λ.τ σ
      have hne : bitsToNat Λ.τ σ ≠ 2 ^ Λ.τ - 1 := fun heq => by
        rw [heq, Nat.testBit_two_pow_sub_one, decide_eq_true hp] at hfp
        exact Bool.false_ne_true hfp.symm
      exact ⟨by change bitsToNat Λ.τ σ < 2 ^ Λ.τ - 1; omega, fun _ => ⟨hp, hones, hfp⟩⟩)
    (fun t _ ht_sub => by
      obtain ⟨p, hp, hones, hfp⟩ := exists_lowest_false_lt (τ := Λ.τ) ht_sub
      exact ⟨p, hp, fun _ => ⟨hp, hones, hfp⟩, fun σ hσ =>
        (eval_carryUnits_iff p σ).mpr ⟨fun k hk => by rw [hσ k (hk.trans hp)]; exact hones k hk,
          by rw [hσ p hp]; exact hfp⟩⟩)
  exact ⟨fun hall => h.mp fun t _ ht => hall t ht,
    fun hunsat t ht => h.mpr hunsat t (by have hN : Λ.N = 2 ^ Λ.τ := rfl; omega) ht⟩

private theorem shifted_ge_iff (Λ : Layout) {n r cutLen : ℕ} (hn : n < Λ.N) {cnfF cnfT : CNF ℕ}
    {evalW : BitString r → Bool}
    (hF_vars : ∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (hT_vars : ∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (heval : ∀ (y : BitString r) (target : Bool), evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < r then y ⟨w, hw⟩
          else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) = true)
    {cl₀ : Clause ℕ} (hlen : cl₀.length = 3) (hzero : ∀ l ∈ cl₀, l.1 % Λ.N = 0) :
    (∀ t, n ≤ t → t < Λ.N → (cl₀.relabel (shiftPacked Λ.N t)).eval
        (fun v => evalW (natToBitString r v)) = true) ↔
    ∀ d < Λ.τ + 1, ¬ (shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT
        (geUnits Λ.τ n d) 0 cl₀).Satisfiable := by
  have hvac (t : ℕ) : (∃ l ∈ cl₀, (l.1 / 2 ^ Λ.τ) % 8 ≠ 0 ∧ l.1 % 2 ^ Λ.τ = 1) →
      0 < Λ.τ ∧ (∀ j < 0, t.testBit j = true) ∧ t.testBit 0 = false := by
    rintro ⟨l, hl, _, h1⟩; have := hzero l hl; change l.1 % 2 ^ Λ.τ = 0 at this; omega
  have h := shiftedClauseBranchCNF_spec (τ := Λ.τ) (B := Λ.τ + 1) hF_vars hT_vars heval
    (P := fun t => n ≤ t) (unitsFn := geUnits Λ.τ n) (pFn := fun _ => 0) hlen
    (fun l hl => by have hN : Λ.N = 2 ^ Λ.τ := rfl; rw [← hN, hzero l hl]; omega)
    (fun d hd σ hsat => ⟨eval_geUnits_sound hn (bitsToNat_lt Λ.τ σ) hd
      (fun k hk => by rw [testBit_bitsToNat, ite_eq_left hk]) hsat, hvac _⟩)
    (fun t ht hle => by
      obtain ⟨d, hd, _⟩ := exists_eval_geUnits_of_le hn ht hle (σ := fun k => t.testBit k)
        (fun _ _ => rfl)
      exact ⟨d, hd, hvac t, fun σ hσ => by
        have hbd := geUnits_width_vars (K := 1) (a := n) le_rfl hd
        rwa [eval_congr_of_vars_lt hbd.2 hσ]⟩)
  exact ⟨fun hall => h.mp fun t ht hle => hall t hle ht,
    fun hunsat t hle ht => h.mpr hunsat t ht hle⟩

private theorem allBranchCNFs_forward (spec : PackedSpec) (x : List Bool)
    {cutLen : ℕ} {cnfF cnfT : CNF ℕ}
    {evalW : BitString (packedWidthR (spec.layout x) spec.D.pairs.length) → Bool}
    (hF_vars : ∀ cl ∈ cnfF, ∀ lit ∈ cl,
      lit.1 < packedWidthR (spec.layout x) spec.D.pairs.length + cutLen)
    (hT_vars : ∀ cl ∈ cnfT, ∀ lit ∈ cl,
      lit.1 < packedWidthR (spec.layout x) spec.D.pairs.length + cutLen)
    (heval : ∀ (y : BitString (packedWidthR (spec.layout x) spec.D.pairs.length)) (target : Bool),
      evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < packedWidthR (spec.layout x) spec.D.pairs.length then y ⟨w, hw⟩
          else if hwc : w - packedWidthR (spec.layout x) spec.D.pairs.length < cutLen then
            z ⟨w - packedWidthR (spec.layout x) spec.D.pairs.length, hwc⟩ else false) = true)
    (hall : ∀ i < 2 ^ (spec.layout x).addressBits spec.D.pairs.length,
      (packedClauseAt (spec.layout x) spec.D (x[·]?) i).eval
        (fun v => evalW (natToBitString (packedWidthR (spec.layout x) spec.D.pairs.length) v)) =
        true) :
    ∀ φ ∈ allBranchCNFsFromTemplates spec x cnfF cnfT cutLen, ¬ φ.Satisfiable := by
  set Λ := spec.layout x; set R := spec.D.pairs.length; set r := packedWidthR Λ R
  have hfits := spec.fits x.length; have hN := Λ.two_le_N; have hN0 := layout_N_pos Λ
  have hx_lt_N : x.length < Λ.N :=
    (show x.length < x.length + spec.κ + 1 by omega).trans (Nat.lt_two_pow_self)
  have hlen_p (X : ℕ → Option Bool) (i : ℕ) : (packedClauseAt Λ spec.D X i).length = 3 := by
    simp [packedClauseAt, Clause.relabel, Layout.length_clauseAt]
  intro φ hφ
  simp only [allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range] at hφ
  rcases hφ with (((⟨fi, hfi, gIdx, hg, s, hs, rfl⟩ | ⟨fi, hfi, gIdx, hg, s, hs, p, hp, rfl⟩) |
      ⟨gIdx, hg, s, hs, d, hd, rfl⟩) | ⟨j, hj, ℓ, hℓ, b, hb, s, hs, bBit, hbBit, rfl⟩)
  · refine (fixedClauseBranchCNF_spec hF_vars hT_vars heval (hlen_p _ _)).mp (hall _ ?_)
    simp only [fixedInstPairs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hfi
    rcases hfi with ((rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨j, hj, rfl⟩
    · exact blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .consts) (by decide)
        (by change 0 < 1; omega) hg hs
    · exact blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .init) (by decide)
        (by change 0 < 1; omega) hg hs
    · exact blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .final) (by decide)
        (by change 0 < 1; omega) hg hs
    · exact blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .inSym) (by decide)
        (by change t < Λ.N; omega) hg hs
    · exact blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .sorted) (by decide)
        (by change j * Λ.N < Λ.k * Λ.N; exact Nat.mul_lt_mul_of_pos_right hj hN0) hg hs
  · simp only [shiftedInstPairs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hfi
    rcases hfi with (rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · refine ((shifted_carry_iff Λ hF_vars hT_vars heval (hlen_p _ _) fun l hl =>
        (packed_low_le_one_of_template Λ spec.D hfits hg hs (Or.inl ⟨rfl, rfl⟩) hl).1).mp
        fun t ht => ?_) p hp
      rw [← packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
        (fam := .step) (by decide) ht (by change 0 < Λ.N - 1; omega) hg hs
        (famGates_step_shift Λ spec.D (x[·]?) ht)]
      exact hall _ (blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .step) (by decide) ht hg hs)
    · refine ((shifted_carry_iff Λ hF_vars hT_vars heval (hlen_p _ _) fun l hl =>
        (packed_low_le_one_of_template Λ spec.D hfits hg hs
          (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩))) hl).1).mp fun t ht => ?_) p hp
      have hinst_t : t * Λ.k + j < Λ.count .workMove := mul_add_lt_mul' ht hj
      have hinst_0 : j < Λ.count .workMove := hj.trans_le (Nat.le_mul_of_pos_left _ (by omega))
      rw [← packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
        (fam := .workMove) (by decide) hinst_t hinst_0 hg hs
        (famGates_workMove_shift Λ spec.D (x[·]?) ht hj)]
      exact hall _ (blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .workMove) (by decide)
        hinst_t hg hs)
    · refine ((shifted_carry_iff Λ hF_vars hT_vars heval (hlen_p _ _) fun l hl =>
        (packed_low_le_one_of_template Λ spec.D hfits hg hs
          (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))) hl).1).mp fun t ht => ?_) p hp
      have hinst_t : j * Λ.N + (t + 1) < Λ.count .sorted := mul_add_lt_mul' hj (by omega)
      have hinst_1 : j * Λ.N + 1 < Λ.count .sorted := mul_add_lt_mul' hj (by omega)
      rw [← packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
        (fam := .sorted) (by decide) hinst_t hinst_1 hg hs
        (famGates_sorted_succ_shift Λ spec.D (x[·]?) ht hj)]
      exact hall _ (blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .sorted) (by decide)
        hinst_t hg hs)
  · refine ((shifted_ge_iff Λ hx_lt_N hF_vars hT_vars heval (hlen_p _ _) fun l hl =>
      (packed_low_le_one_of_template Λ spec.D hfits hg hs (Or.inr (Or.inl ⟨rfl, rfl⟩)) hl).2 rfl).mp
      fun t hle ht => ?_) d hd
    rw [← packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
      (fam := .inSym) (by decide) ht hN0 hg hs
      (famGates_inSym_shift Λ spec.D (x[·]?) ht (List.getElem?_eq_none hle))]
    exact hall _ (blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .inSym) (by decide) ht hg hs)
  · refine ((switchBranchCNF_spec Λ spec.D (x[·]?) hF_vars hT_vars heval hj hℓ hb hs).mp
      fun t ht => hall _ ?_) bBit hbBit
    have hinst : ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b < Λ.count .switch :=
      mul_add_lt_mul' (mul_add_lt_mul' (mul_add_lt_mul' hj hℓ) ht) hb
    exact (by omega : 4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s <
      4 * Λ.count .switch + 28 * Λ.MAXI * Λ.G R).trans_le (Nat.le_pow_clog one_lt_two _)

private theorem allBranchCNFs_backward_block (spec : PackedSpec) (x : List Bool)
    {cutLen : ℕ} {cnfF cnfT : CNF ℕ}
    {evalW : BitString (packedWidthR (spec.layout x) spec.D.pairs.length) → Bool}
    (hF_vars : ∀ cl ∈ cnfF, ∀ lit ∈ cl,
      lit.1 < packedWidthR (spec.layout x) spec.D.pairs.length + cutLen)
    (hT_vars : ∀ cl ∈ cnfT, ∀ lit ∈ cl,
      lit.1 < packedWidthR (spec.layout x) spec.D.pairs.length + cutLen)
    (heval : ∀ (y : BitString (packedWidthR (spec.layout x) spec.D.pairs.length)) (target : Bool),
      evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < packedWidthR (spec.layout x) spec.D.pairs.length then y ⟨w, hw⟩
          else if hwc : w - packedWidthR (spec.layout x) spec.D.pairs.length < cutLen then
            z ⟨w - packedWidthR (spec.layout x) spec.D.pairs.length, hwc⟩ else false) = true)
    (hunsat : ∀ φ ∈ allBranchCNFsFromTemplates spec x cnfF cnfT cutLen, ¬ φ.Satisfiable)
    {fam : Family} (hfam_sw : fam ≠ .switch) {inst gIdx s : ℕ}
    (hinst : inst < (spec.layout x).count fam) (hg : gIdx < (spec.layout x).G spec.D.pairs.length)
    (hs : s < 4) :
    (packedClauseAt (spec.layout x) spec.D (x[·]?)
      (blockClauseIdx (spec.layout x) spec.D.pairs.length fam inst gIdx s)).eval
      (fun v => evalW (natToBitString (packedWidthR (spec.layout x) spec.D.pairs.length) v)) =
      true := by
  let Λ := spec.layout x; let R := spec.D.pairs.length; let r := packedWidthR Λ R
  have hfits := spec.fits x.length; have hN := Λ.two_le_N; have hN0 := layout_N_pos Λ
  have hx_lt_N : x.length < Λ.N :=
    (show x.length < x.length + spec.κ + 1 by omega).trans (Nat.lt_two_pow_self)
  have hlen_p (X : ℕ → Option Bool) (i : ℕ) : (packedClauseAt Λ spec.D X i).length = 3 := by
    simp [packedClauseAt, Clause.relabel, Layout.length_clauseAt]
  have hFixed_mem (fi : ℕ × ℕ) (hfi : fi ∈ fixedInstPairs Λ x.length) :
      (packedClauseAt Λ spec.D (x[·]?) (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s)).eval
        (fun v => evalW (natToBitString r v)) = true := by
    refine (fixedClauseBranchCNF_spec (τ := Λ.τ) hF_vars hT_vars heval
      (hlen_p (x[·]?) (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s))).mpr (hunsat _ ?_)
    simp only [allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    exact Or.inl (Or.inl (Or.inl ⟨fi, hfi, gIdx, hg, s, hs, rfl⟩))
  have hShift_mem (fi : ℕ × ℕ) (hfi : fi ∈ shiftedInstPairs Λ) (p : ℕ) (hp : p < Λ.τ) :
      ¬ (shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT (carryUnits p) p
          (packedClauseAt Λ spec.D (fun _ => none)
            (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s))).Satisfiable := by
    refine hunsat _ ?_
    simp only [allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨fi, hfi, gIdx, hg, s, hs, p, hp, rfl⟩))
  cases fam with
  | consts =>
    have h0 : inst = 0 := by change inst < 1 at hinst; omega
    rw [h0]; exact hFixed_mem (0, 0) (by simp [fixedInstPairs])
  | init =>
    have h0 : inst = 0 := by change inst < 1 at hinst; omega
    rw [h0]; exact hFixed_mem (1, 0) (by simp [fixedInstPairs])
  | final =>
    have h0 : inst = 0 := by change inst < 1 at hinst; omega
    rw [h0]; exact hFixed_mem (2, 0) (by simp [fixedInstPairs])
  | step =>
    rw [packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
      (fam := .step) (by decide) hinst (by change 0 < Λ.N - 1; omega) hg hs
      (famGates_step_shift Λ spec.D (x[·]?) hinst)]
    exact ((shifted_carry_iff Λ hF_vars hT_vars heval (hlen_p _ _) fun l hl =>
      (packed_low_le_one_of_template Λ spec.D hfits hg hs (Or.inl ⟨rfl, rfl⟩) hl).1).mpr
      fun p hp => hShift_mem (3, 0) (by simp [shiftedInstPairs]) p hp) inst hinst
  | inSym =>
    by_cases hlt_x : inst < x.length
    · exact hFixed_mem (4, inst) (by simp [fixedInstPairs, hlt_x])
    · have hle_x : x.length ≤ inst := Nat.le_of_not_lt hlt_x
      rw [packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
        (fam := .inSym) (by decide) hinst hN0 hg hs
        (famGates_inSym_shift Λ spec.D (x[·]?) hinst (List.getElem?_eq_none hle_x))]
      refine ((shifted_ge_iff Λ hx_lt_N hF_vars hT_vars heval (hlen_p _ _) fun l hl =>
        (packed_low_le_one_of_template Λ spec.D hfits hg hs
          (Or.inr (Or.inl ⟨rfl, rfl⟩)) hl).2 rfl).mpr
        fun d hd => hunsat _ ?_) inst hle_x hinst
      simp only [allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      exact Or.inl (Or.inr ⟨gIdx, hg, s, hs, d, hd, rfl⟩)
  | workMove =>
    have hk_pos : 0 < Λ.k := Nat.pos_of_ne_zero fun h => by
      change inst < (Λ.N - 1) * Λ.k at hinst; simp [h] at hinst
    set j := inst % Λ.k; set t := inst / Λ.k
    have hj : j < Λ.k := Nat.mod_lt _ hk_pos
    have ht : t < Λ.N - 1 := (Nat.div_lt_iff_lt_mul hk_pos).2 hinst
    have hinst_eq : inst = t * Λ.k + j := by
      have := Nat.div_add_mod inst Λ.k; rw [Nat.mul_comm] at this; exact this.symm
    have hinst_t : t * Λ.k + j < Λ.count .workMove := hinst_eq ▸ hinst
    have hinst_0 : j < Λ.count .workMove := hj.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    rw [hinst_eq, packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
      (fam := .workMove) (by decide) hinst_t hinst_0 hg hs
      (famGates_workMove_shift Λ spec.D (x[·]?) ht hj)]
    exact ((shifted_carry_iff Λ hF_vars hT_vars heval (hlen_p _ _) fun l hl =>
      (packed_low_le_one_of_template Λ spec.D hfits hg hs
        (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩))) hl).1).mpr fun p hp =>
      hShift_mem (5, j) (by simp [shiftedInstPairs, hj]) p hp) t ht
  | sorted =>
    set j := inst / Λ.N; set u := inst % Λ.N
    have hu : u < Λ.N := Nat.mod_lt _ hN0
    have hj : j < Λ.k := (Nat.div_lt_iff_lt_mul hN0).2 hinst
    have hinst_eq : inst = j * Λ.N + u := by
      have := Nat.div_add_mod inst Λ.N; rw [Nat.mul_comm] at this; exact this.symm
    by_cases hu0 : u = 0
    · rw [hinst_eq, hu0, Nat.add_zero]
      exact hFixed_mem (6, j * Λ.N) (by
        simp only [fixedInstPairs, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨j, hj, rfl⟩)
    · set t := u - 1
      have ht : t < Λ.N - 1 := by omega
      have hinst_t : inst = j * Λ.N + (t + 1) := by omega
      rw [hinst_t, packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
        (fam := .sorted) (by decide) (hinst_t ▸ hinst) (mul_add_lt_mul' hj (by omega)) hg hs
        (famGates_sorted_succ_shift Λ spec.D (x[·]?) ht hj)]
      exact ((shifted_carry_iff Λ hF_vars hT_vars heval (hlen_p _ _) fun l hl =>
        (packed_low_le_one_of_template Λ spec.D hfits hg hs
          (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))) hl).1).mpr fun p hp =>
        hShift_mem (6, j * Λ.N + 1) (by
          simp only [shiftedInstPairs, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨j, hj, rfl⟩) p hp) t ht
  | switch => exact absurd rfl hfam_sw

private theorem allBranchCNFsFromTemplates_spec (spec : PackedSpec) (x : List Bool)
    {K_chk cutLen : ℕ} {cnfF cnfT : CNF ℕ}
    (hF : (∀ cl ∈ cnfF, cl.length ≤ K_chk + 1) ∧
      (∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < packedWidthR (spec.layout x) spec.D.pairs.length + cutLen))
    (hT : (∀ cl ∈ cnfT, cl.length ≤ K_chk + 1) ∧
      (∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < packedWidthR (spec.layout x) spec.D.pairs.length + cutLen))
    (evalW : BitString (packedWidthR (spec.layout x) spec.D.pairs.length) → Bool)
    (heval : ∀ (y : BitString (packedWidthR (spec.layout x) spec.D.pairs.length)) (target : Bool),
      evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < packedWidthR (spec.layout x) spec.D.pairs.length then y ⟨w, hw⟩
          else if hwc : w - packedWidthR (spec.layout x) spec.D.pairs.length < cutLen then
            z ⟨w - packedWidthR (spec.layout x) spec.D.pairs.length, hwc⟩ else false) = true) :
    let Λ := spec.layout x; let R := spec.D.pairs.length; let r := packedWidthR Λ R
    let cnfs := allBranchCNFsFromTemplates spec x cnfF cnfT cutLen
    (∀ φ ∈ cnfs, (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧ φ.numVars ≤ Λ.τ + 3 * cutLen) ∧
    ((packedFormula Λ spec.D (x[·]?)).eval (fun v => evalW (natToBitString r v)) = true ↔
      ∀ φ ∈ cnfs, ¬ φ.Satisfiable) := by
  intro Λ R r cnfs
  refine ⟨allBranchCNFsFromTemplates_width_vars spec x hF hT, ?_⟩
  set fW : ℕ → Bool := fun v => evalW (natToBitString r v)
  have hform_iff : (packedFormula Λ spec.D (x[·]?)).eval fW = true ↔
      ∀ i < 2 ^ Λ.addressBits R, (packedClauseAt Λ spec.D (x[·]?) i).eval fW = true := by
    simp [packedFormula, CNF.eval_map_eq_true_iff, R]
  rw [hform_iff]
  refine ⟨allBranchCNFs_forward spec x hF.2 hT.2 heval, fun hunsat i _ => ?_⟩
  have hN0 := layout_N_pos Λ; have hL0 := layout_L_pos Λ; have hP0 := layout_P_pos Λ
  have hG0 : 0 < Λ.G R := by unfold Layout.G; omega
  have hSwitch_ok (inst s : ℕ) (hinst : inst < Λ.count .switch) (hs : s < 4) :
      (packedClauseAt Λ spec.D (x[·]?) (4 * inst + s)).eval fW = true := by
    set b := inst % Λ.P; set q1 := inst / Λ.P; set t := q1 % Λ.N
    set q2 := q1 / Λ.N; set ℓ := q2 % Λ.L; set j := q2 / Λ.L
    have hb : b < Λ.P := Nat.mod_lt _ hP0; have ht : t < Λ.N := Nat.mod_lt _ hN0
    have hℓ : ℓ < Λ.L := Nat.mod_lt _ hL0
    have hj : j < Λ.k := (Nat.div_lt_iff_lt_mul hL0).2
      ((Nat.div_lt_iff_lt_mul hN0).2 ((Nat.div_lt_iff_lt_mul hP0).2 hinst))
    have hrec : inst = ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b := by
      have e1 := Nat.div_add_mod inst Λ.P; have e2 := Nat.div_add_mod q1 Λ.N
      have e3 := Nat.div_add_mod q2 Λ.L
      rw [Nat.mul_comm] at e1 e2 e3
      calc inst = q1 * Λ.P + b := e1.symm
        _ = (q2 * Λ.N + t) * Λ.P + b := by rw [← e2]
        _ = ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b := by rw [← e3]
    rw [hrec]
    refine ((switchBranchCNF_spec Λ spec.D (x[·]?) hF.2 hT.2 heval hj hℓ hb hs).mpr
      fun bBit hbBit => hunsat _ ?_) t ht
    simp only [cnfs, allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    exact Or.inr ⟨j, hj, ℓ, hℓ, b, hb, s, hs, bBit, hbBit, rfl⟩
  by_cases hsw : i < 4 * Λ.countAt Family.switch.index
  · have hinst : i / 4 < Λ.count .switch := by rw [Λ.countAt_index] at hsw; omega
    rw [show i = 4 * (i / 4) + i % 4 by omega]
    exact hSwitch_ok (i / 4) (i % 4) hinst (Nat.mod_lt i (by decide))
  · set d := i - 4 * Λ.countAt Family.switch.index
    set s := d % 4; set gIdx := d / 4 % Λ.G R; set q := d / 4 / Λ.G R
    set famIdx := q / Λ.MAXI; set inst := q % Λ.MAXI
    have hs : s < 4 := Nat.mod_lt d (by decide); have hg : gIdx < Λ.G R := Nat.mod_lt _ hG0
    by_cases hcond : inst < Λ.countAt famIdx ∧
        gIdx < (Λ.famGatesAt spec.D (x[·]?) famIdx inst).length
    · obtain ⟨fam, hfam_idx⟩ := Family.exists_index_eq (Λ.lt_eight_of_lt_countAt hcond.1)
      by_cases hfam_sw : fam = .switch
      · subst hfam_sw
        have hinst_sw : inst < Λ.count .switch := by
          rw [← hfam_idx, Λ.countAt_index] at hcond; exact hcond.1
        have hg0 : gIdx = 0 := by
          have hgl := hcond.2; rw [← hfam_idx, Λ.famGatesAt_index] at hgl
          simp only [Layout.famGates, Layout.famDefs, Layout.famCons, List.nil_append,
            List.length_singleton] at hgl; omega
        have heq_cl : packedClauseAt Λ spec.D (x[·]?) i =
            packedClauseAt Λ spec.D (x[·]?) (4 * inst + s) := by
          unfold packedClauseAt Layout.clauseAt
          rw [ite_eq_right hsw, ite_eq_left (by rw [Λ.countAt_index]; omega)]
          unfold Layout.blockClause
          change (if inst < Λ.countAt famIdx ∧
              gIdx < (Λ.famGatesAt spec.D (x[·]?) famIdx inst).length then
            ((Λ.famGatesAt spec.D (x[·]?) famIdx inst).getD gIdx default).clause s
            else Layout.tautClause).relabel (packVar Λ R) = _
          rw [ite_eq_left hcond, ← hfam_idx, hg0,
            show (4 * inst + s) / 4 = inst by omega, show (4 * inst + s) % 4 = s by omega]
        rw [heq_cl]; exact hSwitch_ok inst s hinst_sw hs
      · have hi_eq : i = blockClauseIdx Λ R fam inst gIdx s := by
          have e1 : d = (d / 4) * 4 + s := by omega
          have e2 : d / 4 = q * Λ.G R + gIdx := by
            have := Nat.div_add_mod (d / 4) (Λ.G R); rw [Nat.mul_comm] at this; exact this.symm
          have e3 : q = famIdx * Λ.MAXI + inst := by
            have := Nat.div_add_mod q Λ.MAXI; rw [Nat.mul_comm] at this; exact this.symm
          unfold blockClauseIdx; rw [← Λ.countAt_index .switch, hfam_idx]
          rw [show i = 4 * Λ.countAt Family.switch.index + d by omega, e1, e2, e3]
        rw [hi_eq]
        exact allBranchCNFs_backward_block spec x hF.2 hT.2 heval hunsat hfam_sw
          (by rw [← hfam_idx, Λ.countAt_index] at hcond; exact hcond.1) hg hs
    · unfold packedClauseAt Layout.clauseAt; rw [ite_eq_right hsw]; unfold Layout.blockClause
      change ((if inst < Λ.countAt famIdx ∧
          gIdx < (Λ.famGatesAt spec.D (x[·]?) famIdx inst).length then
        ((Λ.famGatesAt spec.D (x[·]?) famIdx inst).getD gIdx default).clause s
        else Layout.tautClause).relabel (packVar Λ R)).eval fW = true
      rw [ite_eq_right hcond]; exact eval_tautClause_relabel fW (packVar Λ R)

/-! ### Polynomial-time certificates for `allBranchCNFsFromTemplates` and `allBranchCNFsOfSpec` -/

section BranchPolyTime

attribute [local irreducible] packedClauseAt
attribute [local fun_prop] ComputableInPolyTime.binary_testBit_binary

private abbrev SubstPar :=
  ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (CNF ℕ × CNF ℕ)) × Bool

private abbrev encSubstPar : SubstPar ↪ List Bool :=
  encProd
    (encProd
      (encProd (encProd (encProd encNat encNat) (encProd encNat encNat))
        (encProd (encProd encNat encNat) (encProd encNat encNat)))
      (encProd encCNF encCNF))
    encBool

private theorem computableInPolyTime_wireIsConst :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) => wireIsConst p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat) encBool := by
  refine (by polytime : ComputableInPolyTime
    (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
      let k := p.1.1.1.2 - 1 - p.2
      decide (p.2 < p.1.1.1.2) &&
        (decide (p.1.1.1.1 ≤ k) || decide (p.1.1.2 = 0) ||
          (decide (p.1.1.2 = 2) && decide (k ≤ p.1.2)) ||
          (decide (p.1.1.2 = 4) && decide (k = p.1.2))))
    (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat) encBool).of_enc_eq
    fun p => congrArg encBool (by simp [wireIsConst, BEq.beq])

private theorem computableInPolyTime_wireConstVal :
    ComputableInPolyTime
      (fun p : ((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        wireConstVal p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat)
        encNat) encNat) encBool := by
  refine (by polytime : ComputableInPolyTime
    (fun p : ((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
      let k := p.1.1.1.1.1.2 - 1 - p.2
      if p.1.1.1.1.1.1 ≤ k then p.1.1.2.testBit (k - p.1.1.1.1.1.1)
      else if p.1.1.1.1.2 = 0 then p.1.2.testBit k
      else if p.1.1.1.1.2 = 2 then decide (k = p.1.1.1.2)
      else false)
    (encProd (encProd (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat)
      encNat) encNat) encBool).of_enc_eq
    fun p => congrArg encBool (by simp [wireConstVal, BEq.beq])

private theorem computableInPolyTime_wireFlip :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) => wireFlip p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat) encBool := by
  refine (by polytime : ComputableInPolyTime
    (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
      let k := p.1.1.1.2 - 1 - p.2
      decide (p.2 < p.1.1.1.2) &&
        (decide (k < p.1.1.1.1) && decide (p.1.1.2 = 3) && decide (k = p.1.2)))
    (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat) encBool).of_enc_eq
    fun p => congrArg encBool (by simp [wireFlip, BEq.beq])

private theorem computableInPolyTime_wireVar :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) => wireVar p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat) encNat := by
  polytime [wireVar]

attribute [local irreducible] wireIsConst wireConstVal wireFlip wireVar

private theorem computableInPolyTime_substLitCopy :
    ComputableInPolyTime
      (fun p : SubstPar =>
        substLitCopy p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2
          p.1.2.1 p.1.2.2 p.1.1.2.1.1 p.1.1.2.1.2 p.1.1.2.2.1 p.1.1.2.2.2 p.2)
      encSubstPar encCNF := by
  let Q := SubstPar × (ℕ × Bool); let encQ := encProd encSubstPar (encProd encNat encBool)
  have h5_arg : ComputableInPolyTime
      (fun q : Q => ((((q.1.1.1.1.1.1, q.1.1.1.1.1.2), q.1.1.1.2.1.1), q.1.1.1.2.1.2), q.2.1))
      encQ (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat) := by polytime
  have h7_arg : ComputableInPolyTime
      (fun q : Q => ((((((q.1.1.1.1.1.1, q.1.1.1.1.1.2), q.1.1.1.2.1.1), q.1.1.1.2.1.2),
        q.1.1.1.2.2.1), q.1.1.1.2.2.2), q.2.1))
      encQ (encProd (encProd (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat)
        encNat) encNat) encNat) := by clear h5_arg; polytime
  have hv_arg : ComputableInPolyTime
      (fun q : Q => ((((q.1.1.1.1.1.1, q.1.1.1.1.1.2), q.1.1.1.1.2.1), q.1.1.1.1.2.2), q.2.1))
      encQ (encProd (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat) := by
    clear h5_arg h7_arg; polytime
  have hlit_s : ComputableInPolyTime (fun q : Q => q.2.2) encQ encBool :=
    (ComputableInPolyTime.snd encNat encBool).comp (ComputableInPolyTime.snd encSubstPar _)
  have hisC : ComputableInPolyTime
      (fun q : Q => wireIsConst q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2 q.2.1)
      encQ encBool := (computableInPolyTime_wireIsConst.comp h5_arg).of_enc_eq fun _ => rfl
  have hcVal : ComputableInPolyTime
      (fun q : Q => wireConstVal q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2
        q.1.1.1.2.2.1 q.1.1.1.2.2.2 q.2.1) encQ encBool :=
    (computableInPolyTime_wireConstVal.comp h7_arg).of_enc_eq fun _ => rfl
  have hflip : ComputableInPolyTime
      (fun q : Q => wireFlip q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2 q.2.1)
      encQ encBool := (computableInPolyTime_wireFlip.comp h5_arg).of_enc_eq fun _ => rfl
  have hvar : ComputableInPolyTime
      (fun q : Q => wireVar q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.2.1)
      encQ encNat := (computableInPolyTime_wireVar.comp hv_arg).of_enc_eq fun _ => rfl
  have hbeq : ComputableInPolyTime (fun p : Bool × Bool => p.1 == p.2)
      (encProd encBool encBool) encBool := ComputableInPolyTime.of_finite _
  have hxorF : ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2)
      (encProd encBool encBool) encBool := ComputableInPolyTime.of_finite _
  have hsatLit : ComputableInPolyTime
      (fun q : Q =>
        wireIsConst q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2 q.2.1 &&
        (wireConstVal q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2
          q.1.1.1.2.2.1 q.1.1.1.2.2.2 q.2.1 == q.2.2)) encQ encBool :=
    ComputableInPolyTime.bool_and' hisC ((hbeq.comp (hcVal.prod hlit_s)).of_enc_eq fun _ => rfl)
  have hxor : ComputableInPolyTime
      (fun q : Q => q.2.2 ^^ wireFlip q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2
        q.2.1) encQ encBool :=
    (hxorF.comp (hlit_s.prod hflip)).of_enc_eq fun _ => rfl
  have hlitMap : ComputableInPolyTime
      (fun q : Q =>
        if wireIsConst q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2 q.2.1 then []
        else [(wireVar q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.2.1,
          q.2.2 ^^ wireFlip q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2 q.2.1)])
      encQ (encList (encProd encNat encBool)) :=
    (hisC.ite (ComputableInPolyTime.const [])
      ((hvar.prod hxor).cons' (ComputableInPolyTime.const []))).of_enc_eq fun _ => rfl
  have hclBody : ComputableInPolyTime
      (fun c : SubstPar × Clause ℕ => substClauseBy
        (wireIsConst c.1.1.1.1.1.1 c.1.1.1.1.1.2 c.1.1.1.2.1.1 c.1.1.1.2.1.2)
        (wireConstVal c.1.1.1.1.1.1 c.1.1.1.1.1.2 c.1.1.1.2.1.1 c.1.1.1.2.1.2
          c.1.1.1.2.2.1 c.1.1.1.2.2.2)
        (wireFlip c.1.1.1.1.1.1 c.1.1.1.1.1.2 c.1.1.1.2.1.1 c.1.1.1.2.1.2)
        (wireVar c.1.1.1.1.1.1 c.1.1.1.1.1.2 c.1.1.1.1.2.1 c.1.1.1.1.2.2) c.2)
      (encProd encSubstPar (encClause encNat)) encCNF := by
    have hany := ComputableInPolyTime.anyWith hsatLit (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _)
    have hflat := ComputableInPolyTime.flatMapWith hlitMap (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _)
    exact (hany.ite (ComputableInPolyTime.const [])
      (hflat.cons' (ComputableInPolyTime.const []))).of_enc_eq fun _ => rfl
  have hsrc : ComputableInPolyTime (fun p : SubstPar => if p.2 then p.1.2.1 else p.1.2.2)
      encSubstPar encCNF :=
    ((ComputableInPolyTime.snd _ _).ite
      ((ComputableInPolyTime.fst encCNF encCNF).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
      ((ComputableInPolyTime.snd encCNF encCNF).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.flatMapWithInput hsrc hclBody).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_carryUnits :
    ComputableInPolyTime carryUnits encUnary encCNF := by
  polytime [carryUnits]

private theorem computableInPolyTime_geUnits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => geUnits p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) encUnary) encCNF := by
  polytime [geUnits]

attribute [local irreducible] substLitCopy carryUnits geUnits

private theorem computableInPolyTime_blockClauseIdxAt (spec : PackedSpec) :
    ComputableInPolyTime
      (fun b : List Bool × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        blockClauseIdxAt (spec.layout b.1) spec.D.pairs.length b.2.1.1 b.2.1.2 b.2.2.1 b.2.2.2)
      (encProd encBits (encProd (encProd encNat encNat) (encProd encUnary encUnary))) encNat := by
  let B := List Bool × ((ℕ × ℕ) × (ℕ × ℕ))
  let encB := encProd encBits (encProd (encProd encNat encNat) (encProd encUnary encUnary))
  have hL : ComputableInPolyTime (fun b : B => (spec.layout b.1).L) encB encUnary :=
    ((computableInPolyTime_layout_L spec).comp (ComputableInPolyTime.fst _ _)).of_enc_eq
      fun _ => rfl
  have hG : ComputableInPolyTime (fun b : B => (spec.layout b.1).G spec.D.pairs.length)
      encB encUnary :=
    ((Layout.computableInPolyTime_G spec.k spec.S spec.D.pairs.length).comp
      (by clear hL; polytime : ComputableInPolyTime (fun b : B => b.1.length + spec.κ)
        encB encUnary)).of_enc_eq fun _ => rfl
  have hN : ComputableInPolyTime (fun b : B => (spec.layout b.1).N) encB encNat := by
    have hτ : ComputableInPolyTime (fun b : B => (spec.layout b.1).τ) encB encUnary := by
      clear hL hG; simp only [Layout.τ, PackedSpec.layout]; polytime
    exact (ComputableInPolyTime.binary_two_pow.comp hτ).of_enc_eq fun _ => rfl
  have hP : ComputableInPolyTime (fun b : B => (spec.layout b.1).P) encB encUnary := by
    clear hL hG hN; simp only [Layout.P, Layout.W, Layout.τ, PackedSpec.layout]; polytime
  have h1 : ComputableInPolyTime
      (fun b : B => 4 * (spec.k * (spec.layout b.1).L * (spec.layout b.1).N * (spec.layout b.1).P))
      encB encNat := by clear hG; polytime
  have h2 : ComputableInPolyTime
      (fun b : B =>
        ((b.2.1.1 * ((spec.layout b.1).N * (spec.k + 1)) + b.2.1.2) *
          (spec.layout b.1).G spec.D.pairs.length + b.2.2.1) * 4 + b.2.2.2)
      encB encNat := by clear hL hP h1; polytime
  exact (ComputableInPolyTime.binary_add' h1 h2).of_enc_eq fun _ =>
    congrArg encNat (by unfold blockClauseIdxAt Layout.count Layout.MAXI; rfl)

private theorem computableInPolyTime_fixedClauseBranchCNF (spec : PackedSpec) :
    ComputableInPolyTime
      (fun q : ((List Bool × (CNF ℕ × CNF ℕ)) × ℕ) × Clause ℕ =>
        fixedClauseBranchCNF (spec.layout q.1.1.1).τ
          (packedWidthR (spec.layout q.1.1.1) spec.D.pairs.length) (spec.layout q.1.1.1).N q.1.2
          q.1.1.2.1 q.1.1.2.2 q.2)
      (encProd (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encClause encNat))
      encCNF := by
  let ACl := ((List Bool × (CNF ℕ × CNF ℕ)) × ℕ) × Clause ℕ
  let encACl := encProd (encProd (encProd encBits (encProd encCNF encCNF)) encUnary)
    (encClause encNat)
  have hτ : ComputableInPolyTime (fun q : ACl => (spec.layout q.1.1.1).τ) encACl encUnary := by
    simp only [Layout.τ, PackedSpec.layout]; polytime
  have hr : ComputableInPolyTime
      (fun q : ACl => packedWidthR (spec.layout q.1.1.1) spec.D.pairs.length) encACl encUnary :=
    ((computableInPolyTime_packedWidthR spec).comp
      (by clear hτ; polytime : ComputableInPolyTime (fun q : ACl => q.1.1.1)
        encACl encBits)).of_enc_eq fun _ => rfl
  have hN : ComputableInPolyTime (fun q : ACl => (spec.layout q.1.1.1).N) encACl encNat :=
    (ComputableInPolyTime.binary_two_pow.comp hτ).of_enc_eq fun _ => rfl
  have hcopy (c : ℕ) : ComputableInPolyTime
      (fun q : ACl =>
        let l := q.2.getD c (0, true)
        substLitCopy (spec.layout q.1.1.1).τ
          (packedWidthR (spec.layout q.1.1.1) spec.D.pairs.length) c q.1.2 q.1.1.2.1 q.1.1.2.2
          0 0 (l.1 / (spec.layout q.1.1.1).N) (l.1 % (spec.layout q.1.1.1).N) l.2)
      encACl encCNF := by
    have harg : ComputableInPolyTime
        (fun q : ACl =>
          let l := q.2.getD c (0, true)
          ((((((spec.layout q.1.1.1).τ, packedWidthR (spec.layout q.1.1.1) spec.D.pairs.length),
              (c, q.1.2)),
            ((0, 0), (l.1 / (spec.layout q.1.1.1).N, l.1 % (spec.layout q.1.1.1).N))),
            q.1.1.2), l.2))
        encACl encSubstPar := by polytime
    exact (computableInPolyTime_substLitCopy.comp harg).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' (hcopy 0) (hcopy 1))
    (hcopy 2)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_shiftedClauseBranchCNF (spec : PackedSpec) :
    ComputableInPolyTime
      (fun q : (((List Bool × (CNF ℕ × CNF ℕ)) × ℕ) × Clause ℕ) × (CNF ℕ × ℕ) =>
        shiftedClauseBranchCNF (spec.layout q.1.1.1.1).τ
          (packedWidthR (spec.layout q.1.1.1.1) spec.D.pairs.length) (spec.layout q.1.1.1.1).N
          q.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.2.1 q.2.2 q.1.2)
      (encProd
        (encProd (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encClause encNat))
        (encProd encCNF encNat))
      encCNF := by
  let SBr := (((List Bool × (CNF ℕ × CNF ℕ)) × ℕ) × Clause ℕ) × (CNF ℕ × ℕ)
  let encSBr := encProd
    (encProd (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encClause encNat))
    (encProd encCNF encNat)
  have hτ : ComputableInPolyTime (fun q : SBr => (spec.layout q.1.1.1.1).τ) encSBr encUnary := by
    simp only [Layout.τ, PackedSpec.layout]; polytime
  have hr : ComputableInPolyTime
      (fun q : SBr => packedWidthR (spec.layout q.1.1.1.1) spec.D.pairs.length) encSBr encUnary :=
    ((computableInPolyTime_packedWidthR spec).comp
      (by clear hτ; polytime : ComputableInPolyTime (fun q : SBr => q.1.1.1.1)
        encSBr encBits)).of_enc_eq fun _ => rfl
  have hN : ComputableInPolyTime (fun q : SBr => (spec.layout q.1.1.1.1).N) encSBr encNat :=
    (ComputableInPolyTime.binary_two_pow.comp hτ).of_enc_eq fun _ => rfl
  have hcopy (c : ℕ) : ComputableInPolyTime
      (fun q : SBr =>
        let l := q.1.2.getD c (0, true)
        let low₀ := l.1 % (spec.layout q.1.1.1.1).N
        let high₀ := l.1 / (spec.layout q.1.1.1.1).N
        let mode := if high₀ % 8 = 0 then 0 else if low₀ = 0 then 1 else 2
        substLitCopy (spec.layout q.1.1.1.1).τ
          (packedWidthR (spec.layout q.1.1.1.1) spec.D.pairs.length) c q.1.1.2
          q.1.1.1.2.1 q.1.1.1.2.2 mode q.2.2 high₀ low₀ l.2)
      encSBr encCNF := by
    have harg : ComputableInPolyTime
        (fun q : SBr =>
          let l := q.1.2.getD c (0, true)
          let low₀ := l.1 % (spec.layout q.1.1.1.1).N
          let high₀ := l.1 / (spec.layout q.1.1.1.1).N
          let mode := if high₀ % 8 = 0 then 0 else if low₀ = 0 then 1 else 2
          ((((((spec.layout q.1.1.1.1).τ, packedWidthR (spec.layout q.1.1.1.1) spec.D.pairs.length),
              (c, q.1.1.2)),
            ((mode, q.2.2), (high₀, low₀))),
            q.1.1.1.2), l.2))
        encSBr encSubstPar := by polytime
    exact (computableInPolyTime_substLitCopy.comp harg).of_enc_eq fun _ => rfl
  have hunits : ComputableInPolyTime (fun q : SBr => q.2.1) encSBr encCNF :=
    (ComputableInPolyTime.fst encCNF encNat).comp (ComputableInPolyTime.snd _ _)
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hunits (hcopy 0)) (hcopy 1))
    (hcopy 2)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_pay0Field (spec : PackedSpec) :
    ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ => pay0Field (spec.layout p.1.1) p.1.2 p.2)
      (encProd (encProd encBits encUnary) encUnary) encNat := by
  let P := (List Bool × ℕ) × ℕ
  let encP := encProd (encProd encBits encUnary) encUnary
  have hτ : ComputableInPolyTime (fun p : P => (spec.layout p.1.1).τ) encP encUnary := by
    simp only [Layout.τ, PackedSpec.layout]; polytime
  have hW : ComputableInPolyTime (fun p : P => (spec.layout p.1.1).W) encP encUnary := by
    simp only [Layout.W, Layout.τ, PackedSpec.layout]; polytime
  have h1 : ComputableInPolyTime
      (fun p : P => (spec.S + 8 + 8 * spec.k) + (spec.layout p.1.1).W * p.1.2 +
        (p.2 - (spec.layout p.1.1).τ)) encP encUnary := by polytime
  have h2 : ComputableInPolyTime
      (fun p : P => spec.S + 8 + 8 * p.1.2 + (p.2 - ((spec.layout p.1.1).τ +
        (spec.layout p.1.1).W))) encP encUnary := by clear h1; polytime
  have h3 : ComputableInPolyTime
      (fun p : P => spec.S + 8 + 8 * p.1.2 + 6 + (p.2 - ((spec.layout p.1.1).τ +
        (spec.layout p.1.1).W + 2))) encP encUnary := by clear h1 h2; polytime
  have hu : ComputableInPolyTime (fun p : P => pay0Field (spec.layout p.1.1) p.1.2 p.2)
      encP encUnary := by
    change ComputableInPolyTime
      (fun p : P =>
        if p.2 < (spec.layout p.1.1).τ + (spec.layout p.1.1).W then
          (spec.S + 8 + 8 * spec.k) + (spec.layout p.1.1).W * p.1.2 +
            (p.2 - (spec.layout p.1.1).τ)
        else if p.2 < (spec.layout p.1.1).τ + (spec.layout p.1.1).W + 2 then
          spec.S + 8 + 8 * p.1.2 + (p.2 - ((spec.layout p.1.1).τ + (spec.layout p.1.1).W))
        else spec.S + 8 + 8 * p.1.2 + 6 +
          (p.2 - ((spec.layout p.1.1).τ + (spec.layout p.1.1).W + 2))) encP encUnary
    polytime
  exact ComputableInPolyTime.unary_to_binary.comp hu

attribute [local irreducible] pay0Field

private abbrev SwitchBranchInput :=
  ((((((List Bool × (CNF ℕ × CNF ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × Bool

private abbrev encSwitchBranchInput : SwitchBranchInput ↪ List Bool :=
  encProd (encProd (encProd (encProd (encProd
    (encProd (encProd encBits (encProd encCNF encCNF)) encUnary)
    encUnary) encUnary) encUnary) encUnary) encBool

private theorem computableInPolyTime_switchWireArgs (spec : PackedSpec) :
    ComputableInPolyTime
      (fun w : SwitchBranchInput =>
        2 + 8 * ((w.1.1.1.1.2 * (spec.layout w.1.1.1.1.1.1.1).L + w.1.1.1.2) *
          (spec.layout w.1.1.1.1.1.1.1).P + w.1.1.2)) encSwitchBranchInput encNat ∧
    ComputableInPolyTime
      (fun w : SwitchBranchInput =>
        3 + 8 * (w.1.1.1.1.2 * (spec.layout w.1.1.1.1.1.1.1).L + w.1.1.1.2))
      encSwitchBranchInput encNat ∧
    ComputableInPolyTime
      (fun w : SwitchBranchInput =>
        if w.1.1.1.2 = 0 ∧ w.1.1.2 < (spec.layout w.1.1.1.1.1.1.1).τ then 0 else 3)
      encSwitchBranchInput encNat ∧
    ComputableInPolyTime
      (fun w : SwitchBranchInput =>
        if w.1.1.1.2 = 0 ∧ w.1.1.2 < (spec.layout w.1.1.1.1.1.1.1).τ then
          if w.2 ^^ decide (w.1.1.2 = (spec.layout w.1.1.1.1.1.1.1).expo w.1.1.1.2) then 0 else 8
        else if w.1.1.1.2 = 0 then
          1 + 8 * pay0Field (spec.layout w.1.1.1.1.1.1.1) w.1.1.1.1.2 w.1.1.2
        else 2 + 8 * ((w.1.1.1.1.2 * (spec.layout w.1.1.1.1.1.1.1).L + (w.1.1.1.2 - 1)) *
          (spec.layout w.1.1.1.1.1.1.1).P + w.1.1.2)) encSwitchBranchInput encNat ∧
    ComputableInPolyTime
      (fun w : SwitchBranchInput =>
        if w.1.1.1.2 = 0 ∧ w.1.1.2 < (spec.layout w.1.1.1.1.1.1.1).τ then 0 else 1)
      encSwitchBranchInput encNat ∧
    ComputableInPolyTime
      (fun w : SwitchBranchInput =>
        if w.1.1.1.2 = 0 ∧ w.1.1.2 < (spec.layout w.1.1.1.1.1.1.1).τ then (if w.2 then 0 else 8)
        else if w.1.1.1.2 = 0 then
          1 + 8 * pay0Field (spec.layout w.1.1.1.1.1.1.1) w.1.1.1.1.2 w.1.1.2
        else 2 + 8 * ((w.1.1.1.1.2 * (spec.layout w.1.1.1.1.1.1.1).L + (w.1.1.1.2 - 1)) *
          (spec.layout w.1.1.1.1.1.1.1).P + w.1.1.2)) encSwitchBranchInput encNat ∧
    ComputableInPolyTime
      (fun w : SwitchBranchInput => (spec.layout w.1.1.1.1.1.1.1).expo w.1.1.1.2)
      encSwitchBranchInput encNat := by
  let W5 := SwitchBranchInput; let encW5 := encSwitchBranchInput
  have hx5 : ComputableInPolyTime (fun w : W5 => w.1.1.1.1.1.1.1) encW5 encBits := by polytime
  have hτ : ComputableInPolyTime (fun w : W5 => (spec.layout w.1.1.1.1.1.1.1).τ)
      encW5 encUnary := by
    clear hx5; simp only [Layout.τ, PackedSpec.layout]; polytime
  have hL : ComputableInPolyTime (fun w : W5 => (spec.layout w.1.1.1.1.1.1.1).L) encW5 encUnary :=
    ((computableInPolyTime_layout_L spec).comp hx5).of_enc_eq fun _ => rfl
  have hP : ComputableInPolyTime (fun w : W5 => (spec.layout w.1.1.1.1.1.1.1).P)
      encW5 encUnary := by
    clear hx5 hτ hL; simp only [Layout.P, Layout.W, Layout.τ, PackedSpec.layout]; polytime
  have hsch : ComputableInPolyTime
      (fun w : W5 => schedule (spec.layout w.1.1.1.1.1.1.1).τ)
      encW5 (encList (encProd encUnary encUnary)) :=
    ((computableInPolyTime_layout_schedule spec).comp hx5).of_enc_eq fun _ => rfl
  have he : ComputableInPolyTime
      (fun w : W5 => (spec.layout w.1.1.1.1.1.1.1).expo w.1.1.1.2) encW5 encUnary := by
    clear hx5 hτ hL hP; unfold Layout.expo; polytime
  have hpay0_arg : ComputableInPolyTime
      (fun w : W5 => ((w.1.1.1.1.1.1.1, w.1.1.1.1.2), w.1.1.2))
      encW5 (encProd (encProd encBits encUnary) encUnary) := by
    clear hx5 hτ hL hP hsch he; polytime
  have hpay0 : ComputableInPolyTime
      (fun w : W5 => pay0Field (spec.layout w.1.1.1.1.1.1.1) w.1.1.1.1.2 w.1.1.2) encW5 encNat :=
    ((computableInPolyTime_pay0Field spec).comp hpay0_arg).of_enc_eq fun _ => rfl
  have hxorF : ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2)
      (encProd encBool encBool) encBool := ComputableInPolyTime.of_finite _
  have hxorBE : ComputableInPolyTime
      (fun w : W5 => w.2 ^^ decide (w.1.1.2 = (spec.layout w.1.1.1.1.1.1.1).expo w.1.1.1.2))
      encW5 encBool :=
    (hxorF.comp (by
      clear hx5 hτ hL hP hsch hpay0_arg hpay0 hxorF; polytime :
      ComputableInPolyTime
        (fun w : W5 => (w.2, decide (w.1.1.2 = (spec.layout w.1.1.1.1.1.1.1).expo w.1.1.1.2)))
        encW5 (encProd encBool encBool))).of_enc_eq fun _ => rfl
  have hoH : ComputableInPolyTime
      (fun w : W5 => 2 + 8 * ((w.1.1.1.1.2 * (spec.layout w.1.1.1.1.1.1.1).L + w.1.1.1.2) *
        (spec.layout w.1.1.1.1.1.1.1).P + w.1.1.2)) encW5 encNat := by
    clear hx5 hτ hsch he hpay0_arg hpay0 hxorF hxorBE; polytime
  have hcH : ComputableInPolyTime
      (fun w : W5 => 3 + 8 * (w.1.1.1.1.2 * (spec.layout w.1.1.1.1.1.1.1).L + w.1.1.1.2))
      encW5 encNat := by
    clear hx5 hτ hP hsch he hpay0_arg hpay0 hxorF hxorBE hoH; polytime
  have hcond0b : ComputableInPolyTime
      (fun w : W5 => decide (w.1.1.1.2 = 0 ∧ w.1.1.2 < (spec.layout w.1.1.1.1.1.1.1).τ))
      encW5 encBool := by
    clear hx5 hL hP hsch he hpay0_arg hpay0 hxorF hxorBE hoH hcH; polytime
  have hcond0 : ComputableInPolyTime (fun w : W5 => decide (w.1.1.1.2 = 0)) encW5 encBool := by
    clear hx5 hτ hL hP hsch he hpay0_arg hpay0 hxorF hxorBE hoH hcH hcond0b; polytime
  have hbrPay : ComputableInPolyTime
      (fun w : W5 => 1 + 8 * pay0Field (spec.layout w.1.1.1.1.1.1.1) w.1.1.1.1.2 w.1.1.2)
      encW5 encNat := by
    clear hx5 hτ hL hP hsch he hpay0_arg hxorF hxorBE hoH hcH hcond0b hcond0; polytime
  have hbrPrev : ComputableInPolyTime
      (fun w : W5 => 2 + 8 * ((w.1.1.1.1.2 * (spec.layout w.1.1.1.1.1.1.1).L + (w.1.1.1.2 - 1)) *
        (spec.layout w.1.1.1.1.1.1.1).P + w.1.1.2)) encW5 encNat := by
    clear hx5 hτ hsch he hpay0_arg hpay0 hxorF hxorBE hoH hcH hcond0b hcond0 hbrPay
    polytime
  have hbrElse := hcond0.ite hbrPay hbrPrev
  refine ⟨hoH, hcH,
    (hcond0b.ite (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 3)).of_enc_eq fun _ =>
      congrArg encNat (by simp only [decide_eq_true_eq]),
    (hcond0b.ite (hxorBE.ite (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 8))
      hbrElse).of_enc_eq fun _ => congrArg encNat (by simp only [decide_eq_true_eq]),
    (hcond0b.ite (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1)).of_enc_eq fun _ =>
      congrArg encNat (by simp only [decide_eq_true_eq]),
    (hcond0b.ite ((ComputableInPolyTime.snd _ encBool).ite (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 8)) hbrElse).of_enc_eq fun _ =>
      congrArg encNat (by simp only [decide_eq_true_eq]),
    ComputableInPolyTime.unary_to_binary.comp he⟩

private theorem computableInPolyTime_switchBranchCNF (spec : PackedSpec) :
    ComputableInPolyTime
      (fun w : SwitchBranchInput =>
        switchBranchCNF (spec.layout w.1.1.1.1.1.1.1)
          (packedWidthR (spec.layout w.1.1.1.1.1.1.1) spec.D.pairs.length) w.1.1.1.1.1.2
          w.1.1.1.1.1.1.2.1 w.1.1.1.1.1.1.2.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2)
      encSwitchBranchInput encCNF := by
  let W5 := SwitchBranchInput; let encW5 := encSwitchBranchInput
  have hx5 : ComputableInPolyTime (fun w : W5 => w.1.1.1.1.1.1.1) encW5 encBits := by polytime
  have hτ : ComputableInPolyTime (fun w : W5 => (spec.layout w.1.1.1.1.1.1.1).τ)
      encW5 encUnary := by
    clear hx5; simp only [Layout.τ, PackedSpec.layout]; polytime
  have hr : ComputableInPolyTime
      (fun w : W5 => packedWidthR (spec.layout w.1.1.1.1.1.1.1) spec.D.pairs.length)
      encW5 encUnary :=
    ((computableInPolyTime_packedWidthR spec).comp hx5).of_enc_eq fun _ => rfl
  obtain ⟨hoH, hcH, haM, haH, hbM, hbH, heB⟩ := computableInPolyTime_switchWireArgs spec
  have hmk (c : ℕ) {mode param high : W5 → ℕ}
      (hm : ComputableInPolyTime mode encW5 encNat)
      (hp : ComputableInPolyTime param encW5 encNat)
      (hh : ComputableInPolyTime high encW5 encNat) (sign : Bool) :
      ComputableInPolyTime
        (fun w : W5 => substLitCopy (spec.layout w.1.1.1.1.1.1.1).τ
          (packedWidthR (spec.layout w.1.1.1.1.1.1.1) spec.D.pairs.length) c w.1.1.1.1.1.2
          w.1.1.1.1.1.1.2.1 w.1.1.1.1.1.1.2.2 (mode w) (param w) (high w) 0 sign)
        encW5 encCNF := by
    have harg : ComputableInPolyTime
        (fun w : W5 => ((((((spec.layout w.1.1.1.1.1.1.1).τ,
            packedWidthR (spec.layout w.1.1.1.1.1.1.1) spec.D.pairs.length),
            (c, w.1.1.1.1.1.2)), ((mode w, param w), (high w, 0))),
            w.1.1.1.1.1.1.2), sign)) encW5 encSubstPar := by
      clear hx5 hoH hcH haM haH hbM hbH heB; polytime
    exact (computableInPolyTime_substLitCopy.comp harg).of_enc_eq fun _ => rfl
  have hswU : ComputableInPolyTime
      (fun w : W5 => switchUnits (spec.layout w.1.1.1.1.1.1.1).τ w.1.1.1.2 w.1.1.2 w.2)
      encW5 encCNF := by
    clear hx5 hr hoH hcH haM haH hbM hbH heB hmk; polytime [switchUnits]
  have h0 := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (hmk 0 (ComputableInPolyTime.const 4) heB hcH false) (hmk 1 haM heB haH false))
    (hmk 2 (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0) hoH true)
  have h1 := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (hmk 0 (ComputableInPolyTime.const 4) heB hcH false) (hmk 1 haM heB haH true))
    (hmk 2 (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0) hoH false)
  have h2 := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (hmk 0 (ComputableInPolyTime.const 4) heB hcH true)
      (hmk 1 hbM (ComputableInPolyTime.const 0) hbH false))
    (hmk 2 (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0) hoH true)
  have h3 := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (hmk 0 (ComputableInPolyTime.const 4) heB hcH true)
      (hmk 1 hbM (ComputableInPolyTime.const 0) hbH true))
    (hmk 2 (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0) hoH false)
  have hsW : ComputableInPolyTime (fun w : W5 => w.1.2) encW5 encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hbody := ((ComputableInPolyTime.unary_beq hsW (ComputableInPolyTime.const 0)).ite h0
    ((ComputableInPolyTime.unary_beq hsW (ComputableInPolyTime.const 1)).ite h1
      ((ComputableInPolyTime.unary_beq hsW (ComputableInPolyTime.const 2)).ite h2 h3)))
  exact (ComputableInPolyTime.listAppend' hswU hbody).of_enc_eq fun w =>
    congrArg encCNF (by simp only [switchBranchCNF, beq_iff_eq])

attribute [local irreducible] blockClauseIdxAt fixedClauseBranchCNF shiftedClauseBranchCNF
  switchBranchCNF

private theorem computableInPolyTime_fixedCNFs (spec : PackedSpec) :
    let R := spec.D.pairs.length
    ComputableInPolyTime
      (fun a : (List Bool × (CNF ℕ × CNF ℕ)) × ℕ =>
        (fixedInstPairs (spec.layout a.1.1) a.1.1.length).flatMap fun fi =>
          (List.range ((spec.layout a.1.1).G R)).flatMap fun gIdx =>
            (List.range 4).map fun s =>
              fixedClauseBranchCNF (spec.layout a.1.1).τ (packedWidthR (spec.layout a.1.1) R)
                (spec.layout a.1.1).N a.2 a.1.2.1 a.1.2.2
                (packedClauseAt (spec.layout a.1.1) spec.D (a.1.1[·]?)
                  (blockClauseIdxAt (spec.layout a.1.1) R fi.1 fi.2 gIdx s)))
      (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encList encCNF) := by
  intro R
  let A := (List Bool × (CNF ℕ × CNF ℕ)) × ℕ
  let encA := encProd (encProd encBits (encProd encCNF encCNF)) encUnary
  have hpairs : ComputableInPolyTime (fun a : A => fixedInstPairs (spec.layout a.1.1) a.1.1.length)
      encA (encList (encProd encNat encNat)) := by
    have hτA : ComputableInPolyTime (fun a : A => (spec.layout a.1.1).τ) encA encUnary := by
      simp only [Layout.τ, PackedSpec.layout]; polytime
    have hNA : ComputableInPolyTime (fun a : A => (spec.layout a.1.1).N) encA encNat :=
      ComputableInPolyTime.binary_two_pow.comp hτA
    clear hτA
    change ComputableInPolyTime
      (fun a : A => [(0, 0), (1, 0), (2, 0)] ++
        (List.range a.1.1.length).map (fun t => (4, t)) ++
        (List.range spec.k).map (fun j => (6, j * (spec.layout a.1.1).N)))
      encA (encList (encProd encNat encNat))
    polytime
  let F3 := ((A × (ℕ × ℕ)) × ℕ) × ℕ
  let encF3 := encProd (encProd (encProd encA (encProd encNat encNat)) encUnary) encUnary
  have hA3 : ComputableInPolyTime (fun q : F3 => q.1.1.1) encF3 encA :=
    (ComputableInPolyTime.fst encA _).comp
      ((ComputableInPolyTime.fst _ encUnary).comp (ComputableInPolyTime.fst _ encUnary))
  have hx3 : ComputableInPolyTime (fun q : F3 => q.1.1.1.1.1) encF3 encBits :=
    ((ComputableInPolyTime.fst encBits _).comp (ComputableInPolyTime.fst _ encUnary)).comp hA3
  have hfi3 : ComputableInPolyTime (fun q : F3 => q.1.1.2) encF3 (encProd encNat encNat) :=
    (ComputableInPolyTime.snd encA _).comp
      ((ComputableInPolyTime.fst _ encUnary).comp (ComputableInPolyTime.fst _ encUnary))
  have hg3 : ComputableInPolyTime (fun q : F3 => q.1.2) encF3 encUnary :=
    (ComputableInPolyTime.snd _ encUnary).comp (ComputableInPolyTime.fst _ encUnary)
  have hidx : ComputableInPolyTime
      (fun q : F3 => blockClauseIdxAt (spec.layout q.1.1.1.1.1) R q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      encF3 encNat :=
    ((computableInPolyTime_blockClauseIdxAt spec).comp
      (hx3.prod (hfi3.prod (hg3.prod (ComputableInPolyTime.snd _ encUnary))))).of_enc_eq
      fun _ => rfl
  have hcl : ComputableInPolyTime
      (fun q : F3 => packedClauseAt (spec.layout q.1.1.1.1.1) spec.D (q.1.1.1.1.1[·]?)
        (blockClauseIdxAt (spec.layout q.1.1.1.1.1) R q.1.1.2.1 q.1.1.2.2 q.1.2 q.2))
      encF3 (encClause encNat) :=
    ((computableInPolyTime_packedClauseAt_both spec).1.comp (hx3.prod hidx)).of_enc_eq fun _ => rfl
  have hf3 : ComputableInPolyTime
      (fun q : F3 => fixedClauseBranchCNF (spec.layout q.1.1.1.1.1).τ
        (packedWidthR (spec.layout q.1.1.1.1.1) R) (spec.layout q.1.1.1.1.1).N q.1.1.1.2
        q.1.1.1.1.2.1 q.1.1.1.1.2.2
        (packedClauseAt (spec.layout q.1.1.1.1.1) spec.D (q.1.1.1.1.1[·]?)
          (blockClauseIdxAt (spec.layout q.1.1.1.1.1) R q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)))
      encF3 encCNF :=
    ((computableInPolyTime_fixedClauseBranchCNF spec).comp (hA3.prod hcl)).of_enc_eq fun _ => rfl
  have hG1 : ComputableInPolyTime (fun q : A × (ℕ × ℕ) => (spec.layout q.1.1.1).G R)
      (encProd encA (encProd encNat encNat)) encUnary :=
    ((Layout.computableInPolyTime_G spec.k spec.S R).comp
      (by clear hpairs hA3 hx3 hfi3 hg3 hidx hcl hf3; polytime : ComputableInPolyTime
        (fun q : A × (ℕ × ℕ) => q.1.1.1.length + spec.κ)
        (encProd encA (encProd encNat encNat)) encUnary)).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.flatMapWithInput hpairs
    (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hG1)
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.const (List.range 4)) hf3))

private theorem computableInPolyTime_shiftedCNFs (spec : PackedSpec) :
    let R := spec.D.pairs.length
    ComputableInPolyTime
      (fun a : (List Bool × (CNF ℕ × CNF ℕ)) × ℕ =>
        (shiftedInstPairs (spec.layout a.1.1)).flatMap fun fi =>
          (List.range ((spec.layout a.1.1).G R)).flatMap fun gIdx =>
            (List.range 4).flatMap fun s =>
              let cl₀ := packedClauseAt (spec.layout a.1.1) spec.D (fun _ => none)
                (blockClauseIdxAt (spec.layout a.1.1) R fi.1 fi.2 gIdx s)
              (List.range (spec.layout a.1.1).τ).map fun p =>
                shiftedClauseBranchCNF (spec.layout a.1.1).τ (packedWidthR (spec.layout a.1.1) R)
                  (spec.layout a.1.1).N a.2 a.1.2.1 a.1.2.2 (carryUnits p) p cl₀)
      (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encList encCNF) := by
  intro R
  let A := (List Bool × (CNF ℕ × CNF ℕ)) × ℕ
  let encA := encProd (encProd encBits (encProd encCNF encCNF)) encUnary
  have hpairs : ComputableInPolyTime (fun a : A => shiftedInstPairs (spec.layout a.1.1))
      encA (encList (encProd encNat encNat)) := by
    have hτA : ComputableInPolyTime (fun a : A => (spec.layout a.1.1).τ) encA encUnary := by
      simp only [Layout.τ, PackedSpec.layout]; polytime
    have hNA : ComputableInPolyTime (fun a : A => (spec.layout a.1.1).N) encA encNat :=
      ComputableInPolyTime.binary_two_pow.comp hτA
    clear hτA
    change ComputableInPolyTime
      (fun a : A => [(3, 0)] ++ (List.range spec.k).map (fun j => (5, j)) ++
        (List.range spec.k).map (fun j => (6, j * (spec.layout a.1.1).N + 1)))
      encA (encList (encProd encNat encNat))
    polytime
  let S3 := ((A × (ℕ × ℕ)) × ℕ) × ℕ
  let encS3 := encProd (encProd (encProd encA (encProd encNat encNat)) encUnary) encUnary
  let S4 := S3 × ℕ; let encS4 := encProd encS3 encUnary
  have hS3 : ComputableInPolyTime (fun q : S4 => q.1) encS4 encS3 :=
    ComputableInPolyTime.fst encS3 encUnary
  have hA4 : ComputableInPolyTime (fun q : S4 => q.1.1.1.1) encS4 encA :=
    ((ComputableInPolyTime.fst encA _).comp
      ((ComputableInPolyTime.fst _ encUnary).comp (ComputableInPolyTime.fst _ encUnary))).comp hS3
  have hx4 : ComputableInPolyTime (fun q : S4 => q.1.1.1.1.1.1) encS4 encBits :=
    ((ComputableInPolyTime.fst encBits _).comp (ComputableInPolyTime.fst _ encUnary)).comp hA4
  have hfi4 : ComputableInPolyTime (fun q : S4 => q.1.1.1.2) encS4 (encProd encNat encNat) :=
    ((ComputableInPolyTime.snd encA _).comp
      ((ComputableInPolyTime.fst _ encUnary).comp (ComputableInPolyTime.fst _ encUnary))).comp hS3
  have hg4 : ComputableInPolyTime (fun q : S4 => q.1.1.2) encS4 encUnary :=
    ((ComputableInPolyTime.snd _ encUnary).comp (ComputableInPolyTime.fst _ encUnary)).comp hS3
  have hs4 : ComputableInPolyTime (fun q : S4 => q.1.2) encS4 encUnary :=
    (ComputableInPolyTime.snd _ encUnary).comp hS3
  have hp4U : ComputableInPolyTime (fun q : S4 => q.2) encS4 encUnary :=
    ComputableInPolyTime.snd encS3 encUnary
  have hidx : ComputableInPolyTime
      (fun q : S4 => blockClauseIdxAt (spec.layout q.1.1.1.1.1.1) R q.1.1.1.2.1 q.1.1.1.2.2
        q.1.1.2 q.1.2) encS4 encNat :=
    ((computableInPolyTime_blockClauseIdxAt spec).comp
      (hx4.prod (hfi4.prod (hg4.prod hs4)))).of_enc_eq fun _ => rfl
  have hcl : ComputableInPolyTime
      (fun q : S4 => packedClauseAt (spec.layout q.1.1.1.1.1.1) spec.D (fun _ => none)
        (blockClauseIdxAt (spec.layout q.1.1.1.1.1.1) R q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2 q.1.2))
      encS4 (encClause encNat) :=
    ((computableInPolyTime_packedClauseAt_both spec).2.comp (hx4.prod hidx)).of_enc_eq fun _ => rfl
  have hf4 : ComputableInPolyTime
      (fun q : S4 => shiftedClauseBranchCNF (spec.layout q.1.1.1.1.1.1).τ
        (packedWidthR (spec.layout q.1.1.1.1.1.1) R) (spec.layout q.1.1.1.1.1.1).N q.1.1.1.1.2
        q.1.1.1.1.1.2.1 q.1.1.1.1.1.2.2 (carryUnits q.2) q.2
        (packedClauseAt (spec.layout q.1.1.1.1.1.1) spec.D (fun _ => none)
          (blockClauseIdxAt (spec.layout q.1.1.1.1.1.1) R q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2 q.1.2)))
      encS4 encCNF :=
    ((computableInPolyTime_shiftedClauseBranchCNF spec).comp
      ((hA4.prod hcl).prod
        ((computableInPolyTime_carryUnits.comp hp4U).prod
          (ComputableInPolyTime.unary_to_binary.comp hp4U)))).of_enc_eq fun _ => rfl
  have hG1 : ComputableInPolyTime (fun q : A × (ℕ × ℕ) => (spec.layout q.1.1.1).G R)
      (encProd encA (encProd encNat encNat)) encUnary :=
    ((Layout.computableInPolyTime_G spec.k spec.S R).comp
      (by clear hpairs hS3 hA4 hx4 hfi4 hg4 hs4 hp4U hidx hcl hf4; polytime : ComputableInPolyTime
        (fun q : A × (ℕ × ℕ) => q.1.1.1.length + spec.κ)
        (encProd encA (encProd encNat encNat)) encUnary)).of_enc_eq fun _ => rfl
  have hτ3 : ComputableInPolyTime (fun q : S3 => (spec.layout q.1.1.1.1.1).τ) encS3 encUnary := by
    clear hpairs hS3 hA4 hx4 hfi4 hg4 hs4 hp4U hidx hcl hf4 hG1
    simp only [Layout.τ, PackedSpec.layout]; polytime
  exact ComputableInPolyTime.flatMapWithInput hpairs
    (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hG1)
      (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.const (List.range 4))
        (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hτ3) hf4)))

private theorem computableInPolyTime_inSymGeCNFs (spec : PackedSpec) :
    let R := spec.D.pairs.length
    ComputableInPolyTime
      (fun a : (List Bool × (CNF ℕ × CNF ℕ)) × ℕ =>
        (List.range ((spec.layout a.1.1).G R)).flatMap fun gIdx =>
          (List.range 4).flatMap fun s =>
            let cl₀ := packedClauseAt (spec.layout a.1.1) spec.D (fun _ => none)
              (blockClauseIdxAt (spec.layout a.1.1) R 4 0 gIdx s)
            (List.range ((spec.layout a.1.1).τ + 1)).map fun d =>
              shiftedClauseBranchCNF (spec.layout a.1.1).τ (packedWidthR (spec.layout a.1.1) R)
                (spec.layout a.1.1).N a.2 a.1.2.1 a.1.2.2
                (geUnits (spec.layout a.1.1).τ a.1.1.length d) 0 cl₀)
      (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encList encCNF) := by
  intro R
  let A := (List Bool × (CNF ℕ × CNF ℕ)) × ℕ
  let encA := encProd (encProd encBits (encProd encCNF encCNF)) encUnary
  let I2 := (A × ℕ) × ℕ; let encI2 := encProd (encProd encA encUnary) encUnary
  let I3 := I2 × ℕ; let encI3 := encProd encI2 encUnary
  have hA3 : ComputableInPolyTime (fun q : I3 => q.1.1.1) encI3 encA :=
    (ComputableInPolyTime.fst encA encUnary).comp
      ((ComputableInPolyTime.fst _ encUnary).comp (ComputableInPolyTime.fst encI2 encUnary))
  have hx3 : ComputableInPolyTime (fun q : I3 => q.1.1.1.1.1) encI3 encBits :=
    ((ComputableInPolyTime.fst encBits _).comp (ComputableInPolyTime.fst _ encUnary)).comp hA3
  have hg3 : ComputableInPolyTime (fun q : I3 => q.1.1.2) encI3 encUnary :=
    (ComputableInPolyTime.snd encA encUnary).comp
      ((ComputableInPolyTime.fst _ encUnary).comp (ComputableInPolyTime.fst encI2 encUnary))
  have hs3 : ComputableInPolyTime (fun q : I3 => q.1.2) encI3 encUnary :=
    (ComputableInPolyTime.snd _ encUnary).comp (ComputableInPolyTime.fst encI2 encUnary)
  have hidx : ComputableInPolyTime
      (fun q : I3 => blockClauseIdxAt (spec.layout q.1.1.1.1.1) R 4 0 q.1.1.2 q.1.2)
      encI3 encNat :=
    ((computableInPolyTime_blockClauseIdxAt spec).comp
      (hx3.prod ((ComputableInPolyTime.const (4, 0)).prod (hg3.prod hs3)))).of_enc_eq fun _ => rfl
  have hcl : ComputableInPolyTime
      (fun q : I3 => packedClauseAt (spec.layout q.1.1.1.1.1) spec.D (fun _ => none)
        (blockClauseIdxAt (spec.layout q.1.1.1.1.1) R 4 0 q.1.1.2 q.1.2))
      encI3 (encClause encNat) :=
    ((computableInPolyTime_packedClauseAt_both spec).2.comp (hx3.prod hidx)).of_enc_eq fun _ => rfl
  have hge3 : ComputableInPolyTime
      (fun q : I3 => geUnits (spec.layout q.1.1.1.1.1).τ q.1.1.1.1.1.length q.2)
      encI3 encCNF := by
    have hτ3 : ComputableInPolyTime (fun q : I3 => (spec.layout q.1.1.1.1.1).τ) encI3 encUnary := by
      clear hA3 hx3 hg3 hs3 hidx hcl; simp only [Layout.τ, PackedSpec.layout]; polytime
    have hlen3 : ComputableInPolyTime (fun q : I3 => q.1.1.1.1.1.length) encI3 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (by clear hA3 hx3 hg3 hs3 hidx hcl hτ3; polytime : ComputableInPolyTime
          (fun q : I3 => q.1.1.1.1.1.length) encI3 encUnary)
    exact (computableInPolyTime_geUnits.comp
      ((hτ3.prod hlen3).prod (ComputableInPolyTime.snd encI2 encUnary))).of_enc_eq fun _ => rfl
  have hf3 : ComputableInPolyTime
      (fun q : I3 => shiftedClauseBranchCNF (spec.layout q.1.1.1.1.1).τ
        (packedWidthR (spec.layout q.1.1.1.1.1) R) (spec.layout q.1.1.1.1.1).N q.1.1.1.2
        q.1.1.1.1.2.1 q.1.1.1.1.2.2
        (geUnits (spec.layout q.1.1.1.1.1).τ q.1.1.1.1.1.length q.2) 0
        (packedClauseAt (spec.layout q.1.1.1.1.1) spec.D (fun _ => none)
          (blockClauseIdxAt (spec.layout q.1.1.1.1.1) R 4 0 q.1.1.2 q.1.2)))
      encI3 encCNF :=
    ((computableInPolyTime_shiftedClauseBranchCNF spec).comp
      ((hA3.prod hcl).prod (hge3.prod (ComputableInPolyTime.const 0)))).of_enc_eq fun _ => rfl
  have hG0 : ComputableInPolyTime (fun a : A => (spec.layout a.1.1).G R) encA encUnary :=
    ((Layout.computableInPolyTime_G spec.k spec.S R).comp
      (by clear hA3 hx3 hg3 hs3 hidx hcl hge3 hf3; polytime : ComputableInPolyTime
        (fun a : A => a.1.1.length + spec.κ) encA encUnary)).of_enc_eq fun _ => rfl
  have hτ2 : ComputableInPolyTime (fun q : I2 => (spec.layout q.1.1.1.1).τ + 1)
      encI2 encUnary := by
    clear hA3 hx3 hg3 hs3 hidx hcl hge3 hf3 hG0
    simp only [Layout.τ, PackedSpec.layout]; polytime
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hG0)
    (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.const (List.range 4))
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hτ2) hf3))

private theorem computableInPolyTime_switchCNFs (spec : PackedSpec) :
    let R := spec.D.pairs.length
    ComputableInPolyTime
      (fun a : (List Bool × (CNF ℕ × CNF ℕ)) × ℕ =>
        (List.range (spec.layout a.1.1).k).flatMap fun j =>
          (List.range (spec.layout a.1.1).L).flatMap fun ℓ =>
            (List.range (spec.layout a.1.1).P).flatMap fun b =>
              (List.range 4).flatMap fun s =>
                (if ℓ = 0 ∧ b < (spec.layout a.1.1).τ then [false, true] else [false]).map
                  fun bBit =>
                    switchBranchCNF (spec.layout a.1.1) (packedWidthR (spec.layout a.1.1) R) a.2
                      a.1.2.1 a.1.2.2 j ℓ b s bBit)
      (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encList encCNF) := by
  intro R
  let A := (List Bool × (CNF ℕ × CNF ℕ)) × ℕ
  let encA := encProd (encProd encBits (encProd encCNF encCNF)) encUnary
  let W4 := (((A × ℕ) × ℕ) × ℕ) × ℕ
  let encW4 := encProd (encProd (encProd (encProd encA encUnary) encUnary) encUnary) encUnary
  have hbits4 : ComputableInPolyTime
      (fun w : W4 => if w.1.1.2 = 0 ∧ w.1.2 < (spec.layout w.1.1.1.1.1.1).τ
        then [false, true] else [false]) encW4 (encList encBool) := by
    simp only [Layout.τ, PackedSpec.layout]; polytime
  have hL1 : ComputableInPolyTime (fun w : A × ℕ => (spec.layout w.1.1.1).L)
      (encProd encA encUnary) encUnary :=
    ((computableInPolyTime_layout_L spec).comp
      ((ComputableInPolyTime.fst encBits _).comp
        ((ComputableInPolyTime.fst _ encUnary).comp
          (ComputableInPolyTime.fst encA encUnary)))).of_enc_eq fun _ => rfl
  have hP2 : ComputableInPolyTime (fun w : (A × ℕ) × ℕ => (spec.layout w.1.1.1.1).P)
      (encProd (encProd encA encUnary) encUnary) encUnary := by
    clear hbits4 hL1; simp only [Layout.P, Layout.W, Layout.τ, PackedSpec.layout]; polytime
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.const (List.range spec.k))
    (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL1)
      (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hP2)
        (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.const (List.range 4))
          (ComputableInPolyTime.mapWithInput hbits4 (computableInPolyTime_switchBranchCNF spec)))))

private theorem computableInPolyTime_allBranchCNFsFromTemplates (spec : PackedSpec) :
    ComputableInPolyTime
      (fun a : (List Bool × (CNF ℕ × CNF ℕ)) × ℕ =>
        allBranchCNFsFromTemplates spec a.1.1 a.1.2.1 a.1.2.2 a.2)
      (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encList encCNF) :=
  (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' (computableInPolyTime_fixedCNFs spec)
        (computableInPolyTime_shiftedCNFs spec))
      (computableInPolyTime_inSymGeCNFs spec))
    (computableInPolyTime_switchCNFs spec)).of_enc_eq fun _ => rfl

/-- Compile all `poly(|x|)` branch CNFs for `(spec, x, code, cut)` using `circuitCutCNF`. -/
def allBranchCNFsOfSpec (K_dep K_chk : ℕ) (spec : PackedSpec) (x : List Bool)
    (code : FullCode) (cut : List ℕ) : List (CNF ℕ) :=
  let r := packedWidthR (spec.layout x) spec.D.pairs.length
  let cnfF := circuitCutCNF K_dep K_chk r code cut false
  let cnfT := circuitCutCNF K_dep K_chk r code cut true
  allBranchCNFsFromTemplates spec x cnfF cnfT cut.length

/-- Width, variable-count, and exact `KSAT (K_chk + 1)` equivalence for `allBranchCNFsOfSpec`. -/
theorem allBranchCNFsOfSpec_spec (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep) (hK : K_dep ≤ K_chk)
    (spec : PackedSpec) (x : List Bool)
    (W : Circuit (fullSignature 2 Bool) (packedWidthR (spec.layout x) spec.D.pairs.length) 1)
    (cut : List ℕ) (hcut_lt : ∀ c ∈ cut, c < W.size)
    (hok : (buildDepTable K_dep K_chk (packedWidthR (spec.layout x) spec.D.pairs.length)
      W.code.1 cut).1 = true) :
    let Λ := spec.layout x; let R := spec.D.pairs.length; let r := packedWidthR Λ R
    let cnfs := allBranchCNFsOfSpec K_dep K_chk spec x W.code cut
    (∀ φ ∈ cnfs, (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧ φ.numVars ≤ Λ.τ + 3 * cut.length) ∧
    ((packedFormula Λ spec.D (x[·]?)).eval
        (fun v => W.eval (fullInterpretation (k := 2)) (natToBitString r v) 0) = true ↔
      ∀ φ ∈ cnfs, φ ∉ KSAT (K_chk + 1)) := by
  intro Λ R r cnfs
  let Cut : Finset (Fin W.size) := Finset.univ.filter fun j => j.val ∈ cut
  have hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut := fun j => by
    simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and]
  have hF := circuitCutCNF_width_and_vars K_dep K_chk hK1 hK W cut Cut hcut_iff false
  have hT := circuitCutCNF_width_and_vars K_dep K_chk hK1 hK W cut Cut hcut_iff true
  have heval : ∀ (y : BitString r) (target : Bool),
      W.eval (fullInterpretation (k := 2)) y 0 = target ↔
      ∃ z : Fin cut.length → Bool,
        (if target then circuitCutCNF K_dep K_chk r W.code cut true
          else circuitCutCNF K_dep K_chk r W.code cut false).eval
        (fun w => if hw : w < r then y ⟨w, hw⟩
          else if hwc : w - r < cut.length then z ⟨w - r, hwc⟩ else false) = true := by
    intro y target; cases target
    · simpa only [Bool.false_eq_true, ↓reduceIte] using
        eval_eq_iff_exists_eval_circuitCutCNF K_dep K_chk hK1 hK W cut hcut_lt hok y false
    · simpa only [↓reduceIte] using
        eval_eq_iff_exists_eval_circuitCutCNF K_dep K_chk hK1 hK W cut hcut_lt hok y true
  obtain ⟨hbd, hequiv⟩ := allBranchCNFsFromTemplates_spec spec x hF hT
    (fun y => W.eval (fullInterpretation (k := 2)) y 0) heval
  exact ⟨hbd, hequiv.trans ⟨fun hunsat φ hφ hmem => hunsat φ hφ hmem.2,
    fun hnot φ hφ hsat => hnot φ hφ ⟨(hbd φ hφ).1, hsat⟩⟩⟩

/-- Polynomial-time certificate for `allBranchCNFsOfSpec`. -/
theorem computableInPolyTime_allBranchCNFsOfSpec (K_dep K_chk : ℕ) (spec : PackedSpec) :
    ComputableInPolyTime
      (fun p : (List Bool × FullCode) × List ℕ =>
        allBranchCNFsOfSpec K_dep K_chk spec p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encFullCode) (encList encNat)) (encList encCNF) := by
  let P := (List Bool × FullCode) × List ℕ
  let encP := encProd (encProd encBits encFullCode) (encList encNat)
  have hr : ComputableInPolyTime
      (fun p : P => packedWidthR (spec.layout p.1.1) spec.D.pairs.length) encP encUnary :=
    ((computableInPolyTime_packedWidthR spec).comp
      (by polytime : ComputableInPolyTime (fun p : P => p.1.1) encP encBits)).of_enc_eq fun _ => rfl
  have hcnf (tgt : Bool) : ComputableInPolyTime
      (fun p : P =>
        circuitCutCNF K_dep K_chk (packedWidthR (spec.layout p.1.1) spec.D.pairs.length)
          p.1.2 p.2 tgt) encP encCNF :=
    ((computableInPolyTime_circuitCutCNF K_dep K_chk).comp
      ((hr.prod ((ComputableInPolyTime.snd encBits encFullCode).comp
        (ComputableInPolyTime.fst _ _))).prod
        ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const tgt)))).of_enc_eq
      fun _ => rfl
  exact ((computableInPolyTime_allBranchCNFsFromTemplates spec).comp
    ((((by polytime : ComputableInPolyTime (fun p : P => p.1.1) encP encBits).prod
      ((hcnf false).prod (hcnf true))).prod
      (by polytime : ComputableInPolyTime (fun p : P => p.2.length) encP encUnary)))).of_enc_eq
    fun _ => rfl

end BranchPolyTime

end Cslib.Complexity.BoundedTreewidthCircuitLB
