/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.WordRounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Binary
public import Mathlib.Algebra.Order.Field.Rat
import CslibFrontier.Computability.Complexity.Classes.GameShape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Residue-decoding and fair-coin counting helpers for public-coin GKR

Auxiliary definitions and lemmas shared with
`CslibFrontier.Computability.Interactive.GKR.MatrixPowerPublicCoin`:

* `Cslib.Interactive.GKR.MatrixPower.decodeCoeffs`: decodes `D + 1` fixed-width (`elemWidth p`-bit)
  big-endian residues modulo `max p 1` (reusing `WordRounds.listRows`, `WordRounds.elemWidth`, and
  `Cslib.BitString.binaryValue`), together with its exact inverse property on
  `WordRounds.encodeResidues`, degree bound, and polynomial-time computability.
* `Cslib.Interactive.GKR.MatrixPower.mul_sq_le_two_pow_coinBits`: natural-number form of
  `WordRounds.mul_div_coinBits_le`.
* `Cslib.Interactive.GKR.MatrixPower.evalRat_verifier_disagree_le`: one-round public-coin
  Schwartz–Zippel disagreement bound over `cw`-bit fair-coin blocks reduced modulo a prime `p`.
-/

public section

open Cslib.BitString Cslib.Complexity.GameShape
open Turing Turing.MultiTapeTM
open scoped ENNReal

namespace Cslib.Interactive.GKR.MatrixPower

/-- Decode `D + 1` fixed-width (`elemWidth p`-bit) big-endian residues modulo `max p 1`. -/
def decodeCoeffs (p D : ℕ) (word : List Bool) : List ℕ :=
  if p = 0 then []
  else (listRows (D + 1) (elemWidth p) word).map fun row => binaryValue row % max p 1

private theorem length_decodeCoeffs {p : ℕ} (hp : 0 < p) (D : ℕ) (word : List Bool) :
    (decodeCoeffs p D word).length = D + 1 := by
  simp only [decodeCoeffs, hp.ne', ↓reduceIte, List.length_map, length_listRows]

private theorem listRow_encodeResidues_lt {p : ℕ} (l : List ℕ) (hl : ∀ a ∈ l, a < p) (i : ℕ)
    (hi : i < l.length) :
    listRow (elemWidth p) i (encodeResidues p l) = binaryWord (elemWidth p) l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha : (binaryWord (elemWidth p) a).length = elemWidth p :=
      length_binaryWord ((hl a List.mem_cons_self).trans
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p))
    cases i with
    | zero =>
      simp only [listRow, encodeResidues, List.flatMap_cons, Nat.zero_mul, List.drop_zero,
        List.append_assoc, List.take_append_of_le_length ha.symm.le, List.take_of_length_le ha.le,
        List.getElem_cons_zero]
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [listRow, encodeResidues, List.flatMap_cons, Nat.succ_mul, Nat.add_comm,
        ← List.drop_drop, List.drop_append_of_le_length ha.symm.le, List.drop_of_length_le ha.le,
        List.nil_append, List.getElem_cons_succ]
      exact ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) i hi

/-- `decodeCoeffs` recovers `D + 1` canonical residues modulo `p > 0` from `encodeResidues`. -/
theorem decodeCoeffs_encodeResidues {p : ℕ} (hp : 0 < p) (D : ℕ) {cs : List ℕ}
    (hlen : cs.length = D + 1) (hlt : ∀ c ∈ cs, c < p) :
    decodeCoeffs p D (encodeResidues p cs) = cs := by
  have hmax : max p 1 = p := max_eq_left hp
  refine List.ext_getElem (by rw [length_decodeCoeffs hp, hlen]) fun i hi₁ hi₂ => ?_
  simp only [decodeCoeffs, hp.ne', ↓reduceIte, listRows, List.map_map, List.getElem_map,
    List.getElem_range, Function.comp_apply, listRow_encodeResidues_lt cs hlt i hi₂,
    binaryValue_binaryWord, hmax, Nat.mod_eq_of_lt (hlt _ (List.getElem_mem hi₂))]

/-- The polynomial reconstructed from `decodeCoeffs p D word` has degree at most `D`. -/
theorem natDegree_ofNatCoeffList_decodeCoeffs_le {p : ℕ} [Fact p.Prime] (D : ℕ)
    (word : List Bool) :
    (Polynomial.ofNatCoeffList p (decodeCoeffs p D word)).natDegree ≤ D := by
  have h := Polynomial.natDegree_ofCoeffList_le
    ((decodeCoeffs p D word).map (Nat.cast : ℕ → ZMod p))
  rw [List.length_map, length_decodeCoeffs (Fact.out : p.Prime).pos] at h
  exact h.trans (by omega)

/-- `decodeCoeffs` is computable in polynomial time when `p` is binary and `D` is unary. -/
theorem decodeCoeffs_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p D : γ → ℕ} {word : γ → List Bool}
    (hp : ComputableInPolyTime p encIn encNat)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime (fun x => decodeCoeffs (p x) (D x) (word x)) encIn encNatList := by
  open ComputableInPolyTime in
  have hrows := bitsRowsWithInput (hD.unary_add' (const 1)) (elemWidth_pt hp) hword
  have hstep : ComputableInPolyTime (fun q : γ × List Bool => binaryValue q.2 % max (p q.1) 1)
      (encProd encIn encBits) encNat :=
    binary_mod' (bitsBinaryValue.comp (snd encIn encBits))
      (binary_max' (hp.comp (fst encIn encBits)) (const 1))
  exact ite_decide (decide_eq' hp (const 0)) (const []) (mapWith hstep id' hrows)

/-- Extract `M * p ^ 2 ≤ 2 ^ coinBits p M` from `mul_div_coinBits_le`. -/
theorem mul_sq_le_two_pow_coinBits {p M : ℕ} (hp : 0 < p) :
    M * p ^ 2 ≤ 2 ^ coinBits p M := by
  have h := mul_div_coinBits_le (M := M) hp
  rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast p,
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hp : (0 : ℝ) < p)] at h
  have hr : (M : ℝ) * ((p : ℝ) / 2 ^ coinBits p M) ≤ 1 / (p : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpowR : (0 : ℝ) < (2 : ℝ) ^ coinBits p M := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hpowR hpR] at hr
  have hN : M * p * p ≤ 2 ^ coinBits p M := by
    exact_mod_cast (by linarith : (M : ℝ) * (p : ℝ) * (p : ℝ) ≤ (2 : ℝ) ^ coinBits p M)
  simpa only [sq, mul_assoc] using hN

/-- Direct bijection between `Fin cw → Bool` and `Fin (2 ^ cw)` via `binaryValue`. -/
private def bitsEquivFin (cw : ℕ) : (Fin cw → Bool) ≃ Fin (2 ^ cw) where
  toFun r := ⟨binaryValue (List.ofFn r), by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn r)⟩
  invFun x := ofList cw (binaryWord cw x.val)
  left_inv r := by
    dsimp only
    have h : binaryWord cw (binaryValue (List.ofFn r)) = List.ofFn r := by
      simpa only [List.length_ofFn] using binaryWord_binaryValue (List.ofFn r)
    rw [h, ofList_ofFn]
  right_inv x := by
    apply Fin.ext
    dsimp only
    rw [ofFn_ofList (length_binaryWord x.isLt), binaryValue_binaryWord]

/-- Number of `cw`-bit words reducing to a fixed residue `z` modulo `p > 0` is at most
`2 ^ cw / p + 1`. -/
private theorem card_filter_mod_eq_le {p cw : ℕ} (hp : 0 < p) (z : ZMod p) :
    (Finset.univ.filter fun x : Fin (2 ^ cw) => ((x.val % p : ℕ) : ZMod p) = z).card ≤
      2 ^ cw / p + 1 := by
  have : NeZero p := ⟨hp.ne'⟩
  calc (Finset.univ.filter fun x : Fin (2 ^ cw) => ((x.val % p : ℕ) : ZMod p) = z).card
      ≤ (Finset.range (2 ^ cw / p + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.val / p) (fun x _ => ?_)
          (fun x hx y hy hdiv => ?_)
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le))
        · have hx' : x.val % p = z.val := by
            have := congrArg ZMod.val (Finset.mem_filter.mp hx).2
            rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)] at this
          have hy' : y.val % p = z.val := by
            have := congrArg ZMod.val (Finset.mem_filter.mp hy).2
            rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)] at this
          apply Fin.ext
          dsimp only at hdiv
          rw [← Nat.div_add_mod x.val p, ← Nat.div_add_mod y.val p, hdiv, hx', hy']
    _ = 2 ^ cw / p + 1 := Finset.card_range _

/-- Fraction of `cw`-bit fair-coin words landing in `S ⊆ ZMod p` modulo `p > 0`. -/
private theorem card_mod_mem_div_le {p cw : ℕ} (hp : 0 < p) (S : Finset (ZMod p)) :
    ((Finset.univ.filter fun r : Fin cw → Bool =>
      ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ∈ S).card : ℚ) / 2 ^ cw ≤
      (S.card : ℚ) / p + (p : ℚ) / 2 ^ cw := by
  have : NeZero p := ⟨hp.ne'⟩
  have hcard_eq : (Finset.univ.filter fun r : Fin cw → Bool =>
      ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ∈ S).card =
      (Finset.univ.filter fun x : Fin (2 ^ cw) => ((x.val % p : ℕ) : ZMod p) ∈ S).card :=
    Finset.card_bij (fun r _ => bitsEquivFin cw r) (fun _ hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr)
      (fun _ _ _ _ h => (bitsEquivFin cw).injective h)
      (fun x hx => ⟨(bitsEquivFin cw).symm x, by
        have hv : binaryValue (List.ofFn ((bitsEquivFin cw).symm x)) = x.val :=
          congrArg Fin.val ((bitsEquivFin cw).apply_symm_apply x)
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hv] using hx,
        (bitsEquivFin cw).apply_symm_apply x⟩)
  have hsub : (Finset.univ.filter fun x : Fin (2 ^ cw) => ((x.val % p : ℕ) : ZMod p) ∈ S) ⊆
      S.biUnion fun z => Finset.univ.filter fun x : Fin (2 ^ cw) =>
        ((x.val % p : ℕ) : ZMod p) = z := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_biUnion.mpr ⟨_, hx, by simp⟩
  have hnat : (Finset.univ.filter fun x : Fin (2 ^ cw) =>
      ((x.val % p : ℕ) : ZMod p) ∈ S).card ≤ S.card * (2 ^ cw / p + 1) :=
    (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum fun z _ => card_filter_mod_eq_le hp z).trans_eq
        (by simp [Finset.sum_const])))
  have hS : S.card ≤ p := (Finset.card_le_univ S).trans_eq (ZMod.card p)
  have hmul : p * (Finset.univ.filter fun r : Fin cw → Bool =>
      ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ∈ S).card ≤ S.card * 2 ^ cw + p * p := by
    rw [hcard_eq]
    have hd : p * (2 ^ cw / p) ≤ 2 ^ cw := Nat.mul_div_le _ _
    nlinarith
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hpowQ : (0 : ℚ) < (2 : ℚ) ^ cw := by positivity
  rw [div_add_div _ _ hpQ.ne' hpowQ.ne', div_le_div_iff₀ hpowQ (by positivity)]
  have hmulQ : (p : ℚ) * ((Finset.univ.filter fun r : Fin cw → Bool =>
      ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ∈ S).card : ℚ) ≤
      (S.card : ℚ) * (2 : ℚ) ^ cw + (p : ℚ) * (p : ℚ) := by exact_mod_cast hmul
  nlinarith

/-- One-round public-coin polynomial disagreement bound for `evalRat true`. -/
theorem evalRat_verifier_disagree_le {p cw d : ℕ} [Fact p.Prime]
    {g h : Polynomial (ZMod p)} (hne : g ≠ h) (hg : g.natDegree ≤ d) (hh : h.natDegree ≤ d)
    {φ : (Fin cw → Bool) → ℚ} {B : ℚ} (hB : 0 ≤ B) (hle1 : ∀ r, φ r ≤ 1)
    (hgood : ∀ r : Fin cw → Bool,
      g.eval ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ≠
        h.eval ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) → φ r ≤ B) :
    (∑ r : Fin cw → Bool, φ r) / (2 : ℚ) ^ cw ≤ B + ((d : ℚ) / p + (p : ℚ) / 2 ^ cw) := by
  let S : Finset (ZMod p) := Finset.univ.filter fun z => g.eval z = h.eval z
  have hScard : S.card ≤ d := by
    have hsub : S ⊆ (g - h).roots.toFinset := fun z hz => by
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne),
        Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
      exact (Finset.mem_filter.mp hz).2
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' (g - h)).trans
        ((Polynomial.natDegree_sub_le g h).trans (max_le hg hh))))
  let bad : Finset (Fin cw → Bool) :=
    Finset.univ.filter fun r => ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) ∈ S
  have hsum : ∑ r : Fin cw → Bool, φ r ≤ (2 : ℚ) ^ cw * B + (bad.card : ℚ) := by
    calc ∑ r : Fin cw → Bool, φ r
        ≤ ∑ r : Fin cw → Bool, (B + if r ∈ bad then (1 : ℚ) else 0) :=
          Finset.sum_le_sum fun r _ => by
            by_cases hr : r ∈ bad
            · simp only [hr, ↓reduceIte]
              linarith [hle1 r]
            · simp only [hr, ↓reduceIte, add_zero]
              exact hgood r fun heq => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩)
      _ = (2 : ℚ) ^ cw * B + (bad.card : ℚ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite,
            Finset.filter_mem_eq_inter, Finset.univ_inter, mul_zero, add_zero, mul_one,
            Nat.cast_pow, Nat.cast_ofNat]
  have hpowQ : (0 : ℚ) < (2 : ℚ) ^ cw := by positivity
  calc (∑ r : Fin cw → Bool, φ r) / (2 : ℚ) ^ cw
      ≤ ((2 : ℚ) ^ cw * B + (bad.card : ℚ)) / (2 : ℚ) ^ cw :=
        div_le_div_of_nonneg_right hsum hpowQ.le
    _ = B + (bad.card : ℚ) / (2 : ℚ) ^ cw := by field_simp
    _ ≤ B + ((S.card : ℚ) / p + (p : ℚ) / 2 ^ cw) :=
        add_le_add le_rfl (card_mod_mem_div_le (Fact.out : p.Prime).pos S)
    _ ≤ B + ((d : ℚ) / p + (p : ℚ) / 2 ^ cw) := by
        gcongr

end Cslib.Interactive.GKR.MatrixPower
