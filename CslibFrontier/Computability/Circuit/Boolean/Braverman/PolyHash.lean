/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Braverman.Fooling
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Point
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Polynomial-Hash Generator for Braverman's `AC⁰` Fooling Theorem

This module provides a shared, polynomial-time computable bit-level implementation of the
`k`-wise independent polynomial hash generator over `BinaryField w` for Braverman's `AC⁰` fooling
theorem [Braverman2010], supporting explicit `AC⁰` pseudorandom generator constructions (tracked
under [#895](https://github.com/cslib-community/cslib-frontier/issues/895), M3):

* `hornerPolyBits`: Horner evaluation of a polynomial over `BinaryField w` using an explicit
  multiplication table `tab`.
* `ac0ParamQ`, `ac0Independence`, `ac0FieldWidth`: Braverman's polylogarithmic independence and
  binary-field width parameters for size-`≤ (m + 1) ^ d`, fan-in-`≤ (m + 1) ^ d`, depth-`≤ Δ`
  `AC⁰` circuits on `m` inputs.
* `seedCoeffs`, `polyHashBits`: seed slicing into `k` width-`w` coefficient words and generation
  of `m` pseudorandom bits, with native `MultiTapeTM` `ComputableInPolyTime` combinators.
* `polyHashBits_fools`: soundness showing that `polyHashBits` over `k * w` uniform seed bits
  `1 / 12`-fools every bounded-size, bounded-fan-in, constant-depth `AC⁰` circuit.

## Main definitions

* `Cslib.Circuits.Boolean.Braverman.hornerPolyBits`
* `Cslib.Circuits.Boolean.Braverman.ac0ParamQ`,
  `Cslib.Circuits.Boolean.Braverman.ac0Independence`,
  `Cslib.Circuits.Boolean.Braverman.ac0FieldWidth`
* `Cslib.Circuits.Boolean.Braverman.seedCoeffs`,
  `Cslib.Circuits.Boolean.Braverman.polyHashBits`

## Main results

* `Cslib.Circuits.Boolean.Braverman.computableInPolyTime_ac0Independence`,
  `Cslib.Circuits.Boolean.Braverman.computableInPolyTime_ac0FieldWidth`,
  `Cslib.Circuits.Boolean.Braverman.computableInPolyTime_ac0FieldTable`,
  `Cslib.Circuits.Boolean.Braverman.computableInPolyTime_seedCoeffs'`,
  `Cslib.Circuits.Boolean.Braverman.computableInPolyTime_polyHashBits'`,
  `Cslib.Circuits.Boolean.Braverman.computableInPolyTime_polyHashPRG`: native polynomial-time
  computability of Braverman's parameter maps, seed slicing, and polynomial-hash evaluation.
* `Cslib.Circuits.Boolean.Braverman.polyHashBits_fools`: `1 / 12`-fooling of `AC⁰` circuits by
  `polyHashBits` over uniform `k * w`-bit seeds.

## References

* [M. Braverman, *Polylogarithmic independence fools `AC⁰` circuits*][Braverman2010]
-/

public section

namespace Cslib.Circuits.Boolean.Braverman

open _root_.Turing.MultiTapeTM Finset
open Cslib Cslib.BitString Cslib.BinaryField Cslib.Probability

/-- Horner evaluation of a polynomial with ascending coefficient words `coeffs` at `x` over the
explicit binary field of width `w` using multiplication table `tab`. -/
@[expose] def hornerPolyBits (tab : List (List (List Bool))) (w : ℕ)
    (coeffs : List (List Bool)) (x : List Bool) : List Bool :=
  coeffs.reverse.foldl (fun acc ci => BitString.listXor w [ci, fieldMul tab acc x]) []

/-- Error/size parameter `q = max (d · (⌊log₂(m + 1)⌋ + 1) + 1) 4` for `AC⁰` circuits of size and
fan-in at most `(m + 1) ^ d`. -/
@[expose] def ac0ParamQ (d m : ℕ) : ℕ :=
  max (d * (Nat.log 2 (m + 1) + 1) + 1) 4

/-- Braverman independence `k = independence Δ (ac0ParamQ d m)` for depth-`Δ` `AC⁰` circuits of size
and fan-in at most `(m + 1) ^ d`. -/
@[expose] def ac0Independence (d Δ m : ℕ) : ℕ :=
  independence Δ (ac0ParamQ d m)

/-- Binary-field bit width `w = max ⌈log₂(m + 1)⌉ 2` supporting `m` distinct evaluation points. -/
@[expose] def ac0FieldWidth (m : ℕ) : ℕ :=
  max (Nat.clog 2 (m + 1)) 2

/-- Slice a seed bitstring into `k` consecutive width-`w` coefficient words. -/
@[expose] def seedCoeffs (k w : ℕ) (seed : List Bool) : List (List Bool) :=
  (List.range k).map fun j => (seed.drop (j * w)).take w

/-- Evaluate the `m` pseudorandom bits produced by `hornerPolyBits` on coefficient list `coeffs`. -/
@[expose] def polyHashBits (tab : List (List (List Bool))) (m w : ℕ)
    (coeffs : List (List Bool)) : List Bool :=
  (List.range m).map fun i => (hornerPolyBits tab w coeffs i.bits).getD 0 false

@[simp] theorem length_polyHashBits (tab : List (List (List Bool))) (m w : ℕ)
    (coeffs : List (List Bool)) :
    (polyHashBits tab m w coeffs).length = m := by
  simp [polyHashBits]

private theorem fieldOfBits_hornerPolyBits {w : ℕ} (hw : w ≠ 0) (coeffs : List (List Bool))
    (x : List Bool) :
    fieldOfBits (BinaryField.basis hw) (hornerPolyBits (fieldTable w) w coeffs x) =
      ∑ j : Fin coeffs.length,
        fieldOfBits (BinaryField.basis hw) coeffs[j.val] *
          (fieldOfBits (BinaryField.basis hw) x) ^ (j : ℕ) := by
  have htab := isMulTable_fieldTable hw
  induction coeffs with
  | nil => simp [hornerPolyBits]
  | cons c₀ cs ih =>
    simp only [hornerPolyBits, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [fieldOfBits_listXor, List.map_cons, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_cons, List.sum_nil, add_zero, fieldOfBits_fieldMul htab, ih]
    change _ = ∑ j : Fin (cs.length + 1),
      fieldOfBits (BinaryField.basis hw) (c₀ :: cs)[j.val] *
        (fieldOfBits (BinaryField.basis hw) x) ^ (j : ℕ)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, Finset.sum_mul, mul_assoc, pow_succ]

private theorem fieldOfBits_natBits {w i : ℕ} (hw : w ≠ 0) (hi : i < 2 ^ w) :
    fieldOfBits (BinaryField.basis hw) i.bits = (BinaryField.equivFin hw).symm ⟨i, hi⟩ := by
  rw [fieldOfBits_basis, BinaryField.equivFin_symm_eq_mk_polyOfCode]
  apply (BinaryField.equivBits hw).injective
  rw [AddEquiv.apply_symm_apply]
  funext j
  rw [BinaryField.equivBits_mk hw (degree_polyOfCode_lt hi) j, coeff_polyOfCode,
    RingEquiv.apply_symm_apply, Turing.MultiTapeTM.BinarySub.bits_getD]

/-- Native polynomial-time computability of `ac0Independence d Δ` in unary. -/
theorem computableInPolyTime_ac0Independence (d Δ : ℕ) :
    ComputableInPolyTime (fun m : ℕ => ac0Independence d Δ m) encUnary encUnary := by
  polytime [ac0Independence, independence, level, ac0ParamQ]

/-- Native polynomial-time computability of `ac0FieldWidth` in unary. -/
theorem computableInPolyTime_ac0FieldWidth :
    ComputableInPolyTime ac0FieldWidth encUnary encUnary := by
  polytime [ac0FieldWidth]

@[local fun_prop]
private theorem computableInPolyTime_hornerPolyBits' {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {w : α → ℕ} {cs : α → List (List Bool)}
    {x : α → List Bool}
    (htab : ComputableInPolyTime tab encIn encTable)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hcs : ComputableInPolyTime cs encIn (encList encBits))
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => hornerPolyBits (tab a) (w a) (cs a) (x a)) encIn encBits := by
  open ComputableInPolyTime in
  let encPar := encProd (encProd encTable encUnary) encBits
  have hfold := foldlWith_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (encP := encPar) (par := fun a => ((tab a, w a), x a)) (list := fun a => (cs a).reverse)
    (init := fun _ => [])
    (step := fun par acc ci => BitString.listXor par.1.2 [ci, fieldMul par.1.1 acc par.2])
    (by polytime) (by polytime) (const []) (by polytime) (growth := w) (by growth_poly)
    fun _ _ _ _ => by simp [BitString.length_listXor]
  exact hfold.of_enc_eq fun _ => rfl

/-- Combinator form of `ComputableInPolyTime` for `seedCoeffs`. -/
theorem computableInPolyTime_seedCoeffs' {α : Type} {encIn : α ↪ List Bool}
    {k w : α → ℕ} {s : α → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hs : ComputableInPolyTime s encIn encBits) :
    ComputableInPolyTime (fun a => seedCoeffs (k a) (w a) (s a)) encIn (encList encBits) := by
  polytime [seedCoeffs]

/-- Combinator form of `ComputableInPolyTime` for `polyHashBits`. -/
theorem computableInPolyTime_polyHashBits' {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {m w : α → ℕ} {cs : α → List (List Bool)}
    (htab : ComputableInPolyTime tab encIn encTable)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hcs : ComputableInPolyTime cs encIn (encList encBits)) :
    ComputableInPolyTime (fun a => polyHashBits (tab a) (m a) (w a) (cs a)) encIn encBits := by
  have _ := computableInPolyTime_bits_unary
  polytime [polyHashBits]

private theorem pow_ac0FieldWidth_le (m : ℕ) : 2 ^ ac0FieldWidth m ≤ 2 * m + 4 := by
  unfold ac0FieldWidth
  by_cases h : Nat.clog 2 (m + 1) ≤ 2
  · rw [max_eq_right h]; omega
  · rw [max_eq_left (by omega)]
    have hpos : 0 < Nat.clog 2 (m + 1) := by omega
    have hlt : 2 ^ (Nat.clog 2 (m + 1) - 1) < m + 1 := by
      by_contra hle
      push Not at hle
      have := (Nat.clog_le_iff_le_pow one_lt_two).2 hle
      omega
    calc 2 ^ Nat.clog 2 (m + 1)
        = 2 * 2 ^ (Nat.clog 2 (m + 1) - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 * m := by omega
      _ ≤ 2 * m + 4 := by omega

/-- Native polynomial-time computability of `fieldTable (ac0FieldWidth m)` from unary `m`. -/
theorem computableInPolyTime_ac0FieldTable :
    ComputableInPolyTime (fun m : ℕ => fieldTable (ac0FieldWidth m)) encUnary encTable := by
  refine computableInPolyTime_fieldTable computableInPolyTime_ac0FieldWidth ?_
  exact (((PolyBounded.const 2).mul PolyBounded.self).add (.const 4)).mono fun m => by
    simp only [encUnary_apply, List.length_replicate]
    exact pow_ac0FieldWidth_le m

/-- End-to-end native polynomial-time computability of the Braverman PRG from unary output
length `m` and seed bits `s`, closing the `fieldTable` table parameter. -/
theorem computableInPolyTime_polyHashPRG (d Δ : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        polyHashBits (fieldTable (ac0FieldWidth p.1)) p.1 (ac0FieldWidth p.1)
          (seedCoeffs (ac0Independence d Δ p.1) (ac0FieldWidth p.1) p.2))
      (encProd encUnary encBits) encBits := by
  have hfst : ComputableInPolyTime (Prod.fst : ℕ × List Bool → ℕ)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.fst encUnary encBits
  have hsnd : ComputableInPolyTime (Prod.snd : ℕ × List Bool → List Bool)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.snd encUnary encBits
  exact computableInPolyTime_polyHashBits'
    (computableInPolyTime_ac0FieldTable.comp hfst)
    hfst
    (computableInPolyTime_ac0FieldWidth.comp hfst)
    (computableInPolyTime_seedCoeffs'
      ((computableInPolyTime_ac0Independence d Δ).comp hfst)
      (computableInPolyTime_ac0FieldWidth.comp hfst)
      hsnd)

private theorem ofList_polyHashBits_eq_polynomialHash {m k w : ℕ} (hw0 : w ≠ 0)
    (hm_lt_2w : m < 2 ^ w) (seed : BitString (k * w)) :
    let ptMap : Fin m → BinaryField w := fun i =>
      (BinaryField.equivFin hw0).symm ⟨i.val, i.isLt.trans hm_lt_2w⟩
    let π0 : BinaryField w →+ ZMod 2 :=
      { toFun := fun a => (BinaryField.basis hw0).repr a ⟨0, Nat.pos_of_ne_zero hw0⟩
        map_zero' := by simp
        map_add' := fun a b => by simp }
    let seedEquiv : BitString (k * w) ≃ (Fin k → BinaryField w) :=
      (BitString.pointEquiv (BinaryField.equivBits hw0).toEquiv).symm
    BitString.ofList m
        (polyHashBits (fieldTable w) m w (seedCoeffs k w (List.ofFn seed))) =
      fun i => bitEquiv (π0 (polynomialHash (seedEquiv seed) (ptMap i))) := by
  intro ptMap π0 seedEquiv
  funext i
  set coeffs := seedCoeffs k w (List.ofFn seed)
  have hlt_map : i.val < (polyHashBits (fieldTable w) m w coeffs).length := by
    rw [length_polyHashBits]; exact i.isLt
  rw [BitString.ofList, List.getD_eq_getElem _ _ hlt_map]
  simp only [polyHashBits, List.getElem_map, List.getElem_range]
  have hclen : coeffs.length = k := by simp [coeffs, seedCoeffs]
  have hbit0 : (hornerPolyBits (fieldTable w) w coeffs i.val.bits).getD 0 false =
      BinaryField.equivBits hw0
        (fieldOfBits (BinaryField.basis hw0) (hornerPolyBits (fieldTable w) w coeffs i.val.bits))
        ⟨0, Nat.pos_of_ne_zero hw0⟩ :=
    (equivBits_fieldOfBits hw0 _ ⟨0, Nat.pos_of_ne_zero hw0⟩).symm
  rw [hbit0, fieldOfBits_hornerPolyBits hw0, fieldOfBits_natBits hw0 (i.isLt.trans hm_lt_2w)]
  simp only [π0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, BinaryField.equivBits_apply, polynomialHash]
  have hsum_eq :
      ∑ j : Fin coeffs.length,
        fieldOfBits (BinaryField.basis hw0) coeffs[j.val] * (ptMap i) ^ j.val =
      ∑ j : Fin k, seedEquiv seed j * (ptMap i) ^ j.val := by
    refine Finset.sum_bij (fun (j : Fin coeffs.length) _ => Fin.cast hclen j)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨Fin.cast hclen.symm j, Finset.mem_univ _, by simp⟩) fun j _ => ?_
    simp only [Fin.val_cast]
    congr 1
    have hget : coeffs[j.val] = ((List.ofFn seed).drop (j.val * w)).take w := by
      simp [coeffs, seedCoeffs]
    rw [hget, fieldOfBits_basis]
    simp only [seedEquiv, BitString.pointEquiv_symm_apply]
    apply congrArg (BinaryField.equivBits hw0).symm
    funext l
    rw [BitString.block_apply, List.getD_take_drop _ (j.val * w) l.isLt false,
      List.getD_ofFn_of_lt seed (by
        have hj : j.val < k := hclen ▸ j.isLt
        have hl := l.isLt
        have : j.val * w + w ≤ k * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hj
        omega) false]
    congr 1; ext; simp only [finProdFinEquiv_apply_val, Fin.val_cast]; ring
  exact congrArg (fun a => bitEquiv ((BinaryField.basis hw0).repr a ⟨0, Nat.pos_of_ne_zero hw0⟩))
    hsum_eq

/-- **Braverman `1 / 12`-fooling bound for `polyHashBits`**: over uniform `(k * w)`-bit seeds
with `k = ac0Independence d Δ m` and `w = ac0FieldWidth m`, `polyHashBits` `1 / 12`-fools every
`m`-input `AC⁰` circuit of size at most `(m + 1) ^ d`, fan-in at most `(m + 1) ^ d`, and depth
at most `Δ` [Braverman2010]. -/
theorem polyHashBits_fools {d Δ m : ℕ} (c : Circuit Unbounded.signature m 1)
    (hc : c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ ∧ c.FanInAtMost ((m + 1) ^ d)) :
    let k := ac0Independence d Δ m
    let w := ac0FieldWidth m
    |(#{z : BitString (k * w) |
        c.eval Unbounded.interpretation
          (BitString.ofList m
            (polyHashBits (fieldTable w) m w (seedCoeffs k w (List.ofFn z)))) 0 = true} : ℝ) /
        (2 : ℝ) ^ (k * w) -
      (c.satCount Unbounded.interpretation : ℝ) / (2 : ℝ) ^ m| ≤ 1 / 12 := by
  intro k w
  set q := ac0ParamQ d m
  have hq4 : 4 ≤ q := le_max_right _ _
  have hq1 : 1 ≤ q := by omega
  have hw2 : 2 ≤ w := le_max_right _ _
  have hw0 : w ≠ 0 := by omega
  have hm_lt_2w : m < 2 ^ w :=
    (Nat.lt_succ_self m).trans_le ((Nat.le_pow_clog Nat.one_lt_two _).trans
      (Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _)))
  have hmd_lt_2q : (m + 1) ^ d < 2 ^ q := by
    have h1 : (m + 1) ^ d ≤ 2 ^ (d * (Nat.log 2 (m + 1) + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two (m + 1)).le d
    exact h1.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)))
  let ptMap : Fin m → BinaryField w := fun i =>
    (BinaryField.equivFin hw0).symm ⟨i.val, i.isLt.trans hm_lt_2w⟩
  let π0 : BinaryField w →+ ZMod 2 :=
    { toFun := fun a => (BinaryField.basis hw0).repr a ⟨0, Nat.pos_of_ne_zero hw0⟩
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hπ0_surj : Function.Surjective π0 := fun z =>
    ⟨z • BinaryField.basis hw0 ⟨0, Nat.pos_of_ne_zero hw0⟩, by simp [π0]⟩
  let seedEquiv : BitString (k * w) ≃ (Fin k → BinaryField w) :=
    (BitString.pointEquiv (BinaryField.equivBits hw0).toEquiv).symm
  let hBits : BitString (k * w) → BitString m := fun seed i =>
    bitEquiv (π0 (polynomialHash (seedEquiv seed) (ptMap i)))
  have hHash : IsKWiseIndependentHash k hBits :=
    ((((isKWiseIndependentHash_polynomialHash (F := BinaryField w) k).comp
      (fun i j hij => Fin.ext (by simpa only [Fin.mk.injEq] using
        (BinaryField.equivFin hw0).symm.injective hij))).comp_surjective_addMonoidHom
      π0 hπ0_surj).map_equiv bitEquiv.toEquiv).comp_seedEquiv seedEquiv
  have hFool := fools_of_independence_le hq1 c
    (hc.2.2.mono (Nat.le_sub_one_of_lt hmd_lt_2q)) (hc.1.trans hmd_lt_2q.le) hc.2.1 le_rfl
    hHash.isKWiseIndependent_map
  have hsum_bitVal : ∀ {β : Type} [Fintype β] (f : β → Bool),
      ∑ x : β, bitVal ℝ (f x) = (#{x : β | f x = true} : ℝ) := fun f => by
    calc ∑ x, bitVal ℝ (f x) = ∑ x, if f x = true then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun x _ => by cases f x <;> simp [bitVal]
      _ = (#{x | f x = true} : ℝ) := by rw [Finset.sum_boole]
  have hExp1 : ∑ x, (((PMF.uniformOfFintype (BitString (k * w))).map hBits) x).toReal *
      bitVal ℝ (c.eval Unbounded.interpretation x 0) =
      (#{z : BitString (k * w) | c.eval Unbounded.interpretation (hBits z) 0 = true} : ℝ) /
        (2 : ℝ) ^ (k * w) := by
    rw [Cslib.Probability.PMF.sum_uniformOfFintype_map_mul, Fintype.expect_eq_sum_div_card,
      BitString.card, Nat.cast_pow, Nat.cast_ofNat, hsum_bitVal]
  have hExp2 : (Finset.expect Finset.univ fun x : BitString m =>
        bitVal ℝ (c.eval Unbounded.interpretation x 0)) =
      (c.satCount Unbounded.interpretation : ℝ) / (2 : ℝ) ^ m := by
    rw [Fintype.expect_eq_sum_div_card, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
      Circuit.satCount, hsum_bitVal]
  have h112 : (1 : ℝ) / (2 : ℝ) ^ q ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast le_trans (by decide : 12 ≤ 2 ^ 4) (Nat.pow_le_pow_right Nat.two_pos hq4))
  rw [Fools, hExp1, hExp2] at hFool
  have hcard_eq :
      #{z : BitString (k * w) |
          c.eval Unbounded.interpretation
            (BitString.ofList m
              (polyHashBits (fieldTable w) m w (seedCoeffs k w (List.ofFn z)))) 0 = true} =
      #{z : BitString (k * w) | c.eval Unbounded.interpretation (hBits z) 0 = true} :=
    congrArg Finset.card (Finset.filter_congr fun z _ => by
      rw [ofList_polyHashBits_eq_polynomialHash hw0 hm_lt_2w z])
  rw [hcard_eq]
  exact hFool.trans h112

end Cslib.Circuits.Boolean.Braverman
