/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time.WordRAM
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import Mathlib.Tactic.NormNum

/-!
# Linear-space Word-RAM bases for the Hopcroft–Paul–Valiant simulation

Defines word-width-checked basis operations (`interpChecked`) and the `LinearSpaceBasis` predicate
asserting that every checked operation of a `Cslib.WordRAM.Basis` is computable on a multi-tape
Turing machine within workspace linear in the word width `w` and the encoded argument list, and
certifies all four canonical Word-RAM bases (`standard`, `exact`, `arithmetic`, `additive`).

## Main definitions

* `Cslib.WordRAM.HPV.interpChecked`: word-width-checked basis operation evaluation.
* `Cslib.WordRAM.HPV.LinearSpaceBasis`: bases whose checked single-instruction operations run in
  linear `Turing.MultiTapeTM.ComputableInSpace` workspace.

## Main results

* `Cslib.WordRAM.HPV.LinearSpaceBasis.of_hom`: pullback along basis homomorphisms.
* `Cslib.WordRAM.HPV.linearSpaceBasis_standard`, `Cslib.WordRAM.HPV.linearSpaceBasis_exact`,
  `Cslib.WordRAM.HPV.linearSpaceBasis_arithmetic`, `Cslib.WordRAM.HPV.linearSpaceBasis_additive`:
  all four canonical word-RAM bases satisfy `LinearSpaceBasis`.
-/

@[expose] public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Word-width-checked basis operation: returns `some v` iff `B.interp w f args = some v` and
`v < 2 ^ w` (`none` on undefined operation or word overflow). -/
def interpChecked (B : Basis) (w : ℕ) (f : B.Op) (args : List ℕ) : Option ℕ :=
  match B.interp w f (fun i => args.getD i.val 0) with
  | some v => if v < 2 ^ w then some v else none
  | none => none

/-- A word-RAM basis whose checked single-instruction operations are each computable on a
multi-tape Turing machine within workspace `O(w + |encList encNat args|)`. -/
def LinearSpaceBasis (B : Basis) : Prop :=
  ∀ f : B.Op,
    ComputableInSpace (fun q : ℕ × List ℕ => interpChecked B q.1 f q.2)
      (encProd encNat (encList encNat)) (encOption encNat)
      (fun q => q.1 + (encList encNat q.2).length)

/-- `LinearSpaceBasis` pulls back along any basis homomorphism `φ : B.Hom B'`. -/
theorem LinearSpaceBasis.of_hom {B B' : Basis} (φ : B.Hom B') (hB' : LinearSpaceBasis B') :
    LinearSpaceBasis B := by
  intro f
  refine (hB' (φ.map f)).of_enc_eq fun q => congrArg (encOption encNat) ?_
  unfold interpChecked
  have h := φ.interp_map q.1 f (fun i => q.2.getD i.val 0)
  simp only [Fin.val_cast] at h
  rw [h]

private def bitOpStep (op : Bool → Bool → Bool) (s : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let a := s.1.1; let b := s.1.2; let pw := s.2.1; let acc := s.2.2
  ((a / 2, b / 2), (2 * pw, if op (decide (a % 2 = 1)) (decide (b % 2 = 1)) then acc + pw else acc))

private theorem bitOpStep_iterate (op : Bool → Bool → Bool) (x y : ℕ) :
    ∀ k, (bitOpStep op)^[k] ((x, y), (1, 0)) =
      ((x / 2 ^ k, y / 2 ^ k), (2 ^ k, ((bitOpStep op)^[k] ((x, y), (1, 0))).2.2)) ∧
      ((bitOpStep op)^[k] ((x, y), (1, 0))).2.2 < 2 ^ k ∧
      ∀ i, (((bitOpStep op)^[k] ((x, y), (1, 0))).2.2).testBit i =
        (decide (i < k) && op (x.testBit i) (y.testBit i)) := by
  intro k; induction k with
  | zero =>
    refine ⟨by simp, by norm_num, fun i => by simp⟩
  | succ k ih =>
    obtain ⟨heq, hlt, htb⟩ := ih
    set acc := ((bitOpStep op)^[k] ((x, y), (1, 0))).2.2
    have hstep : (bitOpStep op)^[k + 1] ((x, y), (1, 0)) =
        ((x / 2 ^ (k + 1), y / 2 ^ (k + 1)),
          (2 ^ (k + 1),
            if op (decide ((x / 2 ^ k) % 2 = 1)) (decide ((y / 2 ^ k) % 2 = 1))
            then acc + 2 ^ k else acc)) := by
      rw [Function.iterate_succ_apply', heq]
      simp only [bitOpStep, Nat.div_div_eq_div_mul, ← pow_succ, pow_succ']
    have hx : decide ((x / 2 ^ k) % 2 = 1) = x.testBit k := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    have hy : decide ((y / 2 ^ k) % 2 = 1) = y.testBit k := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep]
    · rw [hstep]; dsimp only; split_ifs <;> rw [pow_succ'] <;> omega
    · intro i; rw [hstep]; dsimp only; rw [hx, hy]
      rcases lt_trichotomy i k with hik | rfl | hki
      · have hhi : (2 ^ k).testBit i = false := by
          rw [Nat.testBit_two_pow]; exact decide_eq_false (Nat.ne_of_gt hik)
        split_ifs with hop
        · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hik, htb i]
          simp [hik, Nat.lt_succ_of_lt hik]
        · rw [htb i]; simp [hik, Nat.lt_succ_of_lt hik]
      · split_ifs with hop
        · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow hlt]; simp [hop]
        · rw [Nat.testBit_lt_two_pow hlt]; simp [hop]
      · split_ifs with hop
        · have hlt2 : 2 ^ k + acc < 2 ^ (k + 1) := by rw [pow_succ']; omega
          rw [Nat.add_comm, Nat.testBit_lt_two_pow (hlt2.trans_le
            (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
          simp [show ¬ i < k + 1 by omega]
        · rw [Nat.testBit_lt_two_pow (hlt.trans_le
            (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
          simp [show ¬ i < k + 1 by omega]

private def bitOpEval (op : Bool → Bool → Bool) (x y : ℕ) : ℕ :=
  ((bitOpStep op)^[x.size + y.size] ((x, y), (1, 0))).2.2

private theorem bitOpEval_eq (op : Bool → Bool → Bool) (h00 : op false false = false)
    (x y : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ i, (f x y).testBit i = op (x.testBit i) (y.testBit i)) :
    bitOpEval op x y = f x y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [bitOpEval, (bitOpStep_iterate op x y (x.size + y.size)).2.2 i, hf i]
  by_cases hi : i < x.size + y.size
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    have hx : x.testBit i = false := Nat.testBit_lt_two_pow
      ((Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    have hy : y.testBit i = false := Nat.testBit_lt_two_pow
      ((Nat.lt_size_self y).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    rw [hx, hy, h00]

private theorem bitOpStep_inSpace (op : Bool → Bool → Bool) :
    ComputableInSpace (bitOpStep op)
      (encProd (encProd encNat encNat) (encProd encNat encNat))
      (encProd (encProd encNat encNat) (encProd encNat encNat))
      (fun s => (encProd (encProd encNat encNat) (encProd encNat encNat) s).length) := by
  have hid : ComputableInSpace (fun s : (ℕ × ℕ) × (ℕ × ℕ) => s)
      (encProd (encProd encNat encNat) (encProd encNat encNat))
      (encProd (encProd encNat encNat) (encProd encNat encNat))
      (fun s => (encProd (encProd encNat encNat) (encProd encNat encNat) s).length) :=
    budget_id (.refl _)
  have ha := fst' (fst' hid)
  have hb := snd' (fst' hid)
  have hpw := fst' (snd' hid)
  have hacc := snd' (snd' hid)
  have hba := budget_natEq (budget_natMod ha (budget_const 2)) (budget_const 1)
  have hbb := budget_natEq (budget_natMod hb (budget_const 2)) (budget_const 1)
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => op p.1 p.2)
    (budget_prod hba hbb)
  exact budget_prod
    (budget_prod (budget_natDiv ha (budget_const 2)) (budget_natDiv hb (budget_const 2)))
    (budget_prod (budget_natMul (budget_const 2) hpw)
      (budget_ite hcond (budget_natAdd hacc hpw) hacc))

private theorem bitOpEval_inSpace (op : Bool → Bool → Bool) :
    ComputableInSpace (fun p : ℕ × ℕ => bitOpEval op p.1 p.2)
      (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) := by
  let encS := encProd (encProd encNat encNat) (encProd encNat encNat)
  have hid : ComputableInSpace (fun p : ℕ × ℕ => p) (encProd encNat encNat)
      (encProd encNat encNat) (fun p => (encProd encNat encNat p).length) := budget_id (.refl _)
  have hx := fst' hid
  have hy := snd' hid
  have hn := budget_natAdd (budget_comp_linear natSize hx) (budget_comp_linear natSize hy)
  have hinit := budget_prod (budget_prod hx hy)
    (budget_prod (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
  have hst : ∀ p : ℕ × ℕ, ∀ k ≤ p.1.size + p.2.size,
      (encS ((bitOpStep op)^[k] ((p.1, p.2), (1, 0)))).length ≤
        8 * (encProd encNat encNat p).length + 32 := by
    intro p k hk
    obtain ⟨heq, hlt, _⟩ := bitOpStep_iterate op p.1 p.2 k
    rw [heq]
    set acc := ((bitOpStep op)^[k] ((p.1, p.2), (1, 0))).2.2
    have hd1 : (p.1 / 2 ^ k).size ≤ p.1.size := Nat.size_le_size (Nat.div_le_self _ _)
    have hd2 : (p.2 / 2 ^ k).size ≤ p.2.size := Nat.size_le_size (Nat.div_le_self _ _)
    have hpw : (2 ^ k).size ≤ k + 1 := Nat.size_le.mpr (by rw [pow_succ']; omega)
    have hacc : acc.size ≤ k := Nat.size_le.mpr hlt
    dsimp only [encS]
    simp only [length_encProd, length_encNat_eq_size] at *
    omega
  exact snd' (snd' (budget_iterate hn hinit (bitOpStep_inSpace op) hst
    (.of_le_linear 8 32 fun _ => le_rfl)))

private theorem encBasisArg_dominates :
    (fun q : ℕ × List ℕ => (encProd encNat (encList encNat) q).length) ≼
      fun q => q.1 + (encList encNat q.2).length :=
  .of_le_linear 2 4 fun q => by
    rw [length_encProd, length_encNat_eq_size]
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := q.1)); omega

private theorem checkFits_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {w v : α → ℕ} (hw : ComputableInSpace w encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace (fun x => if v x < 2 ^ w x then some (v x) else none)
      encIn (encOption encNat) Bs := by
  refine (budget_ite (budget_natLe (budget_comp_linear natSize hv) hw)
    (budget_optionSome hv) (budget_const none)).of_enc_eq fun x => ?_
  by_cases h : v x < 2 ^ w x
  · have hs : (v x).size ≤ w x := Nat.size_le.mpr h
    simp [h, hs]
  · have hs : ¬ (v x).size ≤ w x := fun hc => h (Nat.size_le.mp hc)
    simp [h, hs]

private theorem binOpChecked_inSpace (op : BinOp) :
    ComputableInSpace
      (fun q : ℕ × List ℕ =>
        let v := op.eval (q.2.getD 0 0) (q.2.getD 1 0)
        if v < 2 ^ q.1 then some v else none)
      (encProd encNat (encList encNat)) (encOption encNat)
      (fun q => q.1 + (encList encNat q.2).length) := by
  let Bs : ℕ × List ℕ → ℕ := fun q => q.1 + (encList encNat q.2).length
  have hid := budget_id encBasisArg_dominates
  have hw := fst' hid
  have hl := snd' hid
  have hx := budget_getD hl (budget_const 0)
  have hy := budget_getD hl (budget_const 1)
  cases op with
  | add => exact checkFits_inSpace hw (budget_natAdd hx hy)
  | sub => exact checkFits_inSpace hw (budget_natSub hx hy)
  | mul => exact checkFits_inSpace hw (budget_natMul hx hy)
  | div => exact checkFits_inSpace hw (budget_natDiv hx hy)
  | mod => exact checkFits_inSpace hw (budget_natMod hx hy)
  | and =>
    refine (checkFits_inSpace hw (budget_comp_linear (bitOpEval_inSpace and)
      (budget_prod hx hy))).of_enc_eq fun q => by
      simp [BinOp.eval, bitOpEval_eq and rfl _ _ (· &&& ·) (Nat.testBit_and _ _)]
  | or =>
    refine (checkFits_inSpace hw (budget_comp_linear (bitOpEval_inSpace or)
      (budget_prod hx hy))).of_enc_eq fun q => by
      simp [BinOp.eval, bitOpEval_eq or rfl _ _ (· ||| ·) (Nat.testBit_or _ _)]
  | xor =>
    refine (checkFits_inSpace hw (budget_comp_linear (bitOpEval_inSpace xor)
      (budget_prod hx hy))).of_enc_eq fun q => by
      simp [BinOp.eval, bitOpEval_eq xor rfl _ _ (· ^^^ ·) (Nat.testBit_xor _ _)]
  | shiftLeft =>
    have hyCap := budget_ite (budget_natLt hy hw) hy (budget_const 0)
    have hpow : ComputableInSpace
        (fun q => 2 ^ (if decide (q.2.getD 1 0 < q.1) then q.2.getD 1 0 else 0))
        (encProd encNat (encList encNat)) encNat Bs :=
      budget_twoPow hyCap (.of_le fun q => by
        dsimp only [Bs]; split_ifs with h <;> simp only [decide_eq_true_eq] at * <;> omega)
    have hprod := budget_natMul hx hpow
    have hbody := budget_ite (budget_natIsZero hx)
      (budget_optionSome (budget_const 0))
      (budget_ite (budget_natLt hy hw) (checkFits_inSpace hw hprod) (budget_const none))
    refine hbody.of_enc_eq fun q => congrArg (encOption encNat) ?_
    have hsl : BinOp.shiftLeft.eval (q.2.getD 0 0) (q.2.getD 1 0) =
        q.2.getD 0 0 * 2 ^ q.2.getD 1 0 := Nat.shiftLeft_eq _ _
    by_cases hx0 : q.2.getD 0 0 = 0
    · have h0 : BinOp.shiftLeft.eval (q.2.getD 0 0) (q.2.getD 1 0) = 0 := by
        rw [hsl, hx0, Nat.zero_mul]
      split_ifs <;> simp_all
    · by_cases hyw : q.2.getD 1 0 < q.1
      · split_ifs <;> simp_all
      · have hge : 2 ^ q.1 ≤ q.2.getD 0 0 * 2 ^ q.2.getD 1 0 :=
          (Nat.pow_le_pow_right Nat.two_pos (by omega)).trans
            (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx0))
        split_ifs <;> simp_all
  | shiftRight =>
    have hxs := budget_comp_linear natSize hx
    have hyCap := budget_ite (budget_natLt hy hxs) hy (budget_const 0)
    have hxs_le : (fun q : ℕ × List ℕ =>
        if decide (q.2.getD 1 0 < (q.2.getD 0 0).size) then q.2.getD 1 0 else 0) ≼ Bs := by
      refine .of_le fun q => ?_
      dsimp only [Bs]
      split_ifs with h
      · simp only [decide_eq_true_eq] at h
        have hlen : (q.2.getD 0 0).size ≤ (encList encNat q.2).length := by
          cases q.2 with
          | nil => simp
          | cons a rest =>
            simp only [List.getD_cons_zero, length_encList, List.map_cons, List.sum_cons,
              length_encNat_eq_size]; omega
        omega
      · omega
    have hpow := budget_twoPow hyCap hxs_le
    have hval := budget_ite (budget_natLt hy hxs) (budget_natDiv hx hpow) (budget_const 0)
    refine (checkFits_inSpace hw hval).of_enc_eq fun q => congrArg (encOption encNat) ?_
    have heq : (if decide (q.2.getD 1 0 < (q.2.getD 0 0).size) = true then
        q.2.getD 0 0 / 2 ^ (if decide (q.2.getD 1 0 < (q.2.getD 0 0).size) = true
          then q.2.getD 1 0 else 0)
        else 0) = q.2.getD 0 0 >>> q.2.getD 1 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      by_cases h : q.2.getD 1 0 < (q.2.getD 0 0).size
      · rw [decide_eq_true h]; simp
      · rw [decide_eq_false h]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Nat.div_eq_of_lt ((Nat.lt_size_self (q.2.getD 0 0)).trans_le
          (Nat.pow_le_pow_right Nat.two_pos (by omega)))).symm
    have hf : ∀ a b : ℕ, a = b →
        (if b < 2 ^ q.1 then some b else none) = (if a < 2 ^ q.1 then some a else none) := by
      rintro _ _ rfl; rfl
    exact hf _ _ heq

/-- The standard word-RAM basis satisfies `LinearSpaceBasis`. -/
theorem linearSpaceBasis_standard : LinearSpaceBasis .standard := by
  intro f; cases f with
  | bin op =>
    exact (binOpChecked_inSpace op).of_enc_eq fun q => rfl
  | width =>
    refine (budget_optionSome (fst' (budget_id encBasisArg_dominates))).of_enc_eq fun q => by
      simp [interpChecked, StandardOp.eval, Nat.lt_two_pow_self]

/-- The exact word-RAM basis satisfies `LinearSpaceBasis`. -/
theorem linearSpaceBasis_exact : LinearSpaceBasis .exact := by
  intro f
  have hid := budget_id encBasisArg_dominates
  have hx := budget_getD (snd' hid) (budget_const 0)
  have hy := budget_getD (snd' hid) (budget_const 1)
  cases f with
  | width =>
    refine (budget_optionSome (fst' hid)).of_enc_eq fun q => by
      simp [interpChecked, StandardOp.evalExact, Nat.lt_two_pow_self]
  | bin op =>
    cases op with
    | sub =>
      exact (budget_ite (budget_natLe hy hx) (binOpChecked_inSpace .sub)
        (budget_const (encB := encOption encNat) none)).of_enc_eq
        fun q => congrArg (encOption encNat) (by
          dsimp only [interpChecked, StandardOp.evalExact, BinOp.evalExact, BinOp.eval,
            Fin.val_zero, Fin.val_one]
          by_cases h : q.2.getD 1 0 ≤ q.2.getD 0 0
          · rw [ite_eq_left h, decide_eq_true h]; rfl
          · rw [ite_eq_right h, decide_eq_false h]; rfl)
    | div =>
      exact (budget_ite (budget_natIsZero hy) (budget_const (encB := encOption encNat) none)
        (binOpChecked_inSpace .div)).of_enc_eq
        fun q => congrArg (encOption encNat) (by
          dsimp only [interpChecked, StandardOp.evalExact, BinOp.evalExact, BinOp.eval,
            Fin.val_zero, Fin.val_one]
          by_cases h : q.2.getD 1 0 = 0
          · rw [ite_eq_left h, decide_eq_true h]; rfl
          · rw [ite_eq_right h, decide_eq_false h]; rfl)
    | mod =>
      exact (budget_ite (budget_natIsZero hy) (budget_const (encB := encOption encNat) none)
        (binOpChecked_inSpace .mod)).of_enc_eq
        fun q => congrArg (encOption encNat) (by
          dsimp only [interpChecked, StandardOp.evalExact, BinOp.evalExact, BinOp.eval,
            Fin.val_zero, Fin.val_one]
          by_cases h : q.2.getD 1 0 = 0
          · rw [ite_eq_left h, decide_eq_true h]; rfl
          · rw [ite_eq_right h, decide_eq_false h]; rfl)
    | add => exact (binOpChecked_inSpace .add).of_enc_eq fun _ => rfl
    | mul => exact (binOpChecked_inSpace .mul).of_enc_eq fun _ => rfl
    | and => exact (binOpChecked_inSpace .and).of_enc_eq fun _ => rfl
    | or => exact (binOpChecked_inSpace .or).of_enc_eq fun _ => rfl
    | xor => exact (binOpChecked_inSpace .xor).of_enc_eq fun _ => rfl
    | shiftLeft => exact (binOpChecked_inSpace .shiftLeft).of_enc_eq fun _ => rfl
    | shiftRight => exact (binOpChecked_inSpace .shiftRight).of_enc_eq fun _ => rfl

/-- The arithmetic word-RAM basis satisfies `LinearSpaceBasis`. -/
theorem linearSpaceBasis_arithmetic : LinearSpaceBasis .arithmetic :=
  linearSpaceBasis_standard.of_hom Basis.arithmeticHomStandard

/-- The additive word-RAM basis satisfies `LinearSpaceBasis`. -/
theorem linearSpaceBasis_additive : LinearSpaceBasis .additive :=
  linearSpaceBasis_standard.of_hom Basis.additiveHomStandard

end Cslib.WordRAM.HPV
