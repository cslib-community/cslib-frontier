/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.DelegatedLine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Deciding the GKR line equation in work space linear in `log S`

`DelegatedLine.lean` places the line equation of a layer in `PSPACE` and delegates it. The
delegation of [Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015], §4.2, needs more: by
Claim 4.6 the wiring extension is computed in space `O(log S)`, so that the delegated computation
has a prover of time polynomial in the circuit size `S`. This module proves the space bound for the
evaluator `evalWiringByEnumeration` and for the line equation `LineEquation.Correct`.

The read-only input tape is not charged. An equation holds three points with one residue per
coordinate, so its length is of order `width * log p`, more than the budget. The machine never
copies a point: it enumerates the triples of labels with a binary counter, stores one address,
and for each label reads the coordinates of its point bit by bit, keeping a position in the label
and four residues. The claim and the two line values are reduced the same way.

The hypotheses give the depth and the widths in binary, in space linear in the binary index and
layer. The Boolean wiring may be given on the unary index in logarithmic space, as in
`LayeredCircuit.IsLogSpaceUniform`; `computableInSpace_wiring_of_unaryIndex` moves it to the
binary index. This module does not build the interactive proof for bounded-space computations
that consumes the bound.

## Main results

* `Cslib.Interactive.GKR.computableInSpace_evalWiringByEnumeration`: the enumerated wiring sum in
  work space linear in the binary lengths of the index, the layer and the modulus, the two label
  widths, and the logarithm of the length of the query.
* `Cslib.Interactive.GKR.exists_lineEquation_decider_inSpace`: a decider for
  `LineEquation.Correct` within the same budget.
* `Cslib.Interactive.GKR.exists_lineEquation_workSpace_le_log`: that budget is
  `O(log₂ (S n) + 1)` on equations padded to a size bound `S`.
* `Cslib.Interactive.GKR.exists_lineEquation_decider_logSpace_of_unaryWiring`: the two combined,
  from a logspace wiring decider on the unary index.
* `Cslib.Interactive.GKR.evalIndicatorMod_cons_cons`,
  `Cslib.Interactive.GKR.evalIndicatorMod_nil_right`: the indicator of a label, one coordinate at
  a time.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015], §4.2, Claim 4.6.
-/

public section

namespace Cslib.Interactive.GKR

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.BitString

/-! ### The indicator of a label, one coordinate at a time -/

/-- The indicator of the empty label is one. -/
theorem evalIndicatorMod_nil_left (p : ℕ) (z : List ℕ) : evalIndicatorMod p [] z = 1 % p := by
  simp [evalIndicatorMod]

/-- The indicator of a label splits off the factor of its first bit at the first coordinate. -/
theorem evalIndicatorMod_cons_cons (p : ℕ) (b : Bool) (a : List Bool) (r : ℕ) (z : List ℕ) :
    evalIndicatorMod p (b :: a) (r :: z) = litFactorNat p b r * evalIndicatorMod p a z % p := by
  simp only [evalIndicatorMod, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.map_map, List.prod_cons, List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
  rw [Nat.mul_mod_mod]

/-- Without coordinates the indicator is one on the label of zeros and zero elsewhere. -/
theorem evalIndicatorMod_nil_right {p : ℕ} (hp : 0 < p) (a : List Bool) :
    evalIndicatorMod p a [] = if a.all (fun b => !b) then 1 % p else 0 := by
  induction a with
  | nil => simp [evalIndicatorMod]
  | cons b a ih =>
    have h : evalIndicatorMod p (b :: a) [] = litFactorNat p b 0 * evalIndicatorMod p a [] % p := by
      simp only [evalIndicatorMod, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map, List.prod_cons, List.getD_cons_zero, Function.comp_def,
        List.getD_cons_succ, List.getD_nil]
      rw [Nat.mul_mod_mod]
    rw [h, ih]
    cases b
    · have h1 : litFactorNat p false 0 = 1 % p := by
        simp [litFactorNat, subModNat, hp.ne']
      rw [h1, List.all_cons, Bool.not_false, Bool.true_and]
      split_ifs
      · rw [← Nat.mul_mod, one_mul]
      · rw [mul_zero, Nat.zero_mod]
    · have h1 : litFactorNat p true 0 = 0 := by simp [litFactorNat]
      rw [h1, zero_mul, Nat.zero_mod]
      simp

/-- The factor of a coordinate depends only on its residue. -/
theorem litFactorNat_mod (p : ℕ) (b : Bool) (r : ℕ) :
    litFactorNat p b (r % p) = litFactorNat p b r := by
  cases b <;> simp [litFactorNat, subModNat]

/-- The registers of the streamed indicator of a label at a framed list of coordinates. -/
private structure IndState where
  /-- Whether the next bit is a digit of the current coordinate, after its marker. -/
  tag : Bool
  /-- The number of coordinates used so far, at most the width of the label. -/
  idx : ℕ
  /-- The residue of the place value of the next digit. -/
  pow : ℕ
  /-- The residue of the digits of the current coordinate read so far. -/
  cur : ℕ
  /-- The residue of the product of the factors of the coordinates used so far. -/
  acc : ℕ

private enc_structure encIndState : IndState where
  tag : encBool, idx : encNat, pow : encNat, cur : encNat, acc : encNat

/-- One bit of the framed list of coordinates: a digit of the current coordinate updates its
residue, a marker announces a digit, and the end of a coordinate multiplies its factor into the
product while the label has a bit for it. -/
private def indStep (p : ℕ) (label : List Bool) (s : IndState) (b : Bool) : IndState :=
  if s.tag then ⟨false, s.idx, 2 * s.pow % p, (s.cur + if b then s.pow else 0) % p, s.acc⟩
  else if b then ⟨true, s.idx, s.pow, s.cur, s.acc⟩
  else if s.idx < label.length then
    ⟨false, s.idx + 1, 1 % p, 0, s.acc * litFactorNat p (label.getD s.idx false) s.cur % p⟩
  else ⟨false, s.idx, 1 % p, 0, s.acc⟩

/-- The indicator after the last coordinate: the bits of the label without a coordinate must all
be zero. -/
private def indFinish (label : List Bool) (s : IndState) : ℕ :=
  if (label.drop s.idx).all (fun b => !b) then s.acc else 0

/-- The registers stay small: the index within the label and the residues below the modulus. -/
private def IndState.Small (p : ℕ) (label : List Bool) (s : IndState) : Prop :=
  s.idx ≤ label.length ∧ s.pow < p ∧ s.cur < p ∧ s.acc < p

private theorem small_foldl_indStep {p : ℕ} (hp : 0 < p) (label l : List Bool) {s : IndState}
    (hs : s.Small p label) : (l.foldl (indStep p label) s).Small p label := by
  induction l generalizing s with
  | nil => exact hs
  | cons b l ih =>
    apply ih
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs
    unfold indStep
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first | exact Nat.mod_lt _ hp | assumption

/-- Small registers have an encoding linear in the label and the modulus. -/
private theorem length_encIndState_le {p : ℕ} {label : List Bool} {s : IndState}
    (hs : s.Small p label) :
    (encIndState s).length ≤ 2 * label.length + 5 * (encNat p).length + 6 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs
  have hi := (length_encNat_mono h₁).trans (length_encNat_le_self _)
  have hpw := length_encNat_mono h₂.le
  have hcu := length_encNat_mono h₃.le
  have hac := length_encNat_mono h₄.le
  have ht : (encBool s.tag).length ≤ 1 := by cases s.tag <;> simp
  enc_len [encIndState_apply, encIndStateFields]

/-- A framed coordinate leaves the residues of its digits at the end of its frame. -/
private theorem foldl_indStep_delimit (p : ℕ) (label w : List Bool) (i u v acc : ℕ) :
    (delimit w).foldl (indStep p label) ⟨false, i, u, v, acc⟩ =
      indStep p label ⟨false, i, (w.foldl (modBitStep p) (u, v)).1,
        (w.foldl (modBitStep p) (u, v)).2, acc⟩ false := by
  induction w generalizing u v with
  | nil => rfl
  | cons b w ih =>
    have h : indStep p label (indStep p label ⟨false, i, u, v, acc⟩ true) b =
        ⟨false, i, (modBitStep p (u, v) b).1, (modBitStep p (u, v) b).2, acc⟩ := by
      simp only [indStep, modBitStep, Bool.false_eq_true, ↓reduceIte]
    rw [delimit_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, h]
    exact ih _ _

/-- From the start of a coordinate, the streamed registers end with the product so far times the
indicator of the rest of the label at the remaining coordinates. -/
private theorem indFinish_foldl {p : ℕ} (hp : 0 < p) (label : List Bool) (z : List ℕ) (i acc : ℕ)
    (hacc : acc < p) :
    indFinish label ((encNatList z).foldl (indStep p label) ⟨false, i, 1 % p, 0, acc⟩) =
      acc * evalIndicatorMod p (label.drop i) z % p := by
  induction z generalizing i acc with
  | nil =>
    have h0 : indFinish label ((encNatList []).foldl (indStep p label) ⟨false, i, 1 % p, 0, acc⟩) =
        if ((label.drop i).all fun b => !b) then acc else 0 := rfl
    rw [h0, evalIndicatorMod_nil_right hp]
    split_ifs
    · rw [Nat.mul_mod_mod, mul_one, Nat.mod_eq_of_lt hacc]
    · rw [mul_zero, Nat.zero_mod]
  | cons r z ih =>
    rw [encList_cons, List.foldl_append, foldl_indStep_delimit]
    have hr : ((encNat r).foldl (modBitStep p) (1 % p, 0)).2 = r % p :=
      foldl_modBitStep_bits hp r
    rw [hr]
    by_cases hi : i < label.length
    · simp only [indStep, Bool.false_eq_true, ↓reduceIte, hi]
      rw [ih _ _ (Nat.mod_lt _ hp), List.drop_eq_getElem_cons hi, evalIndicatorMod_cons_cons,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        litFactorNat_mod, Nat.mod_mul_mod, Nat.mul_mod_mod, mul_assoc]
    · simp only [indStep, Bool.false_eq_true, ↓reduceIte, hi]
      rw [ih _ _ hacc, List.drop_eq_nil_of_le (not_lt.mp hi), evalIndicatorMod_nil_left,
        evalIndicatorMod_nil_left]

/-- The streamed registers end with the indicator of the label at the coordinates. -/
private theorem indFinish_foldl_init {p : ℕ} (hp : 0 < p) (label : List Bool) (z : List ℕ) :
    indFinish label ((encNatList z).foldl (indStep p label) ⟨false, 0, 1 % p, 0, 1 % p⟩) =
      evalIndicatorMod p label z := by
  rw [indFinish_foldl hp label z 0 (1 % p) (Nat.mod_lt _ hp), List.drop_zero, Nat.mod_mul_mod,
    one_mul]
  exact Nat.mod_eq_of_lt (evalIndicatorMod_lt hp _ _)

/-- **The indicator of a stored label at coordinates that are read, not stored.** The modulus and
the label are computed within a budget `S` that covers the logarithm of the length of the input;
the coordinates are a logspace view of the input. The machine keeps a position in the label and
four residues. -/
private theorem evalIndicatorMod_inSpace {α : Type} {encA : α ↪ List Bool} {p : α → ℕ}
    {label : α → List Bool} {z : α → List ℕ} {S : α → ℕ}
    (hp : ComputableInSpace p encA encNat S) (hlabel : ComputableInSpace label encA encBits S)
    (hz : ComputableInLogSpace z encA encNatList)
    (hlog : (fun a => Nat.log2 (encA a).length) ≼ S) (hpos : ∀ a, 0 < p a) :
    ComputableInSpace (fun a => evalIndicatorMod (p a) (label a) (z a)) encA encNat S := by
  let T (q : (IndState × Bool) × α) := (encIndState q.1.1).length + S q.2
  obtain ⟨cl, hcl⟩ := hlog
  obtain ⟨cp, hcp⟩ := hp.length_le
  obtain ⟨cb, hcb⟩ := hlabel.length_le
  have hcov : CoversContext (encProd encIndState encBool) encA T := ⟨cl + 3, fun q => by
    have h := hcl q.2
    have hb : (encBool q.1.2).length ≤ 1 := by cases q.1.2 <;> simp
    dsimp only [T] at h ⊢
    rw [length_encProd]
    nlinarith [Nat.zero_le (cl * (encIndState q.1.1).length)]⟩
  have hreg : ComputableInSpace (fun q : (IndState × Bool) × α => q.1)
      (encProd (encProd encIndState encBool) encA) (encProd encIndState encBool) T :=
    budget_registers hcov
  have hpq : ComputableInSpace (fun q : (IndState × Bool) × α => p q.2)
      (encProd (encProd encIndState encBool) encA) encNat T :=
    budget_ofInput hp hcov (.of_le fun q => Nat.le_add_left _ _)
  have hlq : ComputableInSpace (fun q : (IndState × Bool) × α => label q.2)
      (encProd (encProd encIndState encBool) encA) encBits T :=
    budget_ofInput hlabel hcov (.of_le fun q => Nat.le_add_left _ _)
  have hstep : ComputableInSpace
      (fun q : (IndState × Bool) × α => indStep (p q.2) (label q.2) q.1.1 q.1.2)
      (encProd (encProd encIndState encBool) encA) encIndState T := by
    space [indStep, litFactorNat, subModNat]
  have hinit : ComputableInSpace (fun a => (⟨false, 0, 1 % p a, 0, 1 % p a⟩ : IndState)) encA
      encIndState S := by
    space
  have hfold := foldlBitsWith (word := fun a => encNatList (z a))
    (step := fun q => indStep (p q.2) (label q.2) q.1.1 q.1.2) (hz.congr fun _ => rfl) hinit
    hstep ⟨cl, hcl⟩ ⟨2 * cb + 5 * cp + 6, fun a j _ => by
      have hs := length_encIndState_le (small_foldl_indStep (hpos a) (label a)
        ((encNatList (z a)).take j) (s := ⟨false, 0, 1 % p a, 0, 1 % p a⟩)
        ⟨Nat.zero_le _, Nat.mod_lt _ (hpos a), hpos a, Nat.mod_lt _ (hpos a)⟩)
      have hP : (encNat (p a)).length ≤ cp * (S a + 1) := hcp a
      have hB : (label a).length ≤ cb * (S a + 1) := hcb a
      refine hs.trans ?_
      nlinarith⟩
  refine (budget_ite (budget_bitsAll (fun b => !b) (budget_comp_linear bitsDrop
    (budget_prod hlabel (encIndState_idx_budget hfold)))) (encIndState_acc_budget hfold)
    (budget_const 0)).of_enc_eq fun a => congrArg encNat ?_
  exact (indFinish_foldl_init (hpos a) (label a) (z a)).symm

/-! ### Budget rules for the enumeration -/

/-- A logspace view of the input, within a budget that covers its encoded length and the logarithm
of the length of the input. -/
private theorem budget_of_logSpace {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {S : α → ℕ} (hf : ComputableInLogSpace f encA encB)
    (hlen : (fun a => (encB (f a)).length) ≼ S)
    (hlog : (fun a => Nat.log2 (encA a).length) ≼ S) : ComputableInSpace f encA encB S :=
  ((budget_id (.refl _)).comp_logSpace hf).weaken (.add hlen hlog)

/-- A number that is a logspace view of the input, within a budget that covers its binary length
and the logarithm of the length of the input. -/
private theorem budget_natField {α : Type} {encA : α ↪ List Bool} {f : α → ℕ} {S : α → ℕ}
    (hf : ComputableInLogSpace f encA encNat) (hlen : ∀ a, (f a).size ≤ S a)
    (hlog : (fun a => Nat.log2 (encA a).length) ≼ S) : ComputableInSpace f encA encNat S :=
  budget_of_logSpace hf (.of_le fun a => (length_encNat_eq_size _).trans_le (hlen a)) hlog

/-- The fixed-width binary word of a number, within a budget that bounds the width. -/
private theorem budget_binaryWord {α : Type} {enc : α ↪ List Bool} {S w v : α → ℕ}
    (hw : ComputableInSpace w enc encNat S) (hv : ComputableInSpace v enc encNat S) (hb : w ≼ S) :
    ComputableInSpace (fun x => binaryWord (w x) (v x)) enc encBits S := by
  have hbits : ComputableInSpace (fun x => (v x).bits) enc encBits S := hv.of_enc_eq fun _ => rfl
  have hpad : ComputableInSpace (fun x => w x - (v x).bits.length) enc encUnary S :=
    budget_comp (of_inO ComputableInO.natToUnary) (budget_natSub hw (budget_bitsLength hbits))
      (BigOLe.trans (.of_le fun x => Nat.sub_le _ _) hb)
  space [binaryWord]

/-- The positive working modulus, within the budget of the modulus. -/
private theorem budget_natMaxOne {α : Type} {enc : α ↪ List Bool} {S m : α → ℕ}
    (hm : ComputableInSpace m enc encNat S) :
    ComputableInSpace (fun x => max (m x) 1) enc encNat S :=
  (budget_ite (budget_natLt (budget_const 0) hm) hm (budget_const 1)).of_enc_eq fun x => by
    congr 1
    simp only [decide_eq_true_eq]
    split_ifs <;> omega

/-- The encodings of gate kinds have bounded length. -/
private theorem exists_length_encGate_le : ∃ G, ∀ g : Gate, (encGate g).length ≤ G :=
  ⟨max (encGate .add).length (encGate .mul).length, fun g => by
    cases g
    exacts [le_max_left _ _, le_max_right _ _]⟩

/-- A word at most `k` longer has a logarithm at most `k` larger. -/
private theorem log2_le_log2_add {m n k : ℕ} (h : m ≤ n + k) : Nat.log2 m ≤ Nat.log2 n + k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h₁ := @Nat.lt_log2_self n
    have h₂ := @Nat.lt_two_pow_self k
    have h₃ : m < 2 ^ (Nat.log2 n + k + 1) := by
      rw [show 2 ^ (Nat.log2 n + k + 1) = 2 ^ (Nat.log2 n + 1) * 2 ^ k by ring]
      nlinarith [Nat.one_le_two_pow (n := Nat.log2 n + 1)]
    exact Nat.lt_succ_iff.mp ((Nat.log2_lt hm.ne').mpr h₃)

/-- The logarithm of a number is at most its binary length. -/
private theorem log2_le_length_encNat (n : ℕ) : Nat.log2 n ≤ (encNat n).length := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · rw [length_encNat_eq_size]
    exact ((Nat.log2_lt h.ne').mpr (Nat.lt_size_self _)).le

/-! ### The wiring sum -/

/-- The sum of the terms at all triples of labels fits next to the widths and the modulus. -/
private theorem length_encNat_sum_wiringTripleTerm_le (wiring : WiringQuery ℕ → Bool)
    (kOut kIn : ℕ) (q : WiringMLEQuery ℕ) :
    (encNat (∑ j ∈ Finset.range (2 ^ kOut * 2 ^ kIn * 2 ^ kIn),
      wiringTripleTerm wiring kOut kIn q j)).length ≤ kOut + 2 * kIn + q.modulus.size + 4 := by
  have h₁ : ∑ j ∈ Finset.range (2 ^ kOut * 2 ^ kIn * 2 ^ kIn),
      wiringTripleTerm wiring kOut kIn q j ≤ 2 ^ kOut * 2 ^ kIn * 2 ^ kIn * max q.modulus 1 := by
    simpa using Finset.sum_le_card_nsmul (Finset.range (2 ^ kOut * 2 ^ kIn * 2 ^ kIn)) _ _
      fun j _ => (wiringTripleTerm_lt wiring kOut kIn q j).le
  have h₂ := (length_encNat_mono h₁).trans (length_encNat_mul_le _ _)
  have h₃ := length_encNat_mul_le (2 ^ kOut * 2 ^ kIn) (2 ^ kIn)
  have h₄ := length_encNat_mul_le (2 ^ kOut) (2 ^ kIn)
  have h₅ := (length_encNat_mono (show max q.modulus 1 ≤ q.modulus + 1 by omega)).trans
    (length_encNat_add_le q.modulus 1)
  simp only [length_encNat_eq_size, Nat.size_pow] at h₂ h₃ h₄ h₅ ⊢
  omega

/-- What the enumeration computes from a wiring query within a budget `S`: the scalar fields, the
positive working modulus and the two label widths, with the three points as logspace views. -/
private structure QueryFacts (C : ℕ → LayeredCircuit) (S : WiringMLEQuery ℕ → ℕ) : Prop where
  log : (fun q => Nat.log2 (encWiringMLEQuery ℕ encNat encNat q).length) ≼ S
  index : ComputableInSpace (fun q : WiringMLEQuery ℕ => q.index)
    (encWiringMLEQuery ℕ encNat encNat) encNat S
  gate : ComputableInSpace (fun q : WiringMLEQuery ℕ => q.gate)
    (encWiringMLEQuery ℕ encNat encNat) encGate S
  layer : ComputableInSpace (fun q : WiringMLEQuery ℕ => q.layer)
    (encWiringMLEQuery ℕ encNat encNat) encNat S
  modulus : ComputableInSpace (fun q : WiringMLEQuery ℕ => max q.modulus 1)
    (encWiringMLEQuery ℕ encNat encNat) encNat S
  widthIn : ComputableInSpace (fun q : WiringMLEQuery ℕ => (C q.index).width q.layer)
    (encWiringMLEQuery ℕ encNat encNat) encNat S
  widthOut : ComputableInSpace (fun q : WiringMLEQuery ℕ => (C q.index).width (q.layer + 1))
    (encWiringMLEQuery ℕ encNat encNat) encNat S
  widthIn_le : (fun q : WiringMLEQuery ℕ => (C q.index).width q.layer) ≼ S
  widthOut_le : (fun q : WiringMLEQuery ℕ => (C q.index).width (q.layer + 1)) ≼ S
  z : ComputableInLogSpace (fun q : WiringMLEQuery ℕ => q.z)
    (encWiringMLEQuery ℕ encNat encNat) encNatList
  y : ComputableInLogSpace (fun q : WiringMLEQuery ℕ => q.y)
    (encWiringMLEQuery ℕ encNat encNat) encNatList
  w : ComputableInLogSpace (fun q : WiringMLEQuery ℕ => q.w)
    (encWiringMLEQuery ℕ encNat encNat) encNatList

/-- The fields of a wiring query fit every budget that covers the binary lengths of its index,
layer and modulus, its two label widths, and the logarithm of its length. -/
private theorem queryFacts {C : ℕ → LayeredCircuit} {S : WiringMLEQuery ℕ → ℕ}
    (hwidth : ComputableInSpace (fun p : ℕ × ℕ => (C p.1).width p.2) (encProd encNat encNat)
      encNat fun p => (encProd encNat encNat p).length)
    (hS : ∀ q, q.index.size + q.layer.size + q.modulus.size + (C q.index).width q.layer +
      (C q.index).width (q.layer + 1) + Nat.log2 (encWiringMLEQuery ℕ encNat encNat q).length ≤
        S q) : QueryFacts C S := by
  obtain ⟨G, hG⟩ := exists_length_encGate_le
  have hfields : ComputableInLogSpace
      (fun q : WiringMLEQuery ℕ => (q.index, q.gate, q.layer, q.modulus, q.z, q.y, q.w))
      (encWiringMLEQuery ℕ encNat encNat) (encWiringMLEQueryFields ℕ encNat encNat) :=
    .of_eq fun q => (encWiringMLEQuery_apply ℕ encNat encNat q).symm
  have hlog : (fun q => Nat.log2 (encWiringMLEQuery ℕ encNat encNat q).length) ≼ S :=
    .of_le fun q => (Nat.le_add_left _ _).trans (hS q)
  have hI := budget_natField (f := fun q => q.index) hfields.fst'
    (fun q => by have := hS q; omega) hlog
  have hL := budget_natField (f := fun q => q.layer) hfields.snd'.snd'.fst'
    (fun q => by have := hS q; omega) hlog
  have hM := budget_natField (f := fun q => q.modulus) hfields.snd'.snd'.snd'.fst'
    (fun q => by have := hS q; omega) hlog
  exact {
    log := hlog
    index := hI
    gate := budget_of_logSpace hfields.snd'.fst'
      ⟨G, fun q => (hG q.gate).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩ hlog
    layer := hL
    modulus := budget_natMaxOne hM
    widthIn := budget_comp_linear hwidth (budget_prod hI hL)
    widthOut := budget_comp_linear hwidth (budget_prod hI (budget_natSucc hL))
    widthIn_le := .of_le fun q => by have := hS q; omega
    widthOut_le := .of_le fun q => by have := hS q; omega
    z := hfields.snd'.snd'.snd'.snd'.fst'
    y := hfields.snd'.snd'.snd'.snd'.snd'.fst'
    w := hfields.snd'.snd'.snd'.snd'.snd'.snd' }

/-- The term at a stored index of a triple of labels, within the index and the budget: the three
labels and the address are stored, and each indicator reads its point from the input. -/
private theorem wiringTripleTerm_inSpace {C : ℕ → LayeredCircuit} {S : WiringMLEQuery ℕ → ℕ}
    (h : QueryFacts C S) {wiring : WiringQuery ℕ → Bool}
    (hw : ComputableInSpace wiring (encWiringQuery ℕ encNat encNat) encBool
      fun a => (encWiringQuery ℕ encNat encNat a).length) :
    ComputableInSpace (fun u : ℕ × WiringMLEQuery ℕ => wiringTripleTerm wiring
        ((C u.2.index).width (u.2.layer + 1)) ((C u.2.index).width u.2.layer) u.2 u.1)
      (encProd encNat (encWiringMLEQuery ℕ encNat encNat)) encNat
      fun u => (encNat u.1).length + S u.2 := by
  let enc := encWiringMLEQuery ℕ encNat encNat
  let T (u : ℕ × WiringMLEQuery ℕ) := (encNat u.1).length + S u.2
  obtain ⟨cl, hcl⟩ := h.log
  have hcov : CoversContext encNat enc T := ⟨cl + 1, fun u => by
    have := hcl u.2
    dsimp only [T, enc] at this ⊢
    nlinarith [Nat.zero_le (cl * (encNat u.1).length)]⟩
  have hST : (fun u : ℕ × WiringMLEQuery ℕ => S u.2) ≼ T := .of_le fun u => Nat.le_add_left _ _
  have lift {v : WiringMLEQuery ℕ → ℕ} (hv : v ≼ S) :
      (fun u : ℕ × WiringMLEQuery ℕ => v u.2) ≼ T :=
    BigOLe.trans (let ⟨c, hc⟩ := hv; ⟨c, fun u => hc u.2⟩) hST
  have hlogT : (fun u => Nat.log2 (encProd encNat enc u).length) ≼ T :=
    BigOLe.trans ⟨3, fun u => by
      have := log2_length_encProd_le encNat enc u
      dsimp only
      omega⟩ hcov
  have hj : ComputableInSpace (fun u : ℕ × WiringMLEQuery ℕ => u.1) (encProd encNat enc) encNat
      T := budget_registers hcov
  have hkIn := budget_ofInput h.widthIn hcov hST
  have hkOut := budget_ofInput h.widthOut hcov hST
  have hP := budget_ofInput h.modulus hcov hST
  have hn := budget_twoPow hkIn (lift h.widthIn_le)
  have hpos (u : ℕ × WiringMLEQuery ℕ) : 0 < max u.2.modulus 1 := lt_max_of_lt_right Nat.one_pos
  have ha := budget_binaryWord hkOut (budget_natDiv (budget_natDiv hj hn) hn) (lift h.widthOut_le)
  have hb := budget_binaryWord hkIn (budget_natMod (budget_natDiv hj hn) hn) (lift h.widthIn_le)
  have hc := budget_binaryWord hkIn (budget_natMod hj hn) (lift h.widthIn_le)
  have hidx := budget_ofInput h.index hcov hST
  have hgate := budget_ofInput h.gate hcov hST
  have hlayer := budget_ofInput h.layer hcov hST
  have hia := evalIndicatorMod_inSpace hP ha (h.z.comp' (.snd encNat enc)) hlogT hpos
  have hib := evalIndicatorMod_inSpace hP hb (h.y.comp' (.snd encNat enc)) hlogT hpos
  have hic := evalIndicatorMod_inSpace hP hc (h.w.comp' (.snd encNat enc)) hlogT hpos
  space [wiringTripleTerm]

/-- **The wiring extension in work space linear in the widths and the modulus**, after Claim 4.6
of [GoldwasserKalaiRothblum2015]. Let the widths of the layers be computable in space linear in
the binary index and layer, and the Boolean wiring in space linear in its address. Then the
enumerated wiring sum is computable in work space linear in the binary lengths of the index, the
layer and the modulus, the two label widths, and the logarithm of the length of the query. The
coordinates of the three points are read from the input one bit at a time, and every residue is
reduced as it is formed. -/
theorem computableInSpace_evalWiringByEnumeration {C : ℕ → LayeredCircuit}
    (hwidth : ComputableInSpace (fun p : ℕ × ℕ => (C p.1).width p.2) (encProd encNat encNat)
      encNat fun p => (encProd encNat encNat p).length)
    {wiring : WiringQuery ℕ → Bool}
    (hw : ComputableInSpace wiring (encWiringQuery ℕ encNat encNat) encBool
      fun a => (encWiringQuery ℕ encNat encNat a).length) :
    ComputableInSpace (evalWiringByEnumeration C wiring) (encWiringMLEQuery ℕ encNat encNat)
      encNat fun q => q.index.size + q.layer.size + q.modulus.size + (C q.index).width q.layer +
        (C q.index).width (q.layer + 1) +
        Nat.log2 (encWiringMLEQuery ℕ encNat encNat q).length := by
  have h := queryFacts hwidth fun q => le_rfl
  have hn := budget_twoPow h.widthIn h.widthIn_le
  have hcount := budget_natMul (budget_natMul (budget_twoPow h.widthOut h.widthOut_le) hn) hn
  have hsum := ComputableInSpace.sumWith hcount (wiringTripleTerm_inSpace h hw) ⟨4, fun q => by
    have hlen := length_encNat_sum_wiringTripleTerm_le wiring
      ((C q.index).width (q.layer + 1)) ((C q.index).width q.layer) q
    dsimp only at hlen ⊢
    omega⟩
  exact (budget_natMod (hsum.weaken (.add (.refl _) h.log)) h.modulus).of_enc_eq fun q =>
    congrArg encNat (evalWiringByEnumeration_eq_sum_mod C wiring q)

/-! ### The line equation -/

/-- The decision of the line equation on residues of the positive working modulus. -/
private def lineDecision (C : ℕ → LayeredCircuit) (wiring : WiringQuery ℕ → Bool)
    (q : LineEquation ℕ) : Bool :=
  let p := max q.modulus 1
  (decide (q.layer < (C q.index).depth) && decide (0 < q.modulus)) &&
    decide (q.claim % p =
      (evalWiringByEnumeration C wiring (q.wiring .add q.layer) *
          ((q.atZero % p + q.atOne % p) % p) +
        evalWiringByEnumeration C wiring (q.wiring .mul q.layer) *
          (q.atZero % p * (q.atOne % p) % p)) % p)

/-- Reducing the two line values before combining them does not change the residue. -/
private theorem line_rhs_mod (p A M x y : ℕ) :
    (A * ((x % p + y % p) % p) + M * (x % p * (y % p) % p)) % p =
      (A * (x + y) + M * (x * y)) % p :=
  Nat.ModEq.add
    (Nat.ModEq.mul_left A ((Nat.mod_modEq _ p).trans ((Nat.mod_modEq x p).add (Nat.mod_modEq y p))))
    (Nat.ModEq.mul_left M ((Nat.mod_modEq _ p).trans ((Nat.mod_modEq x p).mul (Nat.mod_modEq y p))))

private theorem lineDecision_iff {C : ℕ → LayeredCircuit} {wiring : WiringQuery ℕ → Bool}
    (hc : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c)
    (q : LineEquation ℕ) : lineDecision C wiring q = true ↔ q.Correct C := by
  rw [LineEquation.correct_iff_mod_eq hc q]
  simp only [lineDecision, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hm => ?_
  rw [max_eq_left hm, line_rhs_mod]

/-- The wiring query of a line equation is at most a gate kind longer than the equation. -/
private theorem length_encWiringMLEQuery_wiring_le {G : ℕ} (hG : ∀ g : Gate, (encGate g).length ≤ G)
    (q : LineEquation ℕ) (g : Gate) :
    (encWiringMLEQuery ℕ encNat encNat (q.wiring g q.layer)).length ≤
      (encLineEquation ℕ encNat q).length + (2 * G + 1) := by
  have := hG g
  enc_len [encWiringMLEQuery_apply, encWiringMLEQueryFields, encLineEquation_apply,
    encLineEquationFields, LineEquation.wiring]

/-- **Deciding the line equation in work space linear in `log S`**, after Claim 4.6 of
[GoldwasserKalaiRothblum2015]. Let the depth be computable in space linear in the binary index,
the widths in space linear in the binary index and layer, and the Boolean wiring in space linear
in its address. Then a machine decides `LineEquation.Correct C` in work space linear in the binary
lengths of the index, the layer and the modulus, the two label widths, and the logarithm of the
length of the equation. The points, the claim and the two line values are read, not stored. -/
theorem exists_lineEquation_decider_inSpace {C : ℕ → LayeredCircuit}
    (hdepth : ComputableInSpace (fun n => (C n).depth) encNat encNat fun n => (encNat n).length)
    (hwidth : ComputableInSpace (fun p : ℕ × ℕ => (C p.1).width p.2) (encProd encNat encNat)
      encNat fun p => (encProd encNat encNat p).length)
    {wiring : WiringQuery ℕ → Bool}
    (hw : ComputableInSpace wiring (encWiringQuery ℕ encNat encNat) encBool
      fun a => (encWiringQuery ℕ encNat encNat a).length)
    (hc : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c) :
    ∃ f : LineEquation ℕ → Bool, (∀ q, f q = true ↔ q.Correct C) ∧
      ComputableInSpace f (encLineEquation ℕ encNat) encBool fun q =>
        q.index.size + q.layer.size + q.modulus.size + (C q.index).width q.layer +
          (C q.index).width (q.layer + 1) + Nat.log2 (encLineEquation ℕ encNat q).length := by
  refine ⟨lineDecision C wiring, lineDecision_iff hc, ?_⟩
  let enc := encLineEquation ℕ encNat
  let S (q : LineEquation ℕ) := q.index.size + q.layer.size + q.modulus.size +
    (C q.index).width q.layer + (C q.index).width (q.layer + 1) + Nat.log2 (enc q).length
  obtain ⟨G, hG⟩ := exists_length_encGate_le
  have hfields : ComputableInLogSpace (fun q : LineEquation ℕ =>
      (q.index, q.layer, q.modulus, q.point, q.left, q.right, q.claim, q.atZero, q.atOne)) enc
      (encLineEquationFields ℕ encNat) :=
    .of_eq fun q => (encLineEquation_apply ℕ encNat q).symm
  have hlog : (fun q => Nat.log2 (enc q).length) ≼ S := .of_le fun q => Nat.le_add_left _ _
  have hI := budget_natField hfields.fst' (fun q => by dsimp only [S]; omega) hlog
  have hL := budget_natField hfields.snd'.fst' (fun q => by dsimp only [S]; omega) hlog
  have hM := budget_natField hfields.snd'.snd'.fst' (fun q => by dsimp only [S]; omega) hlog
  have hrest := hfields.snd'.snd'.snd'
  have hP := budget_natMaxOne hM
  have hpos (q : LineEquation ℕ) : 0 < max q.modulus 1 := lt_max_of_lt_right Nat.one_pos
  have hclaim := ComputableInSpace.natModWith hrest.snd'.snd'.snd'.fst' hP hlog hpos
  have hz0 := ComputableInSpace.natModWith hrest.snd'.snd'.snd'.snd'.fst' hP hlog hpos
  have hz1 := ComputableInSpace.natModWith hrest.snd'.snd'.snd'.snd'.snd' hP hlog hpos
  have hW (g : Gate) : ComputableInSpace (fun q : LineEquation ℕ =>
      evalWiringByEnumeration C wiring (q.wiring g q.layer)) enc encNat S := by
    have hquery : ComputableInLogSpace (fun q : LineEquation ℕ => q.wiring g q.layer) enc
        (encWiringMLEQuery ℕ encNat encNat) :=
      (ComputableInLogSpace.pair hfields.fst' (.pair (.const g) (.pair hfields.snd'.fst'
        (.pair hfields.snd'.snd'.fst' (.pair hrest.fst' (.pair hrest.snd'.fst'
          hrest.snd'.snd'.fst')))))).congr fun q => encWiringMLEQuery_apply ℕ encNat encNat _
    refine ((computableInSpace_evalWiringByEnumeration hwidth hw).comp_logSpace hquery).weaken
      ⟨2 * G + 4, fun q => ?_⟩
    have h := log2_le_log2_add (length_encWiringMLEQuery_wiring_le hG q g)
    dsimp only [S, LineEquation.wiring] at h ⊢
    nlinarith [Nat.zero_le (G * (q.index.size + q.layer.size + q.modulus.size +
      (C q.index).width q.layer + (C q.index).width (q.layer + 1) + Nat.log2 (enc q).length))]
  have hdep := budget_comp_linear (g := fun n => (C n).depth) hdepth hI
  have hadd := hW .add
  have hmul := hW .mul
  space [lineDecision]

/-- **The work space is `O(log S)` on padded queries.** For a size bound `S` and an exponent `c`,
the work space of `exists_lineEquation_decider_inSpace` is at most a constant times
`log₂ (S n) + 1` on the equations of index `n` whose index and layer are at most `S n`, whose two
layers have at most `S n` gates, and whose modulus and encoded length are at most `S n ^ c`. -/
theorem exists_lineEquation_workSpace_le_log (C : ℕ → LayeredCircuit) (S : ℕ → ℕ) (c : ℕ) :
    ∃ K, ∀ q : LineEquation ℕ, q.index ≤ S q.index → q.layer ≤ S q.index →
      2 ^ (C q.index).width q.layer ≤ S q.index →
      2 ^ (C q.index).width (q.layer + 1) ≤ S q.index → q.modulus ≤ S q.index ^ c →
      (encLineEquation ℕ encNat q).length ≤ S q.index ^ c →
      q.index.size + q.layer.size + q.modulus.size + (C q.index).width q.layer +
          (C q.index).width (q.layer + 1) + Nat.log2 (encLineEquation ℕ encNat q).length ≤
        K * (Nat.log2 (S q.index) + 1) := by
  refine ⟨2 * c + 6, fun q hn hi hin hout hp hlen => ?_⟩
  have hS : S q.index ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.one_le_two_pow.trans hin)
  have h₁ := length_encNat_le_log2 hn
  have h₂ := length_encNat_le_log2 hi
  have h₃ := length_encNat_le_of_le_pow (hp.trans (Nat.pow_le_pow_left (Nat.le_succ _) c))
  have h₄ := (Nat.le_log2 hS).mpr hin
  have h₅ := (Nat.le_log2 hS).mpr hout
  have h₆ := length_encNat_le_of_le_pow (hlen.trans (Nat.pow_le_pow_left (Nat.le_succ _) c))
  have h₇ := log2_le_length_encNat (encLineEquation ℕ encNat q).length
  simp only [length_encNat_eq_size] at h₁ h₂ h₃ h₆ h₇
  calc _ ≤ 2 * ((c + 1) * (Nat.log2 (S q.index) + 1)) + 4 * (Nat.log2 (S q.index) + 1) := by omega
    _ = (2 * c + 6) * (Nat.log2 (S q.index) + 1) := by ring

/-- **The line equation of a family with unary-index logspace wiring, in work space `O(log S)`.**
Let the depth and the widths be computable in space linear in the binary index and layer, and let
a Boolean wiring decider run in logarithmic space on the unary index. Then one machine decides
`LineEquation.Correct C` within a work-space budget that is linear in the binary lengths of the
index, the layer and the modulus, the two label widths and the logarithm of the length of the
equation. For every size bound `S` and exponent `c`, this budget is `O(log₂ (S n) + 1)` on the
padded equations of `exists_lineEquation_workSpace_le_log`. -/
theorem exists_lineEquation_decider_logSpace_of_unaryWiring {C : ℕ → LayeredCircuit}
    (hdepth : ComputableInSpace (fun n => (C n).depth) encNat encNat fun n => (encNat n).length)
    (hwidth : ComputableInSpace (fun p : ℕ × ℕ => (C p.1).width p.2) (encProd encNat encNat)
      encNat fun p => (encProd encNat encNat p).length)
    {wiring : WiringQuery ℕ → Bool}
    (hw : ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hc : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c) :
    ∃ (f : LineEquation ℕ → Bool) (B : LineEquation ℕ → ℕ), (∀ q, f q = true ↔ q.Correct C) ∧
      ComputableInSpace f (encLineEquation ℕ encNat) encBool B ∧
      ∀ (S : ℕ → ℕ) (c : ℕ), ∃ K, ∀ q : LineEquation ℕ, q.index ≤ S q.index →
        q.layer ≤ S q.index → 2 ^ (C q.index).width q.layer ≤ S q.index →
        2 ^ (C q.index).width (q.layer + 1) ≤ S q.index → q.modulus ≤ S q.index ^ c →
        (encLineEquation ℕ encNat q).length ≤ S q.index ^ c →
        B q ≤ K * (Nat.log2 (S q.index) + 1) := by
  obtain ⟨f, hf, hspace⟩ := exists_lineEquation_decider_inSpace hdepth hwidth
    (computableInSpace_wiring_of_unaryIndex hw) hc
  exact ⟨f, _, hf, hspace, exists_lineEquation_workSpace_le_log C⟩

end Cslib.Interactive.GKR
