/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedBlockCost
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedInit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedParts

/-!
# The cost of a step of the windowed simulation from guessed windows

A step (`Turing.MultiTapeTM.Universal.Windowed.stepS`) runs a block and then trims the windows.
The block's cost is `block_inO`. This file prices the rest, in time linear in what it reads:

* the blank check `blankBeyond`, by a two-state transducer (`blankBeyond_inO`). A blank cell is
  encoded as the lone bit `false`, and a written cell starts with `true`, so a list of cells is
  blank exactly when its encoding has no `true`;
* trimming, `trim_inO`: a search for a window that is not blank beyond the radius, then a cut;
* the step without the block, `stepCore_inO`, within the block's cost plus the trim's;
* the initial windows `initWin d x`, through `initProb_inO` at a radius long enough that the cut
  keeps them whole (`initWin_inO`).
-/

public section

namespace Turing.MultiTapeTM.Universal.Windowed

open ComputableInO

/-! ### The blank check -/

/-- Whether a word has no `true`. -/
private def noneTd : Transducer Bool Bool where
  q₀ := true
  step q a := (q && !a, [])
  final q := [q]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma noneTd_q₀ : noneTd.q₀ = true := rfl

private lemma noneTd_step (q a : Bool) : noneTd.step q a = (q && !a, []) := rfl

private lemma noneTd_final (q : Bool) : noneTd.final q = [q] := rfl

private lemma noneTd_run (q : Bool) (w : List Bool) :
    noneTd.run q w = [q && w.all fun a => !a] := by
  induction w generalizing q with
  | nil => simp [Transducer.run, noneTd_final]
  | cons a w ih => simp [Transducer.run, noneTd_step, ih, Bool.and_assoc]

/-- **A list of cells is blank exactly when its encoding has no `true`**: a blank encodes as the
empty word, delimited as the lone bit `false`, and a written cell starts with `true`. -/
private lemma all_not_encList_eSym (l : List (Option ℕ)) :
    (encList eSym l).all (fun a => !a) = l.all Option.isNone := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | none => simp [encList_cons, encSilentOption_none, delimit_nil, ih]
    | some v => simp [encList_cons, encSilentOption_some, delimit_cons]

/-- Whether a list of cells is blank, in linear time. -/
private lemma allNone_inO :
    ComputableInO (fun l : List (Option ℕ) => l.all Option.isNone) (encList eSym) encBool
      (fun l => (encList eSym l).length) (fun l => (encList eSym l).length) :=
  (ComputableInDegree.of_transducer noneTd (encIn := encList eSym) (encMid := encBool)
    (f := fun l : List (Option ℕ) => l.all Option.isNone) fun l => by
      rw [encBool_apply, noneTd_q₀, noneTd_run, Bool.true_and, all_not_encList_eSym]).inO_one

/-- **The blank check**, in linear time. -/
lemma blankBeyond_inO : ComputableInO (fun q : ℕ × Tape => blankBeyond q.1 q.2)
    (encProd encUnary eTape) encBool (fun q => (encProd encUnary eTape q).length)
    (fun q => (encProd encUnary eTape q).length) := by
  have hd : ComputableInO (fun q : ℕ × Tape => (q.2.left.drop q.1, q.2.right.drop (q.1 + 1)))
      (encProd encUnary eTape) (encProd (encList eSym) (encList eSym))
      (fun q => (encProd encUnary eTape q).length)
      (fun q => (encProd encUnary eTape q).length) := by
    refine .mono (by fun_prop) 32 (fun q => ?_) fun q => ?_ <;>
    · simp only [eTape_apply, length_encProd, encUnary_apply, List.length_replicate]
      omega
  have h := (allNone_inO.comp_linear hd.fst').and' (allNone_inO.comp_linear hd.snd')
  exact ComputableInO.of_enc_eq (g := fun q : ℕ × Tape => blankBeyond q.1 q.2)
    (h.weaken (BigOLe.add (.refl _) (.refl _)) (BigOLe.add (.refl _) (.refl _))) fun _ => rfl

/-! ### Trimming -/

private lemma all_eq_isNone_find? {α : Type*} (p : α → Bool) (l : List α) :
    l.all p = (l.find? fun a => !p a).isNone := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

private lemma trimWin_eq (r : ℕ) (w : Win) :
    trimWin r w = if (w.2.find? fun t => !blankBeyond r t).isNone then extract r w else w := by
  unfold trimWin
  rw [all_eq_isNone_find?]

/-- The cost of trimming: the number of windows times the length of the input. -/
@[expose] def Ttr (q : ℕ × Win) : ℕ :=
  (q.2.tapes.length + 1) * ((encProd encUnary eWin q).length + 1)

/-- **Trimming**, within `(m + 1) (N + 1)` for `m` windows and an input of length `N`. -/
theorem trim_inO : ComputableInO (fun q : ℕ × Win => trimWin q.1 q.2) (encProd encUnary eWin) eWin
    Ttr Ttr := by
  have ht : ComputableInO (fun x : ℕ × Tape => !blankBeyond x.1 x.2) (encProd encUnary eTape)
      encBool (fun x => (encProd encUnary eTape x).length)
      (fun x => (encProd encUnary eTape x).length) :=
    blankBeyond_inO.not'
  have hpar := fst encUnary eWin
  have hlist : ComputableInO (fun q : ℕ × Win => q.2.2) (encProd encUnary eWin) (encList eTape)
      (fun q => (encProd encUnary eWin q).length) (fun q => (encProd encUnary eWin q).length) :=
    (snd encUnary eWin).snd'
  have hf := (findWith ht hpar hlist).optionIsNone
  have hite := hf.ite extract_inO (snd encUnary eWin)
  refine (hite.of_enc_eq (g := fun q : ℕ × Win => trimWin q.1 q.2)
    fun q => by rw [trimWin_eq]).weaken ?_ ?_ <;>
  · refine ⟨10, fun q => ?_⟩
    have hN : (encUnary q.1).length + (encList eTape q.2.2).length + 1 ≤
        (encProd encUnary eWin q).length := by
      simp only [length_encProd]; omega
    have hmax : listMax (fun a => (encProd encUnary eTape (q.1, a)).length) q.2.2 ≤
        3 * (encProd encUnary eWin q).length := listMax_le fun a ha => by
      have h₁ := length_encList_sublist eTape (List.singleton_sublist.mpr ha)
      simp only [encList_cons, encList_nil, List.append_nil, length_delimit] at h₁
      rw [length_encProd]
      dsimp only
      omega
    dsimp only
    simp only [Ttr, Win.tapes]
    set N := (encProd encUnary eWin q).length
    set m := q.2.2.length
    have hmN : (m + 1) * ((encUnary q.1).length + (encList eTape q.2.2).length +
        listMax (fun a => (encProd encUnary eTape (q.1, a)).length) q.2.2) ≤
          (m + 1) * (4 * N) := Nat.mul_le_mul_left _ (by omega)
    have hN1 : N ≤ (m + 1) * (N + 1) := by nlinarith
    split_ifs <;> nlinarith

/-! ### A step without the block -/

/-- The inputs of a step of the windowed simulation. -/
structure StepIn where
  /-- The problem of the block of a step: the description, the block length and the windows. -/
  prob : Prob
  /-- The radius to which the windows are trimmed. -/
  radius : ℕ
  /-- The symbols emitted before the step. -/
  out : List ℕ

/-- The inputs of a step, as their fields. -/
enc_structure eStepIn : StepIn where prob : eProb, radius : encUnary, out : (encList encUnary)

/-- A step, from its input. -/
@[expose] def stepCore (a : StepIn) : Sol :=
  stepS a.prob.desc a.prob.steps a.radius (a.prob.win, a.out)

/-- The cost of a step: the block, the trim of its windows, and the lengths of the input and of
the block's result. -/
@[expose] noncomputable def Tstep (a : StepIn) : ℕ :=
  (eStepIn a).length + Tblk a.prob + (eSol (block a.prob.desc a.prob.steps a.prob.win)).length +
    Ttr (a.radius, (block a.prob.desc a.prob.steps a.prob.win).1)

/-- **A step**, within the cost of its block and of its trim. -/
theorem stepCore_inO : ComputableInO stepCore eStepIn eSol Tstep Tstep := by
  -- the block, the radius and the emitted symbols
  have hP := eStepIn_prob_inO
  have hR := eStepIn_radius_inO
  have hO := eStepIn_out_inO
  have hB := block_inO.comp' hP
  have hq := hR.prod (hO.prod hB)
  -- trimming and appending
  have hr' := fst encUnary (encProd (encList encUnary) eSol)
  have ho' := (snd encUnary (encProd (encList encUnary) eSol)).fst'
  have hw' := (snd encUnary (encProd (encList encUnary) eSol)).snd'.fst'
  have he' := (snd encUnary (encProd (encList encUnary) eSol)).snd'.snd'
  have htr := trim_inO.comp' (hr'.prod hw')
  have hap := listAppend' ho' he'
  have h := (htr.prod hap).comp' hq
  refine (h.of_enc_eq (g := stepCore) fun a => rfl).weaken ?_ ?_ <;>
  · refine ⟨12, fun a => ?_⟩
    have hL : (encUnary a.radius).length + (encList encUnary a.out).length ≤
        (eStepIn a).length := by
      simp only [eStepIn_apply, length_encProd]; omega
    have hz : (encProd encUnary (encProd (encList encUnary) eSol)
        (a.radius, a.out, block a.prob.desc a.prob.steps a.prob.win)).length ≤
          2 * (eStepIn a).length + 2 +
            (eSol (block a.prob.desc a.prob.steps a.prob.win)).length := by
      have hL' := hL
      simp only [eStepIn_apply, length_encProd] at hL' ⊢
      omega
    simp only [Prob.desc, Prob.steps, Prob.win] at hz
    simp only [Tstep, Prob.desc, Prob.steps, Prob.win]
    omega

/-! ### The initial windows -/

/-- Cutting the initial windows to a radius beyond the input keeps them whole. -/
private lemma extract_initWin_self (d : Desc) (x : List ℕ) {t : ℕ} (ht : x.length + 1 ≤ t) :
    extract t (initWin d x) = initWin d x := by
  have h1 : 1 ≤ t := by omega
  have h2 : x.length ≤ t + 1 := by omega
  simp [extract, initWin, cut, List.map_replicate, List.take_of_length_le, h1, h2]

/-- The cost of the initial windows. -/
@[expose] def Tini (d : Desc) (x : List ℕ) : ℕ :=
  (eIn (d, x, (encList encUnary x).length + 1)).length + (descLen d + 1) ^ 3 +
    ((encList encUnary x).length + 2) * ((encNat ((encList encUnary x).length + 1)).length + 1)

/-- **The initial windows**, through `initProb_inO` at the radius `L + 1` for an input encoded in
`L` bits. -/
theorem initWin_inO (d : Desc) : ComputableInO (fun x : List ℕ => initWin d x) (encList encUnary)
    eWin (Tini d) (Tini d) := by
  have hd := const (encIn := encList encUnary) (encMid := eDesc) d
  have hx := id' (encMid := encList encUnary)
  have hw : ComputableInO (fun x : List ℕ => encList encUnary x) (encList encUnary) encBits
      (fun x => (encList encUnary x).length) (fun x => (encList encUnary x).length) :=
    of_eq fun _ => rfl
  have hc := const (encIn := encList encUnary) (encMid := encBits) [true]
  have ht := lengthNat.comp_linear (bitsAppend' hc hw)
  have hi := hd.prod (hx.prod ht)
  have hp := prob_w.comp_linear (initProb_inO.comp' hi)
  have hlen (x : List ℕ) : ([true] ++ encList encUnary x).length =
      (encList encUnary x).length + 1 := by
    simp only [List.length_append, List.length_singleton]; omega
  refine (hp.of_enc_eq (g := fun x => initWin d x) fun x => ?_).weaken ?_ ?_
  · have h : x.length + 1 ≤ ([true] ++ encList encUnary x).length := by
      have := length_le_length_encList encUnary x
      rw [hlen]; omega
    simp only [Function.comp_apply, extract_initWin_self d x h]
  all_goals
    refine ⟨8, fun x => ?_⟩
    dsimp only [Function.comp_apply]
    rw [hlen]
    simp only [Tini]
    have h₁ : (encList encUnary x).length ≤
        (eIn (d, x, (encList encUnary x).length + 1)).length := by
      simp only [length_encProd]; omega
    rw [show (encList encUnary x).length + 1 + 1 = (encList encUnary x).length + 2 from rfl]
    omega

end Turing.MultiTapeTM.Universal.Windowed
