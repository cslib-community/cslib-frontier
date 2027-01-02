/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XORSAT.DenseSolve
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
public import CslibFrontier.MachineLearning.UniformLearning.JuntaReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListHead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native multi-tape Turing machine complexity of the Lemma 6.37 junta reduction

Provides `ComputableInOWithOutput` bounds for the building blocks of
`CslibFrontier.MachineLearning.UniformLearning.JuntaReduction`:

* `computableInO_constTest`: single-pass constant-function testing (Exercise 6.31(a)).
* `computableInO_filterRestriction`: single-pass subcube restriction filtering (Exercise 6.31(b)).
* `computableInO_sliceRows`: single-pass sample-block slicing.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.5–6.6, Lemma 6.37 and Exercise 6.31,
  pp. 156, 167–168][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Turing.MultiTapeTM Complexity.XORSAT
open scoped Complexity.XORSAT.Dense

/-- Native multi-tape Turing machine complexity of `constTest`: runs in a single streaming pass
over `rows`, taking time and space `O((rows.length + 1) * (maxRowWidth rows + 1) ^ D)`. -/
theorem computableInO_constTest :
    ∃ D : ℕ, ComputableInOWithOutput constTest Dense.encSystem (encOption encBool)
      (fun rows => (rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ D)
      (fun rows => (rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ D) := by
  let next : (Bool × Bool) × Dense.Row → Bool × Bool :=
    fun p => (p.1.1 || !p.2.rhs, p.1.2 || p.2.rhs)
  let finish : Bool × Bool → Option Bool :=
    fun s => if s.1 && !s.2 then some false else if !s.1 && s.2 then some true else none
  have hfold_eq : ∀ rows : Dense.System,
      finish (rows.foldl (fun s r => next (s, r)) (false, false)) = constTest rows := by
    intro rows
    have haux : ∀ (G : Dense.System) (s : Bool × Bool),
        G.foldl (fun acc r => next (acc, r)) s =
          (s.1 || G.any (fun r => !r.rhs), s.2 || G.any (fun r => r.rhs)) := by
      intro G; induction G with
      | nil => intro s; simp
      | cons r G ih => intro s; simp only [List.foldl_cons, ih, next, List.any_cons, Bool.or_assoc]
    rw [haux]
    cases rows with
    | nil => simp [finish, constTest]
    | cons r rest =>
      simp only [Bool.false_or, List.any_cons, constTest, finish]
      cases hr : r.rhs
      · by_cases hall : ∀ e ∈ rest, e.rhs = false
        · have hany : rest.any (fun e => e.rhs) = false := by
            rw [List.any_eq_false]; intro e he; simp [hall e he]
          simpa [hany] using hall
        · have hany : rest.any (fun e => e.rhs) = true := by
            rw [List.any_eq_true]
            push Not at hall
            obtain ⟨e, he, hne⟩ := hall
            exact ⟨e, he, by cases hre : e.rhs <;> simp_all⟩
          simp [hall, hany]
      · by_cases hall : ∀ e ∈ rest, e.rhs = true
        · have hany : rest.any (fun e => !e.rhs) = false := by
            rw [List.any_eq_false]; intro e he; simp [hall e he]
          simpa [hany] using hall
        · have hany : rest.any (fun e => !e.rhs) = true := by
            rw [List.any_eq_true]
            push Not at hall
            obtain ⟨e, he, hne⟩ := hall
            exact ⟨e, he, by cases hre : e.rhs <;> simp_all⟩
          simp [hall, hany]
  have hnext : ComputableInPolyTime next (encProd (encProd encBool encBool) Dense.encRow)
      (encProd encBool encBool) := by unfold next; polytime
  have hfinish : ComputableInPolyTime finish (encProd encBool encBool) (encOption encBool) := by
    unfold finish; polytime
  let lMax : (Bool × Bool) × Dense.System → ℕ := fun p => 2 * Dense.maxRowWidth p.2 + 5
  obtain ⟨D, hsf⟩ := ComputableInOWithOutput.streamFold_pair_final
    (encA := Dense.encRow) (encS := encProd encBool encBool) (encOut := encOption encBool)
    hnext hfinish (lMax := lMax)
    (fun p j _ => by dsimp only [lMax]; enc_len)
    (fun p j hj => by
      have := Dense.length_encRow_le_of_mem (List.getElem_mem hj); dsimp only [lMax]; omega)
  have hpair : ComputableInOWithOutput (fun rows : Dense.System => ((false, false), rows))
      Dense.encSystem (encProd (encProd encBool encBool) Dense.encSystem)
      (fun rows => (Dense.encSystem rows).length) (fun rows => (Dense.encSystem rows).length) := by
    have h0 := (ComputableInOWithOutput.constZero (encIn := Dense.encSystem)
      (encMid := encProd encBool encBool) (false, false)).prod ComputableInOWithOutput.id'
    exact h0.mono 2 (fun _ => by omega) (fun _ => by omega)
  have hcomp := (hsf.comp hpair).of_enc_eq fun rows =>
    congrArg (encOption encBool) (hfold_eq rows).symm
  have hbound (rows : Dense.System) :
      (Dense.encSystem rows).length + (rows.length + 1) * (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
        (7 ^ max D 1 + 6) * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1 + 1) := by
    have hsys := Dense.length_encSystem_le rows
    have hD1 : Dense.maxRowWidth rows + 1 ≤ (Dense.maxRowWidth rows + 1) ^ max D 1 :=
      Nat.le_self_pow (by omega) _
    have hpow : (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
        7 ^ max D 1 * (Dense.maxRowWidth rows + 1) ^ max D 1 := by
      have h1 : 2 * Dense.maxRowWidth rows + 5 + 1 ≤ 7 * (Dense.maxRowWidth rows + 1) := by omega
      calc (2 * Dense.maxRowWidth rows + 5 + 1) ^ D
          ≤ (7 * (Dense.maxRowWidth rows + 1)) ^ D := Nat.pow_le_pow_left h1 D
        _ ≤ (7 * (Dense.maxRowWidth rows + 1)) ^ max D 1 :=
            Nat.pow_le_pow_right (by omega) (le_max_left D 1)
        _ = 7 ^ max D 1 * (Dense.maxRowWidth rows + 1) ^ max D 1 := Nat.mul_pow _ _ _
    have h5 : (Dense.encSystem rows).length ≤
        5 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) := by
      have h4 : 4 * Dense.maxRowWidth rows + 5 ≤ 5 * (Dense.maxRowWidth rows + 1) := by omega
      calc (Dense.encSystem rows).length
          ≤ rows.length * (4 * Dense.maxRowWidth rows + 5) := hsys
        _ ≤ rows.length * (5 * (Dense.maxRowWidth rows + 1)) := Nat.mul_le_mul_left _ h4
        _ = 5 * (rows.length * (Dense.maxRowWidth rows + 1)) := by ring
        _ ≤ 5 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.le_succ _) hD1)
    have h6 : (rows.length + 1) * (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
        7 ^ max D 1 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) := by
      calc _ ≤ (rows.length + 1) * (7 ^ max D 1 * (Dense.maxRowWidth rows + 1) ^ max D 1) :=
            Nat.mul_le_mul_left _ hpow
        _ = 7 ^ max D 1 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) := by ring
    set X := (rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1
    set C := 7 ^ max D 1
    calc (Dense.encSystem rows).length +
            (rows.length + 1) * (2 * Dense.maxRowWidth rows + 5 + 1) ^ D
        ≤ 5 * X + C * X := Nat.add_le_add h5 h6
      _ = (C + 5) * X := by ring
      _ ≤ (C + 6) * (X + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ X)
  refine ⟨max D 1, hcomp.mono (7 ^ max D 1 + 6) (fun rows => hbound rows) (fun rows => ?_)⟩
  have h1 : (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
      (rows.length + 1) * (2 * Dense.maxRowWidth rows + 5 + 1) ^ D :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Nat.add_le_add_left h1 _).trans (hbound rows)

/-- Native multi-tape Turing machine complexity of `filterRestriction`: linear in `rows.length`
times a polynomial in `n`, `ρ`, and maximum row width. -/
theorem computableInO_filterRestriction :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun q : (ℕ × PathConstraint) × Dense.System => filterRestriction q.1.1 q.1.2 q.2)
      (encStateStream (encProd encUnary encPath) Dense.encRow) Dense.encSystem
      (fun q => (encStateStream (encProd encUnary encPath) Dense.encRow q).length +
        (q.2.length + 1) *
          ((encProd encUnary encPath q.1).length +
            listMax (fun r => (Dense.encRow r).length) q.2 + 1) ^ d)
      (fun q => (encStateStream (encProd encUnary encPath) Dense.encRow q).length +
        (q.2.length + 1) *
          ((encProd encUnary encPath q.1).length +
            listMax (fun r => (Dense.encRow r).length) q.2 + 1) ^ d) := by
  let perRow : (ℕ × PathConstraint) × Dense.Row → Dense.System :=
    fun p => if matchesPath p.1.2 p.2.coeffs then
      [⟨dropByPath p.1.1 p.1.2 p.2.coeffs, p.2.rhs⟩] else []
  have hper : ComputableInPolyTime perRow
      (encProd (encProd encUnary encPath) Dense.encRow) Dense.encSystem := by
    unfold perRow matchesPath dropByPath freeIndices
    polytime
  exact computableInO_streamFlatMapWith perRow hper

/-- Native multi-tape Turing machine complexity of slicing `rows.drop skip |>.take count`:
linear in `rows.length` times a polynomial in `log(rows.length)`, `log(skip)`, `log(count)`,
and maximum row width. -/
theorem computableInO_sliceRows :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun q : (ℕ × ℕ) × Dense.System => (q.2.drop q.1.1).take q.1.2)
      (encProd (encProd encNat encNat) Dense.encSystem) Dense.encSystem
      (fun q => (encProd (encProd encNat encNat) Dense.encSystem q).length +
        (q.2.length + 1) *
          (q.1.1.size + q.1.2.size + q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ d)
      (fun q => (encProd (encProd encNat encNat) Dense.encSystem q).length +
        (q.2.length + 1) *
          (q.1.1.size + q.1.2.size + q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ d) := by
  let S := (ℕ × ℕ) × ℕ
  let encS : S ↪ List Bool := encProd (encProd encNat encNat) encNat
  let next : S × Dense.Row → S := fun p => (p.1.1, p.1.2 + 1)
  let emit : S × Dense.Row → Dense.System :=
    fun p => if decide (p.1.1.1 ≤ p.1.2) then
      if decide (p.1.2 < p.1.1.1 + p.1.1.2) then [p.2] else [] else []
  have hnext : ComputableInPolyTime next (encProd encS Dense.encRow) encS := by
    unfold next S encS
    exact ComputableInPolyTime.prod
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.binary_add'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.const 1))
  have hemit : ComputableInPolyTime emit (encProd encS Dense.encRow) Dense.encSystem := by
    unfold emit S encS
    have hfst1 := ComputableInPolyTime.fst (encProd (encProd encNat encNat) encNat) Dense.encRow
    have hlo : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × Dense.Row => p.1.1.1)
        (encProd (encProd (encProd encNat encNat) encNat) Dense.encRow) encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        ((ComputableInPolyTime.fst (encProd encNat encNat) encNat).comp hfst1)
    have hlen : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × Dense.Row => p.1.1.2)
        (encProd (encProd (encProd encNat encNat) encNat) Dense.encRow) encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        ((ComputableInPolyTime.fst (encProd encNat encNat) encNat).comp hfst1)
    have hidx : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × Dense.Row => p.1.2)
        (encProd (encProd (encProd encNat encNat) encNat) Dense.encRow) encNat :=
      (ComputableInPolyTime.snd (encProd encNat encNat) encNat).comp hfst1
    have hcond1 := ComputableInPolyTime.binary_le' hlo hidx
    have hcond2 := ComputableInPolyTime.binary_lt' hidx (ComputableInPolyTime.binary_add' hlo hlen)
    have hsing : ComputableInPolyTime (fun r : Dense.Row => ([r] : Dense.System))
        Dense.encRow Dense.encSystem :=
      ComputableInPolyTime.cons' ComputableInPolyTime.id' (ComputableInPolyTime.const [])
    have hsnd : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × Dense.Row => ([p.2] : Dense.System))
        (encProd (encProd (encProd encNat encNat) encNat) Dense.encRow) Dense.encSystem :=
      hsing.comp (ComputableInPolyTime.snd (encProd (encProd encNat encNat) encNat) Dense.encRow)
    exact ComputableInPolyTime.ite' hcond1
      (ComputableInPolyTime.ite' hcond2 hsnd (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  have hst : ∀ (lo len idx : ℕ) (L : Dense.System) (j : ℕ),
      streamState ((lo, len), idx) next L j = ((lo, len), idx + (L.take j).length) := by
    intro lo len idx L j
    have hfold : ∀ (M : Dense.System) (c : ℕ),
        M.foldl (fun acc r => next (acc, r)) ((lo, len), c) = ((lo, len), c + M.length) := by
      intro M
      induction M with
      | nil => intro c; simp
      | cons r M ih =>
        intro c; simp only [List.foldl_cons, next, ih, List.length_cons]; congr 1; omega
    exact hfold (L.take j) idx
  have hsem : ∀ (lo len idx : ℕ) (L : Dense.System),
      Dense.encSystem ((L.drop (lo - idx)).take (lo + len - max lo idx)) =
        streamEmit next (fun p => Dense.encSystem (emit p)) ((lo, len), idx) L := by
    intro lo len idx L
    induction L generalizing idx with
    | nil => simp [streamEmit]
    | cons r L ih =>
      simp only [streamEmit, next, ← ih]
      by_cases h1 : lo ≤ idx
      · have hs0 : lo - idx = 0 := by omega
        have hs1 : lo - (idx + 1) = 0 := by omega
        have hm0 : max lo idx = idx := max_eq_right h1
        have hm1 : max lo (idx + 1) = idx + 1 := max_eq_right (by omega)
        rw [hs0, hs1, hm0, hm1, List.drop_zero, List.drop_zero]
        by_cases h2 : idx < lo + len
        · have he : emit (((lo, len), idx), r) = [r] := by simp [emit, h1, h2]
          have hsucc : lo + len - idx = (lo + len - (idx + 1)) + 1 := by omega
          rw [he, hsucc, List.take_succ_cons, encList_cons, encList_cons, encList_nil,
            List.append_nil]
        · have he : emit (((lo, len), idx), r) = [] := by simp [emit, h1, h2]
          have hz0 : lo + len - idx = 0 := by omega
          have hz1 : lo + len - (idx + 1) = 0 := by omega
          rw [he, hz0, hz1, List.take_zero, List.take_zero, encList_nil, List.nil_append]
      · have he : emit (((lo, len), idx), r) = [] := by simp [emit, h1]
        have hs : lo - idx = (lo - (idx + 1)) + 1 := by omega
        have hm0 : max lo idx = lo := max_eq_left (by omega)
        have hm1 : max lo (idx + 1) = lo := max_eq_left (by omega)
        rw [he, hs, hm0, hm1, List.drop_succ_cons, encList_nil, List.nil_append]
  let lMax : S × Dense.System → ℕ :=
    fun p => p.1.1.1.size + p.1.1.2.size + p.1.2.size + p.2.length.size + Dense.maxRowWidth p.2 + 1
  obtain ⟨ds, hsf⟩ := ComputableInOWithOutput.streamFold (encA := Dense.encRow) (encS := encS)
    (encB := Dense.encRow) (encIn := encProd encS Dense.encSystem)
    Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := fun p : S × Dense.System =>
      (p.2.drop (p.1.1.1 - p.1.2)).take (p.1.1.1 + p.1.1.2 - max p.1.1.1 p.1.2))
    (fun p => hsem p.1.1.1 p.1.1.2 p.1.2 p.2) (lMax := lMax)
    (B := fun p => (p.2.length + 1) * (Dense.maxRowWidth p.2 + 1)) 8
    (fun p j hj => by
      rcases p with ⟨⟨⟨lo, len⟩, idx⟩, L⟩
      rw [hst]
      have hadd : (idx + (L.take j).length).size ≤ idx.size + L.length.size + 1 := by
        have hle : idx + (L.take j).length ≤ idx + L.length :=
          Nat.add_le_add_left ((List.length_take_le j L).trans hj) idx
        have hsz := Nat.size_le_size hle
        have hsum : (idx + L.length).size ≤ max idx.size L.length.size + 1 := by
          by_cases h0 : idx + L.length = 0
          · simp [h0]
          · apply Nat.size_le.mpr
            have h1 : idx < 2 ^ max idx.size L.length.size :=
              (Nat.lt_size_self idx).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
            have h2 : L.length < 2 ^ max idx.size L.length.size :=
              (Nat.lt_size_self L.length).trans_le
                (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
            rw [pow_succ]; omega
        omega
      have hnatLen (m : ℕ) : (encNat m).length = m.size := by
        rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : (encProd (encProd encNat encNat) encNat
          ((lo, len), idx + (L.take j).length)).length ≤
          4 * (encNat lo).length + 2 * (encNat len).length +
            (encNat (idx + (L.take j).length)).length + 3 := by
        enc_len
      rw [hnatLen, hnatLen, hnatLen] at h1
      dsimp only [encS, lMax]
      omega)
    (fun p j hj => by
      have := Dense.length_encRow_le_of_mem (List.getElem_mem hj)
      dsimp only [lMax]; omega)
    ⟨5, fun p => by
      dsimp only [Dense.encSystem]
      set sub := (p.2.drop (p.1.1.1 - p.1.2)).take (p.1.1.1 + p.1.1.2 - max p.1.1.1 p.1.2)
      have hsub : sub.Sublist p.2 := (List.take_sublist _ _).trans (List.drop_sublist _ _)
      have hlen : sub.length ≤ p.2.length := hsub.length_le
      have hmax : ∀ r ∈ sub, (Dense.encRow r).length ≤ 2 * Dense.maxRowWidth p.2 + 2 :=
        fun r hr => Dense.length_encRow_le_of_mem (hsub.subset hr)
      have hl := length_encList_le Dense.encRow _ hmax
      have : sub.length * (2 * (2 * Dense.maxRowWidth p.2 + 2) + 1) ≤
          p.2.length * (5 * (Dense.maxRowWidth p.2 + 1)) :=
        Nat.mul_le_mul hlen (by omega)
      have hstep : p.2.length * (5 * (Dense.maxRowWidth p.2 + 1)) ≤
          5 * ((p.2.length + 1) * (Dense.maxRowWidth p.2 + 1)) := by
        have := Nat.mul_le_mul_right (Dense.maxRowWidth p.2 + 1) (Nat.le_succ p.2.length)
        linarith
      omega⟩
  let prep : (ℕ × ℕ) × Dense.System → S × Dense.System := fun q => ((q.1, 0), q.2)
  have hprep : ComputableInOWithOutput prep
      (encProd (encProd encNat encNat) Dense.encSystem) (encProd encS Dense.encSystem)
      (fun q => (encProd (encProd encNat encNat) Dense.encSystem q).length)
      (fun q => (encProd (encProd encNat encNat) Dense.encSystem q).length) := by
    have h1 := ((ComputableInOWithOutput.fst (encProd encNat encNat) Dense.encSystem).prod
      (ComputableInOWithOutput.constZero (encIn := encProd (encProd encNat encNat) Dense.encSystem)
        (encMid := encNat) 0)).prod
      (ComputableInOWithOutput.snd (encProd encNat encNat) Dense.encSystem)
    exact h1.mono 4 (fun q => by enc_len) (fun q => by enc_len)
  have hcomp := ComputableInOWithOutput.of_enc_eq
    (g := fun q : (ℕ × ℕ) × Dense.System => (q.2.drop q.1.1).take q.1.2)
    (hsf.comp hprep) fun q => by
      apply congrArg Dense.encSystem
      dsimp only [prep, Function.comp_apply]
      rw [Nat.sub_zero, max_eq_left (Nat.zero_le q.1.1), Nat.add_sub_cancel_left]
  let D := max ds 1 + 1
  have hstepBounds (q : (ℕ × ℕ) × Dense.System) :
      let E := (encProd (encProd encNat encNat) Dense.encSystem q).length
      let W := q.1.1.size + q.1.2.size + q.2.length.size + Dense.maxRowWidth q.2 + 1
      let X := (q.2.length + 1) * W ^ D
      (encProd encS Dense.encSystem (prep q)).length ≤ 4 * E + 4 ∧
      (q.2.length + 1) * (lMax (prep q) + 1) ^ ds ≤ 2 ^ D * X ∧
      (lMax (prep q) + 1) ^ ds ≤ 2 ^ D * X ∧
      (q.2.length + 1) * (Dense.maxRowWidth q.2 + 1) ≤ X := by
    dsimp only
    set W := q.1.1.size + q.1.2.size + q.2.length.size + Dense.maxRowWidth q.2 + 1
    have hlMax : lMax (prep q) + 1 ≤ 2 * W := by
      dsimp only [lMax, prep]; simp only [Nat.size_zero]; omega
    have hpow : (lMax (prep q) + 1) ^ ds ≤ 2 ^ D * W ^ D := by
      calc (lMax (prep q) + 1) ^ ds
          ≤ (2 * W) ^ ds := Nat.pow_le_pow_left hlMax ds
        _ ≤ (2 * W) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 2 ^ D * W ^ D := Nat.mul_pow _ _ _
    have hprepLen : (encProd encS Dense.encSystem (prep q)).length ≤
        4 * (encProd (encProd encNat encNat) Dense.encSystem q).length + 4 := by
      have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
      have h1 : (encProd encS Dense.encSystem (prep q)).length =
          2 * (2 * (encProd encNat encNat q.1).length + 1 + (encNat 0).length) + 1 +
            (Dense.encSystem q.2).length := by
        dsimp only [encS, prep]
        rw [Encoding.length_encProd, Encoding.length_encProd]
      have h2 : (encProd (encProd encNat encNat) Dense.encSystem q).length =
          2 * (encProd encNat encNat q.1).length + 1 + (Dense.encSystem q.2).length := by
        rw [Encoding.length_encProd]
      rw [h1, h2, h0]
      omega
    have hWD : Dense.maxRowWidth q.2 + 1 ≤ W ^ D :=
      (show Dense.maxRowWidth q.2 + 1 ≤ W by omega).trans (Nat.le_self_pow (by omega) _)
    have hmul1 : (q.2.length + 1) * (lMax (prep q) + 1) ^ ds ≤
        2 ^ D * ((q.2.length + 1) * W ^ D) := by
      calc _ ≤ (q.2.length + 1) * (2 ^ D * W ^ D) := Nat.mul_le_mul_left _ hpow
        _ = 2 ^ D * ((q.2.length + 1) * W ^ D) := by ring
    have hmul1' : (lMax (prep q) + 1) ^ ds ≤ 2 ^ D * ((q.2.length + 1) * W ^ D) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos q.2.length)).trans hmul1
    have hmul2 : (q.2.length + 1) * (Dense.maxRowWidth q.2 + 1) ≤ (q.2.length + 1) * W ^ D :=
      Nat.mul_le_mul_left _ hWD
    exact ⟨hprepLen, hmul1, hmul1', hmul2⟩
  refine ⟨D, hcomp.mono (2 ^ D + 12) (fun q => ?_) (fun q => ?_)⟩
  · obtain ⟨hprepLen, hmul1, _, _⟩ := hstepBounds q
    set E := (encProd (encProd encNat encNat) Dense.encSystem q).length
    set W := q.1.1.size + q.1.2.size + q.2.length.size + Dense.maxRowWidth q.2 + 1
    set X := (q.2.length + 1) * W ^ D
    set C := 2 ^ D
    have hE : 5 * E ≤ (C + 12) * E :=
      Nat.mul_le_mul_right E (Nat.le_add_left 5 C |>.trans (by omega))
    have hX : C * X ≤ (C + 12) * X := Nat.mul_le_mul_right X (Nat.le_add_right C 12)
    have h4 : 4 ≤ C + 12 := Nat.le_trans (by decide : 4 ≤ 12) (Nat.le_add_left 12 C)
    calc E + ((encProd encS Dense.encSystem (prep q)).length +
            (q.2.length + 1) * (lMax (prep q) + 1) ^ ds)
        ≤ E + ((4 * E + 4) + C * X) := by omega
      _ = 5 * E + 4 + C * X := by ring
      _ ≤ (C + 12) * E + (C + 12) + (C + 12) * X := Nat.add_le_add (Nat.add_le_add hE h4) hX
      _ = (C + 12) * (E + X + 1) := by ring
  · obtain ⟨_, _, hmul1', hmul2⟩ := hstepBounds q
    set E := (encProd (encProd encNat encNat) Dense.encSystem q).length
    set W := q.1.1.size + q.1.2.size + q.2.length.size + Dense.maxRowWidth q.2 + 1
    set X := (q.2.length + 1) * W ^ D
    set C := 2 ^ D
    have hE : E ≤ (C + 12) * E := Nat.le_mul_of_pos_left E (Nat.add_pos_right C (by decide))
    have hX : (C + 1) * X ≤ (C + 12) * X :=
      Nat.mul_le_mul_right X (Nat.add_le_add_left (by decide : 1 ≤ 12) C)
    calc E + ((lMax (prep q) + 1) ^ ds + (q.2.length + 1) * (Dense.maxRowWidth q.2 + 1))
        ≤ E + (C * X + X) := by omega
      _ = E + (C + 1) * X := by ring
      _ ≤ (C + 12) * E + (C + 12) * X + (C + 12) :=
          (Nat.add_le_add hE hX).trans (Nat.le_add_right _ _)
      _ = (C + 12) * (E + X + 1) := by ring

/-! ### Full Lemma 6.37 decision-tree reduction TM complexity -/

/-- Configuration encoding `(param, n, k, m₀, M_find)` with unary `n, k` and binary `m₀, M_find`. -/
abbrev encCfg {π : Type} (encP : π ↪ List Bool) :
    (π × ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encP (encProd encUnary (encProd encUnary (encProd encNat encNat)))

/-- Input encoding `(param, n', k', rows)` for a relevant-coordinate finder. -/
abbrev encFindInput {π : Type} (encP : π ↪ List Bool) :
    (π × ℕ × ℕ × Dense.System) ↪ List Bool :=
  encProd encP (encProd encUnary (encProd encUnary Dense.encSystem))

/-- Encoding for the BFS path queue `List (Option PathConstraint)`. -/
abbrev encQueue : List (Option PathConstraint) ↪ List Bool :=
  encList (encOption encPath)

private theorem polyTime_inO {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (h : ComputableInPolyTime f encA encB) :
    ∃ d : ℕ, ComputableInOWithOutput f encA encB
      (fun a => ((encA a).length + 1) ^ d) (fun a => ((encA a).length + 1) ^ d) := by
  obtain ⟨T, S, ⟨dt, ct, hT⟩, ⟨ds, cs, hS⟩, hm⟩ := h.exists_computableInO
  let D := max dt ds
  refine ⟨D, hm.mono (ct + cs + 1) (fun a => ?_) (fun a => ?_)⟩
  · have h1 : T a ≤ ct * ((encA a).length + 1) ^ dt := hT a
    have h2 : ((encA a).length + 1) ^ dt ≤ ((encA a).length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dt ds)
    calc T a ≤ ct * ((encA a).length + 1) ^ dt := h1
      _ ≤ ct * ((encA a).length + 1) ^ D := Nat.mul_le_mul_left ct h2
      _ ≤ (ct + cs + 1) * ((encA a).length + 1) ^ D := Nat.mul_le_mul_right _ (by omega)
  · have h1 : S a ≤ cs * ((encA a).length + 1) ^ ds := hS a
    have h2 : ((encA a).length + 1) ^ ds ≤ ((encA a).length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dt ds)
    calc S a ≤ cs * ((encA a).length + 1) ^ ds := h1
      _ ≤ cs * ((encA a).length + 1) ^ D := Nat.mul_le_mul_left cs h2
      _ ≤ (ct + cs + 1) * ((encA a).length + 1) ^ D := Nat.mul_le_mul_right _ (by omega)

private theorem length_filterRestriction_le (n : ℕ) (ρ : PathConstraint) (rows : Dense.System) :
    (filterRestriction n ρ rows).length ≤ rows.length := by
  unfold filterRestriction
  induction rows with
  | nil => simp
  | cons r rest ih =>
    simp only [List.filterMap_cons, List.length_cons]
    split <;> simp <;> omega

private theorem maxRowWidth_filterRestriction_le (n : ℕ) (ρ : PathConstraint)
    (rows : Dense.System) :
    Dense.maxRowWidth (filterRestriction n ρ rows) ≤ n := by
  have hmem : ∀ r ∈ filterRestriction n ρ rows, r.coeffs.length ≤ n := by
    intro r hr
    unfold filterRestriction at hr
    obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hr
    split_ifs at he with hm
    · cases Option.some.inj he
      simp only [dropByPath, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · simp at he
  exact Dense.maxRowWidth_le_of_forall hmem

private theorem length_encSystem_filterRestriction_le (n : ℕ) (ρ : PathConstraint)
    (rows : Dense.System) :
    (Dense.encSystem (filterRestriction n ρ rows)).length ≤
      5 * ((rows.length + 1) * (n + 1)) := by
  have hsys := Dense.length_encSystem_le (filterRestriction n ρ rows)
  have hlen := length_filterRestriction_le n ρ rows
  have hW := maxRowWidth_filterRestriction_le n ρ rows
  have h1 : (filterRestriction n ρ rows).length * (4 * Dense.maxRowWidth
      (filterRestriction n ρ rows) + 5) ≤ rows.length * (5 * (n + 1)) :=
    Nat.mul_le_mul hlen (by omega)
  have h2 : rows.length * (5 * (n + 1)) ≤ 5 * ((rows.length + 1) * (n + 1)) := by
    have := Nat.mul_le_mul_right (n + 1) (Nat.le_succ rows.length)
    linarith
  exact hsys.trans (h1.trans h2)

/-- Argument passed to `find` inside `juntaNodeAction`. -/
@[expose] def juntaFindArg {π : Type} (cfg : π × ℕ × ℕ × ℕ × ℕ) (ρ : PathConstraint)
    (B : Dense.System) : π × ℕ × ℕ × Dense.System :=
  let (param, n, k, m₀, M_find) := cfg
  (param, (freeIndices n ρ).length, k - ρ.length, ((filterRestriction n ρ B).drop m₀).take M_find)

/-- **Native multi-tape Turing machine complexity of `juntaNodeAction`**: linear in the block size
`B.length` times a polynomial in `(n, k, log m₀, log M_find, log |B|, maxRowWidth B, |ρ|)`, plus a
single call to `find` on the filtered sub-block. -/
theorem computableInO_juntaNodeAction {π : Type} {encP : π ↪ List Bool}
    {find : π × ℕ × ℕ × Dense.System → Option ℕ}
    {T_find S_find : π × ℕ × ℕ × Dense.System → ℕ}
    (hfind : ComputableInOWithOutput find (encFindInput encP) (encSilentOption encNat)
      T_find S_find)
    (hfind_lt : ∀ q j, find q = some j → j < q.2.1) :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun q : (π × ℕ × ℕ × ℕ × ℕ) × PathConstraint × Dense.System =>
        juntaNodeAction find q.1 q.2.1 q.2.2)
      (encProd (encCfg encP) (encProd encPath Dense.encSystem))
      (encProd encTreeEntry (encOption encNat))
      (fun q => (encProd (encCfg encP) (encProd encPath Dense.encSystem) q).length +
        (q.2.2.length + 1) *
          (q.1.2.1 + q.1.2.2.1 + q.1.2.2.2.1.size + q.1.2.2.2.2.size +
            q.2.2.length.size + Dense.maxRowWidth q.2.2 + (encPath q.2.1).length + 1) ^ d +
        T_find (juntaFindArg q.1 q.2.1 q.2.2))
      (fun q => (encProd (encCfg encP) (encProd encPath Dense.encSystem) q).length +
        (q.2.2.length + 1) *
          (q.1.2.1 + q.1.2.2.1 + q.1.2.2.2.1.size + q.1.2.2.2.2.size +
            q.2.2.length.size + Dense.maxRowWidth q.2.2 + (encPath q.2.1).length + 1) ^ d +
        S_find (juntaFindArg q.1 q.2.1 q.2.2)) := by
  let Q := (π × ℕ × ℕ × ℕ × ℕ) × PathConstraint × Dense.System
  let encQ : Q ↪ List Bool := encProd (encCfg encP) (encProd encPath Dense.encSystem)
  -- Projections from `Q`
  have hcfg := ComputableInOWithOutput.fst (encCfg encP) (encProd encPath Dense.encSystem)
  have hrB := ComputableInOWithOutput.snd (encCfg encP) (encProd encPath Dense.encSystem)
  have hρ := (ComputableInOWithOutput.fst encPath Dense.encSystem).comp_linear hrB
  have hB := (ComputableInOWithOutput.snd encPath Dense.encSystem).comp_linear hrB
  have hparam := (ComputableInOWithOutput.fst encP _).comp_linear hcfg
  have hcfg2 := (ComputableInOWithOutput.snd encP _).comp_linear hcfg
  have hn := (ComputableInOWithOutput.fst encUnary _).comp_linear hcfg2
  have hcfg3 := (ComputableInOWithOutput.snd encUnary _).comp_linear hcfg2
  have hk := (ComputableInOWithOutput.fst encUnary _).comp_linear hcfg3
  have hcfg4 := (ComputableInOWithOutput.snd encUnary _).comp_linear hcfg3
  have hm₀ := (ComputableInOWithOutput.fst encNat encNat).comp_linear hcfg4
  have hM := (ComputableInOWithOutput.snd encNat encNat).comp_linear hcfg4
  -- Step 1: `R = filterRestriction n ρ B`
  obtain ⟨dF, hF⟩ := computableInO_filterRestriction
  have hR_raw := hF.comp ((hn.prod hρ).prod hB)
  -- Step 2: `R₀ = (R.drop 0).take m₀ = R.take m₀`
  obtain ⟨dS, hS⟩ := computableInO_sliceRows
  have hR0_raw := (hS.comp
    (((ComputableInOWithOutput.constZero (encIn := encQ) (encMid := encNat) 0).prod hm₀).prod
      hR_raw)).of_enc_eq
      (g := fun q : Q => (filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1)
      fun q => by simp
  -- Step 3: `ct = constTest R₀`
  obtain ⟨dC, hC⟩ := computableInO_constTest
  have hct_raw := hC.comp hR0_raw
  -- Step 4: `R_find = (R.drop m₀).take M_find`
  have hRfind_raw := hS.comp ((hm₀.prod hM).prod hR_raw)
  -- Step 5: `free = freeIndices n ρ`, `n' = free.length`, `k' = k - ρ.length`
  have hfree_poly : ComputableInPolyTime (fun p : ℕ × PathConstraint => freeIndices p.1 p.2)
      (encProd encUnary encPath) (encList encNat) := by
    unfold freeIndices; polytime
  obtain ⟨dFree, hfree_o⟩ := polyTime_inO hfree_poly
  have hfree := hfree_o.comp (hn.prod hρ)
  have hn' := (ComputableInOWithOutput.listLengthUnary encNat).comp_linear hfree
  have hsub_poly : ComputableInPolyTime (fun p : ℕ × PathConstraint => p.1 - p.2.length)
      (encProd encUnary encPath) encUnary := by polytime
  obtain ⟨dSub, hsub_o⟩ := polyTime_inO hsub_poly
  have hk' := hsub_o.comp (hk.prod hρ)
  have hle_poly : ComputableInPolyTime (fun p : ℕ × PathConstraint => decide (p.1 ≤ p.2.length))
      (encProd encUnary encPath) encBool := by polytime
  obtain ⟨dLe, hle_o⟩ := polyTime_inO hle_poly
  have hkle := hle_o.comp (hk.prod hρ)
  -- Step 6: `find (param, n', k', R_find)`
  have hfind_call := hfind.comp (hparam.prod (hn'.prod (hk'.prod hRfind_raw)))
  -- Step 7: Lookup `free[j]?` and assemble result from `(ct, k ≤ ρ.length, free, opt_j)`
  let pack : ((Option Bool × Bool) × (List ℕ × Option ℕ)) → TreeEntry × Option ℕ :=
    fun p =>
      match p.1.1 with
      | some b => (some (b, none), none)
      | none =>
        if p.1.2 then (some (false, none), none)
        else
          match p.2.2 with
          | none => (some (false, none), none)
          | some j =>
            match p.2.1[j]? with
            | none => (some (false, none), none)
            | some i => (some (false, some i), some i)
  let encPackIn := encProd (encProd (encOption encBool) encBool)
    (encProd (encList encNat) (encSilentOption encNat))
  have hpack_poly : ComputableInPolyTime pack encPackIn
      (encProd encTreeEntry (encOption encNat)) := by
    have hct_some : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
        p.1.1.isSome) encPackIn encBool := by
      unfold encPackIn; polytime
    have hct_val : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
        (some (p.1.1.getD false, (none : Option ℕ)), (none : Option ℕ)))
        encPackIn (encProd encTreeEntry (encOption encNat)) := by
      unfold encPackIn encTreeEntry; polytime
    have hkle' : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
        p.1.2) encPackIn encBool := by
      unfold encPackIn; polytime
    have hopt_some : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
        p.2.2.isSome) encPackIn encBool :=
      (ComputableInDegree.isSome (enc := encNat)).polyTime.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hopt_val : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
        p.2.2.getD 0) encPackIn encNat :=
      (ComputableInDegree.getD (enc₁ := encNat) 0).polyTime.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hget : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
        p.2.1[p.2.2.getD 0]?) encPackIn (encOption encNat) := by
      have hl : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
          p.2.1) encPackIn (encList encNat) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hidx : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
          p.2.2.getD 0) encPackIn encNat := hopt_val
      -- Index into `List ℕ` by folding with a counter
      let step : (ℕ × Option ℕ) × ℕ → ℕ × Option ℕ :=
        fun s => if s.1.1 == 0 then (0, match s.1.2 with | some v => some v | none => some s.2)
          else (s.1.1 - 1, s.1.2)
      -- Use `List.getElem?` via `polytime` with `encNat` -> convert via `binary_lt'` against `length`
      have hlen : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
          p.2.1.length) encPackIn encUnary :=
        (ComputableInPolyTime.listLength encNat).comp hl
      have hlt := ComputableInPolyTime.binary_lt' hidx (ComputableInPolyTime.unary_to_binary.comp hlen)
      have hidxU : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
          if p.2.2.getD 0 < p.2.1.length then p.2.2.getD 0 else 0) encPackIn encUnary :=
        ComputableInPolyTime.binary_to_unary_bounded
          (ComputableInPolyTime.ite' hlt hidx (ComputableInPolyTime.const 0))
          (bound := fun p => p.2.1.length) hlen fun p => by split_ifs <;> omega
      have hgetU : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
          if p.2.2.getD 0 < p.2.1.length then
            p.2.1[if p.2.2.getD 0 < p.2.1.length then p.2.2.getD 0 else 0]?
          else none) encPackIn (encOption encNat) := by
        refine ComputableInPolyTime.ite' hlt ?_ (ComputableInPolyTime.const none)
        exact (ComputableInPolyTime.listGetElem? encNat).comp (hl.prod hidxU)
      exact hgetU.of_eq fun p => by
        by_cases h : p.2.2.getD 0 < p.2.1.length
        · simp [h]
        · simp [h, List.getElem?_eq_none (not_lt.mp h)]
    have hfinish : ComputableInPolyTime (fun o : Option ℕ =>
        match o with
        | none => (some (false, (none : Option ℕ)), (none : Option ℕ))
        | some i => (some (false, some i), some i))
        (encOption encNat) (encProd encTreeEntry (encOption encNat)) := by
      unfold encTreeEntry; polytime
    have hbranch : ComputableInPolyTime (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
        if p.1.1.isSome then (some (p.1.1.getD false, none), none)
        else if p.1.2 then (some (false, none), none)
        else if p.2.2.isSome then
          match p.2.1[p.2.2.getD 0]? with
          | none => (some (false, none), none)
          | some i => (some (false, some i), some i)
        else (some (false, none), none))
        encPackIn (encProd encTreeEntry (encOption encNat)) :=
      ComputableInPolyTime.ite' hct_some hct_val
        (ComputableInPolyTime.ite' hkle' (ComputableInPolyTime.const (some (false, none), none))
          (ComputableInPolyTime.ite' hopt_some (hfinish.comp hget)
            (ComputableInPolyTime.const (some (false, none), none))))
    exact hbranch.of_eq fun p => by
      rcases p with ⟨⟨ct, b⟩, ⟨fr, oj⟩⟩
      cases ct with
      | some v => rfl
      | none =>
        cases b with
        | true => rfl
        | false =>
          cases oj with
          | none => rfl
          | some j => rfl
  obtain ⟨dP, hpack_o⟩ := polyTime_inO hpack_poly
  have hcomp := (hpack_o.comp ((hct_raw.prod hkle).prod (hfree.prod hfind_call))).of_enc_eq
    (g := fun q : Q => juntaNodeAction find q.1 q.2.1 q.2.2) fun q => by
      apply congrArg (encProd encTreeEntry (encOption encNat))
      rcases q with ⟨⟨param, n, k, m₀, M_find⟩, ρ, B⟩
      dsimp only [pack, juntaNodeAction, Function.comp_apply]
      cases constTest ((filterRestriction n ρ B).take m₀) with
      | some b => rfl
      | none =>
        by_cases h : k ≤ ρ.length
        · simp [h]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          rfl
  -- Bound all intermediate terms uniformly by `E + (B.length + 1) * W ^ D + T_find/S_find`
  let D := max (max (max dF dS) (max dC dFree)) (max (max dSub dLe) (2 * dP + 3)) + 2
  have hpack_len (q : Q) :
      let W := q.1.2.1 + q.1.2.2.1 + q.1.2.2.2.1.size + q.1.2.2.2.2.size +
        q.2.2.length.size + Dense.maxRowWidth q.2.2 + (encPath q.2.1).length + 1
      ((encPackIn (((constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1),
          decide (q.1.2.2.1 ≤ q.2.1.length)),
          (freeIndices q.1.2.1 q.2.1,
            find (juntaFindArg q.1 q.2.1 q.2.2)))).length) + 1) ^ dP ≤
        (100 ^ dP) * W ^ D := by
    dsimp only
    set W := q.1.2.1 + q.1.2.2.1 + q.1.2.2.2.1.size + q.1.2.2.2.2.size +
      q.2.2.length.size + Dense.maxRowWidth q.2.2 + (encPath q.2.1).length + 1
    have hctL : (encOption encBool
        (constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1))).length ≤ 4 := by
      cases constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1) with
      | none => simp [encOption_apply]
      | some b => cases b <;> simp [encOption_apply, encBool_apply]
    have hfrL : (encList encNat (freeIndices q.1.2.1 q.2.1)).length ≤
        q.1.2.1 * (2 * q.1.2.1 + 1) := by
      have hlen : (freeIndices q.1.2.1 q.2.1).length ≤ q.1.2.1 := by
        unfold freeIndices; exact (List.length_filter_le _ _).trans (by simp)
      have hmem : ∀ i ∈ freeIndices q.1.2.1 q.2.1, (encNat i).length ≤ q.1.2.1 := by
        intro i hi
        unfold freeIndices at hi
        have hlt : i < q.1.2.1 := List.mem_range.mp (List.mem_filter.mp hi).1
        exact (length_encNat_le_self i).trans hlt.le
      exact (length_encList_le encNat _ hmem).trans (Nat.mul_le_mul_right _ hlen)
    have hoptL : (encSilentOption encNat (find (juntaFindArg q.1 q.2.1 q.2.2))).length ≤
        q.1.2.1 + 2 := by
      cases hf : find (juntaFindArg q.1 q.2.1 q.2.2) with
      | none => simp [encSilentOption_apply]
      | some j =>
        have hlt : j < (freeIndices q.1.2.1 q.2.1).length := hfind_lt _ j hf
        have hfl : (freeIndices q.1.2.1 q.2.1).length ≤ q.1.2.1 := by
          unfold freeIndices; exact (List.length_filter_le _ _).trans (by simp)
        have hj : (encNat j).length ≤ q.1.2.1 :=
          (length_encNat_le_self j).trans (by omega)
        simp only [encSilentOption_apply, List.length_cons]
        omega
    have hprodL : (encPackIn ((constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1),
          decide (q.1.2.2.1 ≤ q.2.1.length)),
          (freeIndices q.1.2.1 q.2.1,
            find (juntaFindArg q.1 q.2.1 q.2.2)))).length + 1 ≤ 100 * W ^ 2 := by
      have h1 : (encPackIn ((constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1),
          decide (q.1.2.2.1 ≤ q.2.1.length)),
          (freeIndices q.1.2.1 q.2.1,
            find (juntaFindArg q.1 q.2.1 q.2.2)))).length ≤
          4 * (encOption encBool
            (constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1))).length +
          2 * (encBool (decide (q.1.2.2.1 ≤ q.2.1.length))).length +
          2 * (encList encNat (freeIndices q.1.2.1 q.2.1)).length +
          (encSilentOption encNat (find (juntaFindArg q.1 q.2.1 q.2.2))).length + 5 := by
        unfold encPackIn; enc_len
      have hbL : (encBool (decide (q.1.2.2.1 ≤ q.2.1.length))).length = 1 := by
        simp [encBool_apply]
      have hW1 : q.1.2.1 ≤ W := by omega
      have hWsq : q.1.2.1 * (2 * q.1.2.1 + 1) ≤ 3 * W ^ 2 := by nlinarith
      have hW2 : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
      have h1W : 1 ≤ W ^ 2 := Nat.one_le_pow 2 W (by omega)
      omega
    calc ((encPackIn _).length + 1) ^ dP
        ≤ (100 * W ^ 2) ^ dP := Nat.pow_le_pow_left hprodL dP
      _ = 100 ^ dP * W ^ (2 * dP) := by rw [Nat.mul_pow, ← pow_mul]
      _ ≤ 100 ^ dP * W ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  -- Common bound on all sub-call terms
  have haux (q : Q) :
      let E := (encQ q).length
      let W := q.1.2.1 + q.1.2.2.1 + q.1.2.2.2.1.size + q.1.2.2.2.2.size +
        q.2.2.length.size + Dense.maxRowWidth q.2.2 + (encPath q.2.1).length + 1
      let X := (q.2.2.length + 1) * W ^ D
      let R := filterRestriction q.1.2.1 q.2.1 q.2.2
      (encStateStream (encProd encUnary encPath) Dense.encRow ((q.1.2.1, q.2.1), q.2.2)).length +
        (q.2.2.length + 1) * ((encProd encUnary encPath (q.1.2.1, q.2.1)).length +
          listMax (fun r => (Dense.encRow r).length) q.2.2 + 1) ^ dF ≤ (10 ^ D + 10) * (E + X) ∧
      (encProd (encProd encNat encNat) Dense.encSystem ((0, q.1.2.2.2.1), R)).length +
        (R.length + 1) * (Nat.size 0 + q.1.2.2.2.1.size + R.length.size +
          Dense.maxRowWidth R + 1) ^ dS ≤ (10 ^ D + 10) * (E + X) ∧
      (encProd (encProd encNat encNat) Dense.encSystem ((q.1.2.2.2.1, q.1.2.2.2.2), R)).length +
        (R.length + 1) * (q.1.2.2.2.1.size + q.1.2.2.2.2.size + R.length.size +
          Dense.maxRowWidth R + 1) ^ dS ≤ (10 ^ D + 10) * (E + X) ∧
      ((R.take q.1.2.2.2.1).length + 1) * (Dense.maxRowWidth (R.take q.1.2.2.2.1) + 1) ^ dC ≤
        (10 ^ D + 10) * (E + X) ∧
      ((encProd encUnary encPath (q.1.2.1, q.2.1)).length + 1) ^ dFree ≤ (10 ^ D + 10) * X ∧
      ((encProd encUnary encPath (q.1.2.2.1, q.2.1)).length + 1) ^ dSub ≤ (10 ^ D + 10) * X ∧
      ((encProd encUnary encPath (q.1.2.2.1, q.2.1)).length + 1) ^ dLe ≤ (10 ^ D + 10) * X := by
    dsimp only
    set E := (encQ q).length
    set W := q.1.2.1 + q.1.2.2.1 + q.1.2.2.2.1.size + q.1.2.2.2.2.size +
      q.2.2.length.size + Dense.maxRowWidth q.2.2 + (encPath q.2.1).length + 1
    set X := (q.2.2.length + 1) * W ^ D
    set R := filterRestriction q.1.2.1 q.2.1 q.2.2
    have hRlen : R.length ≤ q.2.2.length := length_filterRestriction_le _ _ _
    have hRsz : R.length.size ≤ q.2.2.length.size := Nat.size_le_size hRlen
    have hRW : Dense.maxRowWidth R ≤ q.1.2.1 := maxRowWidth_filterRestriction_le _ _ _
    have hRenc : (Dense.encSystem R).length ≤ 5 * X := by
      have h1 := length_encSystem_filterRestriction_le q.1.2.1 q.2.1 q.2.2
      have h2 : q.1.2.1 + 1 ≤ W ^ D :=
        (show q.1.2.1 + 1 ≤ W by omega).trans (Nat.le_self_pow (by omega) W)
      exact h1.trans (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ h2))
    have hnat (m : ℕ) : (encNat m).length = m.size := by
      rw [encNat_apply, Nat.size_eq_bits_len]
    have hW1 : W ≤ W ^ D := Nat.le_self_pow (by omega) W
    have hpow_le {a d : ℕ} (ha : a ≤ 10 * W) (hd : d ≤ D) : a ^ d ≤ 10 ^ D * W ^ D :=
      (Nat.pow_le_pow_left ha d).trans
        ((Nat.pow_le_pow_right (by omega) hd).trans_eq (Nat.mul_pow _ _ _))
    have hpowX {a d : ℕ} (ha : a ≤ 10 * W) (hd : d ≤ D) : a ^ d ≤ 10 ^ D * X :=
      (hpow_le ha hd).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have hmulX {a d : ℕ} (ha : a ≤ 10 * W) (hd : d ≤ D) :
        (q.2.2.length + 1) * a ^ d ≤ 10 ^ D * X := by
      calc (q.2.2.length + 1) * a ^ d
          ≤ (q.2.2.length + 1) * (10 ^ D * W ^ D) := Nat.mul_le_mul_left _ (hpow_le ha hd)
        _ = 10 ^ D * X := by ring
    have hE1 : (encProd encUnary encPath (q.1.2.1, q.2.1)).length ≤ 2 * q.1.2.1 + (encPath q.2.1).length + 1 := by
      enc_len
    have hE2 : (encProd encUnary encPath (q.1.2.2.1, q.2.1)).length ≤ 2 * q.1.2.2.1 + (encPath q.2.1).length + 1 := by
      enc_len
    have hlistM : listMax (fun r => (Dense.encRow r).length) q.2.2 ≤ 2 * Dense.maxRowWidth q.2.2 + 2 :=
      listMax_le _ _ fun r hr => Dense.length_encRow_le_of_mem hr
    have hE_sys : (Dense.encSystem q.2.2).length ≤ E := by
      dsimp only [E, encQ]; enc_len
    have hE_ss : (encStateStream (encProd encUnary encPath) Dense.encRow
        ((q.1.2.1, q.2.1), q.2.2)).length ≤ 4 * W + E := by
      have h1 : (encStateStream (encProd encUnary encPath) Dense.encRow
          ((q.1.2.1, q.2.1), q.2.2)).length ≤
          2 * (encProd encUnary encPath (q.1.2.1, q.2.1)).length + 1 + (Dense.encSystem q.2.2).length := by
        unfold encStateStream; enc_len
      omega
    have hW_X : W ≤ X := hW1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hp := hmulX (a := (encProd encUnary encPath (q.1.2.1, q.2.1)).length +
          listMax (fun r => (Dense.encRow r).length) q.2.2 + 1) (d := dF) (by omega) (by omega)
      nlinarith
    · have h0L : (encProd (encProd encNat encNat) Dense.encSystem ((0, q.1.2.2.2.1), R)).length ≤
          4 * W + (Dense.encSystem R).length := by
        have h1 : (encProd (encProd encNat encNat) Dense.encSystem ((0, q.1.2.2.2.1), R)).length ≤
            4 * (encNat 0).length + 2 * (encNat q.1.2.2.2.1).length +
              (Dense.encSystem R).length + 3 := by enc_len
        rw [hnat, hnat] at h1; simp only [Nat.size_zero] at h1; omega
      have hp : (R.length + 1) * (Nat.size 0 + q.1.2.2.2.1.size + R.length.size +
          Dense.maxRowWidth R + 1) ^ dS ≤ 10 ^ D * X :=
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right hRlen 1)).trans
          (hmulX (by simp only [Nat.size_zero]; omega) (by omega))
      nlinarith
    · have h0L : (encProd (encProd encNat encNat) Dense.encSystem
          ((q.1.2.2.2.1, q.1.2.2.2.2), R)).length ≤ 6 * W + (Dense.encSystem R).length := by
        have h1 : (encProd (encProd encNat encNat) Dense.encSystem
            ((q.1.2.2.2.1, q.1.2.2.2.2), R)).length ≤
            4 * (encNat q.1.2.2.2.1).length + 2 * (encNat q.1.2.2.2.2).length +
              (Dense.encSystem R).length + 3 := by enc_len
        rw [hnat, hnat] at h1; omega
      have hp : (R.length + 1) * (q.1.2.2.2.1.size + q.1.2.2.2.2.size + R.length.size +
          Dense.maxRowWidth R + 1) ^ dS ≤ 10 ^ D * X :=
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right hRlen 1)).trans
          (hmulX (by omega) (by omega))
      nlinarith
    · have htl : (R.take q.1.2.2.2.1).length ≤ q.2.2.length :=
        (List.length_take_le _ _).trans hRlen
      have htw : Dense.maxRowWidth (R.take q.1.2.2.2.1) ≤ q.1.2.1 :=
        Dense.maxRowWidth_le_of_forall fun r hr =>
          (Dense.length_coeffs_le_maxRowWidth (List.mem_of_mem_take hr)).trans hRW
      have hp : ((R.take q.1.2.2.2.1).length + 1) *
          (Dense.maxRowWidth (R.take q.1.2.2.2.1) + 1) ^ dC ≤ 10 ^ D * X :=
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right htl 1)).trans
          (hmulX (by omega) (by omega))
      nlinarith
    · have := hpowX (a := (encProd encUnary encPath (q.1.2.1, q.2.1)).length + 1) (d := dFree)
        (by omega) (by omega)
      nlinarith
    · have := hpowX (a := (encProd encUnary encPath (q.1.2.2.1, q.2.1)).length + 1) (d := dSub)
        (by omega) (by omega)
      nlinarith
    · have := hpowX (a := (encProd encUnary encPath (q.1.2.2.1, q.2.1)).length + 1) (d := dLe)
        (by omega) (by omega)
      nlinarith
  refine ⟨D, hcomp.mono (100 * (100 ^ dP + 10 ^ D + 20)) (fun q => ?_) (fun q => ?_)⟩
  all_goals
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := haux q
    have hP := hpack_len q
    have hPX : ((encPackIn _).length + 1) ^ dP ≤ 100 ^ dP * ((q.2.2.length + 1) *
        (q.1.2.1 + q.1.2.2.1 + q.1.2.2.2.1.size + q.1.2.2.2.2.size +
          q.2.2.length.size + Dense.maxRowWidth q.2.2 + (encPath q.2.1).length + 1) ^ D) :=
      hP.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have hfr_len : (encList encNat (freeIndices q.1.2.1 q.2.1)).length ≤
        3 * ((q.2.2.length + 1) *
          (q.1.2.1 + q.1.2.2.1 + q.1.2.2.2.1.size + q.1.2.2.2.2.size +
            q.2.2.length.size + Dense.maxRowWidth q.2.2 + (encPath q.2.1).length + 1) ^ D) := by
      have hlen : (freeIndices q.1.2.1 q.2.1).length ≤ q.1.2.1 := by
        unfold freeIndices; exact (List.length_filter_le _ _).trans (by simp)
      have hmem : ∀ i ∈ freeIndices q.1.2.1 q.2.1, (encNat i).length ≤ q.1.2.1 := fun i hi => by
        unfold freeIndices at hi
        exact (length_encNat_le_self i).trans (List.mem_range.mp (List.mem_filter.mp hi).1).le
      have hL := (length_encList_le encNat _ hmem).trans (Nat.mul_le_mul_right _ hlen)
      set W := q.1.2.1 + q.1.2.2.1 + q.1.2.2.2.1.size + q.1.2.2.2.2.size +
        q.2.2.length.size + Dense.maxRowWidth q.2.2 + (encPath q.2.1).length + 1
      have h2D : 2 ≤ D := by omega
      have hW2 : W ^ 2 ≤ W ^ D := Nat.pow_le_pow_right (by omega) h2D
      have h3 : q.1.2.1 * (2 * q.1.2.1 + 1) ≤ 3 * W ^ 2 := by nlinarith
      exact hL.trans (h3.trans (Nat.mul_le_mul_left 3
        (hW2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))))
    dsimp only [Function.comp_apply, juntaFindArg] at h1 h2 h3 h4 h5 h6 h7 hPX hfr_len ⊢
    set E := (encQ q).length
    set W := q.1.2.1 + q.1.2.2.1 + q.1.2.2.2.1.size + q.1.2.2.2.2.size +
      q.2.2.length.size + Dense.maxRowWidth q.2.2 + (encPath q.2.1).length + 1
    set X := (q.2.2.length + 1) * W ^ D
    have hE_le : (encProd (encCfg encP) (encProd encPath Dense.encSystem) q).length = E := rfl
    have hsub1 : (encCfg encP q.1).length ≤ E := by dsimp only [E, encQ]; enc_len
    have hsub2 : (encProd encPath Dense.encSystem q.2).length ≤ E := by dsimp only [E, encQ]; enc_len
    have hsub3 : (encProd encUnary (encProd encUnary (encProd encNat encNat)) q.1.2).length ≤ E := by
      dsimp only [E, encQ, encCfg]; enc_len
    have hsub4 : (encProd encUnary (encProd encNat encNat) q.1.2.2).length ≤ E := by
      dsimp only [E, encQ, encCfg]; enc_len
    have hsub5 : (encProd encNat encNat q.1.2.2.2).length ≤ E := by
      dsimp only [E, encQ, encCfg]; enc_len
    have hC1 : 1 ≤ 100 ^ dP + 10 ^ D + 20 := by omega
    nlinarith

end Cslib.MachineLearning.UniformLearning

