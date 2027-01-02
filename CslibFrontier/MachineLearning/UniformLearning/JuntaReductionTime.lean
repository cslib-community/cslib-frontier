/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XORSAT.DenseSolve
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
public import CslibFrontier.MachineLearning.UniformLearning.JuntaReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListHead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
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

Provides `ComputableInOWithOutput` bounds for the building blocks and full breadth-first
decision-tree learner of `CslibFrontier.MachineLearning.UniformLearning.JuntaReduction`:

* `computableInO_constTest`: single-pass constant-function testing (Exercise 6.31(a)).
* `computableInO_filterRestriction`: single-pass subcube restriction filtering (Exercise 6.31(b)).
* `computableInO_sliceRows`: single-pass sample-block slicing.
* `computableInO_juntaNodeAction`: per-node decision-tree step invoking the relevant-coordinate
  finder `find`.
* `computableInO_juntaTreeNodes`: full breadth-first decision-tree construction across `2^{k+1}-1`
  disjoint sample blocks (Lemma 6.37 and Exercise 6.31(c)).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.4, §6.6, Lemma 6.37 and Exercise 6.31,
  pp. 156, 167–168][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Turing.MultiTapeTM Complexity.XORSAT
open scoped Complexity.XORSAT.Dense

/-- The first component of an `encProd`-encoded pair is no longer than the pair encoding. -/
theorem length_fst_le_encProd {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (a : α) (b : β) : (e₁ a).length ≤ (encProd e₁ e₂ (a, b)).length := by
  rw [length_encProd]; dsimp only; omega

/-- The second component of an `encProd`-encoded pair is no longer than the pair encoding. -/
theorem length_snd_le_encProd {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (a : α) (b : β) : (e₂ b).length ≤ (encProd e₁ e₂ (a, b)).length := by
  rw [length_encProd]; dsimp only; omega

/-- Length bound for `encList` given bounds on list length and per-element encoding length. -/
theorem length_encList_le_mul {α : Type} (enc : α ↪ List Bool) {l : List α} {m b : ℕ}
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

/-- Dropping a prefix of a list cannot increase its `encList`-encoded bit length. -/
theorem length_encList_drop_le {α : Type} (enc : α ↪ List Bool) (k : ℕ) (l : List α) :
    (encList enc (l.drop k)).length ≤ (encList enc l).length := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, encList_cons, List.length_append]
      exact (ih k).trans (Nat.le_add_left _ _)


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

private abbrev encQueue : List (Option PathConstraint) ↪ List Bool :=
  encList (encSilentOption encPath)

/-- Package a `ComputableInPolyTime` witness as a uniform polynomial `ComputableInOWithOutput`
bound `((encA a).length + 1) ^ d`. -/
theorem polyTime_inO {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (h : ComputableInPolyTime f encA encB) :
    ∃ d : ℕ, ComputableInOWithOutput f encA encB
      (fun a => ((encA a).length + 1) ^ d) (fun a => ((encA a).length + 1) ^ d) := by
  obtain ⟨T, S, hTb, hSb, hm⟩ := h.exists_computableInO
  obtain ⟨ct, dt, hT⟩ := hTb.exists_le
  obtain ⟨cs, ds, hS⟩ := hSb.exists_le
  let D := max dt ds
  refine ⟨D, hm.mono (ct + cs + 1) (fun a => ?_) (fun a => ?_)⟩
  · have h1 : T a ≤ ct * ((encA a).length + 1) ^ dt := hT a
    have h2 : ((encA a).length + 1) ^ dt ≤ ((encA a).length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dt ds)
    calc T a ≤ ct * ((encA a).length + 1) ^ dt := h1
      _ ≤ ct * ((encA a).length + 1) ^ D := Nat.mul_le_mul_left ct h2
      _ ≤ (ct + cs + 1) * ((encA a).length + 1) ^ D := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (ct + cs + 1) * (((encA a).length + 1) ^ D + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)
  · have h1 : S a ≤ cs * ((encA a).length + 1) ^ ds := hS a
    have h2 : ((encA a).length + 1) ^ ds ≤ ((encA a).length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dt ds)
    calc S a ≤ cs * ((encA a).length + 1) ^ ds := h1
      _ ≤ cs * ((encA a).length + 1) ^ D := Nat.mul_le_mul_left cs h2
      _ ≤ (ct + cs + 1) * ((encA a).length + 1) ^ D := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (ct + cs + 1) * (((encA a).length + 1) ^ D + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem foldl_max_le {rows : Dense.System} {acc w : ℕ} (hacc : acc ≤ w)
    (h : ∀ r ∈ rows, r.coeffs.length ≤ w) :
    rows.foldl (fun a e => max a e.coeffs.length) acc ≤ w := by
  induction rows generalizing acc with
  | nil => exact hacc
  | cons r rest ih =>
    exact ih (Nat.max_le.mpr ⟨hacc, h r List.mem_cons_self⟩)
      fun r' hr' => h r' (List.mem_cons_of_mem _ hr')

/-- If every row in `rows` has coefficient length at most `w`, then `Dense.maxRowWidth rows ≤ w`. -/
theorem maxRowWidth_le_of_forall {rows : Dense.System} {w : ℕ}
    (h : ∀ r ∈ rows, r.coeffs.length ≤ w) : Dense.maxRowWidth rows ≤ w :=
  foldl_max_le (Nat.zero_le w) h

private theorem length_filterRestriction_le (n : ℕ) (ρ : PathConstraint) (rows : Dense.System) :
    (filterRestriction n ρ rows).length ≤ rows.length := by
  unfold filterRestriction
  induction rows with
  | nil => simp
  | cons r rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega

private theorem maxRowWidth_filterRestriction_le (n : ℕ) (ρ : PathConstraint)
    (rows : Dense.System) :
    Dense.maxRowWidth (filterRestriction n ρ rows) ≤ n := by
  have hmem : ∀ r ∈ filterRestriction n ρ rows, r.coeffs.length ≤ n := by
    intro r hr
    unfold filterRestriction at hr
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hr
    split_ifs at he with hm
    · simp only [List.mem_singleton] at he
      subst he
      simp only [dropByPath, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · simp at he
  exact maxRowWidth_le_of_forall hmem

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

private theorem computableInPolyTime_freeIndices :
    ComputableInPolyTime (fun p : ℕ × PathConstraint => freeIndices p.1 p.2)
      (encProd encUnary encPath) (encList encNat) := by
  have hrange : ComputableInPolyTime (fun p : ℕ × PathConstraint => List.range p.1)
      (encProd encUnary encPath) (encList encNat) :=
    ComputableInPolyTime.range_binary' (ComputableInPolyTime.fst encUnary encPath)
  have hfilt : ComputableInPolyTime
      (fun q : (ℕ × PathConstraint) × ℕ => !q.1.2.any fun pb => pb.1 == q.2)
      (encProd (encProd encUnary encPath) encNat) encBool := by
    unfold encPath; polytime
  exact (ComputableInPolyTime.filterWith (encIn := encProd encUnary encPath)
    (encA := encNat) (encP := encProd encUnary encPath)
    hfilt (ComputableInPolyTime.id' (encIn := encProd encUnary encPath)) hrange).of_enc_eq
    fun p => congrArg (encList encNat) (by unfold freeIndices; rfl)

private def juntaNodePack (p : (Option Bool × Bool) × (List ℕ × Option ℕ)) :
    TreeEntry × Option ℕ :=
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

private abbrev encJuntaNodePackIn :
    ((Option Bool × Bool) × (List ℕ × Option ℕ)) ↪ List Bool :=
  encProd (encProd (encOption encBool) encBool)
    (encProd (encList encNat) (encSilentOption encNat))

private theorem computableInPolyTime_juntaNodePack :
    ComputableInPolyTime juntaNodePack encJuntaNodePackIn
      (encProd encTreeEntry (encOption encNat)) := by
  have hct_some : ComputableInPolyTime
      (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) => p.1.1.isSome)
      encJuntaNodePackIn encBool := by
    unfold encJuntaNodePackIn; polytime
  have hct_val : ComputableInPolyTime
      (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
        (some (p.1.1.getD false, (none : Option ℕ)), (none : Option ℕ)))
      encJuntaNodePackIn (encProd encTreeEntry (encOption encNat)) := by
    unfold encJuntaNodePackIn encTreeEntry; polytime
  have hkle' : ComputableInPolyTime
      (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) => p.1.2)
      encJuntaNodePackIn encBool := by
    unfold encJuntaNodePackIn; polytime
  have hopt_some : ComputableInPolyTime
      (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) => p.2.2.isSome)
      encJuntaNodePackIn encBool :=
    ((ComputableInDegree.isSome (enc := encNat)).inO_one.computableInPolyTime
      .self .self).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hopt_val : ComputableInPolyTime
      (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) => p.2.2.getD 0)
      encJuntaNodePackIn encNat :=
    ((ComputableInDegree.getD (enc₁ := encNat) 0).inO_one.computableInPolyTime
      .self .self).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hget : ComputableInPolyTime
      (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) => p.2.1[p.2.2.getD 0]?)
      encJuntaNodePackIn (encOption encNat) := by
    have hl : ComputableInPolyTime
        (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) => p.2.1)
        encJuntaNodePackIn (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hlen : ComputableInPolyTime
        (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) => p.2.1.length)
        encJuntaNodePackIn encUnary :=
      ((ComputableInOWithOutput.listLengthUnary encNat).computableInPolyTime
        .self .self).comp hl
    have hlt_raw := ComputableInPolyTime.binary_lt' hopt_val
      (ComputableInPolyTime.unary_to_binary.comp hlen)
    have hlt : ComputableInPolyTime
        (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
          decide (p.2.2.getD 0 < p.2.1.length))
        encJuntaNodePackIn encBool :=
      hlt_raw.of_enc_eq fun _ => rfl
    have hclamped : ComputableInPolyTime
        (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
          if p.2.2.getD 0 < p.2.1.length then p.2.2.getD 0 else 0)
        encJuntaNodePackIn encNat :=
      (ComputableInPolyTime.ite' hlt hopt_val (ComputableInPolyTime.const 0)).of_enc_eq
        fun p => by by_cases h : p.2.2.getD 0 < p.2.1.length <;> simp [h]
    have hidxU : ComputableInPolyTime
        (fun p : (Option Bool × Bool) × (List ℕ × Option ℕ) =>
          if p.2.2.getD 0 < p.2.1.length then p.2.2.getD 0 else 0)
        encJuntaNodePackIn encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded hclamped (bound := fun p => p.2.1.length)
        hlen fun p => by split_ifs <;> omega
    have hgetU := ComputableInPolyTime.ite' hlt
      (ComputableInPolyTime.getElem? (encA := encNat) hl hidxU)
      (ComputableInPolyTime.const none)
    exact hgetU.of_enc_eq fun p => congrArg (encOption encNat) (by
      by_cases h : p.2.2.getD 0 < p.2.1.length <;> simp [h])
  have hfinish : ComputableInPolyTime
      (fun o : Option ℕ =>
        if o.isSome then (some (false, some (o.getD 0)), some (o.getD 0))
        else (some (false, (none : Option ℕ)), (none : Option ℕ)))
      (encOption encNat) (encProd encTreeEntry (encOption encNat)) := by
    unfold encTreeEntry; polytime
  have hbranch := ComputableInPolyTime.ite' hct_some hct_val
    (ComputableInPolyTime.ite' hkle' (ComputableInPolyTime.const (some (false, none), none))
      (ComputableInPolyTime.ite' hopt_some (hfinish.comp hget)
        (ComputableInPolyTime.const (some (false, none), none))))
  exact hbranch.of_enc_eq fun p => congrArg (encProd encTreeEntry (encOption encNat)) (by
    rcases p with ⟨⟨ct, b⟩, ⟨fr, oj⟩⟩
    cases ct with
    | some v => rfl
    | none =>
      cases b with
      | true => rfl
      | false =>
        cases oj with
        | none => rfl
        | some j =>
          simp only [juntaNodePack, Function.comp_apply, Option.isSome_none, Option.isSome_some,
            Option.getD_some, Bool.false_eq_true, ↓reduceIte]
          cases fr[j]? <;> rfl)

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
  let W : Q → ℕ := fun q =>
    q.1.2.1 + q.1.2.2.1 + q.1.2.2.2.1.size + q.1.2.2.2.2.size +
      q.2.2.length.size + Dense.maxRowWidth q.2.2 + (encPath q.2.1).length + 1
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
  -- Obtain component complexity bounds
  obtain ⟨dF, hF⟩ := computableInO_filterRestriction
  obtain ⟨dS, hS⟩ := computableInO_sliceRows
  obtain ⟨dC, hC⟩ := computableInO_constTest
  obtain ⟨dFree, hfree_o⟩ := polyTime_inO computableInPolyTime_freeIndices
  have hsub_poly : ComputableInPolyTime (fun p : ℕ × PathConstraint => p.1 - p.2.length)
      (encProd encUnary encPath) encUnary := by polytime
  obtain ⟨dSub, hsub_o⟩ := polyTime_inO hsub_poly
  have hle_poly : ComputableInPolyTime (fun p : ℕ × PathConstraint => decide (p.1 ≤ p.2.length))
      (encProd encUnary encPath) encBool := by polytime
  obtain ⟨dLe, hle_o⟩ := polyTime_inO hle_poly
  obtain ⟨dP, hpack_o⟩ := polyTime_inO computableInPolyTime_juntaNodePack
  let D := max (max (max dF dS) (max dC dFree)) (max (max dSub dLe) (2 * dP + 3)) + 2
  let X : Q → ℕ := fun q => (q.2.2.length + 1) * W q ^ D
  let Bnd : Q → ℕ := fun q => (encQ q).length + X q
  -- Useful arithmetic facts on `W q` and `X q`
  have hW_pos (q : Q) : 1 ≤ W q := by dsimp only [W]; omega
  have hnat (m : ℕ) : (encNat m).length = m.size := by rw [encNat_apply, Nat.size_eq_bits_len]
  have hpowX (q : Q) {a d : ℕ} (ha : a ≤ 10 * W q) (hd : d ≤ D) :
      a ^ d ≤ 10 ^ D * X q := by
    have h1 : a ^ d ≤ 10 ^ D * W q ^ D :=
      (Nat.pow_le_pow_left ha d).trans
        ((Nat.pow_le_pow_right (by have := hW_pos q; omega) hd).trans_eq (Nat.mul_pow _ _ _))
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hmulX (q : Q) {m a d : ℕ} (hm : m ≤ q.2.2.length) (ha : a ≤ 10 * W q) (hd : d ≤ D) :
      (m + 1) * a ^ d ≤ 10 ^ D * X q := by
    have h1 : a ^ d ≤ 10 ^ D * W q ^ D :=
      (Nat.pow_le_pow_left ha d).trans
        ((Nat.pow_le_pow_right (by have := hW_pos q; omega) hd).trans_eq (Nat.mul_pow _ _ _))
    calc (m + 1) * a ^ d
        ≤ (q.2.2.length + 1) * (10 ^ D * W q ^ D) :=
          Nat.mul_le_mul (Nat.add_le_add_right hm 1) h1
      _ = 10 ^ D * X q := by dsimp only [X]; ring
  have hmono (E Xq a b C k : ℕ) (h1 : a ≤ k * E + k * Xq) (h2 : b ≤ C * Xq) :
      a + b ≤ (C + k) * (E + Xq + 1) := by
    have : (C + k) * (E + Xq + 1) = C * E + C * Xq + C + k * E + k * Xq + k := by ring
    omega
  -- Step 1: `R = filterRestriction n ρ B` simplified to `Bnd`
  have hR : ComputableInOWithOutput (fun q : Q => filterRestriction q.1.2.1 q.2.1 q.2.2)
      encQ Dense.encSystem Bnd Bnd := by
    refine ((hF.comp ((hn.prod hρ).prod hB)).of_enc_eq (fun _ => rfl)).mono (10 ^ D + 10)
      (fun q => ?_) (fun q => ?_)
    all_goals
      have hE1 : (encProd encUnary encPath (q.1.2.1, q.2.1)).length ≤
          2 * q.1.2.1 + (encPath q.2.1).length + 1 := by enc_len
      have hlistM : listMax (fun r => (Dense.encRow r).length) q.2.2 ≤
          2 * Dense.maxRowWidth q.2.2 + 2 :=
        listMax_le fun r hr => Dense.length_encRow_le_of_mem hr
      have hEsys : (Dense.encSystem q.2.2).length ≤ (encQ q).length := by
        rcases q with ⟨cfg, ρ, B⟩
        exact (length_snd_le_encProd encPath Dense.encSystem ρ B).trans
          (length_snd_le_encProd (encCfg encP) (encProd encPath Dense.encSystem) cfg (ρ, B))
      have hEss : (encStateStream (encProd encUnary encPath) Dense.encRow
          ((q.1.2.1, q.2.1), q.2.2)).length ≤ 4 * W q + (encQ q).length := by
        have h1 : (encStateStream (encProd encUnary encPath) Dense.encRow
            ((q.1.2.1, q.2.1), q.2.2)).length ≤
            2 * (encProd encUnary encPath (q.1.2.1, q.2.1)).length + 1 +
              (Dense.encSystem q.2.2).length := by
          dsimp only [encStateStream, Dense.encSystem]; enc_len
        dsimp only [W] at *; omega
      have hp := hmulX q le_rfl
        (a := (encProd encUnary encPath (q.1.2.1, q.2.1)).length +
          listMax (fun r => (Dense.encRow r).length) q.2.2 + 1) (d := dF)
        (by dsimp only [W]; omega) (by omega)
      have hW_X : W q ≤ X q :=
        (Nat.le_self_pow (by omega) (W q)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      dsimp only [encQ, Bnd, Function.comp_apply] at hEsys hEss ⊢
      rw [← Nat.add_assoc]
      exact hmono _ _ _ _ (10 ^ D) 10 (by omega) hp
  -- Step 2 & 3: `ct = constTest (R.take m₀)` simplified to `Bnd`
  have hct : ComputableInOWithOutput
      (fun q : Q => constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1))
      encQ (encOption encBool) Bnd Bnd := by
    have hR0 : ComputableInOWithOutput
        (fun q : Q => (filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1)
        encQ Dense.encSystem Bnd Bnd := by
      have hraw := hS.comp
        (((ComputableInOWithOutput.constZero (encIn := encQ) (encMid := encNat) 0).prod hm₀).prod
          hR)
      refine (hraw.of_enc_eq fun q => congrArg Dense.encSystem (by simp)).mono
        (10 ^ D + 20) (fun q => ?_) (fun q => ?_)
      all_goals
        set R := filterRestriction q.1.2.1 q.2.1 q.2.2
        have hRlen : R.length ≤ q.2.2.length := length_filterRestriction_le _ _ _
        have hRW : Dense.maxRowWidth R ≤ q.1.2.1 := maxRowWidth_filterRestriction_le _ _ _
        have hRsz : R.length.size ≤ q.2.2.length.size := Nat.size_le_size hRlen
        have hRenc : (Dense.encSystem R).length ≤ 5 * X q :=
          (length_encSystem_filterRestriction_le _ _ _).trans
            (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _
              ((show q.1.2.1 + 1 ≤ W q by dsimp only [W]; omega).trans
                (Nat.le_self_pow (by omega) (W q)))))
        have h0L : (encProd (encProd encNat encNat) Dense.encSystem ((0, q.1.2.2.2.1), R)).length ≤
            4 * W q + (Dense.encSystem R).length := by
          have h1 : (encProd (encProd encNat encNat) Dense.encSystem
              ((0, q.1.2.2.2.1), R)).length ≤
              4 * (encNat 0).length + 2 * (encNat q.1.2.2.2.1).length +
                (Dense.encSystem R).length + 3 := by enc_len
          rw [hnat, hnat] at h1; simp only [Nat.size_zero] at h1; dsimp only [W]; omega
        have hp := hmulX q hRlen
          (a := Nat.size 0 + q.1.2.2.2.1.size + R.length.size + Dense.maxRowWidth R + 1) (d := dS)
          (by simp only [Nat.size_zero]; dsimp only [W]; omega) (by omega)
        have hW_X : W q ≤ X q :=
          (Nat.le_self_pow (by omega) (W q)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        dsimp only [encQ, Bnd, Function.comp_apply] at *
        rw [← Nat.add_assoc]
        exact hmono _ _ _ _ (10 ^ D) 20 (by omega) hp
    refine (hC.comp hR0).mono (10 ^ D + 10) (fun q => ?_) (fun q => ?_)
    all_goals
      set R := filterRestriction q.1.2.1 q.2.1 q.2.2
      have htl : (R.take q.1.2.2.2.1).length ≤ q.2.2.length :=
        (List.length_take_le' q.1.2.2.2.1 R).trans (length_filterRestriction_le _ _ _)
      have htw : Dense.maxRowWidth (R.take q.1.2.2.2.1) ≤ q.1.2.1 :=
        maxRowWidth_le_of_forall fun r hr =>
          (Dense.length_coeffs_le_maxRowWidth (List.mem_of_mem_take hr)).trans
            (maxRowWidth_filterRestriction_le _ _ _)
      have hp := hmulX q htl (a := Dense.maxRowWidth (R.take q.1.2.2.2.1) + 1) (d := dC)
        (by dsimp only [W]; omega) (by omega)
      dsimp only [encQ, Bnd, Function.comp_apply] at *
      exact hmono _ _ _ _ (10 ^ D) 10 (by omega) hp
  -- Step 4: `R_find = (R.drop m₀).take M_find` simplified to `Bnd`
  have hRfind : ComputableInOWithOutput
      (fun q : Q => ((filterRestriction q.1.2.1 q.2.1 q.2.2).drop q.1.2.2.2.1).take q.1.2.2.2.2)
      encQ Dense.encSystem Bnd Bnd := by
    refine ((hS.comp ((hm₀.prod hM).prod hR)).of_enc_eq fun _ => rfl).mono
      (10 ^ D + 20) (fun q => ?_) (fun q => ?_)
    all_goals
      set R := filterRestriction q.1.2.1 q.2.1 q.2.2
      have hRlen : R.length ≤ q.2.2.length := length_filterRestriction_le _ _ _
      have hRW : Dense.maxRowWidth R ≤ q.1.2.1 := maxRowWidth_filterRestriction_le _ _ _
      have hRsz : R.length.size ≤ q.2.2.length.size := Nat.size_le_size hRlen
      have hRenc : (Dense.encSystem R).length ≤ 5 * X q :=
        (length_encSystem_filterRestriction_le _ _ _).trans
          (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _
            ((show q.1.2.1 + 1 ≤ W q by dsimp only [W]; omega).trans
              (Nat.le_self_pow (by omega) (W q)))))
      have h0L : (encProd (encProd encNat encNat) Dense.encSystem
          ((q.1.2.2.2.1, q.1.2.2.2.2), R)).length ≤ 6 * W q + (Dense.encSystem R).length := by
        have h1 : (encProd (encProd encNat encNat) Dense.encSystem
            ((q.1.2.2.2.1, q.1.2.2.2.2), R)).length ≤
            4 * (encNat q.1.2.2.2.1).length + 2 * (encNat q.1.2.2.2.2).length +
              (Dense.encSystem R).length + 3 := by enc_len
        rw [hnat, hnat] at h1; dsimp only [W]; omega
      have hp := hmulX q hRlen
        (a := q.1.2.2.2.1.size + q.1.2.2.2.2.size + R.length.size + Dense.maxRowWidth R + 1)
        (d := dS) (by dsimp only [W]; omega) (by omega)
      have hW_X : W q ≤ X q :=
        (Nat.le_self_pow (by omega) (W q)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      dsimp only [encQ, Bnd, Function.comp_apply] at *
      rw [← Nat.add_assoc]
      exact hmono _ _ _ _ (10 ^ D) 20 (by omega) hp
  -- Step 5: `free`, `n'`, `k'`, `k ≤ ρ.length` simplified to `Bnd`
  have hfree : ComputableInOWithOutput (fun q : Q => freeIndices q.1.2.1 q.2.1)
      encQ (encList encNat) Bnd Bnd := by
    refine ((hfree_o.comp (hn.prod hρ)).of_enc_eq fun _ => rfl).mono (10 ^ D + 10)
      (fun q => ?_) (fun q => ?_)
    all_goals
      have hE1 : (encProd encUnary encPath (q.1.2.1, q.2.1)).length ≤
          2 * q.1.2.1 + (encPath q.2.1).length + 1 := by enc_len
      have hp := hpowX q (a := (encProd encUnary encPath (q.1.2.1, q.2.1)).length + 1)
        (d := dFree) (by dsimp only [W]; omega) (by omega)
      dsimp only [encQ, Bnd, Function.comp_apply] at *
      exact hmono _ _ _ _ (10 ^ D) 10 (by omega) hp
  have hn' : ComputableInOWithOutput (fun q : Q => (freeIndices q.1.2.1 q.2.1).length)
      encQ encUnary Bnd Bnd :=
    ((ComputableInOWithOutput.listLengthUnary encNat).comp_linear hfree).of_enc_eq fun _ => rfl
  have hk' : ComputableInOWithOutput (fun q : Q => q.1.2.2.1 - q.2.1.length)
      encQ encUnary Bnd Bnd := by
    refine ((hsub_o.comp (hk.prod hρ)).of_enc_eq fun _ => rfl).mono (10 ^ D + 10)
      (fun q => ?_) (fun q => ?_)
    all_goals
      have hE2 : (encProd encUnary encPath (q.1.2.2.1, q.2.1)).length ≤
          2 * q.1.2.2.1 + (encPath q.2.1).length + 1 := by enc_len
      have hp := hpowX q (a := (encProd encUnary encPath (q.1.2.2.1, q.2.1)).length + 1)
        (d := dSub) (by dsimp only [W]; omega) (by omega)
      dsimp only [encQ, Bnd, Function.comp_apply] at *
      exact hmono _ _ _ _ (10 ^ D) 10 (by omega) hp
  have hkle : ComputableInOWithOutput (fun q : Q => decide (q.1.2.2.1 ≤ q.2.1.length))
      encQ encBool Bnd Bnd := by
    refine ((hle_o.comp (hk.prod hρ)).of_enc_eq fun _ => rfl).mono (10 ^ D + 10)
      (fun q => ?_) (fun q => ?_)
    all_goals
      have hE2 : (encProd encUnary encPath (q.1.2.2.1, q.2.1)).length ≤
          2 * q.1.2.2.1 + (encPath q.2.1).length + 1 := by enc_len
      have hp := hpowX q (a := (encProd encUnary encPath (q.1.2.2.1, q.2.1)).length + 1)
        (d := dLe) (by dsimp only [W]; omega) (by omega)
      dsimp only [encQ, Bnd, Function.comp_apply] at *
      exact hmono _ _ _ _ (10 ^ D) 10 (by omega) hp
  -- Step 6: `find (juntaFindArg cfg ρ B)`
  have hfind_call : ComputableInOWithOutput (fun q : Q => find (juntaFindArg q.1 q.2.1 q.2.2))
      encQ (encSilentOption encNat)
      (fun q => Bnd q + T_find (juntaFindArg q.1 q.2.1 q.2.2))
      (fun q => Bnd q + S_find (juntaFindArg q.1 q.2.1 q.2.2)) := by
    refine ((hfind.comp (hparam.prod (hn'.prod (hk'.prod hRfind)))).of_enc_eq
      fun q => congrArg (encSilentOption encNat) rfl).mono 10 (fun q => ?_) (fun q => ?_)
    all_goals
      rcases q with ⟨⟨param, n, k, m₀, M_find⟩, ρ, B⟩
      dsimp only [encQ, Bnd, Function.comp_apply, juntaFindArg]
      omega
  -- Step 7: Assemble via `juntaNodePack`
  have hcomp := (hpack_o.comp ((hct.prod hkle).prod (hfree.prod hfind_call))).of_enc_eq
    (g := fun q : Q => juntaNodeAction find q.1 q.2.1 q.2.2) fun q => by
      apply congrArg (encProd encTreeEntry (encOption encNat))
      rcases q with ⟨⟨param, n, k, m₀, M_find⟩, ρ, B⟩
      dsimp only [juntaNodePack, juntaNodeAction, juntaFindArg, Function.comp_apply]
      cases constTest ((filterRestriction n ρ B).take m₀) with
      | some b => rfl
      | none =>
        by_cases h : k ≤ ρ.length
        · simp [h]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          rfl
  refine ⟨D, hcomp.mono (100 ^ dP + 20) (fun q => ?_) (fun q => ?_)⟩
  all_goals
    have hctL : (encOption encBool
        (constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1))).length ≤ 4 := by
      cases constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1) with
      | none => enc_len
      | some b => cases b <;> enc_len
    have hfrL : (encList encNat (freeIndices q.1.2.1 q.2.1)).length ≤
        q.1.2.1 * (2 * q.1.2.1 + 1) := by
      have hlen : (freeIndices q.1.2.1 q.2.1).length ≤ q.1.2.1 := by
        unfold freeIndices; exact (List.length_filter_le _ _).trans (by simp)
      have hmem : ∀ i ∈ freeIndices q.1.2.1 q.2.1, (encNat i).length ≤ q.1.2.1 := fun i hi => by
        unfold freeIndices at hi
        exact (length_encNat_le_self i).trans (List.mem_range.mp (List.mem_filter.mp hi).1).le
      exact (length_encList_le encNat _ hmem).trans (Nat.mul_le_mul_right _ hlen)
    have hoptL : (encSilentOption encNat (find (juntaFindArg q.1 q.2.1 q.2.2))).length ≤
        q.1.2.1 + 2 := by
      cases hf : find (juntaFindArg q.1 q.2.1 q.2.2) with
      | none => enc_len
      | some j =>
        have hlt : j < (freeIndices q.1.2.1 q.2.1).length := hfind_lt _ j hf
        have hfl : (freeIndices q.1.2.1 q.2.1).length ≤ q.1.2.1 := by
          unfold freeIndices; exact (List.length_filter_le _ _).trans (by simp)
        have hj : (encNat j).length ≤ q.1.2.1 := (length_encNat_le_self j).trans (by omega)
        have hlen_opt : (encSilentOption encNat (some j)).length ≤ (encNat j).length + 1 := by
          enc_len
        omega
    have hprodL : (encJuntaNodePackIn ((constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take
          q.1.2.2.2.1), decide (q.1.2.2.1 ≤ q.2.1.length)),
          (freeIndices q.1.2.1 q.2.1, find (juntaFindArg q.1 q.2.1 q.2.2)))).length + 1 ≤
        100 * W q ^ 2 := by
      have h1 : (encJuntaNodePackIn ((constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take
            q.1.2.2.2.1), decide (q.1.2.2.1 ≤ q.2.1.length)),
            (freeIndices q.1.2.1 q.2.1, find (juntaFindArg q.1 q.2.1 q.2.2)))).length ≤
          4 * (encOption encBool
            (constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take q.1.2.2.2.1))).length +
          2 * (encBool (decide (q.1.2.2.1 ≤ q.2.1.length))).length +
          2 * (encList encNat (freeIndices q.1.2.1 q.2.1)).length +
          (encSilentOption encNat (find (juntaFindArg q.1 q.2.1 q.2.2))).length + 5 := by
        unfold encJuntaNodePackIn; enc_len
      have hbL : (encBool (decide (q.1.2.2.1 ≤ q.2.1.length))).length = 1 := by enc_len
      have hW1 : q.1.2.1 ≤ W q := by dsimp only [W]; omega
      have hWpos : 1 ≤ W q := hW_pos q
      have hWsq : q.1.2.1 * (2 * q.1.2.1 + 1) ≤ 3 * W q ^ 2 := by nlinarith
      have hW2 : W q ≤ W q ^ 2 := Nat.le_self_pow (by decide) (W q)
      have h1W : 1 ≤ W q ^ 2 := Nat.one_le_pow 2 (W q) hWpos
      omega
    have hPX : ((encJuntaNodePackIn ((constTest ((filterRestriction q.1.2.1 q.2.1 q.2.2).take
          q.1.2.2.2.1), decide (q.1.2.2.1 ≤ q.2.1.length)),
          (freeIndices q.1.2.1 q.2.1, find (juntaFindArg q.1 q.2.1 q.2.2)))).length + 1) ^ dP ≤
        100 ^ dP * X q := by
      have h1 := (Nat.pow_le_pow_left hprodL dP).trans_eq (by rw [Nat.mul_pow, ← pow_mul])
      exact h1.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right (hW_pos q) (by omega : 2 * dP ≤ D)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
    dsimp only [Bnd, X, W, encQ, Function.comp_apply] at hPX ⊢
    have hstep (E Xq F P C : ℕ) (hP : P ≤ C * Xq) :
        E + Xq + (E + Xq) + (E + Xq + (E + Xq + F)) + P ≤ (C + 20) * (E + Xq + F + 1) := by
      have : (C + 20) * (E + Xq + F + 1) =
          C * E + C * Xq + C * F + C + 20 * E + 20 * Xq + 20 * F + 20 := by ring
      omega
    exact hstep _ _ _ _ _ hPX

private def bfsFoldStep {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (acc : List (Option PathConstraint) × List TreeEntry)
    (B : Dense.System) : List (Option PathConstraint) × List TreeEntry :=
  let res := bfsStep find cfg acc.1 B
  (res.1, res.2 :: acc.2)

private abbrev encAcc : (List (Option PathConstraint) × List TreeEntry) ↪ List Bool :=
  encProd encQueue (encList encTreeEntry)

private def juntaChildren (p : PathConstraint × Option ℕ) : List (Option PathConstraint) :=
  if p.2.isSome then
    [some ((p.2.getD 0, false) :: p.1), some ((p.2.getD 0, true) :: p.1)]
  else [none, none]

private theorem computableInPolyTime_juntaChildren :
    ComputableInPolyTime juntaChildren (encProd encPath (encOption encNat)) encQueue := by
  unfold juntaChildren encQueue encPath
  polytime

private theorem juntaNodeAction_bounds {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (ρ : PathConstraint) (B : Dense.System) :
    (∀ i, (juntaNodeAction find cfg ρ B).2 = some i → ρ.length < cfg.2.2.1 ∧ i < cfg.2.1) ∧
    (∀ b i, (juntaNodeAction find cfg ρ B).1 = some (b, some i) → i < cfg.2.1) := by
  rcases cfg with ⟨param, n, k, m₀, M_find⟩
  dsimp only [juntaNodeAction]
  split
  · simp
  · by_cases hk : k ≤ ρ.length
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      split
      · simp
      · rename_i j _
        split
        · simp
        · rename_i i hget
          have hi_mem : i ∈ freeIndices n ρ := List.mem_of_getElem? hget
          have hi_lt : i < n := List.mem_range.mp (List.mem_filter.mp hi_mem).1
          constructor
          · intro i' hi'
            simp only [Option.some.injEq] at hi'
            exact hi' ▸ ⟨by omega, hi_lt⟩
          · intro b i' hi'
            simp only [Option.some.injEq, Prod.mk.injEq] at hi'
            exact hi'.2 ▸ hi_lt

private theorem computableInO_bfsFoldStep {π : Type} {encP : π ↪ List Bool}
    {find : π × ℕ × ℕ × Dense.System → Option ℕ}
    {T_find S_find : π × ℕ × ℕ × Dense.System → ℕ}
    (hfind : ComputableInOWithOutput find (encFindInput encP) (encSilentOption encNat)
      T_find S_find)
    (hfind_lt : ∀ q j, find q = some j → j < q.2.1) :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun s : ((π × ℕ × ℕ × ℕ × ℕ) × (List (Option PathConstraint) × List TreeEntry)) ×
          Dense.System =>
        bfsFoldStep find s.1.1 s.1.2 s.2)
      (encProd (encProd (encCfg encP) encAcc) Dense.encSystem) encAcc
      (fun s =>
        (encProd (encProd (encCfg encP) encAcc) Dense.encSystem s).length +
        match s.1.2.1 with
        | some ρ :: _ =>
          (s.2.length + 1) *
            (s.1.1.2.1 + s.1.1.2.2.1 + s.1.1.2.2.2.1.size + s.1.1.2.2.2.2.size +
              s.2.length.size + Dense.maxRowWidth s.2 + (encPath ρ).length + 1) ^ D +
            T_find (juntaFindArg s.1.1 ρ s.2)
        | _ => 0)
      (fun s =>
        (encProd (encProd (encCfg encP) encAcc) Dense.encSystem s).length +
        match s.1.2.1 with
        | some ρ :: _ =>
          (s.2.length + 1) *
            (s.1.1.2.1 + s.1.1.2.2.1 + s.1.1.2.2.2.1.size + s.1.1.2.2.2.2.size +
              s.2.length.size + Dense.maxRowWidth s.2 + (encPath ρ).length + 1) ^ D +
            S_find (juntaFindArg s.1.1 ρ s.2)
        | _ => 0) := by
  let S := ((π × ℕ × ℕ × ℕ × ℕ) × (List (Option PathConstraint) × List TreeEntry)) × Dense.System
  let encS : S ↪ List Bool := encProd (encProd (encCfg encP) encAcc) Dense.encSystem
  obtain ⟨dAct, hAct⟩ := computableInO_juntaNodeAction hfind hfind_lt
  obtain ⟨dCh, hCh⟩ := polyTime_inO computableInPolyTime_juntaChildren
  let D := max dAct dCh + 2
  -- Outer head of queue `q.head?`
  have hst := ComputableInOWithOutput.fst (encProd (encCfg encP) encAcc) Dense.encSystem
  have hacc := (ComputableInOWithOutput.snd (encCfg encP) encAcc).comp_linear hst
  have hq := (ComputableInOWithOutput.fst encQueue (encList encTreeEntry)).comp_linear hacc
  have hout := (ComputableInOWithOutput.snd encQueue (encList encTreeEntry)).comp_linear hacc
  have hhead := (ComputableInOWithOutput.head? (encB := encSilentOption encPath)).comp hq
  -- Empty-queue branch: `([], none :: out)`
  have hnil : ComputableInOWithOutput
      (fun s : S => (([] : List (Option PathConstraint)), (none : TreeEntry) :: s.1.2.2))
      encS encAcc (fun s => (encS s).length) (fun s => (encS s).length) := by
    have hcons := (ComputableInDegree.cons encTreeEntry).inO_one.comp
      ((ComputableInOWithOutput.constZero (encIn := encS) (none : TreeEntry)).prod hout)
    refine (((ComputableInOWithOutput.constZero (encIn := encS) (encMid := encQueue) []).prod
      hcons).of_enc_eq fun _ => rfl).mono 8 (fun s => ?_) (fun s => ?_)
    all_goals
      have h1 : (encList encTreeEntry s.1.2.2).length ≤ (encS s).length := by
        rcases s with ⟨⟨cfg, q, out⟩, B⟩
        exact (length_snd_le_encProd encQueue (encList encTreeEntry) q out).trans
          ((length_snd_le_encProd (encCfg encP) encAcc cfg (q, out)).trans
            (length_fst_le_encProd (encProd (encCfg encP) encAcc) Dense.encSystem (cfg, q, out) B))
      have h2 : (encProd encTreeEntry (encList encTreeEntry) (none, s.1.2.2)).length =
          2 * (encTreeEntry none).length + 1 + (encList encTreeEntry s.1.2.2).length := by
        rw [length_encProd]
      have h3 : (encTreeEntry none).length ≤ 2 := by dsimp only [encTreeEntry]; enc_len
      dsimp only [encS, Function.comp_apply] at *
      omega
  -- Nonempty-queue branch: receives `(s, optρ)`
  let S1 := S × Option PathConstraint
  let encS1 : S1 ↪ List Bool := encProd encS (encSilentOption encPath)
  have hs1 := ComputableInOWithOutput.fst encS (encSilentOption encPath)
  have hoptρ := ComputableInOWithOutput.snd encS (encSilentOption encPath)
  -- Sub-branch `optρ = none`: `(s.1.2.1.tail ++ [none, none], none :: s.1.2.2)`
  have hnone_sub : ComputableInOWithOutput
      (fun p : S1 => (p.1.1.2.1.tail ++ [none, none], (none : TreeEntry) :: p.1.1.2.2))
      encS1 encAcc (fun p => (encS1 p).length) (fun p => (encS1 p).length) := by
    have hq1 := hq.comp_linear hs1
    have hout1 := hout.comp_linear hs1
    have hqt := (ComputableInDegree.listTail (encSilentOption encPath)).inO_one.comp_linear hq1
    have happ := (ComputableInDegree.listAppend (encSilentOption encPath)).inO_one.comp
      (hqt.prod (ComputableInOWithOutput.constZero (encIn := encS1) (encMid := encQueue)
        [none, none]))
    have hcons := (ComputableInDegree.cons encTreeEntry).inO_one.comp
      ((ComputableInOWithOutput.constZero (encIn := encS1) (none : TreeEntry)).prod hout1)
    refine ((happ.prod hcons).of_enc_eq fun _ => rfl).mono 20 (fun p => ?_) (fun p => ?_)
    all_goals
      have hq_le : (encQueue p.1.1.2.1).length ≤ (encS1 p).length := by
        rcases p with ⟨⟨⟨cfg, q, out⟩, B⟩, opt⟩
        exact (length_fst_le_encProd encQueue (encList encTreeEntry) q out).trans
          ((length_snd_le_encProd (encCfg encP) encAcc cfg (q, out)).trans
            ((length_fst_le_encProd (encProd (encCfg encP) encAcc) Dense.encSystem
              (cfg, q, out) B).trans
              (length_fst_le_encProd encS (encSilentOption encPath) ((cfg, q, out), B) opt)))
      have ho_le : (encList encTreeEntry p.1.1.2.2).length ≤ (encS1 p).length := by
        rcases p with ⟨⟨⟨cfg, q, out⟩, B⟩, opt⟩
        exact (length_snd_le_encProd encQueue (encList encTreeEntry) q out).trans
          ((length_snd_le_encProd (encCfg encP) encAcc cfg (q, out)).trans
            ((length_fst_le_encProd (encProd (encCfg encP) encAcc) Dense.encSystem
              (cfg, q, out) B).trans
              (length_fst_le_encProd encS (encSilentOption encPath) ((cfg, q, out), B) opt)))
      have ht_le : (encQueue p.1.1.2.1.tail).length ≤ (encQueue p.1.1.2.1).length := by
        cases p.1.1.2.1 with
        | nil => simp
        | cons a t =>
          dsimp only [encQueue, List.tail_cons]
          rw [encList_cons, List.length_append]
          omega
      have hnn : (encQueue ([none, none] : List (Option PathConstraint))).length ≤ 10 := by
        dsimp only [encQueue]; enc_len
      have h1 : (encProd encQueue encQueue (p.1.1.2.1.tail, [none, none])).length =
          2 * (encQueue p.1.1.2.1.tail).length + 1 + (encQueue [none, none]).length := by
        rw [length_encProd]
      have h2 : (encProd encTreeEntry (encList encTreeEntry) (none, p.1.1.2.2)).length =
          2 * (encTreeEntry none).length + 1 + (encList encTreeEntry p.1.1.2.2).length := by
        rw [length_encProd]
      have h3 : (encTreeEntry none).length ≤ 2 := by dsimp only [encTreeEntry]; enc_len
      dsimp only [encS1, encQueue, Function.comp_apply] at *
      omega
  -- Sub-branch `optρ = some ρ`: receives `((s, optρ), ρ)`
  let S2 := S1 × PathConstraint
  let encS2 : S2 ↪ List Bool := encProd encS1 encPath
  have hs2 := hs1.comp_linear (ComputableInOWithOutput.fst encS1 encPath)
  have hρ2 := ComputableInOWithOutput.snd encS1 encPath
  have hcfg2 := ((ComputableInOWithOutput.fst (encCfg encP) encAcc).comp_linear hst).comp_linear hs2
  have hB2 :=
    (ComputableInOWithOutput.snd (encProd (encCfg encP) encAcc) Dense.encSystem).comp_linear hs2
  have hq2 := hq.comp_linear hs2
  have hout2 := hout.comp_linear hs2
  have hact2 := hAct.comp (hcfg2.prod (hρ2.prod hB2))
  have he2 := (ComputableInOWithOutput.fst encTreeEntry (encOption encNat)).comp_linear hact2
  have hoi2 := (ComputableInOWithOutput.snd encTreeEntry (encOption encNat)).comp_linear hact2
  have hch2 := hCh.comp (hρ2.prod hoi2)
  have hqt2 := (ComputableInDegree.listTail (encSilentOption encPath)).inO_one.comp_linear hq2
  have hnewq2 := (ComputableInDegree.listAppend (encSilentOption encPath)).inO_one.comp
    (hqt2.prod hch2)
  have hnewo2 := (ComputableInDegree.cons encTreeEntry).inO_one.comp (he2.prod hout2)
  have hsome_sub : ComputableInOWithOutput
      (fun p : S2 =>
        let res := juntaNodeAction find p.1.1.1.1 p.2 p.1.1.2
        (p.1.1.1.2.1.tail ++ juntaChildren (p.2, res.2), res.1 :: p.1.1.1.2.2))
      encS2 encAcc
      (fun p => (encS2 p).length +
        (p.1.1.2.length + 1) *
          (p.1.1.1.1.2.1 + p.1.1.1.1.2.2.1 + p.1.1.1.1.2.2.2.1.size + p.1.1.1.1.2.2.2.2.size +
            p.1.1.2.length.size + Dense.maxRowWidth p.1.1.2 + (encPath p.2).length + 1) ^ D +
        T_find (juntaFindArg p.1.1.1.1 p.2 p.1.1.2))
      (fun p => (encS2 p).length +
        (p.1.1.2.length + 1) *
          (p.1.1.1.1.2.1 + p.1.1.1.1.2.2.1 + p.1.1.1.1.2.2.2.1.size + p.1.1.1.1.2.2.2.2.size +
            p.1.1.2.length.size + Dense.maxRowWidth p.1.1.2 + (encPath p.2).length + 1) ^ D +
        S_find (juntaFindArg p.1.1.1.1 p.2 p.1.1.2)) := by
    refine ((hnewq2.prod hnewo2).of_enc_eq fun _ => rfl).mono (10 ^ D + 150)
      (fun p => ?_) (fun p => ?_)
    all_goals
      rcases p with ⟨⟨⟨⟨cfg, q, out⟩, B⟩, opt⟩, ρ⟩
      set E := (encS2 ((((cfg, q, out), B), opt), ρ)).length
      set W := cfg.2.1 + cfg.2.2.1 + cfg.2.2.2.1.size + cfg.2.2.2.2.size +
        B.length.size + Dense.maxRowWidth B + (encPath ρ).length + 1
      set X := (B.length + 1) * W ^ D
      have hWpos : 1 ≤ W := by dsimp only [W]; omega
      have hE_S : (encS ((cfg, q, out), B)).length ≤ E :=
        (length_fst_le_encProd encS (encSilentOption encPath) ((cfg, q, out), B) opt).trans
          (length_fst_le_encProd encS1 encPath (((cfg, q, out), B), opt) ρ)
      have hE_cfg : (encCfg encP cfg).length ≤ E :=
        (length_fst_le_encProd (encCfg encP) encAcc cfg (q, out)).trans
          ((length_fst_le_encProd (encProd (encCfg encP) encAcc) Dense.encSystem
            (cfg, q, out) B).trans hE_S)
      have hE_B : (Dense.encSystem B).length ≤ E :=
        (length_snd_le_encProd (encProd (encCfg encP) encAcc) Dense.encSystem
          (cfg, q, out) B).trans hE_S
      have hE_ρ : (encPath ρ).length ≤ E :=
        length_snd_le_encProd encS1 encPath (((cfg, q, out), B), opt) ρ
      have hE_q : (encQueue q).length ≤ E :=
        (length_fst_le_encProd encQueue (encList encTreeEntry) q out).trans
          ((length_snd_le_encProd (encCfg encP) encAcc cfg (q, out)).trans
            ((length_fst_le_encProd (encProd (encCfg encP) encAcc) Dense.encSystem
              (cfg, q, out) B).trans hE_S))
      have hE_out : (encList encTreeEntry out).length ≤ E :=
        (length_snd_le_encProd encQueue (encList encTreeEntry) q out).trans
          ((length_snd_le_encProd (encCfg encP) encAcc cfg (q, out)).trans
            ((length_fst_le_encProd (encProd (encCfg encP) encAcc) Dense.encSystem
              (cfg, q, out) B).trans hE_S))
      have hE_actIn : (encProd (encCfg encP) (encProd encPath Dense.encSystem) (cfg, ρ, B)).length ≤
          5 * E + 3 := by
        have h1 := length_encProd (encCfg encP) (encProd encPath Dense.encSystem) (cfg, ρ, B)
        have h2 := length_encProd encPath Dense.encSystem (ρ, B)
        dsimp only at h1 h2
        omega
      have hbnds := juntaNodeAction_bounds find cfg ρ B
      have hoptL : (encOption encNat (juntaNodeAction find cfg ρ B).2).length ≤ cfg.2.1 + 2 := by
        cases h2 : (juntaNodeAction find cfg ρ B).2 with
        | none => enc_len
        | some i =>
          have hi : i < cfg.2.1 := (hbnds.1 i h2).2
          have hni : (encNat i).length ≤ cfg.2.1 := (length_encNat_le_self i).trans hi.le
          have hl : (encOption encNat (some i)).length ≤ (encNat i).length + 1 := by enc_len
          omega
      have heL : (encTreeEntry (juntaNodeAction find cfg ρ B).1).length ≤ 2 * cfg.2.1 + 10 := by
        cases h1 : (juntaNodeAction find cfg ρ B).1 with
        | none => dsimp only [encTreeEntry]; enc_len
        | some p =>
          rcases p with ⟨b, oi⟩
          cases oi with
          | none => dsimp only [encTreeEntry]; cases b <;> enc_len
          | some i =>
            have hi : i < cfg.2.1 := hbnds.2 b i h1
            have hni : (encNat i).length ≤ cfg.2.1 := (length_encNat_le_self i).trans hi.le
            have hl : (encTreeEntry (some (b, some i))).length ≤ (encNat i).length + 6 := by
              dsimp only [encTreeEntry]; cases b <;> enc_len
            omega
      have hchIn : (encProd encPath (encOption encNat)
          (ρ, (juntaNodeAction find cfg ρ B).2)).length + 1 ≤ 4 * W := by
        rw [length_encProd]; dsimp only [W]; omega
      have hchOut : (encQueue (juntaChildren (ρ, (juntaNodeAction find cfg ρ B).2))).length ≤
          50 * W := by
        dsimp only [juntaChildren]
        cases h2 : (juntaNodeAction find cfg ρ B).2 with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          have : (encQueue [none, none]).length ≤ 10 := by dsimp only [encQueue]; enc_len
          omega
        | some i =>
          have hi : i < cfg.2.1 := (hbnds.1 i h2).2
          have hni : (encNat i).length ≤ cfg.2.1 := (length_encNat_le_self i).trans hi.le
          simp only [Option.isSome_some, Option.getD_some, ↓reduceIte]
          have hpair : ∀ b : Bool, (encProd encNat encBool (i, b)).length ≤ 2 * cfg.2.1 + 2 := by
            intro b; rw [length_encProd]; dsimp only; have : (encBool b).length = 1 := by enc_len
            omega
          have hcons : ∀ b : Bool, (encPath ((i, b) :: ρ)).length ≤
              4 * cfg.2.1 + (encPath ρ).length + 5 := by
            intro b
            dsimp only [encPath]
            rw [encList_cons, List.length_append, length_delimit]
            have := hpair b
            omega
          have hqlen : (encQueue [some ((i, false) :: ρ), some ((i, true) :: ρ)]).length ≤
              2 * ((encPath ((i, false) :: ρ)).length + 1) + 1 +
              (2 * ((encPath ((i, true) :: ρ)).length + 1) + 1) := by
            dsimp only [encQueue]
            rw [encList_cons, encList_cons, encList_nil, List.append_nil, List.length_append,
              length_delimit, length_delimit]
            have h1 : (encSilentOption encPath (some ((i, false) :: ρ))).length ≤
                (encPath ((i, false) :: ρ)).length + 1 := by enc_len
            have h2' : (encSilentOption encPath (some ((i, true) :: ρ))).length ≤
                (encPath ((i, true) :: ρ)).length + 1 := by enc_len
            omega
          have hcf := hcons false
          have hct' := hcons true
          dsimp only [W] at *; omega
      have hqt_le : (encQueue q.tail).length ≤ E := by
        have : (encQueue q.tail).length ≤ (encQueue q).length := by
          cases q with
          | nil => simp
          | cons a t =>
            dsimp only [encQueue, List.tail_cons]
            rw [encList_cons, List.length_append]
            omega
        omega
      have happIn : (encProd encQueue encQueue
          (q.tail, juntaChildren (ρ, (juntaNodeAction find cfg ρ B).2))).length ≤
          2 * E + 50 * W + 1 := by
        rw [length_encProd]; dsimp only; omega
      have hconsIn : (encProd encTreeEntry (encList encTreeEntry)
          ((juntaNodeAction find cfg ρ B).1, out)).length ≤ 4 * W + E + 20 := by
        rw [length_encProd]; dsimp only [W] at *; omega
      have hactPow : (B.length + 1) * W ^ dAct ≤ X :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hWpos (by omega : dAct ≤ D))
      have hchPow : ((encProd encPath (encOption encNat)
          (ρ, (juntaNodeAction find cfg ρ B).2)).length + 1) ^ dCh ≤ 10 ^ D * X := by
        have h1 : ((encProd encPath (encOption encNat)
            (ρ, (juntaNodeAction find cfg ρ B).2)).length + 1) ^ dCh ≤ 10 ^ D * W ^ D :=
          (Nat.pow_le_pow_left (by omega : _ ≤ 10 * W) dCh).trans
            ((Nat.pow_le_pow_right (by omega) (by omega : dCh ≤ D)).trans_eq (Nat.mul_pow _ _ _))
        exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      have hW_X : W ≤ X :=
        (Nat.le_self_pow (by omega) W).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      dsimp only [Function.comp_apply] at *
      have hstep (F P1 P2 C : ℕ) (h1 : P1 ≤ 150 * E + 150 * X + 10 * F + 150) (h2 : P2 ≤ C * X) :
          P1 + P2 ≤ (C + 150) * (E + X + F + 1) := by
        have : (C + 150) * (E + X + F + 1) =
            C * E + C * X + C * F + C + 150 * E + 150 * X + 150 * F + 150 := by ring
        omega
      -- Collect all non-`hchPow` terms into `P1`
      have h1 (F : ℕ) :
          (E + (E + ((E + (E + (E + ((encProd (encCfg encP) (encProd encPath Dense.encSystem)
            (cfg, ρ, B)).length + (B.length + 1) * W ^ dAct + F)))) +
            (encProd encQueue encQueue
              (q.tail, juntaChildren (ρ, (juntaNodeAction find cfg ρ B).2))).length))) +
            ((E + (E + (E + ((encProd (encCfg encP) (encProd encPath Dense.encSystem)
              (cfg, ρ, B)).length + (B.length + 1) * W ^ dAct + F)))) + E +
              (encProd encTreeEntry (encList encTreeEntry)
                ((juntaNodeAction find cfg ρ B).1, out)).length) ≤
          150 * E + 150 * X + 10 * F + 150 := by omega
      have hfin (F : ℕ) := hstep F _ _ (10 ^ D) (h1 F) hchPow
      have hfinT := hfin (T_find (juntaFindArg cfg ρ B))
      have hfinS := hfin (S_find (juntaFindArg cfg ρ B))
      dsimp only [W, encS2, encQueue] at *
      omega
  -- Combine inner and outer `optionElimWithInput`
  have hinner := ComputableInOWithOutput.optionElimWithInput
    (body := fun (p1 : S1) (ρ : PathConstraint) =>
      let res := juntaNodeAction find p1.1.1.1 ρ p1.1.2
      (p1.1.1.2.1.tail ++ juntaChildren (ρ, res.2), res.1 :: p1.1.1.2.2))
    hoptρ hnone_sub hsome_sub
  have houter := ComputableInOWithOutput.optionElimWithInput
    (body := fun (s : S) (opt : Option PathConstraint) =>
      opt.elim (s.1.2.1.tail ++ [none, none], (none : TreeEntry) :: s.1.2.2)
        (fun ρ =>
          let res := juntaNodeAction find s.1.1 ρ s.2
          (s.1.2.1.tail ++ juntaChildren (ρ, res.2), res.1 :: s.1.2.2)))
    hhead hnil hinner
  refine ⟨D, (houter.of_enc_eq fun s => congrArg encAcc ?_).mono 40 (fun s => ?_) (fun s => ?_)⟩
  · rcases s with ⟨⟨cfg, q, out⟩, B⟩
    cases q with
    | nil => rfl
    | cons opt qt =>
      cases opt with
      | none => rfl
      | some ρ =>
        dsimp only [bfsFoldStep, bfsStep, juntaChildren, Function.comp_apply, List.head?_cons,
          Option.elim_some, List.tail_cons]
        cases hact : juntaNodeAction find cfg ρ B with
        | mk e oi =>
          cases oi <;> simp
  all_goals
    rcases s with ⟨⟨cfg, q, out⟩, B⟩
    dsimp only [Function.comp_apply]
    have hdef : (encOption encPath default).length = 0 := by rfl
    rw [hdef]
    cases q with
    | nil =>
      simp only [List.head?_nil, Option.elim_none]
      have hq_le : (encQueue []).length ≤ (encS ((cfg, [], out), B)).length := by simp [encQueue]
      dsimp only [encS, encQueue] at *
      omega
    | cons opt qt =>
      simp only [List.head?_cons, Option.elim_some]
      have hq_le : (encQueue (opt :: qt)).length ≤ (encS ((cfg, opt :: qt, out), B)).length :=
        (length_fst_le_encProd encQueue (encList encTreeEntry) (opt :: qt) out).trans
          ((length_snd_le_encProd (encCfg encP) encAcc cfg (opt :: qt, out)).trans
            (length_fst_le_encProd (encProd (encCfg encP) encAcc) Dense.encSystem
              (cfg, opt :: qt, out) B))
      have hopt_le : (encSilentOption encPath opt).length ≤ (encQueue (opt :: qt)).length :=
        length_le_encList_of_mem (encSilentOption encPath) List.mem_cons_self
      have hS1_le : (encS1 (((cfg, opt :: qt, out), B), opt)).length ≤
          3 * (encS ((cfg, opt :: qt, out), B)).length + 1 := by
        dsimp only [encS1]; rw [length_encProd]; dsimp only; omega
      cases opt with
      | none =>
        simp only [Option.elim_none]
        dsimp only [encS, encS1, encQueue] at *
        omega
      | some ρ =>
        simp only [Option.elim_some]
        have hρ_le : (encPath ρ).length ≤ (encSilentOption encPath (some ρ)).length := by
          enc_len
        have hS2_le : (encS2 ((((cfg, some ρ :: qt, out), B), some ρ), ρ)).length ≤
            7 * (encS ((cfg, some ρ :: qt, out), B)).length + 3 := by
          dsimp only [encS2]; rw [length_encProd]; dsimp only; omega
        dsimp only [encS, encS1, encS2, encQueue] at *
        omega

private def JuntaAccInv (n k i : ℕ)
    (acc : List (Option PathConstraint) × List TreeEntry) : Prop :=
  acc.1.length ≤ i + 1 ∧ acc.2.length = i ∧
  (∀ ρ, some ρ ∈ acc.1 → ρ.length ≤ k ∧ ∀ p ∈ ρ, p.1 < n) ∧
  (∀ b j, some (b, some j) ∈ acc.2 → j < n)

private theorem juntaAccInv_step {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) {i : ℕ} {acc : List (Option PathConstraint) × List TreeEntry}
    (hinv : JuntaAccInv cfg.2.1 cfg.2.2.1 i acc) (B : Dense.System) :
    JuntaAccInv cfg.2.1 cfg.2.2.1 (i + 1) (bfsFoldStep find cfg acc B) := by
  obtain ⟨hql, hol, hqmem, homem⟩ := hinv
  rcases acc with ⟨q, out⟩
  dsimp only [JuntaAccInv, bfsFoldStep, bfsStep] at *
  cases q with
  | nil =>
    refine ⟨by simp, by simp [hol], by simp, fun b j hj => ?_⟩
    simp only [List.mem_cons, reduceCtorEq, false_or] at hj
    exact homem b j hj
  | cons opt qt =>
    simp only [List.length_cons] at hql
    cases opt with
    | none =>
      refine ⟨by simp; omega, by simp [hol], fun ρ hρ => ?_, fun b j hj => ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self,
          or_false] at hρ
        exact hqmem ρ (List.mem_cons_of_mem _ hρ)
      · simp only [List.mem_cons, reduceCtorEq, false_or] at hj
        exact homem b j hj
    | some ρ₀ =>
      have hρ₀ := hqmem ρ₀ List.mem_cons_self
      have hbnds := juntaNodeAction_bounds find cfg ρ₀ B
      cases hact : juntaNodeAction find cfg ρ₀ B with
      | mk e oi =>
        have h1 : ∀ i, oi = some i → ρ₀.length < cfg.2.2.1 ∧ i < cfg.2.1 := by
          intro i hi; exact hbnds.1 i (by rw [hact]; exact hi)
        have h2 : ∀ b j, e = some (b, some j) → j < cfg.2.1 := by
          intro b j hj; exact hbnds.2 b j (by rw [hact]; exact hj)
        cases oi with
        | none =>
          simp only [hact]
          refine ⟨by simp; omega, by simp [hol], fun ρ hρ => ?_, fun b j hj => ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self,
              or_false] at hρ
            exact hqmem ρ (List.mem_cons_of_mem _ hρ)
          · rcases List.mem_cons.mp hj with heq | hj
            · exact h2 b j heq.symm
            · exact homem b j hj
        | some idx =>
          obtain ⟨hρlt, hidxlt⟩ := h1 idx rfl
          simp only [hact]
          refine ⟨by simp; omega, by simp [hol], fun ρ hρ => ?_, fun b j hj => ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, Option.some.injEq,
              or_false] at hρ
            rcases hρ with hqt | rfl | rfl
            · exact hqmem ρ (List.mem_cons_of_mem _ hqt)
            · refine ⟨by simp; omega, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hidxlt
              · exact hρ₀.2 p hp
            · refine ⟨by simp; omega, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hidxlt
              · exact hρ₀.2 p hp
          · rcases List.mem_cons.mp hj with heq | hj
            · exact h2 b j heq.symm
            · exact homem b j hj

private theorem juntaAccInv_foldl {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (blocks : List Dense.System) :
    ∀ i ≤ blocks.length,
      JuntaAccInv cfg.2.1 cfg.2.2.1 i
        ((blocks.take i).foldl (bfsFoldStep find cfg) ([some []], [])) := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨by simp, by simp, fun ρ hρ => ?_, by simp⟩
    simp only [List.take_zero, List.foldl_nil, List.mem_singleton, Option.some.injEq] at hρ
    subst hρ
    simp
  | succ i ih =>
    have hlt : i < blocks.length := by omega
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact juntaAccInv_step find cfg (ih (by omega)) blocks[i]

private theorem length_encPath_of_bound {n k : ℕ} {ρ : PathConstraint}
    (hlen : ρ.length ≤ k) (hmem : ∀ p ∈ ρ, p.1 < n) :
    (encPath ρ).length ≤ k * (4 * n.size + 5) := by
  have helem : ∀ p ∈ ρ, (encProd encNat encBool p).length ≤ 2 * n.size + 2 := fun p hp => by
    have h1 : (encNat p.1).length ≤ n.size := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size (hmem p hp).le
    have h2 : (encBool p.2).length = 1 := by enc_len
    rw [length_encProd]; omega
  exact (length_encList_le_mul (encProd encNat encBool) hlen helem).trans
    (Nat.mul_le_mul_left k (by omega))

private theorem length_encAcc_of_inv {n k i : ℕ}
    {acc : List (Option PathConstraint) × List TreeEntry} (hinv : JuntaAccInv n k i acc) :
    (encAcc acc).length ≤ 40 * (i + 1) * (k + 1) * (n.size + 1) + 20 := by
  obtain ⟨hql, hol, hqmem, homem⟩ := hinv
  have hq : (encQueue acc.1).length ≤ (i + 1) * (2 * (k * (4 * n.size + 5) + 1) + 1) := by
    refine length_encList_le_mul (encSilentOption encPath) hql fun opt hopt => ?_
    cases opt with
    | none =>
      have : (encSilentOption encPath none).length = 0 := by enc_len
      omega
    | some ρ =>
      obtain ⟨hl, hm⟩ := hqmem ρ hopt
      have h1 := length_encPath_of_bound hl hm
      have h2 : (encSilentOption encPath (some ρ)).length ≤ (encPath ρ).length + 1 := by enc_len
      omega
  have ho : (encList encTreeEntry acc.2).length ≤ i * (2 * (n.size + 6) + 1) := by
    refine length_encList_le_mul encTreeEntry hol.le fun e he => ?_
    cases e with
    | none =>
      have : (encTreeEntry none).length ≤ 2 := by dsimp only [encTreeEntry]; enc_len
      omega
    | some p =>
      rcases p with ⟨b, oi⟩
      cases oi with
      | none =>
        have : (encTreeEntry (some (b, none))).length ≤ 4 := by
          dsimp only [encTreeEntry]; cases b <;> enc_len
        omega
      | some j =>
        have hj : (encNat j).length ≤ n.size := by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le_size (homem b j he).le
        have hl : (encTreeEntry (some (b, some j))).length ≤ (encNat j).length + 6 := by
          dsimp only [encTreeEntry]; cases b <;> enc_len
        omega
  have h1 : (encAcc acc).length = 2 * (encQueue acc.1).length + 1 +
      (encList encTreeEntry acc.2).length := by
    dsimp only [encAcc]; rw [length_encProd]
  set P := (i + 1) * (k + 1) * (n.size + 1)
  have hq2 : (encQueue acc.1).length ≤ 10 * P := by
    calc (encQueue acc.1).length
        ≤ (i + 1) * (2 * (k * (4 * n.size + 5) + 1) + 1) := hq
      _ ≤ (i + 1) * (10 * (k + 1) * (n.size + 1)) :=
          Nat.mul_le_mul_left _ (by nlinarith)
      _ = 10 * P := by dsimp only [P]; ring
  have ho2 : (encList encTreeEntry acc.2).length ≤ 13 * P := by
    calc (encList encTreeEntry acc.2).length
        ≤ i * (2 * (n.size + 6) + 1) := ho
      _ ≤ (i + 1) * (13 * (n.size + 1)) := Nat.mul_le_mul (Nat.le_succ i) (by omega)
      _ ≤ (i + 1) * (13 * (k + 1) * (n.size + 1)) :=
          Nat.mul_le_mul_left _ (by nlinarith)
      _ = 13 * P := by dsimp only [P]; ring
  have h40 : 40 * (i + 1) * (k + 1) * (n.size + 1) = 40 * P := by dsimp only [P]; ring
  rw [h40]; omega

/-- Maximum block length across a list of sample blocks. -/
@[expose] def maxBlockLen (blocks : List Dense.System) : ℕ :=
  listMax List.length blocks

/-- Maximum row width across a list of sample blocks. -/
@[expose] def maxBlockWidth (blocks : List Dense.System) : ℕ :=
  listMax Dense.maxRowWidth blocks

/-- **Native multi-tape Turing machine complexity of `juntaTreeNodes`**
[O'Donnell, Lemma 6.37, p. 156][ODonnell2014]: given a relevant-coordinate finder `find` whose
time and space on any valid node sub-problem `(cfg, ρ, B)` (`B ∈ blocks`, `ρ.length ≤ k`,
coordinates `< n`) are bounded by `T_bound (cfg, blocks)` and `S_bound (cfg, blocks)`,
`juntaTreeNodes` runs in time linear in `blocks.length` times the per-node cost (plus polynomial
reversal of the output list of length `blocks.length`). -/
theorem computableInO_juntaTreeNodes {π : Type} {encP : π ↪ List Bool}
    {find : π × ℕ × ℕ × Dense.System → Option ℕ}
    {T_find S_find : π × ℕ × ℕ × Dense.System → ℕ}
    {T_bound S_bound : (π × ℕ × ℕ × ℕ × ℕ) × List Dense.System → ℕ}
    (hfind : ComputableInOWithOutput find (encFindInput encP) (encSilentOption encNat)
      T_find S_find)
    (hfind_lt : ∀ q j, find q = some j → j < q.2.1)
    (hT_bound : ∀ cfg blocks ρ B, B ∈ blocks → ρ.length ≤ cfg.2.2.1 →
      (∀ p ∈ ρ, p.1 < cfg.2.1) → T_find (juntaFindArg cfg ρ B) ≤ T_bound (cfg, blocks))
    (hS_bound : ∀ cfg blocks ρ B, B ∈ blocks → ρ.length ≤ cfg.2.2.1 →
      (∀ p ∈ ρ, p.1 < cfg.2.1) → S_find (juntaFindArg cfg ρ B) ≤ S_bound (cfg, blocks)) :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun x : (π × ℕ × ℕ × ℕ × ℕ) × List Dense.System => juntaTreeNodes find x.1 x.2)
      (encProd (encCfg encP) (encList Dense.encSystem)) (encList encTreeEntry)
      (fun x =>
        (encProd (encCfg encP) (encList Dense.encSystem) x).length +
        ((x.2.length + 1) * (x.1.2.1.size + 1)) ^ D +
        (x.2.length + 1) *
          ((encProd (encCfg encP) (encList Dense.encSystem) x).length +
            (x.2.length + 1) * (x.1.2.2.1 + 1) * (x.1.2.1.size + 1) +
            (maxBlockLen x.2 + 1) *
              (x.1.2.1 + x.1.2.2.1 + x.1.2.2.2.1.size + x.1.2.2.2.2.size +
                (maxBlockLen x.2).size + maxBlockWidth x.2 +
                x.1.2.2.1 * (x.1.2.1.size + 1) + 1) ^ D +
            T_bound x))
      (fun x =>
        (encProd (encCfg encP) (encList Dense.encSystem) x).length +
        ((x.2.length + 1) * (x.1.2.1.size + 1)) ^ D +
        (x.2.length + 1) * (x.1.2.2.1 + 1) * (x.1.2.1.size + 1) +
        (maxBlockLen x.2 + 1) *
          (x.1.2.1 + x.1.2.2.1 + x.1.2.2.2.1.size + x.1.2.2.2.2.size +
            (maxBlockLen x.2).size + maxBlockWidth x.2 +
            x.1.2.2.1 * (x.1.2.1.size + 1) + 1) ^ D +
        S_bound x) := by
  let X := (π × ℕ × ℕ × ℕ × ℕ) × List Dense.System
  let encX : X ↪ List Bool := encProd (encCfg encP) (encList Dense.encSystem)
  obtain ⟨dStep, hStep⟩ := computableInO_bfsFoldStep hfind hfind_lt
  obtain ⟨dRev, hRev⟩ := polyTime_inO (ComputableInPolyTime.listReverse encTreeEntry)
  let D := max dStep dRev + 2
  let W : X → ℕ := fun x =>
    x.1.2.1 + x.1.2.2.1 + x.1.2.2.2.1.size + x.1.2.2.2.2.size +
      (maxBlockLen x.2).size + maxBlockWidth x.2 + x.1.2.2.1 * (x.1.2.1.size + 1) + 1
  let Bstate : X → ℕ := fun x => 40 * (x.2.length + 1) * (x.1.2.2.1 + 1) * (x.1.2.1.size + 1) + 20
  let Rbound : X → ℕ := fun x =>
    5 * (encX x).length + 4 * Bstate x + 10 +
      5 ^ D * (maxBlockLen x.2 + 1) * W x ^ D + T_bound x
  let Qbound : X → ℕ := fun x =>
    5 * (encX x).length + 4 * Bstate x + 10 +
      5 ^ D * (maxBlockLen x.2 + 1) * W x ^ D + S_bound x
  have hstate (x : X) (i : ℕ) (hi : i ≤ x.2.length) :
      (encAcc ((x.2.take i).foldl (bfsFoldStep find x.1) ([some []], []))).length ≤ Bstate x := by
    have hinv := juntaAccInv_foldl find x.1 x.2 i hi
    have h1 := length_encAcc_of_inv hinv
    have h2 : 40 * (i + 1) * (x.1.2.2.1 + 1) * (x.1.2.1.size + 1) ≤
        40 * (x.2.length + 1) * (x.1.2.2.1 + 1) * (x.1.2.1.size + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 40 (Nat.add_le_add_right hi 1)))
    dsimp only [Bstate]
    omega
  have hround_aux (x : X) (i : ℕ) (hi : i < x.2.length) :
      let acc := (x.2.take i).foldl (bfsFoldStep find x.1) ([some []], [])
      let B := x.2[i]
      (encProd (encProd (encCfg encP) encAcc) Dense.encSystem ((x.1, acc), B)).length ≤
        5 * (encX x).length + 4 * Bstate x + 10 ∧
      (∀ ρ, acc.1 = some ρ :: acc.1.tail →
        (B.length + 1) *
          (x.1.2.1 + x.1.2.2.1 + x.1.2.2.2.1.size + x.1.2.2.2.2.size +
            B.length.size + Dense.maxRowWidth B + (encPath ρ).length + 1) ^ dStep ≤
          5 ^ D * (maxBlockLen x.2 + 1) * W x ^ D) := by
    intro acc B
    have hBmem : B ∈ x.2 := List.getElem_mem hi
    have hcfgL : (encCfg encP x.1).length ≤ (encX x).length :=
      length_fst_le_encProd (encCfg encP) (encList Dense.encSystem) x.1 x.2
    have hBL : (Dense.encSystem B).length ≤ (encX x).length :=
      (length_le_encList_of_mem Dense.encSystem hBmem).trans
        (length_snd_le_encProd (encCfg encP) (encList Dense.encSystem) x.1 x.2)
    have haccL : (encAcc acc).length ≤ Bstate x := hstate x i hi.le
    constructor
    · rw [length_encProd, length_encProd]; dsimp only; omega
    · intro ρ hρeq
      have hinv := juntaAccInv_foldl find x.1 x.2 i hi.le
      have hρmem : some ρ ∈ acc.1 := by rw [hρeq]; exact List.mem_cons_self
      obtain ⟨hρlen, hρlt⟩ := hinv.2.2.1 ρ hρmem
      have hρenc : (encPath ρ).length ≤ 5 * (x.1.2.2.1 * (x.1.2.1.size + 1)) := by
        have := length_encPath_of_bound hρlen hρlt
        have : x.1.2.2.1 * (4 * x.1.2.1.size + 5) ≤ 5 * (x.1.2.2.1 * (x.1.2.1.size + 1)) := by
          nlinarith
        omega
      have hBlen : B.length ≤ maxBlockLen x.2 := le_listMax hBmem
      have hBsz : B.length.size ≤ (maxBlockLen x.2).size := Nat.size_le_size hBlen
      have hBW : Dense.maxRowWidth B ≤ maxBlockWidth x.2 := le_listMax hBmem
      have hbase : x.1.2.1 + x.1.2.2.1 + x.1.2.2.2.1.size + x.1.2.2.2.2.size +
          B.length.size + Dense.maxRowWidth B + (encPath ρ).length + 1 ≤ 5 * W x := by
        dsimp only [W]; omega
      have hpow : (x.1.2.1 + x.1.2.2.1 + x.1.2.2.2.1.size + x.1.2.2.2.2.size +
          B.length.size + Dense.maxRowWidth B + (encPath ρ).length + 1) ^ dStep ≤
          5 ^ D * W x ^ D :=
        (Nat.pow_le_pow_left hbase dStep).trans
          ((Nat.pow_le_pow_right (by dsimp only [W]; omega) (by omega : dStep ≤ D)).trans_eq
            (Nat.mul_pow _ _ _))
      calc (B.length + 1) * _ ^ dStep
          ≤ (maxBlockLen x.2 + 1) * (5 ^ D * W x ^ D) :=
            Nat.mul_le_mul (Nat.add_le_add_right hBlen 1) hpow
        _ = 5 ^ D * (maxBlockLen x.2 + 1) * W x ^ D := by ring
  have hfold := ComputableInOWithOutput.foldlWith
    (encIn := encX) (encP := encCfg encP) (encA := Dense.encSystem)
    (encL := encList Dense.encSystem) (encB := encAcc)
    (ComputableInOWithOutput.fst (encCfg encP) (encList Dense.encSystem))
    (ComputableInOWithOutput.snd (encCfg encP) (encList Dense.encSystem))
    (ComputableInOWithOutput.constZero (encIn := encX) (encMid := encAcc) ([some []], []))
    hStep (R := Rbound) (Q := Qbound) (B := Bstate)
    (fun x i hi => by
      obtain ⟨hL, hP⟩ := hround_aux x i hi
      dsimp only [Rbound]
      cases hq : ((x.2.take i).foldl (bfsFoldStep find x.1) ([some []], [])).1 with
      | nil => dsimp only; omega
      | cons opt qt =>
        cases opt with
        | none => dsimp only; omega
        | some ρ =>
          have hP' := hP ρ (by rw [hq]; rfl)
          have hinv := juntaAccInv_foldl find x.1 x.2 i hi.le
          have hρmem : some ρ ∈ ((x.2.take i).foldl (bfsFoldStep find x.1) ([some []], [])).1 := by
            rw [hq]; exact List.mem_cons_self
          obtain ⟨hρlen, hρlt⟩ := hinv.2.2.1 ρ hρmem
          have hTb : T_find (juntaFindArg x.1 ρ x.2[i]) ≤ T_bound x :=
            hT_bound x.1 x.2 ρ x.2[i] (List.getElem_mem hi) hρlen hρlt
          exact (Nat.add_le_add hL (Nat.add_le_add hP' hTb)).trans_eq (by omega))
    (fun x i hi => by
      obtain ⟨hL, hP⟩ := hround_aux x i hi
      dsimp only [Qbound]
      cases hq : ((x.2.take i).foldl (bfsFoldStep find x.1) ([some []], [])).1 with
      | nil => dsimp only; omega
      | cons opt qt =>
        cases opt with
        | none => dsimp only; omega
        | some ρ =>
          have hP' := hP ρ (by rw [hq]; rfl)
          have hinv := juntaAccInv_foldl find x.1 x.2 i hi.le
          have hρmem : some ρ ∈ ((x.2.take i).foldl (bfsFoldStep find x.1) ([some []], [])).1 := by
            rw [hq]; exact List.mem_cons_self
          obtain ⟨hρlen, hρlt⟩ := hinv.2.2.1 ρ hρmem
          have hSb : S_find (juntaFindArg x.1 ρ x.2[i]) ≤ S_bound x :=
            hS_bound x.1 x.2 ρ x.2[i] (List.getElem_mem hi) hρlen hρlt
          exact (Nat.add_le_add hL (Nat.add_le_add hP' hSb)).trans_eq (by omega))
    hstate
  have hout_fold := (ComputableInOWithOutput.snd encQueue (encList encTreeEntry)).comp_linear hfold
  have hres := (hRev.comp hout_fold).of_enc_eq
    (g := fun x : X => juntaTreeNodes find x.1 x.2) fun _ => rfl
  have hrevL_all (x : X) : ((encList encTreeEntry
      (x.2.foldl (bfsFoldStep find x.1) ([some []], [])).2).length + 1) ^ dRev ≤
      14 ^ D * ((x.2.length + 1) * (x.1.2.1.size + 1)) ^ D := by
    have hinv_end := juntaAccInv_foldl find x.1 x.2 x.2.length le_rfl
    rw [List.take_length] at hinv_end
    have ho : (encList encTreeEntry (x.2.foldl (bfsFoldStep find x.1) ([some []], [])).2).length ≤
        x.2.length * (2 * (x.1.2.1.size + 6) + 1) := by
      refine length_encList_le_mul encTreeEntry hinv_end.2.1.le fun e he => ?_
      cases e with
      | none =>
        have : (encTreeEntry none).length ≤ 2 := by dsimp only [encTreeEntry]; enc_len
        omega
      | some p =>
        rcases p with ⟨b, oi⟩
        cases oi with
        | none =>
          have : (encTreeEntry (some (b, none))).length ≤ 4 := by
            dsimp only [encTreeEntry]; cases b <;> enc_len
          omega
        | some j =>
          have hj : (encNat j).length ≤ x.1.2.1.size := by
            rw [encNat_apply, Nat.size_eq_bits_len]
            exact Nat.size_le_size (hinv_end.2.2.2 b j he).le
          have hl : (encTreeEntry (some (b, some j))).length ≤ (encNat j).length + 6 := by
            dsimp only [encTreeEntry]; cases b <;> enc_len
          omega
    have h1 : (encList encTreeEntry (x.2.foldl (bfsFoldStep find x.1) ([some []], [])).2).length +
        1 ≤ 14 * ((x.2.length + 1) * (x.1.2.1.size + 1)) := by
      have h2 : x.2.length * (2 * (x.1.2.1.size + 6) + 1) ≤
          13 * ((x.2.length + 1) * (x.1.2.1.size + 1)) := by nlinarith
      have h3 : 1 ≤ (x.2.length + 1) * (x.1.2.1.size + 1) := Nat.mul_pos (Nat.succ_pos _)
        (Nat.succ_pos _)
      omega
    exact (Nat.pow_le_pow_left h1 dRev).trans
      ((Nat.pow_le_pow_right (by positivity) (by omega : dRev ≤ D)).trans_eq (Nat.mul_pow _ _ _))
  refine ⟨D, hres.mono (500 * (5 ^ D + 14 ^ D + 100)) (fun x => ?_) (fun x => ?_)⟩
  · have hrevL := hrevL_all x
    have hcfgL : (encCfg encP x.1).length ≤ (encX x).length :=
      length_fst_le_encProd (encCfg encP) (encList Dense.encSystem) x.1 x.2
    have hblkL : (encList Dense.encSystem x.2).length ≤ (encX x).length :=
      length_snd_le_encProd (encCfg encP) (encList Dense.encSystem) x.1 x.2
    have h1_pos : 1 ≤ (x.2.length + 1) * (x.1.2.2.1 + 1) * (x.1.2.1.size + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
    dsimp only [Rbound, Bstate, W, encX, Function.comp_apply] at hrevL hcfgL hblkL ⊢
    set E := (encProd (encCfg encP) (encList Dense.encSystem) x).length
    set M := (x.2.length + 1) * (x.1.2.2.1 + 1) * (x.1.2.1.size + 1)
    set R0 := ((x.2.length + 1) * (x.1.2.1.size + 1)) ^ D
    set Y := (maxBlockLen x.2 + 1) *
      (x.1.2.1 + x.1.2.2.1 + x.1.2.2.2.1.size + x.1.2.2.2.2.size +
        (maxBlockLen x.2).size + maxBlockWidth x.2 + x.1.2.2.1 * (x.1.2.1.size + 1) + 1) ^ D
    have hmain (A B C1 C2 : ℕ) (hA : A ≤ 400 * E + 400 * M + C1 * Y + T_bound x)
        (hB : B ≤ C2 * R0) :
        E + E + E + (x.2.length + 1) * A + B ≤
          (500 * (C1 + C2 + 100)) *
            (E + R0 + (x.2.length + 1) * (E + M + Y + T_bound x) + 1) := by
      have h1 : (x.2.length + 1) * A ≤
          (x.2.length + 1) * (400 * E + 400 * M + C1 * Y + T_bound x) :=
        Nat.mul_le_mul_left _ hA
      have h2 : (x.2.length + 1) * (400 * E + 400 * M + C1 * Y + T_bound x) ≤
          (400 + C1) * ((x.2.length + 1) * (E + M + Y + T_bound x)) := by
        have : (400 + C1) * ((x.2.length + 1) * (E + M + Y + T_bound x)) =
            (x.2.length + 1) * (400 * E + 400 * M + 400 * Y + 400 * T_bound x +
              C1 * E + C1 * M + C1 * Y + C1 * T_bound x) := by ring
        rw [this]
        exact Nat.mul_le_mul_left _ (by omega)
      have h3 : (500 * (C1 + C2 + 100)) *
            (E + R0 + (x.2.length + 1) * (E + M + Y + T_bound x) + 1) =
          (500 * C1 + 500 * C2 + 50000) * E + (500 * C1 + 500 * C2 + 50000) * R0 +
            (500 * C1 + 500 * C2 + 50000) * ((x.2.length + 1) * (E + M + Y + T_bound x)) +
            (500 * C1 + 500 * C2 + 50000) := by ring
      have h4 : (400 + C1) * ((x.2.length + 1) * (E + M + Y + T_bound x)) ≤
          (500 * C1 + 500 * C2 + 50000) * ((x.2.length + 1) * (E + M + Y + T_bound x)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h5 : C2 * R0 ≤ (500 * C1 + 500 * C2 + 50000) * R0 :=
        Nat.mul_le_mul_right _ (by omega)
      have h6 : 3 * E ≤ (500 * C1 + 500 * C2 + 50000) * E :=
        Nat.mul_le_mul_right _ (by omega)
      rw [h3]; omega
    have h40 : 40 * (x.2.length + 1) * (x.1.2.2.1 + 1) * (x.1.2.1.size + 1) = 40 * M := by
      dsimp only [M]; ring
    have h5Y : 5 ^ D * (maxBlockLen x.2 + 1) *
        (x.1.2.1 + x.1.2.2.1 + x.1.2.2.2.1.size + x.1.2.2.2.2.size +
          (maxBlockLen x.2).size + maxBlockWidth x.2 + x.1.2.2.1 * (x.1.2.1.size + 1) + 1) ^ D =
        5 ^ D * Y := by dsimp only [Y]; ring
    rw [h40, h5Y]
    exact hmain _ _ (5 ^ D) (14 ^ D) (by omega) hrevL
  · have hrevL := hrevL_all x
    have hcfgL : (encCfg encP x.1).length ≤ (encX x).length :=
      length_fst_le_encProd (encCfg encP) (encList Dense.encSystem) x.1 x.2
    have hblkL : (encList Dense.encSystem x.2).length ≤ (encX x).length :=
      length_snd_le_encProd (encCfg encP) (encList Dense.encSystem) x.1 x.2
    have h1_pos : 1 ≤ (x.2.length + 1) * (x.1.2.2.1 + 1) * (x.1.2.1.size + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
    dsimp only [Qbound, Bstate, W, encX, Function.comp_apply] at hrevL hcfgL hblkL ⊢
    set E := (encProd (encCfg encP) (encList Dense.encSystem) x).length
    set M := (x.2.length + 1) * (x.1.2.2.1 + 1) * (x.1.2.1.size + 1)
    set R0 := ((x.2.length + 1) * (x.1.2.1.size + 1)) ^ D
    set Y := (maxBlockLen x.2 + 1) *
      (x.1.2.1 + x.1.2.2.1 + x.1.2.2.2.1.size + x.1.2.2.2.2.size +
        (maxBlockLen x.2).size + maxBlockWidth x.2 + x.1.2.2.1 * (x.1.2.1.size + 1) + 1) ^ D
    have hmain (A B C1 C2 : ℕ) (hA : A ≤ 400 * E + 400 * M + C1 * Y + S_bound x)
        (hB : B ≤ C2 * R0) :
        A + B ≤ (500 * (C1 + C2 + 100)) * (E + R0 + M + Y + S_bound x + 1) := by
      have h3 : (500 * (C1 + C2 + 100)) * (E + R0 + M + Y + S_bound x + 1) =
          (500 * C1 + 500 * C2 + 50000) * E + (500 * C1 + 500 * C2 + 50000) * R0 +
            (500 * C1 + 500 * C2 + 50000) * M + (500 * C1 + 500 * C2 + 50000) * Y +
            (500 * C1 + 500 * C2 + 50000) * S_bound x + (500 * C1 + 500 * C2 + 50000) := by ring
      have hE : 400 * E ≤ (500 * C1 + 500 * C2 + 50000) * E := Nat.mul_le_mul_right _ (by omega)
      have hM : 400 * M ≤ (500 * C1 + 500 * C2 + 50000) * M := Nat.mul_le_mul_right _ (by omega)
      have hY : C1 * Y ≤ (500 * C1 + 500 * C2 + 50000) * Y := Nat.mul_le_mul_right _ (by omega)
      have hR : C2 * R0 ≤ (500 * C1 + 500 * C2 + 50000) * R0 := Nat.mul_le_mul_right _ (by omega)
      have hS : S_bound x ≤ (500 * C1 + 500 * C2 + 50000) * S_bound x :=
        Nat.le_mul_of_pos_left _ (by omega)
      rw [h3]; omega
    have h40 : 40 * (x.2.length + 1) * (x.1.2.2.1 + 1) * (x.1.2.1.size + 1) = 40 * M := by
      dsimp only [M]; ring
    have h5Y : 5 ^ D * (maxBlockLen x.2 + 1) *
        (x.1.2.1 + x.1.2.2.1 + x.1.2.2.2.1.size + x.1.2.2.2.2.size +
          (maxBlockLen x.2).size + maxBlockWidth x.2 + x.1.2.2.1 * (x.1.2.1.size + 1) + 1) ^ D =
        5 ^ D * Y := by dsimp only [Y]; ring
    rw [h40, h5Y]
    exact hmain _ _ (5 ^ D) (14 ^ D) (by omega) hrevL

end Cslib.MachineLearning.UniformLearning

