/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime
public import CslibFrontier.Computability.Circuit.Boolean.Sipser.DepthHierarchy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Languages.Slice
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Power-of-Two Sipser Trees in `Σ_D^{LOGTIME}`

This module defines the uniform power-of-two depth-`D` Sipser language `pow2SipserLang D` (`D ≥ 1`),
which on input lengths `n = 2 ^ (D * k)` (`k ≥ 1`) evaluates the read-once alternating tree
`Sipser.altTree (decide (Even D)) (List.replicate D (2 ^ k))` (whose top gate is `OR` for every
`D ≥ 1`) and returns `false` on all other input lengths, and constructs an explicit finite-state
1-work-tape `RandomAccessAltMachine` deciding `pow2SipserLang D` in
`6 * (Nat.log2 n + 1) + 2 * D + 5` steps and at most `D - 1` alternations starting from an
existential state, after [Sipser1983Borel] and [BarringtonImmermanStraubing1990].
Source→Lean mapping: `pow2SipserLang D` uses uniform equal fan-in `2 ^ k`
at all `D` levels (padding non-`2 ^ (D * k)` lengths to `false`) rather than Sipser's unbalanced
tree widths, and `RandomAccessAltMachine` models alternating log-time machines over `encBits`.

## Main definitions

* `Cslib.Complexity.pow2SipserSlice`, `Cslib.Complexity.pow2SipserLang`: the depth-`D` uniform
  power-of-two Sipser slice family and language.

## Main results

* `Cslib.Complexity.pow2SipserSlice_pow`: exact evaluation of `pow2SipserSlice D` at canonical
  lengths `2 ^ (D * k)`.
* `Cslib.Complexity.exists_machine_pow2SipserLang`: explicit `RandomAccessAltMachine` deciding
  `pow2SipserLang D` in `O(log n)` steps and `≤ D - 1` alternations from an existential initial
  state.

## References

* [M. Sipser, *Borel sets and circuit complexity*][Sipser1983Borel]
* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
-/

public section

open Cslib Cslib.BitString Cslib.Circuits.Boolean.Sipser Turing.MultiTapeTM

namespace Cslib.Complexity

/-! ### Part 1: Uniform power-of-two Sipser languages and top-down evaluation -/

/-- Slice function of the uniform power-of-two depth-`D` Sipser language (`D ≥ 1`):
when `n = 2 ^ (D * k)` for some `k ≥ 1`, evaluates
`altTree (decide (Even D)) (List.replicate D (2 ^ k))` (whose top gate is `OR` for every `D ≥ 1`),
and returns `false` on all other input lengths. -/
@[expose] def pow2SipserSlice (D n : ℕ) (x : BitString n) : Bool :=
  let k := Nat.log2 n / D
  if 1 ≤ D ∧ 1 ≤ k ∧ 2 ^ (D * k) = n then
    if hlen : treeLeaves (List.replicate D (2 ^ k)) = n then
      altTree (decide (Even D)) (List.replicate D (2 ^ k)) (fun i => x (Fin.cast hlen i))
    else false
  else false

/-- The uniform power-of-two depth-`D` Sipser language (`D ≥ 1`). -/
@[expose] def pow2SipserLang (D : ℕ) : Language Bool :=
  Language.ofSlices (pow2SipserSlice D)

/-- On canonical lengths `2 ^ (D * k)` (`D ≥ 1`, `k ≥ 1`), `pow2SipserSlice D` evaluates
`altTree (decide (Even D)) (List.replicate D (2 ^ k))`. -/
theorem pow2SipserSlice_pow {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k)
    (x : BitString (2 ^ (D * k))) :
    pow2SipserSlice D (2 ^ (D * k)) x =
      altTree (decide (Even D)) (List.replicate D (2 ^ k))
        (fun i => x (Fin.cast (by rw [treeLeaves_replicate, ← pow_mul, mul_comm]) i)) := by
  have hlog : Nat.log2 (2 ^ (D * k)) = D * k := by
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
  have hk_eq : Nat.log2 (2 ^ (D * k)) / D = k := by
    rw [hlog, Nat.mul_div_right k (by omega)]
  have hcond : 1 ≤ D ∧ 1 ≤ k ∧ 2 ^ (D * k) = 2 ^ (D * k) := ⟨hD, hk, rfl⟩
  have hlen : treeLeaves (List.replicate D (2 ^ k)) = 2 ^ (D * k) := by
    rw [treeLeaves_replicate, ← pow_mul, mul_comm]
  dsimp only [pow2SipserSlice]
  rw [hk_eq, ite_eq_left hcond, dite_eq_left hlen]

/-- On non-canonical lengths, `pow2SipserSlice D` returns `false`. -/
theorem pow2SipserSlice_of_not_pow {D n : ℕ} (h : ¬ (1 ≤ D ∧ ∃ k, 1 ≤ k ∧ 2 ^ (D * k) = n))
    (x : BitString n) : pow2SipserSlice D n x = false := by
  unfold pow2SipserSlice
  dsimp only
  have hnot : ¬ (1 ≤ D ∧ 1 ≤ Nat.log2 n / D ∧ 2 ^ (D * (Nat.log2 n / D)) = n) := by
    rintro ⟨hD, hk, heq⟩
    exact h ⟨hD, Nat.log2 n / D, hk, heq⟩
  rw [ite_eq_right hnot]

private theorem mul_add_lt_mul {a b x y : ℕ} (hx : x < a) (hy : y < b) :
    x * b + y < a * b := by
  have h1 : x * b + y < (x + 1) * b := by
    rw [Nat.succ_mul]
    omega
  exact h1.trans_le (Nat.mul_le_mul_right b hx)

private theorem mul_pow_add_lt {b r x y : ℕ} (hx : x < b) (hy : y < b ^ r) :
    x * b ^ r + y < b ^ (r + 1) :=
  (mul_add_lt_mul hx hy).trans_eq (pow_succ' b r).symm

/-- Top-down alternating quantifier characterization of `altTree` on `List.replicate r b`. -/
private def altPowProp (topIsEx : Bool) : (r b : ℕ) → (Fin (b ^ r) → Bool) → Prop
  | 0, _, f => f ⟨0, Nat.zero_lt_one⟩ = true
  | r + 1, b, f =>
    if topIsEx then
      ∃ i : Fin b,
        altPowProp false r b fun q => f ⟨i.val * b ^ r + q.val, mul_pow_add_lt i.isLt q.isLt⟩
    else
      ∀ i : Fin b,
        altPowProp true r b fun q => f ⟨i.val * b ^ r + q.val, mul_pow_add_lt i.isLt q.isLt⟩

private theorem altPowProp_congr {topIsEx : Bool} {r b : ℕ} {f g : Fin (b ^ r) → Bool}
    (h : ∀ q, f q = g q) : altPowProp topIsEx r b f ↔ altPowProp topIsEx r b g := by
  have heq : f = g := funext h
  rw [heq]

private theorem altPowProp_bottom_step (b : ℕ) (botIsAnd : Bool) :
    ∀ (m : ℕ) (f : Fin (b ^ m * b) → Bool),
      altPowProp (if Even m then !botIsAnd else botIsAnd) m b (fun q : Fin (b ^ m) =>
        if botIsAnd then
          decide (∀ j : Fin b, f ⟨q.val * b + j.val, mul_add_lt_mul q.isLt j.isLt⟩ = true)
        else
          decide (∃ j : Fin b, f ⟨q.val * b + j.val, mul_add_lt_mul q.isLt j.isLt⟩ = true)) ↔
      altPowProp (if Even m then !botIsAnd else botIsAnd) (m + 1) b
        (fun p : Fin (b ^ (m + 1)) => f (Fin.cast (pow_succ b m) p)) := by
  intro m
  induction m with
  | zero =>
    intro f
    cases botIsAnd <;> simp [altPowProp, Fin.cast]
  | succ m ihm =>
    intro f
    have hbranch (i : Fin b) (pol : Bool) (hpol : (if Even m then !botIsAnd else botIsAnd) = pol) :
        altPowProp pol m b (fun q : Fin (b ^ m) =>
          if botIsAnd then
            decide (∀ j : Fin b,
              f ⟨(i.val * b ^ m + q.val) * b + j.val,
                mul_add_lt_mul (mul_pow_add_lt i.isLt q.isLt) j.isLt⟩ = true)
          else
            decide (∃ j : Fin b,
              f ⟨(i.val * b ^ m + q.val) * b + j.val,
                mul_add_lt_mul (mul_pow_add_lt i.isLt q.isLt) j.isLt⟩ = true)) ↔
        altPowProp pol (m + 1) b (fun p : Fin (b ^ (m + 1)) =>
          f (Fin.cast (pow_succ b (m + 1))
            ⟨i.val * b ^ (m + 1) + p.val, mul_pow_add_lt i.isLt p.isLt⟩)) := by
      have hsub := ihm (fun p : Fin (b ^ m * b) =>
        f ⟨i.val * (b ^ m * b) + p.val,
          (mul_add_lt_mul i.isLt p.isLt).trans_eq (by rw [pow_succ']; ring)⟩)
      rw [hpol] at hsub
      refine (altPowProp_congr fun q => ?_).trans (hsub.trans (altPowProp_congr fun p => ?_))
      · cases botIsAnd
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
          exact exists_congr fun j =>
            Iff.of_eq (congrArg (· = true) (congrArg f (Fin.ext (by dsimp only; ring))))
        · simp only [↓reduceIte, decide_eq_decide]
          exact forall_congr' fun j =>
            Iff.of_eq (congrArg (· = true) (congrArg f (Fin.ext (by dsimp only; ring))))
      · exact congrArg f (Fin.ext (by simp [Fin.cast, pow_succ]))
    have hc : (if Even m then !botIsAnd else botIsAnd) =
        !(if Even (m + 1) then !botIsAnd else botIsAnd) := by
      by_cases hm : Even m <;> simp [hm, Nat.even_add_one]
    conv_lhs => unfold altPowProp
    conv_rhs => unfold altPowProp
    cases htop : (if Even (m + 1) then !botIsAnd else botIsAnd) <;>
      simp only [htop, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    · exact forall_congr' fun i => hbranch i true hc
    · exact exists_congr fun i => hbranch i false hc

/-- The top-down formula `altPowProp` agrees with bottom-up `altTree` on uniform width lists. -/
private theorem altTree_replicate_eq_true_iff (r b : ℕ) (botIsAnd : Bool)
    (x : BitString (treeLeaves (List.replicate r b))) :
    altTree botIsAnd (List.replicate r b) x = true ↔
      altPowProp (if Even r then botIsAnd else !botIsAnd) r b
        (fun q => x (Fin.cast (treeLeaves_replicate r b).symm q)) := by
  induction r generalizing botIsAnd with
  | zero =>
    simp only [List.replicate_zero, altTree, altPowProp, Fin.cast]
  | succ r ih =>
    simp only [List.replicate_succ, altTree]
    rw [ih (!botIsAnd)]
    have hpar : (if Even r then !botIsAnd else !!botIsAnd) =
        (if Even r then !botIsAnd else botIsAnd) := by simp
    have hpar2 : (if Even r then !botIsAnd else botIsAnd) =
        (if Even (r + 1) then botIsAnd else !botIsAnd) := by
      by_cases hr : Even r
      · have hr1 : ¬ Even (r + 1) := by rw [Nat.even_add_one]; exact not_not.2 hr
        simp [hr, hr1]
      · have hr1 : Even (r + 1) := by rw [Nat.even_add_one]; exact hr
        simp [hr, hr1]
    rw [hpar]
    have hf := altPowProp_bottom_step b botIsAnd r
      (fun p : Fin (b ^ r * b) =>
        x (Fin.cast (by rw [List.replicate_succ, treeLeaves_cons, treeLeaves_replicate]) p))
    refine (altPowProp_congr fun q => ?_).trans (hf.trans ?_)
    · cases botIsAnd
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
        exact exists_congr fun j =>
          Iff.of_eq (congrArg (· = true) (congrArg x (Fin.ext (by
            simp [Fin.cast, finProdFinEquiv]; ring))))
      · simp only [↓reduceIte, decide_eq_decide]
        exact forall_congr' fun j =>
          Iff.of_eq (congrArg (· = true) (congrArg x (Fin.ext (by
            simp [Fin.cast, finProdFinEquiv]; ring))))
    · rw [hpar2]
      exact altPowProp_congr fun p => congrArg x (Fin.ext (by simp [Fin.cast]))

/-- On canonical lengths `2 ^ (D * k)` (`D ≥ 1`, `k ≥ 1`), `pow2SipserSlice D` holds iff
`altPowProp true D (2 ^ k)` holds. -/
private theorem pow2SipserSlice_pow_iff {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k)
    (x : BitString (2 ^ (D * k))) :
    pow2SipserSlice D (2 ^ (D * k)) x = true ↔
      altPowProp true D (2 ^ k)
        (fun q => x (Fin.cast (by rw [← pow_mul, mul_comm]) q)) := by
  rw [pow2SipserSlice_pow hD hk x, altTree_replicate_eq_true_iff]
  have hpol : (if Even D then decide (Even D) else !decide (Even D)) = true := by
    by_cases h : Even D <;> simp [h]
  rw [hpol]
  exact altPowProp_congr fun q => rfl

/-! ### Part 2: Explicit 1-work-tape `RandomAccessAltMachine` for `pow2SipserLang D` -/

/-- Control states of the `O(log n)`-time `(D - 1)`-alternation machine deciding
`pow2SipserLang D`. -/
private inductive SipserState (D : ℕ) where
  | check0
  | dblCheck (rem : Fin D) (geD : Bool)
  | dblWrite (rem : Fin D) (geD : Bool)
  | fillOnes
  | checkMax
  | scanRight
  | guess (lvl : Fin D)
  | rewind (lvl : Fin D)
  | acc
  | rej
  deriving DecidableEq

private instance (D : ℕ) : Finite (SipserState D) :=
  Finite.of_equiv
    (Fin 6 ⊕ ((Fin D × Bool) ⊕ (Fin D × Bool)) ⊕ (Fin D ⊕ Fin D))
    { toFun
        | .inl ⟨0, _⟩ => .check0
        | .inl ⟨1, _⟩ => .fillOnes
        | .inl ⟨2, _⟩ => .checkMax
        | .inl ⟨3, _⟩ => .scanRight
        | .inl ⟨4, _⟩ => .acc
        | .inl ⟨5, _⟩ => .rej
        | .inr (.inl (.inl (r, g))) => .dblCheck r g
        | .inr (.inl (.inr (r, g))) => .dblWrite r g
        | .inr (.inr (.inl l)) => .guess l
        | .inr (.inr (.inr l)) => .rewind l
      invFun
        | .check0 => .inl ⟨0, by decide⟩
        | .fillOnes => .inl ⟨1, by decide⟩
        | .checkMax => .inl ⟨2, by decide⟩
        | .scanRight => .inl ⟨3, by decide⟩
        | .acc => .inl ⟨4, by decide⟩
        | .rej => .inl ⟨5, by decide⟩
        | .dblCheck r g => .inr (.inl (.inl (r, g)))
        | .dblWrite r g => .inr (.inl (.inr (r, g)))
        | .guess l => .inr (.inr (.inl l))
        | .rewind l => .inr (.inr (.inr l))
      left_inv := by
        rintro (⟨i, hi⟩ | ((⟨r, g⟩ | ⟨r, g⟩) | (l | l)))
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        all_goals rfl
      right_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | _ | _ | _ | _ | _) <;> rfl }

/-- Helper action keeping all tapes unchanged and transitioning to `q'`. -/
private def sipserStay {D : ℕ} (q' : SipserState D) (is : Option Bool)
    (ws : Fin 1 → Option Bool) : RandomAccessAltAction 1 (SipserState D) where
  nextState := q'
  indexWrite := is
  indexDir := 0
  workWrite := ws
  workDir := fun _ => 0

/-- The 1-work-tape `RandomAccessAltMachine` deciding `pow2SipserLang D` (`D ≥ 1`) in
`O(log n)` steps and at most `D - 1` alternations starting in an existential state. -/
private def sipserMachine (D : ℕ) (hD : 1 ≤ D) : RandomAccessAltMachine 1 (SipserState D) where
  q₀ := .check0
  kind
    | .acc => .accept
    | .rej => .reject
    | .guess lvl | .rewind lvl => if Even lvl.val then .existential else .universal
    | _ => .existential
  tr q ib is ws b :=
    match q with
    | .check0 =>
      match ib with
      | none => sipserStay .rej is ws
      | some _ =>
        { nextState := .dblCheck ⟨0, hD⟩ false
          indexWrite := some true
          indexDir := 0
          workWrite := ws
          workDir := fun _ => 0 }
    | .dblCheck rem geD =>
      match ib with
      | some _ =>
        if h : rem.val + 1 < D then
          { nextState := .dblWrite ⟨rem.val + 1, h⟩ geD
            indexWrite := some false
            indexDir := 1
            workWrite := ws
            workDir := fun _ => 0 }
        else
          { nextState := .dblWrite ⟨0, hD⟩ true
            indexWrite := some false
            indexDir := 1
            workWrite := fun _ => some true
            workDir := fun _ => 1 }
      | none =>
        if geD && decide (rem.val = 0) then
          { nextState := .fillOnes
            indexWrite := none
            indexDir := -1
            workWrite := ws
            workDir := fun _ => -1 }
        else sipserStay .rej is ws
    | .dblWrite rem geD =>
      { nextState := .dblCheck rem geD
        indexWrite := some true
        indexDir := 0
        workWrite := ws
        workDir := fun _ => 0 }
    | .fillOnes =>
      match is with
      | some _ =>
        { nextState := .fillOnes
          indexWrite := some true
          indexDir := -1
          workWrite := ws
          workDir := fun _ => 0 }
      | none =>
        { nextState := .checkMax
          indexWrite := none
          indexDir := 1
          workWrite := ws
          workDir := fun _ => 0 }
    | .checkMax =>
      match ib with
      | none => sipserStay .rej is ws
      | some _ => sipserStay .scanRight is ws
    | .scanRight =>
      match is with
      | some _ =>
        { nextState := .scanRight
          indexWrite := is
          indexDir := 1
          workWrite := ws
          workDir := fun _ => 0 }
      | none =>
        { nextState := .guess ⟨0, hD⟩
          indexWrite := none
          indexDir := -1
          workWrite := ws
          workDir := fun _ => 0 }
    | .guess lvl =>
      match ws 0 with
      | some _ =>
        { nextState := .guess lvl
          indexWrite := some b
          indexDir := -1
          workWrite := ws
          workDir := fun _ => -1 }
      | none =>
        if h : lvl.val + 1 < D then
          { nextState := .rewind ⟨lvl.val + 1, h⟩
            indexWrite := is
            indexDir := 0
            workWrite := ws
            workDir := fun _ => 1 }
        else
          match ib with
          | some true => sipserStay .acc is ws
          | _ => sipserStay .rej is ws
    | .rewind lvl =>
      match ws 0 with
      | some _ =>
        { nextState := .rewind lvl
          indexWrite := is
          indexDir := 0
          workWrite := ws
          workDir := fun _ => 1 }
      | none =>
        { nextState := .guess lvl
          indexWrite := is
          indexDir := 0
          workWrite := ws
          workDir := fun _ => -1 }
    | .acc => sipserStay .acc is ws
    | .rej => sipserStay .rej is ws

/-! #### Tape helpers and general `RandomAccessAltMachine` lemmas -/

private def pow2Tape (m : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < m then some false
  else if z = m then some true
  else none

private def onesTape (m : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < m then some true else none

private def fillTape (p m : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < p then some false
  else if (p : ℤ) ≤ z ∧ z < m then some true
  else none

/-- Tape holding `some (val.testBit z.toNat)` on `0 ≤ z < m` and `none` elsewhere. -/
private def valTape (m val : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < m then some (val.testBit z.toNat) else none

/-- Partially-filled index tape during Phase 1..D: cells `0 .. pos - 1` hold `some true`,
cells `pos .. m - 1` hold bits of `acc * 2 ^ pos`, and all other cells are blank. -/
private def partTape (m pos acc : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < pos then some true
  else if (pos : ℤ) ≤ z ∧ z < m then some ((acc * 2 ^ pos).testBit z.toNat)
  else none

/-- Helper constructor for configurations of `sipserMachine`. -/
private def sCfg {D : ℕ} (q : SipserState D) (it : ℤ → Option Bool) (ip : ℤ)
    (wt : ℤ → Option Bool) (wp : ℤ) (st : ℕ) : RandomAccessAltCfg 1 (SipserState D) where
  state := q
  indexTape := it
  indexPos := ip
  workTapes := fun _ => wt
  workTapePos := fun _ => wp
  steps := st

private def msbVal (bs : List Bool) : ℕ :=
  bs.foldl (fun a b => 2 * a + b.toNat) 0

private theorem msbVal_lt (bs : List Bool) : msbVal bs < 2 ^ bs.length := by
  have aux : ∀ (l : List Bool) (a : ℕ), l.foldl (fun x b => 2 * x + b.toNat) a <
      (a + 1) * 2 ^ l.length := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons b l ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons, pow_succ']
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      have h1 : (2 * a + b.toNat + 1) * 2 ^ l.length ≤ (a + 1) * (2 * 2 ^ l.length) := by
        have : 2 * a + b.toNat + 1 ≤ 2 * (a + 1) := by omega
        calc (2 * a + b.toNat + 1) * 2 ^ l.length
            ≤ (2 * (a + 1)) * 2 ^ l.length := Nat.mul_le_mul_right _ this
          _ = (a + 1) * (2 * 2 ^ l.length) := by ring
      exact (ih (2 * a + b.toNat)).trans_le h1
  simpa [msbVal] using aux bs 0

private theorem msbVal_cons_eq (acc : ℕ) (b : Bool) (bs : List Bool) :
    (2 * acc + b.toNat) * 2 ^ bs.length + msbVal bs =
      acc * 2 ^ (bs.length + 1) + msbVal (b :: bs) := by
  have hfold : ∀ (l : List Bool) (a : ℕ),
      l.foldl (fun x c => 2 * x + c.toNat) a = a * 2 ^ l.length + msbVal l := by
    intro l
    induction l with
    | nil => intro a; simp [msbVal]
    | cons c l ihl =>
      intro a
      simp only [List.foldl_cons, List.length_cons, pow_succ']
      rw [ihl (2 * a + c.toNat)]
      have h0 : msbVal (c :: l) = c.toNat * 2 ^ l.length + msbVal l := by
        simpa [msbVal] using ihl c.toNat
      rw [h0]; ring
  have h1 : msbVal (b :: bs) = b.toNat * 2 ^ bs.length + msbVal bs := by
    simpa [msbVal] using hfold bs b.toNat
  rw [h1, pow_succ']; ring

private theorem readIndexBits_eq_ofFn {tape : ℤ → Option Bool} {m fuel : ℕ}
    {f : Fin m → Bool} (hf : m + 1 ≤ fuel)
    (hval : ∀ i : Fin m, tape (i.val : ℤ) = some (f i)) (hend : tape (m : ℤ) = none) :
    readIndexBits tape fuel 0 = List.ofFn f := by
  have aux : ∀ (r i fu : ℕ) (hir : i + r = m), r + 1 ≤ fu →
      readIndexBits tape fu i = List.ofFn fun j : Fin r => f ⟨i + j.val, by omega⟩ := by
    intro r
    induction r with
    | zero =>
      intro i fu hir hfu
      obtain rfl : i = m := by omega
      obtain ⟨f', rfl⟩ : ∃ f', fu = f' + 1 := ⟨fu - 1, by omega⟩
      rw [readIndexBits, hend]; simp
    | succ r ih =>
      intro i fu hir hfu
      obtain ⟨f', rfl⟩ : ∃ f', fu = f' + 1 := ⟨fu - 1, by omega⟩
      rw [readIndexBits, hval ⟨i, by omega⟩, ih (i + 1) f' (by omega) (by omega), List.ofFn_succ]
      refine congrArg₂ List.cons (by simp) (congrArg List.ofFn (funext fun j => ?_))
      exact congrArg f (Fin.ext (by simp only [Fin.val_succ]; omega))
  simpa using aux m 0 fuel (zero_add m) hf

private theorem readIndexBits_pow2Tape (m fuel : ℕ) (hf : m + 2 ≤ fuel) :
    readIndexBits (pow2Tape m) fuel 0 = List.replicate m false ++ [true] := by
  rw [readIndexBits_eq_ofFn (m := m + 1) (f := fun i : Fin (m + 1) => decide (i.val = m)) hf]
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_ofFn, List.length_ofFn] at hi ⊢
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp [him]), List.getElem_replicate]
      exact decide_eq_false (by omega)
    · have heq : i = m := by omega
      subst heq
      simp [List.getElem_append_right]
  · intro i
    by_cases him : i.val < m
    · have hne : i.val ≠ m := by omega
      simp only [pow2Tape, Nat.cast_nonneg, true_and, ite_eq_left (by omega : (i.val : ℤ) < m),
        decide_eq_false hne]
    · have heq : i.val = m := by omega
      simp [pow2Tape, heq]
  · simp only [pow2Tape]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem lsbValue_replicate_false_append_true (m : ℕ) :
    lsbValue (List.replicate m false ++ [true]) = 2 ^ m := by
  simp [lsbValue_append]

private theorem readIndexBits_onesTape (m fuel : ℕ) (hf : m + 1 ≤ fuel) :
    readIndexBits (onesTape m) fuel 0 = List.replicate m true := by
  rw [readIndexBits_eq_ofFn (m := m) (f := fun _ : Fin m => true) hf]
  · exact List.ofFn_const m true
  · intro i; simp only [onesTape, Nat.cast_nonneg, true_and,
      ite_eq_left (by omega : (i.val : ℤ) < m)]
  · simp [onesTape]

private theorem readIndexBits_valTape (m val fuel : ℕ) (hf : m + 1 ≤ fuel) :
    readIndexBits (valTape m val) fuel 0 = List.ofFn fun i : Fin m => val.testBit i.val :=
  readIndexBits_eq_ofFn hf
    (fun i => by simp only [valTape, Nat.cast_nonneg, true_and,
      ite_eq_left (by omega : (i.val : ℤ) < m), Int.toNat_natCast])
    (by simp [valTape])

private theorem split_last_of_len {l : List Bool} {n : ℕ} (h : l.length = n + 1) :
    ∃ p b, p.length = n ∧ l = p ++ [b] := by
  have hne : l ≠ [] := by
    intro h0
    rw [h0] at h
    simp at h
  refine ⟨l.dropLast, l.getLast hne, ?_, (List.dropLast_append_getLast hne).symm⟩
  rw [List.length_dropLast, h]
  omega

private theorem split_mid_of_len {l : List Bool} {a b c : ℕ}
    (h : l.length = a + (1 + (b + c))) :
    ∃ p1 b1 p2 p3, p1.length = a ∧ p2.length = b ∧ p3.length = c ∧
      l = p1 ++ b1 :: (p2 ++ p3) := by
  set p1 := l.take a
  set r1 := l.drop a
  have hr1 : r1.length = 1 + (b + c) := by
    rw [List.length_drop, h]
    omega
  rcases h1 : r1 with _ | ⟨b1, r2⟩
  · rw [h1] at hr1
    simp only [List.length_nil] at hr1
    omega
  · have hr2 : r2.length = b + c := by
      rw [h1, List.length_cons] at hr1
      omega
    refine ⟨p1, b1, r2.take b, r2.drop b, by rw [List.length_take, h]; omega,
      by rw [List.length_take, hr2]; omega, by rw [List.length_drop, hr2]; omega, ?_⟩
    have h2 : r2 = r2.take b ++ r2.drop b := (List.take_append_drop _ _).symm
    rw [← h2, ← h1]
    exact (List.take_append_drop _ _).symm

private theorem acceptsWithin_det_step {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (w : List Bool) (t : ℕ) (cfg cfg' : RandomAccessAltCfg k State)
    (hlive : M.kind cfg.state = .existential ∨ M.kind cfg.state = .universal)
    (hnext : ∀ b, M.next w b cfg = cfg') :
    M.AcceptsWithin w (t + 1) cfg ↔ M.AcceptsWithin w t cfg' := by
  simp only [RandomAccessAltMachine.AcceptsWithin]
  rcases hlive with h | h <;> simp only [h, hnext, exists_const, forall_const]

private def DetRun {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (w : List Bool) (t : ℕ) (cfg cfg' : RandomAccessAltCfg k State) : Prop :=
  (∀ bs : List Bool, bs.length = t → M.stepCoins w bs cfg = cfg' ∧ M.altCount w bs cfg = 0) ∧
  (∀ rem, M.AcceptsWithin w (t + rem) cfg ↔ M.AcceptsWithin w rem cfg')

private theorem DetRun.refl {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (w : List Bool) (cfg : RandomAccessAltCfg k State) : DetRun M w 0 cfg cfg :=
  ⟨fun bs hbs => by cases bs <;> simp_all [RandomAccessAltMachine.stepCoins,
    RandomAccessAltMachine.altCount], fun _ => by simp⟩

private theorem DetRun.single {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {w : List Bool} {cfg cfg' : RandomAccessAltCfg k State}
    (hlive : M.kind cfg.state = .existential ∨ M.kind cfg.state = .universal)
    (hnext : ∀ b, M.next w b cfg = cfg') (halt : M.altStep cfg.state cfg'.state = 0) :
    DetRun M w 1 cfg cfg' := by
  refine ⟨fun bs hbs => ?_, fun rem => by
    rw [show 1 + rem = rem + 1 by omega]
    exact acceptsWithin_det_step M w rem cfg cfg' hlive hnext⟩
  rcases bs with _ | ⟨b, _ | _⟩ <;> simp only [List.length_nil, List.length_cons] at hbs
  · omega
  · simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, hnext, halt,
      add_zero, and_self]
  · omega

private theorem DetRun.trans {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {w : List Bool} {t₁ t₂ : ℕ} {c₀ c₁ c₂ : RandomAccessAltCfg k State}
    (h₁ : DetRun M w t₁ c₀ c₁) (h₂ : DetRun M w t₂ c₁ c₂) :
    DetRun M w (t₁ + t₂) c₀ c₂ := by
  refine ⟨fun bs hbs => ?_, fun rem => by rw [Nat.add_assoc, h₁.2, h₂.2]⟩
  have hsp : bs = bs.take t₁ ++ bs.drop t₁ := (List.take_append_drop t₁ bs).symm
  obtain ⟨hs₁, ha₁⟩ := h₁.1 (bs.take t₁) (by rw [List.length_take]; omega)
  obtain ⟨hs₂, ha₂⟩ := h₂.1 (bs.drop t₁) (by rw [List.length_drop]; omega)
  rw [hsp, stepCoins_append, hs₁, hs₂, altCount_append, hs₁, ha₁, ha₂]
  exact ⟨rfl, rfl⟩

private theorem det_loop_run {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (w : List Bool) (r : ℕ) (cfg : ℕ → RandomAccessAltCfg k State)
    (hlive : ∀ j < r, M.kind (cfg j).state = .existential ∨ M.kind (cfg j).state = .universal)
    (hstep : ∀ j < r, ∀ b, M.next w b (cfg j) = cfg (j + 1))
    (halt : ∀ j < r, M.altStep (cfg j).state (cfg (j + 1)).state = 0) :
    DetRun M w r (cfg 0) (cfg r) := by
  induction r generalizing cfg with
  | zero => exact DetRun.refl M w (cfg 0)
  | succ r ih =>
    have h := (DetRun.single (hlive 0 (Nat.succ_pos r)) (hstep 0 (Nat.succ_pos r))
        (halt 0 (Nat.succ_pos r))).trans
      (ih (fun j => cfg (j + 1)) (fun j hj => hlive (j + 1) (by omega))
        (fun j hj => hstep (j + 1) (by omega)) (fun j hj => halt (j + 1) (by omega)))
    rwa [Nat.add_comm 1 r] at h

/-! #### Modular phase lemmas for `sipserMachine` -/

private theorem sipser_rewind {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (k : ℕ)
    (lvl : Fin D) (it : ℤ → Option Bool) (ip : ℤ) (st : ℕ) :
    DetRun (sipserMachine D hD) w (k + 1)
      (sCfg (.rewind lvl) it ip (onesTape k) 0 st)
      (sCfg (.guess lvl) it ip (onesTape k) ((k : ℤ) - 1) (st + k + 1)) := by
  set M := sipserMachine D hD
  have hlive : M.kind (.rewind lvl) = .existential ∨ M.kind (.rewind lvl) = .universal := by
    dsimp only [M, sipserMachine]
    split_ifs <;> simp
  have hrun := det_loop_run M w k (fun j => sCfg (.rewind lvl) it ip (onesTape k) (j : ℤ) (st + j))
    (fun _ _ => hlive) (fun j hj b => by
      unfold RandomAccessAltMachine.next
      have hws : onesTape k (j : ℤ) = some true := by
        simp only [onesTape, Nat.cast_nonneg, true_and, ite_eq_left (by omega : (j : ℤ) < k)]
      have hupd : Function.update (onesTape k) (j : ℤ) (some true) = onesTape k := by
        rw [← hws, Function.update_eq_self]
      by_cases hev : Even lvl.val <;>
        simp only [sCfg, M, sipserMachine, hev, ↓reduceIte, hws, SignType.coe_zero,
          SignType.coe_one, add_zero, Function.update_eq_self, hupd, Nat.cast_add, Nat.cast_one,
          Nat.add_assoc])
    (fun _ _ => by
      simp only [RandomAccessAltMachine.altStep, sCfg]
      rcases hlive with hl | hl <;> simp [hl])
  have hexit (b : Bool) : M.next w b (sCfg (.rewind lvl) it ip (onesTape k) (k : ℤ) (st + k)) =
      sCfg (.guess lvl) it ip (onesTape k) ((k : ℤ) - 1) (st + k + 1) := by
    unfold RandomAccessAltMachine.next
    have hws : onesTape k (k : ℤ) = none := by simp [onesTape]
    have hupd : Function.update (onesTape k) (k : ℤ) none = onesTape k := by
      rw [← hws, Function.update_eq_self]
    by_cases hev : Even lvl.val <;>
      simp only [sCfg, M, sipserMachine, hev, ↓reduceIte, hws, SignType.coe_zero,
        SignType.coe_neg_one, add_zero, Function.update_eq_self, hupd, sub_eq_add_neg]
  have halt : M.altStep (.rewind lvl) (.guess lvl) = 0 := by
    simp only [RandomAccessAltMachine.altStep, M, sipserMachine]
    split_ifs <;> rfl
  exact (by simpa only [Nat.cast_zero, add_zero] using hrun : DetRun M w k _ _).trans
    (DetRun.single hlive hexit halt)

private theorem sipser_guess_step {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (m k : ℕ)
    (lvl : Fin D) (base j : ℕ) (hj : j < k) (hbm : base + k ≤ m)
    (acc : ℕ) (b : Bool) (st : ℕ) :
    (sipserMachine D hD).next w b
      (sCfg (.guess lvl) (partTape m (base + j + 1) acc) ((base + j : ℕ) : ℤ)
        (onesTape k) (j : ℤ) st) =
    sCfg (.guess lvl) (partTape m (base + j) (2 * acc + b.toNat)) (((base + j : ℕ) : ℤ) - 1)
      (onesTape k) ((j : ℤ) - 1) (st + 1) := by
  unfold RandomAccessAltMachine.next
  have hws : onesTape k (j : ℤ) = some true := by
    simp only [onesTape, Nat.cast_nonneg, true_and, ite_eq_left (by omega : (j : ℤ) < k)]
  have hupd : Function.update (onesTape k) (j : ℤ) (some true) = onesTape k := by
    rw [← hws, Function.update_eq_self]
  have htape : Function.update (partTape m (base + j + 1) acc) ((base + j : ℕ) : ℤ) (some b) =
      partTape m (base + j) (2 * acc + b.toNat) := by
    funext z
    by_cases hz : z = ((base + j : ℕ) : ℤ)
    · subst hz
      rw [Function.update_self]
      simp only [partTape, Nat.cast_nonneg, lt_irrefl, and_false, ↓reduceIte, le_refl, true_and,
        ite_eq_left (by omega : ((base + j : ℕ) : ℤ) < m), Int.toNat_natCast]
      congr 1
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
        Nat.mul_add_mod_self_left]
      cases b <;> decide
    · rw [Function.update_of_ne hz]
      simp only [partTape]
      by_cases hlt : 0 ≤ z ∧ z < ((base + j : ℕ) : ℤ)
      · rw [ite_eq_left ⟨hlt.1, by omega⟩, ite_eq_left hlt]
      · rw [ite_eq_right (by omega : ¬ (0 ≤ z ∧ z < ((base + j + 1 : ℕ) : ℤ))), ite_eq_right hlt]
        have hge : (((base + j + 1 : ℕ) : ℤ) ≤ z ∧ z < m) ↔
            (((base + j : ℕ) : ℤ) ≤ z ∧ z < m) := by omega
        by_cases hmid : ((base + j : ℕ) : ℤ) ≤ z ∧ z < m
        · rw [ite_eq_left (hge.2 hmid), ite_eq_left hmid]
          congr 1
          have hgt : base + j + 1 ≤ z.toNat := by omega
          have hpow : 2 ^ z.toNat = 2 ^ (base + j) * 2 ^ (z.toNat - (base + j)) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          have hpow1 : 2 ^ (z.toNat - (base + j)) = 2 * 2 ^ (z.toNat - (base + j + 1)) := by
            rw [show z.toNat - (base + j) = (z.toNat - (base + j + 1)) + 1 by omega, pow_succ']
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          congr 2
          have hL : acc * 2 ^ (base + j + 1) / 2 ^ z.toNat =
              acc / 2 ^ (z.toNat - (base + j + 1)) := by
            rw [hpow, hpow1, pow_succ', ← Nat.mul_assoc,
              show acc * 2 * 2 ^ (base + j) = (2 * 2 ^ (base + j)) * acc by ring,
              show 2 ^ (base + j) * (2 * 2 ^ (z.toNat - (base + j + 1))) =
                (2 * 2 ^ (base + j)) * 2 ^ (z.toNat - (base + j + 1)) by ring,
              Nat.mul_div_mul_left _ _ (by positivity)]
          have hR : (2 * acc + b.toNat) * 2 ^ (base + j) / 2 ^ z.toNat =
              acc / 2 ^ (z.toNat - (base + j + 1)) := by
            rw [hpow, Nat.mul_comm (2 * acc + b.toNat),
              Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _), hpow1, ← Nat.div_div_eq_div_mul,
              show 2 * acc + b.toNat = b.toNat + 2 * acc by omega,
              Nat.add_mul_div_left _ _ (by decide : 0 < 2),
              Nat.div_eq_of_lt (by cases b <;> decide : b.toNat < 2), zero_add]
          rw [hL, hR]
        · rw [ite_eq_right (mt hge.1 hmid), ite_eq_right hmid]
  by_cases hev : Even lvl.val <;>
    simp only [sCfg, sipserMachine, hev, ↓reduceIte, hws, SignType.coe_neg_one, htape, hupd,
      sub_eq_add_neg]

private theorem sipser_guess_block {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (m k : ℕ)
    (lvl : Fin D) (base r acc st : ℕ) (hr : r ≤ k) (hbm : base + k ≤ m) :
    (∀ bs : List Bool, bs.length = r →
      (sipserMachine D hD).stepCoins w bs
        (sCfg (.guess lvl) (partTape m (base + r) acc) ((base + r : ℕ) - 1)
          (onesTape k) ((r : ℤ) - 1) st) =
        sCfg (.guess lvl) (partTape m base (acc * 2 ^ r + msbVal bs)) ((base : ℤ) - 1)
          (onesTape k) (-1) (st + r) ∧
      (sipserMachine D hD).altCount w bs
        (sCfg (.guess lvl) (partTape m (base + r) acc) ((base + r : ℕ) - 1)
          (onesTape k) ((r : ℤ) - 1) st) = 0) ∧
    (∀ rem, (sipserMachine D hD).AcceptsWithin w (r + rem)
        (sCfg (.guess lvl) (partTape m (base + r) acc) ((base + r : ℕ) - 1)
          (onesTape k) ((r : ℤ) - 1) st) ↔
      if Even lvl.val then
        ∃ i : Fin (2 ^ r), (sipserMachine D hD).AcceptsWithin w rem
          (sCfg (.guess lvl) (partTape m base (acc * 2 ^ r + i.val)) ((base : ℤ) - 1)
            (onesTape k) (-1) (st + r))
      else
        ∀ i : Fin (2 ^ r), (sipserMachine D hD).AcceptsWithin w rem
          (sCfg (.guess lvl) (partTape m base (acc * 2 ^ r + i.val)) ((base : ℤ) - 1)
            (onesTape k) (-1) (st + r))) := by
  set M := sipserMachine D hD
  induction r generalizing acc st with
  | zero =>
    refine ⟨fun bs hbs => ?_, fun rem => ?_⟩
    · cases bs with
      | nil => simp [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, msbVal]
      | cons _ _ => simp at hbs
    · simp only [add_zero, pow_zero, mul_one, zero_add, Nat.cast_zero, zero_sub]
      split_ifs
      · exact ⟨fun h => ⟨⟨0, Nat.zero_lt_one⟩, by simpa using h⟩,
          fun ⟨i, hi⟩ => by simpa [show i.val = 0 by omega] using hi⟩
      · exact ⟨fun h i => by simpa [show i.val = 0 by omega] using h,
          fun h => by simpa using h ⟨0, Nat.zero_lt_one⟩⟩
  | succ r ih =>
    have hstep (b : Bool) : M.next w b (sCfg (.guess lvl) (partTape m (base + (r + 1)) acc)
        ((base + (r + 1) : ℕ) - 1) (onesTape k) ((r + 1 : ℕ) - 1) st) =
        sCfg (.guess lvl) (partTape m (base + r) (2 * acc + b.toNat)) ((base + r : ℕ) - 1)
          (onesTape k) ((r : ℤ) - 1) (st + 1) := by
      rw [show ((base + (r + 1) : ℕ) : ℤ) - 1 = ((base + r : ℕ) : ℤ) by push_cast; omega,
        show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by push_cast; omega]
      exact sipser_guess_step hD w m k lvl base r (by omega) hbm acc b st
    refine ⟨fun bs hbs => ?_, fun rem => ?_⟩
    · cases bs with
      | nil => simp at hbs
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hbs
        obtain ⟨h1, h2⟩ := (ih (2 * acc + b.toNat) (st + 1) (by omega)).1 bs hbs
        rw [RandomAccessAltMachine.stepCoins, hstep b, h1, RandomAccessAltMachine.altCount,
          hstep b, h2]
        refine ⟨?_, ?_⟩
        · congr 1
          · rw [← hbs, msbVal_cons_eq acc b bs, hbs]
          · omega
        · simp only [RandomAccessAltMachine.altStep, sCfg, M, sipserMachine]
          split_ifs <;> rfl
    · rw [show r + 1 + rem = (r + rem) + 1 by omega, RandomAccessAltMachine.AcceptsWithin]
      change (match if Even lvl.val then AltStateKind.existential else .universal with
        | .accept => True | .reject => False
        | .existential => ∃ b, _ | .universal => ∀ b, _) ↔ _
      have hsplit (i : Fin (2 ^ (r + 1))) :
          let b : Bool := decide (2 ^ r ≤ i.val)
          i.val - b.toNat * 2 ^ r < 2 ^ r ∧
          (2 * acc + b.toNat) * 2 ^ r + (i.val - b.toNat * 2 ^ r) = acc * 2 ^ (r + 1) + i.val := by
        have hilt : i.val < 2 * 2 ^ r := by simpa [pow_succ'] using i.isLt
        have h2r : acc * 2 ^ (r + 1) = 2 * acc * 2 ^ r := by
          rw [pow_succ']
          ring
        by_cases hge : 2 ^ r ≤ i.val
        · simp only [hge, decide_true, Bool.toNat_true, one_mul]
          exact ⟨by omega, by rw [h2r, Nat.add_mul, one_mul]; omega⟩
        · simp only [hge, decide_false, Bool.toNat_false, zero_mul, Nat.sub_zero, add_zero]
          exact ⟨by omega, by rw [h2r]⟩
      have hjoin_lt (b : Bool) (i : Fin (2 ^ r)) : b.toNat * 2 ^ r + i.val < 2 ^ (r + 1) :=
        mul_pow_add_lt (by cases b <;> decide : b.toNat < 2) i.isLt
      have hjoin_eq (b : Bool) (i : Fin (2 ^ r)) :
          acc * 2 ^ (r + 1) + (b.toNat * 2 ^ r + i.val) = (2 * acc + b.toNat) * 2 ^ r + i.val := by
        rw [pow_succ']
        ring
      have hst : st + (r + 1) = st + 1 + r := by omega
      by_cases hev : Even lvl.val
      · simp only [hev, ↓reduceIte, hstep, (ih _ _ (by omega)).2 rem, hst]
        refine ⟨fun ⟨b, i, hi⟩ => ⟨⟨b.toNat * 2 ^ r + i.val, hjoin_lt b i⟩,
            by simpa only [hjoin_eq b i] using hi⟩,
          fun ⟨i, hi⟩ => ?_⟩
        obtain ⟨hi_lt, heq⟩ := hsplit i
        exact ⟨decide (2 ^ r ≤ i.val), ⟨i.val - (decide (2 ^ r ≤ i.val)).toNat * 2 ^ r, hi_lt⟩,
          by simpa only [heq] using hi⟩
      · simp only [hev, ↓reduceIte, hstep, (ih _ _ (by omega)).2 rem, hst]
        refine ⟨fun hall i => ?_, fun hall b i =>
          by simpa only [hjoin_eq b i] using hall ⟨b.toNat * 2 ^ r + i.val, hjoin_lt b i⟩⟩
        obtain ⟨hi_lt, heq⟩ := hsplit i
        simpa only [heq] using
          hall (decide (2 ^ r ≤ i.val)) ⟨i.val - (decide (2 ^ r ≤ i.val)).toNat * 2 ^ r, hi_lt⟩

private theorem sipser_leaf_step {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (m k : ℕ)
    (lvl : Fin D) (hlvl_last : ¬ lvl.val + 1 < D) (addr st : ℕ)
    (haddr_lt : addr < 2 ^ m) (hst : m ≤ st) (b : Bool) :
    (sipserMachine D hD).next w b
        (sCfg (.guess lvl) (partTape m 0 addr) (-1) (onesTape k) (-1) st) =
      sCfg (if w[addr]? = some true then .acc else .rej) (partTape m 0 addr) (-1)
        (onesTape k) (-1) (st + 1) := by
  have hpart0 : partTape m 0 addr = valTape m addr := by
    funext z
    simp only [partTape, valTape, pow_zero, mul_one]
    split_ifs <;> first | rfl | omega
  have hia : (sCfg (.guess lvl) (partTape m 0 addr) (-1) (onesTape k) (-1) st).indexAddr =
      addr := by
    unfold RandomAccessAltCfg.indexAddr
    simp only [sCfg, hpart0]
    rw [readIndexBits_valTape m addr (st + 1) (by omega), ← lowBits_eq_ofFn,
      lsbValue_lowBits haddr_lt]
  have hws : onesTape k (-1 : ℤ) = none := by simp [onesTape]
  have hupd : Function.update (onesTape k) (-1 : ℤ) none = onesTape k := by
    rw [← hws, Function.update_eq_self]
  unfold RandomAccessAltMachine.next
  rw [hia]
  by_cases hev : Even lvl.val <;> (
    simp only [sCfg, sipserMachine, hev, ↓reduceIte, hws, hlvl_last, ↓reduceDIte]
    cases hq : w[addr]? with
    | none => simp [sipserStay, hupd]
    | some bit => cases bit <;> simp [sipserStay, hupd])

private theorem sipser_guess_exit {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (k : ℕ)
    (lvl : Fin D) (hnext : lvl.val + 1 < D) (it : ℤ → Option Bool) (ip : ℤ) (st : ℕ) (b : Bool) :
    (sipserMachine D hD).next w b (sCfg (.guess lvl) it ip (onesTape k) (-1) st) =
      sCfg (.rewind ⟨lvl.val + 1, hnext⟩) it ip (onesTape k) 0 (st + 1) := by
  unfold RandomAccessAltMachine.next
  have hws : onesTape k (-1 : ℤ) = none := by simp [onesTape]
  have hupd : Function.update (onesTape k) (-1 : ℤ) none = onesTape k := by
    rw [← hws, Function.update_eq_self]
  by_cases hev : Even lvl.val <;>
    simp only [sCfg, sipserMachine, hev, ↓reduceIte, hws, hnext, ↓reduceDIte,
      SignType.coe_zero, SignType.coe_one, add_zero, neg_add_cancel,
      Function.update_eq_self, hupd]

private theorem sipser_levels_leaf {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (m k : ℕ)
    (hm_eq_Dk : m = D * k) (hn_eq : w.length = 2 ^ m)
    (acc st : ℕ) (hacc_lt : acc < 2 ^ ((D - 1) * k)) (hst : m ≤ st) :
    let lvl : Fin D := ⟨D - 1, by omega⟩
    let cfgL := sCfg (.guess lvl) (partTape m k acc) ((k : ℕ) - 1)
      (onesTape k) ((k : ℤ) - 1) st
    (∀ bs : List Bool, bs.length = k + 1 →
      (sipserMachine D hD).IsHalted ((sipserMachine D hD).stepCoins w bs cfgL).state ∧
      (sipserMachine D hD).altCount w bs cfgL ≤ 0) ∧
    ((sipserMachine D hD).AcceptsWithin w (k + 1) cfgL ↔
      altPowProp (decide (Even lvl.val)) 1 (2 ^ k) fun q : Fin ((2 ^ k) ^ 1) =>
        w.getD (acc * (2 ^ k) ^ 1 + q.val) false) := by
  set M := sipserMachine D hD
  set lvl : Fin D := ⟨D - 1, by omega⟩
  have hlvl_last : ¬ (lvl.val + 1 < D) := by simp [lvl]; omega
  have hliveG : M.kind (.guess lvl) = .existential ∨ M.kind (.guess lvl) = .universal := by
    dsimp only [M, sipserMachine]
    split_ifs <;> simp
  have hbm : 0 + k ≤ m := by rw [hm_eq_Dk]; nlinarith
  have haddr_m {v : ℕ} (hv : v < 2 ^ k) : acc * 2 ^ k + v < 2 ^ m :=
    (mul_add_lt_mul hacc_lt hv).trans_eq (by
      rw [← pow_add, show (D - 1) * k + k = m by
        rw [← Nat.add_one_mul, show D - 1 + 1 = D by omega, hm_eq_Dk]])
  obtain ⟨hgbRun, hgbAcc⟩ := sipser_guess_block hD w m k lvl 0 k acc st le_rfl hbm
  simp only [zero_add, Nat.cast_zero, zero_sub] at hgbRun hgbAcc
  refine ⟨fun bs hbs => ?_, ?_⟩
  · obtain ⟨p1, b, hp1, rfl⟩ := split_last_of_len hbs
    obtain ⟨h1, h2⟩ := hgbRun p1 hp1
    have hlv := sipser_leaf_step hD w m k lvl hlvl_last (acc * 2 ^ k + msbVal p1) (st + k)
      (haddr_m (hp1 ▸ msbVal_lt p1)) (by omega) b
    rw [stepCoins_append, h1, RandomAccessAltMachine.stepCoins, hlv,
      RandomAccessAltMachine.stepCoins, altCount_append, h1, h2, zero_add,
      RandomAccessAltMachine.altCount, hlv, RandomAccessAltMachine.altCount]
    refine ⟨?_, ?_⟩
    · split_ifs <;> simp [RandomAccessAltMachine.IsHalted, M, sipserMachine, sCfg]
    · simp only [RandomAccessAltMachine.altStep, sCfg, M, sipserMachine]
      split_ifs <;> simp
  · rw [hgbAcc 1]
    have hacc_leaf (i : Fin (2 ^ k)) :
        M.AcceptsWithin w 1 (sCfg (.guess lvl) (partTape m 0 (acc * 2 ^ k + i.val)) (-1)
          (onesTape k) (-1) (st + k)) ↔
        w.getD (acc * (2 ^ k) ^ 1 + (i.val * (2 ^ k) ^ 0 + 0)) false = true := by
      simp only [pow_one, pow_zero, mul_one, add_zero]
      rw [acceptsWithin_det_step M w 0 _ _ hliveG
        (sipser_leaf_step hD w m k lvl hlvl_last _ _ (haddr_m i.isLt) (by omega))]
      have hltw : acc * 2 ^ k + i.val < w.length := hn_eq ▸ haddr_m i.isLt
      simp only [RandomAccessAltMachine.AcceptsWithin, M, sipserMachine, sCfg,
        List.getElem?_eq_getElem hltw, List.getD_eq_getElem _ _ hltw]
      cases w[acc * 2 ^ k + i.val]'hltw <;> simp
    by_cases hev : Even lvl.val
    · simp only [hev, ↓reduceIte, decide_true, altPowProp]
      exact exists_congr hacc_leaf
    · simp only [hev, ↓reduceIte, decide_false, Bool.false_eq_true, altPowProp]
      exact forall_congr' hacc_leaf

private theorem sipser_levels {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (m k : ℕ)
    (hm_eq_Dk : m = D * k) (hn_eq : w.length = 2 ^ m) :
    ∀ (r : ℕ) (_hr1 : 1 ≤ r) (_hrD : r ≤ D) (acc st : ℕ),
      acc < 2 ^ ((D - r) * k) → m ≤ st →
      let lvl : Fin D := ⟨D - r, by omega⟩
      let cfgL := sCfg (.guess lvl) (partTape m (r * k) acc) ((r * k : ℕ) - 1)
        (onesTape k) ((k : ℤ) - 1) st
      (∀ bs : List Bool, bs.length = (2 * r - 1) * (k + 1) →
        (sipserMachine D hD).IsHalted ((sipserMachine D hD).stepCoins w bs cfgL).state ∧
        (sipserMachine D hD).altCount w bs cfgL ≤ r - 1) ∧
      ((sipserMachine D hD).AcceptsWithin w ((2 * r - 1) * (k + 1)) cfgL ↔
        altPowProp (decide (Even lvl.val)) r (2 ^ k) fun q : Fin ((2 ^ k) ^ r) =>
          w.getD (acc * (2 ^ k) ^ r + q.val) false) := by
  set M := sipserMachine D hD
  have hliveG (l : Fin D) : M.kind (.guess l) = .existential ∨ M.kind (.guess l) = .universal := by
    dsimp only [M, sipserMachine]
    split_ifs <;> simp
  intro r
  induction r with
  | zero => intro hr1; omega
  | succ r ih =>
    intro _ hrD acc st hacc_lt hst
    cases r with
    | zero =>
      simpa only [Nat.zero_add, one_mul, Nat.sub_self,
          show (2 * 1 - 1) * (k + 1) = k + 1 by omega, M] using
        sipser_levels_leaf hD w m k hm_eq_Dk hn_eq acc st hacc_lt hst
    | succ r' =>
      set lvl : Fin D := ⟨D - (r' + 2), by omega⟩
      have hbm : (r' + 1) * k + k ≤ m := by rw [hm_eq_Dk]; nlinarith
      have hbase_eq : (r' + 2) * k = (r' + 1) * k + k := by ring
      have hacc_step {v : ℕ} (hv : v < 2 ^ k) : acc * 2 ^ k + v < 2 ^ ((D - (r' + 1)) * k) :=
        (mul_add_lt_mul hacc_lt hv).trans_eq (by
          rw [← pow_add, show (D - (r' + 2)) * k + k = (D - (r' + 1)) * k by
            rw [← Nat.add_one_mul, show D - (r' + 2) + 1 = D - (r' + 1) by omega]])
      obtain ⟨hgbRun, hgbAcc⟩ := sipser_guess_block hD w m k lvl ((r' + 1) * k) k acc st le_rfl hbm
      have hlvl_next : lvl.val + 1 < D := by simp [lvl]; omega
      set lvl' : Fin D := ⟨lvl.val + 1, hlvl_next⟩
      have hlvl'_eq : lvl' = ⟨D - (r' + 1), by omega⟩ := Fin.ext (by simp [lvl', lvl]; omega)
      have hlt_eq : (2 * (r' + 2) - 1) * (k + 1) =
          k + (1 + ((k + 1) + (2 * (r' + 1) - 1) * (k + 1))) := by
        rw [show 2 * (r' + 2) - 1 = 2 + (2 * (r' + 1) - 1) by omega, Nat.add_mul]
        ring
      have hstep_alt1 : M.altStep (.guess lvl) (.rewind lvl') ≤ 1 := by
        unfold RandomAccessAltMachine.altStep
        cases M.kind _ <;> cases M.kind _ <;> decide
      refine ⟨fun bs hbs => ?_, ?_⟩
      · obtain ⟨p1, bEx, p2, p3, hp1, hp2, hp3, hbs_eq⟩ := split_mid_of_len (hbs.trans hlt_eq)
        obtain ⟨hg1, hg2⟩ := hgbRun p1 hp1
        set v := msbVal p1
        obtain ⟨hrew1, hrew2⟩ := (sipser_rewind hD w k lvl'
          (partTape m ((r' + 1) * k) (acc * 2 ^ k + v))
          (((r' + 1) * k : ℕ) - 1) (st + k + 1)).1 p2 hp2
        obtain ⟨hih1, hih2⟩ := (ih (by omega) (by omega) (acc * 2 ^ k + v)
          (st + k + 1 + k + 1) (hacc_step (hp1 ▸ msbVal_lt p1)) (by omega)).1 p3 hp3
        rw [← hlvl'_eq] at hih1 hih2
        rw [hbs_eq, hbase_eq, stepCoins_append, hg1, RandomAccessAltMachine.stepCoins,
          sipser_guess_exit hD w k lvl hlvl_next _ _ _ bEx, stepCoins_append, hrew1,
          altCount_append, hg1, hg2, zero_add, RandomAccessAltMachine.altCount,
          sipser_guess_exit hD w k lvl hlvl_next _ _ _ bEx, altCount_append, hrew1, hrew2,
          zero_add]
        exact ⟨hih1, by dsimp only [sCfg, lvl'] at *; omega⟩
      · rw [hlt_eq, hbase_eq, hgbAcc]
        have hbranch (i : Fin (2 ^ k)) :
            M.AcceptsWithin w (1 + ((k + 1) + (2 * (r' + 1) - 1) * (k + 1)))
              (sCfg (.guess lvl) (partTape m ((r' + 1) * k) (acc * 2 ^ k + i.val))
                (((r' + 1) * k : ℕ) - 1) (onesTape k) (-1) (st + k)) ↔
            altPowProp (!decide (Even lvl.val)) (r' + 1) (2 ^ k)
              fun q : Fin ((2 ^ k) ^ (r' + 1)) =>
                w.getD (acc * (2 ^ k) ^ (r' + 2) + (i.val * (2 ^ k) ^ (r' + 1) + q.val)) false := by
          rw [Nat.add_comm 1, acceptsWithin_det_step M w _ _ _ (hliveG lvl)
              (sipser_guess_exit hD w k lvl hlvl_next _ _ _),
            (sipser_rewind hD w k lvl' _ _ _).2 _]
          have hih := (ih (by omega) (by omega) (acc * 2 ^ k + i.val)
            (st + k + 1 + k + 1) (hacc_step i.isLt) (by omega)).2
          rw [← hlvl'_eq] at hih
          rw [hih, show decide (Even lvl'.val) = !decide (Even lvl.val) by
            simp only [lvl', Nat.even_add_one]
            by_cases h : Even lvl.val <;> simp [h]]
          exact altPowProp_congr fun q =>
            congrArg (w.getD · false) (by rw [pow_succ' (2 ^ k) (r' + 1)]; ring)
        by_cases hev : Even lvl.val
        · rw [ite_eq_left hev, decide_eq_true hev]
          conv_rhs => unfold altPowProp
          rw [ite_eq_left rfl]
          exact exists_congr fun i => by
            simpa only [hev, decide_true, Bool.not_true] using hbranch i
        · rw [ite_eq_right hev, decide_eq_false hev]
          conv_rhs => unfold altPowProp
          rw [ite_eq_right (by decide)]
          exact forall_congr' fun i => by
            simpa only [hev, decide_false, Bool.not_false] using hbranch i

private theorem sipser_pow2_addr {D : ℕ} (q : SipserState D) (j : ℕ) (ip : ℤ)
    (wt : ℤ → Option Bool) (wp : ℤ) (st : ℕ) (hst : j + 1 ≤ st) :
    (sCfg q (pow2Tape j) ip wt wp st).indexAddr = 2 ^ j := by
  unfold RandomAccessAltCfg.indexAddr
  simp only [sCfg]
  rw [readIndexBits_pow2Tape j (st + 1) (by omega), lsbValue_replicate_false_append_true]

private theorem sipser_dblCheck_step {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (j : ℕ)
    (hj : 2 ^ j < w.length) (b₁ : Bool) :
    (sipserMachine D hD).next w b₁
        (sCfg (.dblCheck ⟨j % D, Nat.mod_lt j (by omega)⟩ (decide (D ≤ j)))
          (pow2Tape j) (j : ℤ) (onesTape (j / D)) ((j / D : ℕ) : ℤ) (2 * j + 1)) =
      sCfg (.dblWrite ⟨(j + 1) % D, Nat.mod_lt (j + 1) (by omega)⟩ (decide (D ≤ j + 1)))
        (fun z : ℤ => if 0 ≤ z ∧ z < ((j + 1 : ℕ) : ℤ) then some false else none)
        ((j + 1 : ℕ) : ℤ) (onesTape ((j + 1) / D)) (((j + 1) / D : ℕ) : ℤ) (2 * j + 2) := by
  have hpow_upd : Function.update (pow2Tape j) (j : ℤ) (some false) =
      fun z : ℤ => if 0 ≤ z ∧ z < ((j + 1 : ℕ) : ℤ) then some false else none := by
    funext z
    by_cases hz : z = (j : ℤ)
    · subst hz
      rw [Function.update_self, ite_eq_left ⟨Int.natCast_nonneg j, by omega⟩]
    · rw [Function.update_of_ne hz]
      simp only [pow2Tape, hz, ↓reduceIte,
        show (0 ≤ z ∧ z < (j : ℤ)) ↔ (0 ≤ z ∧ z < ((j + 1 : ℕ) : ℤ)) by omega]
  unfold RandomAccessAltMachine.next
  rw [show (sipserMachine D hD).kind _ = .existential from rfl,
    sipser_pow2_addr _ j _ _ _ (2 * j + 1) (by omega), List.getElem?_eq_getElem hj]
  dsimp only [sipserMachine, sCfg]
  by_cases hrem : j % D + 1 < D
  · have hmod : (j + 1) % D = j % D + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < D), Nat.mod_eq_of_lt hrem]
    have hdiv : (j + 1) / D = j / D :=
      (Nat.mul_left_cancel (by omega : 0 < D) (by
        have := Nat.div_add_mod j D
        have := Nat.div_add_mod (j + 1) D
        omega)).symm
    have hge : decide (D ≤ j) = decide (D ≤ j + 1) := by
      by_cases hle : D ≤ j
      · simp [hle, show D ≤ j + 1 by omega]
      · have : j % D = j := Nat.mod_eq_of_lt (by omega)
        simp [hle, show ¬ D ≤ j + 1 by omega]
    simp only [hrem, ↓reduceDIte, SignType.coe_one, SignType.coe_zero, add_zero, hpow_upd,
      Function.update_eq_self, hdiv, hge, Nat.cast_add, Nat.cast_one]
    exact congrArg (fun x => sCfg (.dblWrite x _) _ _ _ _ _) (Fin.ext hmod.symm)
  · have hdiv_eq : j + 1 = D * (j / D + 1) := by
      have := Nat.div_add_mod j D
      have := Nat.mod_lt j (by omega : 0 < D)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hmod : (j + 1) % D = 0 := by rw [hdiv_eq, Nat.mul_mod_right]
    have hdiv : (j + 1) / D = j / D + 1 := by rw [hdiv_eq, Nat.mul_div_right _ (by omega)]
    have hge : decide (D ≤ j + 1) = true := by
      have := Nat.div_add_mod j D
      simp only [decide_eq_true_eq]
      omega
    simp only [hrem, ↓reduceDIte, SignType.coe_one, hpow_upd, hdiv, hge, Nat.cast_add, Nat.cast_one]
    congr 1
    · exact congrArg (SipserState.dblWrite · true) (Fin.ext hmod.symm)
    · funext _ z
      by_cases hz : z = ((j / D : ℕ) : ℤ)
      · subst hz
        rw [Function.update_self, onesTape, ite_eq_left ⟨Int.natCast_nonneg _, by omega⟩]
      · rw [Function.update_of_ne hz]
        simp only [onesTape,
          show (0 ≤ z ∧ z < ((j / D : ℕ) : ℤ)) ↔ (0 ≤ z ∧ z < ((j / D + 1 : ℕ) : ℤ)) by omega]

private theorem sipser_doubling_phase {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (m : ℕ)
    (hn_pos : 1 ≤ w.length) (hm_lt : ∀ j < m, 2 ^ j < w.length) :
    DetRun (sipserMachine D hD) w (2 * m + 1) (sipserMachine D hD).initCfg
      (sCfg (.dblCheck ⟨m % D, Nat.mod_lt m (by omega)⟩ (decide (D ≤ m)))
        (pow2Tape m) (m : ℤ) (onesTape (m / D)) ((m / D : ℕ) : ℤ) (2 * m + 1)) := by
  set M := sipserMachine D hD
  have hcheck0 (b : Bool) : M.next w b M.initCfg =
      sCfg (.dblCheck ⟨0, hD⟩ false) (pow2Tape 0) 0 (onesTape 0) 0 1 := by
    unfold RandomAccessAltMachine.next
    rw [show M.initCfg.indexAddr = 0 from rfl, List.getElem?_eq_getElem hn_pos]
    simp only [RandomAccessAltMachine.initCfg, M, sipserMachine, sCfg, SignType.coe_zero, add_zero,
      Function.update_eq_self]
    congr 1
    · funext z
      by_cases hz : z = 0
      · subst hz
        simp [pow2Tape]
      · simp [pow2Tape, hz]
    · funext _ z
      simp [onesTape]
  have hdbl_fin (j : ℕ) (b₂ : Bool) :
      M.next w b₂ (sCfg (.dblWrite ⟨(j + 1) % D, Nat.mod_lt (j + 1) (by omega)⟩
        (decide (D ≤ j + 1)))
        (fun z : ℤ => if 0 ≤ z ∧ z < ((j + 1 : ℕ) : ℤ) then some false else none)
        ((j + 1 : ℕ) : ℤ) (onesTape ((j + 1) / D)) (((j + 1) / D : ℕ) : ℤ) (2 * j + 2)) =
      sCfg (.dblCheck ⟨(j + 1) % D, Nat.mod_lt (j + 1) (by omega)⟩ (decide (D ≤ j + 1)))
        (pow2Tape (j + 1)) ((j + 1 : ℕ) : ℤ) (onesTape ((j + 1) / D))
        (((j + 1) / D : ℕ) : ℤ) (2 * (j + 1) + 1) := by
    have hpow_upd2 : Function.update
        (fun z : ℤ => if 0 ≤ z ∧ z < ((j + 1 : ℕ) : ℤ) then some false else none)
        ((j + 1 : ℕ) : ℤ) (some true) = pow2Tape (j + 1) := by
      funext z
      by_cases hz : z = ((j + 1 : ℕ) : ℤ)
      · subst hz
        rw [Function.update_self, pow2Tape, ite_eq_right (by omega), ite_eq_left rfl]
      · rw [Function.update_of_ne hz]
        simp only [pow2Tape, hz, ↓reduceIte]
    unfold RandomAccessAltMachine.next
    simp only [M, sipserMachine, sCfg, SignType.coe_zero, add_zero, hpow_upd2,
      Function.update_eq_self]
    congr 1
  have hdbl_run : ∀ j ≤ m, DetRun M w (2 * j)
      (sCfg (.dblCheck ⟨0, hD⟩ false) (pow2Tape 0) 0 (onesTape 0) 0 1)
      (sCfg (.dblCheck ⟨j % D, Nat.mod_lt j (by omega)⟩ (decide (D ≤ j)))
        (pow2Tape j) (j : ℤ) (onesTape (j / D)) ((j / D : ℕ) : ℤ) (2 * j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [show decide (D ≤ 0) = false by simp; omega,
        show (⟨0 % D, Nat.mod_lt 0 (by omega)⟩ : Fin D) = ⟨0, hD⟩ from Fin.ext (Nat.zero_mod D),
        Nat.zero_div, Nat.cast_zero, mul_zero, zero_add] using DetRun.refl M w _
    | succ j ih =>
      intro hj
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
      exact ((ih (by omega)).trans
        (DetRun.single (Or.inl rfl) (sipser_dblCheck_step hD w j (hm_lt j (by omega))) rfl)).trans
        (DetRun.single (Or.inl rfl) (hdbl_fin j) rfl)
  have h := (DetRun.single (Or.inl rfl) hcheck0 rfl).trans (hdbl_run m le_rfl)
  rwa [Nat.add_comm 1 (2 * m)] at h

private theorem sipser_fillOnes_phase {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (m : ℕ)
    (hm_ge : w.length ≤ 2 ^ m) (hdiv : D ≤ m ∧ m % D = 0) :
    DetRun (sipserMachine D hD) w (m + 2)
      (sCfg (.dblCheck ⟨m % D, Nat.mod_lt m (by omega)⟩ (decide (D ≤ m)))
        (pow2Tape m) (m : ℤ) (onesTape (m / D)) ((m / D : ℕ) : ℤ) (2 * m + 1))
      (sCfg .checkMax (onesTape m) 0 (onesTape (m / D)) (((m / D : ℕ) : ℤ) - 1) (3 * m + 3)) := by
  set M := sipserMachine D hD
  set k := m / D
  have htoFill (b : Bool) : M.next w b
      (sCfg (.dblCheck ⟨m % D, Nat.mod_lt m (by omega)⟩ (decide (D ≤ m)))
        (pow2Tape m) (m : ℤ) (onesTape k) (k : ℤ) (2 * m + 1)) =
      sCfg .fillOnes (fillTape m m) ((m : ℤ) - 1) (onesTape k) ((k : ℤ) - 1) (2 * m + 2) := by
    unfold RandomAccessAltMachine.next
    rw [show M.kind _ = .existential from rfl,
      sipser_pow2_addr _ m _ _ _ (2 * m + 1) (by omega), List.getElem?_eq_none hm_ge]
    simp only [M, sipserMachine, sCfg, show (decide (D ≤ m) && decide (m % D = 0)) = true by
        simp [hdiv.1, hdiv.2],
      ↓reduceIte, SignType.coe_neg_one, Function.update_eq_self, sub_eq_add_neg]
    congr 1
    funext z
    by_cases hz : z = (m : ℤ)
    · subst hz
      simp [Function.update_self, fillTape]
    · rw [Function.update_of_ne hz]
      simp only [pow2Tape, fillTape, hz, ↓reduceIte]
      by_cases h0 : 0 ≤ z ∧ z < (m : ℤ)
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [ite_eq_right (by omega)]
  have hfill_run : DetRun M w m
      (sCfg .fillOnes (fillTape m m) ((m : ℤ) - 1) (onesTape k) ((k : ℤ) - 1) (2 * m + 2))
      (sCfg .fillOnes (onesTape m) (-1) (onesTape k) ((k : ℤ) - 1) (2 * m + 2 + m)) := by
    have hf0 : fillTape 0 m = onesTape m := by
      funext z
      simp [fillTape, onesTape]
    have h := det_loop_run M w m
      (fun j => sCfg .fillOnes (fillTape (m - j) m) (((m - j : ℕ) : ℤ) - 1) (onesTape k)
        ((k : ℤ) - 1) (2 * m + 2 + j))
      (fun _ _ => Or.inl rfl) (fun j hj b => by
        set p := m - (j + 1)
        rw [show m - j = p + 1 by omega, show ((p + 1 : ℕ) : ℤ) - 1 = (p : ℤ) by push_cast; omega]
        unfold RandomAccessAltMachine.next
        have his : fillTape (p + 1) m (p : ℤ) = some false := by
          simp only [fillTape, Nat.cast_nonneg, true_and,
            ite_eq_left (by omega : (p : ℤ) < (p + 1 : ℕ))]
        simp only [M, sipserMachine, sCfg, his, SignType.coe_neg_one, SignType.coe_zero, add_zero,
          Function.update_eq_self, sub_eq_add_neg, Nat.add_assoc]
        congr 1
        funext z
        by_cases hz : z = (p : ℤ)
        · subst hz
          simp only [Function.update_self, fillTape, Nat.cast_nonneg, lt_irrefl, and_false,
            ↓reduceIte, le_refl, true_and, ite_eq_left (by omega : (p : ℤ) < m)]
        · rw [Function.update_of_ne hz]
          simp only [fillTape]
          by_cases hlt : 0 ≤ z ∧ z < (p : ℤ)
          · rw [ite_eq_left ⟨hlt.1, by omega⟩, ite_eq_left hlt]
          · rw [ite_eq_right (by omega : ¬ (0 ≤ z ∧ z < ((p + 1 : ℕ) : ℤ))), ite_eq_right hlt]
            simp only [show (((p + 1 : ℕ) : ℤ) ≤ z ∧ z < m) ↔ ((p : ℤ) ≤ z ∧ z < m) by omega])
      (fun _ _ => by simp [M, sipserMachine, RandomAccessAltMachine.altStep, sCfg])
    simpa only [Nat.sub_zero, Nat.sub_self, hf0, Nat.cast_zero, zero_sub, add_zero] using h
  have hfillExit (b : Bool) : M.next w b
      (sCfg .fillOnes (onesTape m) (-1) (onesTape k) ((k : ℤ) - 1) (2 * m + 2 + m)) =
      sCfg .checkMax (onesTape m) 0 (onesTape k) ((k : ℤ) - 1) (3 * m + 3) := by
    unfold RandomAccessAltMachine.next
    have his : onesTape m (-1 : ℤ) = none := by simp [onesTape]
    have hupd : Function.update (onesTape m) (-1 : ℤ) none = onesTape m := by
      rw [← his, Function.update_eq_self]
    simp only [M, sipserMachine, sCfg, his, hupd, SignType.coe_one, SignType.coe_zero, add_zero,
      neg_add_cancel, Function.update_eq_self]
    congr 1
    omega
  rw [show m + 2 = (1 + m) + 1 by omega]
  exact ((DetRun.single (Or.inl rfl) htoFill rfl).trans hfill_run).trans
    (DetRun.single (Or.inl rfl) hfillExit rfl)

private theorem sipser_checkMax_step {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (m k : ℕ) (b : Bool) :
    (sipserMachine D hD).next w b
        (sCfg .checkMax (onesTape m) 0 (onesTape k) ((k : ℤ) - 1) (3 * m + 3)) =
      sCfg (if (w[2 ^ m - 1]?).isSome then .scanRight else .rej)
        (onesTape m) 0 (onesTape k) ((k : ℤ) - 1) (3 * m + 4) := by
  have haddr : (sCfg (D := D) .checkMax (onesTape m) 0 (onesTape k) ((k : ℤ) - 1)
      (3 * m + 3)).indexAddr = 2 ^ m - 1 := by
    unfold RandomAccessAltCfg.indexAddr
    simp only [sCfg]
    rw [readIndexBits_onesTape m (3 * m + 3 + 1) (by omega)]
    have := Cslib.BitString.lsbValue_replicate_true m
    omega
  unfold RandomAccessAltMachine.next
  rw [show (sipserMachine D hD).kind _ = .existential from rfl, haddr]
  cases hq : w[2 ^ m - 1]? <;> simp [sipserMachine, sCfg, sipserStay]

private theorem sipser_scanRight_phase {D : ℕ} (hD : 1 ≤ D) (w : List Bool) (m k : ℕ)
    (hn_eq : w.length = 2 ^ m) :
    DetRun (sipserMachine D hD) w (m + 2)
      (sCfg .checkMax (onesTape m) 0 (onesTape k) ((k : ℤ) - 1) (3 * m + 3))
      (sCfg (.guess ⟨0, hD⟩) (onesTape m) ((m : ℤ) - 1) (onesTape k)
        ((k : ℤ) - 1) (4 * m + 5)) := by
  set M := sipserMachine D hD
  have htoScan (b : Bool) : M.next w b
      (sCfg .checkMax (onesTape m) 0 (onesTape k) ((k : ℤ) - 1) (3 * m + 3)) =
      sCfg .scanRight (onesTape m) 0 (onesTape k) ((k : ℤ) - 1) (3 * m + 4) := by
    rw [sipser_checkMax_step hD w m k b,
      List.getElem?_eq_getElem (by have := Nat.one_le_pow m 2 (by decide); omega)]
    rfl
  have hscan_run : DetRun M w m
      (sCfg .scanRight (onesTape m) 0 (onesTape k) ((k : ℤ) - 1) (3 * m + 4))
      (sCfg .scanRight (onesTape m) (m : ℤ) (onesTape k) ((k : ℤ) - 1) (3 * m + 4 + m)) := by
    have h := det_loop_run M w m
      (fun j => sCfg .scanRight (onesTape m) (j : ℤ) (onesTape k) ((k : ℤ) - 1) (3 * m + 4 + j))
      (fun _ _ => Or.inl rfl) (fun j hj b => by
        unfold RandomAccessAltMachine.next
        have his : onesTape m (j : ℤ) = some true := by
          simp only [onesTape, Nat.cast_nonneg, true_and, ite_eq_left (by omega : (j : ℤ) < m)]
        have hupd : Function.update (onesTape m) (j : ℤ) (some true) = onesTape m := by
          rw [← his, Function.update_eq_self]
        simp only [M, sipserMachine, sCfg, his, hupd, SignType.coe_one, SignType.coe_zero, add_zero,
          Function.update_eq_self, Nat.cast_add, Nat.cast_one, Nat.add_assoc])
      (fun _ _ => by simp [M, sipserMachine, RandomAccessAltMachine.altStep, sCfg])
    simpa only [Nat.cast_zero, add_zero] using h
  have hscanExit (b : Bool) : M.next w b
      (sCfg .scanRight (onesTape m) (m : ℤ) (onesTape k) ((k : ℤ) - 1) (3 * m + 4 + m)) =
      sCfg (.guess ⟨0, hD⟩) (onesTape m) ((m : ℤ) - 1) (onesTape k) ((k : ℤ) - 1) (4 * m + 5) := by
    unfold RandomAccessAltMachine.next
    have his : onesTape m (m : ℤ) = none := by simp [onesTape]
    have hupd : Function.update (onesTape m) (m : ℤ) none = onesTape m := by
      rw [← his, Function.update_eq_self]
    simp only [M, sipserMachine, sCfg, his, hupd, SignType.coe_neg_one, SignType.coe_zero, add_zero,
      Function.update_eq_self, sub_eq_add_neg]
    congr 1
    omega
  rw [show m + 2 = (1 + m) + 1 by omega]
  exact ((DetRun.single (Or.inl rfl) htoScan rfl).trans hscan_run).trans
    (DetRun.single (Or.inl rfl) hscanExit
      (by simp [M, sipserMachine, RandomAccessAltMachine.altStep, sCfg]))

private theorem sipser_finish_of_run {D : ℕ} (hD : 1 ≤ D) (w : List Bool) {t Ttot : ℕ}
    (ht : t ≤ Ttot) (hruns : (sipserMachine D hD).RunsInTimeAndAlt w t (D - 1))
    (hacc : w ∈ pow2SipserLang D ↔
      (sipserMachine D hD).AcceptsWithin w t (sipserMachine D hD).initCfg) :
    (sipserMachine D hD).RunsInTimeAndAlt w Ttot (D - 1) ∧
      (w ∈ pow2SipserLang D ↔
        (sipserMachine D hD).AcceptsWithin w Ttot (sipserMachine D hD).initCfg) :=
  ⟨stepCoins_altCount_extend (sipserMachine D hD) w ht hruns,
    hacc.trans ⟨acceptsWithin_mono (sipserMachine D hD) w ht,
      acceptsWithin_of_halted_stepCoins (sipserMachine D hD) w fun bs hbs => (hruns bs hbs).1⟩⟩

private theorem sipser_finish_rej {D : ℕ} (hD : 1 ≤ D) (w : List Bool) {t Ttot : ℕ}
    (ht : t + 1 ≤ Ttot) {cfg cfg' : RandomAccessAltCfg 1 (SipserState D)}
    (hpref : DetRun (sipserMachine D hD) w t (sipserMachine D hD).initCfg cfg)
    (hkind : (sipserMachine D hD).kind cfg.state = .existential)
    (hnot : ¬ (1 ≤ D ∧ ∃ k, 1 ≤ k ∧ 2 ^ (D * k) = w.length))
    (hrej : ∀ b, (sipserMachine D hD).next w b cfg = cfg') (hcfg' : cfg'.state = .rej) :
    (sipserMachine D hD).RunsInTimeAndAlt w Ttot (D - 1) ∧
      (w ∈ pow2SipserLang D ↔
        (sipserMachine D hD).AcceptsWithin w Ttot (sipserMachine D hD).initCfg) := by
  have hmem : w ∉ pow2SipserLang D := by
    have hx : w = List.ofFn (fun i : Fin w.length => w[i.val]) := List.ofFn_getElem.symm
    rw [hx, ← Language.slice_eq_true_iff, pow2SipserLang, Language.slice_ofSlices,
      pow2SipserSlice_of_not_pow hnot]
    decide
  refine sipser_finish_of_run hD w ht (fun coins hlen => ?_) ?_
  · obtain ⟨p1, b, hp1, rfl⟩ := split_last_of_len hlen
    obtain ⟨h1, h2⟩ := hpref.1 p1 hp1
    rw [stepCoins_append, h1, RandomAccessAltMachine.stepCoins, hrej b,
      RandomAccessAltMachine.stepCoins, altCount_append, h1, h2, zero_add,
      RandomAccessAltMachine.altCount, hrej b, RandomAccessAltMachine.altCount]
    exact ⟨Or.inr (by simp [sipserMachine, hcfg']),
      by simp [RandomAccessAltMachine.altStep, sipserMachine, hcfg']⟩
  · rw [hpref.2 1, acceptsWithin_det_step (sipserMachine D hD) w 0 cfg cfg' (Or.inl hkind) hrej]
    simp [hmem, RandomAccessAltMachine.AcceptsWithin, sipserMachine, hcfg']

/-- **Main machine theorem**: for every `D ≥ 1`, `sipserMachine D hD` decides `pow2SipserLang D`
in `6 * (Nat.log2 w.length + 1) + (2 * D + 5)` steps and at most `D - 1` alternations, starting in
an existential state. -/
theorem exists_machine_pow2SipserLang {D : ℕ} (hD : 1 ≤ D) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : RandomAccessAltMachine k State) (c₁ c₂ : ℕ),
      M.kind M.q₀ ≠ .universal ∧
      M.DecidesInTimeAndAlt encBits (pow2SipserLang D)
        (fun w => c₁ * (Nat.log2 (encBits w).length + 1) + c₂) (D - 1) := by
  refine ⟨1, SipserState D, inferInstance, sipserMachine D hD, 6, 2 * D + 5,
    by simp [sipserMachine], fun w => ?_⟩
  simp only [encBits, Function.Embedding.refl_apply]
  set M := sipserMachine D hD
  set n := w.length
  set Ttot := 6 * (Nat.log2 n + 1) + (2 * D + 5)
  by_cases hn0 : n = 0
  · refine sipser_finish_rej hD w (by omega) (DetRun.refl M w M.initCfg) rfl
      (fun ⟨_, k, _, hk⟩ => absurd (hk.trans hn0) (Nat.two_pow_pos _).ne')
      (cfg' := sCfg .rej (fun _ => none) 0 (fun _ => none) 0 1)
      (fun b => by
        unfold RandomAccessAltMachine.next
        rw [show M.initCfg.indexAddr = 0 from rfl, List.getElem?_eq_none (by omega)]
        simp [RandomAccessAltMachine.initCfg, M, sipserMachine, sipserStay, sCfg]) rfl
  have hex_m : ∃ m, n ≤ 2 ^ m := ⟨Nat.log2 n + 1, Nat.lt_log2_self.le⟩
  let m := Nat.find hex_m
  have hm_ge : n ≤ 2 ^ m := Nat.find_spec hex_m
  have hm_lt : ∀ j < m, 2 ^ j < n := fun j hj => Nat.lt_of_not_ge (Nat.find_min hex_m hj)
  have hm_le_log : m ≤ Nat.log2 n + 1 := Nat.find_min' hex_m Nat.lt_log2_self.le
  have hm_eq_of_pow {e : ℕ} (he : 2 ^ e = n) : m = e :=
    le_antisymm (Nat.find_min' hex_m (by omega))
      (Nat.not_lt.mp fun hlt => Nat.not_lt.mpr hm_ge (he ▸ Nat.pow_lt_pow_right one_lt_two hlt))
  set cfgM := sCfg (.dblCheck ⟨m % D, Nat.mod_lt m (by omega)⟩ (decide (D ≤ m)))
    (pow2Tape m) (m : ℤ) (onesTape (m / D)) ((m / D : ℕ) : ℤ) (2 * m + 1)
  have hpref0 : DetRun M w (2 * m + 1) M.initCfg cfgM :=
    sipser_doubling_phase hD w m (by omega) hm_lt
  by_cases hdiv : D ≤ m ∧ m % D = 0
  swap
  · refine sipser_finish_rej hD w (by omega) hpref0 rfl
      (fun ⟨_, k, hk1, hkeq⟩ =>
        hdiv ⟨by nlinarith [hm_eq_of_pow hkeq], by rw [hm_eq_of_pow hkeq, Nat.mul_mod_right]⟩)
      (cfg' := sCfg .rej (pow2Tape m) (m : ℤ) (onesTape (m / D)) ((m / D : ℕ) : ℤ) (2 * m + 2))
      (fun b => by
        unfold RandomAccessAltMachine.next
        rw [show M.kind cfgM.state = .existential from rfl,
          sipser_pow2_addr _ m _ _ _ (2 * m + 1) (by omega), List.getElem?_eq_none hm_ge]
        have hcf : (decide (D ≤ m) && decide (m % D = 0)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          tauto
        simp only [sipserMachine, cfgM, sCfg, hcf, Bool.false_eq_true, ↓reduceIte,
          sipserStay, SignType.coe_zero, add_zero, Function.update_eq_self]) rfl
  set k := m / D
  have hm_eq_Dk : m = D * k := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv.2)).symm
  have hk_pos : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).2 (by simpa using hdiv.1)
  set cfgMax := sCfg .checkMax (onesTape m) 0 (onesTape k) ((k : ℤ) - 1) (3 * m + 3)
  have hprefMax : DetRun M w (3 * m + 3) M.initCfg cfgMax :=
    (show (2 * m + 1) + (m + 2) = 3 * m + 3 by omega) ▸
      hpref0.trans (sipser_fillOnes_phase hD w m hm_ge hdiv)
  by_cases hn_eq : n = 2 ^ m
  swap
  · refine sipser_finish_rej hD w (by omega) hprefMax rfl
      (fun ⟨_, k', _, hkeq⟩ => hn_eq (hm_eq_of_pow hkeq ▸ hkeq.symm))
      (cfg' := sCfg .rej (onesTape m) 0 (onesTape k) ((k : ℤ) - 1) (3 * m + 4))
      (fun b => by
        rw [sipser_checkMax_step hD w m k b, List.getElem?_eq_none (by omega)]
        rfl) rfl
  set cfgGuess0 := sCfg (.guess ⟨0, hD⟩) (onesTape m) ((m : ℤ) - 1) (onesTape k) ((k : ℤ) - 1)
    (4 * m + 5)
  have hprefGuess : DetRun M w (4 * m + 5) M.initCfg cfgGuess0 :=
    (show (3 * m + 3) + (m + 2) = 4 * m + 5 by omega) ▸
      hprefMax.trans (sipser_scanRight_phase hD w m k hn_eq)
  obtain ⟨hlevRun, hlevAcc⟩ := sipser_levels hD w m k hm_eq_Dk hn_eq D hD le_rfl 0 (4 * m + 5)
    (by simp) (by omega)
  have hcfg0_eq : sCfg (.guess ⟨D - D, by omega⟩) (partTape m (D * k) 0) ((D * k : ℕ) - 1)
      (onesTape k) ((k : ℤ) - 1) (4 * m + 5) = cfgGuess0 := by
    rw [show (⟨D - D, by omega⟩ : Fin D) = ⟨0, hD⟩ from Fin.ext (Nat.sub_self D), ← hm_eq_Dk,
      show partTape m m 0 = onesTape m from funext fun z => by
        simp only [partTape, onesTape]
        split_ifs <;> first | rfl | omega]
  rw [hcfg0_eq] at hlevRun hlevAcc
  have hT_le : 4 * m + 5 + (2 * D - 1) * (k + 1) ≤ Ttot := by
    have := Nat.mul_le_mul_right (k + 1) (show 2 * D - 1 ≤ 2 * D by omega)
    dsimp only [Ttot]
    nlinarith [hm_eq_Dk]
  refine sipser_finish_of_run hD w hT_le (fun coins hlen => ?_) ?_
  · obtain ⟨h1, h2⟩ := hprefGuess.1 (coins.take (4 * m + 5))
      (List.length_take_of_le (by omega))
    obtain ⟨h3, h4⟩ := hlevRun (coins.drop (4 * m + 5))
      (List.length_drop.trans (by omega))
    rw [← List.take_append_drop (4 * m + 5) coins, stepCoins_append, h1, altCount_append, h1, h2,
      zero_add]
    exact ⟨h3, h4⟩
  · rw [hprefGuess.2, hlevAcc]
    simp only [Nat.sub_self, Even.zero, decide_true, zero_mul, zero_add]
    let xw : BitString (2 ^ (D * k)) := fun i => w.getD i.val false
    have hx_eq : w = List.ofFn xw :=
      List.ext_getElem ((hn_eq.trans (congrArg (2 ^ ·) hm_eq_Dk)).trans List.length_ofFn.symm)
        fun i hi _ => by
          simp only [List.getElem_ofFn, xw, List.getD_eq_getElem _ _ hi]
    conv_lhs => rw [hx_eq]
    rw [← Language.slice_eq_true_iff, pow2SipserLang, Language.slice_ofSlices,
      pow2SipserSlice_pow_iff hD hk_pos]
    exact altPowProp_congr fun q => by simp [xw, Fin.cast]

end Cslib.Complexity
