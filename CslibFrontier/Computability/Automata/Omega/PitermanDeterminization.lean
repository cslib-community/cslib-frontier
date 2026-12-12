/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.LAR
public import CslibFrontier.Init
import CslibFrontier.Computability.Automata.Omega.Konig
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Piterman Determinization of Büchi Automata to Deterministic Parity Automata

Computable formalization of Piterman's dynamic-naming Safra-tree determinization
([Piterman2006], §3, Theorem 1, pp. 255–264; [Safra1988]; [Thomas1997]) compiling any computable
finite nondeterministic Büchi automaton `A : NA.Buchi (Fin n) Symbol` over an arbitrary alphabet
`Symbol : Type u` into an equivalent computable finite deterministic max-parity ω-word automaton
`DA.Parity (Fin (pitermanNumStates n)) Symbol` (reusing `Cslib.Automata.DA.Parity` and
`DA.Parity.compl` from `CslibFrontier.Computability.Automata.Omega.LAR`).

## State-Space and Priority Bound Disclosure

Our computable encoding `RawPState n × Fin (2 * n + 2)` represents Piterman trees as unpruned flat
arrays (`size : Fin (n + 1)`, `label : Fin n → Fin n → Bool`, `parent : Fin n → Option (Fin n)`)
paired with the emitted max-parity priority, yielding ambient state count
`pitermanNumStates n = ((n + 1) * (2 ^ (n * n) * (n + 1) ^ n)) * (2 * n + 2) = 2^{Θ(n^2)}` and
`2 * n + 1` active priorities in `1 .. 2 * n + 1` (`pitermanDetParity_prio_le`). By contrast,
[Piterman2006] (LICS 2006, pp. 255–264, §3, Theorem 1) uses a compact pruned tree encoding to
achieve `2^{O(n log n)}` states (`2 n^n n!`) and `2 * n` priorities. Here the flat ambient
encoding suffices for computable ω-determinization and Rabin's tree-automaton complementation
theorem ([Thomas1997], §6.2, Theorem 6.3) while keeping transition computation and invariants
direct.

## Main definitions

* `Cslib.Automata.Omega.pitermanNumStates`: explicit flat-array ambient state-count bound
  (`2^{Θ(n^2)}`) for `pitermanDetParity` on an `n`-state Büchi automaton.
* `Cslib.Automata.Omega.pitermanDetParity`: computable Piterman determinization from
  `NA.Buchi (Fin n) Symbol` (with computable `Decidable` instances) to
  `DA.Parity (Fin (pitermanNumStates n)) Symbol`.

## Main results

* `Cslib.Automata.Omega.pitermanDetParity_prio_le`: every state of `pitermanDetParity A` has
  priority at most `2 * n + 1`.
* `Cslib.Automata.Omega.pitermanDetParity_language_eq`:
  `ωAcceptor.language (pitermanDetParity A) = ωAcceptor.language A`.

## References

* [Piterman2006]
* [Safra1988]
* [Thomas1997]
-/

assert_not_exists Complex

public section

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Cslib.Automata.ωAcceptor

namespace Cslib.Automata.Omega

universe u

/-! ### Part 1: Private parity-shift helper and Piterman state encoding -/

/-- Shifting a run by one step preserves the max-parity condition. -/
private theorem parity_shift_one {Q : Type*} (prio : Q → ℕ) (r : ℕ → Q) :
    (∃ p : ℕ, Even p ∧ (∃ᶠ k in atTop, prio (r k) = p) ∧ (∀ᶠ k in atTop, prio (r k) ≤ p)) →
      ∃ p : ℕ, Even p ∧ (∀ N : ℕ, ∃ k ≥ N, prio (r (k + 1)) = p) ∧
        ∃ N : ℕ, ∀ k ≥ N, prio (r (k + 1)) ≤ p := by
  rintro ⟨p, hp, hinf, hbd⟩
  rw [Filter.frequently_atTop] at hinf
  rw [Filter.eventually_atTop] at hbd
  obtain ⟨N, hN⟩ := hbd
  refine ⟨p, hp, fun M => ?_, N, fun k hk => hN (k + 1) (by omega)⟩
  obtain ⟨k, hk, hpk⟩ := hinf (M + 1)
  exact ⟨k - 1, by omega, by rwa [show k - 1 + 1 = k by omega]⟩

/-- Flat-array Piterman tree state on `n` NFA states: `size ≤ n` active nodes `0 .. size - 1`,
each carrying a Boolean subset `label i : Fin n → Bool` and optional parent `parent i < i`. -/
private structure RawPState (n : ℕ) where
  size : Fin (n + 1)
  label : Fin n → Fin n → Bool
  parent : Fin n → Option (Fin n)

private abbrev liftFin {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨i.val, by omega⟩

private abbrev liftIdx {n : ℕ} {s : RawPState n} (i : Fin s.size.val) : Fin (2 * n) :=
  ⟨i.val, by have := s.size.isLt; omega⟩

private def rawPStateEquivFin (n : ℕ) :
    RawPState n ≃ Fin ((n + 1) * (2 ^ (n * n) * (n + 1) ^ n)) :=
  let lblEq : (Fin n → Fin n → Bool) ≃ Fin (2 ^ (n * n)) :=
    (Equiv.curry (Fin n) (Fin n) Bool).symm.trans
      ((Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)).trans (BitString.equivFin (n * n)))
  let parEq : (Fin n → Option (Fin n)) ≃ Fin ((n + 1) ^ n) :=
    (Equiv.arrowCongr (Equiv.refl (Fin n)) (finSuccEquiv n).symm).trans finFunctionFinEquiv
  let toTuple : RawPState n ≃ Fin (n + 1) × (Fin n → Fin n → Bool) × (Fin n → Option (Fin n)) :=
    { toFun := fun s => (s.size, s.label, s.parent)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  toTuple.trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr lblEq parEq)).trans
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv))

/-- Explicit ambient state count for `pitermanDetParity` on an `n`-state nondeterministic Büchi
automaton. This uses the unpruned flat-array ambient encoding of size
`((n + 1) * (2 ^ (n * n) * (n + 1) ^ n)) * (2 * n + 2) = 2^{Θ(n^2)}` (with `2 * n + 1` active
priorities), rather than the `2^{O(n log n)}` compact encoding with `2 * n` priorities in
[Piterman2006] (LICS 2006, §3, Theorem 1, pp. 255–264). -/
@[expose] def pitermanNumStates (n : ℕ) : ℕ :=
  ((n + 1) * (2 ^ (n * n) * (n + 1) ^ n)) * (2 * n + 2)

private def pitermanStateEquivFin (n : ℕ) :
    RawPState n × Fin (2 * n + 2) ≃ Fin (pitermanNumStates n) :=
  (Equiv.prodCongr (rawPStateEquivFin n) (Equiv.refl _)).trans finProdFinEquiv

/-! ### Part 2: Computable Piterman transition step -/

private def postSet {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [∀ q a, DecidablePred (A.Tr q a)] (S : Fin n → Bool) (a : Symbol) (q' : Fin n) : Bool :=
  (List.finRange n).any fun q => S q && decide (A.Tr q a q')

private theorem postSet_eq_true_iff {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [∀ q a, DecidablePred (A.Tr q a)] (S : Fin n → Bool) (a : Symbol) (q' : Fin n) :
    postSet A S a q' = true ↔ ∃ q : Fin n, S q = true ∧ A.Tr q a q' := by
  simp only [postSet, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq]

private def hasElem {n : ℕ} (S : Fin n → Bool) : Bool :=
  (List.finRange n).any S

private theorem hasElem_eq_true_iff {n : ℕ} (S : Fin n → Bool) :
    hasElem S = true ↔ ∃ q : Fin n, S q = true := by
  simp only [hasElem, List.any_eq_true, List.mem_finRange, true_and]

private def initRaw {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] : RawPState n :=
  if h : hasElem (fun q => decide (q ∈ A.start)) = true then
    have hpos : 0 < n := by
      obtain ⟨q, _⟩ := (hasElem_eq_true_iff _).mp h
      exact Fin.pos q
    { size := ⟨1, Nat.succ_le_succ hpos⟩
      label := fun i q => if i.val == 0 then decide (q ∈ A.start) else false
      parent := fun _ => none }
  else
    { size := ⟨0, Nat.zero_lt_succ _⟩
      label := fun _ _ => false
      parent := fun _ => none }

private def lbl1 {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : Fin (2 * n)) : Fin n → Bool :=
  let k := s.size.val
  if hj : j.val < k then
    postSet A (s.label ⟨j.val, by have := s.size.isLt; omega⟩) a
  else if hj2 : j.val < 2 * k then
    let i : Fin n := ⟨j.val - k, by have := s.size.isLt; omega⟩
    fun q' => postSet A (s.label i) a q' && decide (q' ∈ A.accept)
  else
    fun _ => false

private def par1 {n : ℕ} (s : RawPState n) (j : Fin (2 * n)) : Option (Fin (2 * n)) :=
  let k := s.size.val
  if hj : j.val < k then
    (s.parent ⟨j.val, by have := s.size.isLt; omega⟩).map liftFin
  else if hj2 : j.val < 2 * k then
    some ⟨j.val - k, by have := s.size.isLt; omega⟩
  else
    none

private def lbl2Aux {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : ℕ) : Fin n → Bool :=
  if hj : j < 2 * n then
    match par1 s ⟨j, hj⟩ with
    | none => lbl1 A s a ⟨j, hj⟩
    | some p =>
      if _hp : p.val < j then
        fun q =>
          lbl1 A s a ⟨j, hj⟩ q &&
          lbl2Aux A s a p.val q &&
          (List.finRange j).all fun j' =>
            if par1 s ⟨j'.val, by omega⟩ == some p then !lbl2Aux A s a j'.val q else true
      else fun _ => false
  else fun _ => false
termination_by j

private def lbl2 {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : Fin (2 * n)) : Fin n → Bool :=
  lbl2Aux A s a j.val

private def isGreen {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : Fin (2 * n)) : Bool :=
  decide (j.val < s.size.val) && hasElem (lbl2 A s a j) &&
    (List.finRange n).all fun q =>
      !lbl2 A s a j q ||
        (List.finRange (2 * n)).any fun c =>
          decide (c.val < 2 * s.size.val) && (par1 s c == some j) && lbl2 A s a c q

private def hasGreenAncAux {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : ℕ) : Bool :=
  if hj : j < 2 * n then
    match par1 s ⟨j, hj⟩ with
    | none => false
    | some p =>
      if _hp : p.val < j then
        isGreen A s a p || hasGreenAncAux A s a p.val
      else false
  else false
termination_by j

private def hasGreenAnc {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : Fin (2 * n)) : Bool :=
  hasGreenAncAux A s a j.val

private def survives {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : Fin (2 * n)) : Bool :=
  decide (j.val < 2 * s.size.val) && hasElem (lbl2 A s a j) && !hasGreenAnc A s a j

private def survList {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : List (Fin (2 * n)) :=
  (List.finRange (2 * n)).filter (survives A s a)

private def firstRed {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : ℕ :=
  match (List.finRange s.size.val).find? fun i => !survives A s a (liftIdx i) with
  | some i => i.val
  | none => n

private def firstGreen {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : ℕ :=
  match (List.finRange s.size.val).find? fun i =>
      survives A s a (liftIdx i) && isGreen A s a (liftIdx i) with
  | some i => i.val
  | none => n

private def minPrioStep {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : ℕ :=
  let e := firstRed A s a
  let f := firstGreen A s a
  if f < e then 2 * f + 2 else if e < s.size.val then 2 * e + 1 else 2 * n + 1

private theorem firstRed_le {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : firstRed A s a ≤ n := by
  unfold firstRed
  cases h : (List.finRange s.size.val).find? _ with
  | none => exact le_rfl
  | some i =>
    dsimp only
    have := i.isLt
    have := s.size.isLt
    omega

private theorem firstGreen_le {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : firstGreen A s a ≤ n := by
  unfold firstGreen
  cases h : (List.finRange s.size.val).find? _ with
  | none => exact le_rfl
  | some i =>
    dsimp only
    have := i.isLt
    have := s.size.isLt
    omega

private theorem minPrioStep_bounds {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) :
    1 ≤ minPrioStep A s a ∧ minPrioStep A s a ≤ 2 * n + 1 := by
  unfold minPrioStep
  dsimp only
  have he := firstRed_le A s a
  have hf := firstGreen_le A s a
  have hk := s.size.isLt
  split_ifs <;> omega

private def indexIn {n : ℕ} (S : List (Fin (2 * n))) (x : Fin (2 * n)) : Option (Fin n) :=
  match S.idxOf? x with
  | some pos => if h : pos < n then some ⟨pos, h⟩ else none
  | none => none

private def stepRaw {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : RawPState n × Fin (2 * n + 2) :=
  let S := survList A s a
  let newSize : Fin (n + 1) :=
    if h : S.length ≤ n then ⟨S.length, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ n⟩
  let newLabel : Fin n → Fin n → Bool := fun idx =>
    if h : idx.val < S.length then lbl2 A s a S[idx.val] else fun _ => false
  let newParent : Fin n → Option (Fin n) := fun idx =>
    if h : idx.val < S.length then (par1 s S[idx.val]).bind (indexIn S) else none
  let mp := minPrioStep A s a
  have hbd := minPrioStep_bounds A s a
  let maxP : Fin (2 * n + 2) := ⟨2 * n + 2 - mp, by omega⟩
  (⟨newSize, newLabel, newParent⟩, maxP)

/-- **Computable Piterman determinization** ([Piterman2006], LICS 2006, §3, Theorem 1,
pp. 255–264): compiles any computable finite nondeterministic Büchi automaton
`A : NA.Buchi (Fin n) Symbol` over an arbitrary alphabet `Symbol : Type u` into an equivalent
computable finite deterministic max-parity ω-word automaton
`DA.Parity (Fin (pitermanNumStates n)) Symbol`.

Uses the unpruned flat-array ambient encoding of size `pitermanNumStates n = 2^{Θ(n^2)}` and
`2 * n + 1` active priorities in `1 .. 2 * n + 1` on reachable states; every state has priority
`≤ 2 * n + 1` (see `pitermanDetParity_prio_le`), in contrast with the `2^{O(n log n)}`-state,
`2 * n`-priority compact representation of [Piterman2006]. -/
def pitermanDetParity {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] :
    DA.Parity (Fin (pitermanNumStates n)) Symbol :=
  let eqv := pitermanStateEquivFin n
  { tr := fun st a =>
      let (raw, _) := eqv.symm st
      eqv (stepRaw A raw a)
    start := eqv (initRaw A, ⟨1, by omega⟩)
    prio := fun st => (eqv.symm st).2.val }

/-- Every state of `pitermanDetParity A` has priority at most `2 * n + 1`. -/
theorem pitermanDetParity_prio_le {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (st : Fin (pitermanNumStates n)) :
    (pitermanDetParity A).prio st ≤ 2 * n + 1 :=
  Nat.lt_succ_iff.mp ((pitermanStateEquivFin n).symm st).2.isLt

/-! ### Part 3: Structural invariants of `stepRaw` -/

private structure PStateInv {n : ℕ} (s : RawPState n) : Prop where
  nonempty : ∀ i : Fin n, i.val < s.size.val → ∃ q : Fin n, s.label i q = true
  inactive_lbl : ∀ i : Fin n, s.size.val ≤ i.val → ∀ q, s.label i q = false
  inactive_par : ∀ i : Fin n, s.size.val ≤ i.val → s.parent i = none
  parent_lt : ∀ i p : Fin n, s.parent i = some p → p.val < i.val
  parent_sub : ∀ i p : Fin n, s.parent i = some p → ∀ q, s.label i q = true → s.label p q = true
  sib_disj : ∀ i j p : Fin n, i.val < j.val → s.parent i = some p → s.parent j = some p →
    ∀ q, ¬ (s.label i q = true ∧ s.label j q = true)
  root_parent : ∀ i : Fin n, i.val < s.size.val → (s.parent i = none ↔ i.val = 0)

private theorem initRaw_inv {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] : PStateInv (initRaw A) := by
  unfold initRaw
  split_ifs with h
  · obtain ⟨q₀, hq₀⟩ := (hasElem_eq_true_iff _).mp h
    refine ⟨fun i hi => ⟨q₀, by simp [show i.val = 0 by dsimp only at hi; omega, hq₀]⟩,
      fun i hi q => by simp [show i.val ≠ 0 by dsimp only at hi; omega],
      fun _ _ => rfl, fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp),
      fun _ _ _ _ hp => (by cases hp),
      fun i hi => ⟨fun _ => by dsimp only at hi; omega, fun _ => rfl⟩⟩
  · refine ⟨fun _ hi => by dsimp only at hi; omega, fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp),
      fun _ _ _ _ hp => (by cases hp), fun _ hi => by dsimp only at hi; omega⟩

private theorem par1_lt {n : ℕ} {s : RawPState n} (hs : PStateInv s)
    {j p : Fin (2 * n)} (hp : par1 s j = some p) :
    p.val < j.val ∧ j.val < 2 * s.size.val ∧ p.val < s.size.val := by
  unfold par1 at hp
  dsimp only at hp
  split_ifs at hp with h1 h2
  · simp only [Option.map_eq_some_iff] at hp
    obtain ⟨p₀, hp₀, hpeq⟩ := hp
    have hlt := hs.parent_lt _ _ hp₀
    dsimp only at hlt
    have hval : p.val = p₀.val := (congrArg Fin.val hpeq).symm
    exact ⟨by omega, by omega, by omega⟩
  · have hval : p.val = j.val - s.size.val := (congrArg Fin.val (Option.some.inj hp)).symm
    exact ⟨by omega, h2, by omega⟩

private theorem par1_none_iff {n : ℕ} {s : RawPState n} (hs : PStateInv s)
    {j : Fin (2 * n)} (hj : j.val < 2 * s.size.val) :
    par1 s j = none ↔ j.val = 0 := by
  unfold par1
  dsimp only
  split_ifs with h1
  · simp only [Option.map_eq_none_iff]
    exact hs.root_parent ⟨j.val, by have := s.size.isLt; omega⟩ h1
  · exact ⟨False.elim, fun h => by omega⟩

private theorem lbl1_of_par1_some {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (a : Symbol) {j : Fin (2 * n)} {v q' : Fin n}
    (hpar : par1 s j = some (liftFin v)) (h1 : lbl1 A s a j q' = true) :
    (∃ c : Fin n, s.parent c = some v ∧ ∃ q, s.label c q = true ∧ A.Tr q a q') ∨
    (∃ q, s.label v q = true ∧ A.Tr q a q' ∧ q' ∈ A.accept) := by
  unfold par1 at hpar
  unfold lbl1 at h1
  dsimp only at hpar h1
  split_ifs at hpar h1 with hj1 hj2
  · simp only [Option.map_eq_some_iff] at hpar
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := hpar
    have hp₀_v : p₀ = v := Fin.ext (congrArg (Fin.val (n := 2 * n)) hp₀_eq)
    subst hp₀_v
    exact Or.inl ⟨⟨j.val, by have := s.size.isLt; omega⟩, hp₀, (postSet_eq_true_iff A _ _ _).mp h1⟩
  · have hsub : (⟨j.val - s.size.val, by have := s.size.isLt; omega⟩ : Fin n) = v :=
      Fin.ext (congrArg (Fin.val (n := 2 * n)) (Option.some.inj hpar))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [hsub] at h1
    obtain ⟨q, hq, htr⟩ := (postSet_eq_true_iff A _ _ _).mp h1.1
    exact Or.inr ⟨q, hq, htr, h1.2⟩

private theorem lbl2_eq_of_par1_none {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (a : Symbol) {j : Fin (2 * n)} (hp : par1 s j = none) :
    lbl2 A s a j = lbl1 A s a j := by
  unfold lbl2
  rw [lbl2Aux]
  simp only [j.isLt, ↓reduceDIte, Fin.eta, hp]

private theorem lbl2_eq_true_iff_of_par1_some {n : ℕ} {Symbol : Type u}
    (A : NA.Buchi (Fin n) Symbol) [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {s : RawPState n} (hs : PStateInv s) (a : Symbol)
    {j p : Fin (2 * n)} (hp : par1 s j = some p) (q : Fin n) :
    lbl2 A s a j q = true ↔
      lbl1 A s a j q = true ∧ lbl2 A s a p q = true ∧
      ∀ j' : Fin (2 * n), j'.val < j.val → par1 s j' = some p → lbl2 A s a j' q = false := by
  have hlt : p.val < j.val := (par1_lt hs hp).1
  unfold lbl2
  conv_lhs => rw [lbl2Aux]
  simp only [j.isLt, ↓reduceDIte, Fin.eta, hp, hlt, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨h1, h2⟩, hall⟩
    refine ⟨h1, h2, fun j' hj' hp' => ?_⟩
    have h := hall ⟨j'.val, hj'⟩
    have hp'' : (par1 s ⟨j'.val, by omega⟩ == some p) = true := beq_iff_eq.mpr hp'
    simp only [hp'', ↓reduceIte, Bool.not_eq_true'] at h
    exact h
  · rintro ⟨h1, h2, hall⟩
    refine ⟨⟨h1, h2⟩, fun j' => ?_⟩
    by_cases hp' : par1 s ⟨j'.val, by omega⟩ = some p
    · have hp'' : (par1 s ⟨j'.val, by omega⟩ == some p) = true := beq_iff_eq.mpr hp'
      simp only [hp'', ↓reduceIte, Bool.not_eq_true']
      exact hall ⟨j'.val, by omega⟩ j'.isLt hp'
    · have hp'' : (par1 s ⟨j'.val, by omega⟩ == some p) = false := beq_false_of_ne hp'
      simp only [hp'', Bool.false_eq_true, ↓reduceIte]

private theorem lbl2_sub_lbl1 {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {j : Fin (2 * n)} {q : Fin n}
    (h : lbl2 A s a j q = true) : lbl1 A s a j q = true := by
  cases hp : par1 s j with
  | none =>
    rw [lbl2_eq_of_par1_none A a hp] at h
    exact h
  | some p => exact ((lbl2_eq_true_iff_of_par1_some A hs a hp q).mp h).1

private theorem lbl2_sub_parent {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {j p : Fin (2 * n)}
    (hp : par1 s j = some p) {q : Fin n} (h : lbl2 A s a j q = true) :
    lbl2 A s a p q = true :=
  ((lbl2_eq_true_iff_of_par1_some A hs a hp q).mp h).2.1

private theorem lbl2_sib_disj {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {j₁ j₂ p : Fin (2 * n)}
    (hlt : j₁.val < j₂.val) (hp₁ : par1 s j₁ = some p) (hp₂ : par1 s j₂ = some p) (q : Fin n) :
    ¬ (lbl2 A s a j₁ q = true ∧ lbl2 A s a j₂ q = true) := by
  rintro ⟨h1, h2⟩
  have hf := ((lbl2_eq_true_iff_of_par1_some A hs a hp₂ q).mp h2).2.2 j₁ hlt hp₁
  rw [h1] at hf
  exact Bool.noConfusion hf

private theorem lbl2_least_child {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {p j : Fin (2 * n)} {q : Fin n}
    (hpq : lbl2 A s a p q = true) (hpj : par1 s j = some p) (hj1 : lbl1 A s a j q = true) :
    ∃ c : Fin (2 * n), c.val ≤ j.val ∧ par1 s c = some p ∧ lbl2 A s a c q = true := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < 2 * n, par1 s ⟨m, hm⟩ = some p ∧ lbl1 A s a ⟨m, hm⟩ q = true :=
    ⟨j.val, j.isLt, hpj, hj1⟩
  let m := Nat.find hex
  obtain ⟨hm, hpm, h1m⟩ := Nat.find_spec hex
  have hle : m ≤ j.val := Nat.find_min' hex ⟨j.isLt, hpj, hj1⟩
  refine ⟨⟨m, hm⟩, hle, hpm, (lbl2_eq_true_iff_of_par1_some A hs a hpm q).mpr ⟨h1m, hpq, ?_⟩⟩
  intro j' hj' hp'
  cases h : lbl2 A s a j' q
  · rfl
  · exfalso
    exact Nat.find_min hex hj' ⟨j'.isLt, hp', lbl2_sub_lbl1 A hs a h⟩

private theorem hasGreenAnc_eq_of_par1_none {n : ℕ} {Symbol : Type u}
    (A : NA.Buchi (Fin n) Symbol) [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {s : RawPState n} (a : Symbol) {j : Fin (2 * n)}
    (hp : par1 s j = none) : hasGreenAnc A s a j = false := by
  unfold hasGreenAnc
  rw [hasGreenAncAux]
  simp only [j.isLt, ↓reduceDIte, Fin.eta, hp]

private theorem hasGreenAnc_eq_of_par1_some {n : ℕ} {Symbol : Type u}
    (A : NA.Buchi (Fin n) Symbol) [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {s : RawPState n} (hs : PStateInv s) (a : Symbol)
    {j p : Fin (2 * n)} (hp : par1 s j = some p) :
    hasGreenAnc A s a j = (isGreen A s a p || hasGreenAnc A s a p) := by
  have hlt := (par1_lt hs hp).1
  unfold hasGreenAnc
  conv_lhs => rw [hasGreenAncAux]
  simp only [j.isLt, ↓reduceDIte, Fin.eta, hp, hlt]

private theorem survives_parent {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {j p : Fin (2 * n)}
    (hj : survives A s a j = true) (hp : par1 s j = some p) :
    survives A s a p = true ∧ isGreen A s a p = false := by
  simp only [survives, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hj ⊢
  obtain ⟨⟨hjlt, hne⟩, hno⟩ := hj
  rw [hasGreenAnc_eq_of_par1_some A hs a hp, Bool.or_eq_false_iff] at hno
  obtain ⟨q, hq⟩ := (hasElem_eq_true_iff _).mp hne
  have hplt := (par1_lt hs hp).1
  exact ⟨⟨⟨by omega, (hasElem_eq_true_iff _).mpr ⟨q, lbl2_sub_parent A hs a hp hq⟩⟩, hno.2⟩, hno.1⟩

private theorem survives_zero_of_survives {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) :
    ∀ (m : ℕ) (hm : m < 2 * n), survives A s a ⟨m, hm⟩ = true →
      survives A s a ⟨0, by omega⟩ = true := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hms
    by_cases hm0 : m = 0
    · subst hm0
      exact hms
    · have hm2k : m < 2 * s.size.val := by
        simp only [survives, Bool.and_eq_true, decide_eq_true_eq] at hms
        exact hms.1.1
      have hne : par1 s ⟨m, hm⟩ ≠ none := fun hn => hm0 ((par1_none_iff hs hm2k).mp hn)
      obtain ⟨pm, hpm⟩ := Option.ne_none_iff_exists'.mp hne
      exact ih pm.val (par1_lt hs hpm).1 pm.isLt (survives_parent A hs a hms hpm).1

/-- Proper ancestor relation along `par1`. -/
private inductive IsPar1Anc {n : ℕ} (s : RawPState n) : Fin (2 * n) → Fin (2 * n) → Prop where
  | parent {p c : Fin (2 * n)} (hp : par1 s c = some p) : IsPar1Anc s p c
  | trans {a p c : Fin (2 * n)} (ha : IsPar1Anc s a p) (hp : par1 s c = some p) : IsPar1Anc s a c

private theorem isPar1Anc_first_child {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {u v : Fin (2 * n)} (hanc : IsPar1Anc s u v) :
    ∃ c : Fin (2 * n), par1 s c = some u ∧ c.val ≤ v.val ∧
      (survives A s a v = true → survives A s a c = true) ∧
      (∀ q, lbl2 A s a v q = true → lbl2 A s a c q = true) := by
  induction hanc with
  | parent hp => exact ⟨_, hp, le_rfl, id, fun _ h => h⟩
  | trans ha hp ih =>
    obtain ⟨c, hc, hcle, hcsurv, hclbl⟩ := ih
    have hlt := (par1_lt hs hp).1
    exact ⟨c, hc, by omega,
      fun hv => hcsurv (survives_parent A hs a hv hp).1,
      fun q hq => hclbl q (lbl2_sub_parent A hs a hp hq)⟩

private theorem isPar1Anc_of_lt_shared_lbl2 {n : ℕ} {Symbol : Type u}
    (A : NA.Buchi (Fin n) Symbol) [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {s : RawPState n} (hs : PStateInv s) (a : Symbol)
    (q : Fin n) :
    ∀ (m : ℕ) (j₁ j₂ : Fin (2 * n)),
      j₂.val = m → j₁.val < j₂.val → j₂.val < 2 * s.size.val →
      lbl2 A s a j₁ q = true → lbl2 A s a j₂ q = true → IsPar1Anc s j₁ j₂ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j₁ j₂ hm hlt hj2 h1 h2
    have hpar_ne : par1 s j₂ ≠ none := fun hnone =>
      (show j₂.val ≠ 0 by omega) ((par1_none_iff hs hj2).mp hnone)
    obtain ⟨p₂, hp₂⟩ := Option.ne_none_iff_exists'.mp hpar_ne
    have hp₂_lt : p₂.val < j₂.val := (par1_lt hs hp₂).1
    have hp₂_lbl : lbl2 A s a p₂ q = true := lbl2_sub_parent A hs a hp₂ h2
    rcases lt_trichotomy j₁.val p₂.val with hlt1 | heq1 | hgt1
    · exact IsPar1Anc.trans
        (ih p₂.val (by omega) j₁ p₂ rfl hlt1 (by omega) h1 hp₂_lbl) hp₂
    · exact Fin.ext heq1.symm ▸ IsPar1Anc.parent hp₂
    · have hanc := ih j₁.val (by omega) p₂ j₁ rfl hgt1 (by omega) hp₂_lbl h1
      obtain ⟨c, hcp, hcle, _, hclbl⟩ := isPar1Anc_first_child A hs a hanc
      exact absurd ⟨hclbl q h1, h2⟩ (lbl2_sib_disj A hs a (by omega) hcp hp₂ q)

private theorem survList_length_le {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) :
    (survList A s a).length ≤ n := by
  classical
  have hpriv : ∀ j : Fin (2 * n), survives A s a j = true →
      ∃ q : Fin n, lbl2 A s a j q = true ∧
        ∀ c : Fin (2 * n), survives A s a c = true → par1 s c = some j →
          lbl2 A s a c q = false := by
    intro j hj
    have hj' := hj
    simp only [survives, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hj'
    obtain ⟨⟨_, hne⟩, _⟩ := hj'
    by_cases hgr : isGreen A s a j = true
    · obtain ⟨q, hq⟩ := (hasElem_eq_true_iff _).mp hne
      refine ⟨q, hq, fun c hc hpc => ?_⟩
      have hnot := (survives_parent A hs a hc hpc).2
      rw [hgr] at hnot
      exact Bool.noConfusion hnot
    · by_cases hjk : j.val < s.size.val
      · have hnot_all : ¬ ((List.finRange n).all fun q =>
            !lbl2 A s a j q ||
              (List.finRange (2 * n)).any fun c =>
                decide (c.val < 2 * s.size.val) && (par1 s c == some j) &&
                  lbl2 A s a c q) = true := fun hall =>
          hgr (by
            simp only [isGreen, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨hjk, hne⟩, hall⟩)
        simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
          Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          not_forall, not_or, not_exists, not_and] at hnot_all
        obtain ⟨q, hqF, hnoc⟩ := hnot_all
        refine ⟨q, Bool.eq_true_of_not_eq_false hqF, fun c hc hpc => ?_⟩
        simp only [survives, Bool.and_eq_true, decide_eq_true_eq] at hc
        cases hcq : lbl2 A s a c q
        · rfl
        · exact (hnoc c ⟨hc.1.1, hpc⟩ hcq).elim
      · obtain ⟨q, hq⟩ := (hasElem_eq_true_iff _).mp hne
        exact ⟨q, hq, fun c _ hpc => (hjk (par1_lt hs hpc).2.2).elim⟩
  let S := survList A s a
  have hmemS : ∀ j ∈ S, survives A s a j = true := fun j hj => (List.mem_filter.mp hj).2
  let pick : {j // j ∈ S} → Fin n := fun x =>
    Classical.choose (hpriv x.val (hmemS x.val x.property))
  have hlt_contra : ∀ x y : {j // j ∈ S}, x.val.val < y.val.val → pick x = pick y → False := by
    intro x y hlt hxy
    have hx : lbl2 A s a x.val (pick x) = true ∧
        ∀ c, survives A s a c = true → par1 s c = some x.val → lbl2 A s a c (pick x) = false :=
      Classical.choose_spec (hpriv x.val (hmemS x.val x.property))
    have hy : lbl2 A s a y.val (pick y) = true ∧
        ∀ c, survives A s a c = true → par1 s c = some y.val → lbl2 A s a c (pick y) = false :=
      Classical.choose_spec (hpriv y.val (hmemS y.val y.property))
    rw [← hxy] at hy
    have hylt : y.val.val < 2 * s.size.val := by
      have h := hmemS y.val y.property
      simp only [survives, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1
    have hanc := isPar1Anc_of_lt_shared_lbl2 A hs a (pick x) y.val.val x.val y.val rfl hlt hylt
      hx.1 hy.1
    obtain ⟨c, hcp, _, hcsurv, hclbl⟩ := isPar1Anc_first_child A hs a hanc
    have hf := hx.2 c (hcsurv (hmemS y.val y.property)) hcp
    rw [hclbl (pick x) hy.1] at hf
    exact Bool.noConfusion hf
  have hpick_inj : Function.Injective pick := fun x y hxy => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext (Fin.ext h))) with hlt | hgt
    · exact hlt_contra x y hlt hxy
    · exact hlt_contra y x hgt hxy.symm
  have hcard : S.length = Fintype.card {j // j ∈ S} := by
    have hnodup : S.Nodup := (List.nodup_finRange (2 * n)).filter _
    have hsub := Fintype.card_of_subtype S.toFinset (fun _ => List.mem_toFinset)
    rw [List.toFinset_card_of_nodup hnodup] at hsub
    exact hsub.symm
  calc S.length = Fintype.card {j // j ∈ S} := hcard
    _ ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective pick hpick_inj
    _ = n := Fintype.card_fin n

private theorem survList_getElem_lt {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) {i j : ℕ}
    (hi : i < (survList A s a).length) (hj : j < (survList A s a).length) (hij : i < j) :
    (survList A s a)[i].val < (survList A s a)[j].val := by
  have hpw : (List.finRange (2 * n)).Pairwise (fun x y => x.val < y.val) := by
    rw [List.pairwise_iff_getElem]
    intro i' j' _ _ hij'
    simp only [List.getElem_finRange]
    exact hij'
  exact (List.pairwise_iff_getElem.mp (hpw.filter _)) i j hi hj hij

private theorem survList_getElem_ge_index {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (i : ℕ) (hi : i < (survList A s a).length) :
    i ≤ (survList A s a)[i].val := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hlt := survList_getElem_lt A s a (by omega) hi (Nat.lt_succ_self i)
    have hprev := ih (by omega)
    omega

private theorem survList_mem_iff {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (x : Fin (2 * n)) :
    x ∈ survList A s a ↔ survives A s a x = true := by
  simp only [survList, List.mem_filter, List.mem_finRange, true_and]

private theorem survList_getElem_eq_of_le {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) {i : ℕ} (hi : i < (survList A s a).length)
    (hle : (survList A s a)[i].val ≤ i) :
    ∀ m (hm : m ≤ i),
      (survList A s a)[m]'(lt_of_le_of_lt hm hi) =
        ⟨m, lt_of_le_of_lt hm
          (lt_of_le_of_lt (survList_getElem_ge_index A s a i hi) (survList A s a)[i].isLt)⟩ ∧
      survives A s a
        ⟨m, lt_of_le_of_lt hm
          (lt_of_le_of_lt (survList_getElem_ge_index A s a i hi)
            (survList A s a)[i].isLt)⟩ = true := by
  have hi_lt2n : i < 2 * n :=
    lt_of_le_of_lt (survList_getElem_ge_index A s a i hi) (survList A s a)[i].isLt
  have hval : ∀ m (hm : m ≤ i), (survList A s a)[m]'(lt_of_le_of_lt hm hi) = ⟨m, by omega⟩ := by
    intro m hm
    have h1 := survList_getElem_ge_index A s a m (by omega)
    have hstep : ∀ d (hd : m + d ≤ i),
        (survList A s a)[m].val + d ≤ (survList A s a)[m + d]'(lt_of_le_of_lt hd hi) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ihd =>
        intro hmd
        have hlt := survList_getElem_lt A s a (i := m + d) (j := m + d + 1)
          (by omega) (by omega) (by omega)
        have hprev := ihd (by omega)
        exact by
          change (survList A s a)[m].val + (d + 1) ≤ (survList A s a)[m + d + 1]'(by omega)
          omega
    have h2 := hstep (i - m) (by omega)
    have hget_eq : (survList A s a)[m + (i - m)]'(by omega) = (survList A s a)[i] := by
      congr 1
      omega
    rw [hget_eq] at h2
    exact Fin.ext (show (survList A s a)[m].val = m by omega)
  intro m hm
  refine ⟨hval m hm, ?_⟩
  have hmem : (survList A s a)[m]'(lt_of_le_of_lt hm hi) ∈ survList A s a := List.getElem_mem _
  rw [hval m hm] at hmem
  exact (survList_mem_iff A s a _).mp hmem

private theorem indexIn_getElem {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol)
    {idx : ℕ} (hidx : idx < (survList A s a).length) :
    indexIn (survList A s a) (survList A s a)[idx] =
      some ⟨idx, lt_of_lt_of_le hidx (survList_length_le A hs a)⟩ := by
  have hnodup : (survList A s a).Nodup := (List.nodup_finRange _).filter _
  have hpos : (survList A s a).idxOf? (survList A s a)[idx] = some idx := by
    rw [List.idxOf?_eq_some_iff]
    exact ⟨hidx, rfl, fun j hj hEq =>
      Nat.ne_of_lt hj ((List.Nodup.getElem_inj_iff hnodup).mp hEq)⟩
  have hlt : idx < n := lt_of_lt_of_le hidx (survList_length_le A hs a)
  simp only [indexIn, hpos, hlt, ↓reduceDIte]

private theorem indexIn_eq_some_iff {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) (x : Fin (2 * n)) (idx : Fin n) :
    indexIn (survList A s a) x = some idx ↔
      ∃ h : idx.val < (survList A s a).length, (survList A s a)[idx.val] = x := by
  constructor
  · intro h
    unfold indexIn at h
    cases hidx : (survList A s a).idxOf? x with
    | none =>
      rw [hidx] at h
      cases h
    | some pos =>
      rw [hidx] at h
      dsimp only at h
      split_ifs at h with hlt
      · obtain ⟨hpos_lt, hget, _⟩ := (List.idxOf?_eq_some_iff).mp hidx
        have heq : pos = idx.val := congrArg Fin.val (Option.some.inj h)
        subst heq
        exact ⟨hpos_lt, hget⟩
  · rintro ⟨h, rfl⟩
    rw [indexIn_getElem A hs a h]

private theorem stepRaw_parent_eq_some_iff {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) (i p : Fin n) :
    (stepRaw A s a).1.parent i = some p ↔
      ∃ (hi : i.val < (survList A s a).length) (hp : p.val < (survList A s a).length),
        par1 s (survList A s a)[i.val] = some (survList A s a)[p.val] := by
  dsimp only [stepRaw]
  constructor
  · intro h
    split_ifs at h with hi
    · cases hpi : par1 s (survList A s a)[i.val] with
      | none =>
        rw [hpi] at h
        cases h
      | some pj =>
        rw [hpi, Option.bind_some, indexIn_eq_some_iff A hs a] at h
        obtain ⟨hp, hget⟩ := h
        exact ⟨hi, hp, hget ▸ hpi⟩
  · rintro ⟨hi, hp, hpi⟩
    rw [dite_eq_left hi, hpi, Option.bind_some, indexIn_getElem A hs a hp]

private theorem stepRaw_inv {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) :
    PStateInv (stepRaw A s a).1 := by
  have hlen : (survList A s a).length ≤ n := survList_length_le A hs a
  have hsize : (stepRaw A s a).1.size.val = (survList A s a).length := by
    simp only [stepRaw, hlen, ↓reduceDIte]
  have hlbl : ∀ i : Fin n, (stepRaw A s a).1.label i =
      if h : i.val < (survList A s a).length then lbl2 A s a (survList A s a)[i.val]
      else fun _ => false := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hsize] at hi
    rw [hlbl, dite_eq_left hi]
    have hsurv := (survList_mem_iff A s a _).mp (List.getElem_mem hi)
    simp only [survives, Bool.and_eq_true, hasElem_eq_true_iff] at hsurv
    exact hsurv.1.2
  · intro i hi q
    rw [hsize] at hi
    rw [hlbl, dite_eq_right (show ¬ i.val < (survList A s a).length by omega)]
  · intro i hi
    rw [hsize] at hi
    dsimp only [stepRaw]
    rw [dite_eq_right (show ¬ i.val < (survList A s a).length by omega)]
  · intro i p hp
    obtain ⟨hi, hp_lt, hpi⟩ := (stepRaw_parent_eq_some_iff A hs a i p).mp hp
    have hlt_val := (par1_lt hs hpi).1
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have hpi_eq : p = i := Fin.ext heq.symm
      subst hpi_eq
      exact lt_irrefl _ hlt_val
    · exact absurd hlt_val (not_lt.mpr (le_of_lt (survList_getElem_lt A s a hi hp_lt hgt)))
  · intro i p hp q hq
    obtain ⟨hi, hp_lt, hpi⟩ := (stepRaw_parent_eq_some_iff A hs a i p).mp hp
    rw [hlbl, dite_eq_left hi] at hq
    rw [hlbl, dite_eq_left hp_lt]
    exact lbl2_sub_parent A hs a hpi hq
  · intro i j p hij hpi hpj q ⟨hiq, hjq⟩
    obtain ⟨hi, _, hpi'⟩ := (stepRaw_parent_eq_some_iff A hs a i p).mp hpi
    obtain ⟨hj, _, hpj'⟩ := (stepRaw_parent_eq_some_iff A hs a j p).mp hpj
    rw [hlbl, dite_eq_left hi] at hiq
    rw [hlbl, dite_eq_left hj] at hjq
    exact lbl2_sib_disj A hs a (survList_getElem_lt A s a hi hj hij) hpi' hpj' q ⟨hiq, hjq⟩
  · intro i hi
    rw [hsize] at hi
    dsimp only [stepRaw]
    rw [dite_eq_left hi]
    have hsurv := (survList_mem_iff A s a _).mp (List.getElem_mem hi)
    have hlt2k : (survList A s a)[i.val].val < 2 * s.size.val := by
      simp only [survives, Bool.and_eq_true, decide_eq_true_eq] at hsurv
      exact hsurv.1.1
    constructor
    · intro hnone
      cases hpi : par1 s (survList A s a)[i.val] with
      | none =>
        have h0 := (par1_none_iff hs hlt2k).mp hpi
        have hle := survList_getElem_ge_index A s a i.val hi
        omega
      | some pj =>
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem
          ((survList_mem_iff A s a pj).mpr (survives_parent A hs a hsurv hpi).1)
        rw [hpi, Option.bind_some, ← hget, indexIn_getElem A hs a hidx] at hnone
        cases hnone
    · intro hi0
      have h0surv := survives_zero_of_survives A hs a _ _ hsurv
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((survList_mem_iff A s a _).mpr h0surv)
      have hidx0 : idx = 0 := by
        have hge := survList_getElem_ge_index A s a idx hidx
        rw [hget] at hge
        dsimp only at hge
        omega
      subst hidx0
      have hget_i : (survList A s a)[i.val] = ⟨0, by omega⟩ := by simpa only [hi0] using hget
      rw [hget_i, (par1_none_iff hs (by rw [← hget_i]; exact hlt2k)).mpr rfl]
      rfl

/-! ### Part 4: Priority-step characterization and run invariants -/

private def rawRun {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (w : ωSequence Symbol) : ℕ → RawPState n
  | 0 => initRaw A
  | t + 1 => (stepRaw A (rawRun A w t) (w t)).1

private theorem rawRun_inv {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (w : ωSequence Symbol) :
    ∀ t : ℕ, PStateInv (rawRun A w t)
  | 0 => initRaw_inv A
  | t + 1 => stepRaw_inv A (rawRun_inv A w t) (w t)

private theorem detRun_eq_rawRun {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (w : ωSequence Symbol) :
    ∀ t : ℕ,
      (pitermanStateEquivFin n).symm ((pitermanDetParity A).run w t) =
        match t with
        | 0 => (initRaw A, ⟨1, by omega⟩)
        | k + 1 => stepRaw A (rawRun A w k) (w k)
  | 0 => (pitermanStateEquivFin n).symm_apply_apply _
  | k + 1 => by
    have ih := detRun_eq_rawRun A w k
    change (pitermanStateEquivFin n).symm
      ((pitermanStateEquivFin n)
        (stepRaw A ((pitermanStateEquivFin n).symm ((pitermanDetParity A).run w k)).1 (w k))) = _
    rw [(pitermanStateEquivFin n).symm_apply_apply, ih]
    cases k <;> rfl

private theorem detRun_prio_succ {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (w : ωSequence Symbol) (t : ℕ) :
    (pitermanDetParity A).prio ((pitermanDetParity A).run w (t + 1)) =
      2 * n + 2 - minPrioStep A (rawRun A w t) (w t) := by
  change ((pitermanStateEquivFin n).symm ((pitermanDetParity A).run w (t + 1))).2.val = _
  rw [detRun_eq_rawRun]
  rfl

private theorem find?_finRange_le {k : ℕ} (p : Fin k → Bool) {i j : Fin k}
    (hfind : (List.finRange k).find? p = some j) (hi : p i = true) :
    j.val ≤ i.val := by
  obtain ⟨_, idx, hidx, hget, hprev⟩ := List.find?_eq_some_iff_getElem.mp hfind
  have hj_eq : j.val = idx := by
    have h1 := congrArg Fin.val hget
    rw [List.getElem_finRange] at h1
    exact h1.symm
  by_contra hgt
  have hlt : i.val < idx := by omega
  have hfalse := hprev i.val hlt
  rw [List.getElem_finRange] at hfalse
  have hcast : Fin.cast (List.length_finRange) ⟨i.val, lt_trans hlt hidx⟩ = i := Fin.ext rfl
  rw [hcast, hi] at hfalse
  exact Bool.noConfusion hfalse

private theorem lt_firstRed_of_survives {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} {a : Symbol} {v : Fin n}
    (hsu : ∀ i : Fin s.size.val, i.val ≤ v.val → survives A s a (liftIdx i) = true) :
    v.val < firstRed A s a := by
  unfold firstRed
  cases hro : (List.finRange s.size.val).find? _ with
  | none => exact v.isLt
  | some j =>
    dsimp only
    by_contra hle
    have hjs := hsu j (by omega)
    have hred := List.find?_some hro
    rw [hjs] at hred
    exact Bool.noConfusion hred

private theorem firstRed_le_of_not_survives {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} {a : Symbol} {i : Fin s.size.val}
    (hnot : survives A s a (liftIdx i) = false) : firstRed A s a ≤ i.val := by
  unfold firstRed
  have hred : (!survives A s a (liftIdx i)) = true := by simp [hnot]
  cases hro : (List.finRange s.size.val).find? _ with
  | none => exact absurd hred (List.find?_eq_none.mp hro i (List.mem_finRange i))
  | some j => exact find?_finRange_le _ hro hred

private theorem firstGreen_le_of_isGreen {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} {a : Symbol} {i : Fin s.size.val}
    (hsu : survives A s a (liftIdx i) = true) (hgr : isGreen A s a (liftIdx i) = true) :
    firstGreen A s a ≤ i.val := by
  unfold firstGreen
  have htrue : (survives A s a (liftIdx i) && isGreen A s a (liftIdx i)) = true := by
    simp [hsu, hgr]
  cases hgo : (List.finRange s.size.val).find? _ with
  | none => exact absurd htrue (List.find?_eq_none.mp hgo i (List.mem_finRange i))
  | some j => exact find?_finRange_le _ hgo htrue

private theorem minPrioStep_ge_imp {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (a : Symbol) (f : ℕ) (hge : 2 * f + 2 ≤ minPrioStep A s a)
    (i : Fin s.size.val) (hif : i.val ≤ f) :
    survives A s a (liftIdx i) = true := by
  have hfe : f < firstRed A s a := by
    unfold minPrioStep at hge
    dsimp only at hge
    split_ifs at hge with h1 h2
    · omega
    · omega
    · have : firstRed A s a = n := by
        unfold firstRed at h2 ⊢
        cases hro : (List.finRange s.size.val).find? _ with
        | none => rfl
        | some j =>
          rw [hro] at h2
          exact (h2 j.isLt).elim
      omega
  cases h : survives A s a (liftIdx i)
  · have := firstRed_le_of_not_survives A h
    omega
  · rfl

private theorem minPrioStep_eq_even_imp {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (a : Symbol) (f : ℕ) (heq : minPrioStep A s a = 2 * f + 2) :
    ∃ hf : f < s.size.val,
      survives A s a ⟨f, by have := s.size.isLt; omega⟩ = true ∧
      isGreen A s a ⟨f, by have := s.size.isLt; omega⟩ = true := by
  unfold minPrioStep at heq
  dsimp only at heq
  split_ifs at heq with h1 h2
  · have he := firstRed_le A s a
    unfold firstGreen at h1 heq
    cases hgo : (List.finRange s.size.val).find? _ with
    | none =>
      rw [hgo] at h1
      dsimp only at h1
      omega
    | some j =>
      rw [hgo] at heq
      dsimp only at heq
      have hfj : f = j.val := by omega
      have hprop := List.find?_some hgo
      simp only [Bool.and_eq_true] at hprop
      subst hfj
      exact ⟨j.isLt, hprop⟩
  · omega
  · omega

private theorem minPrioStep_odd_gt {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} {a : Symbol} {v : Fin n}
    (hsu : ∀ i : Fin s.size.val, i.val ≤ v.val → survives A s a (liftIdx i) = true)
    (hodd : Odd (minPrioStep A s a)) : 2 * v.val + 2 < minPrioStep A s a := by
  have he := lt_firstRed_of_survives A hsu
  unfold minPrioStep at hodd ⊢
  dsimp only at hodd ⊢
  split_ifs at hodd ⊢
  · exact absurd ⟨firstGreen A s a + 1, by omega⟩ (Nat.not_even_iff_odd.mpr hodd)
  · omega
  · have := v.isLt
    omega

private theorem minPrioStep_le_of_green {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} {a : Symbol} {v : Fin n} {i : Fin s.size.val}
    (hsu : ∀ j : Fin s.size.val, j.val ≤ v.val → survives A s a (liftIdx j) = true)
    (hiv : i.val ≤ v.val) (hgr : isGreen A s a (liftIdx i) = true) :
    minPrioStep A s a ≤ 2 * v.val + 2 := by
  have he := lt_firstRed_of_survives A hsu
  have hf := firstGreen_le_of_isGreen A (hsu i hiv) hgr
  unfold minPrioStep
  dsimp only
  rw [ite_eq_left (show firstGreen A s a < firstRed A s a by omega)]
  omega

/-- Every state in any label of `rawRun A w t` is reachable from `A.start` along `w[0 .. t]`. -/
private theorem rawRun_label_reachable {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (w : ωSequence Symbol) :
    ∀ (t : ℕ) (i q : Fin n), (rawRun A w t).label i q = true →
      ∃ q₀ ∈ A.start, HasRunSeg A w 0 t q₀ q
  | 0, i, q, hq => by
    change (initRaw A).label i q = true at hq
    unfold initRaw at hq
    split_ifs at hq with h
    · simp only [beq_iff_eq] at hq
      split_ifs at hq with hi0
      · exact ⟨q, of_decide_eq_true hq, hasRunSeg_refl A w 0 q⟩
  | t + 1, i, q, hq => by
    change (stepRaw A (rawRun A w t) (w t)).1.label i q = true at hq
    dsimp only [stepRaw] at hq
    split_ifs at hq with hi
    · have h1 := lbl2_sub_lbl1 A (rawRun_inv A w t) (w t) hq
      have hpost : ∃ idx : Fin n, postSet A ((rawRun A w t).label idx) (w t) q = true := by
        unfold lbl1 at h1
        dsimp only at h1
        split_ifs at h1 with hlt1 hlt2
        · exact ⟨⟨_, by have := (rawRun A w t).size.isLt; omega⟩, h1⟩
        · simp only [Bool.and_eq_true] at h1
          exact ⟨⟨_, by have := (rawRun A w t).size.isLt; omega⟩, h1.1⟩
      obtain ⟨idx, hidx⟩ := hpost
      obtain ⟨q₁, hq₁, htr⟩ := (postSet_eq_true_iff A _ _ _).mp hidx
      obtain ⟨q₀, hq₀, hseg⟩ := rawRun_label_reachable A w t idx q₁ hq₁
      exact ⟨q₀, hq₀, hasRunSeg_step (Nat.zero_le t) hseg htr⟩

/-- Stability of node `f` when all nodes `≤ f` survive at step `a`. -/
private theorem stable_step_node {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {f : Fin n} (hfk : f.val < s.size.val)
    (hsurv : ∀ i : Fin s.size.val, i.val ≤ f.val → survives A s a (liftIdx i) = true) :
    f.val < (stepRaw A s a).1.size.val ∧
    (stepRaw A s a).1.label f = lbl2 A s a (liftFin f) ∧
    (∀ i : Fin n, i.val ≤ f.val →
      ∃ hi : i.val < (survList A s a).length, (survList A s a)[i.val] = liftFin i) := by
  have hlen := survList_length_le A hs a
  have hget : ∀ m (hm : m ≤ f.val),
      ∃ hlt : m < (survList A s a).length, (survList A s a)[m] = ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      obtain ⟨idx0, hidx0, hget0⟩ := List.getElem_of_mem
        ((survList_mem_iff A s a _).mpr (hsurv ⟨0, by omega⟩ hm))
      have hge0 := survList_getElem_ge_index A s a idx0 hidx0
      rw [hget0] at hge0
      have h0 : idx0 = 0 := by dsimp only at hge0; omega
      subst h0
      exact ⟨hidx0, hget0⟩
    | succ m ihm =>
      intro hm
      obtain ⟨hmlt, hmeq⟩ := ihm (by omega)
      obtain ⟨idxm, hidxm, hgetm⟩ := List.getElem_of_mem
        ((survList_mem_iff A s a _).mpr (hsurv ⟨m + 1, by omega⟩ hm))
      have hgem := survList_getElem_ge_index A s a idxm hidxm
      rw [hgetm] at hgem
      have hgt : m < idxm := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · have hval := congrArg Fin.val (hmeq.symm.trans hgetm)
          dsimp only at hval
          omega
        · have hlt_el := survList_getElem_lt A s a hidxm hmlt hlt'
          rw [hgetm, hmeq] at hlt_el
          dsimp only at hlt_el
          omega
      have heq : idxm = m + 1 := by dsimp only at hgem; omega
      subst heq
      exact ⟨hidxm, hgetm⟩
  obtain ⟨hf_lt, hf_eq⟩ := hget f.val le_rfl
  refine ⟨by simp only [stepRaw, hlen, ↓reduceDIte]; exact hf_lt, ?_, fun i hi => hget i.val hi⟩
  simp only [stepRaw, hf_lt, ↓reduceDIte, hf_eq]

/-- Tracking a child of a non-green stable node `v` across one `stepRaw` transition. -/
private theorem step_child_of_par1 {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {v q' : Fin n} (hvk : v.val < s.size.val)
    (hsu_v : ∀ i : Fin s.size.val, i.val ≤ v.val → survives A s a (liftIdx i) = true)
    (hno_gr : isGreen A s a (liftFin v) = false) (hv_lbl2 : lbl2 A s a (liftFin v) q' = true)
    {j0 : Fin (2 * n)} (hpar0 : par1 s j0 = some (liftFin v)) (hlbl0 : lbl1 A s a j0 q' = true) :
    ∃ c' : Fin n,
      c'.val ≤ j0.val ∧
      c'.val < (stepRaw A s a).1.size.val ∧
      (stepRaw A s a).1.parent c' = some v ∧
      (stepRaw A s a).1.label c' q' = true ∧
      (c'.val = j0.val →
        ∀ i : Fin s.size.val, i.val ≤ c'.val → survives A s a (liftIdx i) = true) := by
  have hstab := stable_step_node A hs a (f := v) hvk hsu_v
  obtain ⟨c, hcle, hpc, hclbl2⟩ := lbl2_least_child A hs a hv_lbl2 hpar0 hlbl0
  have hv_noanc : hasGreenAnc A s a (liftFin v) = false := by
    have hv_surv := hsu_v ⟨v.val, hvk⟩ le_rfl
    simp only [survives, Bool.and_eq_true, Bool.not_eq_true'] at hv_surv
    exact hv_surv.2
  have hc_surv : survives A s a c = true := by
    simp only [survives, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      hasElem_eq_true_iff]
    refine ⟨⟨(par1_lt hs hpc).2.1, q', hclbl2⟩, ?_⟩
    rw [hasGreenAnc_eq_of_par1_some A hs a hpc, hno_gr, hv_noanc]
    rfl
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((survList_mem_iff A s a c).mpr hc_surv)
  have hlen := survList_length_le A hs a
  let c' : Fin n := ⟨idx, lt_of_lt_of_le hidx hlen⟩
  have hidx_le : idx ≤ c.val := hget ▸ survList_getElem_ge_index A s a idx hidx
  obtain ⟨hv_lt, hv_get⟩ := hstab.2.2 v le_rfl
  refine ⟨c', by dsimp only [c']; omega, by simp only [stepRaw, hlen, ↓reduceDIte]; exact hidx, ?_,
    by simp only [stepRaw, c', hidx, ↓reduceDIte, hget, hclbl2], fun heq i hic => ?_⟩
  · exact (stepRaw_parent_eq_some_iff A hs a c' v).mpr ⟨hidx, hv_lt, by rw [hget, hv_get, hpc]⟩
  · have hS_le : (survList A s a)[idx].val ≤ idx := by
      rw [hget]
      dsimp only [c'] at heq
      omega
    exact (survList_getElem_eq_of_le A s a hidx hS_le i.val hic).2

private theorem par1_spawn {n : ℕ} {s : RawPState n} {v : Fin n} (hvk : v.val < s.size.val) :
    par1 s ⟨s.size.val + v.val, by have := s.size.isLt; omega⟩ = some (liftFin v) := by
  dsimp only [par1]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg some (Fin.ext (by dsimp only; omega))

private theorem lbl1_spawn_iff {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (a : Symbol) {v q' : Fin n} (hvk : v.val < s.size.val) :
    lbl1 A s a ⟨s.size.val + v.val, by have := s.size.isLt; omega⟩ q' = true ↔
      (∃ q : Fin n, s.label v q = true ∧ A.Tr q a q') ∧ q' ∈ A.accept := by
  dsimp only [lbl1]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hsub : (⟨s.size.val + v.val - s.size.val, by have := s.size.isLt; omega⟩ : Fin n) = v :=
    Fin.ext (by dsimp only; omega)
  rw [hsub, postSet_eq_true_iff]

private theorem no_child_of_isGreen {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {f : Fin n} (hfk : f.val < s.size.val)
    (hsu : ∀ i : Fin s.size.val, i.val ≤ f.val → survives A s a (liftIdx i) = true)
    (hgr : isGreen A s a (liftFin f) = true) (c : Fin n) :
    (stepRaw A s a).1.parent c ≠ some f := fun hpc => by
  obtain ⟨hc_lt, _, hpar⟩ := (stepRaw_parent_eq_some_iff A hs a c f).mp hpc
  obtain ⟨_, hf_get⟩ := (stable_step_node A hs a hfk hsu).2.2 f le_rfl
  rw [hf_get] at hpar
  have hsurv_c := (survList_mem_iff A s a _).mp (List.getElem_mem hc_lt)
  have hf_false := (survives_parent A hs a hsurv_c hpar).2
  rw [hgr] at hf_false
  exact Bool.noConfusion hf_false

private theorem root_tracks_run {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {w : ωSequence Symbol} {r : ωSequence (Fin n)}
    (hr0 : r 0 ∈ A.start) (hrtr : ∀ t, A.Tr (r t) (w t) (r (t + 1))) (t : ℕ) :
    0 < (rawRun A w t).size.val ∧ (rawRun A w t).label ⟨0, Fin.pos (r 0)⟩ (r t) = true ∧
      survives A (rawRun A w t) (w t) ⟨0, by have := Fin.pos (r 0); omega⟩ = true := by
  have hstep : ∀ s, 0 < (rawRun A w s).size.val →
      (rawRun A w s).label ⟨0, Fin.pos (r 0)⟩ (r s) = true →
      lbl2 A (rawRun A w s) (w s) ⟨0, by have := Fin.pos (r 0); omega⟩ (r (s + 1)) = true ∧
      survives A (rawRun A w s) (w s) ⟨0, by have := Fin.pos (r 0); omega⟩ = true := by
    intro s hsz hlbl
    have hpar0 : par1 (rawRun A w s) ⟨0, by have := Fin.pos (r 0); omega⟩ = none :=
      (par1_none_iff (rawRun_inv A w s) (by dsimp only; omega)).mpr rfl
    have hlbl2 :
        lbl2 A (rawRun A w s) (w s) ⟨0, by have := Fin.pos (r 0); omega⟩ (r (s + 1)) = true := by
      rw [lbl2_eq_of_par1_none A (w s) hpar0]
      simp only [lbl1, hsz, ↓reduceDIte]
      exact (postSet_eq_true_iff A _ _ _).mpr ⟨r s, hlbl, hrtr s⟩
    exact ⟨hlbl2, by
      simp only [survives, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        hasElem_eq_true_iff]
      exact ⟨⟨by omega, r (s + 1), hlbl2⟩, hasGreenAnc_eq_of_par1_none A (w s) hpar0⟩⟩
  induction t with
  | zero =>
    have hhas := (hasElem_eq_true_iff (fun q => decide (q ∈ A.start))).mpr ⟨r 0, decide_eq_true hr0⟩
    have h0 : 0 < (rawRun A w 0).size.val ∧
        (rawRun A w 0).label ⟨0, Fin.pos (r 0)⟩ (r 0) = true := by
      simp [rawRun, initRaw, hhas, hr0]
    exact ⟨h0.1, h0.2, (hstep 0 h0.1 h0.2).2⟩
  | succ t ih =>
    obtain ⟨hlbl2, hsurv0⟩ := hstep t ih.1 ih.2.1
    have hstab := stable_step_node A (rawRun_inv A w t) (w t) (f := ⟨0, Fin.pos (r 0)⟩) ih.1
      fun i hi => by
        have hi0 : i.val = 0 := by change i.val ≤ 0 at hi; omega
        simpa only [liftIdx, hi0] using hsurv0
    have hlbl1 : (rawRun A w (t + 1)).label ⟨0, Fin.pos (r 0)⟩ (r (t + 1)) = true := by
      change (stepRaw A _ _).1.label _ _ = true
      rw [hstab.2.1]
      exact hlbl2
    exact ⟨hstab.1, hlbl1, (hstep (t + 1) hstab.1 hlbl1).2⟩

private theorem isGreen_exists_child {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} {a : Symbol} {j : Fin (2 * n)} {q' : Fin n}
    (hgr : isGreen A s a j = true) (hq' : lbl2 A s a j q' = true) :
    ∃ c : Fin (2 * n), par1 s c = some j ∧ lbl2 A s a c q' = true := by
  simp only [isGreen, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    true_and, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hgr
  rcases hgr.2 q' with hfalse | ⟨c, ⟨_, hpc⟩, hcq'⟩
  · rw [hq'] at hfalse
    exact Bool.noConfusion hfalse
  · exact ⟨c, hpc, hcq'⟩

private theorem stable_step_postSet {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {f q' : Fin n} (hfk : f.val < s.size.val)
    (hsu : ∀ i : Fin s.size.val, i.val ≤ f.val → survives A s a (liftIdx i) = true)
    (hq' : (stepRaw A s a).1.label f q' = true) :
    ∃ q : Fin n, s.label f q = true ∧ A.Tr q a q' := by
  rw [(stable_step_node A hs a hfk hsu).2.1] at hq'
  have h1 := lbl2_sub_lbl1 A hs a hq'
  dsimp only [lbl1] at h1
  rw [dite_eq_left hfk] at h1
  exact (postSet_eq_true_iff A _ _ _).mp h1

/-! ### Part 5: Soundness and Completeness of Piterman Determinization -/

/-- **Soundness of Piterman determinization**: if `pitermanDetParity A` accepts `w`, then `A`
accepts `w`. -/
private theorem pitermanDetParity_sound {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {w : ωSequence Symbol}
    (hacc : w ∈ ωAcceptor.language (pitermanDetParity A)) : w ∈ ωAcceptor.language A := by
  classical
  obtain ⟨p, ⟨r, hr⟩, hinf, N₀, hbd⟩ :=
    parity_shift_one (pitermanDetParity A).prio (fun t => (pitermanDetParity A).run w t) hacc
  obtain ⟨t_w, _, ht_w⟩ := hinf N₀
  rw [detRun_prio_succ] at ht_w
  have hmp_bd := minPrioStep_bounds A (rawRun A w t_w) (w t_w)
  let f : ℕ := (2 * n + 2 - p - 2) / 2
  have hge_all : ∀ t ≥ N₀, 2 * f + 2 ≤ minPrioStep A (rawRun A w t) (w t) := fun t ht => by
    have h1 := detRun_prio_succ A w t ▸ hbd t ht
    have h2 := minPrioStep_bounds A (rawRun A w t) (w t)
    omega
  have hinfK : ∃ᶠ t in atTop, N₀ ≤ t ∧ minPrioStep A (rawRun A w t) (w t) = 2 * f + 2 :=
    Filter.frequently_atTop.mpr fun M => by
      obtain ⟨t, ht, hpt⟩ := hinf (max M N₀)
      have h1 := detRun_prio_succ A w t ▸ hpt
      have h2 := minPrioStep_bounds A (rawRun A w t) (w t)
      exact ⟨t, le_trans (le_max_left _ _) ht, le_trans (le_max_right _ _) ht, by omega⟩
  obtain ⟨T, hT_mono, hT_prop⟩ := ωSequence.frequently_iff_strictMono.mp hinfK
  obtain ⟨hf_lt0, _, _⟩ := minPrioStep_eq_even_imp A (w (T 0)) f (hT_prop 0).2
  let fFin : Fin n := ⟨f, lt_of_lt_of_le hf_lt0 (Nat.lt_succ_iff.mp (rawRun A w (T 0)).size.isLt)⟩
  have hstay_f : ∀ t ≥ T 0, fFin.val < (rawRun A w t).size.val ∧
      ∀ i : Fin (rawRun A w t).size.val, i.val ≤ fFin.val →
        survives A (rawRun A w t) (w t) (liftIdx i) = true := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨hf_lt0, minPrioStep_ge_imp A (w (T 0)) f (hge_all (T 0) (hT_prop 0).1)⟩
    | succ t ht ih =>
      exact ⟨(stable_step_node A (rawRun_inv A w t) (w t) (f := fFin) ih.1 ih.2).1,
        minPrioStep_ge_imp A (w (t + 1)) f (hge_all (t + 1) (by have := (hT_prop 0).1; omega))⟩
  have hbetween : ∀ j q', (rawRun A w (T (j + 1) + 1)).label fFin q' = true →
      ∃ q, (rawRun A w (T j + 1)).label fFin q = true ∧
        HasAccSeg A w (T j + 1) (T (j + 1) + 1) q q' := by
    intro j
    set t₁ := T j
    set t₂ := T (j + 1)
    have ht₁ : T 0 ≤ t₁ := hT_mono.monotone (Nat.zero_le j)
    have hlt : t₁ < t₂ := hT_mono (Nat.lt_succ_self j)
    have hgr₁ := (minPrioStep_eq_even_imp A (w t₁) f (hT_prop j).2).2.2
    have hgr₂ := (minPrioStep_eq_even_imp A (w t₂) f (hT_prop (j + 1)).2).2.2
    let GoodF (t : ℕ) (q' : Fin n) : Prop :=
      ∃ q, (rawRun A w (t₁ + 1)).label fFin q = true ∧ HasRunSeg A w (t₁ + 1) t q q'
    let GoodC (t : ℕ) (q' : Fin n) : Prop :=
      ∃ q, (rawRun A w (t₁ + 1)).label fFin q = true ∧ HasAccSeg A w (t₁ + 1) t q q'
    have hstep_acc : ∀ {t : ℕ} (ht : t₁ + 1 ≤ t),
        (∀ q', (rawRun A w t).label fFin q' = true → GoodF t q') →
        (∀ c : Fin n, (rawRun A w t).parent c = some fFin →
          ∀ q', (rawRun A w t).label c q' = true → GoodC t q') →
        ∀ {c : Fin (2 * n)} {q' : Fin n},
          par1 (rawRun A w t) c = some (liftFin fFin) → lbl2 A (rawRun A w t) (w t) c q' = true →
          GoodC (t + 1) q' := by
      intro t ht ih1 ih2 c q' hpc hcq'
      rcases lbl1_of_par1_some A (w t) hpc (lbl2_sub_lbl1 A (rawRun_inv A w t) (w t) hcq') with
        ⟨c₀, hc₀p, q₁, hq₁, htr⟩ | ⟨q₁, hq₁, htr, hq'acc⟩
      · obtain ⟨q, hq, hacc_seg⟩ := ih2 c₀ hc₀p q₁ hq₁
        exact ⟨q, hq, hasAccSeg_step hacc_seg htr⟩
      · obtain ⟨q, hq, hseg⟩ := ih1 q₁ hq₁
        exact ⟨q, hq, hasAccSeg_of_run_step ht hseg htr hq'acc⟩
    have hwalk : ∀ t ≥ t₁ + 1,
        (∀ q', (rawRun A w t).label fFin q' = true → GoodF t q') ∧
        (∀ c : Fin n, (rawRun A w t).parent c = some fFin →
          ∀ q', (rawRun A w t).label c q' = true → GoodC t q') := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        exact ⟨fun q' hq' => ⟨q', hq', hasRunSeg_refl A w (t₁ + 1) q'⟩,
          fun c hc => absurd hc
            (no_child_of_isGreen A (rawRun_inv A w t₁) (w t₁) (hstay_f t₁ ht₁).1
              (hstay_f t₁ ht₁).2 hgr₁ c)⟩
      | succ t ht ih =>
        obtain ⟨hflt_t, hsu_t⟩ := hstay_f t (by omega)
        refine ⟨fun q' hq' => ?_, fun c hpc q' hq' => ?_⟩
        · obtain ⟨q₁, hq₁, htr⟩ := stable_step_postSet A (rawRun_inv A w t) (w t) hflt_t hsu_t hq'
          obtain ⟨q, hq, hseg⟩ := ih.1 q₁ hq₁
          exact ⟨q, hq, hasRunSeg_step ht hseg htr⟩
        · obtain ⟨hc_lt, _, hpar⟩ :=
            (stepRaw_parent_eq_some_iff A (rawRun_inv A w t) (w t) c fFin).mp hpc
          rw [((stable_step_node A (rawRun_inv A w t) (w t) hflt_t hsu_t).2.2 fFin le_rfl).2]
            at hpar
          change (stepRaw A (rawRun A w t) (w t)).1.label c q' = true at hq'
          simp only [stepRaw, hc_lt, ↓reduceDIte] at hq'
          exact hstep_acc ht ih.1 ih.2 hpar hq'
    intro q' hq'
    have hst2 := hstay_f t₂ (by omega)
    rw [rawRun, (stable_step_node A (rawRun_inv A w t₂) (w t₂) hst2.1 hst2.2).2.1] at hq'
    obtain ⟨c, hpc, hcq'⟩ := isGreen_exists_child A hgr₂ hq'
    exact hstep_acc (by omega) (hwalk t₂ (by omega)).1 (hwalk t₂ (by omega)).2 hpc hcq'
  let m : ℕ → ℕ := fun j => T j + 1
  obtain ⟨seq, hseq_mem, hseq_acc⟩ := exists_inf_chain
    (L := fun j => {q | (rawRun A w (m j)).label fFin q = true})
    (E := fun j q q' => HasAccSeg A w (m j) (m (j + 1)) q q')
    (fun j => (rawRun_inv A w (m j)).nonempty fFin
      (hstay_f (m j) (by dsimp only [m]; have := hT_mono.monotone (Nat.zero_le j); omega)).1)
    hbetween
  obtain ⟨q₀, hq₀, hinit⟩ := rawRun_label_reachable A w (m 0) fFin (seq 0) (hseq_mem 0)
  exact run_of_inf_accSegs hq₀ hinit hseq_acc

/-- **Completeness of Piterman determinization**: if `A` accepts `w`, then `pitermanDetParity A`
accepts `w`. -/
private theorem pitermanDetParity_complete {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {w : ωSequence Symbol} (hacc : w ∈ ωAcceptor.language A) :
    w ∈ ωAcceptor.language (pitermanDetParity A) := by
  classical
  rcases hacc with ⟨r, ⟨hr0, hrtr⟩, hrinf⟩
  suffices hdown : ∀ (rem : ℕ) (v : Fin n), n - v.val = rem → ∀ T_v : ℕ,
      (∀ t ≥ T_v, v.val < (rawRun A w t).size.val ∧ (rawRun A w t).label v (r t) = true ∧
        ∀ i : Fin (rawRun A w t).size.val, i.val ≤ v.val →
          survives A (rawRun A w t) (w t) (liftIdx i) = true) →
      w ∈ ωAcceptor.language (pitermanDetParity A) by
    exact hdown n ⟨0, Fin.pos (r 0)⟩ (Nat.sub_zero _) 0 fun t _ =>
      let h := root_tracks_run A hr0 hrtr t
      ⟨h.1, h.2.1, fun i hi => by
        have hi0 : i.val = 0 := by change i.val ≤ 0 at hi; omega
        simpa only [liftIdx, hi0] using h.2.2⟩
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro v hrem T_v hstab_v
    by_cases hgr_inf : ∀ M, ∃ t ≥ max M T_v, ∃ i : Fin (rawRun A w t).size.val,
        i.val ≤ v.val ∧ isGreen A (rawRun A w t) (w t) (liftIdx i) = true
    · by_contra hnot_acc
      have hmem_compl : w ∈ ωAcceptor.language (pitermanDetParity A).compl := by
        rw [DA.Parity.compl_language_eq, ωLanguage.mem_compl]
        exact hnot_acc
      obtain ⟨p1, hp1_even, hinf1, N1, hbd1⟩ :=
        parity_shift_one (fun q => (pitermanDetParity A).prio q + 1)
          (fun t => (pitermanDetParity A).run w t) hmem_compl
      obtain ⟨t_a, hta, hpt_a⟩ := hinf1 (max N1 T_v)
      rw [detRun_prio_succ] at hpt_a
      have hbd_a := minPrioStep_bounds A (rawRun A w t_a) (w t_a)
      have hgt_a := minPrioStep_odd_gt A (hstab_v t_a (le_trans (le_max_right _ _) hta)).2.2
        (by rcases hp1_even with ⟨m, hm⟩; exact ⟨n + 1 - m, by omega⟩)
      obtain ⟨t_b, htb, idx_i, hiv, hgr⟩ := hgr_inf (max N1 T_v)
      have hmp_b := minPrioStep_le_of_green A
        (hstab_v t_b (le_trans (le_max_right _ _) htb)).2.2 hiv hgr
      have hle_b := hbd1 t_b (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) htb))
      rw [detRun_prio_succ] at hle_b
      have hbd_b := minPrioStep_bounds A (rawRun A w t_b) (w t_b)
      omega
    · push Not at hgr_inf
      obtain ⟨M₀, hno_gr⟩ := hgr_inf
      let T' := max M₀ T_v
      have hno_gr_v : ∀ t ≥ T', isGreen A (rawRun A w t) (w t) (liftFin v) = false := fun t ht =>
        Bool.eq_false_iff.mpr fun h =>
          hno_gr t ht ⟨v.val, (hstab_v t (le_trans (le_max_right _ _) ht)).1⟩ le_rfl h
      have hv_lbl2 : ∀ t ≥ T_v, lbl2 A (rawRun A w t) (w t) (liftFin v) (r (t + 1)) = true :=
        fun t ht => by
          have h := (hstab_v (t + 1) (by omega)).2.1
          have hst :=
            stable_step_node A (rawRun_inv A w t) (w t) (hstab_v t ht).1 (hstab_v t ht).2.2
          change (stepRaw A _ _).1.label v (r (t + 1)) = true at h
          rwa [hst.2.1] at h
      obtain ⟨t₁_plus, ht₁_ge, ht₁_acc⟩ := Filter.frequently_atTop.mp hrinf (T' + 1)
      let t₁ := t₁_plus - 1
      have hacc1 : r (t₁ + 1) ∈ A.accept := (show t₁ + 1 = t₁_plus by omega) ▸ ht₁_acc
      let ChildAt (d : ℕ) := {c : Fin n //
        c.val < (rawRun A w (t₁ + 1 + d)).size.val ∧
        (rawRun A w (t₁ + 1 + d)).parent c = some v ∧
        (rawRun A w (t₁ + 1 + d)).label c (r (t₁ + 1 + d)) = true}
      have hspawn : Nonempty (ChildAt 0) := by
        obtain ⟨hvk, hrv, hsu_v⟩ := hstab_v t₁ (by omega)
        obtain ⟨c₁, _, hlt, hpar, hlbl, _⟩ := step_child_of_par1 A (rawRun_inv A w t₁) (w t₁)
          hvk hsu_v (hno_gr_v t₁ (by omega)) (hv_lbl2 t₁ (by omega)) (par1_spawn hvk)
          ((lbl1_spawn_iff A (w t₁) hvk).mpr ⟨⟨r t₁, hrv, hrtr t₁⟩, hacc1⟩)
        exact ⟨⟨c₁, hlt, hpar, hlbl⟩⟩
      have hadvance : ∀ d (x : ChildAt d), ∃ y : ChildAt (d + 1), y.val.val ≤ x.val.val ∧
          (y.val.val = x.val.val → ∀ i : Fin (rawRun A w (t₁ + 1 + d)).size.val,
            i.val ≤ x.val.val →
              survives A (rawRun A w (t₁ + 1 + d)) (w (t₁ + 1 + d)) (liftIdx i) = true) := by
        intro d ⟨c, hclt, hpc, hclbl⟩
        set t := t₁ + 1 + d
        have ht_Tv : T_v ≤ t := by omega
        obtain ⟨c', hle, hlt', hpar', hlbl', hsurv'⟩ :=
          step_child_of_par1 A (rawRun_inv A w t) (w t) (j0 := liftFin c)
            (hstab_v t ht_Tv).1 (hstab_v t ht_Tv).2.2 (hno_gr_v t (by omega)) (hv_lbl2 t ht_Tv)
            (by simp only [par1, hclt, ↓reduceDIte, hpc, Option.map_some])
            (by simp only [lbl1, hclt, ↓reduceDIte]
                exact (postSet_eq_true_iff A _ _ _).mpr ⟨r t, hclbl, hrtr t⟩)
        exact ⟨⟨c', hlt', hpar', hlbl'⟩, hle, fun heq i hic => hsurv' heq i (heq.symm ▸ hic)⟩
      let cSeq : (d : ℕ) → ChildAt d :=
        Nat.rec (Classical.choice hspawn) fun d prev => Classical.choose (hadvance d prev)
      obtain ⟨d₀, hd₀⟩ := WellFoundedLT.antitone_chain_condition
        (antitone_nat_of_succ_le (f := fun d => (cSeq d).val.val)
          fun d => (Classical.choose_spec (hadvance d (cSeq d))).1)
      let v' : Fin n := (cSeq d₀).val
      have hv_lt_v' := (rawRun_inv A w (t₁ + 1 + d₀)).parent_lt v' v (cSeq d₀).property.2.1
      refine ih (n - v'.val) (by have := v'.isLt; omega) v' rfl (t₁ + 1 + d₀) fun t ht => ?_
      let d := t - (t₁ + 1)
      have hcd_eq : (cSeq d).val = v' := Fin.ext (hd₀ d (by omega)).symm
      have hcd1_eq : (cSeq (d + 1)).val.val = (cSeq d).val.val := by
        rw [← hd₀ (d + 1) (by omega), ← hd₀ d (by omega)]
      rw [show t = t₁ + 1 + d by omega]
      exact ⟨hcd_eq ▸ (cSeq d).property.1, hcd_eq ▸ (cSeq d).property.2.2, fun i hi =>
        (Classical.choose_spec (hadvance d (cSeq d))).2 hcd1_eq i (hcd_eq.symm ▸ hi)⟩

/-- **Correctness of Piterman determinization** ([Piterman2006], [Safra1988]): `pitermanDetParity A`
accepts the exact ω-language of `A : NA.Buchi (Fin n) Symbol`, for every alphabet
`Symbol : Type u`. -/
theorem pitermanDetParity_language_eq {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] :
    ωAcceptor.language (pitermanDetParity A) = ωAcceptor.language A :=
  ωLanguage.mem_ext fun _ => ⟨pitermanDetParity_sound A, pitermanDetParity_complete A⟩

end Cslib.Automata.Omega
