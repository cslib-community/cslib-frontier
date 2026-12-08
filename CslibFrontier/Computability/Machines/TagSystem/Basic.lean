/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Post Tag Systems and Paired-Token 2-Tag Round Homomorphisms

This module formalizes nondeterministic and deterministic Post `p`-tag systems [Post1943] over an
arbitrary alphabet `Γ`, together with single-step transitions, exact-step and unbounded
reachability, bounded and unbounded halting, determinism uniqueness, deterministic construction
from partial maps, functoriality under alphabet homomorphisms, and a general paired-token round
homomorphism for analyzing parity-sensitive 2-tag sweeps in the style of Cocke and Minsky
[CockeMinsky1964] (see also [Minsky1967]).

## Main definitions

* `Cslib.Machines.TagSystem`: a (possibly nondeterministic) Post `p`-tag system over alphabet `Γ`,
  assigning each symbol `a : Γ` a finite list `rules a : List (List Γ)` of allowed appendants, and
  performing steps by inspecting the leading symbol, deleting the first `p` symbols, and appending
  a chosen appendant to the right.
* `Cslib.Machines.TagSystem.IsDeterministic`, `Cslib.Machines.TagSystem.Step`,
  `Cslib.Machines.TagSystem.IsHalting`, `Cslib.Machines.TagSystem.ReachesIn`,
  `Cslib.Machines.TagSystem.Reaches`, `Cslib.Machines.TagSystem.HaltsIn`,
  `Cslib.Machines.TagSystem.HaltsWithin`, `Cslib.Machines.TagSystem.Halts`,
  `Cslib.Machines.TagSystem.ofDet`: operational semantics and deterministic constructor.
* `Cslib.Machines.TagSystem2`: Post 2-tag systems (`TagSystem 2`).
* `Cslib.Machines.TagSystem2.PairedToken`, `Cslib.Machines.TagSystem2.PairedSym`,
  `Cslib.Machines.TagSystem2.encodeTokens`, `Cslib.Machines.TagSystem2.compilePaired`,
  `Cslib.Machines.TagSystem2.PairedRoundResult`, `Cslib.Machines.TagSystem2.pairedRound`,
  `Cslib.Machines.TagSystem2.tailIf`, `Cslib.Machines.TagSystem2.PairedSafe`: paired-token encoding
  with single-symbol parity shifters and exact round-sweep execution for 2-tag systems.

## Main results

* `Cslib.Machines.TagSystem.step_iff`: explicit characterization of single steps via `List.drop p`.
* `Cslib.Machines.TagSystem.isHalting_iff`: for `p ≥ 1`, halting holds iff the word has length
  `< p` or its leading symbol has empty rule list.
* `Cslib.Machines.TagSystem.Step.det`, `Cslib.Machines.TagSystem.ReachesIn.det`,
  `Cslib.Machines.TagSystem.ReachesIn.det_of_isHalting`: uniqueness of single-step, fixed-length,
  and halting computations for deterministic `p`-tag systems.
* `Cslib.Machines.TagSystem.step_map`, `Cslib.Machines.TagSystem.reachesIn_map`: functoriality of
  single-step and `k`-step reachability under rule-preserving alphabet maps.
* `Cslib.Machines.TagSystem2.step_ofDet_iff`: characterization of single steps of deterministic
  2-tag systems.
* `Cslib.Machines.TagSystem2.pairedRound_append`: monoidal composition of paired-token rounds across
  word concatenation.
* `Cslib.Machines.TagSystem2.pairedRound_reachesIn_aux`,
  `Cslib.Machines.TagSystem2.pairedRound_reachesIn`: exact lockstep 2-tag simulation of paired-token
  sweeps with reading-frame parity and exact step counts.
* `Cslib.Machines.TagSystem2.reachesIn_rotate_idle`: cyclic rotation of idle paired-token prefixes.

## References

* [E. L. Post, *Formal Reductions of the General Combinatorial Decision Problem*][Post1943]
* [J. Cocke and M. Minsky, *Universality of Tag Systems with P = 2*][CockeMinsky1964]
* [M. L. Minsky, *Computation: Finite and Infinite Machines*][Minsky1967]
-/

public section

namespace Cslib.Machines

/-! ### Nondeterministic and deterministic Post `p`-tag systems -/

/-- A (possibly nondeterministic) Post `p`-tag system over alphabet `Γ` with deletion number
`p : ℕ` [Post1943]. Each symbol `a : Γ` maps to a finite list of allowed appendants
`rules a : List (List Γ)`; symbols with `rules a = []` are halting. -/
structure TagSystem (p : ℕ) (Γ : Type*) where
  /-- Production rules mapping each symbol to its finite list of allowed appendants. -/
  rules : Γ → List (List Γ)

namespace TagSystem

variable {p : ℕ} {Γ : Type*}

/-- A `p`-tag system is deterministic if every symbol has at most one production rule. -/
@[expose] def IsDeterministic (T : TagSystem p Γ) : Prop :=
  ∀ a : Γ, (T.rules a).length ≤ 1

/-- Single-step transition of a `p`-tag system: from a word of length at least `p` with leading
symbol `a` (requiring `p ≥ 1`), delete the first `p` symbols `a :: del` (where
`del.length + 1 = p`) and append an allowed word `w ∈ T.rules a` to the right end of `rest`. -/
inductive Step (T : TagSystem p Γ) : List Γ → List Γ → Prop where
  | mk {a : Γ} {del rest w : List Γ} (hdel : del.length + 1 = p) (hw : w ∈ T.rules a) :
      Step T (a :: (del ++ rest)) (rest ++ w)

/-- Explicit characterization of single steps via `List.drop p`. -/
theorem step_iff (T : TagSystem p Γ) (u v : List Γ) :
    T.Step u v ↔ 1 ≤ p ∧ ∃ a tail w, u = a :: tail ∧ p ≤ u.length ∧
      w ∈ T.rules a ∧ v = u.drop p ++ w := by
  constructor
  · rintro ⟨hdel, hw⟩
    refine ⟨by omega, _, _, _, rfl, ?_, hw, ?_⟩
    · simp only [List.length_cons, List.length_append]
      omega
    · rw [← hdel, List.drop_succ_cons, List.drop_left]
  · rintro ⟨hp, a, tail, w, rfl, hlen, hw, rfl⟩
    cases p with
    | zero => omega
    | succ q =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      have hdel : (tail.take q).length + 1 = q + 1 := by
        rw [List.length_take_of_le hlen]
      have hsplit : tail = tail.take q ++ tail.drop q := (List.take_append_drop q tail).symm
      simpa only [List.drop_succ_cons, ← hsplit] using
        Step.mk (a := a) (del := tail.take q) (rest := tail.drop q) hdel hw

/-- A word is halting for `T` if no single step is available from it. -/
@[expose] def IsHalting (T : TagSystem p Γ) (word : List Γ) : Prop :=
  ∀ word', ¬ T.Step word word'

/-- For `p ≥ 1`, a word is halting iff its length is strictly less than `p` or its leading symbol
has empty production-rule list. -/
theorem isHalting_iff (T : TagSystem (p + 1) Γ) (word : List Γ) :
    T.IsHalting word ↔ word.length < p + 1 ∨ ∃ a tail, word = a :: tail ∧ T.rules a = [] := by
  constructor
  · intro h
    by_cases hlt : word.length < p + 1
    · exact Or.inl hlt
    · refine Or.inr ?_
      cases word with
      | nil => simp at hlt
      | cons a tail =>
        refine ⟨a, tail, rfl, ?_⟩
        by_contra hne
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
        have hlen : p ≤ tail.length := by
          simp only [List.length_cons] at hlt
          omega
        have hstep : T.Step (a :: (tail.take p ++ tail.drop p)) (tail.drop p ++ w) :=
          .mk (by rw [List.length_take_of_le hlen]) hw
        rw [List.take_append_drop] at hstep
        exact h _ hstep
  · rintro (hlt | ⟨a, tail, rfl, hrules⟩) _ hstep
    · rcases hstep with ⟨hdel, _⟩
      simp only [List.length_cons, List.length_append] at hlt
      omega
    · rcases hstep with ⟨_, hw⟩
      rw [hrules] at hw
      exact List.not_mem_nil hw

/-- Exact `k`-step reachability relation for a `p`-tag system. -/
inductive ReachesIn (T : TagSystem p Γ) : ℕ → List Γ → List Γ → Prop where
  | zero (word : List Γ) : ReachesIn T 0 word word
  | succ {k : ℕ} {u v w : List Γ} (h1 : T.Step u v) (h2 : ReachesIn T k v w) :
      ReachesIn T (k + 1) u w

/-- Multi-step reachability in some finite number of steps. -/
@[expose] def Reaches (T : TagSystem p Γ) (u v : List Γ) : Prop :=
  ∃ k, T.ReachesIn k u v

/-- `T` halts from `u` in exactly `k` steps. -/
@[expose] def HaltsIn (T : TagSystem p Γ) (k : ℕ) (u : List Γ) : Prop :=
  ∃ v, T.ReachesIn k u v ∧ T.IsHalting v

/-- `T` halts from `u` within at most `B` steps. -/
@[expose] def HaltsWithin (T : TagSystem p Γ) (B : ℕ) (u : List Γ) : Prop :=
  ∃ k ≤ B, T.HaltsIn k u

/-- `T` halts from `u` in some finite number of steps. -/
@[expose] def Halts (T : TagSystem p Γ) (u : List Γ) : Prop :=
  ∃ k, T.HaltsIn k u

theorem ReachesIn.single {T : TagSystem p Γ} {u v : List Γ} (h : T.Step u v) :
    T.ReachesIn 1 u v :=
  .succ h (.zero v)

theorem ReachesIn.trans {T : TagSystem p Γ} {k₁ k₂ : ℕ} {u v w : List Γ}
    (h1 : T.ReachesIn k₁ u v) (h2 : T.ReachesIn k₂ v w) :
    T.ReachesIn (k₁ + k₂) u w := by
  induction h1 with
  | zero _ => simpa only [Nat.zero_add] using h2
  | succ hs _ ih =>
    rw [Nat.succ_add]
    exact .succ hs (ih h2)

theorem Reaches.trans {T : TagSystem p Γ} {u v w : List Γ}
    (h1 : T.Reaches u v) (h2 : T.Reaches v w) : T.Reaches u w :=
  match h1, h2 with
  | ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩ => ⟨k₁ + k₂, hk₁.trans hk₂⟩

/-- Single-step transitions of a deterministic `p`-tag system are unique. -/
theorem Step.det {T : TagSystem p Γ} (hdet : T.IsDeterministic) {u v₁ v₂ : List Γ}
    (h1 : T.Step u v₁) (h2 : T.Step u v₂) : v₁ = v₂ := by
  cases h1 with
  | @mk a del₁ rest₁ w₁ hdel₁ hw₁ =>
    generalize hu : a :: (del₁ ++ rest₁) = u at h2
    cases h2 with
    | @mk a' del₂ rest₂ w₂ hdel₂ hw₂ =>
      obtain ⟨rfl, htail⟩ := List.cons.inj hu
      have hlen : del₁.length = del₂.length := Nat.succ.inj (hdel₁.trans hdel₂.symm)
      have hrest : rest₁ = rest₂ := (List.append_inj htail.symm hlen.symm).2.symm
      have hw : w₁ = w₂ := by
        have hlen1 := hdet a
        match hr : T.rules a with
        | [] =>
          rw [hr] at hw₁
          exact (List.not_mem_nil hw₁).elim
        | [x] =>
          rw [hr, List.mem_singleton] at hw₁ hw₂
          exact hw₁.trans hw₂.symm
        | _ :: _ :: _ =>
          simp only [hr, List.length_cons] at hlen1
          exact absurd (Nat.le_of_succ_le_succ hlen1) (Nat.not_succ_le_zero _)
      rw [hrest, hw]

/-- Exact `k`-step outcomes of a deterministic `p`-tag system are unique. -/
theorem ReachesIn.det {T : TagSystem p Γ} (hdet : T.IsDeterministic) {k : ℕ} {u v₁ v₂ : List Γ}
    (h1 : T.ReachesIn k u v₁) (h2 : T.ReachesIn k u v₂) : v₁ = v₂ := by
  induction h1 generalizing v₂ with
  | zero _ =>
    cases h2
    rfl
  | succ hs₁ _ ih =>
    cases h2 with
    | succ hs₂ hr₂ => exact ih (hs₁.det hdet hs₂ ▸ hr₂)

/-- Halting time and terminal word of a deterministic `p`-tag system are unique. -/
theorem ReachesIn.det_of_isHalting {T : TagSystem p Γ} (hdet : T.IsDeterministic)
    {k₁ k₂ : ℕ} {u v₁ v₂ : List Γ}
    (h1 : T.ReachesIn k₁ u v₁) (hh1 : T.IsHalting v₁)
    (h2 : T.ReachesIn k₂ u v₂) (hh2 : T.IsHalting v₂) :
    k₁ = k₂ ∧ v₁ = v₂ := by
  induction h1 generalizing k₂ v₂ with
  | zero _ =>
    cases h2 with
    | zero _ => exact ⟨rfl, rfl⟩
    | succ hs₂ _ => exact (hh1 _ hs₂).elim
  | succ hs₁ _ ih =>
    cases h2 with
    | zero _ => exact (hh2 _ hs₁).elim
    | succ hs₂ hr₂ =>
      obtain ⟨hk, hv⟩ := ih hh1 (hs₁.det hdet hs₂ ▸ hr₂) hh2
      exact ⟨congrArg (· + 1) hk, hv⟩

/-- Deterministic `p`-tag system specified by a partial rule map `detRule : Γ → Option (List Γ)`. -/
@[expose] def ofDet (detRule : Γ → Option (List Γ)) : TagSystem p Γ where
  rules a := (detRule a).toList

theorem ofDet_isDeterministic (detRule : Γ → Option (List Γ)) :
    (ofDet (p := p) detRule).IsDeterministic := fun a => by
  cases detRule a <;> simp [ofDet]

/-- Functoriality of single steps under a rule-preserving alphabet map `ι`. -/
theorem step_map {Γ₁ Γ₂ : Type*} {T₁ : TagSystem p Γ₁} {T₂ : TagSystem p Γ₂}
    (ι : Γ₁ → Γ₂) (hsim : ∀ a w, w ∈ T₁.rules a → w.map ι ∈ T₂.rules (ι a))
    {u v : List Γ₁} (h : T₁.Step u v) : T₂.Step (u.map ι) (v.map ι) := by
  rcases h with ⟨hdel, hw⟩
  simpa only [List.map_cons, List.map_append] using
    Step.mk (by simp [hdel]) (hsim _ _ hw)

/-- Functoriality of `k`-step reachability under a rule-preserving alphabet map `ι`. -/
theorem reachesIn_map {Γ₁ Γ₂ : Type*} {T₁ : TagSystem p Γ₁} {T₂ : TagSystem p Γ₂}
    (ι : Γ₁ → Γ₂) (hsim : ∀ a w, w ∈ T₁.rules a → w.map ι ∈ T₂.rules (ι a))
    {k : ℕ} {u v : List Γ₁} (h : T₁.ReachesIn k u v) :
    T₂.ReachesIn k (u.map ι) (v.map ι) := by
  induction h with
  | zero _ => exact .zero _
  | succ hs _ ih => exact .succ (step_map ι hsim hs) ih

end TagSystem

/-! ### Post 2-tag systems and paired-token round homomorphisms -/

/-- A Post 2-tag system over alphabet `Γ` (`TagSystem 2 Γ`) [Post1943], [CockeMinsky1964]. -/
abbrev TagSystem2 (Γ : Type*) := TagSystem 2 Γ

namespace TagSystem2

variable {Γ : Type*}

/-- Construct a single 2-tag transition: delete `a` and `b`, and append `w ∈ T.rules a`. -/
theorem step_cons_cons {T : TagSystem2 Γ} {a b : Γ} {rest w : List Γ} (hw : w ∈ T.rules a) :
    T.Step (a :: b :: rest) (rest ++ w) :=
  TagSystem.Step.mk (del := [b]) rfl hw

/-- Characterization of single steps of a deterministic 2-tag system `TagSystem.ofDet detRule`. -/
theorem step_ofDet_iff (detRule : Γ → Option (List Γ)) (u v : List Γ) :
    (TagSystem.ofDet (p := 2) detRule).Step u v ↔
      ∃ a b rest w, u = a :: b :: rest ∧ detRule a = some w ∧ v = rest ++ w := by
  constructor
  · rintro ⟨hdel, hw⟩
    obtain ⟨b, rfl⟩ : ∃ b, _ = [b] := List.length_eq_one_iff.mp (Nat.succ.inj hdel)
    exact ⟨_, b, _, _, rfl, Option.mem_toList.mp hw, rfl⟩
  · rintro ⟨a, b, rest, w, rfl, hr, rfl⟩
    exact step_cons_cons (Option.mem_toList.mpr hr)

/-- A paired token over base alphabet `A`: either `none` (a single-symbol parity shifter) or
`some a` (the adjacent symbol pair `(a, false), (a, true)`). -/
abbrev PairedToken (A : Type*) := Option A

/-- The 2-tag alphabet underlying paired tokens over `A`: `none` is the single-symbol parity
shifter, `some (a, false)` is the even-phase symbol, and `some (a, true)` is the odd-phase symbol.
-/
abbrev PairedSym (A : Type*) := Option (A × Bool)

/-- Encode a single paired token into 1 or 2 underlying 2-tag symbols. -/
private def encodeToken {A : Type*} : PairedToken A → List (PairedSym A)
  | none => [none]
  | some a => [some (a, false), some (a, true)]

/-- Encode a sequence of paired tokens into a 2-tag word. -/
def encodeTokens {A : Type*} (ts : List (PairedToken A)) : List (PairedSym A) :=
  ts.flatMap encodeToken

@[simp] theorem encodeTokens_nil {A : Type*} :
    encodeTokens ([] : List (PairedToken A)) = [] := by rfl

@[simp] theorem encodeTokens_cons_none {A : Type*} (ts : List (PairedToken A)) :
    encodeTokens (none :: ts) = none :: encodeTokens ts := by
  simp [encodeTokens, encodeToken]

@[simp] theorem encodeTokens_cons_some {A : Type*} (a : A) (ts : List (PairedToken A)) :
    encodeTokens (some a :: ts) = some (a, false) :: some (a, true) :: encodeTokens ts := by
  simp [encodeTokens, encodeToken]

@[simp] theorem encodeTokens_append {A : Type*} (ts₁ ts₂ : List (PairedToken A)) :
    encodeTokens (ts₁ ++ ts₂) = encodeTokens ts₁ ++ encodeTokens ts₂ := by
  simp [encodeTokens, List.flatMap_append]

@[simp] theorem encodeTokens_eq_nil_iff {A : Type*} (ts : List (PairedToken A)) :
    encodeTokens ts = [] ↔ ts = [] := by
  cases ts with
  | nil => simp
  | cons t _ => cases t <;> simp

theorem length_encodeTokens_le {A : Type*} (ts : List (PairedToken A)) :
    (encodeTokens ts).length ≤ 2 * ts.length := by
  induction ts with
  | nil => simp
  | cons t _ ih =>
    cases t <;> simp only [encodeTokens_cons_none, encodeTokens_cons_some, List.length_cons] <;>
      omega

/-- Compile deterministic phase-indexed paired-token production rules `(r0, r1)` into a 2-tag
system in which the parity shifter `none` appends `[]`, while `some (a, false)` and
`some (a, true)` append `encodeTokens <$> r0 a` and `encodeTokens <$> r1 a`. -/
@[expose] def compilePaired {A : Type*}
    (r0 r1 : A → Option (List (PairedToken A))) : TagSystem2 (PairedSym A) :=
  TagSystem.ofDet fun
    | none => some []
    | some (a, false) => (r0 a).map encodeTokens
    | some (a, true) => (r1 a).map encodeTokens

theorem compilePaired_isDeterministic {A : Type*}
    (r0 r1 : A → Option (List (PairedToken A))) :
    (compilePaired r0 r1).IsDeterministic :=
  TagSystem.ofDet_isDeterministic _

/-- Outcome of sweeping a paired-token list from a given entry reading-frame parity. -/
structure PairedRoundResult (A : Type*) where
  /-- Paired tokens appended during the sweep. -/
  emitted : List (PairedToken A)
  /-- Reading-frame parity on exiting the sweep (`true` means one leading symbol is skipped). -/
  exitParity : Bool
  /-- Exact number of 2-tag steps executed during the sweep. -/
  steps : ℕ
  deriving DecidableEq, Repr

/-- Execute one total paired-token sweep from entry reading-frame parity `p`. -/
@[expose] def pairedRound {A : Type*} (r0 r1 : A → List (PairedToken A)) :
    Bool → List (PairedToken A) → PairedRoundResult A
  | p, [] => ⟨[], p, 0⟩
  | false, none :: rest =>
      let res := pairedRound r0 r1 true rest
      ⟨res.emitted, res.exitParity, res.steps + 1⟩
  | true, none :: rest =>
      pairedRound r0 r1 false rest
  | false, some a :: rest =>
      let res := pairedRound r0 r1 false rest
      ⟨r0 a ++ res.emitted, res.exitParity, res.steps + 1⟩
  | true, some a :: rest =>
      let res := pairedRound r0 r1 true rest
      ⟨r1 a ++ res.emitted, res.exitParity, res.steps + 1⟩

/-- Drop the leading symbol when reading-frame parity `p = true`, else leave the word unchanged. -/
def tailIf {α : Type*} (p : Bool) (w : List α) : List α :=
  if p then w.tail else w

@[simp] theorem tailIf_false {α : Type*} (w : List α) : tailIf false w = w := by rfl

@[simp] theorem tailIf_true {α : Type*} (w : List α) : tailIf true w = w.tail := by rfl

theorem pairedRound_steps_le {A : Type*} (r0 r1 : A → List (PairedToken A))
    (p : Bool) (ts : List (PairedToken A)) :
    (pairedRound r0 r1 p ts).steps ≤ ts.length := by
  induction ts generalizing p with
  | nil => simp [pairedRound]
  | cons t _ ih =>
    cases t <;> cases p <;> simp only [pairedRound, List.length_cons]
    · exact Nat.add_le_add_right (ih true) 1
    · exact (ih false).trans (Nat.le_succ _)
    · exact Nat.add_le_add_right (ih false) 1
    · exact Nat.add_le_add_right (ih true) 1

/-- Paired-token sweeps compose across concatenation by threading `exitParity` and summing
`steps`. -/
theorem pairedRound_append {A : Type*} (r0 r1 : A → List (PairedToken A))
    (p : Bool) (ts₁ ts₂ : List (PairedToken A)) :
    pairedRound r0 r1 p (ts₁ ++ ts₂) =
      let res₁ := pairedRound r0 r1 p ts₁
      let res₂ := pairedRound r0 r1 res₁.exitParity ts₂
      ⟨res₁.emitted ++ res₂.emitted, res₂.exitParity, res₁.steps + res₂.steps⟩ := by
  induction ts₁ generalizing p with
  | nil => simp [pairedRound]
  | cons t rest ih =>
    cases t <;> cases p <;> simp only [List.cons_append, pairedRound]
    · rw [ih true]
      simp [Nat.add_right_comm]
    · exact ih false
    · rw [ih false]
      simp [List.append_assoc, Nat.add_right_comm]
    · rw [ih true]
      simp [List.append_assoc, Nat.add_right_comm]

/-- Non-starvation guard for a paired-token sweep `(p, ts)` with accumulator nonemptiness flag
`hasAcc`: every step that consumes a lookahead symbol from the following token sees a nonempty
remainder. -/
@[expose] def PairedSafe {A : Type*} (r0 r1 : A → List (PairedToken A)) :
    Bool → List (PairedToken A) → Bool → Prop
  | _, [], _ => True
  | false, none :: rest, hasAcc =>
      (rest ≠ [] ∨ hasAcc = true) ∧ PairedSafe r0 r1 true rest hasAcc
  | true, none :: rest, hasAcc =>
      PairedSafe r0 r1 false rest hasAcc
  | false, some a :: rest, hasAcc =>
      PairedSafe r0 r1 false rest (hasAcc || !(r0 a).isEmpty)
  | true, some a :: rest, hasAcc =>
      (rest ≠ [] ∨ hasAcc = true) ∧ PairedSafe r0 r1 true rest (hasAcc || !(r1 a).isEmpty)

theorem pairedSafe_true {A : Type*} (r0 r1 : A → List (PairedToken A))
    (p : Bool) (ts : List (PairedToken A)) :
    PairedSafe r0 r1 p ts true := by
  induction ts generalizing p with
  | nil => trivial
  | cons t _ ih =>
    cases t <;> cases p
    · exact ⟨Or.inr rfl, ih true⟩
    · exact ih false
    · simpa [PairedSafe] using ih false
    · exact ⟨Or.inr rfl, by simpa [PairedSafe] using ih true⟩

private theorem step_lookahead_tail {A : Type*} {T : TagSystem2 (PairedSym A)}
    {s : PairedSym A} {rest : List (PairedToken A)} {acc out : List (PairedSym A)}
    (hrule : out ∈ T.rules s) (hguard : rest ≠ [] ∨ (!acc.isEmpty) = true) :
    T.Step (s :: (encodeTokens rest ++ acc)) ((encodeTokens rest ++ (acc ++ out)).tail) := by
  have hne : encodeTokens rest ++ acc ≠ [] := by
    rintro h
    obtain ⟨rfl, rfl⟩ := by simpa only [List.append_eq_nil_iff, encodeTokens_eq_nil_iff] using h
    rcases hguard with hne' | hne'
    · exact hne' rfl
    · simp at hne'
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hne
  have htail : (encodeTokens rest ++ acc).tail ++ out =
      (encodeTokens rest ++ (acc ++ out)).tail := by
    rw [← List.append_assoc, List.tail_append_of_ne_nil hne]
  rw [← htail, hxs]
  exact step_cons_cons hrule

private theorem not_isEmpty_append_encodeTokens {A : Type*}
    (acc : List (PairedSym A)) (ts : List (PairedToken A)) :
    (!(acc ++ encodeTokens ts).isEmpty) = (!acc.isEmpty || !ts.isEmpty) := by
  cases acc with
  | nil =>
    cases ts with
    | nil => rfl
    | cons t _ => cases t <;> rfl
  | cons _ _ => rfl

/-- Paired-round homomorphism with accumulator: if `T` contains the paired-token rules for every
symbol occurring in `ts` and `PairedSafe` holds, then `T` simulates `pairedRound r0 r1 p ts` in
exact lockstep using `(pairedRound r0 r1 p ts).steps` 2-tag steps. -/
theorem pairedRound_reachesIn_aux {A : Type*} {T : TagSystem2 (PairedSym A)}
    {r0 r1 : A → List (PairedToken A)} (hlam : [] ∈ T.rules none)
    (ts : List (PairedToken A)) (p : Bool) (acc : List (PairedSym A))
    (hrule0 : ∀ a, some a ∈ ts → encodeTokens (r0 a) ∈ T.rules (some (a, false)))
    (hrule1 : ∀ a, some a ∈ ts → encodeTokens (r1 a) ∈ T.rules (some (a, true)))
    (hsafe : PairedSafe r0 r1 p ts (!acc.isEmpty)) :
    let res := pairedRound r0 r1 p ts
    T.ReachesIn res.steps (tailIf p (encodeTokens ts ++ acc))
      (tailIf res.exitParity (acc ++ encodeTokens res.emitted)) := by
  induction ts generalizing p acc with
  | nil => simpa [pairedRound] using TagSystem.ReachesIn.zero _
  | cons t rest ih =>
    have hr0 : ∀ x, some x ∈ rest → encodeTokens (r0 x) ∈ T.rules (some (x, false)) :=
      fun x hx => hrule0 x (List.mem_cons_of_mem _ hx)
    have hr1 : ∀ x, some x ∈ rest → encodeTokens (r1 x) ∈ T.rules (some (x, true)) :=
      fun x hx => hrule1 x (List.mem_cons_of_mem _ hx)
    cases t with
    | none =>
      cases p
      · obtain ⟨hguard, hsafe'⟩ := hsafe
        have h1 := step_lookahead_tail (out := []) hlam hguard
        simp only [List.append_nil] at h1
        simpa only [pairedRound, tailIf_false, encodeTokens_cons_none, List.cons_append,
          Nat.add_comm _ 1] using (TagSystem.ReachesIn.single h1).trans (ih true acc hr0 hr1 hsafe')
      · exact ih false acc hr0 hr1 hsafe
    | some a =>
      cases p
      · have h1 : T.Step (some (a, false) :: some (a, true) :: (encodeTokens rest ++ acc))
            (encodeTokens rest ++ (acc ++ encodeTokens (r0 a))) := by
          simpa only [List.append_assoc] using
            step_cons_cons (b := some (a, true)) (rest := encodeTokens rest ++ acc)
              (hrule0 a List.mem_cons_self)
        have hsafe' : PairedSafe r0 r1 false rest (!(acc ++ encodeTokens (r0 a)).isEmpty) := by
          rwa [not_isEmpty_append_encodeTokens]
        simpa only [pairedRound, tailIf_false, encodeTokens_cons_some, List.cons_append,
          encodeTokens_append, List.append_assoc, Nat.add_comm _ 1] using
          (TagSystem.ReachesIn.single h1).trans (ih false _ hr0 hr1 hsafe')
      · obtain ⟨hguard, hsafe₁⟩ := hsafe
        have h1 := step_lookahead_tail (hrule1 a List.mem_cons_self) hguard
        have hsafe' : PairedSafe r0 r1 true rest (!(acc ++ encodeTokens (r1 a)).isEmpty) := by
          rwa [not_isEmpty_append_encodeTokens]
        simpa only [pairedRound, tailIf_true, encodeTokens_cons_some, List.cons_append,
          List.tail_cons, encodeTokens_append, List.append_assoc, Nat.add_comm _ 1] using
          (TagSystem.ReachesIn.single h1).trans (ih true _ hr0 hr1 hsafe')

/-- Full-word paired-token round homomorphism (empty initial accumulator). -/
theorem pairedRound_reachesIn {A : Type*} {T : TagSystem2 (PairedSym A)}
    {r0 r1 : A → List (PairedToken A)} (hlam : [] ∈ T.rules none)
    (ts : List (PairedToken A)) (p : Bool)
    (hrule0 : ∀ a, some a ∈ ts → encodeTokens (r0 a) ∈ T.rules (some (a, false)))
    (hrule1 : ∀ a, some a ∈ ts → encodeTokens (r1 a) ∈ T.rules (some (a, true)))
    (hsafe : PairedSafe r0 r1 p ts false) :
    let res := pairedRound r0 r1 p ts
    T.ReachesIn res.steps (tailIf p (encodeTokens ts))
      (tailIf res.exitParity (encodeTokens res.emitted)) := by
  simpa only [List.append_nil, List.nil_append] using
    pairedRound_reachesIn_aux hlam ts p [] hrule0 hrule1 (by simpa using hsafe)

/-- Cyclic rotation of idle paired tokens: if every token in `ts₁` is a pair `some a` with the
self-reproducing even-phase rule `[some (a, false), some (a, true)]`, then
`encodeTokens (ts₁ ++ ts₂)` reaches `encodeTokens (ts₂ ++ ts₁)` in `ts₁.length` steps. -/
theorem reachesIn_rotate_idle {A : Type*} {T : TagSystem2 (PairedSym A)}
    (ts₁ ts₂ : List (PairedToken A))
    (hidle : ∀ t ∈ ts₁,
      ∃ a, t = some a ∧ [some (a, false), some (a, true)] ∈ T.rules (some (a, false))) :
    T.ReachesIn ts₁.length (encodeTokens (ts₁ ++ ts₂)) (encodeTokens (ts₂ ++ ts₁)) := by
  induction ts₁ generalizing ts₂ with
  | nil => simpa using TagSystem.ReachesIn.zero _
  | cons t rest ih =>
    obtain ⟨a, rfl, ha⟩ := hidle t List.mem_cons_self
    have h1 : T.Step (encodeTokens (some a :: rest ++ ts₂))
        (encodeTokens (rest ++ (ts₂ ++ [some a]))) := by
      simpa only [List.cons_append, encodeTokens_cons_some, encodeTokens_append,
        encodeTokens_nil, ← List.append_assoc] using step_cons_cons ha
    have hrest := ih (ts₂ ++ [some a]) fun x hx => hidle x (List.mem_cons_of_mem _ hx)
    simpa only [List.length_cons, Nat.add_comm _ 1, List.append_assoc, List.singleton_append] using
      (TagSystem.ReachesIn.single h1).trans hrest

end TagSystem2

end Cslib.Machines
