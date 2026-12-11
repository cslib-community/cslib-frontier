/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Linarith

/-!
# Additive random-access `KT` complexity on `Turing.MultiTapeMachine`

Defines Allender–Buhrman–Koucký–van Melkebeek–Ronneburger (2006) additive random-access
time-bounded Kolmogorov complexity `KT_U` (`ktComplexity`), its arbitrary side-oracle extension
(`ktComplexityWithSideOracle`), raw-oracle linear-time single-work-tape universality
(`IsRawLinearUniversal`), and the decision problem `MKTP.language` directly on the repository's
canonical `Turing.MultiTapeMachine` over the binary alphabet `Bool` — with **no** new Turing
machine type.

## Conventions

* Single-oracle machines have type `Turing.MultiTapeMachine k Bool State Unit Id`: deterministic,
  binary alphabet, with one erasing append-only oracle channel `Unit` (`Config.step` appends at
  most one bit per step; `Config.receive` clears `queryBuffer` and resets `answerPos := 0`).
* Side-oracle machines have type `Turing.MultiTapeMachine k Bool State Bool Id`: channel `false`
  queries the description `d`, and channel `true` queries an arbitrary external oracle
  `O : List Bool → List Bool` without touching or clearing channel `false`.
* Inputs are encoded in canonical little-endian binary via `Turing.MultiTapeTM.encNat`
  (`Nat.bits`). Query buffers are decoded in little-endian binary via the canonical
  `Turing.MultiTapeTM.ofBits` (`descOracle d q` returns `[d[p]]` for `p = ofBits q < d.length`,
  and `[]` representing `⊥` out of range).
* Target outputs for `x : List Bool` are `(x[i]?).toList` for every `0 ≤ i ≤ x.length` (`[x[i]]`
  on `i < x.length`, and `[]` representing `⊥` at `i = x.length`).
* `MKTP.enc` pairs `word : List Bool` (`encBits`) with `threshold : ℕ` encoded in little-endian
  **binary** (`encNat`); since `language U` caps `threshold ≤ word.length`, this is
  polynomial-time equivalent to unary threshold encoding.

## Scope notes

* **Raw unshifted oracle convention (incomparable with standard ABKMR shifted universality):**
  `IsRawLinearUniversal` requires `U` on `descOracle (eM ++ w)` to simulate `M` on the **same raw
  unshifted** oracle `descOracle (eM ++ w)`, rather than the standard ABKMR shifted convention
  where `U` on `eM ++ w` simulates `M` on `descOracle w`. Because subtracting `|eM|` online from
  a streamed little-endian query on a single work tape cannot be performed in finite state, a
  standard shifted 1-work-tape universal machine does not automatically satisfy
  `IsRawLinearUniversal`; the two universality predicates are therefore **incomparable** as
  hardness premises.
* **Omitted `Finite State` constraint on `U`:** Unlike `Turing.MultiTapeTM.ComputableInO` and
  `NP` membership predicates, `IsRawLinearUniversal` imposes no `Finite State` hypothesis on `U`
  itself. When used as a hardness premise this leaves `State` unrestricted, while upper bounds
  (such as `MKTP ∈ NP`) and concrete universal-machine witnesses must supply `Finite State` (or
  `Fintype State`) separately.
* **1-work-tape strictly linear overhead:** `IsRawLinearUniversal` quantifies over deterministic
  binary `1`-work-tape oracle machines `Turing.MultiTapeMachine 1 Bool QM Unit Id` with strictly
  linear overhead `CM * T + CM` (excluding coarse `O(T log T)` simulators and multi-tape
  `k ≥ 2` overhead).

## References

* [E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek, and D. Ronneburger, *Power from random
  strings*][AllenderBuhrmanKouckyVanMelkebeekRonneburger2006]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace Cslib.Kolmogorov.MKTP

open Turing Turing.MultiTapeTM

/-! ### Little-endian query-decoding lemmas for `Turing.MultiTapeTM.ofBits` -/

/-- Every bit list `l` decodes strictly below `2 ^ l.length`. -/
theorem ofBits_lt_two_pow (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons b bs ih =>
    rw [ofBits, List.foldr_cons, ← ofBits, Nat.bit_val, List.length_cons, pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- `Turing.MultiTapeTM.ofBits` splits across list concatenation. -/
theorem ofBits_append (l₁ l₂ : List Bool) :
    ofBits (l₁ ++ l₂) = ofBits l₁ + 2 ^ l₁.length * ofBits l₂ := by
  induction l₁ with
  | nil => simp [ofBits]
  | cons b bs ih =>
    simp only [List.cons_append, ofBits, List.foldr_cons, Nat.bit_val, List.length_cons,
      pow_succ] at ih ⊢
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> linarith

/-- `Turing.MultiTapeTM.ofBits` is a left inverse to `Nat.bits` (`encNat`). -/
theorem ofBits_bits (n : ℕ) : ofBits n.bits = n :=
  Nat.foldr_bit_bits n

/-- Bit `j` of `ofBits l` matches `l.getD j false`. -/
theorem testBit_ofBits (l : List Bool) (j : ℕ) :
    (ofBits l).testBit j = l.getD j false := by
  induction l generalizing j with
  | nil => simp [ofBits]
  | cons b bs ih =>
    rw [ofBits, List.foldr_cons, ← ofBits, Nat.bit_val]
    cases j with
    | zero =>
      cases b <;> simp [Nat.testBit_zero]
    | succ j =>
      cases b
      · simp [Nat.testBit_succ, ih]
      · have hdiv : (2 * ofBits bs + 1) / 2 = ofBits bs := by omega
        simp [Nat.testBit_succ, hdiv, ih]

/-! ### Deterministic execution of `Turing.MultiTapeMachine` with pure oracles -/

/-- One deterministic step of `U : Turing.MultiTapeMachine k Bool State Oracle Id` with pure
oracle handler `handler`. Halted configurations (`state = none`) stay put. -/
def stepOracle {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    {input : List Bool}
    (cfg : MultiTapeMachine.Config k Bool State Oracle input) :
    MultiTapeMachine.Config k Bool State Oracle input :=
  match cfg.tapes.state with
  | none => cfg
  | some s =>
    match U.tr s cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols with
    | .step action qSym aMove => cfg.step action qSym aMove
    | .query o next => cfg.receive o next (handler o (cfg.channels o).queryBuffer)

/-- Execute `t` deterministic steps of `U` starting from `U.initialConfig input`. -/
def runOracle {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    (input : List Bool) (t : ℕ) :
    MultiTapeMachine.Config k Bool State Oracle input :=
  (stepOracle U handler)^[t] (U.initialConfig input)

/-- A halted configuration is preserved by any number of additional `stepOracle` steps. -/
theorem stepOracle_iterate_of_halted {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    {input : List Bool} {cfg : MultiTapeMachine.Config k Bool State Oracle input}
    (h : cfg.tapes.state = none) (m : ℕ) :
    (stepOracle U handler)^[m] cfg = cfg := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, stepOracle, h]

/-- If `U` halts at step `t` with output `out`, it remains halted with `out` at every `t' ≥ t`. -/
theorem runOracle_mono_halted {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    {input out : List Bool} {t t' : ℕ} (hle : t ≤ t')
    (hState : (runOracle U handler input t).tapes.state = none)
    (hOut : (runOracle U handler input t).tapes.output = out) :
    (runOracle U handler input t').tapes.state = none ∧
      (runOracle U handler input t').tapes.output = out := by
  have heq : runOracle U handler input t' = runOracle U handler input t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp only [runOracle, Nat.add_comm t m, Function.iterate_add_apply]
    exact stepOracle_iterate_of_halted U handler hState m
  rw [heq]
  exact ⟨hState, hOut⟩

/-- Random-access oracle for a description string `d : List Bool`: replies `[d[p]]` for
`p = ofBits q < d.length`, and `[]` (`⊥`) when `p ≥ d.length`. -/
def descOracle (d : List Bool) (q : List Bool) : List Bool :=
  (d[ofBits q]?).toList

/-- Combined oracle for a two-channel side-oracle machine: channel `false` serves `d`, and
channel `true` serves an arbitrary external oracle `side`. -/
def sideHandler (d : List Bool) (side : List Bool → List Bool) : Bool → List Bool → List Bool
  | false => descOracle d
  | true => side

/-- Predicate that `U` halts within `t` steps on input `encNat i` outputting `out`. -/
def HaltsWithWithin {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    (i : ℕ) (out : List Bool) (t : ℕ) : Prop :=
  let cfg := runOracle U handler (encNat i) t
  cfg.tapes.state = none ∧ cfg.tapes.output = out

/-- Halting with output `out` within `t` steps is monotone in the step budget `t`. -/
theorem HaltsWithWithin.mono {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    {U : MultiTapeMachine k Bool State Oracle Id}
    {handler : Oracle → List Bool → List Bool}
    {i : ℕ} {out : List Bool} {t t' : ℕ} (hle : t ≤ t')
    (h : HaltsWithWithin U handler i out t) :
    HaltsWithWithin U handler i out t' :=
  runOracle_mono_halted U handler hle h.1 h.2

/-! ### ABKMR (2006) `KT` complexity, raw linear universality, and `MKTP` language -/

/-- Additive random-access time-bounded Kolmogorov complexity `KT_U(x) ∈ ℕ∞` on canonical
`Turing.MultiTapeMachine` (`[AllenderBuhrmanKouckyVanMelkebeekRonneburger2006]`):
$$\mathrm{KT}_U(x) := \min\{|d| + t \mid \forall i \le |x|,\ U^d(\mathrm{encNat}\ i)
\text{ halts in } \le t \text{ steps with output } (x[i]?).\mathrm{toList}\}.$$ -/
noncomputable def ktComplexity {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (x : List Bool) : ℕ∞ :=
  sInf { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ),
    c = ((d.length + t : ℕ) : ℕ∞) ∧
    ∀ i ≤ x.length, HaltsWithWithin U (fun _ => descOracle d) i (x[i]?).toList t }

/-- Side-oracle additive random-access `KT` complexity for an arbitrary two-channel
`Turing.MultiTapeMachine k Bool State Bool Id` and arbitrary external oracle
`side : List Bool → List Bool`. -/
noncomputable def ktComplexityWithSideOracle {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Bool Id)
    (side : List Bool → List Bool) (x : List Bool) : ℕ∞ :=
  sInf { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ),
    c = ((d.length + t : ℕ) : ℕ∞) ∧
    ∀ i ≤ x.length, HaltsWithWithin U (sideHandler d side) i (x[i]?).toList t }

private theorem kt_sInf_le_natCast_iff {P : List Bool → ℕ → Prop} {s : ℕ} :
    sInf { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ), c = ((d.length + t : ℕ) : ℕ∞) ∧ P d t } ≤
      (s : ℕ∞) ↔
      ∃ (d : List Bool) (t : ℕ), d.length + t ≤ s ∧ P d t := by
  constructor
  · intro hle
    by_contra hnone
    push Not at hnone
    have hge : ((s + 1 : ℕ) : ℕ∞) ≤
        sInf { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ), c = ((d.length + t : ℕ) : ℕ∞) ∧ P d t } := by
      refine le_sInf ?_
      rintro _ ⟨d, t, rfl, h⟩
      have hlt : s < d.length + t := by
        by_contra hle'
        exact hnone d t (Nat.not_lt.mp hle') h
      exact_mod_cast hlt
    have hcontra : ((s + 1 : ℕ) : ℕ∞) ≤ (s : ℕ∞) := hge.trans hle
    have hnat : s + 1 ≤ s := by exact_mod_cast hcontra
    omega
  · rintro ⟨d, t, hns, h⟩
    have hmem : ((d.length + t : ℕ) : ℕ∞) ∈
        { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ), c = ((d.length + t : ℕ) : ℕ∞) ∧ P d t } :=
      ⟨d, t, rfl, h⟩
    exact (sInf_le hmem).trans (by exact_mod_cast hns)

/-- Witness characterization of finite `ktComplexity` bounds: `KT_U(x) ≤ s` iff there exist a
description `d` and step bound `t` with `|d| + t ≤ s` producing every bit `(x[i]?).toList`
(`0 ≤ i ≤ |x|`). -/
theorem ktComplexity_le_natCast_iff {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (x : List Bool) (s : ℕ) :
    ktComplexity U x ≤ (s : ℕ∞) ↔
      ∃ (d : List Bool) (t : ℕ),
        d.length + t ≤ s ∧
        ∀ i ≤ x.length, HaltsWithWithin U (fun _ => descOracle d) i (x[i]?).toList t :=
  kt_sInf_le_natCast_iff

/-- Witness characterization of finite `ktComplexityWithSideOracle` bounds. -/
theorem ktComplexityWithSideOracle_le_natCast_iff {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Bool Id)
    (side : List Bool → List Bool) (x : List Bool) (s : ℕ) :
    ktComplexityWithSideOracle U side x ≤ (s : ℕ∞) ↔
      ∃ (d : List Bool) (t : ℕ),
        d.length + t ≤ s ∧
        ∀ i ≤ x.length, HaltsWithWithin U (sideHandler d side) i (x[i]?).toList t :=
  kt_sInf_le_natCast_iff

/-- Raw-oracle linear-time universality over deterministic binary `1`-work-tape single-oracle
`Turing.MultiTapeMachine`s.

**Model boundary notes:**
* **Raw vs. shifted oracle:** `M` is run with the **raw unshifted** oracle `descOracle (eM ++ w)`
  rather than the standard ABKMR shifted oracle `descOracle w`. Because subtracting `|eM|` online
  from a streamed little-endian query on 1 work tape cannot be done in finite state, this predicate
  is **incomparable** as a hardness premise with standard shifted ABKMR universality.
* **No `Finite State` constraint on `U`:** finiteness of `U`'s state space is intentionally not
  bundled here and must be provided separately where required (e.g. for `MKTP ∈ NP` or concrete
  universal-machine witnesses).
* **1-work-tape strictly linear overhead:** quantifies over `1`-work-tape machines `M` with
  linear time overhead `CM * T + CM` (excluding coarse `O(T log T)` simulators). -/
def IsRawLinearUniversal {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) : Prop :=
  ∀ (QM : Type) [Fintype QM] [DecidableEq QM]
    (M : MultiTapeMachine 1 Bool QM Unit Id),
    ∃ (eM : List Bool) (CM : ℕ),
      1 ≤ CM ∧
      ∀ (w : List Bool) (i T : ℕ) (out : List Bool),
        HaltsWithWithin M (fun _ => descOracle (eM ++ w)) i out T →
        HaltsWithWithin U (fun _ => descOracle (eM ++ w)) i out (CM * T + CM)

/-- A raw-linear-universal machine `U` inherits an explicit additive `KT` upper bound from any
finite-state `1`-work-tape single-oracle machine `M`. -/
theorem ktComplexity_le_of_isRawLinearUniversal {k : ℕ} {State : Type}
    {U : MultiTapeMachine k Bool State Unit Id} (hUniv : IsRawLinearUniversal U)
    (QM : Type) [Finite QM]
    (M : MultiTapeMachine 1 Bool QM Unit Id) :
    ∃ (eM : List Bool) (CM : ℕ),
      1 ≤ CM ∧
      ∀ (w x : List Bool) (T : ℕ),
        (∀ i ≤ x.length, HaltsWithWithin M (fun _ => descOracle (eM ++ w)) i (x[i]?).toList T) →
        ktComplexity U x ≤ (((eM ++ w).length + (CM * T + CM) : ℕ) : ℕ∞) := by
  classical
  let : Fintype QM := Fintype.ofFinite QM
  obtain ⟨eM, CM, hCM, hSim⟩ := hUniv QM M
  refine ⟨eM, CM, hCM, fun w x T hM => ?_⟩
  exact (ktComplexity_le_natCast_iff U x _).mpr
    ⟨eM ++ w, CM * T + CM, le_rfl, fun i hi => hSim w i T _ (hM i hi)⟩

/-- An instance `(word, threshold)` of the Minimum `KT`-Complexity Problem (`MKTP`). -/
structure Instance where
  /-- Target binary string `x`. -/
  word : List Bool
  /-- Upper-bound threshold `s` on `ktComplexity U word`. -/
  threshold : ℕ
  deriving DecidableEq

/-- Canonical encoding of `MKTP.Instance`: frames `word : List Bool` (`encBits`) followed by
`threshold : ℕ` in little-endian **binary** (`encNat`); since `language U` caps
`threshold ≤ word.length`, this is polynomial-time equivalent to unary encoding. -/
enc_structure enc : Instance where
  word : encBits, threshold : encNat

/-- Decision language for `MKTP_U`: `(x, s) ∈ language U` iff
`1 ≤ |x| ∧ 1 ≤ s ≤ |x| ∧ ktComplexity U x ≤ s`. -/
def language {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) : Set Instance :=
  { inst | 1 ≤ inst.word.length ∧ 1 ≤ inst.threshold ∧ inst.threshold ≤ inst.word.length ∧
      ktComplexity U inst.word ≤ (inst.threshold : ℕ∞) }

/-- Membership characterization for `MKTP.language U`. -/
theorem mem_language_iff {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (inst : Instance) :
    inst ∈ language U ↔
      1 ≤ inst.word.length ∧ 1 ≤ inst.threshold ∧ inst.threshold ≤ inst.word.length ∧
      ktComplexity U inst.word ≤ (inst.threshold : ℕ∞) :=
  Iff.rfl

end Cslib.Kolmogorov.MKTP
