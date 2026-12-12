/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformAC0

import Cslib.Computability.Circuit.Depth
import Cslib.Computability.Encoding.Delimit
import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `DLOGTIME`-uniform `AC⁰ = LH`: converse inclusion

This module proves the converse inclusion `DLOGTIMEUniformAC0 ⊆ Complexity.LH encBits`
(`Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_LH`) of the Barrington–Immerman–Straubing
characterization and concludes `DLOGTIMEUniformAC0 = Complexity.LH encBits`
(`Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_eq_LH`), completing Issue #15177 alongside
`Cslib.Circuits.Boolean.LH_subset_DLOGTIMEUniformAC0` in
`CslibFrontier.Computability.Circuit.Boolean.UniformAC0`.

## Proof outline

Given `A ∈ DLOGTIMEUniformAC0` witnessed by an `Unbounded.signature` circuit family `C` of
constant depth `≤ d`, polynomial size/fan-in `s n ≤ cs * (n + 1) ^ ds`, and binary direct
connection language `ac0DirectConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id` decided by
a deterministic multi-tape Turing machine `tm` in time `c₁ * |encTC0DCLQuery q| + c₂`:

1. **Length discovery and register width**: on inputs of length `n < 2`, a 2-step lookup decides
   membership. On `n ≥ 2`, a deterministic prefix computes `n - 1` in `L = Nat.size (n - 1)` bits
   by exponential doubling and binary search, builds a ruler tape of width
   `W = (ds + 1) * L + (ds + 1 + Nat.size cs + 2)` (satisfying `n + s n < 2 ^ W`), and increments
   `n - 1` to `n`.
2. **Deterministic linear-time DCL simulation**: for any query `q = ⟨tag, n, a0, a1, a2⟩` with
   `W`-bit arguments, `encTC0DCLQuery q` has length `≤ 7 * W + 8 = O(log n)` and is serialized
   onto a simulation input tape (stripping trailing zeros for `encNat` and delimiting the first
   four fields). `tm` is simulated step-by-step until halting in `O(log n)` steps, while
   origin-bracketed visited tapes clean all simulation work tapes back to blank.
3. **Top-down alternating circuit evaluation**: starting at the guessed output wire `u` verified via
   `DCL(0, n, u, 0, 0)`, each gate level (`d` levels total) tests `u < n` (random-access read of
   `input[u]`) or computes `g = u - n`, queries `DCL(1, n, g, 0/1/2, 0)` for the gate kind, guesses
   a child wire `u'` (existentially for `NOT`/`OR` or negated `AND`; universally for `AND` or
   negated `OR`), verifies `DCL(2, n, g, j, u')`, and recurses on `u'` with updated polarity.
   This runs in `O(log n)` time and at most `2 * d` alternations, placing `A` in
   `Complexity.BoundedAltLogTime encBits = Complexity.LH encBits`.

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_LH`:
  `DLOGTIMEUniformAC0 ⊆ Complexity.LH encBits`.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_eq_LH`: `DLOGTIMEUniformAC0 = Complexity.LH encBits`.

## References

* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
* [H. Vollmer, *Introduction to Circuit Complexity*, Definition 4.28][Vollmer1999]
* [N. Immerman, *Descriptive Complexity*, Theorem 5.30][Immerman1999]
-/

public section

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity
open Cslib.Complexity.RandomAccessAltMachine
open Cslib.Encoding
open _root_.Turing _root_.Turing.MultiTapeTM

namespace Cslib.Circuits.Boolean

/-! ### Deterministic phase runs on `RandomAccessAltMachine` -/

private def DetRun {k : ℕ} {State : Type} (isUniv : Bool) (M : RandomAccessAltMachine k State)
    (input : List Bool) (n : ℕ) (c₁ c₂ : RandomAccessAltCfg k State) : Prop :=
  (∀ bs : List Bool, bs.length = n →
    M.stepCoins input bs c₁ = c₂ ∧
    M.altCount input bs c₁ ≤
      if M.kind c₂.state = (if isUniv then .existential else .universal) then 1 else 0) ∧
  (∀ rem, M.AcceptsWithin input (n + rem) c₁ ↔ M.AcceptsWithin input rem c₂)

private abbrev DetExRun {k : ℕ} {State : Type} := @DetRun k State false

private theorem DetRun.rfl {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (input : List Bool) (c : RandomAccessAltCfg k State) :
    DetRun isUniv M input 0 c c := by
  refine ⟨fun bs hbs => ?_, fun rem => by simp only [zero_add]⟩
  cases bs with
  | nil =>
    simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, Nat.zero_le,
      and_self]
  | cons _ _ =>
    simp only [List.length_cons] at hbs
    omega

private theorem DetRun.single {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (input : List Bool)
    {c₁ c₂ : RandomAccessAltCfg k State}
    (hk : M.kind c₁.state = if isUniv then .universal else .existential)
    (hnext : ∀ b, M.next input b c₁ = c₂) :
    DetRun isUniv M input 1 c₁ c₂ := by
  refine ⟨fun bs hbs => ?_, fun rem => ?_⟩
  · rcases bs with _ | ⟨b, _ | ⟨_, _⟩⟩
    · simp only [List.length_nil] at hbs
      omega
    · simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, hnext b,
        Nat.add_zero, true_and]
      cases isUniv <;> cases hq₂ : M.kind c₂.state <;>
        simp only [RandomAccessAltMachine.altStep, hk, hq₂, Bool.false_eq_true, ↓reduceIte,
          le_rfl, Nat.zero_le]
    · simp only [List.length_cons] at hbs
      omega
  · rw [Nat.add_comm 1 rem, RandomAccessAltMachine.AcceptsWithin, hk]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte, hnext, exists_const, forall_const]

private theorem DetRun.trans {k : ℕ} {State : Type} {isUniv : Bool}
    {M : RandomAccessAltMachine k State} {input : List Bool} {n₁ n₂ : ℕ}
    {c₁ c₂ c₃ : RandomAccessAltCfg k State}
    (h₁ : DetRun isUniv M input n₁ c₁ c₂) (h₂ : DetRun isUniv M input n₂ c₂ c₃)
    (hk₂ : M.kind c₂.state = if isUniv then .universal else .existential) :
    DetRun isUniv M input (n₁ + n₂) c₁ c₃ := by
  refine ⟨fun bs hbs => ?_, fun rem => ?_⟩
  · have hsp : bs = bs.take n₁ ++ bs.drop n₁ := (List.take_append_drop n₁ bs).symm
    have hlen₁ : (bs.take n₁).length = n₁ := by
      rw [List.length_take]
      omega
    have hlen₂ : (bs.drop n₁).length = n₂ := by
      rw [List.length_drop]
      omega
    obtain ⟨hs₁, ha₁⟩ := h₁.1 (bs.take n₁) hlen₁
    obtain ⟨hs₂, ha₂⟩ := h₂.1 (bs.drop n₁) hlen₂
    rw [hk₂] at ha₁
    have ha₁0 : M.altCount input (bs.take n₁) c₁ = 0 := by
      cases isUniv <;>
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Nat.le_zero] at ha₁ <;>
        exact ha₁
    rw [hsp, stepCoins_append, hs₁, hs₂, altCount_append, hs₁, ha₁0, zero_add]
    exact ⟨_root_.rfl, ha₂⟩
  · rw [Nat.add_assoc, h₁.2, h₂.2]

private theorem DetRun.iterate {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (input : List Bool) (stride : ℕ)
    (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg i).state = if isUniv then .universal else .existential)
    (hstep : ∀ i < r, DetRun isUniv M input stride (cfg i) (cfg (i + 1))) :
    DetRun isUniv M input (stride * r) (cfg 0) (cfg r) := by
  induction r with
  | zero =>
    simpa only [Nat.mul_zero] using DetRun.rfl isUniv M input (cfg 0)
  | succ r ih =>
    rw [Nat.mul_add, Nat.mul_one]
    exact (ih (fun i hi => hk i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))).trans
      (hstep r (Nat.lt_succ_self r)) (hk r (Nat.lt_succ_self r))

private theorem DetRun.iterate_down {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (input : List Bool) (stride : ℕ)
    (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg (i + 1)).state = if isUniv then .universal else .existential)
    (hstep : ∀ i < r, DetRun isUniv M input stride (cfg (i + 1)) (cfg i)) :
    DetRun isUniv M input (stride * r) (cfg r) (cfg 0) := by
  have h := DetRun.iterate isUniv M input stride (fun i => cfg (r - i)) r
    (fun i hi => by
      rw [show r - i = (r - 1 - i) + 1 by omega]
      exact hk (r - 1 - i) (by omega))
    (fun i hi => by
      have h1 : r - i = (r - 1 - i) + 1 := by omega
      have h2 : r - (i + 1) = r - 1 - i := by omega
      rw [h1, h2]
      exact hstep (r - 1 - i) (by omega))
  simpa only [Nat.sub_zero, Nat.sub_self] using h

private theorem DetExRun.single {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) {c₁ c₂ : RandomAccessAltCfg k State}
    (hk : M.kind c₁.state = .existential) (hnext : ∀ b, M.next input b c₁ = c₂) :
    DetExRun M input 1 c₁ c₂ :=
  DetRun.single false M input hk hnext

private theorem DetExRun.iterate {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (stride : ℕ) (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg i).state = .existential)
    (hstep : ∀ i < r, DetExRun M input stride (cfg i) (cfg (i + 1))) :
    DetExRun M input (stride * r) (cfg 0) (cfg r) :=
  DetRun.iterate false M input stride cfg r hk hstep

private theorem DetExRun.iterate_down {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (stride : ℕ) (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg (i + 1)).state = .existential)
    (hstep : ∀ i < r, DetExRun M input stride (cfg (i + 1)) (cfg i)) :
    DetExRun M input (stride * r) (cfg r) (cfg 0) :=
  DetRun.iterate_down false M input stride cfg r hk hstep

private theorem guess_run_coins {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (w : List Bool) (W : ℕ)
    (cfgFwd : List Bool → RandomAccessAltCfg k State)
    (hk : ∀ bs, bs.length ≤ W →
      M.kind (cfgFwd bs).state = if isUniv then .universal else .existential)
    (hstep : ∀ bs b, bs.length < W → M.next w b (cfgFwd bs) = cfgFwd (bs ++ [b])) :
    ∀ r bs0, bs0.length + r = W →
      ∀ s, s.length = r → M.stepCoins w s (cfgFwd bs0) = cfgFwd (bs0 ++ s) ∧
        M.altCount w s (cfgFwd bs0) = 0 := by
  intro r
  induction r with
  | zero =>
    intro bs0 _ s hs
    rw [List.length_eq_zero_iff.mp hs, RandomAccessAltMachine.stepCoins,
      RandomAccessAltMachine.altCount, List.append_nil]
    exact ⟨_root_.rfl, rfl⟩
  | succ r ih =>
    intro bs0 hlen s hs
    rcases s with _ | ⟨b, t⟩
    · simp only [List.length_nil] at hs
      omega
    · have hltW : bs0.length < W := by omega
      obtain ⟨hs', ha'⟩ := ih (bs0 ++ [b])
        (by
          rw [List.length_append, List.length_singleton]
          omega) t
        (by
          simp only [List.length_cons] at hs
          omega)
      have ha0 : M.altStep (cfgFwd bs0).state (cfgFwd (bs0 ++ [b])).state = 0 := by
        have hk0 := hk bs0 (Nat.le_of_lt hltW)
        have hk1 := hk (bs0 ++ [b])
          (by
            rw [List.length_append, List.length_singleton]
            omega)
        cases isUniv <;>
          simp only [RandomAccessAltMachine.altStep, hk0, hk1, Bool.false_eq_true, ↓reduceIte]
      rw [RandomAccessAltMachine.stepCoins, hstep bs0 b hltW, hs', RandomAccessAltMachine.altCount,
        hstep bs0 b hltW, ha0, ha', List.append_assoc, List.singleton_append]
      exact ⟨_root_.rfl, rfl⟩

private theorem guess_run_accepts {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (w : List Bool) (W : ℕ)
    (cfgFwd : List Bool → RandomAccessAltCfg k State)
    (hk : ∀ bs, bs.length ≤ W →
      M.kind (cfgFwd bs).state = if isUniv then .universal else .existential)
    (hstep : ∀ bs b, bs.length < W → M.next w b (cfgFwd bs) = cfgFwd (bs ++ [b])) :
    ∀ r bs0, bs0.length + r = W → ∀ rem,
      M.AcceptsWithin w (r + rem) (cfgFwd bs0) ↔
        if isUniv then ∀ s : List Bool, s.length = r → M.AcceptsWithin w rem (cfgFwd (bs0 ++ s))
        else ∃ s : List Bool, s.length = r ∧ M.AcceptsWithin w rem (cfgFwd (bs0 ++ s)) := by
  intro r
  induction r with
  | zero =>
    intro bs0 _ rem
    rw [Nat.zero_add]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun h => ⟨[], rfl, by simpa only [List.append_nil] using h⟩, fun ⟨s, hs, hacc⟩ => by
        rw [List.length_eq_zero_iff.mp hs, List.append_nil] at hacc
        exact hacc⟩
    · exact ⟨fun h s hs => by
        rw [List.length_eq_zero_iff.mp hs, List.append_nil]
        exact h, fun h => by simpa only [List.append_nil] using h [] rfl⟩
  | succ r ih =>
    intro bs0 hlen rem
    have hltW : bs0.length < W := by omega
    have ihb (b : Bool) := ih (bs0 ++ [b])
      (by
        rw [List.length_append, List.length_singleton]
        omega) rem
    rw [Nat.add_right_comm, RandomAccessAltMachine.AcceptsWithin, hk bs0 (Nat.le_of_lt hltW)]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte, hstep bs0 _ hltW]
    · refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨s, hs, hacc⟩ => ?_⟩
      · obtain ⟨t, ht, hacc⟩ := (ihb b).mp hb
        exact ⟨b :: t, by simp only [List.length_cons, ht],
          by simpa only [List.append_assoc, List.singleton_append] using hacc⟩
      · rcases s with _ | ⟨b, t⟩
        · simp only [List.length_nil] at hs
          omega
        · exact ⟨b, (ihb b).mpr ⟨t, by
            simp only [List.length_cons] at hs
            omega,
            by simpa only [List.append_assoc, List.singleton_append] using hacc⟩⟩
    · refine ⟨fun h s hs => ?_, fun h b => ?_⟩
      · rcases s with _ | ⟨b, t⟩
        · simp only [List.length_nil] at hs
          omega
        · simpa only [List.append_assoc, List.singleton_append] using
            (ihb b).mp (h b) t (by
              simp only [List.length_cons] at hs
              omega)
      · exact (ihb b).mpr fun t ht => by
          simpa only [List.append_assoc, List.singleton_append] using h (b :: t)
            (by simp only [List.length_cons, ht])

private theorem guess_run_spec {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (w : List Bool) (W D : ℕ)
    (cfgFwd : List Bool → RandomAccessAltCfg k State) (cfgEnd : ℕ → RandomAccessAltCfg k State)
    (hk : ∀ bs, bs.length ≤ W →
      M.kind (cfgFwd bs).state = if isUniv then .universal else .existential)
    (hstep : ∀ bs b, bs.length < W → M.next w b (cfgFwd bs) = cfgFwd (bs ++ [b]))
    (hpost : ∀ bs, bs.length = W → DetRun isUniv M w D (cfgFwd bs) (cfgEnd (lsbValue bs))) :
    (∀ coins, coins.length = W + D → ∃ v < 2 ^ W,
      M.stepCoins w coins (cfgFwd []) = cfgEnd v ∧
      M.altCount w coins (cfgFwd []) ≤
        if M.kind (cfgEnd v).state = (if isUniv then .existential else .universal) then 1 else 0) ∧
    (∀ rem, M.AcceptsWithin w (W + D + rem) (cfgFwd []) ↔
      if isUniv then ∀ v < 2 ^ W, M.AcceptsWithin w rem (cfgEnd v)
      else ∃ v < 2 ^ W, M.AcceptsWithin w rem (cfgEnd v)) := by
  have hcoins_pre := guess_run_coins isUniv M w W cfgFwd hk hstep W [] (by simp)
  have hacc_pre := guess_run_accepts isUniv M w W cfgFwd hk hstep W [] (by simp)
  refine ⟨fun coins hcoins => ?_, fun rem => ?_⟩
  · have hsp : coins = coins.take W ++ coins.drop W := (List.take_append_drop W coins).symm
    have hc₁ : (coins.take W).length = W := by
      rw [List.length_take]
      omega
    have hc₂ : (coins.drop W).length = D := by
      rw [List.length_drop]
      omega
    obtain ⟨hs₁, ha₁⟩ := hcoins_pre (coins.take W) hc₁
    obtain ⟨hs₂, ha₂⟩ := (hpost (coins.take W) hc₁).1 (coins.drop W) hc₂
    refine ⟨lsbValue (coins.take W), lt_of_lt_of_eq (lsbValue_lt _) (by rw [hc₁]), ?_, ?_⟩
    · conv_lhs => rw [hsp, stepCoins_append, hs₁, List.nil_append, hs₂]
    · conv_lhs => rw [hsp, altCount_append, hs₁, List.nil_append, ha₁, zero_add]
      exact ha₂
  · rw [Nat.add_assoc, hacc_pre (D + rem)]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun ⟨s, hs, hacc⟩ => ⟨lsbValue s, hs ▸ lsbValue_lt s,
          ((hpost s hs).2 rem).mp (by simpa only [List.nil_append] using hacc)⟩,
        fun ⟨v, hv, hacc⟩ => ⟨lowBits W v, length_lowBits W v, by
          simpa only [List.nil_append] using
            ((hpost _ (length_lowBits W v)).2 rem).mpr (by
              simpa only [lsbValue_lowBits hv] using hacc)⟩⟩
    · exact ⟨fun h v hv => by
          have hacc := ((hpost _ (length_lowBits W v)).2 rem).mp
            (by simpa only [List.nil_append] using h (lowBits W v) (length_lowBits W v))
          simpa only [lsbValue_lowBits hv] using hacc,
        fun h s hs => by
          simpa only [List.nil_append] using
            ((hpost s hs).2 rem).mpr (h (lsbValue s) (hs ▸ lsbValue_lt s))⟩

/-! ### Named tape-bank infrastructure -/

private def tN (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨0, by omega⟩
private def tW (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨1, by omega⟩
private def tU (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨2, by omega⟩
private def tG (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨3, by omega⟩
private def tJ (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨4, by omega⟩
private def tU' (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨5, by omega⟩
private def tSc (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨6, by omega⟩
private def tIn (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨7, by omega⟩
private def tBnd (kTM : ℕ) : Fin (9 + 2 * kTM) := ⟨8, by omega⟩
private def tWork {kTM : ℕ} (i : Fin kTM) : Fin (9 + 2 * kTM) := ⟨i.val + 9, by omega⟩
private def tVis {kTM : ℕ} (i : Fin kTM) : Fin (9 + 2 * kTM) := ⟨(kTM + i.val) + 9, by omega⟩

private def mkWork {kTM : ℕ} {α : Type*} (xN xW xU xG xJ xU' xSc xIn xBnd : α)
    (xWork xVis : Fin kTM → α) (j : Fin (9 + 2 * kTM)) : α :=
  match hj : j.val with
  | 0 => xN
  | 1 => xW
  | 2 => xU
  | 3 => xG
  | 4 => xJ
  | 5 => xU'
  | 6 => xSc
  | 7 => xIn
  | 8 => xBnd
  | v + 9 =>
    if h : v < kTM then xWork ⟨v, h⟩
    else xVis ⟨v - kTM, by
      have hlt := j.isLt
      omega⟩

@[simp] private theorem mkWork_tN {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tN kTM) = xN := rfl

@[simp] private theorem mkWork_tW {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tW kTM) = xW := rfl

@[simp] private theorem mkWork_tU {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tU kTM) = xU := rfl

@[simp] private theorem mkWork_tG {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tG kTM) = xG := rfl

@[simp] private theorem mkWork_tJ {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tJ kTM) = xJ := rfl

@[simp] private theorem mkWork_tU' {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tU' kTM) = xU' := rfl

@[simp] private theorem mkWork_tSc {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tSc kTM) = xSc := rfl

@[simp] private theorem mkWork_tIn {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tIn kTM) = xIn := rfl

@[simp] private theorem mkWork_tBnd {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tBnd kTM) = xBnd := rfl

@[simp] private theorem mkWork_tWork {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) (i : Fin kTM) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tWork i) = xWork i := by
  simp only [mkWork, tWork, i.isLt, ↓reduceDIte, Fin.eta]

@[simp] private theorem mkWork_tVis {kTM : ℕ} {α : Type*}
    (xN xW xU xG xJ xU' xSc xIn xBnd : α) (xWork xVis : Fin kTM → α) (i : Fin kTM) :
    mkWork xN xW xU xG xJ xU' xSc xIn xBnd xWork xVis (tVis i) = xVis i := by
  simp only [mkWork, tVis, show ¬ (kTM + i.val < kTM) by omega, ↓reduceDIte,
    Nat.add_sub_cancel_left, Fin.eta]

private theorem mkWork_const {kTM : ℕ} {α : Type*} (a : α) :
    mkWork a a a a a a a a a (fun _ : Fin kTM => a) (fun _ : Fin kTM => a) =
      fun _ : Fin (9 + 2 * kTM) => a := by
  funext j
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | v, hv⟩ <;> simp only [mkWork]
  by_cases h : v < kTM <;> simp only [h, ↓reduceDIte]

private theorem mkWork_comp₂ {kTM : ℕ} {α β γ : Type*} (F : α → β → γ)
    (aN aW aU aG aJ aU' aSc aIn aBnd : α) (aWork aVis : Fin kTM → α)
    (bN bW bU bG bJ bU' bSc bIn bBnd : β) (bWork bVis : Fin kTM → β) :
    (fun j => F (mkWork aN aW aU aG aJ aU' aSc aIn aBnd aWork aVis j)
        (mkWork bN bW bU bG bJ bU' bSc bIn bBnd bWork bVis j)) =
      mkWork (F aN bN) (F aW bW) (F aU bU) (F aG bG) (F aJ bJ) (F aU' bU') (F aSc bSc)
        (F aIn bIn) (F aBnd bBnd) (fun i => F (aWork i) (bWork i))
        (fun i => F (aVis i) (bVis i)) := by
  funext j
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | v, hv⟩ <;> simp only [mkWork]
  by_cases h : v < kTM <;> simp only [h, ↓reduceDIte]

private theorem mkWork_comp₃ {kTM : ℕ} {α β γ δ : Type*} (F : α → β → γ → δ)
    (aN aW aU aG aJ aU' aSc aIn aBnd : α) (aWork aVis : Fin kTM → α)
    (bN bW bU bG bJ bU' bSc bIn bBnd : β) (bWork bVis : Fin kTM → β)
    (cN cW cU cG cJ cU' cSc cIn cBnd : γ) (cWork cVis : Fin kTM → γ) :
    (fun j => F (mkWork aN aW aU aG aJ aU' aSc aIn aBnd aWork aVis j)
        (mkWork bN bW bU bG bJ bU' bSc bIn bBnd bWork bVis j)
        (mkWork cN cW cU cG cJ cU' cSc cIn cBnd cWork cVis j)) =
      mkWork (F aN bN cN) (F aW bW cW) (F aU bU cU) (F aG bG cG) (F aJ bJ cJ) (F aU' bU' cU')
        (F aSc bSc cSc) (F aIn bIn cIn) (F aBnd bBnd cBnd)
        (fun i => F (aWork i) (bWork i) (cWork i))
        (fun i => F (aVis i) (bVis i) (cVis i)) := by
  funext j
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | v, hv⟩ <;> simp only [mkWork]
  by_cases h : v < kTM <;> simp only [h, ↓reduceDIte]

private structure TapeState (kTM : ℕ) where
  idxT : ℤ → Option Bool := fun _ => none
  idxP : ℤ := 0
  tN : ℤ → Option Bool := fun _ => none
  pN : ℤ := 0
  tW : ℤ → Option Bool := fun _ => none
  pW : ℤ := 0
  tU : ℤ → Option Bool := fun _ => none
  pU : ℤ := 0
  tG : ℤ → Option Bool := fun _ => none
  pG : ℤ := 0
  tJ : ℤ → Option Bool := fun _ => none
  pJ : ℤ := 0
  tU' : ℤ → Option Bool := fun _ => none
  pU' : ℤ := 0
  tSc : ℤ → Option Bool := fun _ => none
  pSc : ℤ := 0
  tIn : ℤ → Option Bool := fun _ => none
  pIn : ℤ := 0
  tBnd : ℤ → Option Bool := fun _ => none
  pBnd : ℤ := 0
  tWork : Fin kTM → ℤ → Option Bool := fun _ _ => none
  pWork : Fin kTM → ℤ := fun _ => 0
  tVis : Fin kTM → ℤ → Option Bool := fun _ _ => none
  pVis : Fin kTM → ℤ := fun _ => 0

private def TapeState.toCfg {kTM : ℕ} {State : Type} (ts : TapeState kTM) (q : State)
    (st : ℕ) : RandomAccessAltCfg (9 + 2 * kTM) State where
  state := q
  indexTape := ts.idxT
  indexPos := ts.idxP
  workTapes := mkWork ts.tN ts.tW ts.tU ts.tG ts.tJ ts.tU' ts.tSc ts.tIn ts.tBnd ts.tWork ts.tVis
  workTapePos := mkWork ts.pN ts.pW ts.pU ts.pG ts.pJ ts.pU' ts.pSc ts.pIn ts.pBnd ts.pWork ts.pVis
  steps := st

private structure TapeAct (kTM : ℕ) (State : Type) where
  next : State
  iWrite : Option (Option Bool) := none
  iDir : SignType := 0
  wN : Option (Option Bool) := none
  dN : SignType := 0
  wW : Option (Option Bool) := none
  dW : SignType := 0
  wU : Option (Option Bool) := none
  dU : SignType := 0
  wG : Option (Option Bool) := none
  dG : SignType := 0
  wJ : Option (Option Bool) := none
  dJ : SignType := 0
  wU' : Option (Option Bool) := none
  dU' : SignType := 0
  wSc : Option (Option Bool) := none
  dSc : SignType := 0
  wIn : Option (Option Bool) := none
  dIn : SignType := 0
  wBnd : Option (Option Bool) := none
  dBnd : SignType := 0
  wWork : Fin kTM → Option (Option Bool) := fun _ => none
  dWork : Fin kTM → SignType := fun _ => 0
  wVis : Fin kTM → Option (Option Bool) := fun _ => none
  dVis : Fin kTM → SignType := fun _ => 0

private def TapeAct.toAction {kTM : ℕ} {State : Type} (a : TapeAct kTM State)
    (is : Option Bool) (ws : Fin (9 + 2 * kTM) → Option Bool) :
    RandomAccessAltAction (9 + 2 * kTM) State where
  nextState := a.next
  indexWrite := a.iWrite.getD is
  indexDir := a.iDir
  workWrite j :=
    let opt := mkWork a.wN a.wW a.wU a.wG a.wJ a.wU' a.wSc a.wIn a.wBnd a.wWork a.wVis j
    opt.getD (ws j)
  workDir := mkWork a.dN a.dW a.dU a.dG a.dJ a.dU' a.dSc a.dIn a.dBnd a.dWork a.dVis

private def updTape (t : ℤ → Option Bool) (p : ℤ) (w : Option (Option Bool)) :
    ℤ → Option Bool :=
  match w with
  | none => t
  | some v => Function.update t p v

private theorem updTape_eq_update {t : ℤ → Option Bool} {p : ℤ} (w : Option (Option Bool)) :
    Function.update t p (w.getD (t p)) = updTape t p w := by
  cases w with
  | none => exact Function.update_eq_self p t
  | some v => rfl

private def TapeState.applyAct {kTM : ℕ} {State : Type} (ts : TapeState kTM)
    (a : TapeAct kTM State) : TapeState kTM where
  idxT := updTape ts.idxT ts.idxP a.iWrite
  idxP := ts.idxP + (a.iDir : ℤ)
  tN := updTape ts.tN ts.pN a.wN
  pN := ts.pN + (a.dN : ℤ)
  tW := updTape ts.tW ts.pW a.wW
  pW := ts.pW + (a.dW : ℤ)
  tU := updTape ts.tU ts.pU a.wU
  pU := ts.pU + (a.dU : ℤ)
  tG := updTape ts.tG ts.pG a.wG
  pG := ts.pG + (a.dG : ℤ)
  tJ := updTape ts.tJ ts.pJ a.wJ
  pJ := ts.pJ + (a.dJ : ℤ)
  tU' := updTape ts.tU' ts.pU' a.wU'
  pU' := ts.pU' + (a.dU' : ℤ)
  tSc := updTape ts.tSc ts.pSc a.wSc
  pSc := ts.pSc + (a.dSc : ℤ)
  tIn := updTape ts.tIn ts.pIn a.wIn
  pIn := ts.pIn + (a.dIn : ℤ)
  tBnd := updTape ts.tBnd ts.pBnd a.wBnd
  pBnd := ts.pBnd + (a.dBnd : ℤ)
  tWork i := updTape (ts.tWork i) (ts.pWork i) (a.wWork i)
  pWork i := ts.pWork i + (a.dWork i : ℤ)
  tVis i := updTape (ts.tVis i) (ts.pVis i) (a.wVis i)
  pVis i := ts.pVis i + (a.dVis i : ℤ)

private theorem next_toCfg_of_action {kTM : ℕ} {State : Type}
    (M : RandomAccessAltMachine (9 + 2 * kTM) State) (input : List Bool) (b : Bool)
    (ts : TapeState kTM) (q : State) (st : ℕ) (a : TapeAct kTM State)
    (hk : M.kind q = .existential ∨ M.kind q = .universal)
    (htr : M.tr q (input[(ts.toCfg q st).indexAddr]?) (ts.idxT ts.idxP)
      (mkWork (ts.tN ts.pN) (ts.tW ts.pW) (ts.tU ts.pU) (ts.tG ts.pG) (ts.tJ ts.pJ)
        (ts.tU' ts.pU') (ts.tSc ts.pSc) (ts.tIn ts.pIn) (ts.tBnd ts.pBnd)
        (fun i => ts.tWork i (ts.pWork i)) (fun i => ts.tVis i (ts.pVis i))) b =
      a.toAction (ts.idxT ts.idxP)
        (mkWork (ts.tN ts.pN) (ts.tW ts.pW) (ts.tU ts.pU) (ts.tG ts.pG) (ts.tJ ts.pJ)
          (ts.tU' ts.pU') (ts.tSc ts.pSc) (ts.tIn ts.pIn) (ts.tBnd ts.pBnd)
          (fun i => ts.tWork i (ts.pWork i)) (fun i => ts.tVis i (ts.pVis i)))) :
    M.next input b (ts.toCfg q st) = (ts.applyAct a).toCfg a.next (st + 1) := by
  have hws : (fun j => (ts.toCfg q st).workTapes j ((ts.toCfg q st).workTapePos j)) =
      mkWork (ts.tN ts.pN) (ts.tW ts.pW) (ts.tU ts.pU) (ts.tG ts.pG) (ts.tJ ts.pJ)
        (ts.tU' ts.pU') (ts.tSc ts.pSc) (ts.tIn ts.pIn) (ts.tBnd ts.pBnd)
        (fun i => ts.tWork i (ts.pWork i)) (fun i => ts.tVis i (ts.pVis i)) :=
    mkWork_comp₂ (fun (f : ℤ → Option Bool) (p : ℤ) => f p) _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _
  have hupd_w : ∀ t p w, updTape t p w = Function.update t p (w.getD (t p)) :=
    fun _ _ w => (updTape_eq_update w).symm
  dsimp only [TapeState.toCfg] at hws htr
  unfold RandomAccessAltMachine.next
  rcases hk with hk | hk <;> simp only [TapeState.toCfg, hk] <;>
    · rw [show (fun j => (mkWork ts.tN ts.tW ts.tU ts.tG ts.tJ ts.tU' ts.tSc ts.tIn ts.tBnd
          ts.tWork ts.tVis j) (mkWork ts.pN ts.pW ts.pU ts.pG ts.pJ ts.pU' ts.pSc ts.pIn ts.pBnd
          ts.pWork ts.pVis j)) = _ from hws, htr]
      simp only [TapeAct.toAction, TapeState.applyAct, updTape_eq_update]
      congr 1
      · rw [← hws, mkWork_comp₃ (fun t p w => Function.update t p (Option.getD w (t p)))]
        simp only [hupd_w]
      · exact mkWork_comp₂ (fun p (d : SignType) => p + (d : ℤ)) _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ _

private theorem DetRun.fwd_up {kTM : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine (9 + 2 * kTM) State) (w : List Bool)
    (q qNext : State) (tsOf : ℕ → TapeState kTM) (qAt : ℕ → State)
    (tsMid : TapeState kTM) (K st0 : ℕ)
    (hq0 : qAt 0 = q)
    (hkq : ∀ k ≤ K, M.kind (qAt k) = if isUniv then .universal else .existential)
    (hstep : ∀ k < K, ∀ b, M.next w b ((tsOf k).toCfg (qAt k) (st0 + k)) =
      (tsOf (k + 1)).toCfg (qAt (k + 1)) (st0 + (k + 1)))
    (hsw : ∀ b, M.next w b ((tsOf K).toCfg (qAt K) (st0 + K)) =
      tsMid.toCfg qNext (st0 + (K + 1))) :
    DetRun isUniv M w (K + 1) ((tsOf 0).toCfg q st0) (tsMid.toCfg qNext (st0 + (K + 1))) := by
  have hfwd := DetRun.iterate isUniv M w 1
    (fun k => (tsOf k).toCfg (qAt k) (st0 + k)) K
    (fun k hk => hkq k (Nat.le_of_lt hk))
    (fun k hk => DetRun.single isUniv M w (hkq k (Nat.le_of_lt hk)) (hstep k hk))
  have hfwd' : DetRun isUniv M w K ((tsOf 0).toCfg q st0)
      ((tsOf K).toCfg (qAt K) (st0 + K)) := by
    simpa only [Nat.one_mul, hq0, add_zero] using hfwd
  exact hfwd'.trans (DetRun.single isUniv M w (hkq K le_rfl) hsw) (hkq K le_rfl)

private theorem DetRun.rew_down {kTM : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine (9 + 2 * kTM) State) (w : List Bool)
    (q qNext : State) (tsOf : ℤ → TapeState kTM) (tsEnd : TapeState kTM)
    (K st0 : ℕ)
    (hkq : M.kind q = if isUniv then .universal else .existential)
    (hstep : ∀ k < K, ∀ b, M.next w b ((tsOf (k : ℤ)).toCfg q (st0 + (K - (k + 1)))) =
      (tsOf ((k : ℤ) - 1)).toCfg q (st0 + (K - k)))
    (hend : ∀ b, M.next w b ((tsOf (-1)).toCfg q (st0 + K)) =
      tsEnd.toCfg qNext (st0 + (K + 1))) :
    DetRun isUniv M w (K + 1)
      ((tsOf ((K : ℤ) - 1)).toCfg q st0) (tsEnd.toCfg qNext (st0 + (K + 1))) := by
  have hrew := DetRun.iterate_down isUniv M w 1
    (fun k => (tsOf ((k : ℤ) - 1)).toCfg q (st0 + (K - k))) K
    (fun _ _ => hkq) fun k hk => DetRun.single isUniv M w hkq fun b => by
      have hcast : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by
        push_cast
        omega
      rw [hcast]
      exact hstep k hk b
  have hrew' : DetRun isUniv M w K
      ((tsOf ((K : ℤ) - 1)).toCfg q st0) ((tsOf (-1)).toCfg q (st0 + K)) := by
    simpa only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero]
      using hrew
  exact hrew'.trans (DetRun.single isUniv M w hkq hend) hkq

/-! ### Tape bit encodings and binary arithmetic lemmas -/

private def tapeBits (L v : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < L then some (v.testBit z.toNat) else none

private theorem tapeBits_zero (v : ℕ) : tapeBits 0 v = fun _ => none := by
  funext z
  simp only [tapeBits]
  rw [ite_eq_right_iff]
  intro h
  omega

private theorem tapeBits_at {L v i : ℕ} (hi : i < L) :
    tapeBits L v (i : ℤ) = some (v.testBit i) := by
  simp only [tapeBits, Nat.cast_nonneg, Nat.cast_lt.mpr hi, and_self, ↓reduceIte,
    Int.toNat_natCast]

private theorem tapeBits_none {L v : ℕ} {z : ℤ} (hz : ¬ (0 ≤ z ∧ z < L)) :
    tapeBits L v z = none :=
  ite_eq_right_iff.mpr fun h => absurd h hz

private theorem tapeBits_eq_of_mod_eq {L u v : ℕ} (h : u % 2 ^ L = v % 2 ^ L) :
    tapeBits L u = tapeBits L v := by
  funext z
  simp only [tapeBits]
  split_ifs with hz
  · have hlt : z.toNat < L := by omega
    have hu : u.testBit z.toNat = (u % 2 ^ L).testBit z.toNat := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
    have hv : v.testBit z.toNat = (v % 2 ^ L).testBit z.toNat := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
    rw [hu, hv, h]
  · rfl

private theorem tapeBits_update_bit {i v : ℕ} :
    Function.update (tapeBits i v) (i : ℤ) (some (v.testBit i)) = tapeBits (i + 1) v := by
  funext z
  by_cases hz : z = (i : ℤ)
  · subst hz
    rw [Function.update_self, tapeBits_at (Nat.lt_succ_self i)]
  · rw [Function.update_of_ne hz, tapeBits, tapeBits]
    simp only [show (0 ≤ z ∧ z < (i : ℕ)) ↔ (0 ≤ z ∧ z < (i + 1 : ℕ)) by omega]

private theorem tapeBits_update_none {i v : ℕ} :
    Function.update (tapeBits (i + 1) v) (i : ℤ) none = tapeBits i v := by
  funext z
  by_cases hz : z = (i : ℤ)
  · subst hz
    rw [Function.update_self, tapeBits_none (by omega)]
  · rw [Function.update_of_ne hz, tapeBits, tapeBits]
    simp only [show (0 ≤ z ∧ z < (i + 1 : ℕ)) ↔ (0 ≤ z ∧ z < (i : ℕ)) by omega]

private theorem tapeBits_update_cell {L u v j : ℕ} {b : Bool} (hj : j < L)
    (hb : v.testBit j = b) (hrest : ∀ i < L, i ≠ j → v.testBit i = u.testBit i) :
    Function.update (tapeBits L u) (j : ℤ) (some b) = tapeBits L v := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz
    rw [Function.update_self, tapeBits_at hj, hb]
  · rw [Function.update_of_ne hz]
    by_cases hL : 0 ≤ z ∧ z < (L : ℕ)
    · have hi : z.toNat < L := by omega
      have hne : z.toNat ≠ j := by omega
      simp only [tapeBits, hL, hrest z.toNat hi hne]
    · simp only [tapeBits_none hL]

private theorem lsbValue_readIndexBits_tapeBits {L v fuel : ℕ} (hf : L < fuel) (hv : v < 2 ^ L) :
    lsbValue (readIndexBits (tapeBits L v) fuel 0) = v := by
  have hspec := readIndexBits_spec_unique (tapeBits L v) fuel L hf
    (tapeBits_none (by omega)) fun c hc => by
      rw [tapeBits_at hc]
      exact Option.some_ne_none _
  have hlist : readIndexBits (tapeBits L v) fuel 0 = lowBits L v := by
    refine List.ext_getElem (by rw [hspec.1, length_lowBits]) fun i hi _ => ?_
    have hiL : i < L := hspec.1 ▸ hi
    have hg := hspec.2 i hiL
    rw [tapeBits_at hiL, List.getD_eq_getElem _ _ hi] at hg
    simp only [lowBits, List.getElem_map, List.getElem_range]
    exact Option.some.inj hg.symm
  rw [hlist, lsbValue_lowBits hv]

private theorem testBit_top_of_pos {v : ℕ} (hv : 0 < v) :
    v.testBit (v.bits.length - 1) = true := by
  rw [Nat.size_eq_bits_len]
  have hpos : 0 < Nat.size v := Nat.size_pos.mpr hv
  have hlt : v < 2 ^ Nat.size v := Nat.lt_size_self v
  have hmod : v = v % 2 ^ (Nat.size v - 1) +
      (v.testBit (Nat.size v - 1)).toNat * 2 ^ (Nat.size v - 1) := by
    have heq := @Nat.mod_pow_succ v 2 (Nat.size v - 1)
    rw [Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hlt, ← Nat.toNat_testBit,
      Nat.mul_comm (2 ^ (Nat.size v - 1))] at heq
    exact heq
  by_contra hf
  have hf' : v.testBit (Nat.size v - 1) = false := Bool.eq_false_iff.mpr hf
  rw [hf', Bool.toNat_false, zero_mul, add_zero] at hmod
  have hlt' : v < 2 ^ (Nat.size v - 1) := by
    conv_lhs => rw [hmod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hle : Nat.size v ≤ Nat.size v - 1 := Nat.size_le.mpr hlt'
  omega

private theorem testBit_ge_bits_length {v i : ℕ} (hi : v.bits.length ≤ i) :
    v.testBit i = false := by
  rw [Nat.size_eq_bits_len] at hi
  have hlt : v < 2 ^ i := (Nat.lt_size_self v).trans_le (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_lt_two_pow hlt

private def updateCmp (cmp : Ordering) (b₁ b₂ : Bool) : Ordering :=
  if b₁ = b₂ then cmp else if b₁ then .gt else .lt

private def foldCmp (u v : ℕ) : ℕ → Ordering
  | 0 => .eq
  | k + 1 => updateCmp (foldCmp u v k) (u.testBit k) (v.testBit k)

private theorem foldCmp_eq_compare (u v k : ℕ) :
    foldCmp u v k = Ord.compare (u % 2 ^ k) (v % 2 ^ k) := by
  induction k with
  | zero =>
    simp only [foldCmp, pow_zero, Nat.mod_one]
    rfl
  | succ k ih =>
    have hmod : ∀ x, x % 2 ^ (k + 1) = x % 2 ^ k + (x.testBit k).toNat * 2 ^ k := fun x => by
      rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm (2 ^ k), Nat.add_comm]
    rw [foldCmp, ih, hmod u, hmod v]
    have hu_lt : u % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hv_lt : v % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    cases u.testBit k <;> cases v.testBit k <;>
      simp only [updateCmp, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero, Ord.compare,
        compareOfLessAndEq] <;>
      split_ifs <;> first | rfl | omega

private def subBit (bu bn borrow : Bool) : Bool := bu ^^ bn ^^ borrow

private def subBorrow (bu bn borrow : Bool) : Bool :=
  (!bu && bn) || (!(bu ^^ bn) && borrow)

private def subAcc (u n : ℕ) : ℕ → ℕ × Bool
  | 0 => (0, false)
  | k + 1 =>
    let (val, bw) := subAcc u n k
    (val + (subBit (u.testBit k) (n.testBit k) bw).toNat * 2 ^ k,
      subBorrow (u.testBit k) (n.testBit k) bw)

private theorem subAcc_spec (u n k : ℕ) :
    (subAcc u n k).1 < 2 ^ k ∧
    (subAcc u n k).1 + n % 2 ^ k = u % 2 ^ k + (subAcc u n k).2.toNat * 2 ^ k ∧
    ∀ i < k, (subAcc u n k).1.testBit i =
      subBit (u.testBit i) (n.testBit i) (subAcc u n i).2 := by
  induction k with
  | zero =>
    refine ⟨by simp only [subAcc, pow_zero, Nat.zero_lt_one], ?_,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
    simp only [subAcc, pow_zero, Nat.mod_one, Bool.toNat_false, zero_mul, add_zero]
  | succ k ih =>
    obtain ⟨hlt, heq, hbit⟩ := ih
    dsimp only [subAcc]
    have hstep : ∀ bu bn bw : Bool,
        (subBit bu bn bw).toNat + bn.toNat + bw.toNat =
          bu.toNat + 2 * (subBorrow bu bn bw).toNat := by
      intro bu bn bw
      cases bu <;> cases bn <;> cases bw <;> rfl
    have hbit_k : ∀ (x : ℕ) (b : Bool), x < 2 ^ k →
        (x + b.toNat * 2 ^ k).testBit k = b ∧
        ∀ i < k, (x + b.toNat * 2 ^ k).testBit i = x.testBit i := by
      intro x b hx
      refine ⟨?_, fun i hi => ?_⟩
      · rw [Nat.add_comm, Nat.mul_comm _ (2 ^ k), Nat.testBit_two_pow_mul_add _ hx]
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self]
        cases b <;> rfl
      · rw [Nat.add_comm, Nat.mul_comm _ (2 ^ k), Nat.testBit_two_pow_mul_add _ hx]
        simp only [hi, ↓reduceIte]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h2 := (subBit (u.testBit k) (n.testBit k) (subAcc u n k).2).toNat_le
      rw [Nat.pow_succ']
      nlinarith
    · rw [@Nat.mod_pow_succ u 2 k, @Nat.mod_pow_succ n 2 k, Nat.pow_succ']
      simp only [← Nat.toNat_testBit]
      have hs := hstep (u.testBit k) (n.testBit k) (subAcc u n k).2
      nlinarith
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
      · rw [(hbit_k _ _ hlt).2 i hik, hbit i hik]
      · exact (hbit_k _ _ hlt).1

private theorem subAcc_eq_sub {u n W : ℕ} (hu : u < 2 ^ W) (hn : n ≤ u) :
    (subAcc u n W).1 = u - n := by
  obtain ⟨hlt, heq, _⟩ := subAcc_spec u n W
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (lt_of_le_of_lt hn hu)] at heq
  have hbw : (subAcc u n W).2 = false := by
    by_contra h
    have ht : (subAcc u n W).2 = true := Bool.eq_true_of_not_eq_false h
    rw [ht, Bool.toNat_true, one_mul] at heq
    omega
  rw [hbw, Bool.toNat_false, zero_mul, add_zero] at heq
  omega

private theorem subAcc_testBit_lt {u n k i : ℕ} (hi : i < k) :
    (subAcc u n k).1.testBit i = (subAcc u n (i + 1)).1.testBit i := by
  rw [(subAcc_spec u n k).2.2 i hi, (subAcc_spec u n (i + 1)).2.2 i (Nat.lt_succ_self i)]

private def incAcc (v : ℕ) : ℕ → ℕ × Bool
  | 0 => (0, true)
  | k + 1 =>
    let (val, c) := incAcc v k
    (val + (v.testBit k ^^ c).toNat * 2 ^ k, v.testBit k && c)

private theorem incAcc_spec (v k : ℕ) :
    (incAcc v k).1 < 2 ^ k ∧
    (incAcc v k).1 + (incAcc v k).2.toNat * 2 ^ k = v % 2 ^ k + 1 := by
  induction k with
  | zero => simp only [incAcc, pow_zero, Nat.zero_lt_one, Bool.toNat_true, one_mul,
      Nat.mod_one, zero_add, and_self]
  | succ k ih =>
    obtain ⟨hlt, heq⟩ := ih
    dsimp only [incAcc]
    have hstep : ∀ b c : Bool, (b ^^ c).toNat + 2 * (b && c).toNat = b.toNat + c.toNat := by
      intro b c
      cases b <;> cases c <;> rfl
    have hb2 := (v.testBit k ^^ (incAcc v k).2).toNat_le
    refine ⟨?_, ?_⟩
    · rw [Nat.pow_succ']
      nlinarith
    · rw [@Nat.mod_pow_succ v 2 k, Nat.pow_succ']
      simp only [← Nat.toNat_testBit]
      have hs := hstep (v.testBit k) (incAcc v k).2
      nlinarith

private theorem incAcc_testBit {v k i : ℕ} (hi : i < k) :
    (incAcc v k).1.testBit i = (v.testBit i ^^ (incAcc v i).2) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    dsimp only [incAcc]
    have hlt := (incAcc_spec v k).1
    rw [Nat.add_comm, Nat.mul_comm _ (2 ^ k), Nat.testBit_two_pow_mul_add _ hlt]
    split_ifs with hik
    · exact ih hik
    · obtain rfl : i = k := by omega
      simp only [Nat.sub_self]
      cases (v.testBit i ^^ (incAcc v i).2) <;> rfl

private theorem incAcc_eq_succ {v W : ℕ} (hv : v + 1 < 2 ^ W) :
    (incAcc v W).1 = v + 1 := by
  obtain ⟨hlt, heq⟩ := incAcc_spec v W
  rw [Nat.mod_eq_of_lt (by omega)] at heq
  have hc : (incAcc v W).2 = false := by
    by_contra h
    have ht : (incAcc v W).2 = true := Bool.eq_true_of_not_eq_false h
    rw [ht, Bool.toNat_true, one_mul] at heq
    omega
  rw [hc, Bool.toNat_false, zero_mul, add_zero] at heq
  exact heq

private def wordTape (w : List Bool) (z : ℤ) : Option Bool :=
  if 1 ≤ z ∧ z ≤ w.length then w[(z - 1).toNat]? else none

private theorem wordTape_nil : wordTape [] = fun _ => none := by
  funext z
  simp only [wordTape, List.length_nil, Nat.cast_zero]
  rw [ite_eq_right_iff]
  intro h
  omega

private theorem wordTape_at {w : List Bool} {i : ℕ} (hi : i < w.length) :
    wordTape w (1 + i : ℤ) = some w[i] := by
  have h1 : 1 ≤ (1 + (i : ℤ)) ∧ (1 + (i : ℤ)) ≤ (w.length : ℤ) := by omega
  have h2 : (1 + (i : ℤ) - 1).toNat = i := by omega
  simp only [wordTape, h1, h2, and_self, ↓reduceIte, List.getElem?_eq_getElem hi]

private theorem wordTape_none {w : List Bool} {z : ℤ} (hz : ¬ (1 ≤ z ∧ z ≤ w.length)) :
    wordTape w z = none :=
  ite_eq_right_iff.mpr fun h => absurd h hz

private theorem wordTape_update_append (w : List Bool) (b : Bool) :
    Function.update (wordTape w) (1 + (w.length : ℤ)) (some b) = wordTape (w ++ [b]) := by
  funext z
  by_cases hz : z = 1 + (w.length : ℤ)
  · subst hz
    rw [Function.update_self, wordTape_at (w := w ++ [b]) (i := w.length) (by simp),
      List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_singleton]
  · rw [Function.update_of_ne hz, wordTape, wordTape]
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    by_cases h1 : 1 ≤ z ∧ z ≤ (w.length : ℤ)
    · have h2 : 1 ≤ z ∧ z ≤ (w.length : ℤ) + 1 := ⟨h1.1, by omega⟩
      have hidx : (z - 1).toNat < w.length := by omega
      simp only [h1, h2, and_self, ↓reduceIte, List.getElem?_append_left hidx]
    · have h2 : ¬ (1 ≤ z ∧ z ≤ (w.length : ℤ) + 1) := by omega
      simp only [h1, h2, ↓reduceIte]

private def bndTape (z : ℤ) : Option Bool :=
  if z = 0 then some false else none

private def simTapeBnd (len : ℕ) (z : ℤ) : Option Bool :=
  if z = 0 then some false else if z = (len + 1 : ℤ) then some true else none

private theorem simTapeBnd_zero (len : ℕ) : simTapeBnd len 0 = some false := by
  simp only [simTapeBnd, ↓reduceIte]

private theorem simTapeBnd_inner {len : ℕ} {z : ℤ} (h1 : 1 ≤ z) (h2 : z ≤ len) :
    simTapeBnd len z = none := by
  simp only [simTapeBnd, show z ≠ 0 by omega, show z ≠ (len + 1 : ℤ) by omega, ↓reduceIte]

/-! ### Machine state definitions and transition table -/

private inductive ArgSrc where
  | const0
  | const1
  | const2
  | tapeN
  | tapeU
  | tapeG
  | tapeJ
  | tapeU'
  deriving DecidableEq

private instance : Finite ArgSrc :=
  Finite.of_equiv (Fin 8)
    { toFun := ![.const0, .const1, .const2, .tapeN, .tapeU, .tapeG, .tapeJ, .tapeU']
      invFun
        | .const0 => 0
        | .const1 => 1
        | .const2 => 2
        | .tapeN => 3
        | .tapeU => 4
        | .tapeG => 5
        | .tapeJ => 6
        | .tapeU' => 7
      left_inv := by
        intro x
        fin_cases x <;> rfl
      right_inv := by
        intro x
        cases x <;> rfl }

private inductive DCLCont (d : ℕ) where
  | afterOutput
  | afterKind (r' : Fin d) (neg : Bool) (kind : Fin 3)
  | afterEdge (isUniv : Bool) (r' : Fin d) (neg : Bool)

private instance (d : ℕ) : Finite (DCLCont d) :=
  Finite.of_equiv (Unit ⊕ (Fin d × Bool × Fin 3) ⊕ (Bool × Fin d × Bool))
    { toFun
        | .inl () => .afterOutput
        | .inr (.inl ⟨r', neg, k⟩) => .afterKind r' neg k
        | .inr (.inr ⟨u, r', neg⟩) => .afterEdge u r' neg
      invFun
        | .afterOutput => .inl ()
        | .afterKind r' neg k => .inr (.inl ⟨r', neg, k⟩)
        | .afterEdge u r' neg => .inr (.inr ⟨u, r', neg⟩)
      left_inv := by rintro (_ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl
      right_inv := by
        intro x
        cases x <;> rfl }

private structure DCLCall (d : ℕ) where
  isUniv : Bool
  tag : Fin 3
  a0 : ArgSrc
  a1 : ArgSrc
  a2 : ArgSrc
  cont : DCLCont d

private instance (d : ℕ) : Finite (DCLCall d) :=
  Finite.of_equiv (Bool × Fin 3 × ArgSrc × ArgSrc × ArgSrc × DCLCont d)
    { toFun := fun ⟨u, t, a0, a1, a2, c⟩ => ⟨u, t, a0, a1, a2, c⟩
      invFun := fun ⟨u, t, a0, a1, a2, c⟩ => ⟨u, t, a0, a1, a2, c⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

private inductive FindMaxSt where
  | checkZero
  | checkOne (bFirst : Bool)
  | dblWrite
  | dblCheck
  | bsInit
  | bsSet
  | bsTest
  | copyOut
  | eraseBack

private instance : Finite FindMaxSt :=
  Finite.of_equiv (Bool ⊕ Fin 8)
    { toFun
        | .inl b => .checkOne b
        | .inr 0 => .checkZero
        | .inr 1 => .dblWrite
        | .inr 2 => .dblCheck
        | .inr 3 => .bsInit
        | .inr 4 => .bsSet
        | .inr 5 => .bsTest
        | .inr 6 => .copyOut
        | .inr 7 => .eraseBack
      invFun
        | .checkOne b => .inl b
        | .checkZero => .inr 0
        | .dblWrite => .inr 1
        | .dblCheck => .inr 2
        | .bsInit => .inr 3
        | .bsSet => .inr 4
        | .bsTest => .inr 5
        | .copyOut => .inr 6
        | .eraseBack => .inr 7
      left_inv := by
        rintro (_ | x)
        · rfl
        · fin_cases x <;> rfl
      right_inv := by
        intro x
        cases x <;> rfl }

private inductive InitWNSt (Kw Cw : ℕ) where
  | mul (r : Fin Kw)
  | const (c : Fin Cw)
  | rewSc0
  | rewSc
  | rewW0
  | rewW
  | copyN
  | padN
  | eraseSc0
  | eraseSc
  | rewNW
  | incN (carry : Bool)
  | rewEnd

private instance (Kw Cw : ℕ) : Finite (InitWNSt Kw Cw) :=
  Finite.of_equiv (Fin Kw ⊕ Fin Cw ⊕ Bool ⊕ Fin 10)
    { toFun
        | .inl r => .mul r
        | .inr (.inl c) => .const c
        | .inr (.inr (.inl b)) => .incN b
        | .inr (.inr (.inr 0)) => .rewSc0
        | .inr (.inr (.inr 1)) => .rewSc
        | .inr (.inr (.inr 2)) => .rewW0
        | .inr (.inr (.inr 3)) => .rewW
        | .inr (.inr (.inr 4)) => .copyN
        | .inr (.inr (.inr 5)) => .padN
        | .inr (.inr (.inr 6)) => .eraseSc0
        | .inr (.inr (.inr 7)) => .eraseSc
        | .inr (.inr (.inr 8)) => .rewNW
        | .inr (.inr (.inr 9)) => .rewEnd
      invFun
        | .mul r => .inl r
        | .const c => .inr (.inl c)
        | .incN b => .inr (.inr (.inl b))
        | .rewSc0 => .inr (.inr (.inr 0))
        | .rewSc => .inr (.inr (.inr 1))
        | .rewW0 => .inr (.inr (.inr 2))
        | .rewW => .inr (.inr (.inr 3))
        | .copyN => .inr (.inr (.inr 4))
        | .padN => .inr (.inr (.inr 5))
        | .eraseSc0 => .inr (.inr (.inr 6))
        | .eraseSc => .inr (.inr (.inr 7))
        | .rewNW => .inr (.inr (.inr 8))
        | .rewEnd => .inr (.inr (.inr 9))
      left_inv := by
        rintro (r | c | b | x)
        · rfl
        · rfl
        · rfl
        · fin_cases x <;> rfl
      right_inv := by
        intro x
        cases x <;> rfl }

private inductive EvalSt (d : ℕ) where
  | guessOutFwd
  | guessOutRew
  | checkInput (r : Fin (d + 1)) (neg : Bool)
  | cmpFwd (r : Fin (d + 1)) (neg : Bool) (cmp : Ordering)
  | cmpRew (r : Fin (d + 1)) (neg : Bool) (cmp : Ordering)
  | copyIdx (r : Fin (d + 1)) (neg : Bool)
  | readIdx (neg : Bool)
  | subFwd (r' : Fin d) (neg : Bool) (borrow : Bool)
  | subRew (r' : Fin d) (neg : Bool)
  | guessNotFwd (r' : Fin d) (neg : Bool)
  | guessNotRew (r' : Fin d) (neg : Bool)
  | moveU'ToUFwd (r : Fin (d + 1)) (neg : Bool)
  | moveU'ToURew (r : Fin (d + 1)) (neg : Bool)
  | guessJFwd (isUniv : Bool) (r' : Fin d) (neg : Bool)
  | guessJRew (isUniv : Bool) (r' : Fin d) (neg : Bool)
  | guessU'Fwd (isUniv : Bool) (r' : Fin d) (neg : Bool)
  | guessU'Rew (isUniv : Bool) (r' : Fin d) (neg : Bool)
  | eraseGJ1Fwd (r' : Fin d) (neg : Bool)
  | eraseGJ1Rew (r' : Fin d) (neg : Bool)
  | eraseGJ2Fwd (r' : Fin d) (neg : Bool)
  | eraseGJ2Rew (r' : Fin d) (neg : Bool)
  | acc
  | rej

private instance (d : ℕ) : Finite (EvalSt d) :=
  let key : EvalSt d → Fin 23 × Option (Fin (d + 1)) × Option (Fin d) × Bool × Bool × Ordering :=
    fun
      | .guessOutFwd => (0, none, none, false, false, .eq)
      | .guessOutRew => (1, none, none, false, false, .eq)
      | .checkInput r neg => (2, some r, none, neg, false, .eq)
      | .cmpFwd r neg c => (3, some r, none, neg, false, c)
      | .cmpRew r neg c => (4, some r, none, neg, false, c)
      | .copyIdx r neg => (5, some r, none, neg, false, .eq)
      | .readIdx neg => (6, none, none, neg, false, .eq)
      | .subFwd r' neg b => (7, none, some r', neg, b, .eq)
      | .subRew r' neg => (8, none, some r', neg, false, .eq)
      | .guessNotFwd r' neg => (9, none, some r', neg, false, .eq)
      | .guessNotRew r' neg => (10, none, some r', neg, false, .eq)
      | .moveU'ToUFwd r neg => (11, some r, none, neg, false, .eq)
      | .moveU'ToURew r neg => (12, some r, none, neg, false, .eq)
      | .guessJFwd u r' neg => (13, none, some r', neg, u, .eq)
      | .guessJRew u r' neg => (14, none, some r', neg, u, .eq)
      | .guessU'Fwd u r' neg => (15, none, some r', neg, u, .eq)
      | .guessU'Rew u r' neg => (16, none, some r', neg, u, .eq)
      | .eraseGJ1Fwd r' neg => (17, none, some r', neg, false, .eq)
      | .eraseGJ1Rew r' neg => (18, none, some r', neg, false, .eq)
      | .eraseGJ2Fwd r' neg => (19, none, some r', neg, false, .eq)
      | .eraseGJ2Rew r' neg => (20, none, some r', neg, false, .eq)
      | .acc => (21, none, none, false, false, .eq)
      | .rej => (22, none, none, false, false, .eq)
  Finite.of_injective key fun a b h => by cases a <;> cases b <;> simp_all [key]

private inductive DCLPhase (kTM : ℕ) (StateTM : Type) where
  | initBnd
  | fieldStart (idx : Fin 5)
  | emitConst (idx : Fin 5) (val : Fin 3) (pos : Fin 6)
  | copyToSc (idx : Fin 5) (src : ArgSrc)
  | stripSc (idx : Fin 5) (src : ArgSrc)
  | rewSc (idx : Fin 5) (src : ArgSrc)
  | emitSc (idx : Fin 5)
  | emitScBit (idx : Fin 5) (b : Bool)
  | eraseSc (idx : Fin 5)
  | finishIn
  | rewIn
  | startTM
  | sim (q : StateTM) (out : Bool)
  | markLast (out : Bool)
  | cleanInR (out : Bool)
  | cleanInL (out : Bool)
  | cleanW1 (out : Bool) (i : Fin kTM)
  | cleanW2 (out : Bool) (i : Fin kTM)
  | cleanW3 (out : Bool) (i : Fin kTM)
  | cleanW4 (out : Bool) (i : Fin kTM)

private instance (kTM : ℕ) (StateTM : Type) [Finite StateTM] :
    Finite (DCLPhase kTM StateTM) :=
  let key : DCLPhase kTM StateTM →
      Fin 20 × Fin 5 × Fin 3 × Fin 6 × ArgSrc × Bool × Option StateTM × Option (Fin kTM) :=
    fun
      | .initBnd => (0, 0, 0, 0, .const0, false, none, none)
      | .fieldStart i => (1, i, 0, 0, .const0, false, none, none)
      | .emitConst i v p => (2, i, v, p, .const0, false, none, none)
      | .copyToSc i s => (3, i, 0, 0, s, false, none, none)
      | .stripSc i s => (4, i, 0, 0, s, false, none, none)
      | .rewSc i s => (5, i, 0, 0, s, false, none, none)
      | .emitSc i => (6, i, 0, 0, .const0, false, none, none)
      | .emitScBit i b => (7, i, 0, 0, .const0, b, none, none)
      | .eraseSc i => (8, i, 0, 0, .const0, false, none, none)
      | .finishIn => (9, 0, 0, 0, .const0, false, none, none)
      | .rewIn => (10, 0, 0, 0, .const0, false, none, none)
      | .startTM => (11, 0, 0, 0, .const0, false, none, none)
      | .sim q o => (12, 0, 0, 0, .const0, o, some q, none)
      | .markLast o => (13, 0, 0, 0, .const0, o, none, none)
      | .cleanInR o => (14, 0, 0, 0, .const0, o, none, none)
      | .cleanInL o => (15, 0, 0, 0, .const0, o, none, none)
      | .cleanW1 o i => (16, 0, 0, 0, .const0, o, none, some i)
      | .cleanW2 o i => (17, 0, 0, 0, .const0, o, none, some i)
      | .cleanW3 o i => (18, 0, 0, 0, .const0, o, none, some i)
      | .cleanW4 o i => (19, 0, 0, 0, .const0, o, none, some i)
  Finite.of_injective key fun a b h => by cases a <;> cases b <;> simp_all [key]

private abbrev AC0State (Kw Cw d kTM : ℕ) (StateTM : Type) : Type :=
  FindMaxSt ⊕ InitWNSt Kw Cw ⊕ EvalSt d ⊕ (DCLCall d × DCLPhase kTM StateTM)

private def constEmitList (delim : Bool) (v : Fin 3) : List Bool :=
  match delim, v with
  | false, 0 => []
  | false, 1 => [true]
  | false, 2 => [false, true]
  | true, 0 => [false]
  | true, 1 => [true, true, false]
  | true, 2 => [true, false, true, true, false]

private theorem constEmitList_eq (delim : Bool) (v : Fin 3) :
    constEmitList delim v = if delim then delimit v.val.bits else v.val.bits := by
  fin_cases v <;> cases delim <;> rfl

private theorem length_constEmitList_le (delim : Bool) (v : Fin 3) :
    (constEmitList delim v).length ≤ 5 := by
  fin_cases v <;> cases delim <;> decide

private def callFieldSrc {d : ℕ} (call : DCLCall d) (idx : Fin 5) : ArgSrc :=
  match idx with
  | 0 => match call.tag with | 0 => .const0 | 1 => .const1 | 2 => .const2
  | 1 => .tapeN
  | 2 => call.a0
  | 3 => call.a1
  | 4 => call.a2

private def ac0Kind {Kw Cw d kTM : ℕ} {StateTM : Type} :
    AC0State Kw Cw d kTM StateTM → AltStateKind
  | .inl _ => .existential
  | .inr (.inl _) => .existential
  | .inr (.inr (.inl .acc)) => .accept
  | .inr (.inr (.inl .rej)) => .reject
  | .inr (.inr (.inl (.guessJFwd true _ _))) => .universal
  | .inr (.inr (.inl (.guessJRew true _ _))) => .universal
  | .inr (.inr (.inl (.guessU'Fwd true _ _))) => .universal
  | .inr (.inr (.inl (.guessU'Rew true _ _))) => .universal
  | .inr (.inr (.inl _)) => .existential
  | .inr (.inr (.inr (call, _))) => if call.isUniv then .universal else .existential

private def ac0ReturnCont {Kw Cw d kTM : ℕ} {StateTM : Type} (out : Bool) :
    DCLCont d → AC0State Kw Cw d kTM StateTM
  | .afterOutput =>
    if out then .inr (.inr (.inl (.moveU'ToUFwd ⟨d, Nat.lt_succ_self d⟩ false)))
    else .inr (.inr (.inl .rej))
  | .afterKind r' neg 0 =>
    if out then .inr (.inr (.inl (.guessNotFwd r' neg)))
    else .inr (.inr (.inr (⟨false, 1, .tapeG, .const1, .const0, .afterKind r' neg 1⟩, .initBnd)))
  | .afterKind r' neg 1 =>
    if out then .inr (.inr (.inl (.guessJFwd (!neg) r' neg)))
    else .inr (.inr (.inr (⟨false, 1, .tapeG, .const2, .const0, .afterKind r' neg 2⟩, .initBnd)))
  | .afterKind r' neg 2 =>
    if out then .inr (.inr (.inl (.guessJFwd neg r' neg)))
    else .inr (.inr (.inl .rej))
  | .afterEdge isUniv r' neg =>
    if out then .inr (.inr (.inl (.eraseGJ1Fwd r' neg)))
    else if isUniv then .inr (.inr (.inl .acc)) else .inr (.inr (.inl .rej))

private def findMaxAct {Kw Cw d kTM : ℕ} {StateTM : Type} (b0 b10 b11 : Bool) (Kwpos : 0 < Kw)
    (_Cwpos : 0 < Cw) (q : FindMaxSt) (ib is sc : Option Bool) :
    TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
  match q with
  | .checkZero =>
    match ib with
    | none => { next := .inr (.inr (.inl (if b0 then .acc else .rej))) }
    | some bFirst => { next := .inl (.checkOne bFirst), iWrite := some (some true) }
  | .checkOne bFirst =>
    match ib with
    | none =>
      { next := .inr (.inr (.inl (if (if bFirst then b11 else b10) then .acc else .rej))) }
    | some _ => { next := .inl .dblWrite, iWrite := some (some false), iDir := 1 }
  | .dblWrite => { next := .inl .dblCheck, iWrite := some (some true) }
  | .dblCheck =>
    match ib with
    | some _ => { next := .inl .dblWrite, iWrite := some (some false), iDir := 1 }
    | none => { next := .inl .bsInit, iWrite := some none, iDir := -1 }
  | .bsInit => { next := .inl .bsSet, iWrite := some (some true), iDir := -1 }
  | .bsSet =>
    match is with
    | some _ => { next := .inl .bsTest, iWrite := some (some true) }
    | none => { next := .inl .copyOut, iDir := 1 }
  | .bsTest => { next := .inl .bsSet, iWrite := some (some ib.isSome), iDir := -1 }
  | .copyOut =>
    match is with
    | some bit => { next := .inl .copyOut, iDir := 1, wSc := some (some bit), dSc := 1 }
    | none => { next := .inl .eraseBack, iDir := -1, dSc := -1 }
  | .eraseBack =>
    match sc with
    | some _ => { next := .inl .eraseBack, iWrite := some none, iDir := -1, dSc := -1 }
    | none => { next := .inr (.inl (.mul ⟨0, Kwpos⟩)), iDir := 1, dSc := 1 }

private def initWNAct {Kw Cw d kTM : ℕ} {StateTM : Type} (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (q : InitWNSt Kw Cw) (wW wN wSc : Option Bool) :
    TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
  match q with
  | .mul r =>
    match wSc with
    | some _ =>
      if hr : r.val + 1 < Kw then
        { next := .inr (.inl (.mul ⟨r.val + 1, hr⟩)), wW := some (some false), dW := 1 }
      else
        { next := .inr (.inl (.mul ⟨0, Kwpos⟩)), wW := some (some false), dW := 1, dSc := 1 }
    | none => { next := .inr (.inl (.const ⟨0, Cwpos⟩)) }
  | .const c =>
    if hc : c.val + 1 < Cw then
      { next := .inr (.inl (.const ⟨c.val + 1, hc⟩)), wW := some (some false), dW := 1 }
    else
      { next := .inr (.inl .rewSc0), wW := some (some false), dW := 1 }
  | .rewSc0 => { next := .inr (.inl .rewSc), dSc := -1 }
  | .rewSc =>
    match wSc with
    | some _ => { next := .inr (.inl .rewSc), dSc := -1 }
    | none => { next := .inr (.inl .rewW0), dSc := 1 }
  | .rewW0 => { next := .inr (.inl .rewW), dW := -1 }
  | .rewW =>
    match wW with
    | some _ => { next := .inr (.inl .rewW), dW := -1 }
    | none => { next := .inr (.inl .copyN), dW := 1 }
  | .copyN =>
    match wSc with
    | some bit => { next := .inr (.inl .copyN), wN := some (some bit), dN := 1, dW := 1, dSc := 1 }
    | none => { next := .inr (.inl .padN) }
  | .padN =>
    match wW with
    | some _ => { next := .inr (.inl .padN), wN := some (some false), dN := 1, dW := 1 }
    | none => { next := .inr (.inl .eraseSc0), dN := -1, dW := -1, dSc := -1 }
  | .eraseSc0 => { next := .inr (.inl .eraseSc) }
  | .eraseSc =>
    match wSc with
    | some _ => { next := .inr (.inl .eraseSc), wSc := some none, dSc := -1 }
    | none => { next := .inr (.inl .rewNW), dSc := 1 }
  | .rewNW =>
    match wW with
    | some _ => { next := .inr (.inl .rewNW), dN := -1, dW := -1 }
    | none => { next := .inr (.inl (.incN true)), dN := 1, dW := 1 }
  | .incN carry =>
    match wW with
    | some _ =>
      let bit := wN.getD false
      { next := .inr (.inl (.incN (bit && carry))),
        wN := some (some (bit ^^ carry)), dN := 1, dW := 1 }
    | none => { next := .inr (.inl .rewEnd), dN := -1, dW := -1 }
  | .rewEnd =>
    match wW with
    | some _ => { next := .inr (.inl .rewEnd), dN := -1, dW := -1 }
    | none => { next := .inr (.inr (.inl .guessOutFwd)), dN := 1, dW := 1 }

private def evalAct {Kw Cw d kTM : ℕ} {StateTM : Type} (q : EvalSt d) (ib : Option Bool)
    (wN wW wU wU' : Option Bool) (b : Bool) : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
  match q with
  | .guessOutFwd =>
    match wW with
    | some _ => { next := .inr (.inr (.inl .guessOutFwd)), wU' := some (some b), dW := 1, dU' := 1 }
    | none => { next := .inr (.inr (.inl .guessOutRew)), dW := -1, dU' := -1 }
  | .guessOutRew =>
    match wW with
    | some _ => { next := .inr (.inr (.inl .guessOutRew)), dW := -1, dU' := -1 }
    | none =>
      { next := .inr (.inr (.inr (⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩, .initBnd))),
        dW := 1, dU' := 1 }
  | .checkInput r neg => { next := .inr (.inr (.inl (.cmpFwd r neg .eq))) }
  | .cmpFwd r neg cmp =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.cmpFwd r neg (updateCmp cmp (wU.getD false) (wN.getD false))))),
        dW := 1, dU := 1, dN := 1 }
    | none => { next := .inr (.inr (.inl (.cmpRew r neg cmp))), dW := -1, dU := -1, dN := -1 }
  | .cmpRew r neg cmp =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.cmpRew r neg cmp))), dW := -1, dU := -1, dN := -1 }
    | none =>
      if cmp = .lt then
        { next := .inr (.inr (.inl (.copyIdx r neg))), dW := 1, dU := 1, dN := 1 }
      else if hr : r.val = 0 then
        { next := .inr (.inr (.inl .rej)), dW := 1, dU := 1, dN := 1 }
      else
        { next := .inr (.inr (.inl (.subFwd ⟨r.val - 1, by omega⟩ neg false))),
          dW := 1, dU := 1, dN := 1 }
  | .copyIdx r neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.copyIdx r neg))),
        iWrite := some wU, iDir := 1, dW := 1, dU := 1 }
    | none => { next := .inr (.inr (.inl (.readIdx neg))) }
  | .readIdx neg =>
    match ib with
    | some bit => { next := .inr (.inr (.inl (if bit == !neg then .acc else .rej))) }
    | none => { next := .inr (.inr (.inl .rej)) }
  | .subFwd r' neg bw =>
    match wW with
    | some _ =>
      let bu := wU.getD false
      let bn := wN.getD false
      { next := .inr (.inr (.inl (.subFwd r' neg (subBorrow bu bn bw)))),
        wG := some (some (subBit bu bn bw)), dW := 1, dU := 1, dN := 1, dG := 1 }
    | none =>
      { next := .inr (.inr (.inl (.subRew r' neg))), dW := -1, dU := -1, dN := -1, dG := -1 }
  | .subRew r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.subRew r' neg))), dW := -1, dU := -1, dN := -1, dG := -1 }
    | none =>
      { next := .inr (.inr (.inr
          (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))),
        dW := 1, dU := 1, dN := 1, dG := 1 }
  | .guessNotFwd r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.guessNotFwd r' neg))),
        wU' := some (some b), dW := 1, dU' := 1 }
    | none => { next := .inr (.inr (.inl (.guessNotRew r' neg))), dW := -1, dU' := -1 }
  | .guessNotRew r' neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.guessNotRew r' neg))), dW := -1, dU' := -1 }
    | none =>
      { next := .inr (.inr (.inr (⟨false, 2, .tapeG, .const0, .tapeU', .afterEdge false r' (!neg)⟩,
          .initBnd))),
        dW := 1, dU' := 1 }
  | .moveU'ToUFwd r neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.moveU'ToUFwd r neg))),
        wU := some wU', wU' := some none, dW := 1, dU := 1, dU' := 1 }
    | none => { next := .inr (.inr (.inl (.moveU'ToURew r neg))), dW := -1, dU := -1, dU' := -1 }
  | .moveU'ToURew r neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.moveU'ToURew r neg))), dW := -1, dU := -1, dU' := -1 }
    | none => { next := .inr (.inr (.inl (.checkInput r neg))), dW := 1, dU := 1, dU' := 1 }
  | .guessJFwd isUniv r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.guessJFwd isUniv r' neg))),
        wJ := some (some b), dW := 1, dJ := 1 }
    | none => { next := .inr (.inr (.inl (.guessJRew isUniv r' neg))), dW := -1, dJ := -1 }
  | .guessJRew isUniv r' neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.guessJRew isUniv r' neg))), dW := -1, dJ := -1 }
    | none => { next := .inr (.inr (.inl (.guessU'Fwd isUniv r' neg))), dW := 1, dJ := 1 }
  | .guessU'Fwd isUniv r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.guessU'Fwd isUniv r' neg))),
        wU' := some (some b), dW := 1, dU' := 1 }
    | none => { next := .inr (.inr (.inl (.guessU'Rew isUniv r' neg))), dW := -1, dU' := -1 }
  | .guessU'Rew isUniv r' neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.guessU'Rew isUniv r' neg))), dW := -1, dU' := -1 }
    | none =>
      { next := .inr (.inr (.inr (⟨isUniv, 2, .tapeG, .tapeJ, .tapeU', .afterEdge isUniv r' neg⟩,
          .initBnd))),
        dW := 1, dU' := 1 }
  | .eraseGJ1Fwd r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.eraseGJ1Fwd r' neg))), wG := some none, dW := 1, dG := 1 }
    | none => { next := .inr (.inr (.inl (.eraseGJ1Rew r' neg))), dW := -1, dG := -1 }
  | .eraseGJ1Rew r' neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.eraseGJ1Rew r' neg))), dW := -1, dG := -1 }
    | none => { next := .inr (.inr (.inl (.eraseGJ2Fwd r' neg))), dW := 1, dG := 1 }
  | .eraseGJ2Fwd r' neg =>
    match wW with
    | some _ =>
      { next := .inr (.inr (.inl (.eraseGJ2Fwd r' neg))), wJ := some none, dW := 1, dJ := 1 }
    | none => { next := .inr (.inr (.inl (.eraseGJ2Rew r' neg))), dW := -1, dJ := -1 }
  | .eraseGJ2Rew r' neg =>
    match wW with
    | some _ => { next := .inr (.inr (.inl (.eraseGJ2Rew r' neg))), dW := -1, dJ := -1 }
    | none => { next := .inr (.inr (.inl (.moveU'ToUFwd r'.castSucc neg))), dW := 1, dJ := 1 }
  | .acc => { next := .inr (.inr (.inl .acc)) }
  | .rej => { next := .inr (.inr (.inl .rej)) }

private def readArgSrc {kTM : ℕ} (ws : Fin (9 + 2 * kTM) → Option Bool) : ArgSrc → Option Bool
  | .tapeN => ws (tN kTM)
  | .tapeU => ws (tU kTM)
  | .tapeG => ws (tG kTM)
  | .tapeJ => ws (tJ kTM)
  | .tapeU' => ws (tU' kTM)
  | _ => none

private def dirArgSrc {kTM : ℕ} {State : Type} (src : ArgSrc) (d : SignType)
    (a : TapeAct kTM State) : TapeAct kTM State :=
  match src with
  | .tapeN => { a with dN := d }
  | .tapeU => { a with dU := d }
  | .tapeG => { a with dG := d }
  | .tapeJ => { a with dJ := d }
  | .tapeU' => { a with dU' := d }
  | _ => a

@[simp]
private theorem dirArgSrc_next {kTM : ℕ} {State : Type} (src : ArgSrc) (d : SignType)
    (a : TapeAct kTM State) : (dirArgSrc src d a).next = a.next := by
  cases src <;> rfl

private theorem constEmitList_lt_of_getElem?_eq_some (delim : Bool) (val : Fin 3)
    {pos : ℕ} {bit : Bool} (hget : (constEmitList delim val)[pos]? = some bit) :
    pos + 1 < 6 := by
  have hlen := length_constEmitList_le delim val
  have hlt : pos < (constEmitList delim val).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  omega

private def dclNextField {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) (idx : Fin 5) :
    AC0State Kw Cw d kTM StateTM :=
  if h : idx.val + 1 < 5 then .inr (.inr (.inr (call, .fieldStart ⟨idx.val + 1, h⟩)))
  else .inr (.inr (.inr (call, .finishIn)))

private theorem dclNextField_0 {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) :
    dclNextField (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) call 0 =
      .inr (.inr (.inr (call, .fieldStart 1))) := rfl

private theorem dclNextField_1 {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) :
    dclNextField (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) call 1 =
      .inr (.inr (.inr (call, .fieldStart 2))) := rfl

private theorem dclNextField_2 {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) :
    dclNextField (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) call 2 =
      .inr (.inr (.inr (call, .fieldStart 3))) := rfl

private theorem dclNextField_3 {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) :
    dclNextField (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) call 3 =
      .inr (.inr (.inr (call, .fieldStart 4))) := rfl

private theorem dclNextField_4 {Kw Cw d kTM : ℕ} {StateTM : Type} (call : DCLCall d) :
    dclNextField (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) call 4 =
      .inr (.inr (.inr (call, .finishIn))) := rfl

private noncomputable def dclFieldAct {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (ph : DCLPhase kTM StateTM)
    (ws : Fin (9 + 2 * kTM) → Option Bool) : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
  match ph with
  | .initBnd =>
    { next := .inr (.inr (.inr (call, .fieldStart 0))),
      wBnd := some (some false), dIn := 1, dBnd := 1 }
  | .fieldStart idx =>
    match callFieldSrc call idx with
    | .const0 => { next := .inr (.inr (.inr (call, .emitConst idx 0 0))) }
    | .const1 => { next := .inr (.inr (.inr (call, .emitConst idx 1 0))) }
    | .const2 => { next := .inr (.inr (.inr (call, .emitConst idx 2 0))) }
    | src => { next := .inr (.inr (.inr (call, .copyToSc idx src))) }
  | .emitConst idx val pos =>
    match hget : (constEmitList (decide (idx.val < 4)) val)[pos.val]? with
    | some bit =>
      { next := .inr (.inr (.inr (call, .emitConst idx val
          ⟨pos.val + 1, constEmitList_lt_of_getElem?_eq_some (decide (idx.val < 4)) val hget⟩))),
        wIn := some (some bit), dIn := 1, dBnd := 1 }
    | none => { next := dclNextField call idx }
  | .copyToSc idx src =>
    match ws (tW kTM) with
    | some _ =>
      dirArgSrc src 1
        { next := .inr (.inr (.inr (call, .copyToSc idx src))),
          wSc := some (readArgSrc ws src), dW := 1, dSc := 1 }
    | none =>
      dirArgSrc src (-1)
        { next := .inr (.inr (.inr (call, .stripSc idx src))), dW := -1, dSc := -1 }
  | .stripSc idx src =>
    match ws (tW kTM), ws (tSc kTM) with
    | some _, some false =>
      dirArgSrc src (-1)
        { next := .inr (.inr (.inr (call, .stripSc idx src))),
          wSc := some none, dW := -1, dSc := -1 }
    | _, _ => { next := .inr (.inr (.inr (call, .rewSc idx src))) }
  | .rewSc idx src =>
    match ws (tW kTM) with
    | some _ =>
      dirArgSrc src (-1) { next := .inr (.inr (.inr (call, .rewSc idx src))), dW := -1, dSc := -1 }
    | none => dirArgSrc src 1 { next := .inr (.inr (.inr (call, .emitSc idx))), dW := 1, dSc := 1 }
  | .emitSc idx =>
    match ws (tSc kTM) with
    | some bit =>
      if idx.val < 4 then
        { next := .inr (.inr (.inr (call, .emitScBit idx bit))),
          wIn := some (some true), dIn := 1, dBnd := 1 }
      else
        { next := .inr (.inr (.inr (call, .emitSc idx))),
          wIn := some (some bit), dIn := 1, dBnd := 1, dW := 1, dSc := 1 }
    | none =>
      if idx.val < 4 then
        { next := .inr (.inr (.inr (call, .eraseSc idx))),
          wIn := some (some false), dIn := 1, dBnd := 1, dW := -1, dSc := -1 }
      else
        { next := .inr (.inr (.inr (call, .eraseSc idx))), dW := -1, dSc := -1 }
  | .emitScBit idx bit =>
    { next := .inr (.inr (.inr (call, .emitSc idx))),
      wIn := some (some bit), dIn := 1, dBnd := 1, dW := 1, dSc := 1 }
  | .eraseSc idx =>
    match ws (tW kTM) with
    | some _ =>
      { next := .inr (.inr (.inr (call, .eraseSc idx))), wSc := some none, dW := -1, dSc := -1 }
    | none => { next := dclNextField call idx, dW := 1, dSc := 1 }
  | .finishIn =>
    { next := .inr (.inr (.inr (call, .rewIn))), wBnd := some (some true), dIn := -1, dBnd := -1 }
  | .rewIn =>
    if ws (tBnd kTM) = some false then
      { next := .inr (.inr (.inr (call, .startTM))), dIn := 1, dBnd := 1 }
    else
      { next := .inr (.inr (.inr (call, .rewIn))), dIn := -1, dBnd := -1 }
  | .startTM =>
    { next := .inr (.inr (.inr (call, .sim tm.q₀ false))), wVis := fun _ => some (some false) }
  | .sim q out =>
    let act := tm.tr q (ws (tIn kTM)) (fun i => ws (tWork i))
    let iDir : SignType :=
      if ws (tBnd kTM) = some false ∧ act.inputTape = -1 then 0
      else if ws (tBnd kTM) = some true ∧ act.inputTape = 1 then 0
      else act.inputTape
    let out' := act.output.getD out
    let nextPh : DCLPhase kTM StateTM :=
      match act.state with
      | some q' => .sim q' out'
      | none => .markLast out'
    { next := .inr (.inr (.inr (call, nextPh))),
      dIn := iDir,
      dBnd := iDir,
      wWork := fun i => (act.workTapes i).1,
      dWork := fun i => (act.workTapes i).2,
      wVis := fun i => if (ws (tVis i)).isSome then none else some (some true),
      dVis := fun i => (act.workTapes i).2 }
  | .markLast out =>
    { next := .inr (.inr (.inr (call, .cleanInR out))),
      wVis := fun i => if (ws (tVis i)).isSome then none else some (some true) }
  | .cleanInR out =>
    if ws (tBnd kTM) = some true then
      { next := .inr (.inr (.inr (call, .cleanInL out))), wBnd := some none, dIn := -1, dBnd := -1 }
    else
      { next := .inr (.inr (.inr (call, .cleanInR out))), dIn := 1, dBnd := 1 }
  | .cleanInL out =>
    if ws (tBnd kTM) = some false then
      if hk : 0 < kTM then
        { next := .inr (.inr (.inr (call, .cleanW1 out ⟨0, hk⟩))), wBnd := some none }
      else
        { next := ac0ReturnCont out call.cont, wBnd := some none }
    else
      { next := .inr (.inr (.inr (call, .cleanInL out))), wIn := some none, dIn := -1, dBnd := -1 }
  | .cleanW1 out i =>
    match ws (tVis i) with
    | some _ =>
      { next := .inr (.inr (.inr (call, .cleanW1 out i))),
        dWork := Function.update (fun _ => 0) i 1,
        dVis := Function.update (fun _ => 0) i 1 }
    | none =>
      { next := .inr (.inr (.inr (call, .cleanW2 out i))),
        dWork := Function.update (fun _ => 0) i (-1),
        dVis := Function.update (fun _ => 0) i (-1) }
  | .cleanW2 out i =>
    match ws (tVis i) with
    | some true =>
      { next := .inr (.inr (.inr (call, .cleanW2 out i))),
        wWork := Function.update (fun _ => none) i (some none),
        wVis := Function.update (fun _ => none) i (some none),
        dWork := Function.update (fun _ => 0) i (-1),
        dVis := Function.update (fun _ => 0) i (-1) }
    | _ =>
      { next := .inr (.inr (.inr (call, .cleanW3 out i))),
        wWork := Function.update (fun _ => none) i (some none),
        dWork := Function.update (fun _ => 0) i (-1),
        dVis := Function.update (fun _ => 0) i (-1) }
  | .cleanW3 out i =>
    match ws (tVis i) with
    | some true =>
      { next := .inr (.inr (.inr (call, .cleanW3 out i))),
        wWork := Function.update (fun _ => none) i (some none),
        dWork := Function.update (fun _ => 0) i (-1),
        dVis := Function.update (fun _ => 0) i (-1) }
    | _ =>
      { next := .inr (.inr (.inr (call, .cleanW4 out i))),
        dWork := Function.update (fun _ => 0) i 1,
        dVis := Function.update (fun _ => 0) i 1 }
  | .cleanW4 out i =>
    match ws (tVis i) with
    | some true =>
      { next := .inr (.inr (.inr (call, .cleanW4 out i))),
        wVis := Function.update (fun _ => none) i (some none),
        dWork := Function.update (fun _ => 0) i 1,
        dVis := Function.update (fun _ => 0) i 1 }
    | _ =>
      if hi : i.val + 1 < kTM then
        { next := .inr (.inr (.inr (call, .cleanW1 out ⟨i.val + 1, hi⟩))),
          wVis := Function.update (fun _ => none) i (some none) }
      else
        { next := ac0ReturnCont out call.cont,
          wVis := Function.update (fun _ => none) i (some none) }

private noncomputable def ac0Machine {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) :
    RandomAccessAltMachine (9 + 2 * kTM) (AC0State Kw Cw d kTM StateTM) where
  q₀ := .inl .checkZero
  kind := ac0Kind
  tr q ib is ws b :=
    let act : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
      match q with
      | .inl q' => findMaxAct b0 b10 b11 Kwpos Cwpos q' ib is (ws (tSc kTM))
      | .inr (.inl q') => initWNAct Kwpos Cwpos q' (ws (tW kTM)) (ws (tN kTM)) (ws (tSc kTM))
      | .inr (.inr (.inl q')) =>
        evalAct q' ib (ws (tN kTM)) (ws (tW kTM)) (ws (tU kTM)) (ws (tU' kTM)) b
      | .inr (.inr (.inr (call, ph))) => dclFieldAct tm call ph ws
    act.toAction is ws

private theorem ac0Machine_tr_dcl {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (call : DCLCall d) (ph : DCLPhase kTM StateTM) (ib is : Option Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) (b : Bool) :
    (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).tr (.inr (.inr (.inr (call, ph)))) ib is ws b =
      (dclFieldAct tm call ph ws).toAction is ws := rfl

private theorem dclFieldAct_initBnd {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call .initBnd ws =
      { next := .inr (.inr (.inr (call, .fieldStart 0))),
        wBnd := some (some false), dIn := 1, dBnd := 1 } := rfl

private theorem dclFieldAct_fieldStart {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.fieldStart idx) ws =
      match callFieldSrc call idx with
      | .const0 => { next := .inr (.inr (.inr (call, .emitConst idx 0 0))) }
      | .const1 => { next := .inr (.inr (.inr (call, .emitConst idx 1 0))) }
      | .const2 => { next := .inr (.inr (.inr (call, .emitConst idx 2 0))) }
      | src => { next := .inr (.inr (.inr (call, .copyToSc idx src))) } := rfl

private theorem dclFieldAct_emitConst_some {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (val : Fin 3)
    (pos : Fin 6) (ws : Fin (9 + 2 * kTM) → Option Bool) {bit : Bool}
    (hget : (constEmitList (decide (idx.val < 4)) val)[pos.val]? = some bit)
    (hpos : pos.val + 1 < 6) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.emitConst idx val pos) ws =
      { next := .inr (.inr (.inr (call, .emitConst idx val ⟨pos.val + 1, hpos⟩))),
        wIn := some (some bit), dIn := 1, dBnd := 1 } := by
  dsimp only [dclFieldAct]
  split
  · rename_i bit' heq
    rw [hget] at heq
    cases heq
    rfl
  · rename_i heq
    rw [hget] at heq
    cases heq

private theorem dclFieldAct_emitConst_none {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (val : Fin 3)
    (pos : Fin 6) (ws : Fin (9 + 2 * kTM) → Option Bool)
    (hget : (constEmitList (decide (idx.val < 4)) val)[pos.val]? = none) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.emitConst idx val pos) ws =
      { next := dclNextField call idx } := by
  dsimp only [dclFieldAct]
  split
  · rename_i bit' heq
    rw [hget] at heq
    cases heq
  · rfl

private theorem dclFieldAct_copyToSc {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.copyToSc idx src) ws =
      match ws (tW kTM) with
      | some _ =>
        dirArgSrc src 1
          { next := .inr (.inr (.inr (call, .copyToSc idx src))),
            wSc := some (readArgSrc ws src), dW := 1, dSc := 1 }
      | none =>
        dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .stripSc idx src))), dW := -1, dSc := -1 } := rfl

private theorem dclFieldAct_stripSc {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.stripSc idx src) ws =
      match ws (tW kTM), ws (tSc kTM) with
      | some _, some false =>
        dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .stripSc idx src))),
            wSc := some none, dW := -1, dSc := -1 }
      | _, _ => { next := .inr (.inr (.inr (call, .rewSc idx src))) } := rfl

private theorem dclFieldAct_rewSc {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.rewSc idx src) ws =
      match ws (tW kTM) with
      | some _ =>
        dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .rewSc idx src))), dW := -1, dSc := -1 }
      | none =>
        dirArgSrc src 1 { next := .inr (.inr (.inr (call, .emitSc idx))), dW := 1, dSc := 1 } := rfl

private theorem dclFieldAct_emitSc {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.emitSc idx) ws =
      match ws (tSc kTM) with
      | some bit =>
        if idx.val < 4 then
          { next := .inr (.inr (.inr (call, .emitScBit idx bit))),
            wIn := some (some true), dIn := 1, dBnd := 1 }
        else
          { next := .inr (.inr (.inr (call, .emitSc idx))),
            wIn := some (some bit), dIn := 1, dBnd := 1, dW := 1, dSc := 1 }
      | none =>
        if idx.val < 4 then
          { next := .inr (.inr (.inr (call, .eraseSc idx))),
            wIn := some (some false), dIn := 1, dBnd := 1, dW := -1, dSc := -1 }
        else
          { next := .inr (.inr (.inr (call, .eraseSc idx))), dW := -1, dSc := -1 } := rfl

private theorem dclFieldAct_emitScBit {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5) (bit : Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.emitScBit idx bit) ws =
      { next := .inr (.inr (.inr (call, .emitSc idx))),
        wIn := some (some bit), dIn := 1, dBnd := 1, dW := 1, dSc := 1 } := rfl

private theorem dclFieldAct_eraseSc {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (idx : Fin 5)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.eraseSc idx) ws =
      match ws (tW kTM) with
      | some _ =>
        { next := .inr (.inr (.inr (call, .eraseSc idx))), wSc := some none, dW := -1, dSc := -1 }
      | none => { next := dclNextField call idx, dW := 1, dSc := 1 } := rfl

private theorem dclFieldAct_finishIn {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call .finishIn ws =
      { next := .inr (.inr (.inr (call, .rewIn))), wBnd := some (some true),
        dIn := -1, dBnd := -1 } := rfl

private theorem dclFieldAct_rewIn {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call .rewIn ws =
      if ws (tBnd kTM) = some false then
        { next := .inr (.inr (.inr (call, .startTM))), dIn := 1, dBnd := 1 }
      else
        { next := .inr (.inr (.inr (call, .rewIn))), dIn := -1, dBnd := -1 } := rfl

private theorem dclFieldAct_startTM {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call .startTM ws =
      { next := .inr (.inr (.inr (call, .sim tm.q₀ false))),
        wVis := fun _ => some (some false) } := rfl

private theorem dclFieldAct_sim {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (q : StateTM) (out : Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.sim q out) ws =
      let act := tm.tr q (ws (tIn kTM)) (fun i => ws (tWork i))
      let iDir : SignType :=
        if ws (tBnd kTM) = some false ∧ act.inputTape = -1 then 0
        else if ws (tBnd kTM) = some true ∧ act.inputTape = 1 then 0
        else act.inputTape
      let out' := act.output.getD out
      let nextPh : DCLPhase kTM StateTM :=
        match act.state with | some q' => .sim q' out' | none => .markLast out'
      { next := .inr (.inr (.inr (call, nextPh))), dIn := iDir, dBnd := iDir,
        wWork := fun i => (act.workTapes i).1, dWork := fun i => (act.workTapes i).2,
        wVis := fun i => if (ws (tVis i)).isSome then none else some (some true),
        dVis := fun i => (act.workTapes i).2 } := rfl

private theorem dclFieldAct_markLast {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.markLast out) ws =
      { next := .inr (.inr (.inr (call, .cleanInR out))),
        wVis := fun i => if (ws (tVis i)).isSome then none else some (some true) } := rfl

private theorem dclFieldAct_cleanInR {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanInR out) ws =
      if ws (tBnd kTM) = some true then
        { next := .inr (.inr (.inr (call, .cleanInL out))), wBnd := some none,
          dIn := -1, dBnd := -1 }
      else
        { next := .inr (.inr (.inr (call, .cleanInR out))), dIn := 1, dBnd := 1 } := rfl

private theorem dclFieldAct_cleanInL {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanInL out) ws =
      if ws (tBnd kTM) = some false then
        if hk : 0 < kTM then
          { next := .inr (.inr (.inr (call, .cleanW1 out ⟨0, hk⟩))), wBnd := some none }
        else
          { next := ac0ReturnCont out call.cont, wBnd := some none }
      else
        { next := .inr (.inr (.inr (call, .cleanInL out))), wIn := some none,
          dIn := -1, dBnd := -1 } := rfl

private theorem dclFieldAct_cleanW1 {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanW1 out i) ws =
      match ws (tVis i) with
      | some _ =>
        { next := .inr (.inr (.inr (call, .cleanW1 out i))),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
      | none =>
        { next := .inr (.inr (.inr (call, .cleanW2 out i))),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) } := rfl

private theorem dclFieldAct_cleanW2 {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanW2 out i) ws =
      match ws (tVis i) with
      | some true =>
        { next := .inr (.inr (.inr (call, .cleanW2 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          wVis := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
      | _ =>
        { next := .inr (.inr (.inr (call, .cleanW3 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) } := rfl

private theorem dclFieldAct_cleanW3 {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanW3 out i) ws =
      match ws (tVis i) with
      | some true =>
        { next := .inr (.inr (.inr (call, .cleanW3 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
      | _ =>
        { next := .inr (.inr (.inr (call, .cleanW4 out i))),
          dWork := Function.update (fun _ => 0) i 1,
          dVis := Function.update (fun _ => 0) i 1 } := rfl

private theorem dclFieldAct_cleanW4 {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.cleanW4 out i) ws =
      match ws (tVis i) with
      | some true =>
        { next := .inr (.inr (.inr (call, .cleanW4 out i))),
          wVis := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
      | _ =>
        if hi : i.val + 1 < kTM then
          { next := .inr (.inr (.inr (call, .cleanW1 out ⟨i.val + 1, hi⟩))),
            wVis := Function.update (fun _ => none) i (some none) }
        else
          { next := ac0ReturnCont out call.cont,
            wVis := Function.update (fun _ => none) i (some none) } := rfl

/-! ### Phase 1: Short inputs and `FindMax` prefix -/

private theorem ac0_initCfg_eq {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) :
    (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).initCfg =
      ({} : TapeState kTM).toCfg (.inl .checkZero) 0 := by
  dsimp only [RandomAccessAltMachine.initCfg, TapeState.toCfg, ac0Machine]
  rw [mkWork_const, mkWork_const]

private theorem ac0Machine_short_step1 {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) (w : List Bool) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    ∀ b, M.next w b M.initCfg =
      (match w with
        | [] => ({} : TapeState kTM).toCfg (.inr (.inr (.inl (if b0 then .acc else .rej)))) 1
        | bFirst :: _ => ({ idxT := tapeBits 1 1 } : TapeState kTM).toCfg
            (.inl (.checkOne bFirst)) 1) := by
  intro M b
  cases w with
  | nil =>
    have hnext := next_toCfg_of_action M [] b ({} : TapeState kTM) (.inl .checkZero) 0
      { next := .inr (.inr (.inl (if b0 then .acc else .rej))) } (Or.inl rfl) rfl
    rw [ac0_initCfg_eq, hnext]
    rfl
  | cons bFirst w' =>
    have hupd : Function.update (fun _ : ℤ => (none : Option Bool)) 0 (some true) =
        tapeBits 1 1 := by
      funext z
      by_cases hz : z = 0
      · subst hz
        rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne hz, tapeBits_none (by omega)]
    have hnext := next_toCfg_of_action M (bFirst :: w') b ({} : TapeState kTM)
      (.inl .checkZero) 0 { next := .inl (.checkOne bFirst), iWrite := some (some true) }
      (Or.inl rfl) rfl
    rw [ac0_initCfg_eq, hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, hupd]

private theorem ac0Machine_short_one {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d Ttot : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (hT : 2 ≤ Ttot) (bFirst : Bool) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    M.RunsInTimeAndAlt [bFirst] Ttot 0 ∧
    (M.AcceptsWithin [bFirst] Ttot M.initCfg ↔
      (if bFirst then b11 else b10) = true) := by
  intro M
  have h1 := ac0Machine_short_step1 tm b0 b10 b11 Kw Cw d Kwpos Cwpos [bFirst]
  have h2 : ∀ b, M.next [bFirst] b
      (({ idxT := tapeBits 1 1 } : TapeState kTM).toCfg (.inl (.checkOne bFirst)) 1) =
      ({ idxT := tapeBits 1 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl (if (if bFirst then b11 else b10) then .acc else .rej)))) 2 := by
    intro b
    have ha : (({ idxT := tapeBits 1 1 } : TapeState kTM).toCfg
        (.inl (.checkOne bFirst) : AC0State Kw Cw d kTM StateTM) 1).indexAddr = 1 :=
      lsbValue_readIndexBits_tapeBits (L := 1) (v := 1) (fuel := 2) (by decide) (by decide)
    have hnext := next_toCfg_of_action M [bFirst] b ({ idxT := tapeBits 1 1 } : TapeState kTM)
      (.inl (.checkOne bFirst)) 1
      { next := .inr (.inr (.inl (if (if bFirst then b11 else b10) then .acc else .rej))) }
      (Or.inl rfl) (by rw [ha]; rfl)
    rw [hnext]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  have dr := (DetExRun.single M [bFirst] rfl h1).trans (DetExRun.single M [bFirst] rfl h2) rfl
  refine ⟨stepCoins_altCount_extend M [bFirst] hT (fun bs hbs => by
    obtain ⟨hs, ha⟩ := dr.1 bs hbs
    rw [hs]
    cases hb : (if bFirst then b11 else b10)
    · change M.altCount [bFirst] bs M.initCfg ≤ _ at ha
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at ha
      exact ⟨Or.inr rfl, ha⟩
    · change M.altCount [bFirst] bs M.initCfg ≤ _ at ha
      simp only [hb, ↓reduceIte, reduceCtorEq] at ha
      exact ⟨Or.inl rfl, ha⟩), ?_⟩
  have hacc := dr.2 (Ttot - 2)
  rw [show Ttot = 2 + (Ttot - 2) by omega, hacc]
  cases bFirst <;> cases b10 <;> cases b11 <;>
    first
    | exact ⟨fun h => absurd h (not_acceptsWithin_of_reject M _ _ rfl), fun h => by cases h⟩
    | exact ⟨fun _ => rfl, fun _ => acceptsWithin_of_accept M _ _ rfl⟩

private theorem ac0Machine_short {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d Ttot : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (hT : 2 ≤ Ttot) {w : List Bool} (hw : w.length < 2) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    M.RunsInTimeAndAlt w Ttot 0 ∧
    (M.AcceptsWithin w Ttot M.initCfg ↔
      (match w with
        | [] => b0
        | [false] => b10
        | [true] => b11
        | _ => false) = true) := by
  intro M
  rcases w with _ | ⟨bFirst, _ | ⟨_, _⟩⟩
  · have h1 := ac0Machine_short_step1 tm b0 b10 b11 Kw Cw d Kwpos Cwpos []
    have dr := DetExRun.single M [] rfl h1
    refine ⟨stepCoins_altCount_extend M [] (by omega : 1 ≤ Ttot) (fun bs hbs => by
      obtain ⟨hs, ha⟩ := dr.1 bs hbs
      rw [hs]
      cases b0
      · change M.altCount [] bs M.initCfg ≤ _ at ha
        simp only [reduceCtorEq, ↓reduceIte] at ha
        exact ⟨Or.inr rfl, ha⟩
      · change M.altCount [] bs M.initCfg ≤ _ at ha
        simp only [reduceCtorEq, ↓reduceIte] at ha
        exact ⟨Or.inl rfl, ha⟩), ?_⟩
    have hacc := dr.2 (Ttot - 1)
    rw [show Ttot = 1 + (Ttot - 1) by omega, hacc]
    cases b0
    · exact ⟨fun h => absurd h (not_acceptsWithin_of_reject M [] _ rfl), fun h => by cases h⟩
    · exact ⟨fun _ => rfl, fun _ => acceptsWithin_of_accept M [] _ rfl⟩
  · cases bFirst with
    | false => exact ac0Machine_short_one tm b0 b10 b11 Kw Cw d Ttot Kwpos Cwpos hT false
    | true => exact ac0Machine_short_one tm b0 b10 b11 Kw Cw d Ttot Kwpos Cwpos hT true
  · simp only [List.length_cons] at hw
    omega

private def bsVal (n p : ℕ) : ℕ := ((n - 1) / 2 ^ p) * 2 ^ p

private theorem bsVal_bit (n p j : ℕ) :
    (bsVal n p).testBit j = if p ≤ j then (n - 1).testBit j else false := by
  dsimp only [bsVal]
  rw [Nat.testBit_mul_two_pow]
  by_cases hpj : p ≤ j
  · simp only [hpj, ↓reduceIte, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.sub_add_cancel hpj]
  · simp only [hpj, ↓reduceIte, decide_false, Bool.false_and]

private theorem findMax_doubling_step {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} {r st : ℕ}
    (hlt : 2 ^ (1 + r) < w.length) (hr : 1 + r ≤ st) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w 2
      (({ idxT := tapeBits (1 + r) 0, idxP := (1 + r : ℕ) } : TapeState kTM).toCfg
        (.inl .dblWrite) st)
      (({ idxT := tapeBits (1 + r + 1) 0, idxP := (1 + r + 1 : ℕ) } : TapeState kTM).toCfg
        (.inl .dblWrite) (st + 2)) := by
  intro M
  have hupd_pow2 : Function.update (tapeBits (1 + r) 0) (1 + r : ℕ) (some true) =
      tapeBits (1 + r + 1) (2 ^ (1 + r)) := by
    rw [tapeBits_eq_of_mod_eq (v := 2 ^ (1 + r)) (by simp only [Nat.zero_mod, Nat.mod_self]),
      ← (by simp only [Nat.testBit_two_pow, decide_true] : (2 ^ (1 + r)).testBit (1 + r) = true),
      tapeBits_update_bit]
  have hclear_pow2 : Function.update (tapeBits (1 + r + 1) (2 ^ (1 + r))) (1 + r : ℕ)
      (some false) = tapeBits (1 + r + 1) 0 :=
    tapeBits_update_cell (Nat.lt_succ_self (1 + r)) (Nat.zero_testBit _) fun i _ hne => by
      simp only [Nat.zero_testBit, Nat.testBit_two_pow, decide_eq_false hne.symm]
  have hs1 : ∀ b, M.next w b
      (({ idxT := tapeBits (1 + r) 0, idxP := (1 + r : ℕ) } : TapeState kTM).toCfg
        (.inl .dblWrite) st) =
      ({ idxT := tapeBits (1 + r + 1) (2 ^ (1 + r)), idxP := (1 + r : ℕ) } : TapeState kTM).toCfg
        (.inl .dblCheck) (st + 1) := by
    intro b
    have hnext := next_toCfg_of_action M w b
      ({ idxT := tapeBits (1 + r) 0, idxP := (1 + r : ℕ) } : TapeState kTM) (.inl .dblWrite) st
      { next := .inl .dblCheck, iWrite := some (some true) } (Or.inl rfl) rfl
    rw [hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, hupd_pow2]
  have hs2 : ∀ b, M.next w b
      (({ idxT := tapeBits (1 + r + 1) (2 ^ (1 + r)), idxP := (1 + r : ℕ) } : TapeState kTM).toCfg
        (.inl .dblCheck) (st + 1)) =
      ({ idxT := tapeBits (1 + r + 1) 0, idxP := (1 + r + 1 : ℕ) } : TapeState kTM).toCfg
        (.inl .dblWrite) (st + 2) := by
    intro b
    have haddr : (({ idxT := tapeBits (1 + r + 1) (2 ^ (1 + r)), idxP := (1 + r : ℕ) } :
        TapeState kTM).toCfg (.inl .dblCheck : AC0State Kw Cw d kTM StateTM)
          (st + 1)).indexAddr = 2 ^ (1 + r) :=
      lsbValue_readIndexBits_tapeBits
        (by
          dsimp only [TapeState.toCfg]
          omega)
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have hnext := next_toCfg_of_action M w b
      ({ idxT := tapeBits (1 + r + 1) (2 ^ (1 + r)), idxP := (1 + r : ℕ) } : TapeState kTM)
      (.inl .dblCheck) (st + 1)
      { next := .inl .dblWrite, iWrite := some (some false), iDir := 1 } (Or.inl rfl)
      (by
        rw [haddr, List.getElem?_eq_getElem hlt]
        rfl)
    rw [hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
      hclear_pow2]
    simp only [Nat.cast_add, Nat.cast_one, add_assoc]
  exact (DetExRun.single M w rfl hs1).trans (DetExRun.single M w rfl hs2) rfl

private theorem findMax_doubling_tail {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (hw : 2 ≤ w.length) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    DetExRun M w 3
      (({ idxT := tapeBits L 0, idxP := (L : ℕ) } : TapeState kTM).toCfg (.inl .dblWrite)
        (2 + 2 * (L - 1)))
      (({ idxT := tapeBits L (bsVal w.length (L - 1)), idxP := (L - 1 : ℕ) - 1 } :
        TapeState kTM).toCfg (.inl .bsSet) (2 + 2 * (L - 1) + 3)) := by
  intro M L
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hpow_hi : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hpow_lo : 2 ^ (L - 1) ≤ w.length - 1 :=
    Nat.not_lt.mp fun hlt => Nat.not_lt.mpr (Nat.size_le.mpr hlt) (Nat.sub_lt hLpos Nat.zero_lt_one)
  let c0 := ({ idxT := tapeBits L 0, idxP := (L : ℕ) } : TapeState kTM).toCfg
    (.inl .dblWrite : AC0State Kw Cw d kTM StateTM) (2 + 2 * (L - 1))
  let c1 := ({ idxT := tapeBits (L + 1) (2 ^ L), idxP := (L : ℕ) } : TapeState kTM).toCfg
    (.inl .dblCheck : AC0State Kw Cw d kTM StateTM) (2 + 2 * (L - 1) + 1)
  let c2 := ({ idxT := tapeBits L 0, idxP := (L - 1 : ℕ) } : TapeState kTM).toCfg
    (.inl .bsInit : AC0State Kw Cw d kTM StateTM) (2 + 2 * (L - 1) + 2)
  let c3 := ({ idxT := tapeBits L (bsVal w.length (L - 1)), idxP := (L - 1 : ℕ) - 1 } :
    TapeState kTM).toCfg (.inl .bsSet : AC0State Kw Cw d kTM StateTM) (2 + 2 * (L - 1) + 3)
  have h3 : DetExRun M w 1 c0 c1 := DetExRun.single M w rfl fun b => by
    have hupd : Function.update (tapeBits L 0) (L : ℤ) (some true) = tapeBits (L + 1) (2 ^ L) := by
      rw [tapeBits_eq_of_mod_eq (v := 2 ^ L) (by simp only [Nat.zero_mod, Nat.mod_self]),
        ← (by simp only [Nat.testBit_two_pow, decide_true] : (2 ^ L).testBit L = true),
        tapeBits_update_bit]
    rw [next_toCfg_of_action M w b _ (.inl .dblWrite) _
      { next := .inl .dblCheck, iWrite := some (some true) } (Or.inl rfl) rfl]
    dsimp only [c1]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, hupd]
  have h4 : DetExRun M w 1 c1 c2 := DetExRun.single M w rfl fun b => by
    have haddr : c1.indexAddr = 2 ^ L := lsbValue_readIndexBits_tapeBits
      (by
        dsimp only [c1, TapeState.toCfg]
        omega)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L))
    rw [next_toCfg_of_action M w b _ (.inl .dblCheck) _
      { next := .inl .bsInit, iWrite := some none, iDir := -1 } (Or.inl rfl) (by
        rw [haddr, List.getElem?_eq_none (by omega)]
        rfl)]
    dsimp only [c2]
    simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
      tapeBits_update_none]
    congr 1
    congr 1
    · exact tapeBits_eq_of_mod_eq (by simp only [Nat.mod_self, Nat.zero_mod])
    · omega
  have h5 : DetExRun M w 1 c2 c3 := DetExRun.single M w rfl fun b => by
    have hdiv : (w.length - 1) / 2 ^ (L - 1) = 1 := Nat.div_eq_of_lt_le
      (by simpa only [one_mul] using hpow_lo)
      (hpow_hi.trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hLpos]))
    have hbs : bsVal w.length (L - 1) = 2 ^ (L - 1) := by simp only [bsVal, hdiv, one_mul]
    rw [next_toCfg_of_action M w b _ (.inl .bsInit) _
      { next := .inl .bsSet, iWrite := some (some true), iDir := -1 } (Or.inl rfl) rfl]
    dsimp only [c3]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero, hbs,
      sub_eq_add_neg]
    congr 1
    exact tapeBits_update_cell (by omega : L - 1 < L)
      (by simp only [Nat.testBit_two_pow, decide_true])
      fun i _ hne => by simp only [Nat.zero_testBit, Nat.testBit_two_pow, decide_eq_false hne.symm]
  exact (h3.trans h4 rfl).trans h5 rfl

private theorem findMax_doubling {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {bFirst bSecond : Bool} {w'' : List Bool} :
    let w := bFirst :: bSecond :: w''
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    DetExRun M w (2 + 2 * (L - 1) + 3) M.initCfg
      (({ idxT := tapeBits L (bsVal w.length (L - 1)), idxP := (L - 1 : ℕ) - 1 } :
        TapeState kTM).toCfg (.inl .bsSet) (2 + 2 * (L - 1) + 3)) := by
  intro w M L
  have hw : 2 ≤ w.length := Nat.le_add_left 2 w''.length
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hpow_lo : 2 ^ (L - 1) ≤ w.length - 1 :=
    Nat.not_lt.mp fun hlt => Nat.not_lt.mpr (Nat.size_le.mpr hlt) (Nat.sub_lt hLpos Nat.zero_lt_one)
  have h1 := ac0Machine_short_step1 tm b0 b10 b11 Kw Cw d Kwpos Cwpos w
  have h01 : DetExRun M w 1 M.initCfg
      (({ idxT := tapeBits 1 1, idxP := 0 } : TapeState kTM).toCfg (.inl (.checkOne bFirst)) 1) :=
    DetExRun.single M w rfl fun b => by simpa only [w] using h1 b
  have h12 : ∀ b, M.next w b
      (({ idxT := tapeBits 1 1, idxP := 0 } : TapeState kTM).toCfg (.inl (.checkOne bFirst)) 1) =
      ({ idxT := tapeBits 1 0, idxP := 1 } : TapeState kTM).toCfg (.inl .dblWrite) 2 := by
    intro b
    have haddr : (({ idxT := tapeBits 1 1, idxP := 0 } : TapeState kTM).toCfg
        (.inl (.checkOne bFirst) : AC0State Kw Cw d kTM StateTM) 1).indexAddr = 1 :=
      lsbValue_readIndexBits_tapeBits (L := 1) (v := 1) (fuel := 2) (by decide) (by decide)
    have hnext := next_toCfg_of_action M w b
      ({ idxT := tapeBits 1 1, idxP := 0 } : TapeState kTM) (.inl (.checkOne bFirst)) 1
      { next := .inl .dblWrite, iWrite := some (some false), iDir := 1 }
      (Or.inl rfl) (by
        rw [haddr]
        rfl)
    rw [hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
    congr 1
    exact tapeBits_update_cell (j := 0) (by decide) rfl
      fun i hi hne => absurd (Nat.le_zero.mp (Nat.lt_succ_iff.mp hi)) hne
  have hdbl := DetExRun.iterate M w 2
    (fun r => ({ idxT := tapeBits (1 + r) 0, idxP := (1 + r : ℕ) } : TapeState kTM).toCfg
      (.inl .dblWrite) (2 + 2 * r)) (L - 1) (fun _ _ => rfl) fun r hr => by
      have hlt : 2 ^ (1 + r) < w.length :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : 1 + r ≤ L - 1)) (by omega)
      have h := findMax_doubling_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos
        (st := 2 + 2 * r) hlt (by omega)
      rw [show 2 + 2 * r + 2 = 2 + 2 * (r + 1) by omega] at h
      exact h
  have hL_eq : 1 + (L - 1) = L := by omega
  have hdbl' : DetExRun M w (2 * (L - 1))
      (({ idxT := tapeBits 1 0, idxP := 1 } : TapeState kTM).toCfg (.inl .dblWrite) 2)
      (({ idxT := tapeBits L 0, idxP := (L : ℕ) } : TapeState kTM).toCfg (.inl .dblWrite)
        (2 + 2 * (L - 1))) := by
    simpa only [Nat.add_zero, Nat.cast_one, mul_zero, hL_eq] using hdbl
  have htail := findMax_doubling_tail tm b0 b10 b11 Kw Cw d Kwpos Cwpos hw
  exact (show 1 + 1 + 2 * (L - 1) + 3 = 2 + 2 * (L - 1) + 3 by omega) ▸
    ((h01.trans (DetExRun.single M w rfl h12) rfl).trans hdbl' rfl).trans htail rfl

private theorem findMax_binsearch_cand {w : List Bool} (hw : 2 ≤ w.length) {p : ℕ}
    (hp : p < Nat.size (w.length - 1)) :
    let L := Nat.size (w.length - 1)
    let candVal := bsVal w.length (p + 1) + 2 ^ p
    candVal < 2 ^ L ∧
    (∀ j, candVal.testBit j = if j = p then true else (bsVal w.length (p + 1)).testBit j) ∧
    ((w[candVal]?).isSome = (w.length - 1).testBit p) := by
  intro L candVal
  have hpow_hi : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hlow : (2 ^ p : ℕ) < 2 ^ (p + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self p)
  have hcand_lt : candVal < 2 ^ L := by
    have hdiv_lt : (w.length - 1) / 2 ^ (p + 1) < 2 ^ (L - (p + 1)) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        (by rwa [← pow_add, show L - (p + 1) + (p + 1) = L by omega])
    have h1' : candVal < ((w.length - 1) / 2 ^ (p + 1) + 1) * 2 ^ (p + 1) := by
      dsimp only [candVal, bsVal]
      rw [Nat.succ_mul]
      omega
    exact h1'.trans_le ((Nat.mul_le_mul_right _ hdiv_lt).trans_eq
      (by rw [← pow_add, show L - (p + 1) + (p + 1) = L by omega]))
  have hcand_bit (j : ℕ) :
      candVal.testBit j = if j = p then true else (bsVal w.length (p + 1)).testBit j := by
    dsimp only [candVal]
    conv_lhs =>
      rw [show bsVal w.length (p + 1) = 2 ^ (p + 1) * ((w.length - 1) / 2 ^ (p + 1)) from
        Nat.mul_comm _ _, Nat.testBit_two_pow_mul_add _ hlow]
    by_cases hjp : j = p
    · subst hjp
      simp only [Nat.lt_succ_self, ↓reduceIte, Nat.testBit_two_pow, decide_true]
    · simp only [hjp, ↓reduceIte, bsVal_bit]
      by_cases hj : j < p + 1
      · simp only [hj, ↓reduceIte, Nat.testBit_two_pow, decide_eq_false (Ne.symm hjp),
          show ¬ (p + 1 ≤ j) by omega]
      · simp only [hj, ↓reduceIte, show p + 1 ≤ j by omega, Nat.testBit_div_two_pow,
          Nat.sub_add_cancel (by omega : p + 1 ≤ j)]
  have hcand_iff : candVal < w.length ↔ (w.length - 1).testBit p = true := by
    have hrem : (w.length - 1) / 2 ^ (p + 1) * 2 ^ (p + 1) +
        (w.length - 1) % 2 ^ (p + 1) = w.length - 1 := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (w.length - 1) (2 ^ (p + 1))
    have hmod : (w.length - 1) % 2 ^ (p + 1) =
        (w.length - 1) % 2 ^ p + ((w.length - 1).testBit p).toNat * 2 ^ p := by
      rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm (2 ^ p), Nat.add_comm]
    have hcv : candVal + (w.length - 1) % 2 ^ (p + 1) = (w.length - 1) + 2 ^ p := by
      dsimp only [candVal, bsVal]
      omega
    cases hbit : (w.length - 1).testBit p <;>
      simp only [hbit, Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul,
        add_zero] at hmod ⊢
    · rw [hmod] at hcv
      exact iff_false_intro (by omega)
    · rw [hmod] at hcv
      exact iff_true_intro (by omega)
  refine ⟨hcand_lt, hcand_bit, ?_⟩
  by_cases hlt : candVal < w.length
  · rw [List.getElem?_eq_getElem hlt, Option.isSome_some, (hcand_iff.mp hlt).symm]
  · rw [List.getElem?_eq_none (by omega), Option.isSome_none,
      (Bool.eq_false_iff.mpr (mt hcand_iff.mpr hlt)).symm]

private theorem findMax_binsearch_step {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (hw : 2 ≤ w.length)
    {p st : ℕ} (hp : p < Nat.size (w.length - 1)) (hst : Nat.size (w.length - 1) ≤ st) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    DetExRun M w 2
      (({ idxT := tapeBits L (bsVal w.length (p + 1)), idxP := (p : ℤ) } : TapeState kTM).toCfg
        (.inl .bsSet) st)
      (({ idxT := tapeBits L (bsVal w.length p), idxP := (p : ℤ) - 1 } : TapeState kTM).toCfg
        (.inl .bsSet) (st + 2)) := by
  intro M L
  obtain ⟨hcand_lt, hcand_bit, hisSome⟩ := findMax_binsearch_cand hw hp
  let candVal := bsVal w.length (p + 1) + 2 ^ p
  have hs1 : ∀ b, M.next w b
      (({ idxT := tapeBits L (bsVal w.length (p + 1)), idxP := (p : ℤ) } : TapeState kTM).toCfg
        (.inl .bsSet) st) =
      ({ idxT := tapeBits L candVal, idxP := (p : ℤ) } : TapeState kTM).toCfg
        (.inl .bsTest) (st + 1) := by
    intro b
    have hnext := next_toCfg_of_action M w b
      ({ idxT := tapeBits L (bsVal w.length (p + 1)), idxP := (p : ℤ) } : TapeState kTM)
      (.inl .bsSet) st { next := .inl .bsTest, iWrite := some (some true) } (Or.inl rfl)
      (by
        dsimp only [M, ac0Machine, L]
        simp only [findMaxAct, tapeBits_at hp])
    rw [hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
    congr 1
    exact tapeBits_update_cell hp (by simp only [candVal, hcand_bit, ↓reduceIte])
      fun i _ hne => by simp only [candVal, hcand_bit, hne, ↓reduceIte]
  have hs2 : ∀ b, M.next w b
      (({ idxT := tapeBits L candVal, idxP := (p : ℤ) } : TapeState kTM).toCfg
        (.inl .bsTest) (st + 1)) =
      ({ idxT := tapeBits L (bsVal w.length p), idxP := (p : ℤ) - 1 } : TapeState kTM).toCfg
        (.inl .bsSet) (st + 2) := by
    intro b
    have haddr : (({ idxT := tapeBits L candVal, idxP := (p : ℤ) } : TapeState kTM).toCfg
        (.inl .bsTest : AC0State Kw Cw d kTM StateTM) (st + 1)).indexAddr = candVal :=
      lsbValue_readIndexBits_tapeBits (by
        dsimp only [TapeState.toCfg]
        omega) hcand_lt
    have hnext := next_toCfg_of_action M w b
      ({ idxT := tapeBits L candVal, idxP := (p : ℤ) } : TapeState kTM) (.inl .bsTest) (st + 1)
      { next := .inl .bsSet, iWrite := some (some ((w.length - 1).testBit p)), iDir := -1 }
      (Or.inl rfl) (by
        rw [haddr, ← hisSome]
        rfl)
    rw [hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
      sub_eq_add_neg]
    congr 1
    exact tapeBits_update_cell hp (by simp only [bsVal_bit, le_rfl, ↓reduceIte])
      fun i _ hne => by
        rw [hcand_bit, bsVal_bit, bsVal_bit]
        simp only [hne, ↓reduceIte]
        by_cases hi1 : p + 1 ≤ i <;> by_cases hi0 : p ≤ i <;>
          simp only [hi1, hi0, ↓reduceIte] <;> omega
  exact (DetExRun.single M w rfl hs1).trans (DetExRun.single M w rfl hs2) rfl

private theorem findMax_binsearch {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} (hw : 2 ≤ w.length) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    DetExRun M w (2 * (L - 1))
      (({ idxT := tapeBits L (bsVal w.length (L - 1)), idxP := (L - 1 : ℕ) - 1 } :
        TapeState kTM).toCfg (.inl .bsSet) (2 + 2 * (L - 1) + 3))
      (({ idxT := tapeBits L (w.length - 1), idxP := -1 } : TapeState kTM).toCfg
        (.inl .bsSet) (2 + 2 * (L - 1) + 3 + 2 * (L - 1))) := by
  intro M L
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have h := DetExRun.iterate_down M w 2
    (fun k' => ({ idxT := tapeBits L (bsVal w.length k'), idxP := (k' : ℤ) - 1 } :
      TapeState kTM).toCfg (.inl .bsSet) (2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - k')))
    (L - 1) (fun _ _ => rfl) fun k' hk' => by
      have hcast : (((k' + 1 : ℕ) : ℤ) - 1) = (k' : ℤ) := by
        push_cast
        omega
      simpa only [hcast, show 2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - (k' + 1)) + 2 =
          2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - k') by omega] using
        findMax_binsearch_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos hw (p := k')
          (st := 2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - (k' + 1))) (by omega) (by
            dsimp only [L]
            omega)
  simpa only [Nat.sub_self, mul_zero, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero,
    bsVal, pow_zero, Nat.div_one, mul_one] using h

private theorem findMax_copyOut_loop {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (L st1 : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w L
      (({ idxT := tapeBits L (w.length - 1), idxP := 0, tSc := tapeBits 0 (w.length - 1),
          pSc := 0 } : TapeState kTM).toCfg (.inl .copyOut) st1)
      (({ idxT := tapeBits L (w.length - 1), idxP := (L : ℤ), tSc := tapeBits L (w.length - 1),
          pSc := (L : ℤ) } : TapeState kTM).toCfg (.inl .copyOut) (st1 + L)) := by
  intro M
  have h := DetExRun.iterate M w 1
    (fun i =>
      ({ idxT := tapeBits L (w.length - 1), idxP := (i : ℤ),
         tSc := tapeBits i (w.length - 1), pSc := (i : ℤ) } : TapeState kTM).toCfg
        (.inl .copyOut) (st1 + i))
    L (fun _ _ => rfl) fun i hi => DetExRun.single M w rfl fun b => by
        have hnext := next_toCfg_of_action M w b
          ({ idxT := tapeBits L (w.length - 1), idxP := (i : ℤ),
             tSc := tapeBits i (w.length - 1), pSc := (i : ℤ) } : TapeState kTM)
          (.inl .copyOut) (st1 + i)
          { next := .inl .copyOut, iDir := 1,
            wSc := some (some ((w.length - 1).testBit i)), dSc := 1 }
          (Or.inl rfl) (by
            dsimp only [M, ac0Machine]
            simp only [findMaxAct, tapeBits_at hi])
        rw [hnext]
        congr 1
        simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
          tapeBits_update_bit, Nat.cast_add, Nat.cast_one]
  simpa only [Nat.one_mul, Nat.cast_zero, add_zero] using h

private theorem findMax_eraseBack_loop {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (L st2 : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w L
      (({ idxT := tapeBits L (w.length - 1), idxP := (L : ℤ) - 1,
          tSc := tapeBits L (w.length - 1), pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inl .eraseBack) st2)
      (({ idxT := tapeBits 0 (w.length - 1), idxP := -1,
          tSc := tapeBits L (w.length - 1), pSc := -1 } : TapeState kTM).toCfg
        (.inl .eraseBack) (st2 + L)) := by
  intro M
  have h := DetExRun.iterate_down M w 1
    (fun k' =>
      ({ idxT := tapeBits k' (w.length - 1), idxP := (k' : ℤ) - 1,
         tSc := tapeBits L (w.length - 1), pSc := (k' : ℤ) - 1 } : TapeState kTM).toCfg
        (.inl .eraseBack) (st2 + (L - k'))) L (fun _ _ => rfl) fun k' hk' =>
      DetExRun.single M w rfl fun b => by
        have hcast : (((k' + 1 : ℕ) : ℤ) - 1) = (k' : ℤ) := by
          push_cast
          omega
        rw [hcast]
        have hnext := next_toCfg_of_action M w b
          ({ idxT := tapeBits (k' + 1) (w.length - 1), idxP := (k' : ℤ),
             tSc := tapeBits L (w.length - 1), pSc := (k' : ℤ) } : TapeState kTM)
          (.inl .eraseBack) (st2 + (L - (k' + 1)))
          { next := .inl .eraseBack, iWrite := some none, iDir := -1, dSc := -1 }
          (Or.inl rfl) (by
            dsimp only [M, ac0Machine]
            simp only [findMaxAct, mkWork_tSc, tapeBits_at hk'])
        rw [hnext]
        congr 1
        · simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
            tapeBits_update_none, sub_eq_add_neg]
        · omega
  simpa only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero] using h

private theorem findMax_eraseBack_end {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (L st0 : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w 1
      (({ idxT := tapeBits 0 (w.length - 1), idxP := -1,
          tSc := tapeBits L (w.length - 1), pSc := -1 } : TapeState kTM).toCfg
        (.inl .eraseBack) (st0 + 1 + L + 1 + L))
      (({ tSc := tapeBits L (w.length - 1) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st0 + 1 + L + 1 + L + 1)) :=
  DetExRun.single _ w rfl fun b => by
    have hnext := next_toCfg_of_action (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w b
      ({ idxT := tapeBits 0 (w.length - 1), idxP := -1,
         tSc := tapeBits L (w.length - 1), pSc := -1 } : TapeState kTM)
      (.inl .eraseBack) (st0 + 1 + L + 1 + L)
      { next := .inr (.inl (.mul ⟨0, Kwpos⟩)), iDir := 1, dSc := 1 } (Or.inl rfl) (by
        simp only [ac0Machine, findMaxAct, mkWork_tSc,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < L))])
    rw [hnext]
    simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
      tapeBits_zero, neg_add_cancel]

private theorem findMax_copy_and_erase {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (hw : 2 ≤ w.length) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    let st0 := 2 + 2 * (L - 1) + 3 + 2 * (L - 1)
    DetExRun M w (1 + L + 1 + L + 1)
      (({ idxT := tapeBits L (w.length - 1), idxP := -1 } : TapeState kTM).toCfg (.inl .bsSet) st0)
      (({ tSc := tapeBits L (w.length - 1) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) (6 * L + 4)) := by
  intro M L st0
  have hs1 : DetExRun M w 1
      (({ idxT := tapeBits L (w.length - 1), idxP := -1 } : TapeState kTM).toCfg (.inl .bsSet) st0)
      (({ idxT := tapeBits L (w.length - 1), tSc := tapeBits 0 (w.length - 1) } :
        TapeState kTM).toCfg (.inl .copyOut) (st0 + 1)) :=
    DetExRun.single M w rfl fun b => by
      have hnext := next_toCfg_of_action M w b
        ({ idxT := tapeBits L (w.length - 1), idxP := -1 } : TapeState kTM) (.inl .bsSet) st0
        { next := .inl .copyOut, iDir := 1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, findMaxAct,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < L))])
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel]
      rw [tapeBits_zero]
  have hs2 : DetExRun M w 1
      (({ idxT := tapeBits L (w.length - 1), idxP := (L : ℤ),
          tSc := tapeBits L (w.length - 1), pSc := (L : ℤ) } : TapeState kTM).toCfg
        (.inl .copyOut) (st0 + 1 + L))
      (({ idxT := tapeBits L (w.length - 1), idxP := (L : ℤ) - 1,
          tSc := tapeBits L (w.length - 1), pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inl .eraseBack) (st0 + 1 + L + 1)) :=
    DetExRun.single M w rfl fun b => by
      have hnext := next_toCfg_of_action M w b
        ({ idxT := tapeBits L (w.length - 1), idxP := (L : ℤ),
           tSc := tapeBits L (w.length - 1), pSc := (L : ℤ) } : TapeState kTM)
        (.inl .copyOut) (st0 + 1 + L) { next := .inl .eraseBack, iDir := -1, dSc := -1 }
        (Or.inl rfl) (by
          simp only [M, ac0Machine, findMaxAct,
            tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L))])
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
  have hL1 : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hs3 := findMax_eraseBack_end tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) L st0
  rw [show st0 + 1 + L + 1 + L + 1 = 6 * L + 4 by dsimp only [st0]; omega] at hs3
  exact (((hs1.trans (findMax_copyOut_loop tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) L (st0 + 1))
    rfl).trans hs2 rfl).trans
    (findMax_eraseBack_loop tm b0 b10 b11 Kw Cw d Kwpos Cwpos L (st0 + 1 + L + 1)) rfl).trans hs3
    rfl

/-! ### Phase 2: Building `tW` and `tN` from `n - 1` -/

private theorem initWN_mul_step_next {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L : ℕ} (v i : ℕ) (hi : i < L) (st0 k : ℕ) (hk : k < Kw) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w 1
      (({ tW := tapeBits (Kw * i + k) 0, pW := (Kw * i + k : ℕ),
          tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨k, hk⟩))) (st0 + k))
      (if hlt1 : k + 1 < Kw then
        ({ tW := tapeBits (Kw * i + (k + 1)) 0, pW := (Kw * i + (k + 1) : ℕ),
            tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
          (.inr (.inl (.mul ⟨k + 1, hlt1⟩))) (st0 + (k + 1))
      else
        ({ tW := tapeBits (Kw * (i + 1)) 0, pW := (Kw * (i + 1) : ℕ),
            tSc := tapeBits L v, pSc := (i + 1 : ℕ) } : TapeState kTM).toCfg
          (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st0 + Kw)) :=
  DetExRun.single _ w rfl fun b => by
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    by_cases hlt1 : k + 1 < Kw
    · have hnext := next_toCfg_of_action M w b
        ({ tW := tapeBits (Kw * i + k) 0, pW := (Kw * i + k : ℕ),
            tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM)
        (.inr (.inl (.mul ⟨k, hk⟩))) (st0 + k)
        { next := .inr (.inl (.mul ⟨k + 1, hlt1⟩)), wW := some (some false), dW := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, initWNAct, mkWork_tSc, tapeBits_at hi,
          hlt1, ↓reduceDIte])
      have hupd : Function.update (tapeBits (Kw * i + k) 0) (Kw * i + k : ℕ) (some false) =
          tapeBits (Kw * i + (k + 1)) 0 := by
        rw [← Nat.add_assoc]
        simpa only [Nat.zero_testBit] using tapeBits_update_bit (i := Kw * i + k) (v := 0)
      simp only [hlt1, ↓reduceDIte]
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
      rw [hupd]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc]
    · have hkeq : Kw * i + (k + 1) = Kw * (i + 1) := by nlinarith
      have hnext := next_toCfg_of_action M w b
        ({ tW := tapeBits (Kw * i + k) 0, pW := (Kw * i + k : ℕ),
            tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM)
        (.inr (.inl (.mul ⟨k, hk⟩))) (st0 + k)
        { next := .inr (.inl (.mul ⟨0, Kwpos⟩)), wW := some (some false), dW := 1, dSc := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, initWNAct, mkWork_tSc, tapeBits_at hi,
          hlt1, ↓reduceDIte])
      have hupd : Function.update (tapeBits (Kw * i + k) 0) (Kw * i + k : ℕ) (some false) =
          tapeBits (Kw * (i + 1)) 0 := by
        rw [← hkeq, ← Nat.add_assoc]
        simpa only [Nat.zero_testBit] using tapeBits_update_bit (i := Kw * i + k) (v := 0)
      have hpeq : ((Kw * i + k : ℕ) : ℤ) + 1 = ((Kw * (i + 1) : ℕ) : ℤ) := by omega
      simp only [hlt1, ↓reduceDIte]
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero, hupd,
        hpeq]
      congr 1
      omega

private theorem initWN_mul_step {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L : ℕ} (v i : ℕ) (hi : i < L) (st0 : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w Kw
      (({ tW := tapeBits (Kw * i) 0, pW := (Kw * i : ℕ),
          tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) st0)
      (({ tW := tapeBits (Kw * (i + 1)) 0, pW := (Kw * (i + 1) : ℕ),
          tSc := tapeBits L v, pSc := (i + 1 : ℕ) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st0 + Kw)) := by
  intro M
  have hloop : ∀ k ≤ Kw,
      DetExRun M w k
        (({ tW := tapeBits (Kw * i) 0, pW := (Kw * i : ℕ),
            tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
          (.inr (.inl (.mul ⟨0, Kwpos⟩))) st0)
        (if hk : k < Kw then
          ({ tW := tapeBits (Kw * i + k) 0, pW := (Kw * i + k : ℕ),
              tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
            (.inr (.inl (.mul ⟨k, hk⟩))) (st0 + k)
        else
          ({ tW := tapeBits (Kw * (i + 1)) 0, pW := (Kw * (i + 1) : ℕ),
              tSc := tapeBits L v, pSc := (i + 1 : ℕ) } : TapeState kTM).toCfg
            (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st0 + Kw)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Kwpos, ↓reduceDIte, Nat.add_zero]
      exact DetRun.rfl false M w _
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      have hlt : k < Kw := by omega
      simp only [hlt, ↓reduceDIte] at ih'
      exact ih'.trans (initWN_mul_step_next tm b0 b10 b11 Kw Cw d Kwpos Cwpos v i hi st0 k hlt) rfl
  simpa only [lt_irrefl, ↓reduceDIte] using hloop Kw le_rfl

private theorem initWN_const_loop_next {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v k : ℕ) (hk : k < Cw) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w 1
      (({ tW := tapeBits (Kw * L + k) 0, pW := (Kw * L + k : ℕ),
          tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl (.const ⟨k, hk⟩))) (st0 + k))
      (if hlt1 : k + 1 < Cw then
        ({ tW := tapeBits (Kw * L + (k + 1)) 0, pW := (Kw * L + (k + 1) : ℕ),
            tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
          (.inr (.inl (.const ⟨k + 1, hlt1⟩))) (st0 + (k + 1))
      else
        ({ tW := tapeBits W 0, pW := (W : ℕ),
            tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
          (.inr (.inl .rewSc0)) (st0 + Cw)) :=
  DetExRun.single _ w rfl fun b => by
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    by_cases hlt1 : k + 1 < Cw
    · have hnext := next_toCfg_of_action M w b
        ({ tW := tapeBits (Kw * L + k) 0, pW := (Kw * L + k : ℕ),
            tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM)
        (.inr (.inl (.const ⟨k, hk⟩))) (st0 + k)
        { next := .inr (.inl (.const ⟨k + 1, hlt1⟩)), wW := some (some false), dW := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, initWNAct, hlt1, ↓reduceDIte])
      have hupd : Function.update (tapeBits (Kw * L + k) 0) (Kw * L + k : ℕ) (some false) =
          tapeBits (Kw * L + (k + 1)) 0 := by
        rw [← Nat.add_assoc]
        simpa only [Nat.zero_testBit] using tapeBits_update_bit (i := Kw * L + k) (v := 0)
      simp only [hlt1, ↓reduceDIte]
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
      rw [hupd]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc]
    · have hkeq : Kw * L + (k + 1) = W := by
        dsimp only [W]
        omega
      have hnext := next_toCfg_of_action M w b
        ({ tW := tapeBits (Kw * L + k) 0, pW := (Kw * L + k : ℕ),
            tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM)
        (.inr (.inl (.const ⟨k, hk⟩))) (st0 + k)
        { next := .inr (.inl .rewSc0), wW := some (some false), dW := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, initWNAct, hlt1, ↓reduceDIte])
      have hupd : Function.update (tapeBits (Kw * L + k) 0) (Kw * L + k : ℕ) (some false) =
          tapeBits W 0 := by
        rw [← hkeq, ← Nat.add_assoc]
        simpa only [Nat.zero_testBit] using tapeBits_update_bit (i := Kw * L + k) (v := 0)
      have hpeq : ((Kw * L + k : ℕ) : ℤ) + 1 = (W : ℤ) := by omega
      simp only [hlt1, ↓reduceDIte]
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero, hupd,
        hpeq]
      congr 1
      omega

private theorem initWN_const_loop {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w Cw
      (({ tW := tapeBits (Kw * L) 0, pW := (Kw * L : ℕ),
          tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl (.const ⟨0, Cwpos⟩))) st0)
      (({ tW := tapeBits W 0, pW := (W : ℕ),
          tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl .rewSc0)) (st0 + Cw)) := by
  intro M W
  have hloop : ∀ k ≤ Cw,
      DetExRun M w k
        (({ tW := tapeBits (Kw * L) 0, pW := (Kw * L : ℕ),
            tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
          (.inr (.inl (.const ⟨0, Cwpos⟩))) st0)
        (if hk : k < Cw then
          ({ tW := tapeBits (Kw * L + k) 0, pW := (Kw * L + k : ℕ),
              tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
            (.inr (.inl (.const ⟨k, hk⟩))) (st0 + k)
        else
          ({ tW := tapeBits W 0, pW := (W : ℕ),
              tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
            (.inr (.inl .rewSc0)) (st0 + Cw)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Cwpos, ↓reduceDIte, Nat.add_zero]
      exact DetRun.rfl false M w _
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      have hlt : k < Cw := by omega
      simp only [hlt, ↓reduceDIte] at ih'
      exact ih'.trans (initWN_const_loop_next tm b0 b10 b11 Kw Cw d Kwpos Cwpos v k hlt) rfl
  simpa only [lt_irrefl, ↓reduceDIte] using hloop Cw le_rfl

private theorem initWN_rewSc_rewW {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w ((1 + L + 1) + (1 + W + 1))
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl .rewSc0)) st0)
      (({ tW := tapeBits W 0, tSc := tapeBits L v } : TapeState kTM).toCfg
        (.inr (.inl .copyN)) (st0 + ((1 + L + 1) + (1 + W + 1)))) := by
  intro M W
  have hr1 : DetExRun M w 1
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl .rewSc0)) st0)
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) - 1 } :
        TapeState kTM).toCfg (.inr (.inl .rewSc)) (st0 + 1)) :=
    DetExRun.single M w rfl fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewSc0)) st0
        { next := .inr (.inl .rewSc), dSc := -1 } (Or.inl rfl) rfl]
      rfl
  have hr23 := DetRun.rew_down false M w (.inr (.inl .rewSc)) (.inr (.inl .rewW0))
    (fun p => { tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := p })
    ({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := 0 }) L (st0 + 1) rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewSc)) _
        { next := .inr (.inl .rewSc), dSc := -1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, initWNAct, mkWork_tSc, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewSc)) (st0 + 1 + L)
        { next := .inr (.inl .rewW0), dSc := 1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, initWNAct, mkWork_tSc,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < L))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, Nat.add_assoc])
  have hw1 : DetExRun M w 1
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := 0 } :
        TapeState kTM).toCfg (.inr (.inl .rewW0)) (st0 + 1 + (L + 1)))
      (({ tW := tapeBits W 0, pW := (W : ℕ) - 1, tSc := tapeBits L v, pSc := 0 } :
        TapeState kTM).toCfg (.inr (.inl .rewW)) (st0 + 1 + (L + 1) + 1)) :=
    DetExRun.single M w rfl fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewW0)) _
        { next := .inr (.inl .rewW), dW := -1 } (Or.inl rfl) rfl]
      rfl
  have hw23 := DetRun.rew_down false M w (.inr (.inl .rewW)) (.inr (.inl .copyN))
    (fun p => { tW := tapeBits W 0, pW := p, tSc := tapeBits L v })
    ({ tW := tapeBits W 0, tSc := tapeBits L v }) W (st0 + 1 + (L + 1) + 1) rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewW)) _
        { next := .inr (.inl .rewW), dW := -1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, initWNAct, mkWork_tW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewW)) _
        { next := .inr (.inl .copyN), dW := 1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, initWNAct, mkWork_tW,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, Nat.add_assoc])
  have hcomp := (((hr1.trans hr23 rfl).trans hw1 rfl).trans hw23 rfl)
  simpa only [Nat.add_assoc] using hcomp

private theorem initWN_buildW {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w (W + 1 + (1 + L + 1) + (1 + W + 1))
      (({ tSc := tapeBits L v } : TapeState kTM).toCfg (.inr (.inl (.mul ⟨0, Kwpos⟩))) st)
      (({ tW := tapeBits W 0, tSc := tapeBits L v } : TapeState kTM).toCfg
        (.inr (.inl .copyN)) (st + (W + 1 + (1 + L + 1) + (1 + W + 1)))) := by
  intro M W
  have hmul_all := DetExRun.iterate M w Kw
    (fun i =>
      ({ tW := tapeBits (Kw * i) 0, pW := (Kw * i : ℕ),
         tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * i))
    L (fun _ _ => rfl) fun i hi => by
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using
        initWN_mul_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos v i hi (st + Kw * i)
  have hmul0 : ({ tSc := tapeBits L v } : TapeState kTM).toCfg
      (.inr (.inl (.mul ⟨0, Kwpos⟩)) : AC0State Kw Cw d kTM StateTM) st =
      ({ tW := tapeBits (Kw * 0) 0, pW := (Kw * 0 : ℕ), tSc := tapeBits L v, pSc := (0 : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * 0) := by
    simp only [Nat.mul_zero, tapeBits_zero, Nat.cast_zero, add_zero]
  have hmul_end : DetExRun M w 1
      (({ tW := tapeBits (Kw * L) 0, pW := (Kw * L : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * L))
      (({ tW := tapeBits (Kw * L) 0, pW := (Kw * L : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl (.const ⟨0, Cwpos⟩))) (st + Kw * L + 1)) :=
    DetExRun.single M w rfl fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * L)
        { next := .inr (.inl (.const ⟨0, Cwpos⟩)) } (Or.inl rfl) (by
          dsimp only [M, ac0Machine]
          simp only [initWNAct, mkWork_tSc,
            tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  rw [hmul0]
  have h1 := ((hmul_all.trans hmul_end rfl).trans
    (initWN_const_loop tm b0 b10 b11 Kw Cw d Kwpos Cwpos v) rfl).trans
    (initWN_rewSc_rewW tm b0 b10 b11 Kw Cw d Kwpos Cwpos v) rfl
  have heq1 : Kw * L + 1 + Cw + (1 + L + 1 + (1 + (Kw * L + Cw) + 1)) =
      W + 1 + (1 + L + 1) + (1 + W + 1) := by
    dsimp only [W]
    omega
  have heq2 : st + Kw * L + 1 + Cw + (1 + L + 1 + (1 + (Kw * L + Cw) + 1)) =
      st + (W + 1 + (1 + L + 1) + (1 + W + 1)) := by
    dsimp only [W]
    omega
  rw [heq1, heq2] at h1
  simpa only [Nat.cast_zero] using h1

private theorem initWN_copy_pad {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v : ℕ) (hv : v < 2 ^ L) (hLW : L ≤ Kw * L + Cw) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w (L + 1 + (W - L) + 1)
      (({ tW := tapeBits W 0, tSc := tapeBits L v } : TapeState kTM).toCfg (.inr (.inl .copyN)) st0)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc0)) (st0 + (L + 1 + (W - L) + 1))) := by
  intro M W
  have hcopy := DetRun.fwd_up false M w (.inr (.inl .copyN)) (.inr (.inl .padN))
    (fun i =>
      { tN := tapeBits i v, pN := (i : ℤ), tW := tapeBits W 0, pW := (i : ℤ),
        tSc := tapeBits L v, pSc := (i : ℤ) })
    (fun _ => .inr (.inl .copyN))
    ({ tN := tapeBits L v, pN := (L : ℤ), tW := tapeBits W 0, pW := (L : ℤ),
       tSc := tapeBits L v, pSc := (L : ℤ) })
    L st0 rfl (fun _ _ => rfl)
    (fun i hi b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .copyN)) (st0 + i)
        { next := .inr (.inl .copyN), wN := some (some (v.testBit i)), dN := 1, dW := 1, dSc := 1 }
        (Or.inl rfl) (by
          dsimp only [M, ac0Machine]
          simp only [initWNAct, mkWork_tSc, tapeBits_at hi])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        tapeBits_update_bit, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .copyN)) (st0 + L) { next := .inr (.inl .padN) }
        (Or.inl rfl) (by
          dsimp only [M, ac0Machine]
          simp only [initWNAct, mkWork_tSc,
            tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L))])]
      rfl)
  rw [tapeBits_zero, Nat.cast_zero] at hcopy
  have hW_eq : L + (W - L) = W := by omega
  have hpad := DetRun.fwd_up false M w (.inr (.inl .padN)) (.inr (.inl .eraseSc0))
    (fun j =>
      { tN := tapeBits (L + j) v, pN := (L + j : ℕ), tW := tapeBits W 0,
        pW := (L + j : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) })
    (fun _ => .inr (.inl .padN))
    ({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
       tSc := tapeBits L v, pSc := (L : ℤ) - 1 })
    (W - L) (st0 + (L + 1)) rfl (fun _ _ => rfl)
    (fun j hj b => by
      have hbit : v.testBit (L + j) = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [next_toCfg_of_action M w b _ (.inr (.inl .padN)) (st0 + (L + 1) + j)
        { next := .inr (.inl .padN), wN := some (some false), dN := 1, dW := 1 } (Or.inl rfl) (by
          dsimp only [M, ac0Machine]
          simp only [initWNAct, mkWork_tW, tapeBits_at (by omega : L + j < W)])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        ← hbit, tapeBits_update_bit]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .padN)) (st0 + (L + 1) + (W - L))
        { next := .inr (.inl .eraseSc0), dN := -1, dW := -1, dSc := -1 } (Or.inl rfl) (by
          dsimp only [M, ac0Machine]
          simp only [hW_eq, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hW_eq, sub_eq_add_neg]
      congr 1)
  rw [Nat.add_zero, Nat.add_assoc] at hpad
  exact (show L + 1 + (W - L + 1) = L + 1 + (W - L) + 1 by omega) ▸ hcopy.trans hpad rfl

private theorem initWN_eraseSc_run {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} {L W st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (L + 1)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc)) st0)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1 } :
        TapeState kTM).toCfg (.inr (.inl .rewNW)) (st0 + (L + 1))) := by
  intro M
  have he := DetRun.rew_down false M w (.inr (.inl .eraseSc)) (.inr (.inl .rewNW))
    (fun p =>
      { tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
        tSc := tapeBits (p + 1).toNat v, pSc := p })
    ({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1 } :
      TapeState kTM) L st0 rfl
    (fun k hk b => by
      have hk1 : (((k : ℤ) + 1).toNat) = k + 1 := by omega
      have hk0 : (((k : ℤ) + -1) + 1).toNat = k := by omega
      rw [next_toCfg_of_action M w b _ (.inr (.inl .eraseSc)) _
        { next := .inr (.inl .eraseSc), wSc := some none, dSc := -1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, hk1, initWNAct, mkWork_tSc,
            tapeBits_at (by omega : k < k + 1)])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hk1, sub_eq_add_neg, hk0, tapeBits_update_none]
      rw [show st0 + (L - (k + 1)) + 1 = st0 + (L - k) by omega])
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .eraseSc)) (st0 + L)
        { next := .inr (.inl .rewNW), dSc := 1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, show ((-1 : ℤ) + 1).toNat = 0 from rfl, initWNAct, mkWork_tSc,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < 0))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        Int.toNat_zero, tapeBits_zero, neg_add_cancel]
      congr 1)
  rwa [show (((L : ℤ) - 1) + 1).toNat = L by omega] at he

private theorem initWN_rewNW_run {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} {W st0 : ℕ} (v : ℕ) (_hW1 : 1 ≤ W) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1 } :
        TapeState kTM).toCfg (.inr (.inl .rewNW)) st0)
      (({ tN := tapeBits W v, tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inl (.incN true))) (st0 + (W + 1))) := by
  intro M
  have hrw := DetRun.rew_down false M w (.inr (.inl .rewNW)) (.inr (.inl (.incN true)))
    (fun p => { tN := tapeBits W v, pN := p, tW := tapeBits W 0, pW := p })
    ({ tN := tapeBits W v, tW := tapeBits W 0 }) W st0 rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewNW)) _
        { next := .inr (.inl .rewNW), dN := -1, dW := -1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, initWNAct, mkWork_tW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewNW)) _
        { next := .inr (.inl (.incN true)), dN := 1, dW := 1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel]
      congr 1)
  exact hrw

private theorem initWN_eraseSc_rewNW {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} {L st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w ((1 + L + 1) + (W + 1))
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc0)) st0)
      (({ tN := tapeBits W v, tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inl (.incN true))) (st0 + ((1 + L + 1) + (W + 1)))) := by
  intro M W
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have he1 : DetExRun M w 1
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc0)) st0)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc)) (st0 + 1)) := DetExRun.single M w rfl fun b => by
    rw [next_toCfg_of_action M w b
      ({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM)
      (.inr (.inl .eraseSc0)) st0 { next := .inr (.inl .eraseSc) } (Or.inl rfl) rfl]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  have he23 := initWN_eraseSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) v (L := L)
    (st0 := st0 + 1)
  have hrw := initWN_rewNW_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) v
    (st0 := st0 + 1 + (L + 1)) hW1
  have htot := (he1.trans he23 rfl).trans hrw rfl
  rw [show 1 + (L + 1) + (W + 1) = (1 + L + 1) + (W + 1) by omega,
    show st0 + 1 + (L + 1) + (W + 1) = st0 + ((1 + L + 1) + (W + 1)) by omega] at htot
  exact htot

private def incPrefixTape (v W k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < W then
    some (if z.toNat < k then (incAcc v W).1.testBit z.toNat else v.testBit z.toNat)
  else none

private theorem incPrefixTape_zero (v W : ℕ) : incPrefixTape v W 0 = tapeBits W v := by
  funext z
  simp only [tapeBits, incPrefixTape, Nat.not_lt_zero, ↓reduceIte]

private theorem incPrefixTape_eq {v W : ℕ} (hv : v + 1 < 2 ^ W) :
    incPrefixTape v W W = tapeBits W (v + 1) := by
  funext z
  simp only [incPrefixTape, tapeBits]
  split_ifs with hz hlt
  · rw [incAcc_eq_succ hv]
  · exfalso
    exact hlt (by omega)
  · rfl

private theorem incPrefixTape_update (v W : ℕ) {k : ℕ} (hk : k < W) :
    Function.update (incPrefixTape v W k) (k : ℤ)
      (some (v.testBit k ^^ (incAcc v k).2)) = incPrefixTape v W (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    simp only [Function.update_self, incPrefixTape, Nat.cast_nonneg, Nat.cast_lt.mpr hk,
      and_self, ↓reduceIte, Int.toNat_natCast, Nat.lt_succ_self, incAcc_testBit hk]
  · rw [Function.update_of_ne hz, incPrefixTape, incPrefixTape]
    split_ifs with h1 h2 h3 <;> first | rfl | omega

private theorem initWN_rewEnd_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (({ tN := tapeBits W (v + 1), pN := (W : ℕ) - 1,
          tW := tapeBits W 0, pW := (W : ℕ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .rewEnd)) st0)
      (({ tN := tapeBits W (v + 1), tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inr (.inl .guessOutFwd))) (st0 + (W + 1))) :=
  DetRun.rew_down false (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w
    (.inr (.inl .rewEnd)) (.inr (.inr (.inl .guessOutFwd)))
    (fun p => { tN := tapeBits W (v + 1), pN := p, tW := tapeBits W 0, pW := p })
    ({ tN := tapeBits W (v + 1), tW := tapeBits W 0 }) W st0 rfl
    (fun k hk b => by
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewEnd)) _
        { next := .inr (.inl .rewEnd), dN := -1, dW := -1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, initWNAct, mkWork_tW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewEnd)) _
        { next := .inr (.inr (.inl .guessOutFwd)), dN := 1, dW := 1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel]
      congr 1)

private theorem initWN_inc_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v : ℕ) (hv : v + 1 < 2 ^ (Kw * L + Cw)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w (W + 1 + (W + 1))
      (({ tN := tapeBits W v, tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inl (.incN true))) st0)
      (({ tN := tapeBits W (v + 1), tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inr (.inl .guessOutFwd))) (st0 + (W + 1 + (W + 1)))) := by
  intro M W
  have hfwd := DetRun.fwd_up false M w (.inr (.inl (.incN true))) (.inr (.inl .rewEnd))
    (fun k => { tN := incPrefixTape v W k, pN := (k : ℤ), tW := tapeBits W 0, pW := (k : ℤ) })
    (fun k => .inr (.inl (.incN (incAcc v k).2)))
    ({ tN := tapeBits W (v + 1), pN := (W : ℤ) - 1, tW := tapeBits W 0, pW := (W : ℤ) - 1 })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      have hread : incPrefixTape v W k (k : ℤ) = some (v.testBit k) := by
        simp only [incPrefixTape, Nat.cast_nonneg, Nat.cast_lt.mpr hk, and_self, ↓reduceIte,
          Int.toNat_natCast, lt_irrefl]
      rw [next_toCfg_of_action M w b _ (.inr (.inl (.incN (incAcc v k).2))) (st0 + k)
        { next := .inr (.inl (.incN (v.testBit k && (incAcc v k).2))),
          wN := some (some (v.testBit k ^^ (incAcc v k).2)), dN := 1, dW := 1 }
        (Or.inl rfl) (by
          simp only [M, ac0Machine, initWNAct, mkWork_tW, mkWork_tN, tapeBits_at hk, hread,
            Option.getD_some])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        incPrefixTape_update v W hk, incAcc, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inl .rewEnd), dN := -1, dW := -1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg, incPrefixTape_eq (W := W) hv]
      congr 1)
  rw [incPrefixTape_zero, Nat.cast_zero] at hfwd
  have hrew := initWN_rewEnd_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st0 + (W + 1)) v
  rw [show ((W : ℕ) : ℤ) - 1 = (W : ℤ) - 1 from rfl] at hrew
  exact (Nat.add_assoc st0 (W + 1) (W + 1)) ▸ (hfwd.trans hrew rfl)

private theorem init_prefix_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} (hw : 2 ≤ w.length)
    (hW : w.length < 2 ^ (Kw * Nat.size (w.length - 1) + Cw)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    let W := Kw * L + Cw
    let Tinit := (6 * L + 4) + ((W + 1 + (1 + L + 1) + (1 + W + 1)) +
      (L + 1 + (W - L) + 1) + ((1 + L + 1) + (W + 1)) + (W + 1 + (W + 1)))
    DetExRun M w Tinit M.initCfg
      (({ tN := tapeBits W w.length, tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inr (.inl .guessOutFwd))) Tinit) := by
  intro M L W Tinit
  rcases w with _ | ⟨bFirst, _ | ⟨bSecond, w''⟩⟩
  · simp only [List.length_nil] at hw
    omega
  · simp only [List.length_cons, List.length_nil] at hw
    omega
  · have hfm1 := findMax_doubling tm b0 b10 b11 Kw Cw d Kwpos Cwpos (bFirst := bFirst)
      (bSecond := bSecond) (w'' := w'')
    have hfm2 := findMax_binsearch tm b0 b10 b11 Kw Cw d Kwpos Cwpos hw
    have hfm3 := findMax_copy_and_erase tm b0 b10 b11 Kw Cw d Kwpos Cwpos hw
    have hfm : DetExRun M (bFirst :: bSecond :: w'') (6 * L + 4) M.initCfg
        (({ tSc := tapeBits L ((bFirst :: bSecond :: w'').length - 1) } : TapeState kTM).toCfg
          (.inr (.inl (.mul ⟨0, Kwpos⟩))) (6 * L + 4)) := by
      have hc := (hfm1.trans hfm2 rfl).trans hfm3 rfl
      have hL1 : 1 ≤ L := Nat.size_pos.mpr (by simp)
      exact (show 2 + 2 * (L - 1) + 3 + 2 * (L - 1) + (1 + L + 1 + L + 1) = 6 * L + 4 by
        omega) ▸ hc
    have hLW : L ≤ W := by
      have h1 : L ≤ Kw * L := Nat.le_mul_of_pos_left L Kwpos
      omega
    have hlt : (bFirst :: bSecond :: w'').length - 1 < 2 ^ L := Nat.lt_size_self _
    have hinc_lt : (bFirst :: bSecond :: w'').length - 1 + 1 < 2 ^ W := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ (bFirst :: bSecond :: w'').length)] using hW
    have hi1 := initWN_buildW tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      (w := bFirst :: bSecond :: w'') (L := L) (st := 6 * L + 4)
      ((bFirst :: bSecond :: w'').length - 1)
    have hi2 := initWN_copy_pad tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      (w := bFirst :: bSecond :: w'')
      (st0 := 6 * L + 4 + (W + 1 + (1 + L + 1) + (1 + W + 1)))
      ((bFirst :: bSecond :: w'').length - 1) hlt hLW
    have hi3 := initWN_eraseSc_rewNW tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      (w := bFirst :: bSecond :: w'') (L := L)
      (st0 := 6 * L + 4 + (W + 1 + (1 + L + 1) + (1 + W + 1)) + (L + 1 + (W - L) + 1))
      ((bFirst :: bSecond :: w'').length - 1)
    have hi4 := initWN_inc_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      (w := bFirst :: bSecond :: w'')
      (st0 := 6 * L + 4 + (W + 1 + (1 + L + 1) + (1 + W + 1)) + (L + 1 + (W - L) + 1) +
        ((1 + L + 1) + (W + 1)))
      ((bFirst :: bSecond :: w'').length - 1) hinc_lt
    have hfin := (((hfm.trans hi1 rfl).trans hi2 rfl).trans hi3 rfl).trans hi4 rfl
    have hlen : (bFirst :: bSecond :: w'').length - 1 + 1 = (bFirst :: bSecond :: w'').length :=
      Nat.sub_add_cancel (by omega)
    have hT : (6 * L + 4) + (W + 1 + (1 + L + 1) + (1 + W + 1)) + (L + 1 + (W - L) + 1) +
        ((1 + L + 1) + (W + 1)) + (W + 1 + (W + 1)) = Tinit := by
      dsimp only [Tinit]
      omega
    rw [hlen, hT] at hfin
    exact hfin

/-! ### Phase 3: Register primitives (`guess`, `cmp`, `sub`, `moveU'ToU`, `erase`, `copyIdx`) -/

private theorem foldCmp_lt_iff {u n W : ℕ} (hu : u < 2 ^ W) (hn : n < 2 ^ W) :
    foldCmp u n W = .lt ↔ u < n := by
  rw [foldCmp_eq_compare, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hn]
  simp only [Ord.compare, compareOfLessAndEq]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun hc => (by cases hc), fun hn => absurd hn h1⟩
  · exact ⟨fun hc => (by cases hc), fun hn => absurd hn h1⟩

private theorem eval_cmp_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (hu : u < 2 ^ W) (hn : n < 2 ^ W)
    (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpN : ts.pN = 0) (hpU : ts.pU = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ : EvalSt d :=
      if u < n then .copyIdx r neg
      else if hr : r.val = 0 then .rej
      else .subFwd ⟨r.val - 1, by omega⟩ neg false
    DetExRun M w (W + 1)
      (({ ts with pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.cmpRew r neg (foldCmp u n W))))) st0)
      (ts.toCfg (.inr (.inr (.inl nextQ))) (st0 + (W + 1))) := by
  intro M nextQ
  exact DetRun.rew_down false M w (.inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))))
    (.inr (.inr (.inl nextQ))) (fun p => { ts with pW := p, pU := p, pN := p }) ts W st0 rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))), dW := -1, dU := -1, dN := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      have hact_eq : (if foldCmp u n W = .lt then EvalSt.copyIdx r neg
          else if hr : r.val = 0 then EvalSt.rej
          else EvalSt.subFwd ⟨r.val - 1, by omega⟩ neg false) = nextQ := by
        by_cases h : u < n <;> simp only [nextQ, foldCmp_lt_iff hu hn, h, ↓reduceIte]
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl nextQ)), dW := 1, dU := 1, dN := 1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))]
          rw [← hact_eq]
          split_ifs <;> rfl)]
      have hts1 : ({ ts with pW := -1 + 1, pU := -1 + 1, pN := -1 + 1 } : TapeState kTM) = ts := by
        cases ts
        simp_all
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero, hts1,
        Nat.add_assoc])

private theorem eval_cmp_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (_hW : 0 < W) (hu : u < 2 ^ W) (hn : n < 2 ^ W)
    (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ : EvalSt d :=
      if u < n then .copyIdx r neg
      else if hr : r.val = 0 then .rej
      else .subFwd ⟨r.val - 1, by omega⟩ neg false
    DetExRun M w (1 + W + 1 + W + 1) (ts.toCfg (.inr (.inr (.inl (.checkInput r neg)))) st0)
      (ts.toCfg (.inr (.inr (.inl nextQ))) (st0 + (1 + W + 1 + W + 1))) := by
  intro M nextQ
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.cmpFwd r neg .eq))))
    (.inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))))
    (fun k => { ts with pW := (k : ℤ), pU := (k : ℤ), pN := (k : ℤ) })
    (fun k => .inr (.inr (.inl (.cmpFwd r neg (foldCmp u n k)))))
    ({ ts with pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1 })
    W (st0 + 1) rfl (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + 1 + k)
        { next := .inr (.inr (.inl (.cmpFwd r neg (updateCmp (foldCmp u n k) (u.testBit k)
            (n.testBit k))))), dW := 1, dU := 1, dN := 1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, evalAct, mkWork_tW, mkWork_tU, mkWork_tN,
          htW, htU, htN, tapeBits_at hk, Option.getD_some])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        foldCmp, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + 1 + W)
        { next := .inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))), dW := -1, dU := -1, dN := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1)
  have hts0 : ({ ts with pW := (0 : ℤ), pU := (0 : ℤ), pN := (0 : ℤ) } : TapeState kTM) = ts := by
    cases ts
    simp_all
  rw [Nat.cast_zero, hts0] at hfwd
  have hrew := eval_cmp_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1 + (W + 1))
    hu hn r neg ts htW hpW hpN hpU
  have hres := ((DetExRun.single M w rfl fun b => by
    rw [next_toCfg_of_action M w b ts (.inr (.inr (.inl (.checkInput r neg)))) st0
      { next := .inr (.inr (.inl (.cmpFwd r neg .eq))) } (Or.inl rfl) rfl]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]).trans
    hfwd rfl).trans hrew rfl
  rw [show 1 + (W + 1) + (W + 1) = 1 + W + 1 + W + 1 by omega,
    show st0 + 1 + (W + 1) + (W + 1) = st0 + (1 + W + 1 + W + 1) by omega] at hres
  exact hres

private def subPrefixTape (u n _W k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < k then some ((subAcc u n k).1.testBit z.toNat) else none

private theorem subPrefixTape_zero (u n W : ℕ) : subPrefixTape u n W 0 = fun _ => none := by
  funext z
  simp only [subPrefixTape]
  rw [ite_eq_right_iff]
  intro h
  omega

private theorem subPrefixTape_update {u n W k : ℕ} :
    Function.update (subPrefixTape u n W k) (k : ℤ)
      (some (subBit (u.testBit k) (n.testBit k) (subAcc u n k).2)) =
    subPrefixTape u n W (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    rw [Function.update_self]
    simp only [subPrefixTape, Nat.cast_nonneg, Nat.cast_lt.mpr (Nat.lt_succ_self k), and_self,
      ↓reduceIte, Int.toNat_natCast, (subAcc_spec u n (k + 1)).2.2 k (Nat.lt_succ_self k)]
  · rw [Function.update_of_ne hz, subPrefixTape, subPrefixTape]
    split_ifs with h1 h2
    · have hk : z.toNat < k := by omega
      simp only [subAcc_testBit_lt hk, subAcc_testBit_lt (Nat.lt_succ_of_lt hk)]
    · omega
    · omega
    · rfl

private theorem subPrefixTape_eq {u n W : ℕ} (hu : u < 2 ^ W) (hn : n ≤ u) :
    subPrefixTape u n W W = tapeBits W (u - n) := by
  funext z
  simp only [subPrefixTape, tapeBits]
  split_ifs with hz
  · rw [subAcc_eq_sub hu hn]
  · rfl

private theorem alt_or_of_eq {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {q : State} {b : Bool} (h : M.kind q = if b then .universal else .existential) :
    M.kind q = .existential ∨ M.kind q = .universal := by
  cases b <;> simp only [h, Bool.false_eq_true, ↓reduceIte, or_true, true_or]

private theorem eval_sub_fwd {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (hu : u < 2 ^ W) (hn : n ≤ u)
    (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0)
    (htG : ts.tG = fun _ => none) (hpG : ts.pG = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (ts.toCfg (.inr (.inr (.inl (.subFwd r' neg false)))) st0)
      (({ ts with
          pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1,
          tG := tapeBits W (u - n), pG := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.subRew r' neg)))) (st0 + (W + 1))) := by
  intro M
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.subFwd r' neg false))))
    (.inr (.inr (.inl (.subRew r' neg))))
    (fun k =>
      ({ ts with
          pW := (k : ℤ), pU := (k : ℤ), pN := (k : ℤ),
          tG := subPrefixTape u n W k, pG := (k : ℤ) } : TapeState kTM))
    (fun k => .inr (.inr (.inl (.subFwd r' neg (subAcc u n k).2))))
    ({ ts with
        pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1,
        tG := tapeBits W (u - n), pG := (W : ℤ) - 1 })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl (.subFwd r' neg (subAcc u n k).2))))
        (st0 + k)
        { next := .inr (.inr (.inl (.subFwd r' neg
          (subBorrow (u.testBit k) (n.testBit k) (subAcc u n k).2)))),
          wG := some (some (subBit (u.testBit k) (n.testBit k) (subAcc u n k).2)),
          dW := 1, dU := 1, dN := 1, dG := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, mkWork_tU, mkWork_tN,
          htW, htU, htN, tapeBits_at hk, Option.getD_some])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        subPrefixTape_update, subAcc, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.subRew r' neg))), dW := -1, dU := -1, dN := -1, dG := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        subPrefixTape_eq hu hn, sub_eq_add_neg, Nat.add_assoc])
  have hts0 : ({ ts with
      pW := (0 : ℤ), pU := (0 : ℤ), pN := (0 : ℤ),
      tG := subPrefixTape u n W 0, pG := (0 : ℤ) } : TapeState kTM) = ts := by
    cases ts
    simp_all [subPrefixTape_zero]
  rw [Nat.cast_zero, hts0] at hfwd
  exact hfwd

private theorem eval_sub_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (hu : u < 2 ^ W) (hn : n ≤ u)
    (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0)
    (htG : ts.tG = fun _ => none) (hpG : ts.pG = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + W + 1)
      (ts.toCfg (.inr (.inr (.inl (.subFwd r' neg false)))) st0)
      (({ ts with tG := tapeBits W (u - n) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))))
        (st0 + (W + 1 + W + 1))) := by
  intro M
  have hfwd := eval_sub_fwd tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
    hu hn r' neg ts htN hpN htW hpW htU hpU htG hpG
  have hrew := DetRun.rew_down false M w (.inr (.inr (.inl (.subRew r' neg))))
    (.inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))))
    (fun p => { ts with pW := p, pU := p, pN := p, tG := tapeBits W (u - n), pG := p })
    ({ ts with tG := tapeBits W (u - n) }) W (st0 + (W + 1)) rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.subRew r' neg))), dW := -1, dU := -1, dN := -1, dG := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + (W + 1) + W)
        { next := .inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩,
            .initBnd))), dW := 1, dU := 1, dN := 1, dG := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, Nat.add_assoc, show ({ ts with
            tG := tapeBits W (u - n), pW := 0, pU := 0, pN := 0, pG := 0 } : TapeState kTM) =
            { ts with tG := tapeBits W (u - n) } from by
          cases ts
          simp_all])
  rw [Nat.add_assoc] at hrew
  exact hfwd.trans hrew rfl

private theorem tapeBits_lsbValue_snoc (bs : List Bool) (b : Bool) :
    Function.update (tapeBits bs.length (lsbValue bs)) (bs.length : ℤ) (some b) =
      tapeBits (bs ++ [b]).length (lsbValue (bs ++ [b])) := by
  have hlen : (bs ++ [b]).length = bs.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  have hlt_snoc : bs.length < (bs ++ [b]).length := by
    rw [hlen]
    omega
  rw [hlen]
  funext z
  by_cases hz : z = (bs.length : ℤ)
  · subst hz
    simp only [Function.update_self, tapeBits, Nat.cast_nonneg, Nat.cast_add, Nat.cast_one,
      lt_add_one, and_self, ↓reduceIte, Int.toNat_natCast, testBit_lsbValue,
      List.getD_eq_getElem _ _ hlt_snoc,
      List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
  · rw [Function.update_of_ne hz, tapeBits, tapeBits]
    by_cases h1 : 0 ≤ z ∧ z < (bs.length : ℤ)
    · have h2 : 0 ≤ z ∧ z < ((bs.length + 1 : ℕ) : ℤ) := ⟨h1.1, by omega⟩
      have hz_lt : z.toNat < bs.length := by omega
      have hzt : z.toNat < (bs ++ [b]).length := lt_trans hz_lt hlt_snoc
      simp only [h1, h2, and_self, ↓reduceIte, testBit_lsbValue,
        List.getD_eq_getElem _ _ hz_lt,
        List.getD_eq_getElem _ _ hzt,
        List.getElem_append_left hz_lt]
    · have h2 : ¬ (0 ≤ z ∧ z < ((bs.length + 1 : ℕ) : ℤ)) := by omega
      simp only [h1, h2, ↓reduceIte]

private theorem eval_guessU'_post {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool)
    (qFwd qRew : EvalSt d) (qEnd : AC0State Kw Cw d kTM StateTM)
    (hkFwd : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qFwd))) = if isUniv then .universal else .existential)
    (hkRew : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qRew))) = if isUniv then .universal else .existential)
    (hactFwd : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qFwd ib wN wW wU wU' b =
      match wW with
      | some _ => { next := .inr (.inr (.inl qFwd)), wU' := some (some b), dW := 1, dU' := 1 }
      | none => { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 })
    (hactRew : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qRew ib wN wW wU wU' b =
      match wW with
      | some _ => { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 }
      | none => { next := qEnd, dW := 1, dU' := 1 })
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpU' : ts.pU' = 0)
    (bs : List Bool) (hbs : bs.length = W) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetRun isUniv M w (W + 2)
      (({ ts with
            tU' := tapeBits bs.length (lsbValue bs), pW := (bs.length : ℤ),
            pU' := (bs.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inl qFwd))) (st0 + bs.length))
      (({ ts with tU' := tapeBits W (lsbValue bs) } : TapeState kTM).toCfg qEnd
        (st0 + (2 * W + 2))) := by
  intro M
  have hts1 : ({ ts with tU' := tapeBits W (lsbValue bs), pW := 0, pU' := 0 } : TapeState kTM) =
      { ts with tU' := tapeBits W (lsbValue bs) } := by
    cases ts
    simp_all
  have hsw : DetRun isUniv M w 1
      (({ ts with
            tU' := tapeBits bs.length (lsbValue bs), pW := (bs.length : ℤ),
            pU' := (bs.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inl qFwd))) (st0 + bs.length))
      (({ ts with
            tU' := tapeBits W (lsbValue bs), pW := (W : ℤ) - 1,
            pU' := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl qRew))) (st0 + W + 1)) := by
    refine DetRun.single isUniv M w hkFwd fun b => ?_
    rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qFwd))) (st0 + bs.length)
      { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 } (alt_or_of_eq hkFwd)
      (by simp only [M, ac0Machine, mkWork_tW, htW, hbs,
        tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W)), hactFwd])]
    simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
      hbs, sub_eq_add_neg]
  have hrew := DetRun.rew_down isUniv M w (.inr (.inr (.inl qRew))) qEnd
    (fun p => { ts with tU' := tapeBits W (lsbValue bs), pW := p, pU' := p })
    ({ ts with tU' := tapeBits W (lsbValue bs) }) W (st0 + W + 1) hkRew
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qRew))) _
        { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 } (alt_or_of_eq hkRew)
        (by simp only [M, ac0Machine, mkWork_tW, htW, tapeBits_at hk, hactRew])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero,
        add_zero, sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qRew))) _
        { next := qEnd, dW := 1, dU' := 1 } (alt_or_of_eq hkRew) (by
          simp only [M, ac0Machine, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W)), hactRew])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, hts1]
      congr 1)
  rw [show st0 + W + 1 + (W + 1) = st0 + (2 * W + 2) by omega] at hrew
  exact (show 1 + (W + 1) = W + 2 by omega) ▸ hsw.trans hrew hkRew

private theorem eval_guessU'_generic {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool)
    (qFwd qRew : EvalSt d) (qEnd : AC0State Kw Cw d kTM StateTM)
    (hkFwd : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qFwd))) = if isUniv then .universal else .existential)
    (hkRew : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qRew))) = if isUniv then .universal else .existential)
    (hactFwd : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qFwd ib wN wW wU wU' b =
      match wW with
      | some _ => { next := .inr (.inr (.inl qFwd)), wU' := some (some b), dW := 1, dU' := 1 }
      | none => { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 })
    (hactRew : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qRew ib wN wW wU wU' b =
      match wW with
      | some _ => { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 }
      | none => { next := qEnd, dW := 1, dU' := 1 })
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU' : ts.tU' = fun _ => none) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let c0 := ts.toCfg (.inr (.inr (.inl qFwd))) st0
    let cEnd v := ({ ts with tU' := tapeBits W v } : TapeState kTM).toCfg qEnd (st0 + (2 * W + 2))
    (∀ coins, coins.length = 2 * W + 2 → ∃ v < 2 ^ W,
      M.stepCoins w coins c0 = cEnd v ∧
      M.altCount w coins c0 ≤
        if M.kind qEnd = (if isUniv then .existential else .universal) then 1 else 0) ∧
    (∀ rem, M.AcceptsWithin w (2 * W + 2 + rem) c0 ↔
      if isUniv then ∀ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)
      else ∃ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)) := by
  intro M c0 cEnd
  let cfgFwd (bs : List Bool) :=
    ({ ts with
        tU' := tapeBits bs.length (lsbValue bs), pW := (bs.length : ℤ),
        pU' := (bs.length : ℤ) } : TapeState kTM).toCfg
      (.inr (.inr (.inl qFwd)) : AC0State Kw Cw d kTM StateTM) (st0 + bs.length)
  have hc0 : cfgFwd [] = c0 := by
    simp only [cfgFwd, c0, List.length_nil, tapeBits_zero, Nat.cast_zero, add_zero]
    congr 1
    cases ts
    simp_all
  have hspec := guess_run_spec isUniv M w W (W + 2) cfgFwd cEnd (fun _ _ => hkFwd)
    (fun bs b hlen => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qFwd))) (st0 + bs.length)
        { next := .inr (.inr (.inl qFwd)), wU' := some (some b), dW := 1, dU' := 1 }
        (alt_or_of_eq hkFwd)
        (by simp only [M, ac0Machine, mkWork_tW, htW, tapeBits_at hlen, hactFwd])]
      simp only [cfgFwd, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero,
        add_zero, tapeBits_lsbValue_snoc, List.length_append, List.length_singleton, Nat.cast_add,
        Nat.cast_one, Nat.add_assoc])
    (fun bs hbs => eval_guessU'_post tm b0 b10 b11 Kw Cw d Kwpos Cwpos isUniv qFwd qRew qEnd
      hkFwd hkRew hactFwd hactRew ts htW hpW hpU' bs hbs)
  rw [hc0, show W + (W + 2) = 2 * W + 2 by omega] at hspec
  exact hspec

private theorem eval_guessOut_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU' : ts.tU' = fun _ => none) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM :=
      .inr (.inr (.inr (⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩, .initBnd)))
    let c0 := ts.toCfg (.inr (.inr (.inl .guessOutFwd)) : AC0State Kw Cw d kTM StateTM) st0
    let cEnd v := ({ ts with tU' := tapeBits W v } : TapeState kTM).toCfg qEnd (st0 + (2 * W + 2))
    (∀ coins, coins.length = 2 * W + 2 → ∃ v < 2 ^ W,
      M.stepCoins w coins c0 = cEnd v ∧ M.altCount w coins c0 = 0) ∧
    (∀ rem, M.AcceptsWithin w (2 * W + 2 + rem) c0 ↔
      ∃ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)) := by
  intro M qEnd c0 cEnd
  have h := eval_guessU'_generic tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    false .guessOutFwd .guessOutRew qEnd rfl rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    ts htW hpW htU' hpU'
  refine ⟨fun coins hc => ?_,
    fun rem => by simpa only [Bool.false_eq_true, ↓reduceIte] using h.2 rem⟩
  obtain ⟨v, hv, hs, ha⟩ := h.1 coins hc
  simp only [Bool.false_eq_true, ↓reduceIte] at ha
  exact ⟨v, hv, hs, Nat.le_zero.mp ha⟩

private theorem eval_guessNot_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU' : ts.tU' = fun _ => none) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM :=
      .inr (.inr (.inr (⟨false, 2, .tapeG, .const0, .tapeU', .afterEdge false r' (!neg)⟩,
        .initBnd)))
    let c0 := ts.toCfg (.inr (.inr (.inl (.guessNotFwd r' neg))) : AC0State Kw Cw d kTM StateTM) st0
    let cEnd v := ({ ts with tU' := tapeBits W v } : TapeState kTM).toCfg qEnd (st0 + (2 * W + 2))
    (∀ coins, coins.length = 2 * W + 2 → ∃ v < 2 ^ W,
      M.stepCoins w coins c0 = cEnd v ∧ M.altCount w coins c0 = 0) ∧
    (∀ rem, M.AcceptsWithin w (2 * W + 2 + rem) c0 ↔
      ∃ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)) := by
  intro M qEnd c0 cEnd
  have h := eval_guessU'_generic tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    false (.guessNotFwd r' neg) (.guessNotRew r' neg) qEnd rfl rfl (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) ts htW hpW htU' hpU'
  refine ⟨fun coins hc => ?_,
    fun rem => by simpa only [Bool.false_eq_true, ↓reduceIte] using h.2 rem⟩
  obtain ⟨v, hv, hs, ha⟩ := h.1 coins hc
  simp only [Bool.false_eq_true, ↓reduceIte] at ha
  exact ⟨v, hv, hs, Nat.le_zero.mp ha⟩

private theorem eval_guessU'_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool) (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU' : ts.tU' = fun _ => none) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM :=
      .inr (.inr (.inr
        (⟨isUniv, 2, .tapeG, .tapeJ, .tapeU', .afterEdge isUniv r' neg⟩, .initBnd)))
    let c0 :=
      ts.toCfg (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg))) : AC0State Kw Cw d kTM StateTM) st0
    let cEnd v := ({ ts with tU' := tapeBits W v } : TapeState kTM).toCfg qEnd (st0 + (2 * W + 2))
    (∀ coins, coins.length = 2 * W + 2 → ∃ v < 2 ^ W,
      M.stepCoins w coins c0 = cEnd v ∧ M.altCount w coins c0 = 0) ∧
    (∀ rem, M.AcceptsWithin w (2 * W + 2 + rem) c0 ↔
      if isUniv then ∀ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)
      else ∃ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)) := by
  intro M qEnd c0 cEnd
  have h := eval_guessU'_generic tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    isUniv (.guessU'Fwd isUniv r' neg) (.guessU'Rew isUniv r' neg) qEnd
    (by cases isUniv <;> rfl) (by cases isUniv <;> rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ts htW hpW htU' hpU'
  refine ⟨fun coins hc => ?_, h.2⟩
  obtain ⟨v, hv, hs, ha⟩ := h.1 coins hc
  refine ⟨v, hv, hs, Nat.le_zero.mp ?_⟩
  cases isUniv
  · simp only [Bool.false_eq_true, ↓reduceIte] at ha
    exact ha
  · simp only [↓reduceIte] at ha
    exact ha

private theorem eval_guessJ_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool) (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpJ : ts.pJ = 0) (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetRun isUniv M w (W + 1)
      (({ ts with tJ := tapeBits W v, pW := (W : ℤ) - 1, pJ := (W : ℤ) - 1 } :
        TapeState kTM).toCfg (.inr (.inr (.inl (.guessJRew isUniv r' neg)))) (st0 + W + 1))
      (({ ts with tJ := tapeBits W v } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))) (st0 + (2 * W + 2))) := by
  intro M
  have hk_or : M.kind (.inr (.inr (.inl (.guessJRew isUniv r' neg)))) = .existential ∨
      M.kind (.inr (.inr (.inl (.guessJRew isUniv r' neg)))) = .universal :=
    alt_or_of_eq (b := isUniv) (by cases isUniv <;> rfl)
  have hrew := DetRun.rew_down isUniv M w (.inr (.inr (.inl (.guessJRew isUniv r' neg))))
    (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg))))
    (fun p => { ts with tJ := tapeBits W v, pW := p, pJ := p }) ({ ts with tJ := tapeBits W v })
    W (st0 + W + 1) (by cases isUniv <;> rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.guessJRew isUniv r' neg))), dW := -1, dJ := -1 }
        hk_or
        (by simp only [M, ac0Machine, mkWork_tW, htW, tapeBits_at hk, evalAct])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.guessU'Fwd isUniv r' neg))), dW := 1, dJ := 1 }
        hk_or (by
          simp only [M, ac0Machine, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W)), evalAct])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel]
      congr 1
      cases ts
      simp_all)
  simpa only [show st0 + W + 1 + (W + 1) = st0 + (2 * W + 2) by omega] using hrew

private theorem eval_guessJ_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool) (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (htJ : ts.tJ = fun _ => none) (hpJ : ts.pJ = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM := .inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))
    let c0 :=
      ts.toCfg (.inr (.inr (.inl (.guessJFwd isUniv r' neg))) : AC0State Kw Cw d kTM StateTM) st0
    let cEnd j := ({ ts with tJ := tapeBits W j } : TapeState kTM).toCfg qEnd (st0 + (2 * W + 2))
    (∀ coins, coins.length = 2 * W + 2 → ∃ j < 2 ^ W,
      M.stepCoins w coins c0 = cEnd j ∧ M.altCount w coins c0 = 0) ∧
    (∀ rem, M.AcceptsWithin w (2 * W + 2 + rem) c0 ↔
      if isUniv then ∀ j < 2 ^ W, M.AcceptsWithin w rem (cEnd j)
      else ∃ j < 2 ^ W, M.AcceptsWithin w rem (cEnd j)) := by
  intro M qEnd c0 cEnd
  let cfgFwd (bs : List Bool) :=
    ({ ts with
        tJ := tapeBits bs.length (lsbValue bs), pW := (bs.length : ℤ),
        pJ := (bs.length : ℤ) } : TapeState kTM).toCfg
      (.inr (.inr (.inl (.guessJFwd isUniv r' neg))) : AC0State Kw Cw d kTM StateTM)
      (st0 + bs.length)
  have hc0 : cfgFwd [] = c0 := by
    simp only [cfgFwd, c0, List.length_nil, tapeBits_zero, Nat.cast_zero, add_zero]
    congr 1
    cases ts
    simp_all
  have hspec := guess_run_spec isUniv M w W (W + 2) cfgFwd cEnd (fun _ _ => by cases isUniv <;> rfl)
    (fun bs b hlen => by
      rw [next_toCfg_of_action M w b
        ({ ts with
            tJ := tapeBits bs.length (lsbValue bs), pW := (bs.length : ℤ),
            pJ := (bs.length : ℤ) } : TapeState kTM)
        (.inr (.inr (.inl (.guessJFwd isUniv r' neg)))) (st0 + bs.length)
        { next := .inr (.inr (.inl (.guessJFwd isUniv r' neg))),
          wJ := some (some b), dW := 1, dJ := 1 }
        (alt_or_of_eq (b := isUniv) (by cases isUniv <;> rfl))
        (by simp only [M, ac0Machine, mkWork_tW, htW, tapeBits_at hlen, evalAct])]
      simp only [cfgFwd, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero,
        add_zero, tapeBits_lsbValue_snoc, List.length_append, List.length_singleton, Nat.cast_add,
        Nat.cast_one, Nat.add_assoc])
    (fun bs hbs => by
      have hsw : DetRun isUniv M w 1 (cfgFwd bs)
          (({ ts with
              tJ := tapeBits W (lsbValue bs), pW := (W : ℤ) - 1,
              pJ := (W : ℤ) - 1 } : TapeState kTM).toCfg
            (.inr (.inr (.inl (.guessJRew isUniv r' neg)))) (st0 + W + 1)) := by
        refine DetRun.single isUniv M w (by cases isUniv <;> rfl) fun b => ?_
        dsimp only [cfgFwd]
        rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl (.guessJFwd isUniv r' neg))))
          (st0 + bs.length)
          { next := .inr (.inr (.inl (.guessJRew isUniv r' neg))), dW := -1, dJ := -1 }
          (alt_or_of_eq (b := isUniv) (by cases isUniv <;> rfl)) (by
            simp only [M, ac0Machine, mkWork_tW, htW, hbs,
              tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W)), evalAct])]
        simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
          hbs, sub_eq_add_neg]
      have hrew := eval_guessJ_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
        isUniv r' neg ts htW hpW hpJ (lsbValue bs)
      exact (show 1 + (W + 1) = W + 2 by omega) ▸ hsw.trans hrew (by cases isUniv <;> rfl))
  rw [hc0, show W + (W + 2) = 2 * W + 2 by omega] at hspec
  refine ⟨fun coins hc => ?_, hspec.2⟩
  obtain ⟨j, hj, hs, ha⟩ := hspec.1 coins hc
  refine ⟨j, hj, hs, Nat.le_zero.mp ?_⟩
  cases isUniv
  · simp only [Bool.false_eq_true, ↓reduceIte] at ha
    exact ha
  · simp only [↓reduceIte] at ha
    exact ha

private def clearPrefix (t0 : ℤ → Option Bool) (k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < k then none else t0 z

private theorem clearPrefix_zero (t0 : ℤ → Option Bool) : clearPrefix t0 0 = t0 := by
  funext z
  simp only [clearPrefix, Nat.cast_zero]
  rw [ite_eq_right_iff]
  intro h
  omega

private theorem clearPrefix_eq {t0 : ℤ → Option Bool} {W : ℕ}
    (ht0 : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → t0 z = none) :
    clearPrefix t0 W = fun _ => none := by
  funext z
  simp only [clearPrefix]
  split_ifs with h
  · rfl
  · exact ht0 z h

private theorem clearPrefix_update (t0 : ℤ → Option Bool) (k : ℕ) :
    Function.update (clearPrefix t0 k) (k : ℤ) none = clearPrefix t0 (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    rw [Function.update_self, clearPrefix]
    simp only [Nat.cast_nonneg, Nat.cast_add, Nat.cast_one, lt_add_one, and_self, ↓reduceIte]
  · rw [Function.update_of_ne hz, clearPrefix, clearPrefix]
    split_ifs with h1 h2 <;> first | rfl | omega

private theorem eval_eraseG_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htG : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → ts.tG z = none) (hpG : ts.pG = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + (W + 1))
      (ts.toCfg (.inr (.inr (.inl (.eraseGJ1Fwd r' neg)))) st0)
      (({ ts with tG := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.eraseGJ2Fwd r' neg)))) (st0 + (W + 1 + (W + 1)))) := by
  intro M
  have hts0 : ({ ts with pW := (0 : ℤ), tG := clearPrefix ts.tG 0, pG := (0 : ℤ) } :
      TapeState kTM) = ts := by
    cases ts
    dsimp only at hpW hpG
    simp [hpW, hpG, clearPrefix_zero]
  have hts1 : ({ ts with tG := fun _ => none, pW := 0, pG := 0 } : TapeState kTM) =
      { ts with tG := fun _ => none } := by
    cases ts
    dsimp only at hpW hpG
    simp [hpW, hpG]
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.eraseGJ1Fwd r' neg))))
    (.inr (.inr (.inl (.eraseGJ1Rew r' neg))))
    (fun k => { ts with pW := (k : ℤ), tG := clearPrefix ts.tG k, pG := (k : ℤ) })
    (fun _ => .inr (.inr (.inl (.eraseGJ1Fwd r' neg))))
    ({ ts with pW := (W : ℤ) - 1, tG := fun _ => none, pG := (W : ℤ) - 1 })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inl (.eraseGJ1Fwd r' neg))), wG := some none, dW := 1, dG := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        clearPrefix_update, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.eraseGJ1Rew r' neg))), dW := -1, dG := -1 } (Or.inl rfl)
        (by
          simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        clearPrefix_eq htG, sub_eq_add_neg]
      congr 1)
  rw [Nat.cast_zero, hts0] at hfwd
  have hrew := DetRun.rew_down false M w (.inr (.inr (.inl (.eraseGJ1Rew r' neg))))
    (.inr (.inr (.inl (.eraseGJ2Fwd r' neg))))
    (fun p => { ts with pW := p, tG := fun _ => none, pG := p })
    ({ ts with tG := fun _ => none }) W (st0 + (W + 1)) rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.eraseGJ1Rew r' neg))), dW := -1, dG := -1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + (W + 1) + W)
        { next := .inr (.inr (.inl (.eraseGJ2Fwd r' neg))), dW := 1, dG := 1 } (Or.inl rfl)
        (by
          simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, hts1, Nat.add_assoc])
  rw [Nat.add_assoc] at hrew
  exact hfwd.trans hrew rfl

private theorem eval_eraseJ_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpJ : ts.pJ = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (({ ts with pW := (W : ℤ) - 1, tJ := fun _ => none, pJ := (W : ℤ) - 1 } :
        TapeState kTM).toCfg (.inr (.inr (.inl (.eraseGJ2Rew r' neg)))) st0)
      (({ ts with tJ := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.moveU'ToUFwd r'.castSucc neg)))) (st0 + (W + 1))) := by
  intro M
  have hts1 : ({ ts with tJ := fun _ => none, pW := 0, pJ := 0 } : TapeState kTM) =
      { ts with tJ := fun _ => none } := by
    cases ts
    dsimp only at hpW hpJ
    simp [hpW, hpJ]
  exact DetRun.rew_down false M w (.inr (.inr (.inl (.eraseGJ2Rew r' neg))))
    (.inr (.inr (.inl (.moveU'ToUFwd r'.castSucc neg))))
    (fun p => { ts with pW := p, tJ := fun _ => none, pJ := p })
    ({ ts with tJ := fun _ => none }) W st0 rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.eraseGJ2Rew r' neg))), dW := -1, dJ := -1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.moveU'ToUFwd r'.castSucc neg))), dW := 1, dJ := 1 }
        (Or.inl rfl) (by
          simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, hts1, Nat.add_assoc])

private theorem eval_eraseJ_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htJ : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → ts.tJ z = none) (hpJ : ts.pJ = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + (W + 1))
      (ts.toCfg (.inr (.inr (.inl (.eraseGJ2Fwd r' neg)))) st0)
      (({ ts with tJ := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.moveU'ToUFwd r'.castSucc neg)))) (st0 + (W + 1 + (W + 1)))) := by
  intro M
  have hts0 : ({ ts with pW := (0 : ℤ), tJ := clearPrefix ts.tJ 0, pJ := (0 : ℤ) } :
      TapeState kTM) = ts := by
    cases ts
    dsimp only at hpW hpJ
    simp [hpW, hpJ, clearPrefix_zero]
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.eraseGJ2Fwd r' neg))))
    (.inr (.inr (.inl (.eraseGJ2Rew r' neg))))
    (fun k => { ts with pW := (k : ℤ), tJ := clearPrefix ts.tJ k, pJ := (k : ℤ) })
    (fun _ => .inr (.inr (.inl (.eraseGJ2Fwd r' neg))))
    ({ ts with pW := (W : ℤ) - 1, tJ := fun _ => none, pJ := (W : ℤ) - 1 })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inl (.eraseGJ2Fwd r' neg))), wJ := some none, dW := 1, dJ := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        clearPrefix_update, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.eraseGJ2Rew r' neg))), dW := -1, dJ := -1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        clearPrefix_eq htJ, sub_eq_add_neg]
      congr 1)
  rw [Nat.cast_zero, hts0] at hfwd
  have hrew := eval_eraseJ_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st0 + (W + 1)) r' neg ts htW hpW hpJ
  rw [Nat.add_assoc] at hrew
  exact hfwd.trans hrew rfl

private def movePrefix (t0 : ℤ → Option Bool) (v k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < k then some (v.testBit z.toNat) else t0 z

private theorem movePrefix_zero (t0 : ℤ → Option Bool) (v : ℕ) : movePrefix t0 v 0 = t0 := by
  funext z
  simp only [movePrefix, Nat.cast_zero]
  rw [ite_eq_right_iff]
  intro h
  omega

private theorem movePrefix_eq {t0 : ℤ → Option Bool} {v W : ℕ}
    (ht0 : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → t0 z = none) :
    movePrefix t0 v W = tapeBits W v := by
  funext z
  simp only [movePrefix, tapeBits]
  split_ifs with h
  · rfl
  · exact ht0 z h

private theorem movePrefix_update (t0 : ℤ → Option Bool) (v k : ℕ) :
    Function.update (movePrefix t0 v k) (k : ℤ) (some (v.testBit k)) = movePrefix t0 v (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    rw [Function.update_self, movePrefix]
    simp only [Nat.cast_nonneg, Nat.cast_add, Nat.cast_one, lt_add_one, and_self, ↓reduceIte,
      Int.toNat_natCast]
  · rw [Function.update_of_ne hz, movePrefix, movePrefix]
    split_ifs with h1 h2 <;> first | rfl | omega

private theorem eval_moveU'ToU_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpU : ts.pU = 0) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (({ ts with
          pW := (W : ℤ) - 1, tU := tapeBits W v, pU := (W : ℤ) - 1,
          tU' := fun _ => none, pU' := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.moveU'ToURew r neg)))) st0)
      (({ ts with tU := tapeBits W v, tU' := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.checkInput r neg)))) (st0 + (W + 1))) := by
  intro M
  have hts1 : ({ ts with tU := tapeBits W v, tU' := fun _ => none, pW := 0, pU := 0, pU' := 0 } :
      TapeState kTM) = { ts with tU := tapeBits W v, tU' := fun _ => none } := by
    cases ts
    simp_all
  exact DetRun.rew_down false M w (.inr (.inr (.inl (.moveU'ToURew r neg))))
    (.inr (.inr (.inl (.checkInput r neg))))
    (fun p => { ts with pW := p, tU := tapeBits W v, pU := p, tU' := fun _ => none, pU' := p })
    ({ ts with tU := tapeBits W v, tU' := fun _ => none }) W st0 rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.moveU'ToURew r neg))), dW := -1, dU := -1, dU' := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.checkInput r neg))), dW := 1, dU := 1, dU' := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, hts1, Nat.add_assoc])

private theorem eval_moveU'ToU_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → ts.tU z = none) (hpU : ts.pU = 0)
    (htU' : ts.tU' = tapeBits W v) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + (W + 1))
      (ts.toCfg (.inr (.inr (.inl (.moveU'ToUFwd r neg)))) st0)
      (({ ts with tU := tapeBits W v, tU' := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.checkInput r neg)))) (st0 + (W + 1 + (W + 1)))) := by
  intro M
  have hts0 : ({ ts with
      pW := (0 : ℤ), tU := movePrefix ts.tU v 0, pU := (0 : ℤ),
      tU' := clearPrefix (tapeBits W v) 0, pU' := (0 : ℤ) } : TapeState kTM) = ts := by
    cases ts
    simp_all [movePrefix_zero, clearPrefix_zero]
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.moveU'ToUFwd r neg))))
    (.inr (.inr (.inl (.moveU'ToURew r neg))))
    (fun k =>
      ({ ts with
          pW := (k : ℤ), tU := movePrefix ts.tU v k, pU := (k : ℤ),
          tU' := clearPrefix (tapeBits W v) k, pU' := (k : ℤ) } : TapeState kTM))
    (fun _ => .inr (.inr (.inl (.moveU'ToUFwd r neg))))
    ({ ts with
        pW := (W : ℤ) - 1, tU := tapeBits W v, pU := (W : ℤ) - 1,
        tU' := fun _ => none, pU' := (W : ℤ) - 1 })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      have hread : clearPrefix (tapeBits W v) k (k : ℤ) = some (v.testBit k) := by
        simp only [clearPrefix, lt_self_iff_false, and_false, ↓reduceIte, tapeBits_at hk]
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inl (.moveU'ToUFwd r neg))), wU := some (some (v.testBit k)),
          wU' := some none, dW := 1, dU := 1, dU' := 1 }
        (Or.inl rfl) (by
          simp only [M, ac0Machine, evalAct, mkWork_tW, mkWork_tU', htW, tapeBits_at hk, hread])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        movePrefix_update, clearPrefix_update, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.moveU'ToURew r neg))), dW := -1, dU := -1, dU' := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        movePrefix_eq htU, clearPrefix_eq (fun z hz => tapeBits_none hz), sub_eq_add_neg]
      congr 1)
  rw [Nat.cast_zero, hts0] at hfwd
  have hrew := eval_moveU'ToU_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st0 + (W + 1)) (v := v) r neg ts htW hpW hpU hpU'
  rw [Nat.add_assoc] at hrew
  exact hfwd.trans hrew rfl

private theorem eval_copyIdx_readIdx_run {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u : ℕ} (hu : u < 2 ^ W) (huw : u < w.length)
    (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0)
    (htIdx : ts.idxT = fun _ => none) (hpIdx : ts.idxP = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 2)
      (ts.toCfg (.inr (.inr (.inl (.copyIdx r neg)))) st0)
      (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
        TapeState kTM).toCfg (.inr (.inr (.inl (if w[u] == !neg then .acc else .rej))))
        (st0 + (W + 2))) := by
  intro M
  have hts0 : ({ ts with idxT := tapeBits 0 u, idxP := (0 : ℤ), pW := (0 : ℤ), pU := (0 : ℤ) } :
      TapeState kTM) = ts := by
    cases ts
    dsimp only at htIdx hpIdx hpW hpU
    simp [htIdx, hpIdx, hpW, hpU, tapeBits_zero]
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.copyIdx r neg))))
    (.inr (.inr (.inl (.readIdx neg))))
    (fun k => { ts with idxT := tapeBits k u, idxP := (k : ℤ), pW := (k : ℤ), pU := (k : ℤ) })
    (fun _ => .inr (.inr (.inl (.copyIdx r neg))))
    ({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inl (.copyIdx r neg))), iWrite := some (some (u.testBit k)),
          iDir := 1, dW := 1, dU := 1 } (Or.inl rfl) (by
          dsimp only [M, ac0Machine]
          simp only [evalAct, mkWork_tW, mkWork_tU, htW, htU, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        tapeBits_update_bit, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.readIdx neg))) } (Or.inl rfl) (by
          dsimp only [M, ac0Machine]
          simp only [evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, Nat.add_assoc])
  rw [Nat.cast_zero, hts0] at hfwd
  have hread : DetExRun M w 1
      (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
          TapeState kTM).toCfg (.inr (.inr (.inl (.readIdx neg)))) (st0 + (W + 1)))
      (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
          TapeState kTM).toCfg
        (.inr (.inr (.inl (if w[u] == !neg then .acc else .rej)))) (st0 + (W + 1) + 1)) :=
    DetExRun.single M w rfl fun b => by
      have haddr :
          (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
              TapeState kTM).toCfg
            (.inr (.inr (.inl (.readIdx neg))) : AC0State Kw Cw d kTM StateTM)
            (st0 + (W + 1))).indexAddr = u :=
        lsbValue_readIndexBits_tapeBits (by
          dsimp only [TapeState.toCfg]
          omega) hu
      rw [next_toCfg_of_action M w b
        ({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
          TapeState kTM)
        (.inr (.inr (.inl (.readIdx neg)))) (st0 + (W + 1))
        { next := .inr (.inr (.inl (if w[u] == !neg then .acc else .rej))) } (Or.inl rfl) (by
          dsimp only [M, ac0Machine]
          simp only [evalAct, haddr, List.getElem?_eq_getElem huw])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  rw [Nat.add_assoc] at hread
  exact (show W + 1 + 1 = W + 2 by omega) ▸ hfwd.trans hread rfl

/-! ### Phase 4: Binary DCL serialization, TM simulation, and cleanup -/

private theorem testBit_eq_getElem_bits {v k : ℕ} (hk : k < v.bits.length) :
    v.testBit k = v.bits[k] := by
  calc
    v.testBit k = (lsbValue v.bits).testBit k := by rw [lsbValue_bits]
    _ = v.bits.getD k false := testBit_lsbValue v.bits k
    _ = v.bits[k] := List.getD_eq_getElem _ _ hk

private theorem bits_length_le_of_lt {v W : ℕ} (hv : v < 2 ^ W) : v.bits.length ≤ W := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr hv

private theorem encTC0DCLQuery_eq (q : TC0DCLQuery) :
    encTC0DCLQuery q =
      delimit q.tag.bits ++ delimit q.inputLen.bits ++ delimit q.arg0.bits ++
        delimit q.arg1.bits ++ q.arg2.bits := by
  simp only [encTC0DCLQuery_apply, encTC0DCLQueryFields, Encoding.encProd_apply,
    Encoding.encNat_apply, List.append_assoc]

private theorem length_encTC0DCLQuery_bounds {q : TC0DCLQuery} {W : ℕ}
    (htag : q.tag < 3) (hn : q.inputLen < 2 ^ W) (ha0 : q.arg0 < 2 ^ W)
    (ha1 : q.arg1 < 2 ^ W) (ha2 : q.arg2 < 2 ^ W) :
    4 ≤ (encTC0DCLQuery q).length ∧ (encTC0DCLQuery q).length ≤ 7 * W + 8 := by
  have h0 : q.tag.bits.length ≤ 2 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (by omega)
  have h1 := bits_length_le_of_lt hn
  have h2 := bits_length_le_of_lt ha0
  have h3 := bits_length_le_of_lt ha1
  have h4 := bits_length_le_of_lt ha2
  rw [encTC0DCLQuery_eq]
  simp only [List.length_append, length_delimit]
  omega

private def ArgSrc.eval : ArgSrc → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | .const0, _, _, _, _, _ => 0
  | .const1, _, _, _, _, _ => 1
  | .const2, _, _, _, _, _ => 2
  | .tapeN, n, _, _, _, _ => n
  | .tapeU, _, u, _, _, _ => u
  | .tapeG, _, _, g, _, _ => g
  | .tapeJ, _, _, _, j, _ => j
  | .tapeU', _, _, _, _, u' => u'

private def ArgSrc.constFin : ArgSrc → Option (Fin 3)
  | .const0 => some 0
  | .const1 => some 1
  | .const2 => some 2
  | _ => none

private theorem dclFieldAct_fieldStart_const {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) {idx : Fin 5} {c : Fin 3}
    (hc : (callFieldSrc call idx).constFin = some c) (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.fieldStart idx) ws =
      { next := .inr (.inr (.inr (call, .emitConst idx c 0))) } := by
  rw [dclFieldAct_fieldStart]
  cases h : callFieldSrc call idx <;> simp_all [ArgSrc.constFin]

private theorem dclFieldAct_fieldStart_nonconst {Kw Cw d kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (call : DCLCall d) {idx : Fin 5}
    (hc : (callFieldSrc call idx).constFin = none) (ws : Fin (9 + 2 * kTM) → Option Bool) :
    dclFieldAct (Kw := Kw) (Cw := Cw) tm call (.fieldStart idx) ws =
      { next := .inr (.inr (.inr (call, .copyToSc idx (callFieldSrc call idx)))) } := by
  rw [dclFieldAct_fieldStart]
  cases h : callFieldSrc call idx <;> simp_all [ArgSrc.constFin]

private def TapeState.shiftSrc {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (d : ℤ) :
    TapeState kTM :=
  match src with
  | .tapeN => { ts with pN := ts.pN + d }
  | .tapeU => { ts with pU := ts.pU + d }
  | .tapeG => { ts with pG := ts.pG + d }
  | .tapeJ => { ts with pJ := ts.pJ + d }
  | .tapeU' => { ts with pU' := ts.pU' + d }
  | _ => ts

private theorem TapeState.shiftSrc_zero {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) :
    ts.shiftSrc src 0 = ts := by
  cases src <;> simp only [TapeState.shiftSrc, add_zero]

@[simp]
private theorem TapeState.shiftSrc_tW {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (d : ℤ) :
    (ts.shiftSrc src d).tW = ts.tW := by cases src <;> rfl

@[simp]
private theorem TapeState.shiftSrc_pW {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (d : ℤ) :
    (ts.shiftSrc src d).pW = ts.pW := by cases src <;> rfl

@[simp]
private theorem TapeState.shiftSrc_tSc {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (d : ℤ) :
    (ts.shiftSrc src d).tSc = ts.tSc := by cases src <;> rfl

@[simp]
private theorem TapeState.shiftSrc_pSc {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (d : ℤ) :
    (ts.shiftSrc src d).pSc = ts.pSc := by cases src <;> rfl

private theorem TapeState.applyAct_shiftSrc_dirArgSrc {kTM : ℕ} {State : Type}
    (ts : TapeState kTM) (src : ArgSrc) (d₀ : ℤ) (d : SignType) (a : TapeAct kTM State)
    (hwN : a.wN = none) (hwU : a.wU = none) (hwG : a.wG = none) (hwJ : a.wJ = none)
    (hwU' : a.wU' = none) (hdN : a.dN = 0) (hdU : a.dU = 0) (hdG : a.dG = 0)
    (hdJ : a.dJ = 0) (hdU' : a.dU' = 0) :
    (ts.shiftSrc src d₀).applyAct (dirArgSrc src d a) =
      (ts.applyAct a).shiftSrc src (d₀ + (d : ℤ)) := by
  cases src <;>
    simp only [dirArgSrc, TapeState.applyAct, TapeState.shiftSrc, updTape,
      hwN, hwU, hwG, hwJ, hwU', hdN, hdU, hdG, hdJ, hdU',
      SignType.coe_zero, add_zero, add_assoc]

private def TapeState.HasSrc {kTM : ℕ} (ts : TapeState kTM) (src : ArgSrc) (W v : ℕ) : Prop :=
  match src with
  | .tapeN => ts.tN = tapeBits W v ∧ ts.pN = 0
  | .tapeU => ts.tU = tapeBits W v ∧ ts.pU = 0
  | .tapeG => ts.tG = tapeBits W v ∧ ts.pG = 0
  | .tapeJ => ts.tJ = tapeBits W v ∧ ts.pJ = 0
  | .tapeU' => ts.tU' = tapeBits W v ∧ ts.pU' = 0
  | _ => True

private theorem readArgSrc_shiftSrc_at {kTM : ℕ} {ts : TapeState kTM} {src : ArgSrc}
    {W v k : ℕ} (hconst : src.constFin = none) (hsrc : ts.HasSrc src W v) (hk : k < W) :
    let ts' := ts.shiftSrc src (k : ℤ)
    readArgSrc (mkWork (ts'.tN ts'.pN) (ts'.tW ts'.pW) (ts'.tU ts'.pU) (ts'.tG ts'.pG)
      (ts'.tJ ts'.pJ) (ts'.tU' ts'.pU') (ts'.tSc ts'.pSc) (ts'.tIn ts'.pIn) (ts'.tBnd ts'.pBnd)
      (fun i => ts'.tWork i (ts'.pWork i)) (fun i => ts'.tVis i (ts'.pVis i))) src =
      some (v.testBit k) := by
  cases src with
  | const0 | const1 | const2 => simp only [ArgSrc.constFin, reduceCtorEq] at hconst
  | tapeN =>
    obtain ⟨ht, hp⟩ := hsrc
    simp only [TapeState.shiftSrc, readArgSrc, mkWork_tN, ht, hp, zero_add, tapeBits_at hk]
  | tapeU =>
    obtain ⟨ht, hp⟩ := hsrc
    simp only [TapeState.shiftSrc, readArgSrc, mkWork_tU, ht, hp, zero_add, tapeBits_at hk]
  | tapeG =>
    obtain ⟨ht, hp⟩ := hsrc
    simp only [TapeState.shiftSrc, readArgSrc, mkWork_tG, ht, hp, zero_add, tapeBits_at hk]
  | tapeJ =>
    obtain ⟨ht, hp⟩ := hsrc
    simp only [TapeState.shiftSrc, readArgSrc, mkWork_tJ, ht, hp, zero_add, tapeBits_at hk]
  | tapeU' =>
    obtain ⟨ht, hp⟩ := hsrc
    simp only [TapeState.shiftSrc, readArgSrc, mkWork_tU', ht, hp, zero_add, tapeBits_at hk]

private theorem readArgSrc_shiftSrc_mkWork {kTM : ℕ} (ts : TapeState kTM)
    {src : ArgSrc} {W v k : ℕ} (hconst : src.constFin = none)
    (hsrc : ts.HasSrc src W v) (hk : k < W)
    (xW xSc xIn xBnd : Option Bool) (xWork xVis : Fin kTM → Option Bool) :
    let ts' := ts.shiftSrc src (k : ℤ)
    readArgSrc (mkWork (ts'.tN ts'.pN) xW (ts'.tU ts'.pU) (ts'.tG ts'.pG)
      (ts'.tJ ts'.pJ) (ts'.tU' ts'.pU') xSc xIn xBnd xWork xVis) src =
      some (v.testBit k) := by
  have h := readArgSrc_shiftSrc_at hconst hsrc hk
  dsimp only at h
  cases src
  · simp only [ArgSrc.constFin, reduceCtorEq] at hconst
  · simp only [ArgSrc.constFin, reduceCtorEq] at hconst
  · simp only [ArgSrc.constFin, reduceCtorEq] at hconst
  · simp only [readArgSrc, mkWork_tN] at h ⊢
    exact h
  · simp only [readArgSrc, mkWork_tU] at h ⊢
    exact h
  · simp only [readArgSrc, mkWork_tG] at h ⊢
    exact h
  · simp only [readArgSrc, mkWork_tJ] at h ⊢
    exact h
  · simp only [readArgSrc, mkWork_tU'] at h ⊢
    exact h

private theorem dcl_emitConst_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (idx : Fin 5) (val : Fin 3)
    (pre : List Bool) (ts : TapeState kTM)
    (htIn : ts.tIn = wordTape pre) (hpIn : ts.pIn = 1 + (pre.length : ℤ))
    (htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = 1 + (pre.length : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := constEmitList (decide (idx.val < 4)) val
    DetRun call.isUniv M w (L.length + 1)
      (ts.toCfg (.inr (.inr (.inr (call, .emitConst idx val 0)))) st0)
      (({ ts with
            tIn := wordTape (pre ++ L), pIn := 1 + ((pre ++ L).length : ℤ),
            pBnd := 1 + ((pre ++ L).length : ℤ) } : TapeState kTM).toCfg
        (dclNextField call idx) (st0 + (L.length + 1))) := by
  intro M L
  have hkind : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hk_or : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, ph)))) = .universal := fun ph => by
    cases h : call.isUniv <;>
      simp only [hkind ph, h, Bool.false_eq_true, ↓reduceIte, or_true, true_or]
  have hL : L.length ≤ 5 := length_constEmitList_le _ _
  have hts0 : ({ ts with
      tIn := wordTape (pre ++ L.take 0),
      pIn := 1 + ((pre ++ L.take 0).length : ℤ),
      pBnd := 1 + ((pre ++ L.take 0).length : ℤ) } : TapeState kTM) = ts := by
    cases ts
    dsimp only at htIn hpIn hpBnd
    simp [htIn, hpIn, hpBnd]
  have hfwd := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .emitConst idx val 0))))
    (dclNextField call idx)
    (fun k =>
      ({ ts with
          tIn := wordTape (pre ++ L.take k),
          pIn := 1 + ((pre ++ L.take k).length : ℤ),
          pBnd := 1 + ((pre ++ L.take k).length : ℤ) } : TapeState kTM))
    (fun k => .inr (.inr (.inr (call, .emitConst idx val ⟨min k 5, by omega⟩))))
    ({ ts with
        tIn := wordTape (pre ++ L), pIn := 1 + ((pre ++ L).length : ℤ),
        pBnd := 1 + ((pre ++ L).length : ℤ) })
    L.length st0 rfl (fun k hk => hkind _)
    (fun k hk b => by
      have hk5 : min k 5 = k := Nat.min_eq_left (by omega)
      have hget : L[k]? = some L[k] := List.getElem?_eq_getElem hk
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inr (call, .emitConst idx val ⟨k + 1, by omega⟩))),
          wIn := some (some L[k]), dIn := 1, dBnd := 1 } (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_emitConst_some (bit := L[k]) _ _ _ _ _ _
            (by simpa only [L, hk5] using hget) (by
              dsimp only
              omega)]
          simp only [hk5])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
      rw [wordTape_update_append]
      simp only [← List.append_assoc, List.take_succ_eq_append_getElem hk,
        Nat.min_eq_left (by omega : k + 1 ≤ 5),
        List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      have hk5 : min L.length 5 = L.length := Nat.min_eq_left hL
      have hget : L[L.length]? = none := List.getElem?_eq_none le_rfl
      rw [next_toCfg_of_action M w b _ _ (st0 + L.length) { next := dclNextField call idx }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_emitConst_none _ _ _ _ _ _
            (by simpa only [L, hk5] using hget)])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, List.take_length,
        Nat.add_assoc])
  rw [hts0] at hfwd
  exact hfwd

private theorem dcl_copyToSc_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (hconst : src.constFin = none) (ts : TapeState kTM)
    (hsrc : ts.HasSrc src W v) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetRun call.isUniv M w (W + 1)
      (ts.toCfg (.inr (.inr (.inr (call, .copyToSc idx src)))) st0)
      ((({ ts with pW := (W : ℤ) - 1, tSc := tapeBits W v, pSc := (W : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((W : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .stripSc idx src)))) (st0 + (W + 1))) := by
  intro M
  have hk_or : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, ph)))) = .universal := fun ph => by
    cases h : call.isUniv <;>
      simp only [M, ac0Machine, ac0Kind, h, Bool.false_eq_true, ↓reduceIte, or_true, true_or]
  have hts0 : (({ ts with pW := (0 : ℤ), tSc := tapeBits 0 v, pSc := (0 : ℤ) } :
      TapeState kTM).shiftSrc src (0 : ℤ)) = ts := by
    rw [TapeState.shiftSrc_zero]
    cases ts
    dsimp only at hpW htSc hpSc
    simp [hpW, htSc, hpSc, tapeBits_zero]
  have hfwd := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .copyToSc idx src))))
    (.inr (.inr (.inr (call, .stripSc idx src))))
    (fun k => ({ ts with pW := (k : ℤ), tSc := tapeBits k v, pSc := (k : ℤ) } :
      TapeState kTM).shiftSrc src (k : ℤ))
    (fun _ => .inr (.inr (.inr (call, .copyToSc idx src))))
    (({ ts with pW := (W : ℤ) - 1, tSc := tapeBits W v, pSc := (W : ℤ) - 1 } :
      TapeState kTM).shiftSrc src ((W : ℤ) - 1))
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      have hsrcK : ({ ts with pW := (k : ℤ), tSc := tapeBits k v, pSc := (k : ℤ) } :
          TapeState kTM).HasSrc src W v := by
        cases src <;> exact hsrc
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        (dirArgSrc src 1
          { next := .inr (.inr (.inr (call, .copyToSc idx src))),
            wSc := some (some (v.testBit k)), dW := 1, dSc := 1 }) (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_copyToSc,
            readArgSrc_shiftSrc_mkWork _ hconst hsrcK hk]
          simp only [mkWork_tW, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW, htW, tapeBits_at hk])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (k : ℤ) 1 _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_one, SignType.coe_zero,
        add_zero, tapeBits_update_bit, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        (dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .stripSc idx src))), dW := -1, dSc := -1 })
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_copyToSc]
          simp only [mkWork_tW, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (W : ℤ) (-1) _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_neg_one,
        SignType.coe_zero, add_zero, sub_eq_add_neg, Nat.add_assoc])
  rw [Nat.cast_zero, hts0] at hfwd
  exact hfwd

private theorem dcl_stripSc_end {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (hlen : v.bits.length ≤ W) (call : DCLCall d) (idx : Fin 5)
    (src : ArgSrc) (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w 1
      ((({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((len : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .stripSc idx src)))) (st0 + (W - len)))
      ((({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((len : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .rewSc idx src)))) (st0 + (W - len) + 1)) := by
  intro M len
  exact DetRun.single call.isUniv M w rfl fun b => by
    rw [next_toCfg_of_action M w b
      (({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((len : ℤ) - 1))
      (.inr (.inr (.inr (call, .stripSc idx src)))) (st0 + (W - len))
      { next := .inr (.inr (.inr (call, .rewSc idx src))) } (alt_or_of_eq rfl) (by
        rw [ac0Machine_tr_dcl, dclFieldAct_stripSc]
        simp only [mkWork_tW, mkWork_tSc, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW,
          TapeState.shiftSrc_tSc, TapeState.shiftSrc_pSc, htW]
        by_cases hlen0 : len = 0
        · simp only [hlen0, Nat.cast_zero, zero_sub,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))]
        · have hvpos : 0 < v := Nat.pos_of_ne_zero fun hv0 => hlen0 (by simp [len, hv0])
          have htop : v.testBit (len - 1) = true := testBit_top_of_pos hvpos
          rw [show (len : ℤ) - 1 = (len - 1 : ℕ) by omega]
          simp only [tapeBits_at (by omega : len - 1 < W), tapeBits_at (by omega : len - 1 < len),
            htop])]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]

private theorem dcl_stripSc_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (hv : v < 2 ^ W) (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w (W - len + 1)
      ((({ ts with pW := (W : ℤ) - 1, tSc := tapeBits W v, pSc := (W : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((W : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .stripSc idx src)))) st0)
      ((({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((len : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .rewSc idx src)))) (st0 + (W - len + 1))) := by
  intro M len
  have hlen : len ≤ W := bits_length_le_of_lt hv
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hloop := DetRun.iterate_down call.isUniv M w 1
    (fun r => (({ ts with
        pW := ((len + r : ℕ) : ℤ) - 1, tSc := tapeBits (len + r) v,
        pSc := ((len + r : ℕ) : ℤ) - 1 } : TapeState kTM).shiftSrc src
        (((len + r : ℕ) : ℤ) - 1)).toCfg
      (.inr (.inr (.inr (call, .stripSc idx src)))) (st0 + ((W - len) - r)))
    (W - len) (fun _ _ => hk_eq _) fun r hr => DetRun.single call.isUniv M w (hk_eq _) fun b => by
      have hkW : len + r < W := by omega
      have hbit : v.testBit (len + r) = false := testBit_ge_bits_length (Nat.le_add_right len r)
      have hcast : (((len + (r + 1) : ℕ) : ℤ) - 1) = (len + r : ℕ) := by
        push_cast
        omega
      rw [hcast, ← Nat.add_assoc, next_toCfg_of_action M w b _ _ _
        (dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .stripSc idx src))),
            wSc := some none, dW := -1, dSc := -1 }) (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_stripSc]
          simp only [mkWork_tW, mkWork_tSc, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW,
            TapeState.shiftSrc_tSc, TapeState.shiftSrc_pSc, htW,
            tapeBits_at hkW, tapeBits_at (Nat.lt_succ_self (len + r)), hbit])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (len + r : ℕ) (-1) _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_neg_one,
        SignType.coe_zero, add_zero, tapeBits_update_none, sub_eq_add_neg]
      congr 1
      omega
  rw [show len + (W - len) = W by omega, Nat.sub_self, Nat.sub_zero, Nat.one_mul,
    Nat.add_zero, add_zero] at hloop
  exact hloop.trans
    (dcl_stripSc_end tm b0 b10 b11 Kw Cw d Kwpos Cwpos hlen call idx src ts htW) (hk_eq _)

private theorem dcl_rewSc_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (hv : v < 2 ^ W) (call : DCLCall d) (idx : Fin 5) (src : ArgSrc)
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w (len + 1)
      ((({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).shiftSrc src ((len : ℤ) - 1)).toCfg
        (.inr (.inr (.inr (call, .rewSc idx src)))) st0)
      ((({ ts with pW := 0, tSc := tapeBits len v, pSc := 0 } : TapeState kTM).shiftSrc src 0).toCfg
        (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + (len + 1))) := by
  intro M len
  have hlen : len ≤ W := bits_length_le_of_lt hv
  have hk_eq : M.kind (.inr (.inr (.inr (call, .rewSc idx src)))) =
      if call.isUniv then .universal else .existential := rfl
  have hk_or : M.kind (.inr (.inr (.inr (call, .rewSc idx src)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, .rewSc idx src)))) = .universal := by
    cases h : call.isUniv
    · simp only [hk_eq, h, Bool.false_eq_true, ↓reduceIte, true_or]
    · simp only [hk_eq, h, ↓reduceIte, or_true]
  exact DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .rewSc idx src))))
    (.inr (.inr (.inr (call, .emitSc idx))))
    (fun p => ({ ts with pW := p, tSc := tapeBits len v, pSc := p } : TapeState kTM).shiftSrc src p)
    (({ ts with pW := 0, tSc := tapeBits len v, pSc := 0 } : TapeState kTM).shiftSrc src 0)
    len st0 hk_eq
    (fun k hk b => by
      have hkW : k < W := lt_of_lt_of_le hk hlen
      rw [next_toCfg_of_action M w b _ _ _
        (dirArgSrc src (-1)
          { next := .inr (.inr (.inr (call, .rewSc idx src))), dW := -1, dSc := -1 })
        hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_rewSc]
          simp only [mkWork_tW, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW,
            htW, tapeBits_at hkW])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (k : ℤ) (-1) _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_neg_one,
        SignType.coe_zero, add_zero, sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + len)
        (dirArgSrc src 1 { next := .inr (.inr (.inr (call, .emitSc idx))), dW := 1, dSc := 1 })
        hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_rewSc]
          simp only [mkWork_tW, TapeState.shiftSrc_tW, TapeState.shiftSrc_pW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      rw [TapeState.applyAct_shiftSrc_dirArgSrc _ src (-1 : ℤ) 1 _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      simp only [TapeState.applyAct, updTape, dirArgSrc_next, SignType.coe_one, SignType.coe_zero,
        add_zero, neg_add_cancel, Nat.add_assoc])

private theorem flatMap_delimit_take_succ (l : List Bool) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).flatMap (fun b => [true, b]) =
      (l.take k).flatMap (fun b => [true, b]) ++ [true, l[k]] := by
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append]
  rfl

private theorem dcl_emitSc_delim_step {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 v : ℕ} (call : DCLCall d) (idx : Fin 5) (hidx : idx.val < 4)
    (pre : List Bool) (ts : TapeState kTM) (htSc : ts.tSc = tapeBits v.bits.length v)
    (k : ℕ) (hk : k < v.bits.length) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let curPre (m : ℕ) := pre ++ (v.bits.take m).flatMap (fun b => [true, b])
    let mkS (p : ℕ) (pre' : List Bool) : TapeState kTM :=
      { ts with
        pW := (p : ℤ), pSc := (p : ℤ), tIn := wordTape pre',
        pIn := 1 + (pre'.length : ℤ), pBnd := 1 + (pre'.length : ℤ) }
    DetRun call.isUniv M w 2
      ((mkS k (curPre k)).toCfg (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * k))
      ((mkS (k + 1) (curPre (k + 1))).toCfg
        (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * (k + 1))) := by
  intro M curPre mkS
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hs1 : DetRun call.isUniv M w 1
      ((mkS k (curPre k)).toCfg (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * k))
      ((mkS k (curPre k ++ [true])).toCfg
        (.inr (.inr (.inr (call, .emitScBit idx (v.testBit k))))) (st0 + 2 * k + 1)) := by
    refine DetRun.single call.isUniv M w (hk_eq _) fun b => ?_
    rw [next_toCfg_of_action M w b (mkS k (curPre k)) (.inr (.inr (.inr (call, .emitSc idx))))
      (st0 + 2 * k)
      { next := .inr (.inr (.inr (call, .emitScBit idx (v.testBit k)))),
        wIn := some (some true), dIn := 1, dBnd := 1 }
      (alt_or_of_eq (hk_eq _)) (by
        rw [ac0Machine_tr_dcl, dclFieldAct_emitSc]
        simp only [mkS, mkWork_tSc, htSc, tapeBits_at hk, hidx, ↓reduceIte])]
    simp only [mkS, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
    rw [wordTape_update_append]
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_assoc]
  have hs2 : DetRun call.isUniv M w 1
      ((mkS k (curPre k ++ [true])).toCfg
        (.inr (.inr (.inr (call, .emitScBit idx (v.testBit k))))) (st0 + 2 * k + 1))
      ((mkS (k + 1) (curPre (k + 1))).toCfg
        (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * (k + 1))) := by
    refine DetRun.single call.isUniv M w (hk_eq _) fun b => ?_
    rw [next_toCfg_of_action M w b (mkS k (curPre k ++ [true]))
      (.inr (.inr (.inr (call, .emitScBit idx (v.testBit k))))) (st0 + 2 * k + 1)
      { next := .inr (.inr (.inr (call, .emitSc idx))), wIn := some (some (v.testBit k)),
        dIn := 1, dBnd := 1, dW := 1, dSc := 1 } (alt_or_of_eq (hk_eq _))
      (by rw [ac0Machine_tr_dcl, dclFieldAct_emitScBit])]
    have hpIn_eq : 1 + ((curPre k ++ [true]).length : ℤ) + 1 =
        1 + ((curPre (k + 1)).length : ℤ) := by
      simp only [curPre, flatMap_delimit_take_succ v.bits hk, List.length_append,
        List.length_cons, List.length_nil]
      push_cast
      omega
    simp only [mkS, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
    rw [wordTape_update_append, hpIn_eq, show st0 + 2 * k + 1 + 1 = st0 + 2 * (k + 1) by omega]
    simp only [curPre, testBit_eq_getElem_bits hk, flatMap_delimit_take_succ v.bits hk,
      List.append_assoc, List.cons_append, List.nil_append, Nat.cast_add, Nat.cast_one]
  exact hs1.trans hs2 (hk_eq _)

private theorem dcl_emitSc_delim_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (_hv : v < 2 ^ W) (call : DCLCall d) (idx : Fin 5)
    (hidx : idx.val < 4) (pre : List Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = tapeBits v.bits.length v) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = wordTape pre) (hpIn : ts.pIn = 1 + (pre.length : ℤ))
    (htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = 1 + (pre.length : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w (2 * len + 1)
      (ts.toCfg (.inr (.inr (.inr (call, .emitSc idx)))) st0)
      (({ ts with
            pW := (len : ℤ) - 1, pSc := (len : ℤ) - 1,
            tIn := wordTape (pre ++ delimit v.bits),
            pIn := 1 + ((pre ++ delimit v.bits).length : ℤ),
            pBnd := 1 + ((pre ++ delimit v.bits).length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .eraseSc idx)))) (st0 + (2 * len + 1))) := by
  intro M len
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let curPre (k : ℕ) := pre ++ (v.bits.take k).flatMap (fun b => [true, b])
  let mkS (p : ℕ) (pre' : List Bool) : TapeState kTM :=
    { ts with
      pW := (p : ℤ), pSc := (p : ℤ), tIn := wordTape pre',
      pIn := 1 + (pre'.length : ℤ), pBnd := 1 + (pre'.length : ℤ) }
  have hts0 : mkS 0 (curPre 0) = ts := by
    cases ts
    simp_all [mkS, curPre]
  have hloop := DetRun.iterate call.isUniv M w 2
    (fun k => (mkS k (curPre k)).toCfg (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * k))
    len (fun _ _ => hk_eq _) fun k hk =>
      dcl_emitSc_delim_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos call idx hidx pre ts htSc k hk
  rw [hts0, mul_zero, add_zero] at hloop
  have hend : DetRun call.isUniv M w 1
      ((mkS len (curPre len)).toCfg (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * len))
      (({ ts with
            pW := (len : ℤ) - 1, pSc := (len : ℤ) - 1,
            tIn := wordTape (pre ++ delimit v.bits),
            pIn := 1 + ((pre ++ delimit v.bits).length : ℤ),
            pBnd := 1 + ((pre ++ delimit v.bits).length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .eraseSc idx)))) (st0 + (2 * len + 1))) := by
    refine DetRun.single call.isUniv M w (hk_eq _) fun b => ?_
    rw [next_toCfg_of_action M w b (mkS len (curPre len))
      (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + 2 * len)
      { next := .inr (.inr (.inr (call, .eraseSc idx))), wIn := some (some false),
        dIn := 1, dBnd := 1, dW := -1, dSc := -1 } (alt_or_of_eq (hk_eq _)) (by
        rw [ac0Machine_tr_dcl, dclFieldAct_emitSc]
        have hnone : ts.tSc (len : ℤ) = none := by
          rw [htSc]
          exact tapeBits_none (by omega : ¬ (0 ≤ (len : ℤ) ∧ (len : ℤ) < v.bits.length))
        simp only [mkS, mkWork_tSc, hnone, hidx, ↓reduceIte])]
    have hdel : curPre len ++ [false] = pre ++ delimit v.bits := by
      simp [curPre, len, delimit, List.append_assoc]
    have hpEnd : 1 + ((curPre len).length : ℤ) + 1 =
        1 + ((pre ++ delimit v.bits).length : ℤ) := by
      simp only [← hdel, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      omega
    simp only [mkS, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_neg_one,
      SignType.coe_zero, add_zero]
    rw [wordTape_update_append, hdel, hpEnd]
    simp only [len, sub_eq_add_neg, Nat.add_assoc]
  exact hloop.trans hend (hk_eq _)

private theorem dcl_emitSc_raw_last {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 v : ℕ} (call : DCLCall d) (idx : Fin 5) (hidx : ¬ idx.val < 4)
    (pre : List Bool) (ts : TapeState kTM) (htSc : ts.tSc = tapeBits v.bits.length v) (b : Bool) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    M.next w b
      (({ ts with
          pW := (len : ℤ), pSc := (len : ℤ), tIn := wordTape (pre ++ v.bits.take len),
          pIn := 1 + ((pre ++ v.bits.take len).length : ℤ),
          pBnd := 1 + ((pre ++ v.bits.take len).length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + len)) =
      (({ ts with
          pW := (len : ℤ) - 1, pSc := (len : ℤ) - 1, tIn := wordTape (pre ++ v.bits),
          pIn := 1 + ((pre ++ v.bits).length : ℤ),
          pBnd := 1 + ((pre ++ v.bits).length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .eraseSc idx)))) (st0 + (len + 1))) := by
  intro M len
  rw [next_toCfg_of_action M w b
    ({ ts with
        pW := (len : ℤ), pSc := (len : ℤ), tIn := wordTape (pre ++ v.bits.take len),
        pIn := 1 + ((pre ++ v.bits.take len).length : ℤ),
        pBnd := 1 + ((pre ++ v.bits.take len).length : ℤ) } : TapeState kTM)
    (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + len)
    { next := .inr (.inr (.inr (call, .eraseSc idx))), dW := -1, dSc := -1 } (alt_or_of_eq rfl)
    (by
      rw [ac0Machine_tr_dcl, dclFieldAct_emitSc]
      have hnone : ts.tSc (len : ℤ) = none := by
        rw [htSc]
        exact tapeBits_none (by omega : ¬ (0 ≤ (len : ℤ) ∧ (len : ℤ) < v.bits.length))
      simp only [mkWork_tSc, hnone, hidx, ↓reduceIte])]
  simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
    len, List.take_length, sub_eq_add_neg, Nat.add_assoc]

private theorem dcl_emitSc_raw_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 v : ℕ} (call : DCLCall d) (idx : Fin 5) (hidx : ¬ idx.val < 4)
    (pre : List Bool) (ts : TapeState kTM)
    (hpW : ts.pW = 0) (htSc : ts.tSc = tapeBits v.bits.length v) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = wordTape pre) (hpIn : ts.pIn = 1 + (pre.length : ℤ))
    (hpBnd : ts.pBnd = 1 + (pre.length : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w (len + 1)
      (ts.toCfg (.inr (.inr (.inr (call, .emitSc idx)))) st0)
      (({ ts with
            pW := (len : ℤ) - 1, pSc := (len : ℤ) - 1,
            tIn := wordTape (pre ++ v.bits),
            pIn := 1 + ((pre ++ v.bits).length : ℤ),
            pBnd := 1 + ((pre ++ v.bits).length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .eraseSc idx)))) (st0 + (len + 1))) := by
  intro M len
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hts0 : ({ ts with
      pW := (0 : ℤ), pSc := (0 : ℤ), tIn := wordTape (pre ++ v.bits.take 0),
      pIn := 1 + ((pre ++ v.bits.take 0).length : ℤ),
      pBnd := 1 + ((pre ++ v.bits.take 0).length : ℤ) } : TapeState kTM) = ts := by
    cases ts
    dsimp only at hpW hpSc htIn hpIn hpBnd
    simp [hpW, hpSc, htIn, hpIn, hpBnd]
  have hfwd := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .emitSc idx))))
    (.inr (.inr (.inr (call, .eraseSc idx))))
    (fun k =>
      ({ ts with
          pW := (k : ℤ), pSc := (k : ℤ), tIn := wordTape (pre ++ v.bits.take k),
          pIn := 1 + ((pre ++ v.bits.take k).length : ℤ),
          pBnd := 1 + ((pre ++ v.bits.take k).length : ℤ) } : TapeState kTM))
    (fun _ => .inr (.inr (.inr (call, .emitSc idx))))
    ({ ts with
        pW := (len : ℤ) - 1, pSc := (len : ℤ) - 1, tIn := wordTape (pre ++ v.bits),
        pIn := 1 + ((pre ++ v.bits).length : ℤ), pBnd := 1 + ((pre ++ v.bits).length : ℤ) })
    len st0 rfl (fun _ _ => hk_eq _)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b
        ({ ts with
            pW := (k : ℤ), pSc := (k : ℤ), tIn := wordTape (pre ++ v.bits.take k),
            pIn := 1 + ((pre ++ v.bits.take k).length : ℤ),
            pBnd := 1 + ((pre ++ v.bits.take k).length : ℤ) } : TapeState kTM)
        (.inr (.inr (.inr (call, .emitSc idx)))) (st0 + k)
        { next := .inr (.inr (.inr (call, .emitSc idx))), wIn := some (some (v.testBit k)),
          dIn := 1, dBnd := 1, dW := 1, dSc := 1 }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_emitSc]
          have hk' : k < v.bits.length := hk
          simp only [mkWork_tSc, htSc, tapeBits_at hk', hidx, ↓reduceIte])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
      rw [wordTape_update_append]
      simp only [testBit_eq_getElem_bits hk, ← List.append_assoc,
        List.take_succ_eq_append_getElem hk, List.length_append, List.length_singleton,
        Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => dcl_emitSc_raw_last tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
      (v := v) call idx hidx pre ts htSc b)
  rw [Nat.cast_zero, hts0] at hfwd
  exact hfwd

private theorem dcl_eraseSc_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (hv : v < 2 ^ W) (call : DCLCall d) (idx : Fin 5)
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let len := v.bits.length
    DetRun call.isUniv M w (len + 1)
      (({ ts with pW := (len : ℤ) - 1, tSc := tapeBits len v, pSc := (len : ℤ) - 1 } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .eraseSc idx)))) st0)
      (ts.toCfg (dclNextField call idx) (st0 + (len + 1))) := by
  intro M len
  have hlen : len ≤ W := bits_length_le_of_lt hv
  have hk_eq : M.kind (.inr (.inr (.inr (call, .eraseSc idx)))) =
      if call.isUniv then .universal else .existential := rfl
  have hk_or : M.kind (.inr (.inr (.inr (call, .eraseSc idx)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, .eraseSc idx)))) = .universal := by
    cases h : call.isUniv
    · simp only [hk_eq, h, Bool.false_eq_true, ↓reduceIte, true_or]
    · simp only [hk_eq, h, ↓reduceIte, or_true]
  have hts1 : ({ ts with pW := 0, tSc := fun _ => none, pSc := 0 } : TapeState kTM) = ts := by
    cases ts
    dsimp only at hpW htSc hpSc
    simp [hpW, htSc, hpSc]
  have hrew := DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .eraseSc idx))))
    (dclNextField call idx)
    (fun p => { ts with pW := p, tSc := tapeBits (p + 1).toNat v, pSc := p })
    ts len st0 hk_eq
    (fun k hk b => by
      have hkW : k < W := lt_of_lt_of_le hk hlen
      have hk1 : (((k : ℤ) + 1).toNat) = k + 1 := by omega
      have hk0 : ((((k : ℤ) - 1) + 1).toNat) = k := by omega
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .eraseSc idx))), wSc := some none, dW := -1, dSc := -1 }
        hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_eraseSc]
          simp only [mkWork_tW, htW, tapeBits_at hkW])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hk1, hk0, tapeBits_update_none]
      simp only [sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + len)
        { next := dclNextField call idx, dW := 1, dSc := 1 } hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_eraseSc]
          simp only [mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, Int.toNat_zero, tapeBits_zero, hts1, Nat.add_assoc])
  simpa only [show (((len : ℤ) - 1) + 1).toNat = len by omega] using hrew

private theorem dcl_buildField_nonconst_run {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} {W st0 v : ℕ} (hv : v < 2 ^ W)
    (call : DCLCall d) (idx : Fin 5) (pre : List Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = wordTape pre) (hpIn : ts.pIn = 1 + (pre.length : ℤ))
    (htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = 1 + (pre.length : ℤ))
    (hcf : (callFieldSrc call idx).constFin = none)
    (hsrc : ts.HasSrc (callFieldSrc call idx) W v) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let chunk := if idx.val < 4 then delimit v.bits else v.bits
    ∃ S ≤ 5 * W + 6,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .fieldStart idx)))) st0)
        (({ ts with
              tIn := wordTape (pre ++ chunk), pIn := 1 + ((pre ++ chunk).length : ℤ),
              pBnd := 1 + ((pre ++ chunk).length : ℤ) } : TapeState kTM).toCfg
          (dclNextField call idx) (st0 + S)) := by
  intro M chunk
  have hk_next : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let src := callFieldSrc call idx
  have h1 : DetRun call.isUniv M w 1
      (ts.toCfg (.inr (.inr (.inr (call, .fieldStart idx)))) st0)
      (ts.toCfg (.inr (.inr (.inr (call, .copyToSc idx src)))) (st0 + 1)) := by
    refine DetRun.single call.isUniv M w (hk_next _) fun b => ?_
    rw [next_toCfg_of_action M w b ts (.inr (.inr (.inr (call, .fieldStart idx)))) st0
      { next := .inr (.inr (.inr (call, .copyToSc idx src))) } (alt_or_of_eq (hk_next _))
      (by rw [ac0Machine_tr_dcl, dclFieldAct_fieldStart_nonconst _ _ hcf])]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  have h2 := dcl_copyToSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1)
    call idx src hcf ts hsrc htW hpW htSc hpSc
  have h3 := dcl_stripSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + 1 + (W + 1)) hv call idx src ts htW
  have h4 := dcl_rewSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + 1 + (W + 1) + (W - v.bits.length + 1)) hv call idx src ts htW
  dsimp only at h4
  rw [TapeState.shiftSrc_zero] at h4
  have h14 := ((h1.trans h2 (hk_next _)).trans h3 (hk_next _)).trans h4 (hk_next _)
  have hlen : v.bits.length ≤ W := bits_length_le_of_lt hv
  by_cases hidx : idx.val < 4
  · have h5 := dcl_emitSc_delim_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) hv call idx hidx
      pre ({ ts with pW := 0, tSc := tapeBits v.bits.length v, pSc := 0 })
      (st0 := st0 + 1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1))
      htW rfl rfl rfl htIn hpIn htBnd hpBnd
    have h6 := dcl_eraseSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) hv call idx
      ({ ts with
          tIn := wordTape (pre ++ delimit v.bits), pIn := 1 + ((pre ++ delimit v.bits).length : ℤ),
          pBnd := 1 + ((pre ++ delimit v.bits).length : ℤ) })
      (st0 := st0 + 1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1) +
        (2 * v.bits.length + 1)) htW hpW htSc hpSc
    refine ⟨1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1) +
        (2 * v.bits.length + 1) + (v.bits.length + 1), by omega, ?_⟩
    simpa only [show chunk = delimit v.bits by simp [chunk, hidx], Nat.add_assoc] using
      (h14.trans h5 (hk_next _)).trans h6 (hk_next _)
  · have h5 := dcl_emitSc_raw_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (v := v)
      call idx hidx pre ({ ts with pW := 0, tSc := tapeBits v.bits.length v, pSc := 0 })
      (st0 := st0 + 1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1))
      rfl rfl rfl htIn hpIn hpBnd
    have h6 := dcl_eraseSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) hv call idx
      ({ ts with
          tIn := wordTape (pre ++ v.bits), pIn := 1 + ((pre ++ v.bits).length : ℤ),
          pBnd := 1 + ((pre ++ v.bits).length : ℤ) })
      (st0 := st0 + 1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1) +
        (v.bits.length + 1)) htW hpW htSc hpSc
    refine ⟨1 + (W + 1) + (W - v.bits.length + 1) + (v.bits.length + 1) +
        (v.bits.length + 1) + (v.bits.length + 1), by omega, ?_⟩
    simpa only [show chunk = v.bits by simp [chunk, hidx], Nat.add_assoc] using
      (h14.trans h5 (hk_next _)).trans h6 (hk_next _)

private theorem dcl_buildField_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (hv : v < 2 ^ W) (hW : 1 ≤ W)
    (call : DCLCall d) (idx : Fin 5) (pre : List Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = wordTape pre) (hpIn : ts.pIn = 1 + (pre.length : ℤ))
    (htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = 1 + (pre.length : ℤ))
    (hsrc : match (callFieldSrc call idx).constFin with
      | some c => v = c.val
      | none => ts.HasSrc (callFieldSrc call idx) W v) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let chunk := if idx.val < 4 then delimit v.bits else v.bits
    ∃ S ≤ 5 * W + 6,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .fieldStart idx)))) st0)
        (({ ts with
              tIn := wordTape (pre ++ chunk), pIn := 1 + ((pre ++ chunk).length : ℤ),
              pBnd := 1 + ((pre ++ chunk).length : ℤ) } : TapeState kTM).toCfg
          (dclNextField call idx) (st0 + S)) := by
  intro M chunk
  have hk_next : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  cases hcf : (callFieldSrc call idx).constFin with
  | some c =>
    rw [hcf] at hsrc
    subst hsrc
    have h1 : DetRun call.isUniv M w 1
        (ts.toCfg (.inr (.inr (.inr (call, .fieldStart idx)))) st0)
        (ts.toCfg (.inr (.inr (.inr (call, .emitConst idx c 0)))) (st0 + 1)) := by
      refine DetRun.single call.isUniv M w (hk_next _) fun b => ?_
      rw [next_toCfg_of_action M w b ts (.inr (.inr (.inr (call, .fieldStart idx)))) st0
        { next := .inr (.inr (.inr (call, .emitConst idx c 0))) } (alt_or_of_eq (hk_next _))
        (by rw [ac0Machine_tr_dcl, dclFieldAct_fieldStart_const _ _ hcf])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
    have h2 := dcl_emitConst_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1)
      call idx c pre ts htIn hpIn htBnd hpBnd
    have hchunk : constEmitList (decide (idx.val < 4)) c = chunk := by
      rw [constEmitList_eq]
      cases h : decide (idx.val < 4) <;> simp_all [chunk]
    refine ⟨1 + (chunk.length + 1), ?_, ?_⟩
    · have hlen := length_constEmitList_le (decide (idx.val < 4)) c
      rw [hchunk] at hlen
      omega
    · dsimp only at h2
      rw [hchunk] at h2
      simpa only [Nat.add_assoc] using h1.trans h2 (hk_next _)
  | none =>
    rw [hcf] at hsrc
    exact dcl_buildField_nonconst_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos hv call idx pre ts
      htW hpW htSc hpSc htIn hpIn htBnd hpBnd hcf hsrc

private theorem hasSrc_eval_arg {kTM : ℕ} {ts : TapeState kTM} {W n u g j u' : ℕ}
    (s : ArgSrc)
    (h : match s.constFin with
      | some _ => True | none => ts.HasSrc s W (s.eval n u g j u')) :
    match s.constFin with
    | some c => s.eval n u g j u' = c.val
    | none => ts.HasSrc s W (s.eval n u g j u') := by
  cases s with
  | const0 | const1 | const2 => rfl
  | tapeN | tapeU | tapeG | tapeJ | tapeU' => exact h

private theorem bndTape_zero_update :
    Function.update (fun _ : ℤ => (none : Option Bool)) 0 (some false) = bndTape := by
  funext z
  by_cases hz : z = 0 <;> simp [bndTape, hz]

private theorem bndTape_hi_update (n : ℕ) :
    Function.update bndTape (n + 1 : ℤ) (some true) = simTapeBnd n := by
  funext z
  by_cases hz : z = (n + 1 : ℤ)
  · simp [simTapeBnd, hz, show (n : ℤ) + 1 ≠ 0 by omega]
  · simp [bndTape, simTapeBnd, hz]

private theorem dcl_rewIn_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (enc : List Bool) (call : DCLCall d) (ts : TapeState kTM)
    (htBnd : ts.tBnd = simTapeBnd enc.length)
    (hk_eq : (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).kind
        (.inr (.inr (.inr (call, .rewIn)))) =
      if call.isUniv then .universal else .existential)
    (hk_or : (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).kind
        (.inr (.inr (.inr (call, .rewIn)))) = .existential ∨
      (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).kind
        (.inr (.inr (.inr (call, .rewIn)))) = .universal) :
    DetRun call.isUniv (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w (enc.length + 1)
      (({ ts with pIn := (enc.length : ℤ), pBnd := (enc.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .rewIn)))) st0)
      (({ ts with pIn := 1, pBnd := 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .startTM)))) (st0 + (enc.length + 1))) := by
  let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
  simpa only [show ((enc.length : ℤ) - 1) + 1 = enc.length by omega] using
    DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .rewIn))))
      (.inr (.inr (.inr (call, .startTM))))
      (fun p => { ts with pIn := p + 1, pBnd := p + 1 }) ({ ts with pIn := 1, pBnd := 1 })
      enc.length st0 hk_eq
      (fun k hk b => by
        rw [next_toCfg_of_action M w b
          ({ ts with pIn := (k : ℤ) + 1, pBnd := (k : ℤ) + 1 } : TapeState kTM)
          (.inr (.inr (.inr (call, .rewIn)))) (st0 + (enc.length - (k + 1)))
          { next := .inr (.inr (.inr (call, .rewIn))), dIn := -1, dBnd := -1 } hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_rewIn]
          simp only [mkWork_tBnd, htBnd,
            simTapeBnd_inner (by omega : 1 ≤ (k : ℤ) + 1) (by omega : (k : ℤ) + 1 ≤ enc.length),
            reduceCtorEq, ↓reduceIte])]
        simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
          add_neg_cancel_right, show ((k : ℤ) - 1) + 1 = (k : ℤ) by omega]
        congr 1
        omega)
      (fun b => by
        rw [next_toCfg_of_action M w b
          ({ ts with pIn := (-1 : ℤ) + 1, pBnd := (-1 : ℤ) + 1 } : TapeState kTM)
          (.inr (.inr (.inr (call, .rewIn)))) (st0 + enc.length)
          { next := .inr (.inr (.inr (call, .startTM))), dIn := 1, dBnd := 1 } hk_or (by
          rw [ac0Machine_tr_dcl, dclFieldAct_rewIn]
          simp only [mkWork_tBnd, htBnd, neg_add_cancel, simTapeBnd_zero, ↓reduceIte])]
        simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
          neg_add_cancel, zero_add]
        rfl)

private theorem dcl_buildInput_tag_hasSrc {kTM : ℕ} (ts : TapeState kTM) (W : ℕ) (tag : Fin 3) :
    match (match tag with | 0 => ArgSrc.const0 | 1 => .const1 | 2 => .const2).constFin with
    | some c => tag.val = c.val
    | none => ts.HasSrc (match tag with | 0 => ArgSrc.const0 | 1 => .const1 | 2 => .const2) W
        tag.val := by
  rcases tag with ⟨_ | _ | _ | _, hk⟩
  · simp only [ArgSrc.constFin]
    rfl
  · simp only [ArgSrc.constFin]
    rfl
  · simp only [ArgSrc.constFin]
    rfl
  · omega

private theorem argSrc_eval_lt (s : ArgSrc) {W n u g j u' : ℕ} (hW : 2 ≤ W)
    (hn : n < 2 ^ W) (hu : u < 2 ^ W) (hg : g < 2 ^ W) (hj : j < 2 ^ W) (hu' : u' < 2 ^ W) :
    s.eval n u g j u' < 2 ^ W := by
  cases s <;> simp only [ArgSrc.eval] <;>
    first | exact hn | exact hu | exact hg | exact hj | exact hu' |
      exact Nat.two_pow_pos W |
      exact lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW) |
      exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW)

private theorem dcl_buildInput_finish {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (enc : List Bool) (call : DCLCall d) (ts : TapeState kTM) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetRun call.isUniv M w (1 + (enc.length + 1))
      (({ ts with
          tIn := wordTape enc, pIn := 1 + (enc.length : ℤ),
          tBnd := bndTape, pBnd := 1 + (enc.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .finishIn)))) st0)
      (({ ts with tIn := wordTape enc, pIn := 1, tBnd := simTapeBnd enc.length, pBnd := 1 } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .startTM))))
        (st0 + (1 + (enc.length + 1)))) := by
  intro M
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hfin : DetRun call.isUniv M w 1
      (({ ts with
          tIn := wordTape enc, pIn := 1 + (enc.length : ℤ),
          tBnd := bndTape, pBnd := 1 + (enc.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .finishIn)))) st0)
      (({ ts with
          tIn := wordTape enc, pIn := (enc.length : ℤ),
          tBnd := simTapeBnd enc.length, pBnd := (enc.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .rewIn)))) (st0 + 1)) :=
    DetRun.single call.isUniv M w (hk_eq _) fun b => by
      rw [next_toCfg_of_action M w b
        ({ ts with
            tIn := wordTape enc, pIn := 1 + (enc.length : ℤ),
            tBnd := bndTape, pBnd := 1 + (enc.length : ℤ) } : TapeState kTM)
        (.inr (.inr (.inr (call, .finishIn)))) st0
        { next := .inr (.inr (.inr (call, .rewIn))),
          wBnd := some (some true), dIn := -1, dBnd := -1 }
        (alt_or_of_eq (hk_eq _)) (by rw [ac0Machine_tr_dcl, dclFieldAct_finishIn])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        show 1 + (enc.length : ℤ) = (enc.length + 1 : ℤ) by omega,
        bndTape_hi_update, add_neg_cancel_right]
  have hrew := dcl_rewIn_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + 1) enc call ({ ts with tIn := wordTape enc, tBnd := simTapeBnd enc.length })
    rfl (hk_eq _) (alt_or_of_eq (hk_eq _))
  simpa only [Nat.add_assoc] using hfin.trans hrew (hk_eq _)

private theorem dcl_buildInput_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 n u g j u' : ℕ} (hW : 2 ≤ W)
    (hn : n < 2 ^ W) (hu : u < 2 ^ W) (hg : g < 2 ^ W) (hj : j < 2 ^ W) (hu' : u' < 2 ^ W)
    (call : DCLCall d) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = fun _ => none) (hpIn : ts.pIn = 0)
    (htBnd : ts.tBnd = fun _ => none) (hpBnd : ts.pBnd = 0)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (ha0 : match call.a0.constFin with
      | some _ => True | none => ts.HasSrc call.a0 W (call.a0.eval n u g j u'))
    (ha1 : match call.a1.constFin with
      | some _ => True | none => ts.HasSrc call.a1 W (call.a1.eval n u g j u'))
    (ha2 : match call.a2.constFin with
      | some _ => True | none => ts.HasSrc call.a2 W (call.a2.eval n u g j u')) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let q : TC0DCLQuery := ⟨call.tag.val, n, call.a0.eval n u g j u',
      call.a1.eval n u g j u', call.a2.eval n u g j u'⟩
    let enc := encTC0DCLQuery q
    ∃ S ≤ 32 * W + 41,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)
        (({ ts with tIn := wordTape enc, pIn := 1, tBnd := simTapeBnd enc.length, pBnd := 1 } :
          TapeState kTM).toCfg (.inr (.inr (.inr (call, .startTM)))) (st0 + S)) := by
  intro M q enc
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hval_lt : ∀ s : ArgSrc, s.eval n u g j u' < 2 ^ W :=
    fun s => argSrc_eval_lt s hW hn hu hg hj hu'
  let f1 := delimit q.tag.bits
  let f2 := f1 ++ delimit q.inputLen.bits
  let f3 := f2 ++ delimit q.arg0.bits
  let f4 := f3 ++ delimit q.arg1.bits
  let mkPre (l : List Bool) : TapeState kTM :=
    { ts with
      tIn := wordTape l, pIn := 1 + (l.length : ℤ),
      tBnd := bndTape, pBnd := 1 + (l.length : ℤ) }
  have hinit : DetRun call.isUniv M w 1
      (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)
      ((mkPre []).toCfg (.inr (.inr (.inr (call, .fieldStart 0)))) (st0 + 1)) :=
    DetRun.single call.isUniv M w (hk_eq _) fun b => by
      rw [next_toCfg_of_action M w b ts (.inr (.inr (.inr (call, .initBnd)))) st0
        { next := .inr (.inr (.inr (call, .fieldStart 0))),
          wBnd := some (some false), dIn := 1, dBnd := 1 }
        (alt_or_of_eq (hk_eq _)) (by rw [ac0Machine_tr_dcl, dclFieldAct_initBnd])]
      have htIn' : ts.tIn = wordTape [] := htIn.trans wordTape_nil.symm
      simp only [mkPre, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        htIn', htBnd, hpIn, hpBnd, zero_add, List.length_nil, Nat.cast_zero, bndTape_zero_update]
  obtain ⟨S0, hS0, d0⟩ := dcl_buildField_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (lt_of_lt_of_le (lt_of_lt_of_le call.tag.isLt (by decide : 3 ≤ 2 ^ 2))
      (Nat.pow_le_pow_right (by decide) hW))
    (by omega) call 0 [] (mkPre []) (st0 := st0 + 1) htW hpW htSc hpSc rfl rfl rfl rfl
    (dcl_buildInput_tag_hasSrc (mkPre []) W call.tag)
  obtain ⟨S1, hS1, d1⟩ := dcl_buildField_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) hn
    (by omega) call 1 f1 (mkPre f1) (st0 := st0 + 1 + S0) htW hpW htSc hpSc rfl rfl rfl rfl
    ⟨htN, hpN⟩
  obtain ⟨S2, hS2, d2⟩ := dcl_buildField_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (hval_lt call.a0) (by omega) call 2 f2 (mkPre f2) (st0 := st0 + 1 + S0 + S1) htW hpW htSc
    hpSc rfl rfl rfl rfl (hasSrc_eval_arg call.a0 ha0)
  obtain ⟨S3, hS3, d3⟩ := dcl_buildField_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (hval_lt call.a1) (by omega) call 3 f3 (mkPre f3) (st0 := st0 + 1 + S0 + S1 + S2) htW hpW
    htSc hpSc rfl rfl rfl rfl (hasSrc_eval_arg call.a1 ha1)
  obtain ⟨S4, hS4, d4⟩ := dcl_buildField_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (hval_lt call.a2) (by omega) call 4 f4 (mkPre f4) (st0 := st0 + 1 + S0 + S1 + S2 + S3) htW hpW
    htSc hpSc rfl rfl rfl rfl (hasSrc_eval_arg call.a2 ha2)
  have henc_eq : f4 ++ q.arg2.bits = enc := (encTC0DCLQuery_eq q).symm
  have hlen_bnd := length_encTC0DCLQuery_bounds (q := q) call.tag.isLt hn
    (hval_lt call.a0) (hval_lt call.a1) (hval_lt call.a2)
  rw [dclNextField_0, List.nil_append] at d0
  rw [dclNextField_1] at d1
  rw [dclNextField_2] at d2
  rw [dclNextField_3] at d3
  simp only [show ((4 : Fin 5).val < 4) = False from by decide, ↓reduceIte] at d4
  rw [dclNextField_4, show f4 ++ (call.a2.eval n u g j u').bits = enc from henc_eq] at d4
  have hfin := dcl_buildInput_finish tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + 1 + S0 + S1 + S2 + S3 + S4) enc call ts
  have hchain := (((((hinit.trans d0 (hk_eq _)).trans d1 (hk_eq _)).trans d2 (hk_eq _)).trans
    d3 (hk_eq _)).trans d4 (hk_eq _)).trans hfin (hk_eq _)
  exact ⟨1 + S0 + S1 + S2 + S3 + S4 + (1 + (enc.length + 1)), by dsimp only [enc] at *; omega,
    by simpa only [Nat.add_assoc] using hchain⟩

/-! ### Phase 4b: Multi-tape TM simulation and work/input tape cleanup -/

private def visInterval (L R : ℤ) (z : ℤ) : Option Bool :=
  if L ≤ z ∧ z ≤ R then some (if z = 0 then false else true) else none

private theorem visInterval_extend {L R p : ℤ} (hL : L ≤ 0) (hR : 0 ≤ R)
    (hp1 : L - 1 ≤ p) (hp2 : p ≤ R + 1) :
    (if ((visInterval L R) p).isSome then visInterval L R
     else Function.update (visInterval L R) p (some true)) =
      visInterval (min L p) (max R p) := by
  by_cases hp : L ≤ p ∧ p ≤ R
  · simp only [visInterval, hp, and_self, ↓reduceIte, Option.isSome_some,
      min_eq_left hp.1, max_eq_left hp.2]
  · have hnone : (visInterval L R p).isSome = false := by
      simp only [visInterval, hp, ↓reduceIte, Option.isSome_none]
    have hpne0 : p ≠ 0 := by omega
    rw [hnone]
    funext z
    by_cases hz : z = p
    · subst hz
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, visInterval,
        show min L z ≤ z ∧ z ≤ max R z by omega, and_self, hpne0]
    · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hz, visInterval]
      split_ifs with h1 h2 <;> first | rfl | omega

private def OpenVisTape (L R : ℤ) (tW tV : ℤ → Option Bool) (pW pV : ℤ) : Prop :=
  L ≤ 0 ∧ 0 ≤ R ∧ pV = pW ∧ L - 1 ≤ pW ∧ pW ≤ R + 1 ∧
  tV = visInterval L R ∧ ∀ z, ¬ (L ≤ z ∧ z ≤ R) → tW z = none

private def ClosedVisTape (L R : ℤ) (tW tV : ℤ → Option Bool) (pW pV : ℤ) : Prop :=
  L ≤ 0 ∧ 0 ≤ R ∧ pV = pW ∧ L ≤ pW ∧ pW ≤ R ∧
  tV = visInterval L R ∧ ∀ z, ¬ (L ≤ z ∧ z ≤ R) → tW z = none

private theorem getLastD_snoc {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l generalizing d with
  | nil => rfl
  | cons a t ih =>
    rw [List.cons_append, List.getLastD_cons]
    exact ih a

private def SimInv {kTM : ℕ} {StateTM : Type} {enc : List Bool}
    (cfg : Turing.Cfg kTM Bool StateTM enc) (out : Bool) (B : ℤ) (ts : TapeState kTM) : Prop :=
  ts.tIn = wordTape enc ∧ ts.pIn = (cfg.inputPos.val : ℤ) ∧
  ts.tBnd = simTapeBnd enc.length ∧ ts.pBnd = (cfg.inputPos.val : ℤ) ∧
  out = cfg.output.getLastD false ∧
  ∀ i : Fin kTM, ∃ L R : ℤ, -B ≤ L ∧ R ≤ B ∧
    ts.tWork i = cfg.workTapes i ∧ ts.pWork i = cfg.workTapePos i ∧
    OpenVisTape L R (ts.tWork i) (ts.tVis i) (ts.pWork i) (ts.pVis i)

private theorem simInv_wordTape_eq_inputSymbol {kTM : ℕ} {StateTM : Type} {enc : List Bool}
    (cfg : Turing.Cfg kTM Bool StateTM enc) :
    wordTape enc (cfg.inputPos.val : ℤ) = cfg.inputSymbol := by
  by_cases h0 : cfg.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0), h0, wordTape_none (by omega)]
  · by_cases h1 : cfg.inputPos.val = enc.length + 1
    · rw [inputSymbol_eq_none_of_boundary (Or.inr h1), h1, wordTape_none (by omega)]
    · have hlt : cfg.inputPos.val - 1 < enc.length := by
        have := cfg.inputPos.isLt
        omega
      have hpos : cfg.inputPos.val = 1 + (cfg.inputPos.val - 1) := by omega
      have hposZ : (cfg.inputPos.val : ℤ) = 1 + ((cfg.inputPos.val - 1 : ℕ) : ℤ) := by omega
      rw [inputSymbolInner (cfg.inputPos.val - 1) hpos hlt]
      have hw := wordTape_at (w := enc) hlt
      rwa [← hposZ] at hw

private theorem simInv_iDir_eq {n : ℕ} (pos : Fin (n + 2)) (m : SignType) :
    ((if simTapeBnd n (pos.val : ℤ) = some false ∧ m = -1 then (0 : SignType)
      else if simTapeBnd n (pos.val : ℤ) = some true ∧ m = 1 then 0
      else m : SignType) : ℤ) =
      ((moveInputPos pos m).val : ℤ) - (pos.val : ℤ) := by
  rw [val_moveInputPos_eq]
  have hlt := pos.isLt
  have hcz : (SignType.zero : ℤ) = 0 := rfl
  have hcp : (SignType.pos : ℤ) = 1 := rfl
  have hcn : (SignType.neg : ℤ) = -1 := rfl
  cases m with
  | zero =>
    simp only [show (SignType.zero = -1) ↔ False by decide,
      show (SignType.zero = 1) ↔ False by decide, and_false, ↓reduceIte, hcz]
    omega
  | pos =>
    simp only [show (SignType.pos = -1) ↔ False by decide,
      show (SignType.pos = 1) ↔ True by decide, and_false, and_true, ↓reduceIte]
    by_cases h1 : pos.val = n + 1
    · have hsb : simTapeBnd n (pos.val : ℤ) = some true := by
        have hne : (n : ℤ) + 1 ≠ 0 := by omega
        have h1Z : (pos.val : ℤ) = (n : ℤ) + 1 := by omega
        simp only [simTapeBnd, hne, h1Z, ↓reduceIte]
      simp only [hsb, ↓reduceIte, SignType.coe_zero]
      omega
    · have hsb : simTapeBnd n (pos.val : ℤ) ≠ some true := by
        have h1Z : (pos.val : ℤ) ≠ (n : ℤ) + 1 := by omega
        by_cases h0 : (pos.val : ℤ) = 0
        · simp [simTapeBnd, h0]
        · simp [simTapeBnd, h1Z]
      simp only [hsb, ↓reduceIte, hcp]
      omega
  | neg =>
    simp only [show (SignType.neg = -1) ↔ True by decide,
      show (SignType.neg = 1) ↔ False by decide, and_true, and_false, ↓reduceIte]
    by_cases h0 : pos.val = 0
    · have hsb : simTapeBnd n (pos.val : ℤ) = some false := by simp [simTapeBnd, h0]
      simp only [hsb, ↓reduceIte, SignType.coe_zero]
      omega
    · have hsb : simTapeBnd n (pos.val : ℤ) ≠ some false := by
        have h0Z : (pos.val : ℤ) ≠ 0 := by omega
        by_cases h1 : (pos.val : ℤ) = (n : ℤ) + 1
        · have hne : (n : ℤ) + 1 ≠ 0 := by omega
          simp only [simTapeBnd, h1, hne, ↓reduceIte]
          decide
        · simp only [simTapeBnd, h0Z, h1, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
      simp only [hsb, ↓reduceIte, hcn]
      omega

private theorem dcl_sim_step_tape {kTM : ℕ} {StateTM : Type} {Kw Cw d : ℕ} {enc : List Bool}
    (act : Turing.Action kTM Bool StateTM) (cfg : Turing.Cfg kTM Bool StateTM enc)
    (B : ℤ) (ts : TapeState kTM) (a : TapeAct kTM (AC0State Kw Cw d kTM StateTM))
    (i : Fin kTM) (haW : a.wWork i = (act.workTapes i).1) (haDW : a.dWork i = (act.workTapes i).2)
    (haV : a.wVis i = if (ts.tVis i (ts.pVis i)).isSome then none else some (some true))
    (haDV : a.dVis i = (act.workTapes i).2)
    (hi : ∃ L R : ℤ, -B ≤ L ∧ R ≤ B ∧
      ts.tWork i = cfg.workTapes i ∧ ts.pWork i = cfg.workTapePos i ∧
      OpenVisTape L R (ts.tWork i) (ts.tVis i) (ts.pWork i) (ts.pVis i)) :
    ∃ L R : ℤ, -(B + 1) ≤ L ∧ R ≤ B + 1 ∧
      (ts.applyAct a).tWork i = (act.apply cfg).workTapes i ∧
      (ts.applyAct a).pWork i = (act.apply cfg).workTapePos i ∧
      OpenVisTape L R ((ts.applyAct a).tWork i) ((ts.applyAct a).tVis i)
        ((ts.applyAct a).pWork i) ((ts.applyAct a).pVis i) := by
  obtain ⟨L, R, hLB, hRB, htw, hpw, hL0, h0R, hpv, hL1, hR1, htv, hnone⟩ := hi
  let p := ts.pWork i
  have hdm : -1 ≤ ((act.workTapes i).2 : ℤ) ∧ ((act.workTapes i).2 : ℤ) ≤ 1 := by
    rcases (act.workTapes i).2 with _ | _ | _ <;> decide
  have hp_next : (ts.applyAct a).pVis i = ts.pVis i + ((act.workTapes i).2 : ℤ) := by
    simp only [TapeState.applyAct, haDV]
  have hpW_next : (ts.applyAct a).pWork i = p + ((act.workTapes i).2 : ℤ) := by
    simp only [TapeState.applyAct, haDW, p]
  refine ⟨min L p, max R p, by omega, by omega, ?_, ?_, by omega, by omega, by omega,
    by omega, by omega, ?_, ?_⟩
  · funext z
    simp only [TapeState.applyAct, updTape, haW, Action.apply_workTapes_eq_ite, htw, hpw]
    rcases (act.workTapes i).1 with _ | s <;> split_ifs with hz <;> simp [hz]
  · simp only [Action.apply_workTapePos, hpW_next, hpw, p]
  · simp only [TapeState.applyAct, haV]
    rw [← visInterval_extend hL0 h0R hL1 hR1, htv, hpv]
    cases (visInterval L R p).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte, updTape]
    · simp only [↓reduceIte, updTape]
  · intro z hz
    simp only [TapeState.applyAct, updTape, haW]
    rcases (act.workTapes i).1 with _ | s
    · exact hnone z fun ⟨h1, h2⟩ =>
        hz ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩
    · dsimp only
      rw [Function.update_of_ne (fun hzp => hz ⟨le_trans (min_le_right _ _) hzp.ge,
        le_trans hzp.le (le_max_right _ _)⟩)]
      exact hnone z fun ⟨h1, h2⟩ =>
        hz ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩

private theorem dcl_sim_step {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} {enc : List Bool} (call : DCLCall d)
    (cfg : Turing.Cfg kTM Bool StateTM enc) (q : StateTM) (hq : cfg.state = some q)
    (out : Bool) (B : ℤ) (ts : TapeState kTM) (hinv : SimInv cfg out B ts) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    let out' := act.output.getD out
    let nextPh := match act.state with | some q' => DCLPhase.sim q' out' | none => .markLast out'
    ∃ ts' : TapeState kTM,
      (∀ b, M.next w b (ts.toCfg (.inr (.inr (.inr (call, .sim q out)))) st0) =
        ts'.toCfg (.inr (.inr (.inr (call, nextPh)))) (st0 + 1)) ∧
      ts'.tW = ts.tW ∧ ts'.pW = ts.pW ∧ ts'.tSc = ts.tSc ∧ ts'.pSc = ts.pSc ∧
      ts'.tN = ts.tN ∧ ts'.pN = ts.pN ∧ ts'.tU = ts.tU ∧ ts'.pU = ts.pU ∧
      ts'.tG = ts.tG ∧ ts'.pG = ts.pG ∧ ts'.tJ = ts.tJ ∧ ts'.pJ = ts.pJ ∧
      ts'.tU' = ts.tU' ∧ ts'.pU' = ts.pU' ∧
      ts'.idxT = ts.idxT ∧ ts'.idxP = ts.idxP ∧
      SimInv (tm.step cfg) out' (B + 1) ts' := by
  intro M act out' nextPh
  obtain ⟨htIn, hpIn, htBnd, hpBnd, hout, hwork⟩ := hinv
  let iDir : SignType :=
    if ts.tBnd ts.pBnd = some false ∧ act.inputTape = -1 then 0
    else if ts.tBnd ts.pBnd = some true ∧ act.inputTape = 1 then 0
    else act.inputTape
  let a : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
    { next := .inr (.inr (.inr (call, nextPh))), dIn := iDir, dBnd := iDir,
      wWork := fun i => (act.workTapes i).1, dWork := fun i => (act.workTapes i).2,
      wVis := fun i => if (ts.tVis i (ts.pVis i)).isSome then none else some (some true),
      dVis := fun i => (act.workTapes i).2 }
  refine ⟨ts.applyAct a, fun b => ?_, rfl, Int.add_zero _, rfl, Int.add_zero _, rfl, Int.add_zero _,
    rfl, Int.add_zero _, rfl, Int.add_zero _, rfl, Int.add_zero _, rfl, Int.add_zero _,
    rfl, Int.add_zero _, ?_⟩
  · have hk_or : M.kind (.inr (.inr (.inr (call, .sim q out)))) = .existential ∨
        M.kind (.inr (.inr (.inr (call, .sim q out)))) = .universal := by
      cases h : call.isUniv
      · simp only [M, ac0Machine, ac0Kind, h, Bool.false_eq_true, ↓reduceIte, true_or]
      · simp only [M, ac0Machine, ac0Kind, h, ↓reduceIte, or_true]
    refine next_toCfg_of_action M w b ts _ st0 a hk_or ?_
    have hinp : ts.tIn ts.pIn = cfg.inputSymbol :=
      htIn ▸ hpIn ▸ simInv_wordTape_eq_inputSymbol cfg
    have hws : (fun i => ts.tWork i (ts.pWork i)) = cfg.workTapeSymbols := by
      funext i
      obtain ⟨_, _, _, _, htw, hpw, _⟩ := hwork i
      rw [htw, hpw]
      rfl
    rw [ac0Machine_tr_dcl, dclFieldAct_sim]
    simp only [mkWork_tIn, mkWork_tBnd, mkWork_tWork, mkWork_tVis, hinp, hws]
    dsimp only [a, nextPh, iDir, act]
  · rw [step_of_state hq]
    have hpos : (ts.pIn + (iDir : ℤ)) = ((moveInputPos cfg.inputPos act.inputTape).val : ℤ) := by
      have hid := simInv_iDir_eq cfg.inputPos act.inputTape
      dsimp only [iDir]
      rw [htBnd, hpBnd, hpIn]
      omega
    refine ⟨htIn, ?_, htBnd, ?_, ?_, fun i =>
      dcl_sim_step_tape act cfg B ts a i rfl rfl rfl rfl (hwork i)⟩
    · simp only [Action.apply_inputPos, TapeState.applyAct, a]
      exact hpos
    · dsimp only [act] at hpos
      simp only [Action.apply_inputPos, TapeState.applyAct, a]
      rw [hpBnd, ← hpIn]
      exact hpos
    · simp only [out', Action.apply_output, hout]
      cases act.output with
      | none => simp
      | some v => exact (getLastD_snoc cfg.output v false).symm

private theorem dcl_sim_upto {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} {enc : List Bool} (call : DCLCall d) (k : ℕ) (ts0 : TapeState kTM)
    (htIn : ts0.tIn = wordTape enc) (hpIn : ts0.pIn = 1)
    (htBnd : ts0.tBnd = simTapeBnd enc.length) (hpBnd : ts0.pBnd = 1)
    (htWork : ∀ i, ts0.tWork i = fun _ => none) (hpWork : ∀ i, ts0.pWork i = 0)
    (htVis : ∀ i, ts0.tVis i = visInterval 0 0) (hpVis : ∀ i, ts0.pVis i = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    (∃ τ ≤ k, ∃ out ts', (tm.runFrom (tm.initCfg enc) τ).state = none ∧
      DetRun call.isUniv M w τ
        (ts0.toCfg (.inr (.inr (.inr (call, .sim tm.q₀ false)))) st0)
        (ts'.toCfg (.inr (.inr (.inr (call, .markLast out)))) (st0 + τ)) ∧
      SimInv (tm.runFrom (tm.initCfg enc) τ) out τ ts' ∧
      ts'.tW = ts0.tW ∧ ts'.pW = ts0.pW ∧ ts'.tSc = ts0.tSc ∧ ts'.pSc = ts0.pSc ∧
      ts'.tN = ts0.tN ∧ ts'.pN = ts0.pN ∧ ts'.tU = ts0.tU ∧ ts'.pU = ts0.pU ∧
      ts'.tG = ts0.tG ∧ ts'.pG = ts0.pG ∧ ts'.tJ = ts0.tJ ∧ ts'.pJ = ts0.pJ ∧
      ts'.tU' = ts0.tU' ∧ ts'.pU' = ts0.pU' ∧ ts'.idxT = ts0.idxT ∧ ts'.idxP = ts0.idxP) ∨
    (∃ q out ts', (tm.runFrom (tm.initCfg enc) k).state = some q ∧
      DetRun call.isUniv M w k
        (ts0.toCfg (.inr (.inr (.inr (call, .sim tm.q₀ false)))) st0)
        (ts'.toCfg (.inr (.inr (.inr (call, .sim q out)))) (st0 + k)) ∧
      SimInv (tm.runFrom (tm.initCfg enc) k) out k ts' ∧
      ts'.tW = ts0.tW ∧ ts'.pW = ts0.pW ∧ ts'.tSc = ts0.tSc ∧ ts'.pSc = ts0.pSc ∧
      ts'.tN = ts0.tN ∧ ts'.pN = ts0.pN ∧ ts'.tU = ts0.tU ∧ ts'.pU = ts0.pU ∧
      ts'.tG = ts0.tG ∧ ts'.pG = ts0.pG ∧ ts'.tJ = ts0.tJ ∧ ts'.pJ = ts0.pJ ∧
      ts'.tU' = ts0.tU' ∧ ts'.pU' = ts0.pU' ∧ ts'.idxT = ts0.idxT ∧ ts'.idxP = ts0.idxP) := by
  intro M
  induction k with
  | zero =>
    refine Or.inr ⟨tm.q₀, false, ts0, rfl, DetRun.rfl call.isUniv M w _, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨htIn, by simp [MultiTapeTM.runFrom, hpIn], htBnd,
      by simp [MultiTapeTM.runFrom, hpBnd], rfl, fun i => ?_⟩
    have hpwi := hpWork i
    exact ⟨0, 0, by omega, by omega, htWork i, hpwi, by omega, by omega,
      by rw [hpVis i, hpwi], by omega, by omega, htVis i, fun z _ => by rw [htWork i]⟩
  | succ k ih =>
    rcases ih with ⟨τ, hτ, out, ts', hhalt, hrun, hinv, hrest⟩ |
        ⟨q, out, ts', hq, hrun, hinv, hrest⟩
    · exact Or.inl ⟨τ, Nat.le_succ_of_le hτ, out, ts', hhalt, hrun, hinv, hrest⟩
    · obtain ⟨ts'', hstep, hrest', hinv'⟩ :=
        dcl_sim_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos (st0 := st0 + k) call _ q hq out k ts' hinv
      have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
          if call.isUniv then .universal else .existential := fun _ => rfl
      have hrun' := hrun.trans (DetRun.single call.isUniv M w (hk_eq _) hstep) (hk_eq _)
      have hstep_cfg : tm.step (tm.runFrom (tm.initCfg enc) k) =
          tm.runFrom (tm.initCfg enc) (k + 1) := by
        simp only [MultiTapeTM.runFrom, ← Nat.succ_eq_add_one, Function.iterate_succ_apply']
      rw [hstep_cfg] at hinv'
      obtain ⟨hpW', htSc', hpSc', htN', hpN', htU', hpU', htG', hpG',
        htJ', hpJ', htU'', hpU'', hidxT', hidxP', hinv_sim⟩ := hinv'
      have hst' : (tm.runFrom (tm.initCfg enc) (k + 1)).state =
          (tm.tr q (tm.runFrom (tm.initCfg enc) k).inputSymbol
            (tm.runFrom (tm.initCfg enc) k).workTapeSymbols).state := by
        rw [← hstep_cfg, step_of_state hq, Action.apply_state]
      cases hns : (tm.tr q (tm.runFrom (tm.initCfg enc) k).inputSymbol
          (tm.runFrom (tm.initCfg enc) k).workTapeSymbols).state with
      | none =>
        simp only [hns] at hst' hrun'
        exact Or.inl ⟨k + 1, le_rfl, _, ts'', hst', hrun',
          by simpa only [Nat.cast_add, Nat.cast_one] using hinv_sim, by grind only⟩
      | some q' =>
        simp only [hns] at hst' hrun'
        exact Or.inr ⟨q', _, ts'', hst', hrun',
          by simpa only [Nat.cast_add, Nat.cast_one] using hinv_sim, by grind only⟩

private theorem dcl_vis_init :
    Function.update (fun _ : ℤ => (none : Option Bool)) 0 (some false) = visInterval 0 0 := by
  funext z
  by_cases hz : z = 0
  · simp [visInterval, hz]
  · rw [Function.update_of_ne hz, visInterval]
    symm
    rw [ite_eq_right_iff]
    intro h
    omega

private def ClosedVisInv {kTM : ℕ} (ts : TapeState kTM) (B : ℕ) : Prop :=
  ∀ i : Fin kTM, ∃ L R : ℤ, -(B : ℤ) ≤ L ∧ R ≤ B ∧
    ClosedVisTape L R (ts.tWork i) (ts.tVis i) (ts.pWork i) (ts.pVis i)

private theorem dcl_sim_markLast_vis {kTM : ℕ} {State : Type} (ts1 : TapeState kTM) (τ : ℕ)
    (nextQ : State)
    (hinv : ∀ i : Fin kTM, ∃ L R : ℤ, -(τ : ℤ) ≤ L ∧ R ≤ τ ∧
      OpenVisTape L R (ts1.tWork i) (ts1.tVis i) (ts1.pWork i) (ts1.pVis i)) :
    ClosedVisInv (ts1.applyAct
      { next := nextQ,
        wVis := fun i =>
          if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) })
      (τ + 1) := by
  intro i
  obtain ⟨L, R, hLB, hRB, hL0, h0R, hpv, hL1, hR1, htv, hnone⟩ := hinv i
  have hpW_eq : (ts1.applyAct
      { next := nextQ,
        wVis := fun i =>
          if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) }).pWork i =
      ts1.pWork i := by
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  have hpV_eq : (ts1.applyAct
      { next := nextQ,
        wVis := fun i =>
          if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) }).pVis i =
      ts1.pVis i := by
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  have htW_eq : (ts1.applyAct
      { next := nextQ,
        wVis := fun i =>
          if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) }).tWork i =
      ts1.tWork i := by
    simp only [TapeState.applyAct, updTape]
  refine ⟨min L (ts1.pWork i), max R (ts1.pWork i), by omega, by omega, by omega, by omega,
    by rw [hpV_eq, hpW_eq]; exact hpv,
    by rw [hpW_eq]; exact min_le_right L (ts1.pWork i),
    by rw [hpW_eq]; exact le_max_right R (ts1.pWork i), ?_, ?_⟩
  · dsimp only [TapeState.applyAct]
    rw [← visInterval_extend hL0 h0R hL1 hR1, htv, hpv]
    cases (visInterval L R (ts1.pWork i)).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte, updTape]
    · simp only [↓reduceIte, updTape]
  · intro z hz
    rw [htW_eq]
    exact hnone z fun ⟨h1, h2⟩ =>
      hz ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩

private theorem dcl_sim_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} {enc : List Bool} (call : DCLCall d)
    {out : Bool} {T Ssp : ℕ} (hcomp : tm.ComputesInTimeAndSpace enc [out] T Ssp)
    (ts : TapeState kTM)
    (htIn : ts.tIn = wordTape enc) (hpIn : ts.pIn = 1)
    (htBnd : ts.tBnd = simTapeBnd enc.length) (hpBnd : ts.pBnd = 1)
    (htWork : ∀ i, ts.tWork i = fun _ => none) (hpWork : ∀ i, ts.pWork i = 0)
    (htVis : ∀ i, ts.tVis i = fun _ => none) (hpVis : ∀ i, ts.pVis i = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    ∃ τ ≤ T, ∃ pIn0 : ℕ, pIn0 ≤ enc.length + 1 ∧ ∃ ts',
      DetRun call.isUniv M w (τ + 2)
        (ts.toCfg (.inr (.inr (.inr (call, .startTM)))) st0)
        (ts'.toCfg (.inr (.inr (.inr (call, .cleanInR out)))) (st0 + (τ + 2))) ∧
      ts'.tIn = wordTape enc ∧ ts'.pIn = (pIn0 : ℤ) ∧
      ts'.tBnd = simTapeBnd enc.length ∧ ts'.pBnd = (pIn0 : ℤ) ∧
      ClosedVisInv ts' (τ + 1) ∧
      ts'.tW = ts.tW ∧ ts'.pW = ts.pW ∧ ts'.tSc = ts.tSc ∧ ts'.pSc = ts.pSc ∧
      ts'.tN = ts.tN ∧ ts'.pN = ts.pN ∧ ts'.tU = ts.tU ∧ ts'.pU = ts.pU ∧
      ts'.tG = ts.tG ∧ ts'.pG = ts.pG ∧ ts'.tJ = ts.tJ ∧ ts'.pJ = ts.pJ ∧
      ts'.tU' = ts.tU' ∧ ts'.pU' = ts.pU' ∧ ts'.idxT = ts.idxT ∧ ts'.idxP = ts.idxP := by
  intro M
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let ts0 := ({ ts with tVis := fun _ => visInterval 0 0 } : TapeState kTM)
  have hstart : DetRun call.isUniv M w 1
      (ts.toCfg (.inr (.inr (.inr (call, .startTM)))) st0)
      (ts0.toCfg (.inr (.inr (.inr (call, .sim tm.q₀ false)))) (st0 + 1)) := by
    refine DetRun.single call.isUniv M w (hk_eq _) fun b => ?_
    rw [next_toCfg_of_action M w b ts (.inr (.inr (.inr (call, .startTM)))) st0
      { next := .inr (.inr (.inr (call, .sim tm.q₀ false))), wVis := fun _ => some (some false) }
      (alt_or_of_eq (hk_eq _)) (by rw [ac0Machine_tr_dcl, dclFieldAct_startTM])]
    simp only [ts0, TapeState.applyAct, updTape, htVis, hpVis, dcl_vis_init, SignType.coe_zero,
      add_zero]
    rw [show (fun _ : Fin kTM => (0 : ℤ)) = ts.pVis from funext fun i => (hpVis i).symm]
  have hup := dcl_sim_upto tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1) call T ts0
    htIn hpIn htBnd hpBnd htWork hpWork (fun _ => rfl) hpVis
  have hhaltT : (tm.runFrom (tm.initCfg enc) T).Halted := (hcomp.runFrom_of_le le_rfl).1
  rcases hup with ⟨τ, hτ, out', ts1, hhaltτ, hrun, hinv, hrest⟩ | ⟨q, _, _, hq, _⟩
  · have hout_eq : out' = out := by
      have hcfg := tm.runFrom_eq_of_halt (tm.initCfg enc) hτ hhaltτ
      rw [hinv.2.2.2.2.1, ← hcfg, (hcomp.runFrom_of_le le_rfl).2]
      rfl
    subst hout_eq
    let aFin : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
      { next := .inr (.inr (.inr (call, .cleanInR out'))),
        wVis := fun i => if (ts1.tVis i (ts1.pVis i)).isSome then none else some (some true) }
    have hfin := DetRun.single call.isUniv M w (hk_eq _) fun b =>
      next_toCfg_of_action M w b ts1 (.inr (.inr (.inr (call, .markLast out')))) (st0 + 1 + τ)
        aFin (alt_or_of_eq (hk_eq _))
        (by rw [ac0Machine_tr_dcl, dclFieldAct_markLast]; simp only [mkWork_tVis]; rfl)
    refine ⟨τ, hτ, (tm.runFrom (tm.initCfg enc) τ).inputPos.val,
      Nat.lt_succ_iff.mp (tm.runFrom (tm.initCfg enc) τ).inputPos.isLt, ts1.applyAct aFin, ?_,
      by simpa only [TapeState.applyAct, updTape, aFin] using hinv.1,
      by simpa only [TapeState.applyAct, updTape, aFin, SignType.coe_zero, add_zero] using hinv.2.1,
      by simpa only [TapeState.applyAct, updTape, aFin] using hinv.2.2.1,
      by simpa only [TapeState.applyAct, updTape, aFin, SignType.coe_zero, add_zero] using
        hinv.2.2.2.1,
      dcl_sim_markLast_vis ts1 τ _
        (fun i => let ⟨L, R, hL, hR, _, _, ho⟩ := hinv.2.2.2.2.2 i; ⟨L, R, hL, hR, ho⟩), ?_⟩
    · have hchain := (hstart.trans hrun (hk_eq _)).trans hfin (hk_eq _)
      simpa only [Nat.add_assoc, show 1 + τ + 1 = τ + 2 by omega] using hchain
    · dsimp only [ts0] at hrest
      simpa only [TapeState.applyAct, updTape, aFin, SignType.coe_zero, add_zero] using hrest
  · exfalso
    change (tm.runFrom (tm.initCfg enc) T).state = none at hhaltT
    rw [hq] at hhaltT
    cases hhaltT

private theorem wordTape_take_erase (enc : List Bool) {k : ℕ} (hk : k < enc.length) :
    Function.update (wordTape (enc.take (k + 1))) ((k + 1 : ℕ) : ℤ) none =
      wordTape (enc.take k) := by
  funext z
  by_cases hz : z = ((k + 1 : ℕ) : ℤ)
  · subst hz
    rw [Function.update_self, wordTape_none]
    simp only [List.length_take]
    omega
  · rw [Function.update_of_ne hz]
    by_cases h1 : 1 ≤ z ∧ z ≤ (k : ℤ)
    · have hlt1 : (z - 1).toNat < (enc.take k).length := by
        simp only [List.length_take]
        omega
      have hlt2 : (z - 1).toNat < (enc.take (k + 1)).length := by
        simp only [List.length_take]
        omega
      have h1z : z = 1 + ((z - 1).toNat : ℤ) := by omega
      rw [h1z, wordTape_at hlt1, wordTape_at hlt2, List.getElem_take, List.getElem_take]
    · have hlen1 : ¬ (1 ≤ z ∧ z ≤ ((enc.take (k + 1)).length : ℤ)) := by
        simp only [List.length_take]
        omega
      have hlen2 : ¬ (1 ≤ z ∧ z ≤ ((enc.take k).length : ℤ)) := by
        simp only [List.length_take]
        omega
      rw [wordTape_none hlen1, wordTape_none hlen2]

private theorem dcl_cleanInR_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (enc : List Bool) (call : DCLCall d) (out : Bool)
    {p0 : ℕ} (hp0 : p0 ≤ enc.length + 1) (ts : TapeState kTM)
    (hpIn : ts.pIn = (p0 : ℤ))
    (htBnd : ts.tBnd = simTapeBnd enc.length) (hpBnd : ts.pBnd = (p0 : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let S := enc.length + 1 - p0 + 1
    DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .cleanInR out)))) st0)
      (({ ts with pIn := (enc.length : ℤ), tBnd := bndTape, pBnd := (enc.length : ℤ) } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .cleanInL out)))) (st0 + S)) := by
  intro M S
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hk_or : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, ph)))) = .universal := fun ph => by
    cases h : call.isUniv <;>
      simp only [hk_eq ph, h, Bool.false_eq_true, ↓reduceIte, or_true, true_or]
  have hR := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .cleanInR out))))
    (.inr (.inr (.inr (call, .cleanInL out))))
    (fun z => { ts with pIn := (p0 : ℤ) + z, pBnd := (p0 : ℤ) + z })
    (fun _ => .inr (.inr (.inr (call, .cleanInR out))))
    ({ ts with pIn := (enc.length : ℤ), tBnd := bndTape, pBnd := (enc.length : ℤ) })
    (enc.length + 1 - p0) st0 rfl (fun _ _ => hk_eq _)
    (fun k hk b => by
      have hne : simTapeBnd enc.length ((p0 : ℤ) + k) ≠ some true := by
        by_cases hz : (p0 : ℤ) + k = 0 <;> simp [simTapeBnd, hz]
        omega
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanInR out))), dIn := 1, dBnd := 1 }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanInR]
          simp only [mkWork_tBnd, htBnd, hne, ↓reduceIte])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanInL out))),
          wBnd := some none, dIn := -1, dBnd := -1 }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanInR]
          simp only [mkWork_tBnd, htBnd,
            show (p0 : ℤ) + ((enc.length + 1 - p0 : ℕ) : ℤ) = (enc.length : ℤ) + 1 by omega,
            simTapeBnd, show (enc.length : ℤ) + 1 ≠ 0 by omega, ↓reduceIte])]
      have htBnd' : Function.update (simTapeBnd enc.length) (enc.length + 1 : ℤ) none =
          bndTape := by
        funext z
        by_cases hz : z = (enc.length : ℤ) + 1
        · simp [bndTape, hz, show (enc.length : ℤ) + 1 ≠ 0 by omega]
        · simp [bndTape, simTapeBnd, hz]
      have hpe : (p0 : ℤ) + ((enc.length + 1 - p0 : ℕ) : ℤ) = (enc.length + 1 : ℤ) := by omega
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        htBnd, hpe, htBnd', show (enc.length : ℤ) + 1 + -1 = (enc.length : ℤ) by omega,
        Nat.add_assoc])
  have hR0 : ({ ts with pIn := (p0 : ℤ) + (0 : ℕ), pBnd := (p0 : ℤ) + (0 : ℕ) } :
      TapeState kTM) = ts := by
    cases ts
    dsimp only at hpIn hpBnd
    simp [hpIn, hpBnd]
  rw [Nat.cast_zero, add_zero] at hR hR0
  rwa [hR0] at hR

private theorem dcl_cleanInL_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (enc : List Bool) (call : DCLCall d) (out : Bool) (ts : TapeState kTM)
    (htIn : ts.tIn = wordTape enc) (hpIn : ts.pIn = (enc.length : ℤ))
    (htBnd : ts.tBnd = bndTape) (hpBnd : ts.pBnd = (enc.length : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ := if hk : 0 < kTM then .inr (.inr (.inr (call, .cleanW1 out ⟨0, hk⟩)))
      else ac0ReturnCont out call.cont
    DetRun call.isUniv M w (enc.length + 1)
      (ts.toCfg (.inr (.inr (.inr (call, .cleanInL out)))) st0)
      (({ ts with tIn := fun _ => none, pIn := 0, tBnd := fun _ => none, pBnd := 0 } :
        TapeState kTM).toCfg nextQ (st0 + (enc.length + 1))) := by
  intro M nextQ
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hk_or : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, ph)))) = .universal := fun ph => by
    cases h : call.isUniv <;>
      simp only [hk_eq ph, h, Bool.false_eq_true, ↓reduceIte, or_true, true_or]
  have hL := DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .cleanInL out)))) nextQ
    (fun p =>
      ({ ts with
          tIn := wordTape (enc.take (p + 1).toNat), pIn := p + 1,
          tBnd := bndTape, pBnd := p + 1 } : TapeState kTM))
    ({ ts with tIn := fun _ => none, pIn := 0, tBnd := fun _ => none, pBnd := 0 })
    enc.length st0 (hk_eq _)
    (fun k hk b => by
      have hb : bndTape ((k : ℤ) + 1) = none := by
        simp only [bndTape, ite_eq_right_iff, reduceCtorEq, imp_false]
        omega
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanInL out))),
          wIn := some none, dIn := -1, dBnd := -1 }
        (hk_or _)
        (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanInL]
          simp only [mkWork_tBnd, hb, reduceCtorEq, ↓reduceIte])]
      have hkp : ((k : ℤ) - 1 + 1) = (k : ℤ) := by omega
      have hk_nat : ((k : ℤ) + 1).toNat = k + 1 := by omega
      have hwt : Function.update (wordTape (enc.take (k + 1))) ((k : ℤ) + 1) none =
          wordTape (enc.take k) := by
        rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega]
        exact wordTape_take_erase enc hk
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hk_nat, hwt, hkp, Int.toNat_natCast, add_neg_cancel_right]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ _ { next := nextQ, wBnd := some none }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanInL]
          simp only [mkWork_tBnd, neg_add_cancel, bndTape, ↓reduceIte]
          by_cases hk0 : 0 < kTM <;> simp [nextQ, hk0])]
      have hbnd' : Function.update bndTape 0 none = fun _ => none := by
        funext z
        by_cases hz : z = 0 <;> simp [bndTape, hz]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, neg_add_cancel,
        Int.toNat_zero, List.take_zero, hbnd', wordTape_nil, Nat.add_assoc])
  have hstart : ({ ts with
      tIn := wordTape (enc.take (((enc.length : ℤ) - 1 + 1).toNat)),
      pIn := ((enc.length : ℤ) - 1) + 1, tBnd := bndTape, pBnd := ((enc.length : ℤ) - 1) + 1 } :
      TapeState kTM) = ts := by
    cases ts
    dsimp only at htIn hpIn htBnd hpBnd
    simp [htIn, hpIn, htBnd, hpBnd]
  rw [hstart] at hL
  exact hL

private theorem dcl_cleanIn_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (enc : List Bool) (call : DCLCall d) (out : Bool)
    {p0 : ℕ} (hp0 : p0 ≤ enc.length + 1) (ts : TapeState kTM)
    (htIn : ts.tIn = wordTape enc) (hpIn : ts.pIn = (p0 : ℤ))
    (htBnd : ts.tBnd = simTapeBnd enc.length) (hpBnd : ts.pBnd = (p0 : ℤ)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ := if hk : 0 < kTM then .inr (.inr (.inr (call, .cleanW1 out ⟨0, hk⟩)))
      else ac0ReturnCont out call.cont
    ∃ S ≤ 2 * enc.length + 3,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .cleanInR out)))) st0)
        (({ ts with tIn := fun _ => none, pIn := 0, tBnd := fun _ => none, pBnd := 0 } :
          TapeState kTM).toCfg nextQ (st0 + S)) := by
  intro M nextQ
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hR := dcl_cleanInR_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
    enc call out hp0 ts hpIn htBnd hpBnd
  have hL := dcl_cleanInL_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + (enc.length + 1 - p0 + 1)) enc call out
    ({ ts with pIn := (enc.length : ℤ), tBnd := bndTape, pBnd := (enc.length : ℤ) })
    htIn rfl rfl rfl
  refine ⟨(enc.length + 1 - p0 + 1) + (enc.length + 1), by omega, ?_⟩
  simpa only [Nat.add_assoc] using hR.trans hL (hk_eq _)

private def WorkCleanFrom {kTM : ℕ} (ts : TapeState kTM) (B : ℕ) (j : ℕ) : Prop :=
  ∀ i : Fin kTM,
    if i.val < j then
      ts.tWork i = (fun _ => none) ∧ ts.pWork i = 0 ∧
        ts.tVis i = (fun _ => none) ∧ ts.pVis i = 0
    else ∃ L R : ℤ, -(B : ℤ) ≤ L ∧ R ≤ B ∧
      ClosedVisTape L R (ts.tWork i) (ts.tVis i) (ts.pWork i) (ts.pVis i)

private theorem update_add_sign {kTM : ℕ} (p : Fin kTM → ℤ) (i : Fin kTM) (x : ℤ) (d : SignType) :
    (fun j => Function.update p i x j + (Function.update (fun _ => (0 : SignType)) i d j : ℤ)) =
      Function.update p i (x + (d : ℤ)) := by
  funext j
  by_cases hj : j = i <;> simp [hj]

private theorem update_write_opt {kTM : ℕ} (t : Fin kTM → ℤ → Option Bool) (i : Fin kTM)
    (f : ℤ → Option Bool) (p : Fin kTM → ℤ) (x : ℤ) (v : Option Bool) :
    (fun j => match Function.update (fun _ => (none : Option (Option Bool))) i (some v) j with
      | none => Function.update t i f j
      | some s => Function.update (Function.update t i f j) (Function.update p i x j) s) =
      Function.update t i (Function.update f x v) := by
  funext j
  by_cases hj : j = i <;> simp [hj]

private theorem tapeState_eq_of_clean {kTM : ℕ} (a b : TapeState kTM)
    (h1 : a.idxT = b.idxT) (h2 : a.idxP = b.idxP) (h3 : a.tN = b.tN) (h4 : a.pN = b.pN)
    (h5 : a.tW = b.tW) (h6 : a.pW = b.pW) (h7 : a.tU = b.tU) (h8 : a.pU = b.pU)
    (h9 : a.tG = b.tG) (h10 : a.pG = b.pG) (h11 : a.tJ = b.tJ) (h12 : a.pJ = b.pJ)
    (h13 : a.tU' = b.tU') (h14 : a.pU' = b.pU') (h15 : a.tSc = b.tSc) (h16 : a.pSc = b.pSc)
    (h17 : a.tIn = b.tIn) (h18 : a.pIn = b.pIn) (h19 : a.tBnd = b.tBnd) (h20 : a.pBnd = b.pBnd)
    (h21 : a.tWork = b.tWork) (h22 : a.pWork = b.pWork)
    (h23 : a.tVis = b.tVis) (h24 : a.pVis = b.pVis) :
    a = b := by
  cases a
  cases b
  dsimp only at *
  subst_vars
  rfl

private theorem dcl_cleanW1_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (L R p : ℤ) (_hL0 : L ≤ 0) (_h0R : 0 ≤ R) (hp1 : L ≤ p) (hp2 : p ≤ R) (ts : TapeState kTM)
    (hpW : ts.pWork i = p) (htV : ts.tVis i = visInterval L R) (hpV : ts.pVis i = p) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let S := (R - p).toNat + 2
    DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .cleanW1 out i)))) st0)
      (({ ts with pWork := Function.update ts.pWork i R, pVis := Function.update ts.pVis i R } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .cleanW2 out i)))) (st0 + S)) := by
  intro M S
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hk_or : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, ph)))) = .universal := fun ph => by
    cases h : call.isUniv <;>
      simp only [hk_eq ph, h, Bool.false_eq_true, ↓reduceIte, or_true, true_or]
  have hrun := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .cleanW1 out i))))
    (.inr (.inr (.inr (call, .cleanW2 out i))))
    (fun z =>
      ({ ts with
          pWork := Function.update ts.pWork i (p + z),
          pVis := Function.update ts.pVis i (p + z) } : TapeState kTM))
    (fun _ => .inr (.inr (.inr (call, .cleanW1 out i))))
    ({ ts with pWork := Function.update ts.pWork i R, pVis := Function.update ts.pVis i R })
    ((R - p).toNat + 1) st0 rfl (fun _ _ => hk_eq _)
    (fun k hk b => by
      have hne : visInterval L R (p + k) ≠ none := by
        simp only [visInterval, show L ≤ p + k ∧ p + k ≤ R by omega, and_self, ↓reduceIte,
          ne_eq, reduceCtorEq, not_false_eq_true]
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW1 out i))),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW1]
          simp only [mkWork_tVis, htV, Function.update_self]
          cases hv : visInterval L R (p + k) with
          | none => exact absurd hv hne
          | some _ => rfl)]
      simp only [TapeState.applyAct, updTape, update_add_sign, SignType.coe_one, SignType.coe_zero,
        add_zero, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      have hnone : visInterval L R (p + (((R - p).toNat + 1 : ℕ) : ℤ)) = none := by
        simp only [visInterval, ite_eq_right_iff, reduceCtorEq, imp_false]
        omega
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW2 out i))),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
        (hk_or _) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW1]
          simp only [mkWork_tVis, htV, Function.update_self, hnone])]
      simp only [TapeState.applyAct, updTape, update_add_sign, SignType.coe_neg_one,
        SignType.coe_zero, add_zero, show p + (((R - p).toNat + 1 : ℕ) : ℤ) + -1 = R by omega,
        Nat.add_assoc])
  have h0 : ({ ts with
      pWork := Function.update ts.pWork i (p + (0 : ℕ)),
      pVis := Function.update ts.pVis i (p + (0 : ℕ)) } : TapeState kTM) = ts := by
    congr 1
    · funext j
      by_cases hj : j = i <;> simp [hj, hpW]
    · funext j
      by_cases hj : j = i <;> simp [hj, hpV]
  rw [h0] at hrun
  exact hrun

private theorem mkTv_erase (L : ℤ) (k : ℕ) :
    Function.update (visInterval L ((k + 1 : ℕ) : ℤ)) ((k : ℤ) + 1) none =
      visInterval L (k : ℤ) := by
  funext z
  by_cases hz : z = (k : ℤ) + 1
  · simp only [hz, Function.update_self, visInterval]
    symm
    rw [ite_eq_right_iff]
    intro h
    omega
  · simp only [Function.update_of_ne hz, visInterval, Nat.cast_add, Nat.cast_one]
    by_cases h1 : L ≤ z ∧ z ≤ (k : ℤ)
    · have h2 : L ≤ z ∧ z ≤ (k : ℤ) + 1 := ⟨h1.1, by omega⟩
      simp only [h1, h2, and_self, ↓reduceIte]
    · have h2 : ¬ (L ≤ z ∧ z ≤ (k : ℤ) + 1) := by omega
      simp only [h1, h2, ↓reduceIte]

private theorem dcl_cleanW2_step {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (w : List Bool) (call : DCLCall d) (out : Bool) (i : Fin kTM) (L : ℤ) (hL : L ≤ 0)
    (ts : TapeState kTM) (st0 k : ℕ) (b : Bool) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let mkTw (m : ℕ) : ℤ → Option Bool := fun z => if (m : ℤ) < z then none else ts.tWork i z
    let mkTv (m : ℕ) : ℤ → Option Bool := visInterval L (m : ℤ)
    M.next w b
        (({ ts with
            tWork := Function.update ts.tWork i (mkTw (k + 1)),
            pWork := Function.update ts.pWork i ((k : ℤ) + 1),
            tVis := Function.update ts.tVis i (mkTv (k + 1)),
            pVis := Function.update ts.pVis i ((k : ℤ) + 1) } : TapeState kTM).toCfg
          (.inr (.inr (.inr (call, .cleanW2 out i)))) st0) =
      ({ ts with
          tWork := Function.update ts.tWork i (mkTw k),
          pWork := Function.update ts.pWork i (k : ℤ),
          tVis := Function.update ts.tVis i (mkTv k),
          pVis := Function.update ts.pVis i (k : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (call, .cleanW2 out i)))) (st0 + 1) := by
  intro M mkTw mkTv
  have hk_or : M.kind (.inr (.inr (.inr (call, .cleanW2 out i)))) = .existential ∨
      M.kind (.inr (.inr (.inr (call, .cleanW2 out i)))) = .universal := by
    cases h : call.isUniv
    · simp only [M, ac0Machine, ac0Kind, h, Bool.false_eq_true, ↓reduceIte, true_or]
    · simp only [M, ac0Machine, ac0Kind, h, ↓reduceIte, or_true]
  have hv : mkTv (k + 1) ((k : ℤ) + 1) = some true := by
    have hne : (k : ℤ) + 1 ≠ 0 := by omega
    have hin : L ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ ((k + 1 : ℕ) : ℤ) := by omega
    simp only [mkTv, visInterval, hin, and_self, ↓reduceIte, hne]
  rw [next_toCfg_of_action M w b _ _ _
    { next := .inr (.inr (.inr (call, .cleanW2 out i))),
      wWork := Function.update (fun _ => none) i (some none),
      wVis := Function.update (fun _ => none) i (some none),
      dWork := Function.update (fun _ => 0) i (-1),
      dVis := Function.update (fun _ => 0) i (-1) }
    hk_or (by
      rw [ac0Machine_tr_dcl, dclFieldAct_cleanW2]
      simp only [mkWork_tVis, Function.update_self, hv])]
  simp only [TapeState.applyAct, updTape, update_write_opt, update_add_sign, SignType.coe_neg_one,
    SignType.coe_zero, add_zero]
  have htw : Function.update (mkTw (k + 1)) ((k : ℤ) + 1) none = mkTw k := by
    funext z
    by_cases hz : z = (k : ℤ) + 1
    · simp only [hz, Function.update_self, mkTw]
      symm
      rw [ite_eq_left_iff]
      intro h
      omega
    · simp only [Function.update_of_ne hz, mkTw]
      by_cases h1 : (k : ℤ) < z
      · have h2 : (k : ℤ) + 1 < z := by omega
        simp only [h1, h2, Nat.cast_add, Nat.cast_one, ↓reduceIte]
      · have h2 : ¬ ((k : ℤ) + 1 < z) := by omega
        simp only [h1, h2, Nat.cast_add, Nat.cast_one, ↓reduceIte]
  rw [htw, show (k : ℤ) + 1 + -1 = (k : ℤ) by omega,
    show mkTv (k + 1) = visInterval L ((k + 1 : ℕ) : ℤ) from rfl, mkTv_erase L k]

private theorem cleanW2_update_zero (f : ℤ → Option Bool) :
    Function.update (fun z => if (0 : ℤ) < z then none else f z) 0 none =
      fun z => if 0 ≤ z then none else f z := by
  funext z
  by_cases hz : z = 0
  · simp only [hz, Function.update_self, le_refl, ↓reduceIte]
  · simp only [Function.update_of_ne hz]
    split_ifs <;> first | rfl | omega

private theorem cleanW2_start {kTM : ℕ} (ts : TapeState kTM) (i : Fin kTM) (L R : ℤ) (h0R : 0 ≤ R)
    (htW_none : ∀ z, ¬ (L ≤ z ∧ z ≤ R) → ts.tWork i z = none)
    (hpW : ts.pWork i = R) (htV : ts.tVis i = visInterval L R) (hpV : ts.pVis i = R) :
    ({ ts with
        tWork := Function.update ts.tWork i
          (fun z => if (((R.toNat : ℤ) - 1 + 1).toNat : ℤ) < z then none else ts.tWork i z),
        pWork := Function.update ts.pWork i ((R.toNat : ℤ) - 1 + 1),
        tVis := Function.update ts.tVis i (visInterval L (((R.toNat : ℤ) - 1 + 1).toNat : ℤ)),
        pVis := Function.update ts.pVis i ((R.toNat : ℤ) - 1 + 1) } : TapeState kTM) = ts := by
  rw [show ((R.toNat : ℤ) - 1 + 1) = R by omega]
  simp only [show (fun z => if (R.toNat : ℤ) < z then none else ts.tWork i z) = ts.tWork i from
    funext fun z => by
      by_cases hrz : R < z
      · simp only [Int.toNat_of_nonneg h0R, hrz, ↓reduceIte]
        exact (htW_none z (by omega)).symm
      · simp only [Int.toNat_of_nonneg h0R, hrz, ↓reduceIte]]
  simp only [show visInterval L (R.toNat : ℤ) = ts.tVis i by rw [htV, Int.toNat_of_nonneg h0R]]
  have htw1 : Function.update ts.tWork i (ts.tWork i) = ts.tWork := Function.update_eq_self i _
  have htv1 : Function.update ts.tVis i (ts.tVis i) = ts.tVis := Function.update_eq_self i _
  have hp1 : Function.update ts.pWork i R = ts.pWork := by
    rw [← hpW]
    exact Function.update_eq_self i _
  have hp2 : Function.update ts.pVis i R = ts.pVis := by
    rw [← hpV]
    exact Function.update_eq_self i _
  rw [htw1, htv1, hp1, hp2]

private theorem dcl_cleanW2_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (L R : ℤ) (hL0 : L ≤ 0) (h0R : 0 ≤ R) (ts : TapeState kTM)
    (htW_none : ∀ z, ¬ (L ≤ z ∧ z ≤ R) → ts.tWork i z = none)
    (hpW : ts.pWork i = R) (htV : ts.tVis i = visInterval L R) (hpV : ts.pVis i = R) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let tW' : ℤ → Option Bool := fun z => if 0 ≤ z then none else ts.tWork i z
    let S := R.toNat + 1
    DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .cleanW2 out i)))) st0)
      (({ ts with
            tWork := Function.update ts.tWork i tW', pWork := Function.update ts.pWork i (-1),
            tVis := Function.update ts.tVis i (visInterval L 0),
            pVis := Function.update ts.pVis i (-1) } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .cleanW3 out i)))) (st0 + S)) := by
  intro M tW' S
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let mkTw (k : ℕ) : ℤ → Option Bool := fun z => if (k : ℤ) < z then none else ts.tWork i z
  let mkTv (k : ℕ) : ℤ → Option Bool := visInterval L (k : ℤ)
  have hrun := DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .cleanW2 out i))))
    (.inr (.inr (.inr (call, .cleanW3 out i))))
    (fun p =>
      ({ ts with
          tWork := Function.update ts.tWork i (mkTw (p + 1).toNat),
          pWork := Function.update ts.pWork i (p + 1),
          tVis := Function.update ts.tVis i (mkTv (p + 1).toNat),
          pVis := Function.update ts.pVis i (p + 1) } : TapeState kTM))
    ({ ts with
        tWork := Function.update ts.tWork i tW', pWork := Function.update ts.pWork i (-1),
        tVis := Function.update ts.tVis i (visInterval L 0),
        pVis := Function.update ts.pVis i (-1) })
    R.toNat st0 (hk_eq _)
    (fun k hk b => by
      have hk1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
      have hs := dcl_cleanW2_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos w call out i L hL0 ts
        (st0 + (R.toNat - (k + 1))) k b
      simp only [hk1, show (k : ℤ) - 1 + 1 = k by omega, Int.toNat_natCast]
      dsimp only [M]
      rw [hs]
      congr 1
      omega)
    (fun b => by
      have hv : mkTv 0 0 = some false := by
        simp only [mkTv, visInterval, hL0, Nat.cast_zero, le_refl, and_self, ↓reduceIte]
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW3 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW2]
          simp only [mkWork_tVis, Function.update_self, neg_add_cancel, Int.toNat_zero, hv])]
      simp only [TapeState.applyAct, updTape, update_write_opt, update_add_sign,
        SignType.coe_neg_one, SignType.coe_zero, add_zero, zero_add, neg_add_cancel,
        Int.toNat_zero, show mkTv 0 = visInterval L 0 from rfl,
        show Function.update (mkTw 0) 0 none = tW' from cleanW2_update_zero (ts.tWork i),
        Nat.add_assoc])
  rwa [cleanW2_start ts i L R h0R htW_none hpW htV hpV] at hrun

private theorem cleanW3_update_step (f : ℤ → Option Bool) (L k : ℤ) :
    Function.update (fun z => if L + k < z then none else f z) (L + k) none =
      fun z => if L + (k - 1) < z then none else f z := by
  funext z
  by_cases hz : z = L + k
  · simp only [hz, Function.update_self]
    symm
    rw [ite_eq_left_iff]
    intro h
    omega
  · simp only [Function.update_of_ne hz]
    split_ifs <;> first | rfl | omega

private theorem cleanW3_start {kTM : ℕ} (ts : TapeState kTM) (i : Fin kTM) (L : ℤ) (hL0 : L ≤ 0)
    (htW_none : ∀ z, ¬ (L ≤ z ∧ z ≤ -1) → ts.tWork i z = none)
    (hpW : ts.pWork i = -1) (hpV : ts.pVis i = -1) :
    ({ ts with
        tWork := Function.update ts.tWork i
          (fun z => if L + (((-L).toNat : ℤ) - 1) < z then none else ts.tWork i z),
        pWork := Function.update ts.pWork i (L + (((-L).toNat : ℤ) - 1)),
        pVis := Function.update ts.pVis i (L + (((-L).toNat : ℤ) - 1)) } : TapeState kTM) = ts := by
  have hL1 : L + (((-L).toNat : ℤ) - 1) = -1 := by omega
  have htw_eq : (fun z => if L + (((-L).toNat : ℤ) - 1) < z then none else ts.tWork i z) =
      ts.tWork i := by
    funext z
    rw [hL1]
    by_cases h1 : -1 < z
    · simp only [h1, ↓reduceIte]
      exact (htW_none z (by omega)).symm
    · simp only [h1, ↓reduceIte]
  rw [htw_eq, hL1]
  have htw1 : Function.update ts.tWork i (ts.tWork i) = ts.tWork := Function.update_eq_self i _
  have hp1 : Function.update ts.pWork i (-1) = ts.pWork := by
    rw [← hpW]
    exact Function.update_eq_self i _
  have hp2 : Function.update ts.pVis i (-1) = ts.pVis := by
    rw [← hpV]
    exact Function.update_eq_self i _
  rw [htw1, hp1, hp2]

private theorem dcl_cleanW3_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (L : ℤ) (hL0 : L ≤ 0) (ts : TapeState kTM)
    (htW_none : ∀ z, ¬ (L ≤ z ∧ z ≤ -1) → ts.tWork i z = none)
    (hpW : ts.pWork i = -1) (htV : ts.tVis i = visInterval L 0) (hpV : ts.pVis i = -1) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let S := (-L).toNat + 1
    DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .cleanW3 out i)))) st0)
      (({ ts with
            tWork := Function.update ts.tWork i (fun _ => none),
            pWork := Function.update ts.pWork i L, pVis := Function.update ts.pVis i L } :
        TapeState kTM).toCfg (.inr (.inr (.inr (call, .cleanW4 out i)))) (st0 + S)) := by
  intro M S
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let mkTw (p : ℤ) : ℤ → Option Bool := fun z => if L + p < z then none else ts.tWork i z
  have hrun := DetRun.rew_down call.isUniv M w (.inr (.inr (.inr (call, .cleanW3 out i))))
    (.inr (.inr (.inr (call, .cleanW4 out i))))
    (fun p =>
      ({ ts with
          tWork := Function.update ts.tWork i (mkTw p),
          pWork := Function.update ts.pWork i (L + p),
          pVis := Function.update ts.pVis i (L + p) } : TapeState kTM))
    ({ ts with
        tWork := Function.update ts.tWork i (fun _ => none),
        pWork := Function.update ts.pWork i L, pVis := Function.update ts.pVis i L })
    (-L).toNat st0 (hk_eq _)
    (fun k hk b => by
      have hv : visInterval L 0 (L + (k : ℤ)) = some true := by
        have hne : L + (k : ℤ) ≠ 0 := by omega
        have hin : L ≤ L + (k : ℤ) ∧ L + (k : ℤ) ≤ 0 := by omega
        simp only [visInterval, hin, and_self, ↓reduceIte, hne]
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW3 out i))),
          wWork := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i (-1),
          dVis := Function.update (fun _ => 0) i (-1) }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW3]
          simp only [mkWork_tVis, Function.update_self, htV, hv])]
      simp only [mkTw, TapeState.applyAct, updTape, update_write_opt, update_add_sign,
        SignType.coe_neg_one, SignType.coe_zero, add_zero, cleanW3_update_step (ts.tWork i) L k,
        show L + (k : ℤ) + -1 = L + ((k : ℤ) - 1) by omega]
      congr 1
      omega)
    (fun b => by
      have hv : visInterval L 0 (L + (-1 : ℤ)) = none := by
        simp only [visInterval, ite_eq_right_iff, reduceCtorEq, imp_false]
        omega
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW4 out i))),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW3]
          simp only [mkWork_tVis, Function.update_self, htV, hv])]
      simp only [TapeState.applyAct, updTape, update_add_sign, SignType.coe_one, SignType.coe_zero,
        add_zero, show L + (-1 : ℤ) + 1 = L by omega, Nat.add_assoc]
      rw [show mkTw (-1) = fun _ => none from funext fun z => by
        by_cases hz : L + (-1 : ℤ) < z
        · simp only [mkTw, hz, ↓reduceIte]
        · simp only [mkTw, hz, ↓reduceIte]
          exact htW_none z (by omega)])
  rwa [cleanW3_start ts i L hL0 htW_none hpW hpV] at hrun

private theorem cleanW4_update_step (L k : ℤ) :
    Function.update (fun z => if z < L + k then none else visInterval L 0 z) (L + k) none =
      fun z => if z < L + (k + 1) then none else visInterval L 0 z := by
  funext z
  by_cases hz : z = L + k
  · simp only [hz, Function.update_self]
    symm
    rw [ite_eq_left_iff]
    intro h
    omega
  · simp only [Function.update_of_ne hz]
    split_ifs <;> first | rfl | omega

private theorem cleanW4_update_zero (L : ℤ) :
    Function.update (fun z => if z < (0 : ℤ) then none else visInterval L 0 z) 0 none =
      fun _ => none := by
  funext z
  by_cases hz : z = 0
  · subst hz
    rw [Function.update_self]
  · rw [Function.update_of_ne hz]
    split_ifs with h1
    · rfl
    · simp only [visInterval]
      split_ifs with h2
      · omega
      · rfl

private theorem cleanW4_start {kTM : ℕ} (ts : TapeState kTM) (i : Fin kTM) (L : ℤ)
    (hpW : ts.pWork i = L) (htV : ts.tVis i = visInterval L 0) (hpV : ts.pVis i = L) :
    ({ ts with
        pWork := Function.update ts.pWork i (L + (0 : ℕ)),
        tVis := Function.update ts.tVis i
          (fun z => if z < L + (0 : ℕ) then none else visInterval L 0 z),
        pVis := Function.update ts.pVis i (L + (0 : ℕ)) } : TapeState kTM) = ts := by
  have htv0 : (fun z => if z < L then none else visInterval L 0 z) = ts.tVis i := by
    rw [htV]
    funext z
    by_cases hz : z < L
    · simp only [hz, ↓reduceIte, visInterval]
      split_ifs with h1
      · omega
      · rfl
    · simp only [hz, ↓reduceIte]
  simp only [Nat.cast_zero, add_zero, htv0]
  have htv1 : Function.update ts.tVis i (ts.tVis i) = ts.tVis := Function.update_eq_self i _
  have hp1 : Function.update ts.pWork i L = ts.pWork := by
    rw [← hpW]
    exact Function.update_eq_self i _
  have hp2 : Function.update ts.pVis i L = ts.pVis := by
    rw [← hpV]
    exact Function.update_eq_self i _
  rw [htv1, hp1, hp2]

private theorem dcl_cleanW4_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (i : Fin kTM)
    (L : ℤ) (hL0 : L ≤ 0) (ts : TapeState kTM)
    (hpW : ts.pWork i = L) (htV : ts.tVis i = visInterval L 0) (hpV : ts.pVis i = L) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ := if hi : i.val + 1 < kTM then
      .inr (.inr (.inr (call, .cleanW1 out ⟨i.val + 1, hi⟩)))
      else ac0ReturnCont out call.cont
    let S := (-L).toNat + 1
    DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .cleanW4 out i)))) st0)
      (({ ts with
            pWork := Function.update ts.pWork i 0,
            tVis := Function.update ts.tVis i (fun _ => none),
            pVis := Function.update ts.pVis i 0 } :
        TapeState kTM).toCfg nextQ (st0 + S)) := by
  intro M nextQ S
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  let mkTv (z0 : ℤ) : ℤ → Option Bool := fun z => if z < z0 then none else visInterval L 0 z
  have hrun := DetRun.fwd_up call.isUniv M w (.inr (.inr (.inr (call, .cleanW4 out i)))) nextQ
    (fun z =>
      ({ ts with
          pWork := Function.update ts.pWork i (L + z),
          tVis := Function.update ts.tVis i (mkTv (L + z)),
          pVis := Function.update ts.pVis i (L + z) } : TapeState kTM))
    (fun _ => .inr (.inr (.inr (call, .cleanW4 out i))))
    ({ ts with
        pWork := Function.update ts.pWork i 0,
        tVis := Function.update ts.tVis i (fun _ => none), pVis := Function.update ts.pVis i 0 })
    (-L).toNat st0 rfl (fun _ _ => hk_eq _)
    (fun k hk b => by
      have hv : mkTv (L + k) (L + k) = some true := by
        have hne : L + (k : ℤ) ≠ 0 := by omega
        have hin : L ≤ L + (k : ℤ) ∧ L + (k : ℤ) ≤ 0 := by omega
        simp only [mkTv, lt_self_iff_false, ↓reduceIte, visInterval, hin, and_self, hne]
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inr (call, .cleanW4 out i))),
          wVis := Function.update (fun _ => none) i (some none),
          dWork := Function.update (fun _ => 0) i 1, dVis := Function.update (fun _ => 0) i 1 }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW4]
          simp only [mkWork_tVis, Function.update_self, hv])]
      simp only [mkTv, TapeState.applyAct, updTape, update_write_opt, update_add_sign,
        SignType.coe_one, SignType.coe_zero, add_zero, Nat.cast_add, Nat.cast_one, add_assoc,
        cleanW4_update_step L k])
    (fun b => by
      have hLn : L + ((-L).toNat : ℤ) = 0 := by omega
      have hv : mkTv (L + ((-L).toNat : ℤ)) (L + ((-L).toNat : ℤ)) = some false := by
        simp only [hLn, mkTv, lt_self_iff_false, ↓reduceIte, visInterval, hL0, le_refl, and_self]
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inr (call, .cleanW4 out i))))
        (st0 + (-L).toNat)
        { next := nextQ, wVis := Function.update (fun _ => none) i (some none) }
        (alt_or_of_eq (hk_eq _)) (by
          rw [ac0Machine_tr_dcl, dclFieldAct_cleanW4]
          simp only [mkWork_tVis, Function.update_self, hv]
          by_cases hni : i.val + 1 < kTM <;> simp [nextQ, hni])]
      simp only [TapeState.applyAct, updTape, update_write_opt, SignType.coe_zero, add_zero, hLn,
        Nat.add_assoc, show Function.update (mkTv 0) 0 none = fun _ => none from
          cleanW4_update_zero L])
  rwa [cleanW4_start ts i L hpW htV hpV] at hrun

private theorem cleanW_tape_workCleanFrom {kTM : ℕ} {ts : TapeState kTM} {B : ℕ} {i : Fin kTM}
    (hcw : WorkCleanFrom ts B i.val) :
    WorkCleanFrom ({ ts with
        tWork := Function.update ts.tWork i (fun _ => none), pWork := Function.update ts.pWork i 0,
        tVis := Function.update ts.tVis i (fun _ => none), pVis := Function.update ts.pVis i 0 } :
      TapeState kTM) B (i.val + 1) := by
  intro j
  by_cases hj_lt : j.val < i.val
  · have hj := hcw j
    have hne : j ≠ i := fun h => by
      subst h
      omega
    simpa only [show j.val < i.val + 1 by omega, hj_lt, ↓reduceIte,
      Function.update_of_ne hne] using hj
  · by_cases hji : j = i
    · subst hji
      simp only [Nat.lt_succ_self, ↓reduceIte]
      exact ⟨Function.update_self j _ _, Function.update_self j _ _,
        Function.update_self j _ _, Function.update_self j _ _⟩
    · have hj := hcw j
      have hgt : ¬ (j.val < i.val + 1) := fun h => hji (Fin.ext (by omega))
      simpa only [hgt, hj_lt, ↓reduceIte, Function.update_of_ne hji] using hj

private theorem dcl_cleanW_tape_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (B : ℕ) (i : Fin kTM)
    (ts : TapeState kTM) (hcw : WorkCleanFrom ts B i.val) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ := if hi : i.val + 1 < kTM then
      .inr (.inr (.inr (call, .cleanW1 out ⟨i.val + 1, hi⟩)))
      else ac0ReturnCont out call.cont
    ∃ S ≤ 5 * B + 5, ∃ ts' : TapeState kTM,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .cleanW1 out i)))) st0)
        (ts'.toCfg nextQ (st0 + S)) ∧
      WorkCleanFrom ts' B (i.val + 1) ∧
      ts'.tIn = ts.tIn ∧ ts'.pIn = ts.pIn ∧ ts'.tBnd = ts.tBnd ∧ ts'.pBnd = ts.pBnd ∧
      ts'.tW = ts.tW ∧ ts'.pW = ts.pW ∧ ts'.tSc = ts.tSc ∧ ts'.pSc = ts.pSc ∧
      ts'.tN = ts.tN ∧ ts'.pN = ts.pN ∧ ts'.tU = ts.tU ∧ ts'.pU = ts.pU ∧
      ts'.tG = ts.tG ∧ ts'.pG = ts.pG ∧ ts'.tJ = ts.tJ ∧ ts'.pJ = ts.pJ ∧
      ts'.tU' = ts.tU' ∧ ts'.pU' = ts.pU' ∧ ts'.idxT = ts.idxT ∧ ts'.idxP = ts.idxP := by
  intro M nextQ
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  have hci := hcw i
  simp only [lt_self_iff_false, ↓reduceIte] at hci
  obtain ⟨L, R, hLB, hRB, hL0, h0R, hpV, hLp, hpR, htV, htW_none⟩ := hci
  let ts1 : TapeState kTM :=
    { ts with pWork := Function.update ts.pWork i R, pVis := Function.update ts.pVis i R }
  let ts2 : TapeState kTM :=
    { ts1 with
      tWork := Function.update ts1.tWork i (fun z => if 0 ≤ z then none else ts1.tWork i z),
      pWork := Function.update ts1.pWork i (-1),
      tVis := Function.update ts1.tVis i (visInterval L 0),
      pVis := Function.update ts1.pVis i (-1) }
  let ts3 : TapeState kTM :=
    { ts2 with
      tWork := Function.update ts2.tWork i (fun _ => none),
      pWork := Function.update ts2.pWork i L,
      pVis := Function.update ts2.pVis i L }
  let ts4 : TapeState kTM :=
    { ts with
      tWork := Function.update ts.tWork i (fun _ => none), pWork := Function.update ts.pWork i 0,
      tVis := Function.update ts.tVis i (fun _ => none), pVis := Function.update ts.pVis i 0 }
  have h1 := dcl_cleanW1_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0) call out i L R
    (ts.pWork i) hL0 h0R hLp hpR ts rfl htV hpV
  have h2 := dcl_cleanW2_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + ((R - ts.pWork i).toNat + 2)) call out i L R hL0 h0R ts1 htW_none
    (by simp only [ts1, Function.update_self]) htV
    (by simp only [ts1, Function.update_self])
  have h3 := dcl_cleanW3_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + ((R - ts.pWork i).toNat + 2) + (R.toNat + 1)) call out i L hL0 ts2
    (fun z hz => by
      dsimp only [ts2, ts1]
      rw [Function.update_self]
      split_ifs with h0
      · rfl
      · exact htW_none z (fun ⟨h1z, _⟩ => hz ⟨h1z, by omega⟩))
    (by simp only [ts2, Function.update_self])
    (by simp only [ts2, Function.update_self])
    (by simp only [ts2, Function.update_self])
  have h4 := dcl_cleanW4_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + ((R - ts.pWork i).toNat + 2) + (R.toNat + 1) + ((-L).toNat + 1)) call out i L
    hL0 ts3
    (by simp only [ts3, Function.update_self])
    (by simp only [ts3, ts2, Function.update_self])
    (by simp only [ts3, Function.update_self])
  have hchain := (((h1.trans h2 (hk_eq _)).trans h3 (hk_eq _)).trans h4 (hk_eq _))
  exact ⟨((R - ts.pWork i).toNat + 2) + (R.toNat + 1) + ((-L).toNat + 1) + ((-L).toNat + 1),
    by omega, ts4,
    by simpa only [ts1, ts2, ts3, ts4, Function.update_idem, Nat.add_assoc] using hchain,
    cleanW_tape_workCleanFrom hcw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dcl_cleanW_loop {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 : ℕ} (call : DCLCall d) (out : Bool) (B : ℕ) :
    ∀ (rem : ℕ) (i : Fin kTM) (_ : i.val + 1 + rem = kTM) (ts : TapeState kTM),
    WorkCleanFrom ts B i.val →
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    ∃ S ≤ (rem + 1) * (5 * B + 5), ∃ ts' : TapeState kTM,
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .cleanW1 out i)))) st0)
        (ts'.toCfg (ac0ReturnCont out call.cont) (st0 + S)) ∧
      (∀ j : Fin kTM, ts'.tWork j = (fun _ => none) ∧ ts'.pWork j = 0 ∧
        ts'.tVis j = (fun _ => none) ∧ ts'.pVis j = 0) ∧
      ts'.tIn = ts.tIn ∧ ts'.pIn = ts.pIn ∧ ts'.tBnd = ts.tBnd ∧ ts'.pBnd = ts.pBnd ∧
      ts'.tW = ts.tW ∧ ts'.pW = ts.pW ∧ ts'.tSc = ts.tSc ∧ ts'.pSc = ts.pSc ∧
      ts'.tN = ts.tN ∧ ts'.pN = ts.pN ∧ ts'.tU = ts.tU ∧ ts'.pU = ts.pU ∧
      ts'.tG = ts.tG ∧ ts'.pG = ts.pG ∧ ts'.tJ = ts.tJ ∧ ts'.pJ = ts.pJ ∧
      ts'.tU' = ts.tU' ∧ ts'.pU' = ts.pU' ∧ ts'.idxT = ts.idxT ∧ ts'.idxP = ts.idxP := by
  intro rem
  induction rem generalizing st0 with
  | zero =>
    intro i hi ts hcw
    obtain ⟨S, hS, ts', hrun, hcw', hrest⟩ :=
      dcl_cleanW_tape_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (st0 := st0) call out B i ts hcw
    have hni : ¬ (i.val + 1 < kTM) := by omega
    simp only [hni, ↓reduceDIte] at hrun
    refine ⟨S, by omega, ts', hrun, fun j => ?_, hrest⟩
    have hj := hcw' j
    simpa only [show j.val < i.val + 1 by omega, ↓reduceIte] using hj
  | succ rem ih =>
    intro i hi ts hcw
    have hk_eq : ∀ ph,
        (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).kind (.inr (.inr (.inr (call, ph)))) =
        if call.isUniv then .universal else .existential := fun _ => rfl
    obtain ⟨S1, hS1, ts1, hrun1, hcw1, hrest1⟩ :=
      dcl_cleanW_tape_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (st0 := st0) call out B i ts hcw
    have hhi : i.val + 1 < kTM := by omega
    simp only [hhi, ↓reduceDIte] at hrun1
    obtain ⟨S2, hS2, ts2, hrun2, hclean2, hrest2⟩ :=
      ih ⟨i.val + 1, hhi⟩ (by dsimp only; omega) ts1 hcw1
    refine ⟨S1 + S2, by nlinarith, ts2,
      by simpa only [Nat.add_assoc] using hrun1.trans hrun2 (hk_eq _), hclean2, by grind only⟩

private theorem dcl_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 n u g j u' : ℕ} (hW : 2 ≤ W)
    (hn : n < 2 ^ W) (hu : u < 2 ^ W) (hg : g < 2 ^ W) (hj : j < 2 ^ W) (hu' : u' < 2 ^ W)
    (call : DCLCall d)
    {out : Bool} {T Ssp : ℕ}
    (htm : tm.ComputesInTimeAndSpace
      (encTC0DCLQuery ⟨call.tag.val, n, call.a0.eval n u g j u',
        call.a1.eval n u g j u', call.a2.eval n u g j u'⟩) [out] T Ssp)
    (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = fun _ => none) (hpIn : ts.pIn = 0)
    (htBnd : ts.tBnd = fun _ => none) (hpBnd : ts.pBnd = 0)
    (htWork : ∀ i, ts.tWork i = fun _ => none) (hpWork : ∀ i, ts.pWork i = 0)
    (htVis : ∀ i, ts.tVis i = fun _ => none) (hpVis : ∀ i, ts.pVis i = 0)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (ha0 : match call.a0.constFin with
      | some _ => True | none => ts.HasSrc call.a0 W (call.a0.eval n u g j u'))
    (ha1 : match call.a1.constFin with
      | some _ => True | none => ts.HasSrc call.a1 W (call.a1.eval n u g j u'))
    (ha2 : match call.a2.constFin with
      | some _ => True | none => ts.HasSrc call.a2 W (call.a2.eval n u g j u')) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let enc := encTC0DCLQuery ⟨call.tag.val, n, call.a0.eval n u g j u',
      call.a1.eval n u g j u', call.a2.eval n u g j u'⟩
    ∃ S ≤ 32 * W + 41 + (T + 2) + (2 * enc.length + 3) + kTM * (5 * (T + 1) + 5),
      DetRun call.isUniv M w S
        (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)
        (ts.toCfg (ac0ReturnCont out call.cont) (st0 + S)) := by
  intro M enc
  have hk_eq : ∀ ph, M.kind (.inr (.inr (.inr (call, ph)))) =
      if call.isUniv then .universal else .existential := fun _ => rfl
  obtain ⟨S_in, hS_in, dr_in⟩ := dcl_buildInput_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    (w := w) (st0 := st0) hW hn hu hg hj hu' call ts htW hpW htSc hpSc htIn hpIn htBnd hpBnd
    htN hpN ha0 ha1 ha2
  obtain ⟨τ, hτ, p0, hp0, ts_sim, dr_sim, hIn1, hpIn1, hBnd1, hpBnd1, hvis1, hrest1⟩ :=
    dcl_sim_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + S_in) call htm
      ({ ts with tIn := wordTape enc, pIn := 1, tBnd := simTapeBnd enc.length, pBnd := 1 } :
        TapeState kTM)
      rfl rfl rfl rfl htWork hpWork htVis hpVis
  obtain ⟨S_cl, hS_cl, dr_cl⟩ := dcl_cleanIn_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    (w := w) (st0 := st0 + S_in + (τ + 2)) enc call out hp0 ts_sim hIn1 hpIn1 hBnd1 hpBnd1
  let ts_in :=
    ({ ts_sim with tIn := fun _ => none, pIn := 0, tBnd := fun _ => none, pBnd := 0 } :
      TapeState kTM)
  by_cases hk0 : 0 < kTM
  · simp only [hk0, ↓reduceDIte] at dr_cl
    obtain ⟨S_w, hS_w, ts_end, dr_w, hclean_w, hrest_w⟩ :=
      dcl_cleanW_loop tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
        (st0 := st0 + S_in + (τ + 2) + S_cl) call out (τ + 1) (kTM - 1) ⟨0, hk0⟩
        (by dsimp only; omega) ts_in (fun i => by
        simp only [Nat.not_lt_zero, ↓reduceIte]
        exact hvis1 i)
    have hts_eq : ts_end = ts := tapeState_eq_of_clean ts_end ts (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind)
      (funext fun i => (hclean_w i).1.trans (htWork i).symm)
      (funext fun i => (hclean_w i).2.1.trans (hpWork i).symm)
      (funext fun i => (hclean_w i).2.2.1.trans (htVis i).symm)
      (funext fun i => (hclean_w i).2.2.2.trans (hpVis i).symm)
    have hS_w_bnd : S_w ≤ kTM * (5 * (T + 1) + 5) := by
      have : (kTM - 1 + 1) * (5 * (τ + 1) + 5) ≤ kTM * (5 * (T + 1) + 5) := by
        rw [Nat.sub_add_cancel hk0]
        exact Nat.mul_le_mul_left kTM (by omega)
      omega
    refine ⟨S_in + (τ + 2) + S_cl + S_w, by omega, ?_⟩
    have hchain := ((dr_in.trans dr_sim (hk_eq _)).trans dr_cl (hk_eq _)).trans dr_w (hk_eq _)
    rw [hts_eq] at hchain
    simpa only [Nat.add_assoc] using hchain
  · simp only [hk0, ↓reduceDIte] at dr_cl
    have hts_eq : ts_in = ts := tapeState_eq_of_clean ts_in ts (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind)
      (funext fun i => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hk0)
      (funext fun i => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hk0)
      (funext fun i => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hk0)
      (funext fun i => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hk0)
    change DetRun call.isUniv M w S_cl _ (ts_in.toCfg _ _) at dr_cl
    rw [hts_eq] at dr_cl
    refine ⟨S_in + (τ + 2) + S_cl, by omega, ?_⟩
    simpa only [Nat.add_assoc] using (dr_in.trans dr_sim (hk_eq _)).trans dr_cl (hk_eq _)

/-! ### Phase 5: Alternating circuit evaluation and `DLOGTIMEUniformAC0 = Complexity.LH encBits` -/

private theorem program_wireDepths_lines_wires {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (k : Fin g) (j : Fin (σ.Arity (p.lines k).op)) :
    p.wireDepths ((p.lines k).wires j) + 1 ≤ p.depths k := by
  induction p with
  | empty => exact Fin.elim0 k
  | @gate g p line ih =>
    refine Fin.lastCases (fun j => ?_) (fun k j => ?_) k j
    · have hline := Program.lines_gate_last p line
      revert j
      generalize (Program.gate p line).lines (Fin.last g) = l' at hline ⊢
      revert hline
      rintro rfl
      simp only [Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
        Program.wireDepths_gate_castSucc, Program.depths_gate_last]
      intro j
      have hpos := line.depth_pos p.wireDepths
      have hle := (line.depth_le_add_one_iff p.wireDepths (d := line.depth p.wireDepths - 1)).mp
        (by omega) j
      omega
    · have hline := Program.lines_gate_castSucc p line k
      revert j
      generalize (Program.gate p line).lines k.castSucc = l' at hline ⊢
      revert hline
      rintro rfl
      simp only [Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
        Program.wireDepths_gate_castSucc, Program.depths_gate_castSucc]
      exact ih k

private theorem program_arity_le_of_fanInAtMost {σ : Signature} {n g r : ℕ} {p : Program σ n g}
    (hp : p.FanInAtMost r) (k : Fin g) : σ.Arity (p.lines k).op ≤ r := by
  induction p with
  | empty => exact Fin.elim0 k
  | @gate g p line ih =>
    rcases hp with ⟨hp', hline⟩
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa only [Program.lines_gate_last, Line.mapWires_op] using hline
    · simpa only [Program.lines_gate_castSucc, Line.mapWires_op] using ih hp' k

private theorem DetRun.finish_halt {k : ℕ} {State : Type} {isUniv : Bool}
    {M : RandomAccessAltMachine k State} {w : List Bool} {S T : ℕ}
    {c₁ c₂ : RandomAccessAltCfg k State} {P : Prop}
    (hdr : DetRun isUniv M w S c₁ c₂) (hST : S ≤ T)
    (hhalt : M.IsHalted c₂.state) (hk : M.kind c₂.state = .accept ↔ P) :
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins c₁).state ∧ M.altCount w coins c₁ ≤ 0) ∧
    (M.AcceptsWithin w T c₁ ↔ P) := by
  refine ⟨stepCoins_altCount_extend M w hST fun coins hlen => ?_, ?_⟩
  · obtain ⟨hs, ha⟩ := hdr.1 coins hlen
    rw [hs]
    cases isUniv <;> rcases hhalt with h | h <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte] at ha ⊢ <;>
      exact ⟨by first | exact Or.inl h | exact Or.inr h, ha⟩
  · rw [show T = S + (T - S) by omega, hdr.2]
    rcases hhalt with h | h
    · exact ⟨fun _ => hk.mp h, fun _ => acceptsWithin_of_accept M w _ h⟩
    · refine ⟨fun ha => absurd ha (not_acceptsWithin_of_reject M w _ h), fun hp => ?_⟩
      have ha := hk.mpr hp
      rw [h] at ha
      cases ha

private theorem DetRun.seq_spec {k : ℕ} {State : Type} {isUniv : Bool}
    {M : RandomAccessAltMachine k State} {w : List Bool} {S rem T alt : ℕ}
    {c₁ c₂ : RandomAccessAltCfg k State} {P : Prop}
    (hdr : DetRun isUniv M w S c₁ c₂) (hrem : S + rem ≤ T)
    (hpost : (∀ coins : List Bool, coins.length = rem →
      M.IsHalted (M.stepCoins w coins c₂).state ∧ M.altCount w coins c₂ ≤ alt) ∧
      (M.AcceptsWithin w rem c₂ ↔ P)) :
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins c₁).state ∧
      M.altCount w coins c₁ ≤
        (if M.kind c₂.state = (if isUniv then .existential else .universal) then 1 else 0) + alt) ∧
    (M.AcceptsWithin w T c₁ ↔ P) := by
  refine ⟨fun coins hlen => ?_, ?_⟩
  · have hsp : coins = coins.take S ++ coins.drop S := (List.take_append_drop S coins).symm
    have hb₁ : (coins.take S).length = S := by
      rw [List.length_take]
      omega
    have hb₂ : (coins.drop S).length = T - S := by
      rw [List.length_drop]
      omega
    obtain ⟨hs₁, ha₁⟩ := hdr.1 (coins.take S) hb₁
    obtain ⟨hs₂, ha₂⟩ :=
      stepCoins_altCount_extend M w (by omega : rem ≤ T - S) hpost.1 (coins.drop S) hb₂
    rw [hsp, stepCoins_append, hs₁, altCount_append, hs₁]
    exact ⟨hs₂, Nat.add_le_add ha₁ ha₂⟩
  · rw [show T = S + (T - S) by omega, hdr.2]
    exact ⟨fun h => hpost.2.mp
        (acceptsWithin_of_halted_stepCoins M w (fun bs hbs => (hpost.1 bs hbs).1) h),
      fun h => acceptsWithin_mono M w (by omega) (hpost.2.mpr h)⟩

private theorem GuessRun.seq_spec {k : ℕ} {State : Type} {isUniv : Bool}
    {M : RandomAccessAltMachine k State} {w : List Bool} {W S rem T alt : ℕ}
    {c₁ : RandomAccessAltCfg k State} {cEnd : ℕ → RandomAccessAltCfg k State} {P : ℕ → Prop}
    (hg1 : ∀ coins, coins.length = S →
      ∃ v < 2 ^ W, M.stepCoins w coins c₁ = cEnd v ∧ M.altCount w coins c₁ = 0)
    (hg2 : ∀ r, M.AcceptsWithin w (S + r) c₁ ↔
      if isUniv then ∀ v < 2 ^ W, M.AcceptsWithin w r (cEnd v)
      else ∃ v < 2 ^ W, M.AcceptsWithin w r (cEnd v))
    (hrem : S + rem ≤ T)
    (hpost : ∀ v < 2 ^ W,
      (∀ coins : List Bool, coins.length = rem →
        M.IsHalted (M.stepCoins w coins (cEnd v)).state ∧ M.altCount w coins (cEnd v) ≤ alt) ∧
      (M.AcceptsWithin w rem (cEnd v) ↔ P v)) :
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins c₁).state ∧ M.altCount w coins c₁ ≤ alt) ∧
    (M.AcceptsWithin w T c₁ ↔
      if isUniv then ∀ v < 2 ^ W, P v else ∃ v < 2 ^ W, P v) := by
  refine ⟨fun coins hlen => ?_, ?_⟩
  · have hsp : coins = coins.take S ++ coins.drop S := (List.take_append_drop S coins).symm
    have hb₁ : (coins.take S).length = S := by
      rw [List.length_take]
      omega
    have hb₂ : (coins.drop S).length = T - S := by
      rw [List.length_drop]
      omega
    obtain ⟨v, hv, hs₁, ha₁⟩ := hg1 (coins.take S) hb₁
    obtain ⟨hs₂, ha₂⟩ :=
      stepCoins_altCount_extend M w (by omega : rem ≤ T - S) (hpost v hv).1 (coins.drop S) hb₂
    rw [hsp, stepCoins_append, hs₁, altCount_append, hs₁, ha₁, zero_add]
    exact ⟨hs₂, ha₂⟩
  · rw [show T = S + (T - S) by omega, hg2]
    have hiff : ∀ v < 2 ^ W, M.AcceptsWithin w (T - S) (cEnd v) ↔ P v := fun v hv =>
      ⟨fun h => (hpost v hv).2.mp
        (acceptsWithin_of_halted_stepCoins M w (fun bs hbs => ((hpost v hv).1 bs hbs).1) h),
        fun h => acceptsWithin_mono M w (by omega) ((hpost v hv).2.mpr h)⟩
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact exists_congr fun v => and_congr_right (hiff v)
    · exact forall_congr' fun v => imp_congr_right (hiff v)

private theorem dcl_run_bnd {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 n u g j u' : ℕ} (hW : 2 ≤ W)
    (hn : n < 2 ^ W) (hu : u < 2 ^ W) (hg : g < 2 ^ W) (hj : j < 2 ^ W) (hu' : u' < 2 ^ W)
    (call : DCLCall d) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htSc : ts.tSc = fun _ => none) (hpSc : ts.pSc = 0)
    (htIn : ts.tIn = fun _ => none) (hpIn : ts.pIn = 0)
    (htBnd : ts.tBnd = fun _ => none) (hpBnd : ts.pBnd = 0)
    (htWork : ∀ i, ts.tWork i = fun _ => none) (hpWork : ∀ i, ts.pWork i = 0)
    (htVis : ∀ i, ts.tVis i = fun _ => none) (hpVis : ∀ i, ts.pVis i = 0)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (ha0 : match call.a0.constFin with
      | some _ => True | none => ts.HasSrc call.a0 W (call.a0.eval n u g j u'))
    (ha1 : match call.a1.constFin with
      | some _ => True | none => ts.HasSrc call.a1 W (call.a1.eval n u g j u'))
    (ha2 : match call.a2.constFin with
      | some _ => True | none => ts.HasSrc call.a2 W (call.a2.eval n u g j u')) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let q : TC0DCLQuery := ⟨call.tag.val, n, call.a0.eval n u g j u',
      call.a1.eval n u g j u', call.a2.eval n u g j u'⟩
    ∃ S ≤ Ddcl, DetRun call.isUniv M w S
      (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)
      (ts.toCfg (ac0ReturnCont (MultiTapeTM.indicator
        (ac0DirectConnectionLanguage C) q) call.cont) (st0 + S)) := by
  intro M Ddcl q
  obtain ⟨S, hS, hdr⟩ := dcl_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (st0 := st0) hW hn hu hg hj hu'
    call (htm q) ts htW hpW htSc hpSc htIn hpIn htBnd hpBnd htWork hpWork htVis hpVis htN hpN
    ha0 ha1 ha2
  have hval : ∀ s : ArgSrc, s.eval n u g j u' < 2 ^ W := fun s => by
    cases s <;> simp only [ArgSrc.eval] <;>
      first | exact hn | exact hu | exact hg | exact hj | exact hu' |
        exact Nat.two_pow_pos W |
        exact lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW) |
        exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW)
  have hlen := (length_encTC0DCLQuery_bounds (q := q) call.tag.isLt hn
    (hval call.a0) (hval call.a1) (hval call.a2)).2
  have h1 : c₁ * (encTC0DCLQuery q).length ≤ c₁ * (7 * W + 8) := Nat.mul_le_mul_left c₁ hlen
  have h2 : kTM * (5 * (c₁ * (encTC0DCLQuery q).length + c₂ + 1) + 5) ≤
      kTM * (35 * c₁ * W + (40 * c₁ + 5 * c₂ + 10)) := by
    refine Nat.mul_le_mul_left kTM ?_
    calc 5 * (c₁ * (encTC0DCLQuery q).length + c₂ + 1) + 5
        ≤ 5 * (c₁ * (7 * W + 8) + c₂ + 1) + 5 := by omega
      _ = 35 * c₁ * W + (40 * c₁ + 5 * c₂ + 10) := by ring
  refine ⟨S, ?_, hdr⟩
  calc S ≤ 32 * W + 41 + (c₁ * (encTC0DCLQuery q).length + c₂ + 2) +
      (2 * (encTC0DCLQuery q).length + 3) +
      kTM * (5 * (c₁ * (encTC0DCLQuery q).length + c₂ + 1) + 5) := hS
    _ ≤ 32 * W + 41 + (c₁ * (7 * W + 8) + c₂ + 2) + (2 * (7 * W + 8) + 3) +
      kTM * (35 * c₁ * W + (40 * c₁ + 5 * c₂ + 10)) := by omega
    _ = Ddcl := by
      dsimp only [Ddcl]
      ring

private theorem indicator_edge_eq_true {C : ∀ n, Circuit Unbounded.signature n 1}
    {n : ℕ} (g : Fin (C n).size) (j u' : ℕ) :
    MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨2, n, g.val, j, u'⟩ = true ↔
      ∃ hj : j < ((C n).program.lines g).op.arity,
        (((C n).program.lines g).wires ⟨j, hj⟩).toNat = u' := by
  rw [MultiTapeTM.indicator]
  split_ifs with h
  · exact ⟨fun _ => h.2, fun _ => rfl⟩
  · exact ⟨fun _ => by contradiction, fun he => False.elim (h ⟨g.isLt, he⟩)⟩

private theorem indicator_kind_eq_true {C : ∀ n, Circuit Unbounded.signature n 1}
    {n : ℕ} (g : Fin (C n).size) (k : ℕ)
    (hk : (AC0GateKind.ofOp ((C n).program.lines g).op).toNat = k) :
    MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨1, n, g.val, k, 0⟩ = true := by
  rw [MultiTapeTM.indicator]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨g.isLt, hk, rfl⟩)

private theorem indicator_kind_eq_false {C : ∀ n, Circuit Unbounded.signature n 1}
    {n : ℕ} (g : Fin (C n).size) (k : ℕ)
    (hk : (AC0GateKind.ofOp ((C n).program.lines g).op).toNat ≠ k) :
    MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨1, n, g.val, k, 0⟩ = false := by
  simp only [MultiTapeTM.indicator, ite_eq_right_iff, Bool.true_eq_false, imp_false]
  intro ⟨_, h, _⟩
  exact hk h

private theorem eval_edge_argJ {kTM : ℕ} {W n u g j0 u' : ℕ} (argJ : ArgSrc) (ts : TapeState kTM)
    (tJ : ℤ → Option Bool) (htJ_eq : ts.tJ = tJ) (hpJ : ts.pJ = 0)
    (ha1 : match argJ.constFin with
      | some c => j0 = c.val | none => argJ = .tapeJ ∧ tJ = tapeBits W j0) :
    argJ.eval n u g j0 u' = j0 ∧
    (match argJ.constFin with
      | some _ => True | none => ts.HasSrc argJ W (argJ.eval n u g j0 u')) := by
  cases hcf : argJ.constFin with
  | some c =>
    rw [hcf] at ha1
    refine ⟨?_, trivial⟩
    cases argJ <;> simp only [ArgSrc.constFin, Option.some.injEq, reduceCtorEq] at hcf
    · exact (congrArg Fin.val hcf).trans ha1.symm
    · exact (congrArg Fin.val hcf).trans ha1.symm
    · exact (congrArg Fin.val hcf).trans ha1.symm
  | none =>
    rw [hcf] at ha1
    rcases ha1 with ⟨rfl, rfl⟩
    exact ⟨rfl, htJ_eq, hpJ⟩

private theorem eval_edge_none {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 S T : ℕ} (r' : Fin d) (neg' isUniv : Bool)
    (argJ : ArgSrc) (ts : TapeState kTM)
    (hdr : DetRun isUniv (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w S
      (ts.toCfg (.inr (.inr (.inr
        (⟨isUniv, 2, .tapeG, argJ, .tapeU', .afterEdge isUniv r' neg'⟩, .initBnd)))) st0)
      (ts.toCfg (ac0ReturnCont false (.afterEdge isUniv r' neg')) (st0 + S)))
    (hST : S ≤ T) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let call : DCLCall d := ⟨isUniv, 2, .tapeG, argJ, .tapeU', .afterEdge isUniv r' neg'⟩
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤
        (if isUniv then 1 else 0) + 2 * r'.val) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      isUniv = true) := by
  intro M call
  have hf := DetRun.finish_halt (T := T) (P := isUniv = true) hdr hST
    (by
      cases isUniv
      · exact Or.inr (by dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]; rfl)
      · exact Or.inl (by dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]; rfl))
    (by
      cases isUniv
      · dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]
        exact ⟨(fun h => by cases h), fun h => by cases h⟩
      · dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]
        exact ⟨fun _ => rfl, fun _ => rfl⟩)
  exact ⟨fun coins hc => ⟨(hf.1 coins hc).1, le_trans (hf.1 coins hc).2 (Nat.zero_le _)⟩, hf.2⟩

private theorem eval_edge_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 u j0 u' Tchild : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hu : u < 2 ^ W) (hj0 : j0 < 2 ^ W) (hu' : u' < 2 ^ W)
    (r' : Fin d) (neg' isUniv : Bool) (argJ : ArgSrc) (g : Fin (C w.length).size)
    (hgW : g.val < 2 ^ W) (tJ : ℤ → Option Bool) (htJ : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → tJ z = none)
    (ha1 : match argJ.constFin with
      | some c => j0 = c.val | none => argJ = .tapeJ ∧ tJ = tapeBits W j0)
    (ih : ∀ (hj : j0 < ((C w.length).program.lines g).op.arity)
      (_hu_eq : (((C w.length).program.lines g).wires ⟨j0, hj⟩).toNat = u') (st1 : ℕ),
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W u' }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
          (((C w.length).program.lines g).wires ⟨j0, hj⟩) = !neg')) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let call : DCLCall d := ⟨isUniv, 2, .tapeG, argJ, .tapeU', .afterEdge isUniv r' neg'⟩
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W u,
        tG := tapeBits W g.val, tJ := tJ, tU' := tapeBits W u' }
    let T := Ddcl + (6 * W + 6) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤
        (if isUniv then 1 else 0) + 2 * r'.val) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      match (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨2, w.length, g.val, j0, u'⟩) with
      | true => ∃ hj : j0 < ((C w.length).program.lines g).op.arity,
          (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
            (((C w.length).program.lines g).wires ⟨j0, hj⟩) = !neg'
      | false => isUniv = true) := by
  intro M Ddcl call ts T
  have hargJ := eval_edge_argJ (W := W) (n := w.length) (u := u) (g := g.val) (j0 := j0) (u' := u')
    argJ ts tJ rfl rfl ha1
  obtain ⟨S, hS, hdr⟩ := dcl_run_bnd tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (st0 := st0) hW hn hu hgW hj0 hu' call ts rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl ⟨rfl, rfl⟩
    (by dsimp only [call]; exact hargJ.2) ⟨rfl, rfl⟩
  dsimp only [call] at hdr
  rw [hargJ.1] at hdr
  simp only [ArgSrc.eval, Fin.val_two] at hdr
  cases hout : MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨2, w.length, g.val, j0, u'⟩
  · rw [hout] at hdr
    exact eval_edge_none tm b0 b10 b11 Kw Cw d Kwpos Cwpos r' neg' isUniv argJ ts hdr (by omega)
  · rw [hout] at hdr
    obtain ⟨hj, hw⟩ := (indicator_edge_eq_true g j0 u').mp hout
    have h1 := eval_eraseG_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
      (st0 := st0 + S) r' neg' ts rfl rfl (fun _ hz => tapeBits_none hz) rfl
    have h2 := eval_eraseJ_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
      (st0 := st0 + S + (W + 1 + (W + 1))) r' neg'
      ({ tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W u,
         tJ := tJ, tU' := tapeBits W u' } : TapeState kTM) rfl rfl htJ rfl
    have h3 := eval_moveU'ToU_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      (w := w) (W := W) (st0 := st0 + S + (W + 1 + (W + 1)) + (W + 1 + (W + 1)))
      r'.castSucc neg'
      ({ tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W u,
         tU' := tapeBits W u' } : TapeState kTM) rfl rfl (fun _ hz => tapeBits_none hz) rfl rfl rfl
    have hclean : DetExRun M w (6 * W + 6)
        (ts.toCfg (.inr (.inr (.inl (.eraseGJ1Fwd r' neg')))) (st0 + S))
        (({ tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W u' } :
          TapeState kTM).toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg'))))
          (st0 + S + (6 * W + 6))) := by
      have hc := (h1.trans h2 rfl).trans h3 rfl
      have h6 : W + (1 + (W + (1 + (W + (1 + (W + (1 + (W + (1 + (W + 1)))))))))) =
          6 * W + 6 := by omega
      simpa only [h6, Nat.add_assoc] using hc
    have hseq1 := DetRun.seq_spec hclean (by omega : 6 * W + 6 + Tchild ≤ T - S)
      (ih hj hw (st0 + S + (6 * W + 6)))
    have hseq0 := DetRun.seq_spec hdr (by omega : S + (T - S) ≤ T) hseq1
    refine ⟨fun coins hc => ⟨(hseq0.1 coins hc).1, by
      have ha := (hseq0.1 coins hc).2
      dsimp only [M, ts, ac0Machine, TapeState.toCfg] at ha ⊢
      dsimp only [ac0Kind, ac0ReturnCont] at ha
      cases isUniv <;>
        simp only [Bool.false_eq_true, reduceCtorEq, ↓reduceIte, zero_add] at ha ⊢ <;> omega⟩, ?_⟩
    rw [hseq0.2]
    exact ⟨fun h => ⟨hj, h⟩, fun ⟨_, h'⟩ => h'⟩

private theorem eval_not_guess {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st1 Tchild Trem : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (r' : Fin d) (neg : Bool) (g : Fin (C w.length).size)
    (hop : ((C w.length).program.lines g).op = .not)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st2 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st2)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st2) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st2) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : (C w.length).program.wireDepths
      (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩) ≤ r'.val)
    (hrem : (2 * W + 2) + ((46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)) + (6 * W + 6) + Tchild) ≤ Trem) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    (∀ coins : List Bool, coins.length = Trem →
      M.IsHalted (M.stepCoins w coins
        (ts.toCfg (.inr (.inr (.inl (.guessNotFwd r' neg)))) st1)).state ∧
      M.altCount w coins
        (ts.toCfg (.inr (.inr (.inl (.guessNotFwd r' neg)))) st1) ≤ 2 * r'.val) ∧
    (M.AcceptsWithin w Trem (ts.toCfg (.inr (.inr (.inl (.guessNotFwd r' neg)))) st1) ↔
      ∃ u' < 2 ^ W,
        (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩).toNat = u' ∧
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
          (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩) = neg) := by
  intro M ts
  have hguess := eval_guessNot_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st1) r' neg ts rfl rfl rfl rfl
  have hgs := GuessRun.seq_spec (isUniv := false)
    (P := fun u' =>
      (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩).toNat = u' ∧
      (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩) = neg)
    hguess.1 hguess.2 hrem fun u' hu' => by
    have hedge := eval_edge_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
      (w := w) (W := W) (st0 := st1 + (2 * W + 2)) (u := w.length + g.val) (j0 := 0)
      (u' := u') (Tchild := Tchild) hW hn (by omega) (Nat.two_pow_pos W) hu' r' (!neg) false
      .const0 g (by omega) (fun _ => none) (fun _ _ => rfl) rfl fun hj hw st2 =>
        by simpa only [hw] using ih (((C w.length).program.lines g).wires ⟨0, hj⟩) (!neg) st2 hdep
    refine ⟨fun coins hc => ⟨(hedge.1 coins hc).1,
      by simpa only [Bool.false_eq_true, ↓reduceIte, zero_add] using (hedge.1 coins hc).2⟩, ?_⟩
    rw [hedge.2]
    cases he : MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨2, w.length, g.val, 0, u'⟩
    · have hne : u' ≠ (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩).toNat :=
          fun heq => by
        have ht := (indicator_edge_eq_true g 0 u').mpr ⟨by simp [hop], heq.symm⟩
        rw [he] at ht
        cases ht
      simp [hne.symm]
    · obtain ⟨hj, hw⟩ := (indicator_edge_eq_true g 0 u').mp he
      exact ⟨fun ⟨_, h'⟩ => ⟨hw, by simpa only [Bool.not_not] using h'⟩,
        fun ⟨_, h'⟩ => ⟨hj, by simpa only [Bool.not_not] using h'⟩⟩
  simpa only [Bool.false_eq_true, ↓reduceIte] using hgs

private theorem eval_not_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 Tchild : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (r' : Fin d) (neg : Bool) (g : Fin (C w.length).size)
    (hop : ((C w.length).program.lines g).op = .not)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : (C w.length).program.wireDepths
      (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩) ≤ r'.val) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let call : DCLCall d := ⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let T := 2 * Ddcl + (8 * W + 8) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤ 2 * (r'.val + 1)) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation
        (fun i => w[i.val]) (.gate g) = !neg) := by
  intro M Ddcl call ts T
  obtain ⟨S, hS, hdr⟩ := dcl_run_bnd tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (st0 := st0) hW hn (by omega) (by omega) (Nat.two_pow_pos W) (Nat.two_pow_pos W)
    call ts rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl rfl ⟨rfl, rfl⟩ trivial trivial
  have hk_true := indicator_kind_eq_true g 0
    (by simp [hop, AC0GateKind.ofOp, AC0GateKind.toNat] :
      (AC0GateKind.ofOp ((C w.length).program.lines g).op).toNat = 0)
  dsimp only [call] at hdr
  simp only [ArgSrc.eval, Fin.val_one] at hdr
  rw [hk_true] at hdr
  have hgs := eval_not_guess tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (W := W) (st1 := st0 + S) (Tchild := Tchild) (Trem := T - S)
    hW hn hsz r' neg g hop ih hdep (by dsimp only [T, Ddcl]; omega)
  have hseq := DetRun.seq_spec hdr (by dsimp only [T]; omega : S + (T - S) ≤ T) hgs
  refine ⟨fun coins hc => ⟨(hseq.1 coins hc).1, ?_⟩, ?_⟩
  · have ha := (hseq.1 coins hc).2
    dsimp only [M, ts, call, ac0Machine, TapeState.toCfg] at ha ⊢
    dsimp only [ac0Kind, ac0ReturnCont] at ha
    simp only [Bool.false_eq_true, reduceCtorEq, ↓reduceIte] at ha
    omega
  · rw [hseq.2]
    have htr : (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) (.gate g) =
        !((C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
          (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩)) := by
      change (C w.length).program.eval Unbounded.interpretation (fun i => w[i.val]) g = _
      rw [← Program.lines_eval]
      exact Unbounded.interpretation_of_op_eq_not hop _
    rw [htr]
    exact ⟨fun ⟨u', _, _, hu_tr⟩ => by simp [hu_tr],
      fun h => ⟨_, lt_trans (Wire.toNat_lt _) hsz, rfl, by
        cases htr' : (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
            (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩) <;> simp_all⟩⟩

private theorem eval_branch_post {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 Tchild : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (isUniv : Bool) (r' : Fin d) (neg : Bool) (g : Fin (C w.length).size)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r'.val)
    (j : ℕ) (hjW : j < 2 ^ W) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val, tJ := tapeBits W j }
    let P u' := match MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
        ⟨2, w.length, g.val, j, u'⟩ with
      | true => ∃ hj, (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
          (((C w.length).program.lines g).wires ⟨j, hj⟩) = !neg
      | false => isUniv = true
    (∀ coins : List Bool, coins.length = (2 * W + 2) + (Ddcl + (6 * W + 6) + Tchild) →
      M.IsHalted (M.stepCoins w coins
        (ts.toCfg (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))) (st0 + (2 * W + 2)))).state ∧
      M.altCount w coins
        (ts.toCfg (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))) (st0 + (2 * W + 2))) ≤
        (if isUniv then 1 else 0) + 2 * r'.val) ∧
    (M.AcceptsWithin w ((2 * W + 2) + (Ddcl + (6 * W + 6) + Tchild))
        (ts.toCfg (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))) (st0 + (2 * W + 2))) ↔
      if isUniv then ∀ u' < 2 ^ W, P u' else ∃ u' < 2 ^ W, P u') := by
  have huW : w.length + g.val < 2 ^ W := by omega
  have hgW : g.val < 2 ^ W := by omega
  have hgu := eval_guessU'_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st0 + (2 * W + 2)) isUniv r' neg
    ({ tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W (w.length + g.val),
       tG := tapeBits W g.val, tJ := tapeBits W j })
    rfl rfl rfl rfl
  exact GuessRun.seq_spec hgu.1 hgu.2 le_rfl fun u' hu'W =>
    eval_edge_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
      (w := w) (W := W) (st0 := st0 + (2 * W + 2) + (2 * W + 2)) (u := w.length + g.val)
      (j0 := j) (u' := u') (Tchild := Tchild) hW hn huW hjW hu'W r' neg isUniv .tapeJ g hgW
      (tapeBits W j) (fun _ hz => tapeBits_none hz) ⟨rfl, rfl⟩
      fun hjl hw st1 => by
        simpa only [hw] using
          ih (((C w.length).program.lines g).wires ⟨j, hjl⟩) neg st1 (hdep ⟨j, hjl⟩)

private theorem eval_branch_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 Tchild : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (g : Fin (C w.length).size) (harW : ((C w.length).program.lines g).op.arity < 2 ^ W)
    (isUniv : Bool) (r' : Fin d) (neg : Bool)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r'.val) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let T := Ddcl + (10 * W + 10) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins
        (ts.toCfg (.inr (.inr (.inl (.guessJFwd isUniv r' neg)))) st0)).state ∧
      M.altCount w coins
        (ts.toCfg (.inr (.inr (.inl (.guessJFwd isUniv r' neg)))) st0) ≤
        (if isUniv then 1 else 0) + 2 * r'.val) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inl (.guessJFwd isUniv r' neg)))) st0) ↔
      if isUniv then ∀ a, (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        (((C w.length).program.lines g).wires a) = !neg
      else ∃ a, (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        (((C w.length).program.lines g).wires a) = !neg) := by
  intro M Ddcl ts T
  have hgj := eval_guessJ_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    isUniv r' neg ts rfl rfl rfl rfl
  have hgs := GuessRun.seq_spec hgj.1 hgj.2
    (by omega : (2 * W + 2) + ((2 * W + 2) + (Ddcl + (6 * W + 6) + Tchild)) ≤ T)
    (fun j hjW => eval_branch_post tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
      (st0 := st0) hW hn hsz isUniv r' neg g ih hdep j hjW)
  refine ⟨hgs.1, ?_⟩
  rw [hgs.2]
  cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · constructor
    · rintro ⟨j, _, u', _, h⟩
      cases he : MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨2, w.length, g.val, j, u'⟩ <;> rw [he] at h
      · cases h
      · obtain ⟨hj, htr⟩ := h
        exact ⟨⟨j, hj⟩, htr⟩
    · rintro ⟨a, htr⟩
      refine ⟨a.val, lt_trans a.isLt harW, (((C w.length).program.lines g).wires a).toNat,
        lt_trans (Wire.toNat_lt _) hsz, ?_⟩
      rw [(indicator_edge_eq_true g a.val
        (((C w.length).program.lines g).wires a).toNat).mpr ⟨a.isLt, rfl⟩]
      exact ⟨a.isLt, by simpa only [Fin.eta] using htr⟩
  · constructor
    · intro h a
      have h' := h a.val (lt_trans a.isLt harW) (((C w.length).program.lines g).wires a).toNat
        (lt_trans (Wire.toNat_lt _) hsz)
      rw [(indicator_edge_eq_true g a.val
        (((C w.length).program.lines g).wires a).toNat).mpr ⟨a.isLt, rfl⟩] at h'
      obtain ⟨hj, htr⟩ := h'
      simpa only [Fin.eta] using htr
    · intro h j hjW u' hu'W
      cases he : MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨2, w.length, g.val, j, u'⟩
      · simp
      · obtain ⟨hj, _⟩ := (indicator_edge_eq_true g j u').mp he
        exact ⟨hj, h ⟨j, hj⟩⟩

private theorem eval_kind_dcl {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (g : Fin (C w.length).size) (k : Fin 3) (cont : DCLCont d) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let argK : ArgSrc := match k with | 0 => .const0 | 1 => .const1 | 2 => .const2
    ∃ S ≤ Ddcl, DetExRun M w S
      (ts.toCfg (.inr (.inr (.inr (⟨false, 1, .tapeG, argK, .const0, cont⟩, .initBnd)))) st)
      (ts.toCfg (ac0ReturnCont (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
        ⟨1, w.length, g.val, k.val, 0⟩) cont) (st + S)) := by
  intro M Ddcl ts argK
  have haux : ∀ (a : ArgSrc) (kv : ℕ), kv < 2 ^ W →
      a.eval w.length (w.length + g.val) g.val kv 0 = kv →
      (match a.constFin with | some _ => True | none => False) →
      ∃ S ≤ Ddcl, DetExRun M w S
        (ts.toCfg (.inr (.inr (.inr (⟨false, 1, .tapeG, a, .const0, cont⟩, .initBnd)))) st)
        (ts.toCfg (ac0ReturnCont (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨1, w.length, g.val, kv, 0⟩) cont) (st + S)) := by
    intro a kv hkv hev ha
    have ha' : match a.constFin with
        | some _ => True
        | none => ts.HasSrc a W (a.eval w.length (w.length + g.val) g.val kv 0) := by
      cases hc : a.constFin with
      | some _ => trivial
      | none => simp [hc] at ha
    have hrun := dcl_run_bnd tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
      (w := w) (st0 := st) (u := w.length + g.val)
      hW hn (by omega) (by omega) hkv (Nat.two_pow_pos W)
      ⟨false, 1, .tapeG, a, .const0, cont⟩
      ts rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) rfl rfl ⟨rfl, rfl⟩ ha' trivial
    rw [hev] at hrun
    simpa only [ArgSrc.eval, Fin.val_one] using hrun
  have h2lt : 2 < 2 ^ W :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW)
  fin_cases k
  · exact haux .const0 0 (Nat.two_pow_pos W) rfl trivial
  · exact haux .const1 1 (by omega) rfl trivial
  · exact haux .const2 2 h2lt rfl trivial

private theorem eval_and_neg_iff {n s m : ℕ} (l : Line Unbounded.signature n s)
    (hop : l.op = .and m) (v : Wire n s → Bool) (neg : Bool) :
    (if (!neg) = true then ∀ a, v (l.wires a) = !neg else ∃ a, v (l.wires a) = !neg) ↔
      Unbounded.interpretation l.op (fun a => v (l.wires a)) = !neg := by
  have hint := Unbounded.interpretation_of_op_eq_and hop v
  cases neg
  · simp only [Bool.not_false, ↓reduceIte, hint]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ⟨a, ha⟩ => ?_, fun hfalse => ?_⟩
    · cases htr : Unbounded.interpretation l.op (fun a => v (l.wires a))
      · rfl
      · have hall := hint.mp htr a
        rw [ha] at hall
        cases hall
    · by_contra hnone
      have hall : ∀ a, v (l.wires a) = true := fun a => by
        cases htr : v (l.wires a)
        · exact False.elim (hnone ⟨a, htr⟩)
        · rfl
      rw [hint.mpr hall] at hfalse
      cases hfalse

private theorem eval_or_neg_iff {n s m : ℕ} (l : Line Unbounded.signature n s)
    (hop : l.op = .or m) (v : Wire n s → Bool) (neg : Bool) :
    (if neg = true then ∀ a, v (l.wires a) = !neg else ∃ a, v (l.wires a) = !neg) ↔
      Unbounded.interpretation l.op (fun a => v (l.wires a)) = !neg := by
  have hint := Unbounded.interpretation_of_op_eq_or hop v
  cases neg
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, hint]
  · simp only [Bool.not_true, ↓reduceIte]
    refine ⟨fun hall => ?_, fun hfalse a => ?_⟩
    · cases htr : Unbounded.interpretation l.op (fun a => v (l.wires a))
      · rfl
      · obtain ⟨a, ha⟩ := hint.mp htr
        rw [hall a] at ha
        cases ha
    · cases htr : v (l.wires a)
      · rfl
      · have htrue : Unbounded.interpretation l.op (fun a => v (l.wires a)) = true :=
          hint.mpr ⟨a, htr⟩
        rw [hfalse] at htrue
        cases htrue

private theorem eval_and_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 S0 S1 Tchild m : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (g : Fin (C w.length).size) (harW : ((C w.length).program.lines g).op.arity < 2 ^ W)
    (r' : Fin d) (neg : Bool) (hop : ((C w.length).program.lines g).op = .and m)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r'.val)
    (hS0 : S0 ≤ (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)))
    (hS1 : S1 ≤ (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)))
    (hdr0 : DetExRun (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w S0
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (.inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))))
        st0)
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (ac0ReturnCont false (.afterKind r' neg 0)) (st0 + S0)))
    (hdr1 : DetExRun (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w S1
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (.inr (.inr (.inr (⟨false, 1, .tapeG, .const1, .const0, .afterKind r' neg 1⟩, .initBnd))))
        (st0 + S0))
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (ac0ReturnCont (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨1, w.length, g.val, 1, 0⟩) (.afterKind r' neg 1)) (st0 + S0 + S1))) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let call : DCLCall d := ⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let T := 4 * Ddcl + (10 * W + 10) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤ 2 * (r'.val + 1)) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation
        (fun i => w[i.val]) (.gate g) = !neg) := by
  intro M Ddcl call ts T
  rw [indicator_kind_eq_true g 1 (by simp [hop, AC0GateKind.ofOp, AC0GateKind.toNat])] at hdr1
  have hbr := eval_branch_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (W := W) (st0 := st0 + S0 + S1) (Tchild := Tchild)
    hW hn hsz g harW (!neg) r' neg ih hdep
  have hrem1 : S1 + (Ddcl + (10 * W + 10) + Tchild) ≤ T - S0 := by dsimp only [T]; omega
  have hrem0 : S0 + (T - S0) ≤ T := by dsimp only [T]; omega
  have hseq0 := DetRun.seq_spec hdr0 hrem0 (DetRun.seq_spec hdr1 hrem1 hbr)
  refine ⟨fun coins hc => ⟨(hseq0.1 coins hc).1, ?_⟩, ?_⟩
  · have ha := (hseq0.1 coins hc).2
    dsimp only [M, ts, call, ac0Machine, TapeState.toCfg] at ha ⊢
    dsimp only [ac0Kind, ac0ReturnCont] at ha
    cases neg <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, reduceCtorEq,
      ↓reduceIte] at ha <;> omega
  · rw [hseq0.2]
    change _ ↔ (C w.length).program.eval Unbounded.interpretation (fun i => w[i.val]) g = !neg
    rw [← Program.lines_eval]
    exact eval_and_neg_iff _ hop _ neg

private theorem eval_or_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 S0 S1 Tchild m : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (g : Fin (C w.length).size) (harW : ((C w.length).program.lines g).op.arity < 2 ^ W)
    (r' : Fin d) (neg : Bool) (hop : ((C w.length).program.lines g).op = .or m)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r'.val)
    (hS0 : S0 ≤ (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)))
    (hS1 : S1 ≤ (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)))
    (hdr0 : DetExRun (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w S0
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (.inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))))
        st0)
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (ac0ReturnCont false (.afterKind r' neg 0)) (st0 + S0)))
    (hdr1 : DetExRun (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w S1
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (.inr (.inr (.inr (⟨false, 1, .tapeG, .const1, .const0, .afterKind r' neg 1⟩, .initBnd))))
        (st0 + S0))
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (ac0ReturnCont (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨1, w.length, g.val, 1, 0⟩) (.afterKind r' neg 1)) (st0 + S0 + S1))) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let call : DCLCall d := ⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let T := 4 * Ddcl + (10 * W + 10) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤ 2 * (r'.val + 1)) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation
        (fun i => w[i.val]) (.gate g) = !neg) := by
  intro M Ddcl call ts T
  rw [indicator_kind_eq_false g 1 (by simp [hop, AC0GateKind.ofOp, AC0GateKind.toNat])] at hdr1
  obtain ⟨S2, hS2, hdr2⟩ := eval_kind_dcl tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (st := st0 + S0 + S1) hW hn hsz g 2 (.afterKind r' neg 2)
  simp only [Fin.val_two] at hdr2
  rw [indicator_kind_eq_true g 2 (by simp [hop, AC0GateKind.ofOp, AC0GateKind.toNat])] at hdr2
  have hbr := eval_branch_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (W := W) (st0 := st0 + S0 + S1 + S2) (Tchild := Tchild)
    hW hn hsz g harW neg r' neg ih hdep
  have hrem2 : S2 + (Ddcl + (10 * W + 10) + Tchild) ≤ T - S0 - S1 := by dsimp only [T]; omega
  have hrem1 : S1 + (T - S0 - S1) ≤ T - S0 := by dsimp only [T]; omega
  have hrem0 : S0 + (T - S0) ≤ T := by dsimp only [T]; omega
  have hseq0 := DetRun.seq_spec hdr0 hrem0 (DetRun.seq_spec hdr1 hrem1
    (DetRun.seq_spec hdr2 hrem2 hbr))
  refine ⟨fun coins hc => ⟨(hseq0.1 coins hc).1, ?_⟩, ?_⟩
  · have ha := (hseq0.1 coins hc).2
    dsimp only [M, ts, call, ac0Machine, TapeState.toCfg] at ha ⊢
    dsimp only [ac0Kind, ac0ReturnCont] at ha
    cases neg <;> simp only [Bool.false_eq_true, reduceCtorEq, ↓reduceIte] at ha <;> omega
  · rw [hseq0.2]
    change _ ↔ (C w.length).program.eval Unbounded.interpretation (fun i => w[i.val]) g = !neg
    rw [← Program.lines_eval]
    exact eval_or_neg_iff _ hop _ neg

private theorem eval_andOr_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 Tchild : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (g : Fin (C w.length).size) (harW : ((C w.length).program.lines g).op.arity < 2 ^ W)
    (r' : Fin d) (neg : Bool)
    (hnot : AC0GateKind.ofOp ((C w.length).program.lines g).op ≠ .not)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r'.val) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let call : DCLCall d := ⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let T := 4 * Ddcl + (10 * W + 10) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤ 2 * (r'.val + 1)) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation
        (fun i => w[i.val]) (.gate g) = !neg) := by
  intro M Ddcl call ts T
  obtain ⟨S0, hS0, hdr0⟩ := eval_kind_dcl tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (st := st0) hW hn hsz g 0 (.afterKind r' neg 0)
  have h0_f := indicator_kind_eq_false g 0 fun hk0 => hnot (by
    cases hkind : AC0GateKind.ofOp ((C w.length).program.lines g).op
    · rfl
    · simp [hkind, AC0GateKind.toNat] at hk0
    · simp [hkind, AC0GateKind.toNat] at hk0)
  simp only [Fin.val_zero] at hdr0
  rw [h0_f] at hdr0
  obtain ⟨S1, hS1, hdr1⟩ := eval_kind_dcl tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (st := st0 + S0) hW hn hsz g 1 (.afterKind r' neg 1)
  simp only [Fin.val_one] at hdr1
  have hdisj : (∃ m, ((C w.length).program.lines g).op = .and m) ∨
      (∃ m, ((C w.length).program.lines g).op = .or m) := by
    cases h' : ((C w.length).program.lines g).op with
    | not => exact absurd (by simp [h', AC0GateKind.ofOp]) hnot
    | and m => exact Or.inl ⟨m, rfl⟩
    | or m => exact Or.inr ⟨m, rfl⟩
  rcases hdisj with ⟨m, hop⟩ | ⟨m, hop⟩
  · exact eval_and_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm hW hn hsz g harW r' neg
      hop ih hdep hS0 hS1 hdr0 hdr1
  · exact eval_or_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm hW hn hsz g harW r' neg
      hop ih hdep hS0 hS1 hdr0 hdr1

private theorem eval_input_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1)
    {w : List Bool} {W st0 T : ℕ} (hW : 2 ≤ W) (hn : w.length < 2 ^ W)
    (hT : 3 * W + 5 ≤ T) (r : Fin (d + 1)) (i : Fin w.length) (neg : Bool) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (Wire.input i : Wire w.length (C w.length).size).toNat }
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted
        (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inl (.checkInput r neg)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inl (.checkInput r neg)))) st0) ≤ 0) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inl (.checkInput r neg)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation (fun j => w[j.val])
        (.input i) = !neg) := by
  intro M ts
  have hu : (Wire.input i : Wire w.length (C w.length).size).toNat < 2 ^ W := by
    simpa only [Wire.toNat_input] using lt_trans i.isLt hn
  have hcmp := eval_cmp_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
    (by omega : 0 < W) hu hn r neg ts rfl rfl rfl rfl rfl rfl
  simp only [Wire.toNat_input, i.isLt, ↓reduceIte] at hcmp
  have hread := eval_copyIdx_readIdx_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + (1 + W + 1 + W + 1)) (u := i.val) (lt_trans i.isLt hn) i.isLt r neg ts
    rfl rfl rfl rfl rfl rfl
  have hdr := hcmp.trans hread rfl
  cases hbe : (w[i.val] == !neg)
  · have hsub_if :
        (if (w[i.val] == !neg) = true then (EvalSt.acc : EvalSt d) else .rej) = .rej := by
      rw [hbe]
      rfl
    rw [hsub_if] at hdr
    refine DetRun.finish_halt hdr (by omega) (Or.inr rfl) ?_
    dsimp only [M, ac0Machine, ac0Kind, TapeState.toCfg]
    have hne : w[i.val] ≠ !neg := fun h => by simp [h] at hbe
    simp only [Program.trace_input]
    exact ⟨(fun h => by cases h), fun h => absurd h hne⟩
  · have hsub_if :
        (if (w[i.val] == !neg) = true then (EvalSt.acc : EvalSt d) else .rej) = .acc := by
      rw [hbe]
      rfl
    rw [hsub_if] at hdr
    refine DetRun.finish_halt hdr (by omega) (Or.inl rfl) ?_
    dsimp only [M, ac0Machine, ac0Kind, TapeState.toCfg]
    have heq : w[i.val] = !neg := beq_iff_eq.mp hbe
    simp only [Program.trace_input, heq]

private theorem le_Tlevel (W D r : ℕ) : 3 * W + 5 ≤ (r + 1) * (14 * W + 17 + 4 * D) := by
  nlinarith

private theorem eval_circuit_level_gate_step {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (s : ℕ → ℕ) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W : ℕ} (hW : 2 ≤ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (hFan : (C w.length).FanInAtMost (s w.length)) (hsW : s w.length < 2 ^ W)
    {r : ℕ} (hr : r + 1 ≤ d) (g : Fin (C w.length).size) (neg : Bool) (st0 : ℕ)
    (hdep : (C w.length).program.wireDepths (.gate g) ≤ r + 1)
    (ih : ∀ (wire' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths wire' ≤ r →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
        (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
      let Tchild := (r + 1) * (14 * W + 17 + 4 * Ddcl)
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W wire'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins (ts1.toCfg (.inr (.inr (.inl
          (.checkInput ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ neg')))) st1)).state ∧
        M.altCount w coins (ts1.toCfg (.inr (.inr (.inl
          (.checkInput ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ neg')))) st1) ≤ 2 * r) ∧
      (M.AcceptsWithin w Tchild (ts1.toCfg (.inr (.inr (.inl
          (.checkInput ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) wire' = !neg')) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let T := (r + 1 + 1) * (14 * W + 17 + 4 * Ddcl)
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (Wire.gate g : Wire w.length (C w.length).size).toNat }
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins
        (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r + 1, Nat.lt_succ_of_le hr⟩ neg))))
          st0)).state ∧
      M.altCount w coins
        (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r + 1, Nat.lt_succ_of_le hr⟩ neg))))
          st0) ≤ 2 * (r + 1)) ∧
    (M.AcceptsWithin w T
        (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r + 1, Nat.lt_succ_of_le hr⟩ neg)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        (.gate g) = !neg) := by
  intro M Ddcl T ts
  have hn : w.length < 2 ^ W := lt_of_le_of_lt (Nat.le_add_right _ _) hsz
  have hu : (Wire.gate g : Wire w.length (C w.length).size).toNat < 2 ^ W :=
    lt_trans (Wire.toNat_lt _) hsz
  have hcmp := eval_cmp_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
    (by omega : 0 < W) hu hn ⟨r + 1, Nat.lt_succ_of_le hr⟩ neg ts rfl rfl rfl rfl rfl rfl
  simp only [Wire.toNat_gate, show ¬ (w.length + g.val < w.length) by omega, ↓reduceIte,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte] at hcmp
  have hsub := eval_sub_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + (1 + W + 1 + W + 1)) hu (Nat.le_add_right w.length g.val) ⟨r, hr⟩ neg ts
    rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [Wire.toNat_gate, Nat.add_sub_cancel_left] at hsub
  have hdr := hcmp.trans hsub rfl
  have hdep_child : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r := fun j => by
    have hp := program_wireDepths_lines_wires (C w.length).program g j
    simp only [Program.wireDepths_gateWire] at hdep
    omega
  have hT_eq : T = (14 * W + 17 + 4 * Ddcl) + (r + 1) * (14 * W + 17 + 4 * Ddcl) := by
    dsimp only [T]
    ring
  have hop_cases : ((C w.length).program.lines g).op = .not ∨
      AC0GateKind.ofOp ((C w.length).program.lines g).op ≠ .not := by
    cases h' : ((C w.length).program.lines g).op <;> simp [AC0GateKind.ofOp]
  rcases hop_cases with hop | hnot_kind
  · have hrem_not : (1 + W + 1 + W + 1 + (W + 1 + W + 1)) +
        (2 * Ddcl + (8 * W + 8) + (r + 1) * (14 * W + 17 + 4 * Ddcl)) ≤ T := by
      rw [hT_eq]
      omega
    have hseq := DetRun.seq_spec hdr hrem_not
      (eval_not_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm (w := w) (W := W)
        (st0 := st0 + (1 + W + 1 + W + 1) + (W + 1 + W + 1))
        (Tchild := (r + 1) * (14 * W + 17 + 4 * Ddcl))
        hW hn hsz ⟨r, hr⟩ neg g hop ih (hdep_child ⟨0, by simp [hop]⟩))
    exact ⟨fun coins hc => ⟨(hseq.1 coins hc).1, by
      have ha := (hseq.1 coins hc).2
      dsimp only [ac0Machine, ac0Kind, TapeState.toCfg] at ha
      dsimp only [M] at ha ⊢
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at ha
      exact ha⟩, hseq.2⟩
  · have hrem_andOr : (1 + W + 1 + W + 1 + (W + 1 + W + 1)) +
        (4 * Ddcl + (10 * W + 10) + (r + 1) * (14 * W + 17 + 4 * Ddcl)) ≤ T := by
      rw [hT_eq]
      omega
    have hseq := DetRun.seq_spec hdr hrem_andOr
      (eval_andOr_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm (w := w) (W := W)
        (st0 := st0 + (1 + W + 1 + W + 1) + (W + 1 + W + 1))
        (Tchild := (r + 1) * (14 * W + 17 + 4 * Ddcl))
        hW hn hsz g (lt_of_le_of_lt (program_arity_le_of_fanInAtMost hFan g) hsW)
        ⟨r, hr⟩ neg hnot_kind ih hdep_child)
    exact ⟨fun coins hc => ⟨(hseq.1 coins hc).1, by
      have ha := (hseq.1 coins hc).2
      dsimp only [ac0Machine, ac0Kind, TapeState.toCfg] at ha
      dsimp only [M] at ha ⊢
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at ha
      exact ha⟩, hseq.2⟩

private theorem eval_circuit_level_spec {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (s : ℕ → ℕ) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W : ℕ} (hW : 2 ≤ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (hFan : (C w.length).FanInAtMost (s w.length)) (hsW : s w.length < 2 ^ W) :
    ∀ (r : ℕ) (hr : r ≤ d) (wire : Wire w.length (C w.length).size) (neg : Bool) (st0 : ℕ),
      (C w.length).program.wireDepths wire ≤ r →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
        (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
      let T := (r + 1) * (14 * W + 17 + 4 * Ddcl)
      let ts : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W wire.toNat }
      (∀ coins : List Bool, coins.length = T →
        M.IsHalted (M.stepCoins w coins
          (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r, Nat.lt_succ_of_le hr⟩ neg)))) st0)).state ∧
        M.altCount w coins
          (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r, Nat.lt_succ_of_le hr⟩ neg)))) st0) ≤
          2 * r) ∧
      (M.AcceptsWithin w T
          (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r, Nat.lt_succ_of_le hr⟩ neg)))) st0) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) wire = !neg) := by
  intro r
  induction r with
  | zero =>
    intro hr wire neg st0 hdep M Ddcl T ts
    cases wire with
    | input i =>
      exact (fun hin => ⟨fun coins hc =>
        ⟨(hin.1 coins hc).1, Nat.le_trans (hin.1 coins hc).2 (Nat.zero_le _)⟩, hin.2⟩)
        (eval_input_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos C (st0 := st0) hW
          (lt_of_le_of_lt (Nat.le_add_right _ _) hsz) (le_Tlevel W Ddcl 0)
          ⟨0, Nat.lt_succ_of_le hr⟩ i neg)
    | gate g =>
      exfalso
      simp only [Program.wireDepths_gateWire] at hdep
      have := Program.depths_pos (C w.length).program g
      omega
  | succ r ih =>
    intro hr wire neg st0 hdep M Ddcl T ts
    have hn : w.length < 2 ^ W := lt_of_le_of_lt (Nat.le_add_right _ _) hsz
    cases wire with
    | input i =>
      exact (fun hin => ⟨fun coins hc =>
        ⟨(hin.1 coins hc).1, Nat.le_trans (hin.1 coins hc).2 (Nat.zero_le _)⟩, hin.2⟩)
        (eval_input_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos C (st0 := st0) hW hn
          (le_Tlevel W Ddcl (r + 1)) ⟨r + 1, Nat.lt_succ_of_le hr⟩ i neg)
    | gate g =>
      exact eval_circuit_level_gate_step tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C s sTM htm
        hW hsz hFan hsW hr g neg st0 hdep
        (fun w' neg' st1 hw' => ih (Nat.le_of_lt hr) w' neg' st1 hw')

private theorem eval_root_post {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (s : ℕ → ℕ) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 : ℕ} (hW : 2 ≤ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (hDepth : (C w.length).depth ≤ d) (hFan : (C w.length).FanInAtMost (s w.length))
    (hsW : s w.length < 2 ^ W) (u' : ℕ) (hu' : u' < 2 ^ W) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0, tU' := tapeBits W u' }
    (∀ coins : List Bool, coins.length = Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl) →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr
        (⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩, .initBnd))))
        (st0 + (2 * W + 2)))).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr
        (⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩, .initBnd))))
        (st0 + (2 * W + 2))) ≤ 2 * d) ∧
    (M.AcceptsWithin w (Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl))
        (ts.toCfg (.inr (.inr (.inr
          (⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩, .initBnd))))
          (st0 + (2 * W + 2))) ↔
      u' = ((C w.length).outputs 0).toNat ∧
      (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        ((C w.length).outputs 0) = true) := by
  intro M Ddcl ts
  have hn : w.length < 2 ^ W := lt_of_le_of_lt (Nat.le_add_right _ _) hsz
  obtain ⟨S, hS, hdr⟩ := dcl_run_bnd tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (st0 := st0 + (2 * W + 2)) hW hn (Nat.two_pow_pos W) (Nat.two_pow_pos W)
    (Nat.two_pow_pos W) hu' ⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩ ts
    rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl ⟨rfl, rfl⟩ trivial trivial
  cases hout : MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨0, w.length, u', 0, 0⟩
  · simp only [ArgSrc.eval, Fin.val_zero, hout] at hdr
    have hne : u' ≠ ((C w.length).outputs 0).toNat := fun heq => by
      have ht : MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨0, w.length, u', 0, 0⟩ = true := by
        rw [MultiTapeTM.indicator]
        split_ifs with h
        · rfl
        · exact False.elim (h ⟨heq, rfl, rfl⟩)
      rw [hout] at ht
      cases ht
    have hf := DetRun.finish_halt (T := Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl)) hdr
      (le_trans hS (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (Or.inr (by dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]; rfl))
      (by
        dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]
        exact ⟨(fun h => by cases h), False.elim⟩)
    exact ⟨fun coins hc => ⟨(hf.1 coins hc).1, Nat.le_trans (hf.1 coins hc).2 (Nat.zero_le _)⟩,
      by dsimp only [M]; exact ⟨fun h => False.elim (hf.2.mp h), fun ⟨h, _⟩ => False.elim (hne h)⟩⟩
  · simp only [ArgSrc.eval, Fin.val_zero, hout] at hdr
    have heq : u' = ((C w.length).outputs 0).toNat := by
      rw [MultiTapeTM.indicator] at hout
      split_ifs at hout with h
      exact h.1
    subst heq
    have hmove := eval_moveU'ToU_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
      (st0 := st0 + (2 * W + 2) + S) ⟨d, Nat.lt_succ_self d⟩ false ts
      rfl rfl (fun _ _ => rfl) rfl rfl rfl
    have hev := eval_circuit_level_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C s sTM htm
      hW hsz hFan hsW d le_rfl ((C w.length).outputs 0) false
      (st0 + (2 * W + 2) + S + (W + 1 + (W + 1)))
      (le_trans ((C w.length).outputDepths_le_depth 0) hDepth)
    have hrem1 : W + 1 + (W + 1) + (d + 1) * (14 * W + 17 + 4 * Ddcl) ≤
        Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl) - S := by omega
    have hrem0 : S + (Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl) - S) ≤
        Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl) := by omega
    have hseq0 := DetRun.seq_spec hdr hrem0 (DetRun.seq_spec hmove hrem1 hev)
    refine ⟨fun coins hc => ⟨(hseq0.1 coins hc).1, ?_⟩, ?_⟩
    · have ha := (hseq0.1 coins hc).2
      dsimp only [M, ac0Machine, TapeState.toCfg] at ha ⊢
      dsimp only [ac0Kind, ac0ReturnCont] at ha
      simpa only [Bool.false_eq_true, reduceCtorEq, ↓reduceIte, zero_add] using ha
    · simpa only [eq_self_iff_true, true_and, Bool.not_false] using hseq0.2

private theorem eval_root_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (s : ℕ → ℕ) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 : ℕ} (hW : 2 ≤ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (hDepth : (C w.length).depth ≤ d) (hFan : (C w.length).FanInAtMost (s w.length))
    (hsW : s w.length < 2 ^ W) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let Troot := (4 * W + 4 + Ddcl) + (d + 1) * (14 * W + 17 + 4 * Ddcl)
    let ts : TapeState kTM := { tN := tapeBits W w.length, tW := tapeBits W 0 }
    (∀ coins : List Bool, coins.length = Troot →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inl .guessOutFwd))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inl .guessOutFwd))) st0) ≤ 2 * d) ∧
    (M.AcceptsWithin w Troot (ts.toCfg (.inr (.inr (.inl .guessOutFwd))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        ((C w.length).outputs 0) = true) := by
  intro M Ddcl Troot ts
  have hout_lt : ((C w.length).outputs 0).toNat < 2 ^ W := lt_trans (Wire.toNat_lt _) hsz
  have hg := eval_guessOut_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    ts rfl rfl rfl rfl
  have hpost := eval_root_post tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C s sTM htm (st0 := st0)
    hW hsz hDepth hFan hsW
  have hrem : (2 * W + 2) + (Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl)) ≤
      Troot := by
    dsimp only [Troot]
    omega
  have hgs := GuessRun.seq_spec (isUniv := false) hg.1 hg.2 hrem hpost
  refine ⟨hgs.1, ?_⟩
  rw [hgs.2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨_, hout_lt, rfl, h⟩⟩

private theorem ac0_width_bound {n cs ds s_n c_n : ℕ} (hn : 2 ≤ n)
    (hcs : s_n ≤ cs * (n + 1) ^ ds) (hc : c_n ≤ s_n) :
    let L := Nat.size (n - 1)
    let W := (ds + 1) * L + (ds + Nat.size cs + 3)
    2 ≤ W ∧ s_n < 2 ^ W ∧ n + c_n < 2 ^ W ∧ L ≤ Nat.log2 n + 1 ∧ L ≤ W := by
  intro L W
  have h1 : n + 1 ≤ 2 ^ (L + 1) := by
    have hlt : n - 1 < 2 ^ L := Nat.lt_size_self (n - 1)
    rw [pow_succ']
    have := Nat.two_pow_pos L
    omega
  have hpow : (n + 1) ^ ds ≤ 2 ^ (ds * L + ds) := by
    refine (Nat.pow_le_pow_left h1 ds).trans_eq ?_
    rw [← pow_mul]
    ring_nf
  have hs_lt : cs * (n + 1) ^ ds < 2 ^ (ds * L + ds + Nat.size cs) := by
    have hmul : cs * 2 ^ (ds * L + ds) < 2 ^ Nat.size cs * 2 ^ (ds * L + ds) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self cs) (Nat.two_pow_pos _)
    rw [← pow_add, Nat.add_comm (Nat.size cs)] at hmul
    exact lt_of_le_of_lt (Nat.mul_le_mul_left cs hpow) hmul
  have hW_sub : ds * L + ds + Nat.size cs ≤ W - 1 := by
    dsimp only [W]
    have hmul : (ds + 1) * L = ds * L + L := by ring
    omega
  have hL_sub : L ≤ W - 1 := by
    dsimp only [W]
    have hmul : (ds + 1) * L = ds * L + L := by ring
    omega
  have hsW1 : s_n < 2 ^ (W - 1) :=
    lt_of_lt_of_le (lt_of_le_of_lt hcs hs_lt) (Nat.pow_le_pow_right (by decide) hW_sub)
  have hnW1 : n < 2 ^ (W - 1) := by
    have hlt : n < 2 ^ (L + 1) := by
      have hsz1 : n - 1 < 2 ^ L := Nat.lt_size_self (n - 1)
      rw [pow_succ']
      have := Nat.two_pow_pos L
      omega
    have hL1 : L + 1 ≤ W - 1 := by
      dsimp only [W]
      have hmul : (ds + 1) * L = ds * L + L := by ring
      omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hL1)
  have hsz : n + c_n < 2 ^ W := by
    rw [show W = W - 1 + 1 by
      dsimp only [W]
      omega, pow_succ]
    omega
  have hW2 : 2 ≤ W := by
    dsimp only [W]
    omega
  exact ⟨hW2, lt_of_lt_of_le hsW1 (Nat.pow_le_pow_right (by decide) (by omega)),
    hsz, Nat.size_le.mpr (lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_log2_self),
    by
      dsimp only [W]
      have hmul : (ds + 1) * L = ds * L + L := by ring
      omega⟩

private theorem ac0_step_sum_le (Lsz W d Cdcl1 Cdcl0 Kw Cw Llog : ℕ)
    (hW : W = Kw * Lsz + Cw) (hlog : Lsz ≤ Llog + 1) (hLW : Lsz ≤ W) :
    let A := 19 + Cdcl1 + (d + 1) * (14 + 4 * Cdcl1)
    let B := 20 + Cdcl0 + (d + 1) * (17 + 4 * Cdcl0)
    (6 * Lsz + 4) + ((W + 1 + (1 + Lsz + 1) + (1 + W + 1)) +
        (Lsz + 1 + (W - Lsz) + 1) + ((1 + Lsz + 1) + (W + 1)) + (W + 1 + (W + 1))) +
        ((4 * W + 4 + (Cdcl1 * W + Cdcl0)) +
          (d + 1) * (14 * W + 17 + 4 * (Cdcl1 * W + Cdcl0))) ≤
      (A * Kw) * (Llog + 1) + (A * Cw + B) := by
  intro A B
  have h1 : (6 * Lsz + 4) + ((W + 1 + (1 + Lsz + 1) + (1 + W + 1)) +
      (Lsz + 1 + (W - Lsz) + 1) + ((1 + Lsz + 1) + (W + 1)) + (W + 1 + (W + 1))) ≤
      15 * W + 16 := by omega
  have h2 : 15 * W + 16 + ((4 * W + 4 + (Cdcl1 * W + Cdcl0)) +
      (d + 1) * (14 * W + 17 + 4 * (Cdcl1 * W + Cdcl0))) = A * W + B := by
    dsimp only [A, B]
    ring
  have h3 : A * W + B ≤ (A * Kw) * (Llog + 1) + (A * Cw + B) := by
    rw [hW]
    calc A * (Kw * Lsz + Cw) + B
        = (A * Kw) * Lsz + (A * Cw + B) := by ring
      _ ≤ (A * Kw) * (Llog + 1) + (A * Cw + B) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (A * Kw) hlog) (A * Cw + B)
  calc (6 * Lsz + 4) + ((W + 1 + (1 + Lsz + 1) + (1 + W + 1)) +
          (Lsz + 1 + (W - Lsz) + 1) + ((1 + Lsz + 1) + (W + 1)) + (W + 1 + (W + 1))) +
          ((4 * W + 4 + (Cdcl1 * W + Cdcl0)) +
            (d + 1) * (14 * W + 17 + 4 * (Cdcl1 * W + Cdcl0)))
      ≤ 15 * W + 16 + ((4 * W + 4 + (Cdcl1 * W + Cdcl0)) +
          (d + 1) * (14 * W + 17 + 4 * (Cdcl1 * W + Cdcl0))) :=
          Nat.add_le_add_right h1 _
    _ = A * W + B := h2
    _ ≤ (A * Kw) * (Llog + 1) + (A * Cw + B) := h3

private theorem ac0Machine_decides_word {L : Set (List Bool)} [DecidablePred (· ∈ L)]
    (C : ∀ n, Circuit Unbounded.signature n 1) (d : ℕ) (s sTM : ℕ → ℕ)
    (cs ds c₁ c₂ kTM : ℕ) {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    (hcs : ∀ n, s n ≤ cs * (n + 1) ^ ds)
    (hC : ∀ n, (C n).Computes Unbounded.interpretation
        (single (Language.slice (L : Language Bool) n)) ∧
      (C n).depth ≤ d ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n))
    {w : List Bool} (hw2 : 2 ≤ w.length) :
    let Kw := ds + 1
    let Cw := ds + Nat.size cs + 3
    let M := ac0Machine tm (decide ([] ∈ L)) (decide ([false] ∈ L)) (decide ([true] ∈ L)) Kw Cw d
      (Nat.succ_pos ds) (Nat.succ_pos _)
    let Cdcl1 := 46 + 7 * c₁ + kTM * (35 * c₁)
    let Cdcl0 := 62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)
    let A := 19 + Cdcl1 + (d + 1) * (14 + 4 * Cdcl1)
    let B := 20 + Cdcl0 + (d + 1) * (17 + 4 * Cdcl0)
    let Ttot := (A * Kw) * (Nat.log2 w.length + 1) + (A * Cw + B)
    (∀ coins : List Bool, coins.length = Ttot →
      M.IsHalted (M.stepCoins w coins M.initCfg).state ∧
      M.altCount w coins M.initCfg ≤ 2 * d) ∧
    (w ∈ L ↔ M.AcceptsWithin w Ttot M.initCfg) := by
  intro Kw Cw M Cdcl1 Cdcl0 A B Ttot
  let Lsz := Nat.size (w.length - 1)
  let W := Kw * Lsz + Cw
  obtain ⟨hW2, hsW, hsz, hL_log, hL_le_W⟩ :=
    ac0_width_bound hw2 (hcs w.length) (hC w.length).2.2.1
  have hinit := init_prefix_run tm (decide ([] ∈ L)) (decide ([false] ∈ L)) (decide ([true] ∈ L))
    Kw Cw d (Nat.succ_pos ds) (Nat.succ_pos _) hw2 (lt_of_le_of_lt (Nat.le_add_right _ _) hsz)
  have hroot := eval_root_spec tm (decide ([] ∈ L)) (decide ([false] ∈ L)) (decide ([true] ∈ L))
    Kw Cw d c₁ c₂ (Nat.succ_pos ds) (Nat.succ_pos _) C s sTM htm (w := w) (W := W)
    (st0 := (6 * Lsz + 4) + ((W + 1 + (1 + Lsz + 1) + (1 + W + 1)) +
      (Lsz + 1 + (W - Lsz) + 1) + ((1 + Lsz + 1) + (W + 1)) + (W + 1 + (W + 1))))
    hW2 hsz (hC w.length).2.1 (hC w.length).2.2.2 hsW
  have hT_bnd :=
    ac0_step_sum_le Lsz W d Cdcl1 Cdcl0 Kw Cw (Nat.log2 w.length) rfl hL_log hL_le_W
  have hseq := DetRun.seq_spec hinit hT_bnd hroot
  refine ⟨fun coins hc => ⟨(hseq.1 coins hc).1, ?_⟩, ?_⟩
  · have ha := (hseq.1 coins hc).2
    dsimp only [M, ac0Machine, TapeState.toCfg] at ha ⊢
    dsimp only [ac0Kind] at ha
    simpa only [reduceCtorEq, ↓reduceIte, zero_add] using ha
  · rw [hseq.2]
    have hof : List.ofFn (fun i : Fin w.length => w[i.val]) = w :=
      List.ext_getElem (by simp) (fun i _ _ => by simp)
    have hcomp := congrFun ((hC w.length).1 (fun i => w[i.val])) 0
    simp only [Circuit.eval, Function.comp_apply, single_apply] at hcomp
    have hslice :
        w ∈ L ↔
          Language.slice (L : Language Bool) w.length (fun i : Fin w.length => w[i.val]) =
            true :=
      ⟨fun hw => Language.slice_eq_true_iff.mpr (by
          have hw' : List.ofFn (fun i : Fin w.length => w[i.val]) ∈ L := by
            rwa [hof]
          exact hw'),
        fun hs => by
          have hm : List.ofFn (fun i : Fin w.length => w[i.val]) ∈ L :=
            Language.slice_eq_true_iff.mp hs
          rwa [hof] at hm⟩
    rw [hcomp]
    exact hslice

private theorem ac0Machine_decides {L : Set (List Bool)} (hL : L ∈ DLOGTIMEUniformAC0) :
    L ∈ BoundedAltLogTime Encoding.encBits := by
  classical
  obtain ⟨C, d, s, hs, hDCL, hC⟩ := hL
  obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hs
  obtain ⟨c₁, c₂, sTM, kTM, StateTM, hFin, tm, htm⟩ := hDCL
  let Kw := ds + 1
  let Cw := ds + Nat.size cs + 3
  let M := ac0Machine tm (decide ([] ∈ L)) (decide ([false] ∈ L)) (decide ([true] ∈ L)) Kw Cw d
    (Nat.succ_pos ds) (Nat.succ_pos _)
  let Cdcl1 := 46 + 7 * c₁ + kTM * (35 * c₁)
  let Cdcl0 := 62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)
  let A := 19 + Cdcl1 + (d + 1) * (14 + 4 * Cdcl1)
  let B := 20 + Cdcl0 + (d + 1) * (17 + 4 * Cdcl0)
  refine ⟨9 + 2 * kTM, AC0State Kw Cw d kTM StateTM, inferInstance,
    M, A * Kw, A * Cw + B, 2 * d, fun w => ?_⟩
  dsimp only [Encoding.encBits, id_eq]
  let Ttot := (A * Kw) * (Nat.log2 w.length + 1) + (A * Cw + B)
  have hT2 : 2 ≤ Ttot := by
    have hB : 20 ≤ B := by
      dsimp only [B]
      exact le_trans (Nat.le_add_right 20 Cdcl0) (Nat.le_add_right _ _)
    dsimp only [Ttot]
    exact le_trans (by omega : 2 ≤ 20)
      (le_trans hB (le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)))
  change (∀ coins : List Bool, coins.length = Ttot →
      M.IsHalted (M.stepCoins w coins M.initCfg).state ∧
      M.altCount w coins M.initCfg ≤ 2 * d) ∧
    (w ∈ L ↔ M.AcceptsWithin w Ttot M.initCfg)
  by_cases hw : w.length < 2
  · have hsh := ac0Machine_short tm (decide ([] ∈ L)) (decide ([false] ∈ L)) (decide ([true] ∈ L))
      Kw Cw d Ttot (Nat.succ_pos ds) (Nat.succ_pos _) hT2 hw
    refine ⟨fun coins hc => ⟨(hsh.1 coins hc).1, le_trans (hsh.1 coins hc).2 (Nat.zero_le _)⟩, ?_⟩
    rw [hsh.2]
    rcases w with _ | ⟨b, _ | ⟨c, t⟩⟩
    · simp
    · cases b <;> simp
    · simp only [List.length_cons] at hw
      omega
  · exact ac0Machine_decides_word C d s sTM cs ds c₁ c₂ kTM tm htm hcs hC (by omega)

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ LH`**: every language decided by a `DLOGTIME`-uniform
constant-depth polynomial-size Boolean circuit family lies in the logarithmic-time hierarchy
`Complexity.LH encBits` ([BarringtonImmermanStraubing1990], [Immerman1999, Theorem 5.30]). -/
theorem DLOGTIMEUniformAC0_subset_LH :
    DLOGTIMEUniformAC0 ⊆ Complexity.LH Encoding.encBits := by
  intro L hL
  rw [← BoundedAltLogTime_eq_LH Encoding.encBits]
  exact ac0Machine_decides hL

/-- **Barrington–Immerman–Straubing characterization (`DLOGTIME`-uniform `AC⁰ = LH`)**
[BarringtonImmermanStraubing1990], [Immerman1999, Theorem 5.30]: a binary language has
`DLOGTIME`-uniform constant-depth polynomial-size unbounded-fan-in Boolean circuits if and only
if it lies in the logarithmic-time hierarchy. -/
theorem DLOGTIMEUniformAC0_eq_LH : DLOGTIMEUniformAC0 = Complexity.LH Encoding.encBits :=
  Set.Subset.antisymm DLOGTIMEUniformAC0_subset_LH LH_subset_DLOGTIMEUniformAC0

end Cslib.Circuits.Boolean
