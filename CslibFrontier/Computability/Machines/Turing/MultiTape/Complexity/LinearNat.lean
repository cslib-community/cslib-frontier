/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
import CslibFrontier.Foundations.Data.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer.Copy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Binary Arithmetic and Comparison Primitives on Multi-Tape Turing Machines

Extends multi-tape Turing machine linear-time computability (`ComputableInDegree ... 1 1`) with
Boolean connectives, binary comparisons (`=`, `<`, `≤`), saturating subtraction (`-`), halving,
doubling, parity, trailing-zero stripping, and binary bit-length via an amortized binary counter
(`sum_trailingOnes_le`, `sum_trailingZeros_Ioc_le`).
-/

public section

namespace Cslib

open Finset Turing Turing.MultiTapeTM

/-! ### Amortized Binary Counter Bounds -/

/-- Number of trailing `1`-bits in the binary representation of `n`. -/
@[expose] def trailingOnes (n : ℕ) : ℕ :=
  if n % 2 = 1 then trailingOnes (n / 2) + 1 else 0
termination_by n
decreasing_by omega

/-- Number of trailing `0`-bits in a positive natural number `n` (`0` when `n = 0`). -/
@[expose] def trailingZeros (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 2 = 0 then trailingZeros (n / 2) + 1 else 0
termination_by n
decreasing_by omega

theorem trailingOnes_zero : trailingOnes 0 = 0 := by
  rw [trailingOnes]; simp

theorem trailingOnes_two_mul (k : ℕ) : trailingOnes (2 * k) = 0 := by
  rw [trailingOnes]; simp

theorem trailingOnes_two_mul_add_one (k : ℕ) :
    trailingOnes (2 * k + 1) = trailingOnes k + 1 := by
  rw [trailingOnes]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [ite_eq_left h1, h2]

theorem trailingZeros_zero : trailingZeros 0 = 0 := by
  rw [trailingZeros]; simp

theorem trailingZeros_two_mul_add_one (k : ℕ) : trailingZeros (2 * k + 1) = 0 := by
  rw [trailingZeros]
  have h1 : 2 * k + 1 ≠ 0 := by omega
  have h2 : ¬((2 * k + 1) % 2 = 0) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

theorem trailingZeros_two_mul {k : ℕ} (hk : 0 < k) :
    trailingZeros (2 * k) = trailingZeros k + 1 := by
  rw [trailingZeros]
  have h1 : 2 * k ≠ 0 := by omega
  have h2 : (2 * k) % 2 = 0 := by omega
  have h3 : (2 * k) / 2 = k := by omega
  rw [ite_eq_right h1, ite_eq_left h2, h3]

/-- Amortized increment bound: `∑_{k < N} trailingOnes k ≤ N`. -/
theorem sum_trailingOnes_le (N : ℕ) : ∑ k ∈ range N, trailingOnes k ≤ N := by
  have hdouble : ∀ q, ∑ k ∈ range (2 * q), trailingOnes k =
      q + ∑ j ∈ range q, trailingOnes j := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, trailingOnes_two_mul,
        trailingOnes_two_mul_add_one]
      omega
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.even_or_odd' N with ⟨q, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp
      · rw [hdouble q]
        have := ih q (by omega)
        omega
    · rw [Finset.sum_range_succ, hdouble q, trailingOnes_two_mul]
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp
      · have := ih q (by omega)
        omega

/-- Amortized decrement bound over any interval `(b - m, b]` with `b < 2 ^ L`:
`∑_{k < m} trailingZeros (b - k) ≤ m + L`. -/
theorem sum_trailingZeros_Ioc_le (L : ℕ) :
    ∀ b m, m ≤ b → b < 2 ^ L → ∑ k ∈ range m, trailingZeros (b - k) ≤ m + L := by
  induction L with
  | zero =>
    intro b m hmb hbL
    have hb0 : b = 0 := by simp at hbL; omega
    have hm0 : m = 0 := by omega
    subst hm0; simp
  | succ L ih =>
    intro b m hmb hbL
    set m' := b / 2 - (b - m) / 2
    have h2m' : 2 * m' ≤ m + 1 := by omega
    have hb2 : b / 2 < 2 ^ L := by rw [pow_succ'] at hbL; omega
    have hm'b : m' ≤ b / 2 := Nat.sub_le _ _
    have hbij : ∑ k ∈ range m, trailingZeros (b - k) =
        ∑ r ∈ range m', (trailingZeros (b / 2 - r) + 1) := by
      have hfilt : ∑ k ∈ range m, trailingZeros (b - k) =
          ∑ k ∈ (range m).filter (fun k => (b - k) % 2 = 0), trailingZeros (b - k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hev : (b - k) % 2 = 0
        · rw [ite_eq_left hev]
        · rw [ite_eq_right hev]
          have hodd : b - k = 2 * ((b - k) / 2) + 1 := by omega
          rw [hodd, trailingZeros_two_mul_add_one]
      rw [hfilt]
      refine Finset.sum_bij (fun k _ => b / 2 - (b - k) / 2) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
        omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        refine ⟨b - 2 * (b / 2 - r), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          omega
        · omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hpos : 0 < (b - k) / 2 := by omega
        have heq : b - k = 2 * ((b - k) / 2) := by omega
        have hidx : b / 2 - (b / 2 - (b - k) / 2) = (b - k) / 2 := by omega
        rw [hidx]
        conv_lhs => rw [heq]
        rw [trailingZeros_two_mul hpos]
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hih := ih (b / 2) m' hm'b hb2
    omega

/-! ### Helper for Explicit `MultiTapeTM` Time & Space Certificates -/

/-- Prove `tm.ComputesInTimeAndSpace` directly from `tm.runFrom` halting within `T ≤ t` steps
with work heads staying in `[-S, S]`. -/
theorem computesInTimeAndSpace_of_runFrom {k : ℕ} {State : Type*}
    {tm : MultiTapeTM k Bool State} {input output : List Bool} {T t S : ℕ}
    (hT : T ≤ t)
    (hhalt : (tm.runFrom (tm.initCfg input) T).Halted)
    (hout : (tm.runFrom (tm.initCfg input) T).output = output)
    (hwin : ∀ u ≤ T, ∀ i : Fin k, ((tm.runFrom (tm.initCfg input) u).workTapePos i).natAbs ≤ S) :
    tm.ComputesInTimeAndSpace input output t (k * (2 * S + 1)) := by
  rw [MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath]
  let p := (MultiTapeNTM.ComputationPath.ofDeterministic tm input T).toRunPath
  have hhead : p.head = tm.initCfg input := rfl
  have hlen : p.length = T := rfl
  refine ⟨p, hhead, ?_, ?_, hT, ?_⟩
  · rw [MultiTapeTM.runPath_last_eq_runFrom, hhead, hlen]; exact hhalt
  · rw [MultiTapeTM.runPath_last_eq_runFrom, hhead, hlen]; exact hout
  · refine MultiTapeNTM.RunPath.InWindow.space_le fun c hc i => ?_
    rcases hc with ⟨u, rfl⟩
    rw [Turing.mem_window, MultiTapeTM.runPath_apply_eq_runFrom, hhead]
    exact hwin u.val (Nat.le_of_lt_succ u.isLt) i

theorem runFrom_add {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    {input : List Bool} (cfg : Cfg k Bool State input) (t₁ t₂ : ℕ) :
    tm.runFrom cfg (t₁ + t₂) = tm.runFrom (tm.runFrom cfg t₁) t₂ := by
  rw [MultiTapeTM.runFrom, MultiTapeTM.runFrom, MultiTapeTM.runFrom,
    Nat.add_comm, Function.iterate_add_apply]

theorem runFrom_one {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    {input : List Bool} (cfg : Cfg k Bool State input) :
    tm.runFrom cfg 1 = tm.step cfg := rfl

theorem runFrom_add_one_add {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    {input : List Bool} (cfg : Cfg k Bool State input) (t₁ t₂ : ℕ) :
    tm.runFrom cfg (t₁ + 1 + t₂) = tm.runFrom (tm.step (tm.runFrom cfg t₁)) t₂ := by
  rw [runFrom_add (t₁ := t₁ + 1), runFrom_add (t₁ := t₁), runFrom_one]

theorem step_ofTr_eq {k : ℕ} {State : Type*} {q₀ q : State}
    {tr : State → Option Bool → (Fin k → Option Bool) → Action k Bool State}
    {input : List Bool} {cfg : Cfg k Bool State input} (hq : cfg.state = some q)
    {act : Action k Bool State} (hact : tr q cfg.inputSymbol cfg.workTapeSymbols = act) :
    (MultiTapeTM.ofTr q₀ tr).step cfg = act.apply cfg := by
  rw [MultiTapeTM.step_of_state hq, MultiTapeTM.tr_ofTr, hact]

theorem cfg_eq_of_step_ofTr {k : ℕ} {State : Type*} {q₀ q : State}
    {tr : State → Option Bool → (Fin k → Option Bool) → Action k Bool State}
    {input : List Bool} {cfg cfg' : Cfg k Bool State input} (hq : cfg.state = some q)
    {act : Action k Bool State} (hact : tr q cfg.inputSymbol cfg.workTapeSymbols = act)
    (h1 : (act.apply cfg).state = cfg'.state)
    (h2 : (act.apply cfg).inputPos = cfg'.inputPos)
    (h3 : ∀ i, (act.apply cfg).workTapes i = cfg'.workTapes i)
    (h4 : ∀ i, (act.apply cfg).workTapePos i = cfg'.workTapePos i)
    (h5 : (act.apply cfg).output = cfg'.output) :
    (MultiTapeTM.ofTr q₀ tr).step cfg = cfg' := by
  rw [step_ofTr_eq hq hact]
  exact Cfg.ext h1 h2 (funext h3) (funext h4) h5

private lemma getLast_bits_eq_true {n : ℕ} (hn : n ≠ 0) :
    n.bits.getLast (fun h => hn (Nat.bits_eq_nil_iff.mp h)) = true := by
  induction n using Nat.binaryRec' with
  | zero => exact absurd rfl hn
  | bit b m hm ih =>
    have hbits := Nat.bits_append_bit m b hm
    simp only [hbits]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have hb : b = true := hm rfl
      subst hb; simp
    · have hne : m.bits ≠ [] := fun h => hpos.ne' (Nat.bits_eq_nil_iff.mp h)
      rw [List.getLast_cons hne]
      exact ih hpos.ne'

/-! ### Linear-Time Boolean & Binary Comparison/Shift/Subtraction Primitives -/

private def eqZip : ZipTransducer Bool where
  q₀ := true
  step q x := (q && decide (x.1 = x.2), [])
  final q := [q]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma run_eqZip (q : Bool) (u v : List Bool) :
    eqZip.run q u v = [q && decide (u = v)] := by
  induction u generalizing q v with
  | nil =>
    cases v with
    | nil => simp [eqZip]
    | cons b v =>
      rw [ZipTransducer.run_nil_cons]
      have hstep : eqZip.step q (none, some b) = (false, []) := by simp [eqZip]
      rw [hstep, List.nil_append]
      have hfalse : ∀ l : List Bool, eqZip.run false [] l = [false] := fun l => by
        induction l with
        | nil => simp [eqZip]
        | cons x xs ih =>
          rw [ZipTransducer.run_nil_cons]
          have hs : eqZip.step false (none, some x) = (false, []) := by simp [eqZip]
          rw [hs, List.nil_append]; exact ih
      rw [hfalse v]
      simp
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hstep : eqZip.step q (some a, none) = (false, []) := by simp [eqZip]
      rw [hstep, List.nil_append]
      have hfalse : ∀ l : List Bool, eqZip.run false l [] = [false] := fun l => by
        induction l with
        | nil => simp [eqZip]
        | cons x xs ih =>
          rw [ZipTransducer.run_cons_nil]
          have hs : eqZip.step false (some x, none) = (false, []) := by simp [eqZip]
          rw [hs, List.nil_append]; exact ih
      rw [hfalse u]
      simp
    | cons b v =>
      rw [ZipTransducer.run_cons_cons, ih]
      simp only [eqZip, List.nil_append, List.cons.injEq, and_true, Option.some.injEq]
      cases q <;> by_cases hab : a = b <;> by_cases huv : u = v <;> simp [hab, huv]

/-- Equality of binary naturals in linear time (`1 0`). -/
theorem cid_natEq :
    ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encPair encNat encNat) encBool 1 0 := by
  have h11 : ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encPair encNat encNat) encBool 1 1 :=
    eqZip.computableInDegree fun p => by
      rw [encBool_apply, encNat_apply, encNat_apply, run_eqZip]
      have hinj : p.1.bits = p.2.bits ↔ p.1 = p.2 := encNat.injective.eq_iff
      simp [eqZip, hinj]
  exact ⟨h11.1, DegreeBounded.const 1 |>.mono fun p => by simp⟩

private def cmpZip (init : Bool) : ZipTransducer Bool where
  q₀ := init
  step q x :=
    let a := x.1.getD false
    let b := x.2.getD false
    (if a = b then q else b, [])
  final q := [q]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma run_cmpZip_nil_left (init q : Bool) (n : ℕ) :
    (cmpZip init).run q [] n.bits = [if n = 0 then q else true] := by
  induction n using Nat.binaryRec' generalizing q with
  | zero => simp [cmpZip]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, ZipTransducer.run_nil_cons, ih]
    have hne : Nat.bit b n ≠ 0 := by
      intro h0
      cases b with
      | false =>
        simp only [Nat.bit, Bool.cond_false] at h0
        exact Bool.false_ne_true (h (by omega))
      | true =>
        simp only [Nat.bit, Bool.cond_true] at h0
        omega
    cases b with
    | false =>
      have hn0 : n ≠ 0 := fun hn => Bool.false_ne_true (h hn)
      simp [cmpZip, hn0]
    | true =>
      simp only [cmpZip, Option.getD_none, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, hne]
      by_cases hn0 : n = 0 <;> simp [hn0]

private lemma run_cmpZip_nil_right (init q : Bool) (m : ℕ) :
    (cmpZip init).run q m.bits [] = [if m = 0 then q else false] := by
  induction m using Nat.binaryRec' generalizing q with
  | zero => simp [cmpZip]
  | bit a m h ih =>
    rw [Nat.bits_append_bit m a h, ZipTransducer.run_cons_nil, ih]
    have hne : Nat.bit a m ≠ 0 := by
      intro h0
      cases a with
      | false =>
        simp only [Nat.bit, Bool.cond_false] at h0
        exact Bool.false_ne_true (h (by omega))
      | true =>
        simp only [Nat.bit, Bool.cond_true] at h0
        omega
    cases a with
    | false =>
      have hm0 : m ≠ 0 := fun hm => Bool.false_ne_true (h hm)
      simp [cmpZip, hm0]
    | true =>
      simp only [cmpZip, Option.getD_none, Option.getD_some, Bool.true_eq_false, ↓reduceIte,
        List.nil_append, hne]
      by_cases hm0 : m = 0 <;> simp [hm0]

private lemma run_cmpZip (init q : Bool) (m n : ℕ) :
    (cmpZip init).run q m.bits n.bits =
      [if m < n then true else if n < m then false else q] := by
  induction m using Nat.binaryRec' generalizing q n with
  | zero =>
    rw [Nat.zero_bits, run_cmpZip_nil_left]
    by_cases hn : n = 0
    · simp [hn]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      simp [hn, hpos]
  | bit a m hm ih =>
    induction n using Nat.binaryRec' with
    | zero =>
      rw [Nat.zero_bits, run_cmpZip_nil_right]
      have hne : Nat.bit a m ≠ 0 := by
        intro h0
        cases a with
        | false =>
          simp only [Nat.bit, Bool.cond_false] at h0
          exact Bool.false_ne_true (hm (by omega))
        | true =>
          simp only [Nat.bit, Bool.cond_true] at h0
          omega
      have hpos : 0 < Nat.bit a m := Nat.pos_of_ne_zero hne
      simp [hne, hpos]
    | bit b n hn _ =>
      rw [Nat.bits_append_bit m a hm, Nat.bits_append_bit n b hn, ZipTransducer.run_cons_cons, ih]
      dsimp only [cmpZip]
      simp only [Option.getD_some, List.nil_append]
      congr 1
      have hbm : Nat.bit a m = 2 * m + a.toNat := by cases a <;> simp [Nat.bit]
      have hbn : Nat.bit b n = 2 * n + b.toNat := by cases b <;> simp [Nat.bit]
      rw [hbm, hbn]
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · have h1 : 2 * m + a.toNat < 2 * n + b.toNat := by cases a <;> cases b <;> simp <;> omega
        simp [hlt, h1]
      · cases a <;> cases b <;> simp
      · have h1 : 2 * n + b.toNat < 2 * m + a.toNat := by cases a <;> cases b <;> simp <;> omega
        have h2 : ¬(2 * m + a.toNat < 2 * n + b.toNat) := by omega
        have h3 : ¬(m < n) := by omega
        simp [h1, h2, h3, hgt]

/-- Strict `<` on binary naturals in linear time (`1 0`). -/
theorem cid_natLt :
    ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encNat encNat) encBool 1 0 := by
  have h11 : ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encNat encNat) encBool 1 1 :=
    (cmpZip false).computableInDegree fun p => by
      rw [encBool_apply, encNat_apply, encNat_apply, run_cmpZip]
      by_cases hlt : p.1 < p.2
      · simp [hlt]
      · by_cases hgt : p.2 < p.1 <;> simp [cmpZip, hlt, hgt]
  exact ⟨h11.1, DegreeBounded.const 1 |>.mono fun p => by simp⟩

/-- Weak `≤` on binary naturals in linear time (`1 0`). -/
theorem cid_natLe :
    ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encPair encNat encNat) encBool 1 0 := by
  have h11 : ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encPair encNat encNat) encBool 1 1 :=
    (cmpZip true).computableInDegree fun p => by
      rw [encBool_apply, encNat_apply, encNat_apply, run_cmpZip]
      by_cases hlt : p.1 < p.2
      · have hle : p.1 ≤ p.2 := hlt.le
        simp [hlt, hle]
      · by_cases hgt : p.2 < p.1
        · have hnle : ¬(p.1 ≤ p.2) := by omega
          simp [hlt, hgt, hnle]
        · have heq : p.1 = p.2 := by omega
          simp [cmpZip, heq]
  exact ⟨h11.1, DegreeBounded.const 1 |>.mono fun p => by simp⟩

/-- Helper transducer certificate to `ComputableInDegree ... 1 1`. -/
private theorem transducer_linear {α β Q : Type} [Finite Q]
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (T : Transducer Bool Q) (hf : ∀ a, encOut (f a) = T.run T.q₀ (encIn a)) :
    ComputableInDegree f encIn encOut 1 1 :=
  ComputableInDegree.of_bounds (t := fun a => 2 * (encIn a).length + 3) (s := fun _ => 0)
    ⟨3, fun _ => by simp only [pow_one]; omega⟩
    (DegreeBounded.const 0)
    ⟨0, _, inferInstance, T.toTM, fun a => by
      rw [hf a]
      exact T.computesInTimeAndSpace_toTM (encIn a)⟩

private def div2Transducer : Transducer Bool Bool where
  q₀ := true
  step
    | true, _ => (false, [])
    | false, b => (false, [b])
  final _ := []
  length_step_le q b := by cases q <;> simp
  length_final_le _ := by simp

/-- Halving `n / 2` in linear time (`1 1`). -/
theorem cid_natDiv2 : ComputableInDegree (· / 2) encNat encNat 1 1 :=
  transducer_linear div2Transducer fun n => by
    rw [encNat_apply, encNat_apply]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · rw [Nat.bit0_bits m hm.ne', show 2 * m / 2 = m by omega, Transducer.run_cons]
        exact (Transducer.run_eq_self div2Transducer false (fun _ => rfl) rfl m.bits).symm
    · rw [Nat.bit1_bits, show (2 * m + 1) / 2 = m by omega, Transducer.run_cons]
      exact (Transducer.run_eq_self div2Transducer false (fun _ => rfl) rfl m.bits).symm

private def mod2Transducer : Transducer Bool (Option Bool) where
  q₀ := none
  step
    | none, b => (some b, [])
    | some b, _ => (some b, [])
  final
    | none => [false]
    | some b => [b]
  length_step_le q _ := by cases q <;> simp
  length_final_le q := by cases q <;> simp

/-- Parity `n % 2 = 1` in linear time (`1 0`). -/
theorem cid_natMod2 :
    ComputableInDegree (fun n : ℕ => decide (n % 2 = 1)) encNat encBool 1 0 := by
  have hrun : ∀ (b : Bool) (l : List Bool), mod2Transducer.run (some b) l = [b] := fun b l => by
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa [mod2Transducer] using ih
  have h11 : ComputableInDegree (fun n : ℕ => decide (n % 2 = 1)) encNat encBool 1 1 :=
    transducer_linear mod2Transducer fun n => by
      rw [encBool_apply, encNat_apply]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · rfl
        · rw [Nat.bit0_bits m hm.ne', Transducer.run_cons]
          change [decide (2 * m % 2 = 1)] = [] ++ mod2Transducer.run (some false) m.bits
          rw [List.nil_append, hrun]
          simp
      · rw [Nat.bit1_bits, Transducer.run_cons]
        change [decide ((2 * m + 1) % 2 = 1)] = [] ++ mod2Transducer.run (some true) m.bits
        rw [List.nil_append, hrun]
        simp
  exact ⟨h11.1, DegreeBounded.const 1 |>.mono fun _ => by simp⟩

private def mul2Transducer : Transducer Bool Bool where
  q₀ := true
  step
    | true, b => (false, [false, b])
    | false, b => (false, [b])
  final _ := []
  length_step_le q _ := by cases q <;> simp
  length_final_le _ := by simp

/-- Doubling `2 * n` in linear time (`1 1`). -/
theorem cid_natMul2 : ComputableInDegree (2 * ·) encNat encNat 1 1 :=
  transducer_linear mul2Transducer fun n => by
    rw [encNat_apply, encNat_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · rw [Nat.bit0_bits n hn.ne']
      cases hbits : n.bits with
      | nil => exact absurd (Nat.bits_eq_nil_iff.mp hbits) hn.ne'
      | cons b bs =>
        rw [Transducer.run_cons]
        change false :: b :: bs = [false, b] ++ mul2Transducer.run false bs
        rw [Transducer.run_eq_self mul2Transducer false (fun _ => rfl) rfl bs]
        rfl

/-- Drop leading `false` bits from a bit list. -/
@[expose] def dropLeadingFalse : List Bool → List Bool
  | [] => []
  | false :: l => dropLeadingFalse l
  | true :: l => true :: l

/-- Strip trailing `false` bits from a bit list via `reverse ∘ dropLeadingFalse ∘ reverse`. -/
@[expose] def stripTrailingZeros (l : List Bool) : List Bool :=
  (dropLeadingFalse l.reverse).reverse

private def dropLeadingFalseTransducer : Transducer Bool Bool where
  q₀ := true
  step
    | true, false => (true, [])
    | true, true => (false, [true])
    | false, b => (false, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma run_dropLeadingFalse (l : List Bool) :
    dropLeadingFalseTransducer.run true l = dropLeadingFalse l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b with
    | false =>
      rw [Transducer.run_cons]
      simpa [dropLeadingFalseTransducer, dropLeadingFalse] using ih
    | true =>
      rw [Transducer.run_cons]
      change [true] ++ dropLeadingFalseTransducer.run false l = true :: l
      rw [Transducer.run_eq_self dropLeadingFalseTransducer false (fun _ => rfl) rfl l]
      rfl

/-- `stripTrailingZeros` in linear time (`1 1`). -/
theorem cid_stripTrailingZeros :
    ComputableInDegree stripTrailingZeros encBits encBits 1 1 := by
  have hdrop : ComputableInDegree dropLeadingFalse encBits encBits 1 1 :=
    transducer_linear dropLeadingFalseTransducer fun l => (run_dropLeadingFalse l).symm
  have h1 : ComputableInDegree (dropLeadingFalse ∘ List.reverse) encBits encBits 1 1 :=
    (hdrop.comp ComputableInDegree.bitsReverse).mono
  exact (ComputableInDegree.bitsReverse.comp h1).mono

theorem stripTrailingZeros_bits (n : ℕ) : stripTrailingZeros n.bits = n.bits := by
  unfold stripTrailingZeros
  cases hrev : n.bits.reverse with
  | nil =>
    have hnil : n.bits = [] := List.reverse_eq_nil_iff.mp hrev
    simp [hnil, dropLeadingFalse]
  | cons b l =>
    have hb : b = true := by
      have hlast : n.bits.getLast? = some b := by
        rw [← List.head?_reverse, hrev]; rfl
      have hne : n.bits ≠ [] := by intro h; rw [h] at hlast; simp at hlast
      have hne0 : n ≠ 0 := fun h => hne (by simp [h])
      have hgl : n.bits.getLast hne = true := getLast_bits_eq_true hne0
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact (Option.some.inj hlast).symm.trans hgl
    subst hb
    simp [dropLeadingFalse, ← hrev]

theorem stripTrailingZeros_cons (b : Bool) (l : List Bool) :
    stripTrailingZeros (b :: l) =
      if stripTrailingZeros l = [] ∧ b = false then [] else b :: stripTrailingZeros l := by
  unfold stripTrailingZeros
  rw [List.reverse_cons]
  have haux : ∀ u : List Bool,
      dropLeadingFalse (u ++ [b]) =
        if dropLeadingFalse u = [] ∧ b = false then [] else dropLeadingFalse u ++ [b] := by
    intro u
    induction u with
    | nil =>
      cases b <;> simp [dropLeadingFalse]
    | cons x xs ih =>
      cases x with
      | false => exact ih
      | true => simp [dropLeadingFalse]
  rw [haux l.reverse]
  by_cases h : dropLeadingFalse l.reverse = [] ∧ b = false
  · have h' : (dropLeadingFalse l.reverse).reverse = [] ∧ b = false := ⟨by simp [h.1], h.2⟩
    rw [ite_eq_left h, ite_eq_left h', List.reverse_nil]
  · have h' : ¬((dropLeadingFalse l.reverse).reverse = [] ∧ b = false) := fun ⟨h1, h2⟩ =>
      h ⟨List.reverse_eq_nil_iff.mp h1, h2⟩
    rw [ite_eq_right h, ite_eq_right h', List.reverse_append]
    rfl

/-- Little-endian binary subtraction zip transducer with borrow propagation. -/
@[expose] def subZip : ZipTransducer Bool where
  q₀ := false
  step borrow x :=
    let a := x.1.getD false
    let b := x.2.getD false
    let nextBorrow := (!a && (b || borrow)) || (b && borrow)
    (nextBorrow, [a ^^ (b ^^ borrow)])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

theorem stripTrailingZeros_subZip (m n : ℕ) (borrow : Bool) (hle : n + borrow.toNat ≤ m) :
    stripTrailingZeros (subZip.run borrow m.bits n.bits) = (m - (n + borrow.toNat)).bits := by
  induction m using Nat.binaryRec' generalizing n borrow with
  | zero =>
    have hn0 : n = 0 := by omega
    have hb0 : borrow = false := by cases borrow <;> simp_all
    subst hn0 hb0
    simp [subZip, stripTrailingZeros, dropLeadingFalse]
  | bit a m hm ih =>
    rcases Nat.even_or_odd' n with ⟨n', rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos n' with rfl | hn'
      · rw [mul_zero, Nat.zero_bits, Nat.bits_append_bit m a hm, ZipTransducer.run_cons_nil]
        change stripTrailingZeros ((a ^^ (false ^^ borrow)) ::
          subZip.run ((!a && (false || borrow)) || (false && borrow)) m.bits []) = _
        rw [stripTrailingZeros_cons]
        have hbn : ((!a && (false || borrow)) || (false && borrow)).toNat + 0 ≤ m := by
          cases a <;> cases borrow <;> simp [Nat.bit] at hle ⊢; omega
        have hih := ih 0 ((!a && (false || borrow)) || (false && borrow)) (by omega)
        rw [Nat.zero_bits] at hih
        rw [hih]
        cases a <;> cases borrow <;>
          simp only [Nat.bit, Bool.toNat, Bool.cond_false, Bool.cond_true,
            Bool.false_bne, Bool.true_bne, Bool.not_true, Bool.not_false, Bool.false_and,
            Bool.true_and, Bool.false_or, Bool.or_false, Bool.and_false,
            zero_add, Nat.sub_zero] at hle ⊢
        · have hm0 : m ≠ 0 := fun h => Bool.false_ne_true (hm h)
          have hnil : m.bits ≠ [] := fun h => hm0 (Nat.bits_eq_nil_iff.mp h)
          rw [ite_eq_right (by simp [hnil]), Nat.bit0_bits m hm0]
        · have hsub : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
          rw [hsub, Nat.bit1_bits, ite_eq_right (by simp)]
        · rw [Nat.bit1_bits, ite_eq_right (by simp)]
        · rw [Nat.add_sub_cancel]
          by_cases hm0 : m = 0
          · subst hm0; simp
          · have hnil : m.bits ≠ [] := fun h => hm0 (Nat.bits_eq_nil_iff.mp h)
            rw [ite_eq_right (by simp [hnil]), Nat.bit0_bits m hm0]
      · rw [Nat.bit0_bits n' hn'.ne', Nat.bits_append_bit m a hm, ZipTransducer.run_cons_cons]
        change stripTrailingZeros ((a ^^ (false ^^ borrow)) ::
          subZip.run ((!a && (false || borrow)) || (false && borrow)) m.bits n'.bits) = _
        rw [stripTrailingZeros_cons]
        have hle' : n' + ((!a && (false || borrow)) || (false && borrow)).toNat ≤ m := by
          cases a <;> cases borrow <;> simp [Nat.bit] at hle ⊢ <;> omega
        rw [ih n' _ hle']
        cases a <;> cases borrow <;>
          simp only [Nat.bit, Bool.toNat, Bool.cond_false, Bool.cond_true,
            Bool.false_bne, Bool.true_bne, Bool.not_true, Bool.not_false, Bool.false_and,
            Bool.true_and, Bool.false_or, Bool.or_false, Bool.and_false,
            Nat.add_zero] at hle ⊢
        · have hsub : 2 * m - 2 * n' = 2 * (m - n') := by omega
          rw [hsub]
          by_cases h0 : m - n' = 0
          · simp [h0]
          · have hnil : (m - n').bits ≠ [] := fun h => h0 (Nat.bits_eq_nil_iff.mp h)
            rw [ite_eq_right (by simp [hnil]), Nat.bit0_bits _ h0]
        · have hsub : 2 * m - (2 * n' + 1) = 2 * (m - (n' + 1)) + 1 := by omega
          rw [hsub, Nat.bit1_bits, ite_eq_right (by simp)]
        · have hsub : 2 * m + 1 - 2 * n' = 2 * (m - n') + 1 := by omega
          rw [hsub, Nat.bit1_bits, ite_eq_right (by simp)]
        · have hsub : 2 * m + 1 - (2 * n' + 1) = 2 * (m - n') := by omega
          rw [hsub]
          by_cases h0 : m - n' = 0
          · simp [h0]
          · have hnil : (m - n').bits ≠ [] := fun h => h0 (Nat.bits_eq_nil_iff.mp h)
            rw [ite_eq_right (by simp [hnil]), Nat.bit0_bits _ h0]
    · rw [Nat.bit1_bits, Nat.bits_append_bit m a hm, ZipTransducer.run_cons_cons]
      change stripTrailingZeros ((a ^^ (true ^^ borrow)) ::
        subZip.run ((!a && (true || borrow)) || (true && borrow)) m.bits n'.bits) = _
      rw [stripTrailingZeros_cons]
      have hle' : n' + ((!a && (true || borrow)) || (true && borrow)).toNat ≤ m := by
        cases a <;> cases borrow <;> simp [Nat.bit] at hle ⊢ <;> omega
      rw [ih n' _ hle']
      cases a <;> cases borrow <;> simp only [Nat.bit, Bool.toNat, Bool.cond_false, Bool.cond_true,
        Bool.false_bne, Bool.true_bne, Bool.not_true, Bool.not_false, Bool.false_and,
        Bool.true_and, Bool.false_or, Bool.true_or, Bool.or_false, Bool.and_false,
        Nat.add_zero] at hle ⊢
      · have hsub : 2 * m - (2 * n' + 1) = 2 * (m - (n' + 1)) + 1 := by omega
        rw [hsub, Nat.bit1_bits, ite_eq_right (by simp)]
      · have hsub : 2 * m - (2 * n' + 1 + 1) = 2 * (m - (n' + 1)) := by omega
        rw [hsub]
        by_cases h0 : m - (n' + 1) = 0
        · simp [h0]
        · have hnil : (m - (n' + 1)).bits ≠ [] := fun h => h0 (Nat.bits_eq_nil_iff.mp h)
          rw [ite_eq_right (by simp [hnil]), Nat.bit0_bits _ h0]
      · have hsub : 2 * m + 1 - (2 * n' + 1) = 2 * (m - n') := by omega
        rw [hsub]
        by_cases h0 : m - n' = 0
        · simp [h0]
        · have hnil : (m - n').bits ≠ [] := fun h => h0 (Nat.bits_eq_nil_iff.mp h)
          rw [ite_eq_right (by simp [hnil]), Nat.bit0_bits _ h0]
      · have hsub : 2 * m + 1 - (2 * n' + 1 + 1) = 2 * (m - (n' + 1)) + 1 := by omega
        rw [hsub, Nat.bit1_bits, ite_eq_right (by simp)]

/-- Saturating subtraction `a - b` on binary naturals in linear time (`1 1`). -/
theorem cid_natSub :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 - p.2)
      (encPair encNat encNat) encNat 1 1 := by
  have hraw : ComputableInDegree (fun p : ℕ × ℕ => subZip.run false p.1.bits p.2.bits)
      (encPair encNat encNat) encBits 1 1 :=
    subZip.computableInDegree fun _ => rfl
  have hstrip : ComputableInDegree
      (fun p : ℕ × ℕ => stripTrailingZeros (subZip.run false p.1.bits p.2.bits))
      (encPair encNat encNat) encBits 1 1 :=
    (cid_stripTrailingZeros.comp hraw).mono
  have hswap : ComputableInDegree (fun p : ℕ × ℕ => (p.2, p.1))
      (encPair encNat encNat) (encPair encNat encNat) 1 1 :=
    ((ComputableInDegree.snd encNat encNat).prod (ComputableInDegree.fst encNat encNat)).mono
  have hleSwap : ComputableInDegree (fun p : ℕ × ℕ => decide (p.2 ≤ p.1))
      (encPair encNat encNat) encBool 1 0 :=
    (cid_natLe.comp hswap).mono
  have hite : ComputableInDegree
      (fun p : ℕ × ℕ => if decide (p.2 ≤ p.1) then
        stripTrailingZeros (subZip.run false p.1.bits p.2.bits) else [])
      (encPair encNat encNat) encBits 1 1 :=
    ComputableInDegree.ite_le hleSwap hstrip (ComputableInDegree.const [])
      (by decide) (by decide)
  exact hite.of_enc_eq fun p => by
    rw [encNat_apply, encBits_apply]
    by_cases hle : p.2 ≤ p.1
    · rw [decide_eq_true hle, ite_eq_left rfl]
      exact (stripTrailingZeros_subZip p.1 p.2 false (by simpa using hle)).symm
    · rw [decide_eq_false hle, ite_eq_right Bool.false_ne_true]
      have h0 : p.1 - p.2 = 0 := by omega
      simp [h0]

/-! ### Linear-Time Bit-Length `ell` via Amortized Binary Counter -/

private inductive LenState
  | read | inc | rewind | emit
  deriving DecidableEq

private instance : Finite LenState :=
  Finite.of_equiv (Fin 4)
    { toFun := fun i => match i.val with
        | 0 => .read | 1 => .inc | 2 => .rewind | _ => .emit
      invFun := fun s => match s with
        | .read => ⟨0, by decide⟩ | .inc => ⟨1, by decide⟩
        | .rewind => ⟨2, by decide⟩ | .emit => ⟨3, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private def lenTMTr (q : LenState) (inp : Option Bool) (w : Fin 1 → Option Bool) :
    Action 1 Bool LenState :=
  match q with
  | .read =>
    match inp with
    | some _ => ⟨1, fun _ => (none, 0), none, some .inc⟩
    | none => ⟨0, fun _ => (none, 0), none, some .emit⟩
  | .inc =>
    match w 0 with
    | some true => ⟨0, fun _ => (some (some false), 1), none, some .inc⟩
    | _ => ⟨0, fun _ => (some (some true), -1), none, some .rewind⟩
  | .rewind =>
    match w 0 with
    | some _ => ⟨0, fun _ => (none, -1), none, some .rewind⟩
    | none => ⟨0, fun _ => (none, 1), none, some .read⟩
  | .emit =>
    match w 0 with
    | some b => ⟨0, fun _ => (none, 1), some b, some .emit⟩
    | none => ⟨0, fun _ => (none, 0), none, none⟩

private def lenTM : MultiTapeTM 1 Bool LenState := MultiTapeTM.ofTr .read lenTMTr

/-- Tape encoding of a bit list at cells `0, 1, ..., l.length - 1` (`none` elsewhere). -/
@[expose] def listTape (l : List Bool) : ℤ → Option Bool :=
  fun z => if h : 0 ≤ z ∧ z.toNat < l.length then some l[z.toNat] else none

theorem listTape_neg (l : List Bool) {z : ℤ} (hz : z < 0) : listTape l z = none := by
  unfold listTape; rw [dite_eq_right (by omega)]

theorem listTape_of_lt (l : List Bool) {j : ℕ} (hj : j < l.length) :
    listTape l (j : ℤ) = some l[j] := by
  unfold listTape
  rw [dite_eq_left ⟨Int.natCast_nonneg j, by simpa using hj⟩]
  rfl

theorem listTape_of_ge (l : List Bool) {j : ℕ} (hj : l.length ≤ j) :
    listTape l (j : ℤ) = none := by
  unfold listTape; rw [dite_eq_right (by omega)]

theorem listTape_update_bit (l : List Bool) {j : ℕ} (hj : j < l.length) (b : Bool) :
    Function.update (listTape l) (j : ℤ) (some b) = listTape (l.set j b) := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz
    rw [Function.update_self, listTape_of_lt (l.set j b) (by simpa using hj), List.getElem_set_self]
  · rw [Function.update_of_ne hz]
    unfold listTape
    by_cases h1 : 0 ≤ z ∧ z.toNat < l.length
    · have h2 : 0 ≤ z ∧ z.toNat < (l.set j b).length := by simpa using h1
      rw [dite_eq_left h1, dite_eq_left h2]
      have hne : j ≠ z.toNat := by omega
      rw [List.getElem_set_ne hne]
    · have h2 : ¬(0 ≤ z ∧ z.toNat < (l.set j b).length) := by simpa using h1
      rw [dite_eq_right h1, dite_eq_right h2]

theorem listTape_append (l : List Bool) (b : Bool) :
    Function.update (listTape l) (l.length : ℤ) (some b) = listTape (l ++ [b]) := by
  funext z
  by_cases hz : z = (l.length : ℤ)
  · subst hz
    rw [Function.update_self, listTape_of_lt (l ++ [b]) (by simp)]
    simp
  · rw [Function.update_of_ne hz]
    unfold listTape
    by_cases h1 : 0 ≤ z ∧ z.toNat < l.length
    · have h2 : 0 ≤ z ∧ z.toNat < (l ++ [b]).length := by simp; omega
      rw [dite_eq_left h1, dite_eq_left h2, List.getElem_append_left h1.2]
    · have h2 : ¬(0 ≤ z ∧ z.toNat < (l ++ [b]).length) := by simp; omega
      rw [dite_eq_right h1, dite_eq_right h2]


private lemma lenTM_rewind {input : List Bool} (ip : Fin (input.length + 2)) (l : List Bool)
    (out : List Bool) (pos : ℕ) (hpos : pos ≤ l.length) :
    let cfg : Cfg 1 Bool LenState input :=
      ⟨some .rewind, ip, fun _ => listTape l, fun _ => (pos : ℤ) - 1, out⟩
    lenTM.runFrom cfg (pos + 1) =
      ⟨some .read, ip, fun _ => listTape l, fun _ => 0, out⟩ ∧
    ∀ u ≤ pos + 1, ((lenTM.runFrom cfg u).workTapePos 0).natAbs ≤ max 1 l.length := by
  induction pos with
  | zero =>
    dsimp only
    have hstep1 : lenTM.step
        ⟨some .rewind, ip, fun _ => listTape l, fun _ => ((0 : ℕ) : ℤ) - 1, out⟩ =
        ⟨some .read, ip, fun _ => listTape l, fun _ => 0, out⟩ := by
      have h0 : listTape l (-1) = none := listTape_neg l (by omega)
      exact cfg_eq_of_step_ofTr rfl
        (act := ⟨0, fun _ => (none, 1), none, some .read⟩)
        (by simp [lenTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
        (fun i => by fin_cases i; rfl)
        (fun i => by fin_cases i; simp [Action.apply]) (by simp [Action.apply])
    refine ⟨by rw [MultiTapeTM.runFrom, Function.iterate_one, hstep1], fun u hu => ?_⟩
    have hu01 : u = 0 ∨ u = 1 := by omega
    rcases hu01 with rfl | rfl
    · simp [MultiTapeTM.runFrom]
    · rw [MultiTapeTM.runFrom, Function.iterate_one, hstep1]; simp
  | succ pos ih =>
    have hlt : pos < l.length := by omega
    have hstep1 : lenTM.step
        ⟨some .rewind, ip, fun _ => listTape l, fun _ => ((pos + 1 : ℕ) : ℤ) - 1, out⟩ =
        ⟨some .rewind, ip, fun _ => listTape l, fun _ => (pos : ℤ) - 1, out⟩ := by
      have h0 : listTape l (pos : ℤ) = some l[pos] := listTape_of_lt l hlt
      exact cfg_eq_of_step_ofTr rfl
        (act := ⟨0, fun _ => (none, -1), none, some .rewind⟩)
        (by simp [lenTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
        (fun i => by fin_cases i; rfl)
        (fun i => by fin_cases i; simp [Action.apply]; omega) (by simp [Action.apply])
    obtain ⟨hrun, hwin⟩ := ih (by omega)
    constructor
    · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
      exact hrun
    · intro u hu
      cases u with
      | zero => simp [MultiTapeTM.runFrom]; omega
      | succ u =>
        rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
        exact hwin u (by omega)

private lemma lenTM_inc {input : List Bool} (ip : Fin (input.length + 2)) (c : ℕ)
    (out : List Bool) :
    let cfg : Cfg 1 Bool LenState input :=
      ⟨some .inc, ip, fun _ => listTape c.bits, fun _ => 0, out⟩
    lenTM.runFrom cfg (2 * trailingOnes c + 2) =
      ⟨some .read, ip, fun _ => listTape (c + 1).bits, fun _ => 0, out⟩ ∧
    ∀ u ≤ 2 * trailingOnes c + 2,
      ((lenTM.runFrom cfg u).workTapePos 0).natAbs ≤ max 1 (c + 1).bits.length := by
  have hgen : ∀ (k : ℕ) (pre suf : List Bool),
      (suf.takeWhile id).length = k →
      let l := pre ++ suf
      let l' := pre ++ List.replicate k false ++ NatSucc.incr true (suf.drop k)
      let cfg : Cfg 1 Bool LenState input :=
        ⟨some .inc, ip, fun _ => listTape l, fun _ => (pre.length : ℤ), out⟩
      lenTM.runFrom cfg (k + 1 + (pre.length + k + 1)) =
        ⟨some .read, ip, fun _ => listTape l', fun _ => 0, out⟩ ∧
      ∀ u ≤ k + 1 + (pre.length + k + 1),
        ((lenTM.runFrom cfg u).workTapePos 0).natAbs ≤ max 1 l'.length := by
    intro k
    induction k with
    | zero =>
      intro pre suf hz
      cases suf with
      | nil =>
        have hl' : pre ++ List.replicate 0 false ++ NatSucc.incr true ([] : List Bool) =
            pre ++ [true] := by simp [NatSucc.incr]
        have hstep1 : lenTM.step
            ⟨some .inc, ip, fun _ => listTape (pre ++ []), fun _ => (pre.length : ℤ), out⟩ =
            ⟨some .rewind, ip, fun _ => listTape (pre ++ [true]),
              fun _ => (pre.length : ℤ) - 1, out⟩ := by
          have h0 : listTape pre (pre.length : ℤ) = none := listTape_of_ge pre le_rfl
          exact cfg_eq_of_step_ofTr rfl
            (act := ⟨0, fun _ => (some (some true), -1), none, some .rewind⟩)
            (by simp [lenTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
            (fun i => by fin_cases i; simpa [Action.apply] using listTape_append pre true)
            (fun i => by fin_cases i; simp [Action.apply]; omega) (by simp [Action.apply])
        obtain ⟨hrew, hwin⟩ := lenTM_rewind ip (pre ++ [true]) out pre.length (by simp)
        dsimp only
        constructor
        · rw [List.drop_zero, hl',
            show 0 + 1 + (pre.length + 0 + 1) = (pre.length + 1) + 1 by omega,
            MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
          exact hrew
        · intro u hu
          rw [List.drop_zero, hl']
          cases u with
          | zero => simp [MultiTapeTM.runFrom]
          | succ u =>
            rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
            exact hwin u (by omega)
      | cons b bs =>
        have hb : b = false := by
          cases b
          · rfl
          · simp [List.takeWhile] at hz
        subst hb
        have hl' : pre ++ List.replicate 0 false ++ NatSucc.incr true (false :: bs) =
            (pre ++ false :: bs).set pre.length true := by
          simp [NatSucc.incr]
        have hstep1 : lenTM.step
            ⟨some .inc, ip, fun _ => listTape (pre ++ false :: bs),
              fun _ => (pre.length : ℤ), out⟩ =
            ⟨some .rewind, ip, fun _ => listTape ((pre ++ false :: bs).set pre.length true),
              fun _ => (pre.length : ℤ) - 1, out⟩ := by
          have hlt : pre.length < (pre ++ false :: bs).length := by simp
          have h0 : listTape (pre ++ false :: bs) (pre.length : ℤ) = some false := by
            simpa using listTape_of_lt (pre ++ false :: bs) hlt
          exact cfg_eq_of_step_ofTr rfl
            (act := ⟨0, fun _ => (some (some true), -1), none, some .rewind⟩)
            (by simp [lenTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
            (fun i => by fin_cases i; simpa [Action.apply] using listTape_update_bit _ hlt true)
            (fun i => by fin_cases i; simp [Action.apply]; omega) (by simp [Action.apply])
        obtain ⟨hrew, hwin⟩ := lenTM_rewind ip ((pre ++ false :: bs).set pre.length true) out
          pre.length (by simp)
        dsimp only
        constructor
        · rw [List.drop_zero, hl',
            show 0 + 1 + (pre.length + 0 + 1) = (pre.length + 1) + 1 by omega,
            MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
          exact hrew
        · intro u hu
          rw [List.drop_zero, hl']
          cases u with
          | zero => simp [MultiTapeTM.runFrom]
          | succ u =>
            rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
            exact hwin u (by omega)
    | succ k ih =>
      intro pre suf hz
      cases suf with
      | nil => simp [List.takeWhile] at hz
      | cons b bs =>
        have hb : b = true := by
          cases b
          · simp [List.takeWhile] at hz
          · rfl
        subst hb
        have hlt : pre.length < (pre ++ true :: bs).length := by simp
        have hset : (pre ++ true :: bs).set pre.length false = (pre ++ [false]) ++ bs := by
          simp
        have hstep1 : lenTM.step
            ⟨some .inc, ip, fun _ => listTape (pre ++ true :: bs),
              fun _ => (pre.length : ℤ), out⟩ =
            ⟨some .inc, ip, fun _ => listTape ((pre ++ [false]) ++ bs),
              fun _ => ((pre ++ [false]).length : ℤ), out⟩ := by
          have h0 : listTape (pre ++ true :: bs) (pre.length : ℤ) = some true := by
            simpa using listTape_of_lt (pre ++ true :: bs) hlt
          exact cfg_eq_of_step_ofTr rfl
            (act := ⟨0, fun _ => (some (some false), 1), none, some .inc⟩)
            (by simp [lenTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
            (fun i => by
              fin_cases i
              simpa [Action.apply, hset] using listTape_update_bit _ hlt false)
            (fun i => by fin_cases i; simp [Action.apply]) (by simp [Action.apply])
        have hz' : (bs.takeWhile id).length = k := by
          simp [List.takeWhile] at hz; omega
        obtain ⟨hrun, hwin⟩ := ih (pre ++ [false]) bs hz'
        have hl'_eq : pre ++ List.replicate (k + 1) false ++
            NatSucc.incr true ((true :: bs).drop (k + 1)) =
            (pre ++ [false]) ++ List.replicate k false ++ NatSucc.incr true (bs.drop k) := by
          simp [List.replicate_succ, List.append_assoc]
        have hsteps : k + 1 + 1 + (pre.length + (k + 1) + 1) =
            (k + 1 + ((pre ++ [false]).length + k + 1)) + 1 := by simp; omega
        dsimp only
        constructor
        · rw [hl'_eq, hsteps, MultiTapeTM.runFrom, Function.iterate_succ_apply,
            ← MultiTapeTM.runFrom, hstep1]
          exact hrun
        · intro u hu
          rw [hl'_eq]
          cases u with
          | zero => simp [MultiTapeTM.runFrom]
          | succ u =>
            rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
            exact hwin u (by simp at hu ⊢; omega)
  have htz : (c.bits.takeWhile id).length = trailingOnes c := by
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      rcases Nat.even_or_odd' c with ⟨m, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [trailingOnes_zero]
        · rw [Nat.bit0_bits m hm.ne', trailingOnes_two_mul]; simp [List.takeWhile]
      · rw [Nat.bit1_bits, trailingOnes_two_mul_add_one]
        simp only [List.takeWhile, id_eq, List.length_cons, ih m (by omega)]
  have hincr : List.replicate (trailingOnes c) false ++
      NatSucc.incr true (c.bits.drop (trailingOnes c)) = (c + 1).bits := by
    clear htz
    rw [NatSucc.bits_succ]
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      rcases Nat.even_or_odd' c with ⟨m, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [trailingOnes_zero, NatSucc.incr]
        · rw [Nat.bit0_bits m hm.ne', trailingOnes_two_mul]; simp [NatSucc.incr]
      · rw [Nat.bit1_bits, trailingOnes_two_mul_add_one, List.replicate_succ, List.drop_succ_cons,
          NatSucc.incr, List.cons_append, ih m (by omega)]
  have hcall := hgen (trailingOnes c) [] c.bits htz
  simp only [List.nil_append, List.length_nil, zero_add, hincr] at hcall
  have hstep_eq : trailingOnes c + 1 + (trailingOnes c + 1) = 2 * trailingOnes c + 2 := by omega
  rwa [hstep_eq] at hcall

private lemma lenTM_emit {input : List Bool} (ip : Fin (input.length + 2)) (l : List Bool)
    (pos : ℕ) (hpos : pos ≤ l.length) (out : List Bool) :
    let cfg : Cfg 1 Bool LenState input :=
      ⟨some .emit, ip, fun _ => listTape l, fun _ => (pos : ℤ), out⟩
    lenTM.runFrom cfg (l.length - pos + 1) =
      ⟨none, ip, fun _ => listTape l, fun _ => (l.length : ℤ), out ++ l.drop pos⟩ ∧
    ∀ u ≤ l.length - pos + 1, ((lenTM.runFrom cfg u).workTapePos 0).natAbs ≤ l.length := by
  have hgen : ∀ d, ∀ pos, pos + d = l.length → ∀ out,
      let cfg : Cfg 1 Bool LenState input :=
        ⟨some .emit, ip, fun _ => listTape l, fun _ => (pos : ℤ), out⟩
      lenTM.runFrom cfg (d + 1) =
        ⟨none, ip, fun _ => listTape l, fun _ => (l.length : ℤ), out ++ l.drop pos⟩ ∧
      ∀ u ≤ d + 1, ((lenTM.runFrom cfg u).workTapePos 0).natAbs ≤ l.length := by
    intro d
    induction d with
    | zero =>
      intro pos hpd out
      have hp : pos = l.length := by omega
      subst hp
      have hstep1 : lenTM.step
          ⟨some .emit, ip, fun _ => listTape l, fun _ => (l.length : ℤ), out⟩ =
          ⟨none, ip, fun _ => listTape l, fun _ => (l.length : ℤ), out⟩ := by
        have h0 : listTape l (l.length : ℤ) = none := listTape_of_ge l le_rfl
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨0, fun _ => (none, 0), none, none⟩)
          (by simp [lenTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
          (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; simp [Action.apply])
          (by simp [Action.apply])
      constructor
      · rw [MultiTapeTM.runFrom, Function.iterate_one, hstep1]; simp
      · intro u hu
        have hu01 : u = 0 ∨ u = 1 := by omega
        rcases hu01 with rfl | rfl
        · simp [MultiTapeTM.runFrom]
        · rw [MultiTapeTM.runFrom, Function.iterate_one, hstep1]; simp
    | succ d ih =>
      intro pos hpd out
      have hlt : pos < l.length := by omega
      have hstep1 : lenTM.step
          ⟨some .emit, ip, fun _ => listTape l, fun _ => (pos : ℤ), out⟩ =
          ⟨some .emit, ip, fun _ => listTape l,
            fun _ => ((pos + 1 : ℕ) : ℤ), out ++ [l[pos]]⟩ := by
        have h0 : listTape l (pos : ℤ) = some l[pos] := listTape_of_lt l hlt
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨0, fun _ => (none, 1), some l[pos], some .emit⟩)
          (by simp [lenTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
          (fun i => by fin_cases i; rfl)
          (fun i => by fin_cases i; simp [Action.apply]) (by simp [Action.apply])
      obtain ⟨hrun, hwin⟩ := ih (pos + 1) (by omega) (out ++ [l[pos]])
      have hdrop : out ++ [l[pos]] ++ l.drop (pos + 1) = out ++ l.drop pos := by
        rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ]
      constructor
      · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1, hrun,
          hdrop]
      · intro u hu
        cases u with
        | zero => simp [MultiTapeTM.runFrom]; omega
        | succ u =>
          rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
          exact hwin u (by omega)
  exact hgen (l.length - pos) pos (by omega) out

/-- Binary bit-length `fun n => n.bits.length` in linear time (`1 1`) via an amortized binary
counter. -/
theorem cid_natBitLen : ComputableInDegree (fun n : ℕ => n.bits.length) encNat encNat 1 1 := by
  have hbits_le : ∀ m : ℕ, m.bits.length ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · have hk : 0 < k := by omega
          rw [Nat.bit0_bits k hk.ne', List.length_cons]; have := ih k (by omega); omega
        · rw [Nat.bit1_bits, List.length_cons]; have := ih k (by omega); omega
  have hts : ComputableInTimeAndSpace (fun n : ℕ => n.bits.length) encNat encNat
      (fun n => 6 * (encNat n).length + 3)
      (fun n => 1 * (2 * ((encNat n).length + 1) + 1)) := by
    refine ⟨1, LenState, inferInstance, lenTM, fun n => ?_⟩
    let w := n.bits
    have hscan : ∀ c (hc : c ≤ w.length),
        let T := ∑ j ∈ range c, (2 * trailingOnes j + 3)
        lenTM.runFrom (lenTM.initCfg w) T =
          ⟨some .read, ⟨1 + c, by omega⟩, fun _ => listTape c.bits, fun _ => 0, []⟩ ∧
        ∀ u ≤ T, ((lenTM.runFrom (lenTM.initCfg w) u).workTapePos 0).natAbs ≤ w.length + 1 := by
      intro c hc
      induction c with
      | zero =>
        refine ⟨?_, fun u hu => by
          simp only [Finset.range_zero, Finset.sum_empty, Nat.le_zero] at hu
          subst hu
          simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init]⟩
        exact Cfg.ext rfl rfl (funext fun i => by
          fin_cases i; funext z; simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init,
            listTape])
          (funext fun i => by fin_cases i; rfl) rfl
      | succ c ih =>
        obtain ⟨hprev, hwin_prev⟩ := ih (by omega)
        have hstep1 : lenTM.step
            (⟨some .read, ⟨1 + c, by omega⟩, fun _ => listTape c.bits, fun _ => 0, []⟩ :
              Cfg 1 Bool LenState w) =
            ⟨some .inc, ⟨1 + (c + 1), by omega⟩, fun _ => listTape c.bits, fun _ => 0, []⟩ := by
          have hin : (⟨some .read, ⟨1 + c, by omega⟩, fun _ => listTape c.bits,
              fun _ => 0, []⟩ : Cfg 1 Bool LenState w).inputSymbol = some (w[c]'(by omega)) :=
            Turing.inputSymbolInner c rfl (by omega)
          exact cfg_eq_of_step_ofTr rfl
            (act := ⟨1, fun _ => (none, 0), none, some .inc⟩)
            (by simp [lenTMTr, hin]) rfl
            (by ext; simp [Action.apply, moveInputPos]; split_ifs <;> simp <;> omega)
            (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; simp [Action.apply])
            (by simp [Action.apply])
        obtain ⟨hinc, hwin_inc⟩ := lenTM_inc (input := w) ⟨1 + (c + 1), by omega⟩ c []
        have hlen_le : (c + 1).bits.length ≤ w.length :=
          (hbits_le (c + 1)).trans hc
        set T0 := ∑ j ∈ range c, (2 * trailingOnes j + 3)
        have hsum : ∑ j ∈ range (c + 1), (2 * trailingOnes j + 3) =
            T0 + 1 + (2 * trailingOnes c + 2) := by
          rw [Finset.sum_range_succ]; omega
        constructor
        · rw [hsum, runFrom_add_one_add, hprev, hstep1, hinc]
        · intro u hu
          rw [hsum] at hu
          by_cases hu1 : u ≤ T0
          · exact hwin_prev u hu1
          · have hsplit : u = T0 + 1 + (u - T0 - 1) := by omega
            rw [hsplit, runFrom_add_one_add, hprev, hstep1]
            exact (hwin_inc (u - T0 - 1) (by omega)).trans (by omega)
    obtain ⟨hdone, hwin1⟩ := hscan w.length le_rfl
    set T1 := ∑ j ∈ range w.length, (2 * trailingOnes j + 3)
    have hstepE : lenTM.step
        (⟨some .read, ⟨1 + w.length, by omega⟩, fun _ => listTape w.length.bits,
          fun _ => 0, []⟩ : Cfg 1 Bool LenState w) =
        ⟨some .emit, ⟨1 + w.length, by omega⟩, fun _ => listTape w.length.bits,
          fun _ => 0, []⟩ := by
      have hin : (⟨some .read, ⟨1 + w.length, by omega⟩, fun _ => listTape w.length.bits,
          fun _ => 0, []⟩ : Cfg 1 Bool LenState w).inputSymbol = none :=
        Turing.inputSymbol_eq_none_of_boundary (Or.inr (show 1 + w.length = w.length + 1 by omega))
      exact cfg_eq_of_step_ofTr rfl
        (act := ⟨0, fun _ => (none, 0), none, some .emit⟩)
        (by simp [lenTMTr, hin]) rfl (by simp [Action.apply])
        (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; simp [Action.apply])
        (by simp [Action.apply])
    obtain ⟨hemit, hwin2⟩ := lenTM_emit (input := w) ⟨1 + w.length, by omega⟩
      w.length.bits 0 (Nat.zero_le _) []
    simp only [Nat.sub_zero, List.nil_append, List.drop_zero, Nat.cast_zero] at hemit hwin2
    have hT1_le : T1 ≤ 5 * w.length := by
      have h1 := sum_trailingOnes_le w.length
      have h2 : T1 = 2 * (∑ j ∈ range w.length, trailingOnes j) + 3 * w.length := by
        dsimp only [T1]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_comm w.length 3]
      omega
    have hwl : w.length.bits.length ≤ w.length := hbits_le _
    set T := T1 + 1 + (w.length.bits.length + 1)
    refine computesInTimeAndSpace_of_runFrom (T := T) (S := w.length + 1) ?_ ?_ ?_ ?_
    · change T ≤ 6 * w.length + 3; omega
    · change (lenTM.runFrom (lenTM.initCfg w) (T1 + 1 + (w.length.bits.length + 1))).state = none
      rw [runFrom_add_one_add, hdone, hstepE, hemit]
    · change (lenTM.runFrom (lenTM.initCfg w) (T1 + 1 + (w.length.bits.length + 1))).output =
        n.bits.length.bits
      rw [runFrom_add_one_add, hdone, hstepE, hemit]
    · intro u hu i
      fin_cases i
      change ((lenTM.runFrom (lenTM.initCfg w) u).workTapePos 0).natAbs ≤ w.length + 1
      by_cases hu1 : u ≤ T1
      · exact hwin1 u hu1
      · have hsplit : u = T1 + 1 + (u - T1 - 1) := by omega
        rw [hsplit, runFrom_add_one_add, hdone, hstepE]
        exact (hwin2 (u - T1 - 1) (by omega)).trans (by omega)
  exact ComputableInDegree.of_bounds ⟨9, fun n => by simp only [pow_one]; omega⟩
    ⟨5, fun n => by simp only [pow_one]; omega⟩ hts

end Cslib
