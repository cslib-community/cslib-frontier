/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedDescentTour
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowReads
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms

/-!
# The start test of the capped descent, by port

The tour of the capped move of a row starts its descent at a port `i` of the source cursor `x`
only if the port is exposed (`capAdmits`): its final position `y` exists and the exposure test
holds for the entry of the final row at `y` and the rank of the final row at `x`. As stated, the
test needs `x` and `y` at once, so a program would hold one of them, a value of `Θ(log P)` bits,
across the deep computation of the other. This file states the test **by port**, at the source
cursor alone: the entry at `y` is the first signal at the endpoint of the retained ordinal `i`,
read at `x` (`entryOperandRead`), which is zero when `i` has no position, and the threshold of
the test is positive, so that a port without a position fails it.

## Main results

* `capAdmits_eq_read`: the start test equals the test by port on the reads at the source cursor.
* `entry_admits_iff`, `rank_admits_iff`: the thresholds of the exposure test on the integers of
  the codes of the digits through the place of the prefix.
* `startDecide_triple`, `startLoop_runs`, `startScan_triple`: the thresholds, the loop over the
  places of the two digit procedures, and the scan with the saved place and port registers.
* `startTest_triple`: the start test as a procedure (`startTestBody`) on two digit procedures.
* `startTest_capAdmits`: with the entry operand and final rank procedures of the row-call
  interface (`EntryOperandProc`, `FinalRankProc`), the procedure computes `capAdmits`.

## Space

The procedure keeps the port, two numbers below `2 ^ (precision + 5)`, and the saved place and
port registers: `O(1)` bits, as `precision` is a constant. Its budget is that of the digit
procedures at the budget of the root row, `α * M + c₀`, plus `D * (precision + 1)` and a
constant: no term depends on the rank of the row, and no endpoint is held.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib Cslib.SignedDigitStream NormalizedMoments
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

variable {P : ℕ} [Fact P.Prime]

section ByPort

variable (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin precision : ℕ)

open Classical in
/-- **The start test by port.** The start test of the exposed ports of a row admits the port `i`
at the cursor `x` exactly when `i < N`, the cursor is a source of the row, `i` is below the
capacity of the first group, and the exposure test holds for the prefixes of the entry operand of
`i` and of the final rank, both read at `x`. -/
theorem capAdmits_eq_read (r : DescentRow P) (x i : ℕ) :
    capAdmits read p N ζBits ηBits c margin precision r x i = decide (i < N ∧
      r.task.frame.X (copyBase P concreteParams) r.env (x : ZMod P) ∧
      i < compatibleCapacity concreteParams.K 1 0 ∧
      CorrectionAdmits concreteParams.θ
        ((2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun t =>
          (entryOperandRead P read p N ζBits ηBits c margin (r.call i) (x : ZMod P).val t).val)
          precision)
        ((2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun t =>
          (finalRankRead P read p N ζBits ηBits c margin (r.call i) (x : ZMod P).val t).val)
          precision)) := by
  rw [capAdmits, decide_eq_decide]
  simp only [capExposed, PortSystem.Exposed, DescentRow.call]
  rw [← encodedRank_eq_finalRankRead read p N ζBits ηBits c margin precision r.task r.budget
    r.env i (x : ZMod P)]
  constructor
  · rintro ⟨hi, y, hcut, -, hadm⟩
    unfold capCut at hcut
    split_ifs at hcut with hc
    refine ⟨hi, hc.1, hc.2, ?_⟩
    rwa [← encodedEntry_eq_entryOperandRead read p N ζBits ηBits c margin precision r.task
      r.budget r.env i _ y hcut]
  · rintro ⟨hi, hX, hc, hadm⟩
    cases hp : encodedPos read p N ζBits ηBits c margin r.task r.budget r.env (x : ZMod P) i with
    | none =>
      exfalso
      simp only [entryOperandRead_ofTask, RetentionInputDigits.firstRankOperand, hp,
        Option.elim_none, zeroDig] at hadm
      have hθ := concreteParams.θ_pos
      have := hadm.1
      simp only [streamPrefix, Int.cast_zero, zero_div, Finset.sum_const_zero, mul_zero] at this
      linarith
    | some y =>
      refine ⟨hi, y, ?_, hX, ?_⟩
      · unfold capCut
        simp only [hX, hc, and_self, ↓reduceIte]
        exact hp
      · rwa [encodedEntry_eq_entryOperandRead read p N ζBits ηBits c margin precision r.task
          r.budget r.env i _ y hp]

end ByPort

/-! ### The thresholds on integers -/

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD

/-- The digits `e 0, …, e (n - 1)` in base two, the first one highest (Horner's rule). -/
def horner (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * horner e n + e n

/-- Horner's rule modulo `m`. -/
private def hornerMod (m : ℕ) (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 * hornerMod m e n + e n) % m

private theorem hornerMod_eq (m : ℕ) (e : ℕ → ℕ) (n : ℕ) : hornerMod m e n = horner e n % m := by
  induction n with
  | zero => simp [hornerMod, horner]
  | succ n ih => rw [hornerMod, horner, ih, Nat.add_mod, Nat.mul_mod, Nat.mod_mod,
      ← Nat.mul_mod, ← Nat.add_mod]

private theorem horner_add_le {e : ℕ → ℕ} (he : ∀ t, e t ≤ 12) (n : ℕ) :
    horner e n + 12 ≤ 12 * 2 ^ n := by
  induction n with
  | zero => simp [horner]
  | succ n ih => have := he n; rw [horner, pow_succ]; omega

/-- The codes of the digits of a signed stream, in base two, are its window shifted by six in
every digit. -/
private theorem horner_code {x : ℕ → ℤ} (hx : IsSignedStream x) (n : ℕ) :
    (horner (fun t => code (x t)) n : ℤ) = windowVal x 0 n + 6 * (2 ^ n - 1) := by
  induction n with
  | zero => simp [horner, windowVal]
  | succ n ih =>
    rw [horner, windowVal, Nat.cast_add, Nat.cast_mul, ih, code_cast (hx n), zero_add, pow_succ]
    push_cast
    ring

/-- The sum of the offsets of `n` codes. -/
abbrev codeOffset (n : ℕ) : ℕ := 6 * (2 ^ n - 1)

private theorem prefix_eq_horner {x : ℕ → ℤ} (hx : IsSignedStream x) (K : ℕ) :
    streamPrefix x K =
      ((horner (fun t => code (x t)) (K + 1) : ℤ) - (codeOffset (K + 1) : ℤ) : ℝ) / 2 ^ K := by
  rw [streamPrefix_eq_intPrefix_div, intPrefix_eq_windowVal, horner_code hx]
  push_cast [codeOffset, Nat.cast_sub (Nat.one_le_two_pow)]
  ring_nf

private theorem θ_concrete : concreteParams.θ = 1 / 2048 := by
  rw [concreteParams, concrete_θ]; norm_num

/-- The entry threshold of the exposure test, on the codes of the digits. -/
theorem entry_admits_iff {x : ℕ → ℤ} (hx : IsSignedStream x) (K E : ℕ) :
    3 * concreteParams.θ / 8 < (2 : ℝ) ^ E * streamPrefix x K ↔
      3 * 2 ^ K + 16384 * 2 ^ E * codeOffset (K + 1) <
        16384 * 2 ^ E * horner (fun t => code (x t)) (K + 1) := by
  rw [prefix_eq_horner hx, θ_concrete]
  set H := horner (fun t => code (x t)) (K + 1)
  set S := codeOffset (K + 1)
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  rw [← mul_div_assoc (2 ^ E : ℝ), lt_div_iff₀ h2, ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) E]

/-- The rank threshold of the exposure test, on the codes of the digits. -/
theorem rank_admits_iff {x : ℕ → ℤ} (hx : IsSignedStream x) (K E : ℕ) :
    (2 : ℝ) ^ E * streamPrefix x K < concreteParams.θ / 200 ↔
      409600 * 2 ^ E * horner (fun t => code (x t)) (K + 1) <
        2 ^ K + 409600 * 2 ^ E * codeOffset (K + 1) := by
  rw [prefix_eq_horner hx, θ_concrete]
  set H := horner (fun t => code (x t)) (K + 1)
  set S := codeOffset (K + 1)
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  rw [← mul_div_assoc (2 ^ E : ℝ), div_lt_iff₀ h2, ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) E]

/-! ### The start test as a procedure -/

/-- One place of the start test: the codes of the entry and rank digits (local registers `1` and
`2`) are added to the numbers in local registers `4` and `5` by Horner's rule modulo `m`. -/
def startStep (m : ℕ) : Stmt :=
  .seq (.assign 4 (.mod (.add (.mul (.const 2) (.reg 4)) (.reg 1)) (.const m)))
    (.assign 5 (.mod (.add (.mul (.const 2) (.reg 5)) (.reg 2)) (.const m)))

/-- The thresholds of the exposure test on the numbers of the codes of the entry and rank
digits through the place `K`, scaled by `2 ^ E` (`entry_admits_iff`, `rank_admits_iff`). -/
def startDecide (K E : ℕ) : Stmt :=
  .ite (.const (3 * 2 ^ K + 16384 * 2 ^ E * codeOffset (K + 1)))
    (.mul (.const (16384 * 2 ^ E)) (.reg 4))
    (.ite (.mul (.const (409600 * 2 ^ E)) (.reg 5))
      (.const (2 ^ K + 409600 * 2 ^ E * codeOffset (K + 1)))
      (.assign 0 (.const 1)) (.assign 0 (.const 0)))
    (.assign 0 (.const 0))

/-- The scan of the start test, with the port in local register `6`: save the place and port
registers, put the port in the port register, scan the places `0, …, K` of the entry and rank
digit procedures, restore the registers and apply the thresholds. -/
def startScan (pl entry rank port K E : ℕ) : Stmt :=
  .seq (.assign 1 (.const 0)) <| .seq (.load 7 pl) <| .seq (.load 8 port) <|
  .seq (.store port (.reg 6)) <| .seq (.store pl (.const 0)) <|
  .seq (.assign 3 (.const (K + 1))) <|
  .seq (scanLoop pl entry rank (startStep (2 ^ (K + 5)))) <|
  .seq (.store pl (.reg 7)) <| .seq (.store port (.reg 8)) (startDecide K E)

/-- **The start test by port, as a procedure.** Called with a port `i`, it asks the source test
`src`, compares `i` with `bound`, and scans the entry operand of `i` and the final rank at the
cursor, both through the place `K`, with the thresholds of the exposure test scaled by `2 ^ E`.
It holds the port, two numbers below `2 ^ (K + 5)` and the saved place and port registers; the
endpoint of `i` is never a value of the procedure. -/
def startTestBody (src entry rank pl port bound K E : ℕ) : Stmt :=
  .seq (.assign 6 (.reg 0)) <| .seq (.assign 0 (.const 0)) <| .seq (.call 1 src []) <|
  .ite (.reg 1) (.const 1) (.assign 0 (.const 0)) <|
  .ite (.reg 6) (.const bound) (startScan pl entry rank port K E) (.assign 0 (.const 0))

/-- The state of the scan: Horner's rule modulo `m` on the first two registers. -/
private def startFold (m : ℕ) (_ c₁ c₂ : ℕ) (st : List ℕ) : List ℕ :=
  (2 * st.getD 0 0 + c₁) % m :: (2 * st.getD 1 0 + c₂) % m :: st.drop 2

private theorem scanFold_startFold (m : ℕ) (e₁ e₂ : ℕ → ℕ) (u v w : ℕ) (n : ℕ) :
    scanFold (startFold m) e₁ e₂ 0 n [0, 0, u, v, w] =
      [hornerMod m e₁ n, hornerMod m e₂ n, u, v, w] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scanFold_succ', ih, zero_add]; rfl

section Proc

attribute [local simp] List.getD_cons_zero List.getD_cons_succ

variable {Q : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The thresholds of the start test.** With the numbers `a` and `b` in local registers `4` and
`5`, `startDecide K E` writes into local register `0` whether `a` passes the entry threshold and
`b` the rank threshold (`entry_admits_iff`, `rank_admits_iff`), and keeps the global registers. -/
theorem startDecide_triple {K E s a b : ℕ} {g r : List ℕ} (hW : 9 * (2 * s + 1) ≤ W)
    (hg : width g ≤ G) (hr : Small 9 s r) (hs : 0 < s) (h4 : r.getD 4 0 = a)
    (h5 : r.getD 5 0 = b) {n : ℕ} :
    Q.Triple w W G n (· = (g, r)) (startDecide K E) (· = (g, write r 0
      (if 3 * 2 ^ K + 16384 * 2 ^ E * codeOffset (K + 1) < 16384 * 2 ^ E * a ∧
        409600 * 2 ^ E * b < 2 ^ K + 409600 * 2 ^ E * codeOffset (K + 1) then 1 else 0))) := by
  have h1 : (Expr.const 1).eval r < 2 ^ s := Nat.one_lt_two_pow_iff.mpr hs.ne'
  have h0 : (Expr.const 0).eval r < 2 ^ s := Nat.two_pow_pos s
  unfold startDecide
  by_cases he : 3 * 2 ^ K + 16384 * 2 ^ E * codeOffset (K + 1) < 16384 * 2 ^ E * a
  · refine Triple.ite_of_lt (by simpa [Expr.eval, h4] using he) ?_
    by_cases hk : 409600 * 2 ^ E * b < 2 ^ K + 409600 * 2 ^ E * codeOffset (K + 1)
    · exact Triple.ite_of_lt (by simpa [Expr.eval, h5] using hk)
        (Triple.assign_of_small hW hg hr (by omega) h1 fun _ => by simp [he, hk, Expr.eval])
    · exact Triple.ite_of_ge (by simpa [Expr.eval, h5] using hk)
        (Triple.assign_of_small hW hg hr (by omega) h0 fun _ => by simp [hk, Expr.eval])
  · exact Triple.ite_of_ge (by simpa [Expr.eval, h4] using he)
      (Triple.assign_of_small hW hg hr (by omega) h0 fun _ => by simp [he, Expr.eval])

/-- **The loop of the start test.** On the digits of the signed streams `x g₁` and `y g₁`, the scan
of the places `0, …, K` with the step `startStep` ends with the numbers of the codes of both
prefixes (Horner's rule) in local registers `4` and `5`, below `2 ^ (K + 5)`, and the other local
registers as they were. -/
theorem startLoop_runs {entry rank pl K J D b : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} (he : DigitProc Q w W G pl entry Ok x J D b)
    (hr : DigitProc Q w W G pl rank Ok y J D b) (hD : 2 ≤ D) (hKJ : K + 1 ≤ J) {g₁ : List ℕ}
    (hOk : Ok g₁) (hx : IsSignedStream (x g₁)) (hy : IsSignedStream (y g₁)) {i p₀ o₀ nA s : ℕ}
    (hs : K + 5 ≤ s) (hi : i < 2 ^ s) (hp₀ : p₀ < 2 ^ s) (ho₀ : o₀ < 2 ^ s) (hJs : J < 2 ^ s)
    (hW : 9 * (2 * s + 1) ≤ W) (hnS : D * (K + 1) + b + 5 * (2 * s + 1) + 13 ≤ nA) :
    Q.Runs w W G (scanLoop pl entry rank (startStep (2 ^ (K + 5))))
      (write g₁ pl 0, [0, 0, 0, K + 1, 0, 0, i, p₀, o₀]) nA
      (write g₁ pl (K + 1), [0, 0, 0, 0, horner (fun t => code (x g₁ t)) (K + 1),
        horner (fun t => code (y g₁ t)) (K + 1), i, p₀, o₀]) := by
  set m := 2 ^ (K + 5)
  have hms : m ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hm32 : 32 ≤ m := by
    have : 2 ^ 5 ≤ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hfit {g' : List ℕ} (hg' : width g' ≤ G) {r : List ℕ} (hl : r.length ≤ 9)
      (hr : ∀ v ∈ r, v < 2 ^ s) : Fits W G (g', r) := ⟨hg', (Small.width_le ⟨hl, hr⟩).trans hW⟩
  have h12 : 12 * 2 ^ (K + 1) < m := by simp only [m, pow_succ]; have := Nat.two_pow_pos K; omega
  have hHe := horner_add_le (e := fun t => code (x g₁ t)) (fun t => code_le (hx t)) (K + 1)
  have hHr := horner_add_le (e := fun t => code (y g₁ t)) (fun t => code_le (hy t)) (K + 1)
  have hscan := scanLoop_runs (Inv := fun st => st.length = 5 ∧ ∀ v ∈ st, v < 2 ^ s)
    (f := startFold m) (step := startStep m) (Ws := 5 * (2 * s + 1)) (N := nA) (n := K + 1)
    he hr hD hOk hx hy
    (fun a c₁ c₂ r st hst ha hc₁ hc₂ hr' => (Small.width_le (c := 9) ⟨by simp [hst.1], by
        simp only [List.forall_mem_cons]
        exact ⟨by omega, by omega, by omega, by omega, hst.2⟩⟩).trans hW)
    (fun st hst => Small.width_le ⟨by rw [hst.1], hst.2⟩)
    (fun _ c₁ c₂ st _ _ hst => ⟨by simp [startFold, hst.1], by
      simp only [startFold, List.forall_mem_cons]
      exact ⟨by have := Nat.mod_lt (2 * st.getD 0 0 + c₁) (show 0 < m by omega); omega,
        by have := Nat.mod_lt (2 * st.getD 1 0 + c₂) (show 0 < m by omega); omega,
        fun v hv => hst.2 v (List.mem_of_mem_drop hv)⟩⟩)
    (fun j c₁ c₂ r st n hj hst hc₁ hc₂ hr' => by
      obtain ⟨hl, hv⟩ := hst
      rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hl
      · simp at hl
      have hrest : rest.length = 3 := by simpa using hl
      have hvr : ∀ v ∈ rest, v < 2 ^ s := fun v h => hv v (by simp [h])
      have ha := hv a (by simp)
      have hb := hv b (by simp)
      have hfr {a' b' : ℕ} (ha' : a' < 2 ^ s) (hb' : b' < 2 ^ s) :
          Fits W G (write g₁ pl j, 0 :: c₁ :: c₂ :: r :: a' :: b' :: rest) :=
        hfit (he.width_write_le hOk hj.le) (by simp [hrest]) (by
          simp only [List.forall_mem_cons]
          exact ⟨by omega, by omega, by omega, by omega, ha', hb', hvr⟩)
      have h₁ := Nat.mod_lt (2 * a + c₁) (show 0 < m by omega)
      have h₂ := Nat.mod_lt (2 * b + c₂) (show 0 < m by omega)
      have hA₁ : (2 * a + c₁) % m < 2 ^ s := by omega
      have hA₂ : (2 * b + c₂) % m < 2 ^ s := by omega
      refine .seq (x₁ := (write g₁ pl j, 0 :: c₁ :: c₂ :: r :: (2 * a + c₁) % m :: b :: rest))
        (runs_of_end_eq (.assign (hfr ha hb) ?_) ?_)
        (runs_of_end_eq (.assign (hfr hA₁ hb) ?_) ?_)
      all_goals simp only [write, Expr.eval, startFold, List.getD_cons_succ, List.getD_cons_zero,
        List.headD_cons, List.tail_cons, List.drop_succ_cons, List.drop_zero]
      exacts [hfr hA₁ hb, hfr hA₁ hA₂]) (j := 0) (st := [0, 0, i, p₀, o₀]) (by omega)
    ⟨rfl, by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, hi, hp₀, ho₀, by simp⟩⟩
    (by rw [zero_add]; omega)
  rw [scanFold_startFold, hornerMod_eq, hornerMod_eq, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hscan
  simpa using hscan

/-- **The scan of the start test.** Let `entry` and `rank` answer the digits of the signed streams
`x` and `y` at the global registers `g` with the port `i` in the register `port`. Started with the
source bit `1` in local register `1` and the port in local register `6`, `startScan` writes the
port, scans the places `0, …, K` of both procedures, restores the place and port registers, and
returns whether the prefixes of `x` and `y` through the place `K`, scaled by `2 ^ E`, pass the
thresholds of the exposure test. Its budget is `D * (K + 1) + b` and a constant. -/
theorem startScan_triple {entry rank pl port K E J D b : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} (he : DigitProc Q w W G pl entry Ok x J D b)
    (hr : DigitProc Q w W G pl rank Ok y J D b) (hD : 2 ≤ D) (hKJ : K + 1 ≤ J)
    (hpp : pl ≠ port) {g : List ℕ} (hpl : pl < g.length) (hport : port < g.length) {i nA s : ℕ}
    (hOk : Ok (write g port i)) (hx : IsSignedStream (x (write g port i)))
    (hy : IsSignedStream (y (write g port i)))
    (hs : K + 5 ≤ s) (hi : i < 2 ^ s) (hp₀ : g.getD pl 0 < 2 ^ s) (ho₀ : g.getD port 0 < 2 ^ s)
    (hJs : J < 2 ^ s) (hW : 9 * (2 * s + 1) ≤ W) (hg : width g ≤ G)
    (hg₁ : width (write g port i) ≤ G)
    (hnS : D * (K + 1) + b + 5 * (2 * s + 1) + 13 ≤ nA) :
    Q.Triple w W G nA (· = (g, [0, 1, 0, 0, 0, 0, i])) (startScan pl entry rank port K E)
      fun z => z.1 = g ∧ z.2.getD 0 0 = if
        3 * 2 ^ K + 16384 * 2 ^ E * codeOffset (K + 1) <
          16384 * 2 ^ E * horner (fun t => code (x (write g port i) t)) (K + 1) ∧
        409600 * 2 ^ E * horner (fun t => code (y (write g port i) t)) (K + 1) <
          2 ^ K + 409600 * 2 ^ E * codeOffset (K + 1) then 1 else 0 := by
  rintro _ rfl
  set g₁ := write g port i with hg₁def
  obtain ⟨p₀, hp₀e⟩ : ∃ v, g.getD pl 0 = v := ⟨_, rfl⟩
  obtain ⟨o₀, ho₀e⟩ : ∃ v, g.getD port 0 = v := ⟨_, rfl⟩
  rw [hp₀e] at hp₀
  rw [ho₀e] at ho₀
  have hfit {g' : List ℕ} (hg' : width g' ≤ G) {r : List ℕ} (hl : r.length ≤ 9)
      (hr : ∀ v ∈ r, v < 2 ^ s) : Fits W G (g', r) := ⟨hg', (Small.width_le ⟨hl, hr⟩).trans hW⟩
  have hg₁pl : g₁.getD pl 0 = p₀ := (getD_write_ne hpp).trans hp₀e
  have hback₁ : write (write g₁ pl (K + 1)) pl p₀ = g₁ := by
    rw [write_write, ← hg₁pl, write_getD_self (by rw [length_write_of_lt hport]; exact hpl)]
  have hback : write g₁ port o₀ = g := by
    rw [hg₁def, write_write, ← ho₀e, write_getD_self hport]
  set He := horner (fun t => code (x g₁ t)) (K + 1)
  set Hr := horner (fun t => code (y g₁ t)) (K + 1)
  have hm : 2 ^ (K + 5) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have h12 : 12 * 2 ^ (K + 1) < 2 ^ (K + 5) := by
    simp only [pow_succ]; have := Nat.two_pow_pos K; omega
  have hHe := horner_add_le (e := fun t => code (x g₁ t)) (fun t => code_le (hx t)) (K + 1)
  have hHr := horner_add_le (e := fun t => code (y g₁ t)) (fun t => code_le (hy t)) (K + 1)
  have hscan := startLoop_runs he hr hD hKJ hOk hx hy hs hi hp₀ ho₀ hJs hW hnS
  have hgl : ∀ v ∈ [0, 0, 0, 0, 0, 0, i, p₀, o₀], v < 2 ^ s := by bound_entries
  have hg0 : width (write g₁ pl 0) ≤ G := he.width_write_le hOk (by omega)
  have hgK : width (write g₁ pl (K + 1)) ≤ G := he.width_write_le hOk (by omega)
  set L4 := [0, 0, 0, 0, He, Hr, i, p₀, o₀] with hL4
  have hL4b : ∀ v ∈ [0, 0, 0, 0, He, Hr, i, p₀, o₀], v < 2 ^ s := by bound_entries
  obtain ⟨z, hz, hze⟩ := startDecide_triple (Q := Q) (w := w) (K := K) (E := E) (n := nA) hW hg
    (r := L4) ⟨by simp [hL4], hL4b⟩ (by omega) rfl rfl _ rfl
  refine ⟨z, ?_, by rw [hze], by rw [hze]; simp [hL4, write]⟩
  unfold startScan
  refine .seq (x₁ := (g, [0, 0, 0, 0, 0, 0, i]))
    (runs_of_end_eq (.assign (hfit hg (by simp) (by bound_entries)) ?_) ?_) <|
    .seq (x₁ := (g, [0, 0, 0, 0, 0, 0, i, p₀]))
    (runs_of_end_eq (.load (hfit hg (by simp) (by bound_entries)) ?_) ?_) <|
    .seq (x₁ := (g, [0, 0, 0, 0, 0, 0, i, p₀, o₀]))
    (runs_of_end_eq (.load (hfit hg (by simp) (by bound_entries)) ?_) ?_) <|
    .seq (x₁ := (g₁, [0, 0, 0, 0, 0, 0, i, p₀, o₀]))
    (runs_of_end_eq (.store (hfit hg (by simp) hgl) ?_) ?_) <|
    .seq (x₁ := (write g₁ pl 0, [0, 0, 0, 0, 0, 0, i, p₀, o₀]))
    (runs_of_end_eq (.store (hfit hg₁ (by simp) hgl) ?_) ?_) <|
    .seq (x₁ := (write g₁ pl 0, [0, 0, 0, K + 1, 0, 0, i, p₀, o₀]))
    (runs_of_end_eq (.assign (hfit hg0 (by simp) hgl) ?_) ?_) <|
    .seq hscan <|
    .seq (x₁ := (g₁, L4)) (runs_of_end_eq (.store (hfit hgK (by simp [hL4]) hL4b) ?_) ?_) <|
    .seq (x₁ := (g, L4)) (runs_of_end_eq (.store (hfit hg₁ (by simp [hL4]) hL4b) ?_) ?_) hz
  all_goals simp only [write, List.headD_cons, List.tail_cons, List.tail_nil,
    Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hL4, hp₀e, ho₀e]
  all_goals (try rw [hback₁]); (try rw [hback])
  all_goals first
    | rfl
    | exact hfit hg (by simp) (by bound_entries)
    | exact hfit hg₁ (by simp) (by bound_entries)
    | exact hfit hg0 (by simp) (by bound_entries)

/-- **The start test procedure.** Let `entry` and `rank` answer the digits of the signed streams
`x` and `y` (`Turing.CounterProgram.WithCalls.Digits.DigitProc`) at the global registers `g` with
the port `i` in the register `port`, and let `src` return the bit `xb ≤ 1` and keep the global
registers. Then the start test, called with `i`, returns `1` exactly when `xb = 1`, `i < bound`,
and the prefixes of `x` and `y` through the place `K`, scaled by `2 ^ E`, pass the thresholds of
the exposure test; it restores the global registers. Its budget is that of `src` plus its frame,
and that of the scan: `D * (K + 1) + b` and a constant. -/
theorem startTest_triple {src entry rank pl port bound K E J D b : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} (he : DigitProc Q w W G pl entry Ok x J D b)
    (hr : DigitProc Q w W G pl rank Ok y J D b) (hD : 2 ≤ D) (hKJ : K + 1 ≤ J)
    (hpp : pl ≠ port) {g : List ℕ} (hpl : pl < g.length) (hport : port < g.length)
    {i xb nX nA s : ℕ} (hxb : xb ≤ 1)
    (hsrc : Q.Triple w W G nX (· = (g, [])) (Q.body src)
      fun z => z.1 = g ∧ z.2.getD 0 0 = xb)
    (hOk : Ok (write g port i)) (hx : IsSignedStream (x (write g port i)))
    (hy : IsSignedStream (y (write g port i)))
    (hs : K + 5 ≤ s) (hi : i < 2 ^ s) (hp₀ : g.getD pl 0 < 2 ^ s) (ho₀ : g.getD port 0 < 2 ^ s)
    (hJs : J < 2 ^ s) (hW : 9 * (2 * s + 1) ≤ W) (hg : width g ≤ G)
    (hg₁ : width (write g port i) ≤ G)
    (hnX : width [0, 0, 0, 0, 0, 0, i] + 1 + nX ≤ nA)
    (hnS : D * (K + 1) + b + 5 * (2 * s + 1) + 13 ≤ nA) :
    Q.Triple w W G nA (· = (g, [i])) (startTestBody src entry rank pl port bound K E) fun z =>
      z.1 = g ∧ z.2.getD 0 0 = if xb = 1 ∧ i < bound ∧
        3 * 2 ^ K + 16384 * 2 ^ E * codeOffset (K + 1) <
          16384 * 2 ^ E * horner (fun t => code (x (write g port i) t)) (K + 1) ∧
        409600 * 2 ^ E * horner (fun t => code (y (write g port i) t)) (K + 1) <
          2 ^ K + 409600 * 2 ^ E * codeOffset (K + 1) then 1 else 0 := by
  rintro _ rfl
  have hfit {r : List ℕ} (hl : r.length ≤ 9) (hr : ∀ v ∈ r, v < 2 ^ s) : Fits W G (g, r) :=
    ⟨hg, (Small.width_le ⟨hl, hr⟩).trans hW⟩
  have h2 : 2 < 2 ^ s := by
    have : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨⟨g₂, r₂⟩, hr₂, hg₂, hv₂⟩ := hsrc _ rfl
  simp only at hg₂ hv₂
  subst g₂
  have hcall : Q.Runs w W G (.call 1 src []) (g, [0, 0, 0, 0, 0, 0, i]) nA
      (g, [0, xb, 0, 0, 0, 0, i]) := by
    have := Runs.call (i := 1) (p := src) (args := []) (n := nA)
      (hfit (r := [0, 0, 0, 0, 0, 0, i]) (by simp) (by bound_entries)) hr₂ (by
        rw [hv₂]; exact hfit (r := [0, xb, 0, 0, 0, 0, i]) (by simp) (by bound_entries)) hnX
    rw [hv₂] at this
    simpa only [write, List.headD_cons, List.tail_cons] using this
  have hset {r r' : List ℕ} {j : ℕ} {e : Expr} (hl : r.length ≤ 9) (hr : ∀ v ∈ r, v < 2 ^ s)
      (hl' : r'.length ≤ 9) (hr' : ∀ v ∈ r', v < 2 ^ s) (h : write r j (e.eval r) = r') :
      Q.Runs w W G (.assign j e) (g, r) nA (g, r') :=
    runs_assign_eq (hfit hl hr) (hfit hl' hr') h
  have hA := hset (j := 6) (e := .reg 0) (r := [i]) (r' := [i, 0, 0, 0, 0, 0, i]) (by simp)
    (by bound_entries) (by simp) (by bound_entries) (by simp [write, Expr.eval])
  have hB := hset (j := 0) (e := .const 0) (r := [i, 0, 0, 0, 0, 0, i])
    (r' := [0, 0, 0, 0, 0, 0, i]) (by simp) (by bound_entries) (by simp) (by bound_entries)
    (by simp [write, Expr.eval])
  have hz (b : ℕ) (hb : b < 2) := hset (j := 0) (e := .const 0) (r := [0, b, 0, 0, 0, 0, i])
    (r' := [0, b, 0, 0, 0, 0, i]) (by simp) (by bound_entries) (by simp) (by bound_entries)
    (by simp [write, Expr.eval])
  unfold startTestBody
  rcases Nat.lt_or_ge xb 1 with h0 | h1
  · obtain rfl : xb = 0 := by omega
    exact ⟨_, .seq hA (.seq hB (.seq hcall (.ite_lt (by simp [Expr.eval]) (hz 0 (by omega))))),
      rfl, by simp [List.getD_cons_zero]⟩
  obtain rfl : xb = 1 := by omega
  rcases Nat.lt_or_ge i bound with hb | hb
  · obtain ⟨z, hzr, hz1, hz2⟩ := startScan_triple (E := E) he hr hD hKJ hpp hpl hport hOk hx hy
      hs hi hp₀ ho₀ hJs hW hg hg₁ hnS _ rfl
    refine ⟨z, .seq hA (.seq hB (.seq hcall (.ite_ge (by simp [Expr.eval])
      (.ite_lt (by simpa [Expr.eval] using hb) hzr)))), hz1, ?_⟩
    rw [hz2]
    simp [hb]
  · exact ⟨_, .seq hA (.seq hB (.seq hcall (.ite_ge (by simp [Expr.eval])
      (.ite_ge (by simpa [Expr.eval] using hb) (hz 1 (by omega)))))), rfl, by
        simp only [List.getD_cons_zero]; split_ifs <;> omega⟩

private theorem ite_and_toNat (a b : Prop) [Decidable a] [Decidable b] :
    (if a ∧ b then 1 else 0) = (decide a && decide b).toNat := by
  by_cases a <;> by_cases b <;> simp [*]

private theorem isSignedStream_dig (f : ℕ → Dig) : IsSignedStream fun t => (f t).val := fun t =>
  abs_le.mpr (f t).property

open Classical in
/-- **The start test of the capped descent, as a procedure.** Let `de` and `dr` be the entry
operand and final rank procedures of W8 (`EntryOperandProc`, `FinalRankProc`), let the global
registers `g` with the port `i` in the port argument register store the call of the root row at
port `i` (`A.call … = root.call i`) and the cursor `x`, and let `src` return the source test of
the root row at `x`. Then `startTestBody`, called with `i`, returns the start test
`capAdmits root x i` of the tour of the capped move, and restores the global registers. The
procedure holds no endpoint: the entry at the endpoint of `i` is read by ordinal at `x`. Its
budget is the source test plus its frame, and `D * (precision + 1) + α * M + c₀` plus a constant
for the scan, at the budget `M` of the root row. -/
theorem startTest_capAdmits {Q : WithCalls} {w : List Bool} {W G pl de dr src : ℕ}
    {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx} {read : DescriptorRead concreteParams.m}
    {p : EstimatorParams} {J D α c₀ N ζBits ηBits c margin precision : ℕ}
    (he : EntryOperandProc P Q w W G pl de Ok Y A read p J D α c₀ N ζBits ηBits c margin)
    (hr : FinalRankProc P Q w W G pl dr Ok Y A read p J D α c₀ N ζBits ηBits c margin)
    (hD : 2 ≤ D) (hKJ : precision + 1 ≤ J) (hpp : pl ≠ A.port) {g : List ℕ}
    (hpl : pl < g.length) (hport : A.port < g.length) (root : DescentRow P) {x i nX nA s : ℕ}
    (hsrc : Q.Triple w W G nX (· = (g, [])) (Q.body src) fun z => z.1 = g ∧
      z.2.getD 0 0 = (decide (root.task.frame.X (copyBase P concreteParams) root.env
        (x : ZMod P))).toNat)
    (hOk : Ok (write g A.port i))
    (hcall : A.call concreteParams.m Y (write g A.port i) = root.call i)
    (hcur : Y.curAt (write g A.port i) = (x : ZMod P).val)
    (hs : precision + 5 ≤ s) (hi : i < 2 ^ s) (hp₀ : g.getD pl 0 < 2 ^ s)
    (ho₀ : g.getD A.port 0 < 2 ^ s) (hJs : J < 2 ^ s) (hW : 9 * (2 * s + 1) ≤ W)
    (hg : width g ≤ G) (hg₁ : width (write g A.port i) ≤ G)
    (hnX : width [0, 0, 0, 0, 0, 0, i] + 1 + nX ≤ nA)
    (hnS : D * (precision + 1) + (α * root.budget + c₀) + 5 * (2 * s + 1) + 13 ≤ nA) :
    Q.Triple w W G nA (· = (g, [i]))
      (startTestBody src de dr pl A.port (min N (compatibleCapacity concreteParams.K 1 0))
        precision (c + 4 + margin + 3)) fun z =>
      z.1 = g ∧ z.2.getD 0 0 =
        (capAdmits read p N ζBits ηBits c margin precision root x i).toNat := by
  have hM : (write g A.port i).getD A.budget 0 = root.budget := by
    have := congrArg RowCallData.clock hcall
    simpa [RowArgIdx.call, RowCall.ofArgs, DescentRow.call] using this
  refine (startTest_triple (he root.budget) (hr root.budget) hD hKJ hpp hpl hport
    (Bool.toNat_le _) hsrc ⟨hOk, hM⟩ (isSignedStream_dig _) (isSignedStream_dig _) hs hi hp₀ ho₀
    hJs hW hg hg₁ hnX hnS).conseq (fun _ h => h) fun z ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩
  rw [h₂, capAdmits_eq_read, hcall, hcur]
  simp only [CorrectionAdmits, entry_admits_iff (isSignedStream_dig _),
    rank_admits_iff (isSignedStream_dig _)]
  by_cases hX : root.task.frame.X (copyBase P concreteParams) root.env (x : ZMod P) <;>
    by_cases h₁ : i < N <;> by_cases h₂ : i < compatibleCapacity concreteParams.K 1 0 <;>
    simp [hX, h₁, h₂, ite_and_toNat]

end Proc

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
