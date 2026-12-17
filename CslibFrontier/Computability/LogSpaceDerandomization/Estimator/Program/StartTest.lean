/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedDescentTour
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowReads
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTourEdge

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

open Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.SignedDigitStream NormalizedMoments Matrix.FourthRootHierarchyParams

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
      RowAccessClass.correction.Admits concreteParams.θ
        ((2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun t =>
          (entryOperandRead P read p N ζBits ηBits c margin (r.call i) (x : ZMod P).val t).val)
          precision)
        ((2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun t =>
          (finalRankRead P read p N ζBits ηBits c margin (r.call i) (x : ZMod P).val t).val)
          precision)) := by
  rw [capAdmits, decide_eq_decide, DescentRow.call]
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
      simp only [streamPrefix, Int.cast_zero, zero_div, Finset.sum_const_zero, mul_zero,
        RowAccessClass.entryThreshold] at this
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
    RowAccessClass.correction.entryThreshold concreteParams.θ < (2 : ℝ) ^ E * streamPrefix x K ↔
      3 * 2 ^ K + 16384 * 2 ^ E * codeOffset (K + 1) <
        16384 * 2 ^ E * horner (fun t => code (x t)) (K + 1) := by
  rw [prefix_eq_horner hx, RowAccessClass.entryThreshold, θ_concrete]
  set H := horner (fun t => code (x t)) (K + 1)
  set S := codeOffset (K + 1)
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  rw [← mul_div_assoc (2 ^ E : ℝ), lt_div_iff₀ h2, ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) E]

/-- The rank threshold of the exposure test, on the codes of the digits. -/
theorem rank_admits_iff {x : ℕ → ℤ} (hx : IsSignedStream x) (K E : ℕ) :
    (2 : ℝ) ^ E * streamPrefix x K < RowAccessClass.correction.rankThreshold concreteParams.θ ↔
      409600 * 2 ^ E * horner (fun t => code (x t)) (K + 1) <
        2 ^ K + 409600 * 2 ^ E * codeOffset (K + 1) := by
  rw [prefix_eq_horner hx, RowAccessClass.rankThreshold, θ_concrete]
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

private theorem write_getD_self {g : List ℕ} {i : ℕ} (h : i < g.length) :
    write g i (g.getD i 0) = g :=
  Tour.eq_of_getD (Tour.length_write_of_lt h) fun j => by
    rw [getD_write]; split_ifs with e <;> simp [e]

section Proc

variable {Q : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The start test procedure.** Let `entry` and `rank` answer the digits of the signed streams
`x` and `y` (`Turing.CounterProgram.WithCalls.Digits.DigitProc`) at the global registers `g` with
the port `i` in the register `port`, and let `src` return the bit `xb ≤ 1` and keep the global
registers. Then the start test, called with `i`, returns `1` exactly when `xb = 1`, `i < bound`,
and the prefixes of `x` and `y` through the place `K`, scaled by `2 ^ E`, pass the thresholds of
the exposure test; it restores the global registers. Its budget is that of `src` plus its frame,
and that of the scan: `D * (K + 1) + b` and a constant. -/
theorem startTest_triple {src entry rank pl port bound K E J D b : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} (he : DigitProc Q w W G pl entry Ok x J D b)
    (hr : DigitProc Q w W G pl rank Ok y J D b) (hD : 3 ≤ D) (hKJ : K + 1 ≤ J)
    (hpp : pl ≠ port) {g : List ℕ} (hpl : pl < g.length) (hport : port < g.length)
    {i xb nX nA s : ℕ} (hxb : xb ≤ 1)
    (hsrc : Q.Triple w W G nX (· = (g, [])) (Q.body src)
      fun z => z.1 = g ∧ z.2.getD 0 0 = xb)
    (hOk : Ok (write g port i)) (hx : IsSignedStream (x (write g port i)))
    (hy : IsSignedStream (y (write g port i)))
    (hs : K + 5 ≤ s) (hi : i < 2 ^ s) (hp₀ : g.getD pl 0 < 2 ^ s) (ho₀ : g.getD port 0 < 2 ^ s)
    (hJs : J < 2 ^ s) (hW : 9 * (2 * s + 1) ≤ W) (hg : width g ≤ G)
    (hg₁ : width (write g port i) ≤ G) (hG : ∀ j ≤ J, width (write (write g port i) pl j) ≤ G)
    (hnX : width [0, 0, 0, 0, 0, 0, i] + 1 + nX ≤ nA)
    (hnS : D * (K + 1) + b + 5 * (2 * s + 1) + 13 ≤ nA) :
    Q.Triple w W G nA (· = (g, [i])) (startTestBody src entry rank pl port bound K E) fun z =>
      z.1 = g ∧ z.2.getD 0 0 = if xb = 1 ∧ i < bound ∧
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
  set m := 2 ^ (K + 5)
  have hms : m ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hm32 : 32 ≤ m := by
    have : 2 ^ 5 ≤ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hfit {g' : List ℕ} (hg' : width g' ≤ G) {r : List ℕ} (hl : r.length ≤ 9)
      (hr : ∀ v ∈ r, v < 2 ^ s) : Fits W G (g', r) :=
    ⟨hg', (width_le_of_bound hl hr).trans hW⟩
  have hK1s : K + 1 < 2 ^ s := by
    have := Nat.lt_two_pow_self (n := s); omega
  -- the globals
  have hl₁ : g₁.length = g.length := Tour.length_write_of_lt hport
  have hg₁pl : g₁.getD pl 0 = p₀ := (Tour.getD_write_ne hpp).trans hp₀e
  have hback₁ : write (write g₁ pl (0 + (K + 1))) pl p₀ = g₁ := by
    rw [Digits.write_write, ← hg₁pl, write_getD_self (by omega)]
  have hback : write g₁ port o₀ = g := by
    rw [hg₁def, Digits.write_write, ← ho₀e, write_getD_self hport]
  -- the source test
  obtain ⟨⟨g₂, r₂⟩, hr₂, hg₂, hv₂⟩ := hsrc _ rfl
  simp only at hg₂ hv₂
  subst g₂
  have hcall : Q.Runs w W G (.call 1 src []) (g, [0, 0, 0, 0, 0, 0, i]) nA
      (g, [0, xb, 0, 0, 0, 0, i]) := by
    have := Runs.call (i := 1) (p := src) (args := []) (n := nA)
      (hfit hg (r := [0, 0, 0, 0, 0, 0, i]) (by simp) (by bound_entries)) hr₂ (by
        rw [hv₂]; exact hfit hg (r := [0, xb, 0, 0, 0, 0, i]) (by simp) (by bound_entries)) hnX
    rw [hv₂] at this
    simpa only [write, List.headD_cons, List.tail_cons] using this
  -- the scan
  set He := horner (fun t => code (x g₁ t)) (K + 1)
  set Hr := horner (fun t => code (y g₁ t)) (K + 1)
  have hHe : He < m := by
    have := horner_add_le (e := fun t => code (x g₁ t)) (fun t => code_le (hx t)) (K + 1)
    have h16 : 12 * 2 ^ (K + 1) < m := by
      simp only [m, pow_succ]; have := Nat.two_pow_pos K; omega
    omega
  have hHr : Hr < m := by
    have := horner_add_le (e := fun t => code (y g₁ t)) (fun t => code_le (hy t)) (K + 1)
    have h16 : 12 * 2 ^ (K + 1) < m := by
      simp only [m, pow_succ]; have := Nat.two_pow_pos K; omega
    omega
  have hscan := scanLoop_runs (Inv := fun st => st.length = 5 ∧ ∀ v ∈ st, v < 2 ^ s)
    (f := startFold m) (step := startStep m) (Ws := 5 * (2 * s + 1)) (N := nA) (n := K + 1)
    he hr hD hOk hx hy hG
    (fun a c₁ c₂ r st hst ha hc₁ hc₂ hr' => (width_le_of_bound (k := 9)
      (by simp [hst.1]) (by
        simp only [List.forall_mem_cons]
        exact ⟨by omega, by omega, by omega, by omega, hst.2⟩)).trans hW)
    (fun st hst => width_le_of_bound (by rw [hst.1]) hst.2)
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
      have hgj := hG j hj.le
      have hfr {a' b' : ℕ} (ha' : a' < 2 ^ s) (hb' : b' < 2 ^ s) :
          Fits W G (write g₁ pl j, 0 :: c₁ :: c₂ :: r :: a' :: b' :: rest) :=
        hfit hgj (by simp [hrest]) (by
          simp only [List.forall_mem_cons]
          exact ⟨by omega, by omega, by omega, by omega, ha', hb', hvr⟩)
      have h₁ := Nat.mod_lt (2 * a + c₁) (show 0 < m by omega)
      have h₂ := Nat.mod_lt (2 * b + c₂) (show 0 < m by omega)
      have hA₁ : (2 * a + c₁) % m < 2 ^ s := by omega
      have hA₂ : (2 * b + c₂) % m < 2 ^ s := by omega
      refine .seq (x₁ := (write g₁ pl j, 0 :: c₁ :: c₂ :: r :: (2 * a + c₁) % m :: b :: rest))
        (runs_of_end_eq (.assign (hfr ha hb) ?_) ?_)
        (runs_of_end_eq (.assign (hfr hA₁ hb) ?_) ?_)
      · simpa [write, Expr.eval] using hfr hA₁ hb
      · simp [write, Expr.eval]
      · simpa [write, Expr.eval] using hfr hA₁ hA₂
      · simp [write, Expr.eval, startFold]) (j := 0) (st := [0, 0, i, p₀, o₀]) (by omega)
    ⟨rfl, by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, hi, hp₀, ho₀, by simp⟩⟩
    (by rw [zero_add]; omega)
  rw [scanFold_startFold, hornerMod_eq, hornerMod_eq, Nat.mod_eq_of_lt hHe,
    Nat.mod_eq_of_lt hHr] at hscan
  -- the run of the scan branch
  have hgl : ∀ v ∈ [0, 0, 0, 0, 0, 0, i, p₀, o₀], v < 2 ^ s := by
    simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, hi, hp₀, ho₀, by simp⟩
  have hg0 : width (write g₁ pl 0) ≤ G := hG 0 (by omega)
  have hgK : width (write g₁ pl (0 + (K + 1))) ≤ G := hG _ (by omega)
  set L4 := [0, 0, 0, 0, He, Hr, i, p₀, o₀] with hL4
  have hL4b : ∀ v ∈ L4, v < 2 ^ s := by
    simp only [hL4, List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega,
      by omega, by omega, hi, hp₀, ho₀, by simp⟩
  set ce := decide (3 * 2 ^ K + 16384 * 2 ^ E * codeOffset (K + 1) < 16384 * 2 ^ E * He)
  set cr := decide (409600 * 2 ^ E * Hr < 2 ^ K + 409600 * 2 ^ E * codeOffset (K + 1))
  have hdecide : Q.Runs w W G (startDecide K E) (g, L4) nA
      (g, write L4 0 (if ce = true ∧ cr = true then 1 else 0)) := by
    have hf (v : ℕ) (hv : v < 2) : Fits W G (g, write L4 0 v) :=
      hfit hg (by simp [hL4, write]) (by
        simp only [hL4, write, List.tail_cons, List.forall_mem_cons]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hi, hp₀, ho₀,
          by simp⟩)
    have hf₀ := hfit hg (by simp [hL4]) hL4b
    unfold startDecide
    by_cases h₁ : ce = true
    · have h₁' := of_decide_eq_true h₁
      by_cases h₂ : cr = true
      · have h₂' := of_decide_eq_true h₂
        simp only [h₁, h₂, and_self, ↓reduceIte]
        exact .ite_lt (by simpa [Expr.eval, hL4] using h₁')
          (.ite_lt (by simpa [Expr.eval, hL4] using h₂') (.assign hf₀ (hf 1 (by omega))))
      · have h₂' : ¬ _ := fun h => h₂ (decide_eq_true h)
        have e : (if ce = true ∧ cr = true then 1 else 0) = 0 := by
          split_ifs with h
          exacts [absurd h.2 h₂, rfl]
        rw [e]
        exact .ite_lt (by simpa [Expr.eval, hL4] using h₁')
          (.ite_ge (by simpa [Expr.eval, hL4] using h₂') (.assign hf₀ (hf 0 (by omega))))
    · have h₁' : ¬ _ := fun h => h₁ (decide_eq_true h)
      have e : (if ce = true ∧ cr = true then 1 else 0) = 0 := by
        split_ifs with h
        exacts [absurd h.1 h₁, rfl]
      rw [e]
      exact .ite_ge (by simpa [Expr.eval, hL4] using h₁') (.assign hf₀ (hf 0 (by omega)))
  have hmain : Q.Runs w W G (startScan pl entry rank port K E) (g, [0, 1, 0, 0, 0, 0, i]) nA
      (g, write L4 0 (if ce = true ∧ cr = true then 1 else 0)) := by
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
      .seq (x₁ := (g, L4)) (runs_of_end_eq (.store (hfit hg₁ (by simp [hL4]) hL4b) ?_) ?_) hdecide
    all_goals simp only [write, List.headD_cons, List.tail_cons, List.tail_nil,
      Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hL4, hp₀e, ho₀e]
    all_goals (try rw [hback₁]); (try rw [hback])
    all_goals first
      | rfl
      | exact hfit hg (by simp) (by bound_entries)
      | exact hfit hg₁ (by simp) (by bound_entries)
      | exact hfit hg0 (by simp) (by bound_entries)
  have hfit7 (a b : ℕ) (ha : a < 2) (hb : b < 2) : Fits W G (g, [a, b, 0, 0, 0, 0, i]) :=
    hfit hg (by simp) (by bound_entries)
  have hA : Q.Runs w W G (.assign 6 (.reg 0)) (g, [i]) nA (g, [i, 0, 0, 0, 0, 0, i]) :=
    runs_of_end_eq (.assign (hfit hg (by simp) (by bound_entries))
      (by simpa [write] using hfit hg (r := [i, 0, 0, 0, 0, 0, i]) (by simp) (by bound_entries)))
      (by simp [write])
  have hB : Q.Runs w W G (.assign 0 (.const 0)) (g, [i, 0, 0, 0, 0, 0, i]) nA
      (g, [0, 0, 0, 0, 0, 0, i]) :=
    runs_of_end_eq (.assign (hfit hg (by simp) (by bound_entries)) (by
      simpa [write] using hfit hg (r := [0, 0, 0, 0, 0, 0, i]) (by simp) (by bound_entries)))
      (by simp [write])
  have hz (v : ℕ) (hv : v < 2) (b : ℕ) (hb : b < 2) : Q.Runs w W G (.assign 0 (.const 0))
      (g, [0, b, 0, 0, 0, 0, i]) nA (g, [0, b, 0, 0, 0, 0, i]) :=
    runs_of_end_eq (.assign (hfit hg (by simp) (by bound_entries)) (by
      simpa [write] using hfit hg (r := [0, b, 0, 0, 0, 0, i]) (by simp) (by bound_entries)))
      (by simp [write])
  unfold startTestBody
  rcases Nat.lt_or_ge xb 1 with h0 | h1
  · obtain rfl : xb = 0 := by omega
    refine ⟨_, .seq hA (.seq hB (.seq hcall (.ite_lt (by simp [Expr.eval]) (hz 0 (by omega) 0
      (by omega))))), rfl, ?_⟩
    simp
  obtain rfl : xb = 1 := by omega
  rcases Nat.lt_or_ge i bound with hb | hb
  · refine ⟨_, .seq hA (.seq hB (.seq hcall (.ite_ge (by simp [Expr.eval])
      (.ite_lt (by simpa [Expr.eval] using hb) hmain)))), rfl, ?_⟩
    simp only [write, List.getD_cons_zero, ce, cr, decide_eq_true_eq]
    simp [hb]
  · refine ⟨_, .seq hA (.seq hB (.seq hcall (.ite_ge (by simp [Expr.eval])
      (.ite_ge (by simpa [Expr.eval] using hb) (hz 0 (by omega) 1 (by omega)))))), rfl, ?_⟩
    simp only [List.getD_cons_zero]
    split_ifs <;> omega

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
    (hD : 3 ≤ D) (hKJ : precision + 1 ≤ J) (hpp : pl ≠ A.port) {g : List ℕ}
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
    (hG : ∀ j ≤ J, width (write (write g A.port i) pl j) ≤ G)
    (hnX : width [0, 0, 0, 0, 0, 0, i] + 1 + nX ≤ nA)
    (hnS : D * (precision + 1) + (α * root.budget + c₀) + 5 * (2 * s + 1) + 13 ≤ nA) :
    Q.Triple w W G nA (· = (g, [i]))
      (startTestBody src de dr pl A.port (min N (compatibleCapacity concreteParams.K 1 0))
        precision (c + 4 + margin + 3)) fun z =>
      z.1 = g ∧ z.2.getD 0 0 =
        (capAdmits read p N ζBits ηBits c margin precision root x i).toNat := by
  have hM : (write g A.port i).getD A.budget 0 = root.budget := by
    have := congrArg RowCallData.clock hcall
    simpa [RowArgIdx.call, DescentRow.call] using this
  have hxb : (decide (root.task.frame.X (copyBase P concreteParams) root.env
      (x : ZMod P))).toNat ≤ 1 := Bool.toNat_le _
  refine (startTest_triple (he root.budget) (hr root.budget) hD hKJ hpp hpl hport hxb hsrc
    ⟨hOk, hM⟩ (isSignedStream_dig _) (isSignedStream_dig _) hs hi hp₀ ho₀ hJs hW hg hg₁ hG hnX
    hnS).conseq (fun _ h => h) fun z ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩
  rw [h₂, capAdmits_eq_read, hcall, hcur]
  simp only [RowAccessClass.Admits]
  simp only [entry_admits_iff (isSignedStream_dig _), rank_admits_iff (isSignedStream_dig _)]
  by_cases hX : root.task.frame.X (copyBase P concreteParams) root.env (x : ZMod P) <;>
    by_cases h₁ : i < N <;> by_cases h₂ : i < compatibleCapacity concreteParams.K 1 0 <;>
    simp [hX, h₁, h₂, ite_and_toNat]

end Proc

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
