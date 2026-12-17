/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.VertexEqualitySpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTriple
public import Mathlib.Data.Nat.Digits.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.Space

/-!
# Catalytic vertex equality as a procedure of a counter program with calls

The catalytic vertex-equality test (`Cslib.Catalytic.nativeVertexProc`) compares two values that
are not stored: in each of its `64` visits it asks for one endpoint, folds it into a borrowed
memory, and forgets it. Here the test is a procedure of a counter program with calls
(`Turing.CounterProgram.WithCalls`). The endpoints are values of a procedure `visit`, called with
an argument `u` and a side. The memory lives in global registers that the procedure borrows: the
registers of the two stages, packed as numbers in base `2 ^ k` (`Nat.ofDigits`), their
accumulators and the key table, packed in base `2`. The procedure keeps the argument `u`, one
result bit and a scratch register across its calls, so that a call charges the width of `u` and a
constant.

The bodies are functions of an assignment of procedure numbers and global registers
(`Cslib.Catalytic.VertexEqIndex`). The specification holds in every program whose bodies at these
numbers are these bodies, given the specification of `visit`: on the stored form of any catalytic
state it returns the value of the side and leaves the global registers unchanged.

## Main definitions

* `Cslib.Catalytic.SweepSlots`, `Cslib.Catalytic.sweepBody`: a pass of a stage over its packed
  register, as a procedure.
* `Cslib.Catalytic.keyBody`: the key test, as a procedure.
* `Cslib.Catalytic.VertexEqIndex`, `Cslib.Catalytic.vertexEqBody`: the vertex test.
* `Cslib.Catalytic.primVisitBody`: endpoints from primitives
  (`Turing.CounterProgram.WithCalls.Prim`).
* `Cslib.Catalytic.vertexEqLeafBody`, `Cslib.Catalytic.vertexPhaseBody`: the vertex test whose
  visits run each phase at the endpoint and return only its bit, and the phase as a procedure.
* `Cslib.Catalytic.vertexBlock`: the twelve global registers that hold a memory.

## Main results

* `Cslib.Catalytic.runs_sweepBody`, `Cslib.Catalytic.runs_keyBody`: the passes and the key test
  follow those of `Cslib.Catalytic.nativeVertexProc` on packed numbers.
* `Cslib.Catalytic.vertexEqBody_triple`: **the restore law.** Started with global registers that
  hold the stored form of any catalytic state, the vertex test returns `1` if the two endpoints
  are equal and `0` otherwise, and ends with the global registers it started with.
* `Cslib.Catalytic.vertexEqLeafBody_triple`, `Cslib.Catalytic.vertexPhaseBody_triple`: the same
  law for the test with the phases at the endpoints. A visit that finds its endpoint only at the
  end of a deep computation, and restores its own state afterwards, keeps nothing of the endpoint:
  the memory of the test, in global registers, is the only store that the phase changes.
* `Cslib.Catalytic.vertexEqBody_computableInLogSpace`: with endpoints from primitives computed in
  the space of primitives, the test is computable in logarithmic space.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 9.6, Lemma 9.9 (`lem:fp-catalytic`), as for
  `CslibFrontier.Computability.Catalytic.VertexEquality`.
-/

public section

namespace Cslib.Catalytic

open Turing Turing.CounterProgram Turing.CounterProgram.WithCalls

/-! ### Packed registers -/

/-- The digit at a position of a packed register, and the register with that digit replaced. -/
private theorem ofDigits_digit {b x y : ℕ} {l₁ l₂ : List ℕ} (hb : 1 < b) (hl₁ : ∀ z ∈ l₁, z < b)
    (hx : x < b) :
    Nat.ofDigits b (l₁ ++ x :: l₂) / b ^ l₁.length % b = x ∧
      Nat.ofDigits b (l₁ ++ x :: l₂) - x * b ^ l₁.length + y * b ^ l₁.length =
        Nat.ofDigits b (l₁ ++ y :: l₂) := by
  have hA := Nat.ofDigits_lt_base_pow_length hb hl₁
  have hp : 0 < b ^ l₁.length := by positivity
  simp only [Nat.ofDigits_append, Nat.ofDigits_cons]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hA, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx]
  · have : x * b ^ l₁.length ≤ b ^ l₁.length * (x + b * Nat.ofDigits b l₂) := by
      rw [Nat.mul_comm x]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    rw [Nat.mul_add, Nat.mul_add]
    have : x * b ^ l₁.length = b ^ l₁.length * x := Nat.mul_comm _ _
    have : y * b ^ l₁.length = b ^ l₁.length * y := Nat.mul_comm _ _
    omega

/-! ### Bounds of the registers -/

/-- Registers with values below `2 ^ b` have width at most `2 * b + 1` each. -/
private theorem width_le_of_lt_two_pow {r : List ℕ} {b : ℕ} (h : ∀ v ∈ r, v < 2 ^ b) :
    width r ≤ r.length * (2 * b + 1) := by
  induction r with
  | nil => simp
  | cons a r ih =>
    have ha := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (h a List.mem_cons_self)
    have := ih fun v hv => h v (List.mem_cons_of_mem a hv)
    rw [width_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_write (r : List ℕ) (i v : ℕ) :
    (write r i v).length = max r.length (i + 1) := by
  induction i generalizing r with
  | zero => cases r <;> simp [write]
  | succ i ih => cases r <;> simp [write, ih]

/-- A property of all registers survives a write of a value with the property, if `0` has it. -/
private theorem forall_mem_write {p : ℕ → Prop} {r : List ℕ} {i v : ℕ} (hr : ∀ u ∈ r, p u)
    (h0 : p 0)
    (hv : p v) : ∀ u ∈ write r i v, p u := by
  induction i generalizing r with
  | zero => cases r <;> simp_all [write]
  | succ i ih =>
    cases r with
    | nil => simpa [write] using ⟨h0, ih (r := []) (by simp)⟩
    | cons a r => simpa [write] using ⟨hr a List.mem_cons_self, ih fun u hu => hr u (by simp [hu])⟩


/-- All registers are below `2 ^ K`. -/
abbrev Bounded (K : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x < 2 ^ K

private theorem fits_of_bounded {K W G : ℕ} {g r : List ℕ} (hg : Bounded K g)
    (hG : g.length * (2 * K + 1) ≤ G) (hr : Bounded K r) (hW : r.length * (2 * K + 1) ≤ W) :
    Fits W G (g, r) :=
  ⟨(width_le_of_lt_two_pow hg).trans hG, (width_le_of_lt_two_pow hr).trans hW⟩

private theorem bounded_write {K : ℕ} {g : List ℕ} (hg : Bounded K g) {j v : ℕ} (hv : v < 2 ^ K) :
    Bounded K (write g j v) :=
  forall_mem_write hg (Nat.two_pow_pos K) hv

private theorem length_write_of_lt {g : List ℕ} {j : ℕ} (hj : j < g.length) (v : ℕ) :
    (write g j v).length = g.length := by
  rw [length_write]; omega

/-! ### A pass over a packed register -/

/-- The global registers of a stage: its packed register and its accumulator, the parameters of
its passes, and the value that its passes read. -/
structure SweepSlots where
  /-- The packed register. -/
  reg : ℕ
  /-- The accumulator. -/
  acc : ℕ
  /-- The modulus minus one. -/
  top : ℕ
  /-- The base of the digits minus one. -/
  digitTop : ℕ
  /-- The length of the register. -/
  len : ℕ
  /-- The value that a pass reads. -/
  value : ℕ

namespace SweepBody

/-- The modulus. -/
abbrev M : Expr := .reg 7
/-- The base of the digits. -/
abbrev D : Expr := .reg 8
/-- The power of the modulus at the position of the pass. -/
abbrev pw : Expr := .reg 11
/-- The packed register. -/
abbrev R : Expr := .reg 12
/-- The accumulator. -/
abbrev acc : Expr := .reg 13
/-- The digits of the value that the pass has not read. -/
abbrev rest : Expr := .reg 6
/-- The entry of the register at the position of the pass. -/
abbrev dig : Expr := .mod (.div R pw) M
/-- The digit of the value at the position of the pass. -/
abbrev d : Expr := .mod rest D
/-- A coefficient `a + b * top`, from the arguments `i` and `i + 1`. -/
abbrev coef (i : ℕ) : Expr := .add (.reg i) (.mul (.reg (i + 1)) (.sub M (.const 1)))

/-- The new accumulator. -/
abbrev accE : Expr := .mod (.add acc (.mul (.add (.mul (coef 2) d) (.mul (coef 4) dig)) d)) M
/-- The new packed register. -/
abbrev regE : Expr := .add (.sub R (.mul dig pw)) (.mul (.mod (.add dig (.mul (coef 0) d)) M) pw)

/-- One entry of the pass. -/
abbrev step : Stmt :=
  .seq (.assign 13 accE) <| .seq (.assign 12 regE) <|
  .seq (.assign 6 (.div rest D)) <|
  .seq (.assign 11 (.mul pw M)) (.assign 10 (.add (.reg 10) (.const 1)))

end SweepBody

open SweepBody in
/-- The start of a pass: the value, the modulus, the base, the length, the position `0`, the power
`1`, the packed register and the accumulator, in the local registers `6` to `13`. -/
abbrev SweepBody.init (s : SweepSlots) : Stmt :=
  .seq (.load 6 s.value) <| .seq (.load 7 s.top) <| .seq (.assign 7 (.add M (.const 1))) <|
  .seq (.load 8 s.digitTop) <| .seq (.assign 8 (.add D (.const 1))) <| .seq (.load 9 s.len) <|
  .seq (.assign 10 (.const 0)) <| .seq (.assign 11 (.const 1)) <| .seq (.load 12 s.reg)
    (.load 13 s.acc)

open SweepBody in
/-- **A pass of a stage, as a procedure.** Its arguments are the coefficients `mask`, `norm` and
`dot` of the pass, each as `a + b * top` by two arguments `a, b`. It reads the value from the
global register `s.value` and updates the packed register and the accumulator of the stage. -/
@[expose] def sweepBody (s : SweepSlots) : Stmt :=
  .seq (SweepBody.init s) <| .seq (.loop (.reg 10) (.reg 9) SweepBody.step) <|
  .seq (.store s.reg R) (.store s.acc acc)

/-- The state of a pass after `i` entries. -/
private abbrev sweepState (sw : Sweep) (rl : List ℕ) (acc v i : ℕ) : SweepState :=
  (rl.take i).foldl sw.step ⟨[], acc, v⟩

private theorem sweepState_bounds (sw : Sweep) (rl : List ℕ) {acc v : ℕ}
    (hacc : acc < sw.top + 1) (i : ℕ) :
    (sweepState sw rl acc v i).reg.length = min i rl.length ∧
      (∀ x ∈ (sweepState sw rl acc v i).reg, x < sw.top + 1) ∧
      (sweepState sw rl acc v i).acc < sw.top + 1 ∧ (sweepState sw rl acc v i).rest ≤ v := by
  suffices ∀ (l : List ℕ) (s : SweepState), (∀ x ∈ s.reg, x < sw.top + 1) →
      s.acc < sw.top + 1 → (l.foldl sw.step s).reg.length = s.reg.length + l.length ∧
        (∀ x ∈ (l.foldl sw.step s).reg, x < sw.top + 1) ∧ (l.foldl sw.step s).acc < sw.top + 1 ∧
        (l.foldl sw.step s).rest ≤ s.rest by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := this (rl.take i) ⟨[], acc, v⟩ (by simp) hacc
    exact ⟨by simpa using h₁, h₂, h₃, h₄⟩
  intro l
  induction l with
  | nil => intro s h₁ h₂; exact ⟨by simp, h₁, h₂, le_rfl⟩
  | cons r l ih =>
    intro s h₁ h₂
    have hpos : 0 < sw.top + 1 := Nat.succ_pos _
    obtain ⟨e₁, e₂, e₃, e₄⟩ := ih (sw.step s r)
      (by
        simp only [Sweep.step, List.mem_append, List.mem_singleton]
        rintro x (hx | rfl)
        exacts [h₁ x hx, Nat.mod_lt _ hpos])
      (Nat.mod_lt _ hpos)
    refine ⟨?_, e₂, e₃, e₄.trans (Nat.div_le_self _ _)⟩
    rw [List.foldl_cons, e₁]
    simp [Sweep.step]
    omega

/-- The locals of a pass after `i` entries. -/
private abbrev sweepLocals (sw : Sweep) (cs rl : List ℕ) (acc v i : ℕ) : List ℕ :=
  cs ++ [(sweepState sw rl acc v i).rest, sw.top + 1, sw.digitTop + 1, sw.len, i,
    (sw.top + 1) ^ i, Nat.ofDigits (sw.top + 1) ((sweepState sw rl acc v i).reg ++ rl.drop i),
    (sweepState sw rl acc v i).acc]

/-- The coefficients of a pass, as `a + b * top` by two arguments each. -/
abbrev SweepCoefs (sw : Sweep) (cs : List ℕ) : Prop :=
  cs.length = 6 ∧ sw.mask = cs.getD 0 0 + cs.getD 1 0 * sw.top ∧
    sw.norm = cs.getD 2 0 + cs.getD 3 0 * sw.top ∧ sw.dot = cs.getD 4 0 + cs.getD 5 0 * sw.top

private theorem bounded_write_length {K : ℕ} {r : List ℕ} (hr : Bounded K r) (hl : r.length = 14)
    {j v : ℕ} (hj : j < 14) (hv : v < 2 ^ K) :
    Bounded K (write r j v) ∧ (write r j v).length = 14 :=
  ⟨bounded_write hr hv, by rw [length_write]; omega⟩

private theorem runs_of_eq {P : WithCalls} {w : List Bool} {W G n : ℕ} {s : Stmt}
    {x y y' : List ℕ × List ℕ} (h : P.Runs w W G s x n y) (e : y = y') : P.Runs w W G s x n y' :=
  e ▸ h

private theorem runs_store' {P : WithCalls} {w : List Bool} {W G n : ℕ} {g r : List ℕ} {j v : ℕ}
    {e : Expr} (he : e.eval r = v) (h₁ : Fits W G (g, r)) (h₂ : Fits W G (write g j v, r)) :
    P.Runs w W G (.store j e) (g, r) n (write g j v, r) := by
  subst he; exact .store h₁ h₂

private theorem getD_lt_of_bounded {K : ℕ} {g : List ℕ} (hg : Bounded K g) (j : ℕ) :
    g.getD j 0 < 2 ^ K := by
  rw [List.getD_eq_getElem?_getD]
  cases h : g[j]? with
  | none => exact Nat.two_pow_pos K
  | some x => exact hg x (List.mem_of_getElem? h)

/-- One entry of a pass on the locals of a pass. -/
private theorem runs_sweepStep {P : WithCalls} {w : List Bool} {W G K n : ℕ} {g : List ℕ}
    {sw : Sweep} {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ} {rl : List ℕ} {acc v i : ℕ}
    (hmask : sw.mask = c₀ + c₁ * sw.top) (hnorm : sw.norm = c₂ + c₃ * sw.top)
    (hdot : sw.dot = c₄ + c₅ * sw.top) (hrl : rl.length = sw.len)
    (hrlM : ∀ x ∈ rl, x < sw.top + 1) (haccM : acc < sw.top + 1) (hM : 1 < sw.top + 1)
    (hi : i < sw.len) (hgK : Bounded K g) (hG : g.length * (2 * K + 1) ≤ G)
    (hW : 14 * (2 * K + 1) ≤ W)
    (hL : Bounded K (sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v i))
    (hK : (sw.top + 1) ^ sw.len < 2 ^ K) :
    P.Runs w W G SweepBody.step (g, sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v i) n
      (g, sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v (i + 1)) := by
  set M := sw.top + 1 with hMdef
  set st := sweepState sw rl acc v i with hst
  have hir : i < rl.length := hrl ▸ hi
  obtain ⟨hlen₁, hreg₁, hacc₁, hrest₁⟩ := sweepState_bounds (v := v) sw rl haccM i
  rw [← hst, Nat.min_eq_left hir.le] at hlen₁
  rw [← hst] at hreg₁ hacc₁ hrest₁
  have hdrop : rl.drop i = rl[i] :: rl.drop (i + 1) := List.drop_eq_getElem_cons hir
  have hnext : sweepState sw rl acc v (i + 1) = sw.step st rl[i] := by
    simp only [sweepState, hst, List.take_add_one, List.getElem?_eq_getElem hir, Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hr := hrlM _ (List.getElem_mem hir)
  have hdig := ofDigits_digit (y := (rl[i] + sw.mask * (st.rest % (sw.digitTop + 1))) % M)
    (l₂ := rl.drop (i + 1)) hM hreg₁ hr
  rw [hlen₁] at hdig
  have htop : M - 1 = sw.top := by omega
  have hpow : M ^ (i + 1) ≤ M ^ sw.len := Nat.pow_le_pow_right (by omega) hi
  have hnew : Nat.ofDigits M ((sw.step st rl[i]).reg ++ rl.drop (i + 1)) < M ^ sw.len := by
    have h := Nat.ofDigits_lt_base_pow_length (l := (sw.step st rl[i]).reg ++ rl.drop (i + 1)) hM
      (by
        simp only [Sweep.step, List.mem_append, List.mem_singleton]
        rintro x ((hx | rfl) | hx)
        exacts [hreg₁ x hx, Nat.mod_lt _ (by omega), hrlM x (List.mem_of_mem_drop hx)])
    have he : ((sw.step st rl[i]).reg ++ rl.drop (i + 1)).length = sw.len := by
      simp [Sweep.step, hlen₁, hrl]; omega
    rwa [he] at h
  have hL' : sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v (i + 1) =
      write (write (write (write (write (sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v i) 13
        ((st.acc + (sw.norm * (st.rest % (sw.digitTop + 1)) + sw.dot * rl[i]) *
          (st.rest % (sw.digitTop + 1))) % M)) 12
        (Nat.ofDigits M ((sw.step st rl[i]).reg ++ rl.drop (i + 1)))) 6
        (st.rest / (sw.digitTop + 1))) 11 (M ^ (i + 1))) 10 (i + 1) := by
    simp only [sweepLocals, List.cons_append, List.nil_append]
    rw [hnext, ← hst]
    simp only [write, List.tail_cons, List.headD_cons, pow_succ, hdrop, Sweep.step]
    rfl
  rw [hL']
  set L := sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v i with hLdef
  have hLl : L.length = 14 := by simp [hLdef, sweepLocals]
  have hget : L.getD 2 0 = c₂ ∧ L.getD 3 0 = c₃ ∧ L.getD 4 0 = c₄ ∧ L.getD 5 0 = c₅ ∧
      L.getD 0 0 = c₀ ∧ L.getD 1 0 = c₁ ∧ L.getD 6 0 = st.rest ∧ L.getD 7 0 = M ∧
      L.getD 8 0 = sw.digitTop + 1 ∧ L.getD 10 0 = i ∧ L.getD 11 0 = M ^ i ∧
      L.getD 12 0 = Nat.ofDigits M (st.reg ++ rl[i] :: rl.drop (i + 1)) ∧ L.getD 13 0 = st.acc := by
    simp only [hLdef, sweepLocals, List.cons_append, List.nil_append, ← hst, ← hdrop]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    and_intros <;> first | rfl | trivial
  obtain ⟨g2, g3, g4, g5, g0, g1, g6, g7, g8, g10, g11, g12, g13⟩ := hget
  have hfit {r : List ℕ} (hr : Bounded K r) (hl : r.length = 14) : Fits W G (g, r) :=
    fits_of_bounded hgK hG hr (by rw [hl]; exact hW)
  have hstep {r : List ℕ} {j : ℕ} {e : Expr} {v' : ℕ} (hr : Bounded K r) (hl : r.length = 14)
      (hj : j < 14) (he : e.eval r = v') (hv' : v' < 2 ^ K) :
      P.Runs w W G (.assign j e) (g, r) n (g, write r j v') ∧ Bounded K (write r j v') ∧
        (write r j v').length = 14 := by
    obtain ⟨hb, hl'⟩ := bounded_write_length hr hl hj hv'
    exact ⟨he ▸ .assign (hfit hr hl) (he ▸ hfit hb hl'), hb, hl'⟩
  have hMK : M < 2 ^ K := lt_of_le_of_lt (Nat.le_self_pow (by omega) M |>.trans
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi))))
    hK
  have hdD : st.rest % (sw.digitTop + 1) = st.rest % (sw.digitTop + 1) := rfl
  obtain ⟨h₁, b₁, l₁⟩ := hstep (j := 13) (e := SweepBody.accE)
    (v' := (st.acc + (sw.norm * (st.rest % (sw.digitTop + 1)) + sw.dot * rl[i]) *
      (st.rest % (sw.digitTop + 1))) % M) hL hLl (by omega) (by
      simp only [Expr.eval, g2, g3, g4, g5, g6, g7, g8, g11, g12, g13, hdig.1, htop, ← hnorm,
        ← hdot])
      (Nat.mod_lt _ (by omega) |>.trans hMK)
  obtain ⟨h₂, b₂, l₂⟩ := hstep (j := 12) (e := SweepBody.regE)
    (v' := Nat.ofDigits M ((sw.step st rl[i]).reg ++ rl.drop (i + 1))) b₁ l₁ (by omega) (by
      simp only [Expr.eval, getD_write]
      simp only [show (12 : ℕ) ≠ 13 by omega, show (11 : ℕ) ≠ 13 by omega,
        show (7 : ℕ) ≠ 13 by omega, show (6 : ℕ) ≠ 13 by omega, show (8 : ℕ) ≠ 13 by omega,
        show (0 : ℕ) ≠ 13 by omega, show (1 : ℕ) ≠ 13 by omega, ite_false, g0, g1, g6, g7, g8, g11,
        g12, hdig.1, htop, ← hmask]
      rw [hdig.2]
      simp only [Sweep.step, List.append_assoc, List.singleton_append]
      rfl) (hnew.trans hK)
  have hmem {x : ℕ} (hx : x ∈ L) : x < 2 ^ K := hL x hx
  have hrestK : st.rest < 2 ^ K := hmem (by simp [hLdef, sweepLocals, ← hst])
  have hlenK : sw.len < 2 ^ K := hmem (by simp [hLdef, sweepLocals])
  have hne {a b : ℕ} (h : a ≠ b) : (if a = b then (1 : ℕ) else 0) = 0 := ite_eq_right h
  obtain ⟨h₃, b₃, l₃⟩ := hstep (j := 6) (e := .div SweepBody.rest SweepBody.D)
    (v' := st.rest / (sw.digitTop + 1)) b₂ l₂ (by omega) (by
      simp only [Expr.eval, getD_write]
      simp [-List.getD_eq_getElem?_getD, g6, g8]) ((Nat.div_le_self _ _).trans_lt hrestK)
  obtain ⟨h₄, b₄, l₄⟩ := hstep (j := 11) (e := .mul SweepBody.pw SweepBody.M)
    (v' := M ^ (i + 1)) b₃ l₃ (by omega) (by
      simp only [Expr.eval, getD_write]
      simp [-List.getD_eq_getElem?_getD, g11, g7, pow_succ]) (hpow.trans_lt hK)
  obtain ⟨h₅, -, -⟩ := hstep (j := 10) (e := .add (.reg 10) (.const 1))
    (v' := i + 1) b₄ l₄ (by omega) (by
      simp only [Expr.eval, getD_write]
      simp [-List.getD_eq_getElem?_getD, g10]) (by omega)
  exact .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ h₅)))

/-- **A pass on a packed register.** Started with global registers that hold the parameters of a
pass `sw`, a register `rl` packed in base `sw.top + 1`, an accumulator and a value, and with the
coefficients of `sw` as arguments, the body of a pass ends with the packed register and the
accumulator of `sw.run`. -/
theorem runs_sweepBody {P : WithCalls} {w : List Bool} {W G K n : ℕ} (s : SweepSlots)
    {g : List ℕ} {sw : Sweep} {cs rl : List ℕ} {acc v : ℕ} (hcs : SweepCoefs sw cs)
    (htop : g.getD s.top 0 = sw.top) (hdt : g.getD s.digitTop 0 = sw.digitTop)
    (hlen : g.getD s.len 0 = sw.len) (hreg : g.getD s.reg 0 = Nat.ofDigits (sw.top + 1) rl)
    (hacc : g.getD s.acc 0 = acc) (hval : g.getD s.value 0 = v) (hrl : rl.length = sw.len)
    (hrlM : ∀ x ∈ rl, x < sw.top + 1) (haccM : acc < sw.top + 1) (hM : 1 < sw.top + 1)
    (hgK : Bounded K g) (hcsK : Bounded K cs) (hG : g.length * (2 * K + 1) ≤ G)
    (hW : 14 * (2 * K + 1) ≤ W) (hslots : s.reg < g.length ∧ s.acc < g.length)
    (hK : (sw.top + 1) ^ sw.len < 2 ^ K ∧ sw.top + 1 < 2 ^ K ∧ sw.digitTop + 1 < 2 ^ K ∧
      sw.len < 2 ^ K) :
    ∃ r, P.Runs w W G (sweepBody s) (g, cs) n
      (write (write g s.reg (Nat.ofDigits (sw.top + 1) (sw.run rl acc v).reg)) s.acc
        (sw.run rl acc v).acc, r) ∧ Bounded K r := by
  obtain ⟨hcs6, hmask, hnorm, hdot⟩ := hcs
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, rfl⟩ : ∃ c₀ c₁ c₂ c₃ c₄ c₅, cs = [c₀, c₁, c₂, c₃, c₄, c₅] := by
    match cs, hcs6 with
    | [c₀, c₁, c₂, c₃, c₄, c₅], _ => exact ⟨c₀, c₁, c₂, c₃, c₄, c₅, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hmask hnorm hdot
  obtain ⟨hMK, hMK', hDK, hlenK⟩ := hK
  have hcK : c₀ < 2 ^ K ∧ c₁ < 2 ^ K ∧ c₂ < 2 ^ K ∧ c₃ < 2 ^ K ∧ c₄ < 2 ^ K ∧ c₅ < 2 ^ K := by
    simpa [Bounded] using hcsK
  have hv : v < 2 ^ K := hval ▸ getD_lt_of_bounded hgK _
  have hK0 : K ≠ 0 := by rintro rfl; simp at hMK'
  have hR : Nat.ofDigits (sw.top + 1) rl < 2 ^ K :=
    (Nat.ofDigits_lt_base_pow_length hM hrlM).trans_le (hrl ▸ hMK.le)
  have hfit {r : List ℕ} (hr : Bounded K r) (hl : r.length ≤ 14) : Fits W G (g, r) :=
    fits_of_bounded hgK hG hr ((Nat.mul_le_mul_right _ hl).trans hW)
  -- the initialization
  have hinit : P.Runs w W G (SweepBody.init s) (g, [c₀, c₁, c₂, c₃, c₄, c₅]) n
      (g, sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v 0) := by
    refine runs_of_eq (.seq (.load ?_ ?_) (.seq (.load ?_ ?_) (.seq (.assign ?_ ?_)
      (.seq (.load ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.load ?_ ?_) (.seq (.assign ?_ ?_)
      (.seq (.assign ?_ ?_) (.seq (.load ?_ ?_) (.load ?_ ?_)))))))))) ?_
    all_goals first
      | (simp [-List.getD_eq_getElem?_getD, List.getD_cons_succ, List.getD_cons_zero, write, hval,
          htop, hdt, hlen, hreg, hacc, sweepLocals, sweepState]; done)
      | (apply hfit <;> simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, ↓forallImpEq, forall_const, List.length_cons, List.length_nil, zero_add,
          Nat.reduceAdd, Nat.reduceLeDiff, write, List.headD_eq_head?_getD, List.head?_cons,
          Option.getD_some, List.tail_cons, hval, List.tail_nil, htop, Expr.eval_add, Expr.eval_reg,
          List.getD_cons_succ, List.getD_cons_zero, Expr.eval_const, hdt,
          hlen, Order.lt_two_iff, zero_le, pow_pos, and_true, Nat.one_lt_two_pow_iff,
          ne_eq, true_and, hreg, hacc, Std.le_refl];
          (and_intros <;> omega))
  -- the loop
  let I (x : List ℕ × List ℕ) : Prop :=
    ∃ i ≤ sw.len, x = (g, sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v i)
  have hLK (i : ℕ) (hi : i ≤ sw.len) :
      Bounded K (sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v i) := by
    obtain ⟨hl, hreg', hacc', hrest'⟩ := sweepState_bounds (v := v) sw rl haccM i
    have hpow : (sw.top + 1) ^ i ≤ (sw.top + 1) ^ sw.len := Nat.pow_le_pow_right (by omega) hi
    have hlen' : ((sweepState sw rl acc v i).reg ++ rl.drop i).length = sw.len := by
      simp [hl, hrl]; omega
    have hRi := Nat.ofDigits_lt_base_pow_length (b := sw.top + 1)
      (l := (sweepState sw rl acc v i).reg ++ rl.drop i) hM (by
        simp only [List.mem_append]
        rintro x (hx | hx)
        exacts [hreg' x hx, hrlM x (List.mem_of_mem_drop hx)])
    rw [hlen'] at hRi
    simp only [Bounded, sweepLocals, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      omega
  have hloop := Triple.loop (P := P) (w := w) (W := W) (G := G) (n := n) (I := I)
    (a := .reg 10) (b := .reg 9) (s := SweepBody.step) (fun x => sw.len - x.2.getD 10 0)
    (fun x ⟨i, hi, hx⟩ _ => hx ▸ hfit (hLK i hi) (by simp [sweepLocals]))
    (fun k x ⟨⟨i, hi, hx⟩, hlt, hk⟩ => by
      subst hx
      have hil : i < sw.len := by simpa [sweepLocals] using hlt
      refine ⟨_, runs_sweepStep hmask hnorm hdot hrl hrlM haccM hM hil hgK hG hW (hLK i hi) hMK,
        ⟨i + 1, hil, rfl⟩, ?_⟩
      simp [sweepLocals] at hk ⊢
      omega)
  obtain ⟨x, hxr, ⟨i, hi, rfl⟩, hge⟩ := hloop _ ⟨0, Nat.zero_le _, rfl⟩
  have hil : i = sw.len := by simp [sweepLocals] at hge; omega
  subst hil
  -- the stores
  have hrun : sw.run rl acc v = sweepState sw rl acc v sw.len := rfl
  obtain ⟨hl, -, haccL, -⟩ := sweepState_bounds (v := v) sw rl haccM sw.len
  have hdrop : rl.drop sw.len = [] := List.drop_eq_nil_of_le hrl.le
  have hRn : Nat.ofDigits (sw.top + 1) (sw.run rl acc v).reg < 2 ^ K := by
    have := Nat.ofDigits_lt_base_pow_length (b := sw.top + 1)
      (l := (sw.run rl acc v).reg) hM (sweepState_bounds (v := v) sw rl haccM sw.len).2.1
    rw [hrun, hl, Nat.min_eq_left hrl.symm.le] at this
    exact this.trans hMK
  set L := sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v sw.len with hLdef
  have e12 : (Expr.reg 12).eval L = Nat.ofDigits (sw.top + 1) (sw.run rl acc v).reg := by
    simp [-List.getD_eq_getElem?_getD, List.getD_cons_succ, List.getD_cons_zero, hLdef,
      sweepLocals, hdrop, hrun]
  have e13 : (Expr.reg 13).eval L = (sw.run rl acc v).acc := by
    simp [-List.getD_eq_getElem?_getD, List.getD_cons_succ, List.getD_cons_zero, hLdef,
      sweepLocals, hrun]
  have hLb := hLK sw.len le_rfl
  have hLl : L.length ≤ 14 := by simp [hLdef, sweepLocals]
  have hfit' {g' : List ℕ} (hg' : Bounded K g') (hl' : g'.length = g.length) : Fits W G (g', L) :=
    fits_of_bounded hg' (hl' ▸ hG) hLb ((Nat.mul_le_mul_right _ hLl).trans hW)
  have hg₁ := bounded_write hgK hRn (j := s.reg)
  have hl₁ := length_write_of_lt hslots.1 (Nat.ofDigits (sw.top + 1) (sw.run rl acc v).reg)
  have hacc' : (sw.run rl acc v).acc < 2 ^ K := hrun ▸ haccL.trans hMK'
  have hg₂ := bounded_write hg₁ hacc' (j := s.acc)
  have hl₂ := length_write_of_lt (hl₁ ▸ hslots.2) (sw.run rl acc v).acc
  rw [hl₁] at hl₂
  exact ⟨L, .seq hinit (.seq hxr (.seq
    (runs_store' e12 (hfit' hgK rfl) (hfit' hg₁ hl₁))
    (runs_store' e13 (hfit' hg₁ hl₁) (hfit' hg₂ hl₂)))), hLb⟩

/-! ### The key test -/

namespace KeyBody

/-- The entry of the key table at the accumulator. -/
abbrev bit : Expr := .mod (.div (.reg 4) (.reg 2)) (.const 2)

/-- The key table with the entry at the accumulator flipped. -/
abbrev flip : Expr := .add (.sub (.reg 4) (.mul bit (.reg 2))) (.mul (.sub (.const 1) bit) (.reg 2))

/-- The start of the key test: the accumulator `a`, the power `1` and the table. -/
abbrev start (table acc : ℕ) : Stmt :=
  .seq (.load 1 acc) <| .seq (.assign 2 (.const 1)) <| .seq (.assign 3 (.const 0)) (.load 4 table)

/-- The start of the key test, then the power `2 ^ a`. -/
abbrev init (table acc : ℕ) : Stmt :=
  .seq (start table acc) <| .loop (.reg 3) (.reg 1)
    (.seq (.assign 2 (.mul (.reg 2) (.const 2))) (.assign 3 (.add (.reg 3) (.const 1))))

end KeyBody

/-- **The key test, as a procedure.** Its value is the entry of the key table (global register
`table`) at the accumulator of the second stage (global register `acc`). With the argument `0` it
also flips that entry. -/
@[expose] def keyBody (table acc : ℕ) : Stmt :=
  .seq (KeyBody.init table acc) <|
  .seq (.ite (.reg 0) (.const 1) (.store table KeyBody.flip) .skip) (.assign 0 KeyBody.bit)

/-- **The key test on a packed table.** -/
theorem runs_keyBody {P : WithCalls} {w : List Bool} {W G K n : ℕ} (table acc : ℕ)
    {g tl : List ℕ} {a mode : ℕ} (htab : g.getD table 0 = Nat.ofDigits 2 tl)
    (hacc : g.getD acc 0 = a) (ha : a < tl.length) (htl : ∀ x ∈ tl, x < 2) (hmode : mode < 2)
    (hgK : Bounded K g) (hG : g.length * (2 * K + 1) ≤ G) (hW : 5 * (2 * K + 1) ≤ W)
    (hslot : table < g.length) (hK : tl.length ≤ K) :
    ∃ r, P.Runs w W G (keyBody table acc) (g, [mode]) n
      ((if mode = 0 then write g table (Nat.ofDigits 2 (tl.set a (1 - tl.getD a 0))) else g), r) ∧
      r.getD 0 0 = tl.getD a 0 := by
  have hT : Nat.ofDigits 2 tl < 2 ^ K :=
    (Nat.ofDigits_lt_base_pow_length (by norm_num) htl).trans_le
      (Nat.pow_le_pow_right (by norm_num) hK)
  have haK : 2 ^ a < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have haK' : a < 2 ^ K := (Nat.lt_two_pow_self).trans haK
  have hpowa (i : ℕ) (hi : i ≤ a) : 2 ^ i < 2 ^ K :=
    (Nat.pow_le_pow_right (by norm_num) hi).trans_lt haK
  have hfit {r : List ℕ} (hr : Bounded K r) (hl : r.length ≤ 5) : Fits W G (g, r) :=
    fits_of_bounded hgK hG hr ((Nat.mul_le_mul_right _ hl).trans hW)
  have hm : mode < 2 ^ K :=
    hmode.trans_le ((Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' (by norm_num))
  -- the start
  have hstart : P.Runs w W G (KeyBody.start table acc) (g, [mode]) n
      (g, [mode, a, 1, 0, Nat.ofDigits 2 tl]) := by
    refine runs_of_eq (.seq (.load ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
      (.load ?_ ?_)))) ?_
    all_goals first
      | (simp [-List.getD_eq_getElem?_getD, write, hacc, htab]; done)
      | (apply hfit <;> simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
          List.length_cons, List.length_nil, zero_add, Nat.one_le_ofNat, write,
          List.headD_eq_head?_getD, List.head?_cons, Option.getD_some, hacc, List.tail_cons,
          List.tail_nil, forall_eq_or_imp, ↓forallImpEq, forall_const, Nat.reduceAdd,
          Nat.reduceLeDiff, Expr.eval_const, Nat.one_lt_two_pow_iff, ne_eq, Order.lt_two_iff,
          zero_le, pow_pos, and_true, htab, true_and, Std.le_refl];
          (and_intros <;> omega))
  -- the powers
  have hloop := Triple.loop (P := P) (w := w) (W := W) (G := G) (n := n)
    (I := fun x => ∃ i ≤ a, x = (g, [mode, a, 2 ^ i, i, Nat.ofDigits 2 tl])) (a := .reg 3)
    (b := .reg 1) (s := .seq (.assign 2 (.mul (.reg 2) (.const 2)))
      (.assign 3 (.add (.reg 3) (.const 1)))) (fun x => a - x.2.getD 3 0)
    (fun x ⟨i, hi, hx⟩ _ => hx ▸ hfit (by simp only [Bounded, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, ↓forallImpEq, forall_const]; and_intros <;> first | omega |
      exact hpowa i hi) (by simp))
    (fun k x ⟨⟨i, hi, hx⟩, hlt, hk⟩ => by
      subst hx
      have hia : i < a := by simpa using hlt
      refine ⟨_, runs_of_eq (.seq (.assign (hfit ?_ ?_) (hfit ?_ ?_)) (.assign (hfit ?_ ?_)
        (hfit ?_ ?_))) ?_, ⟨i + 1, hia, rfl⟩, ?_⟩
      all_goals simp only [List.getD_cons_succ, List.getD_cons_zero, Bounded, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, ↓forallImpEq, forall_const,
          List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Std.le_refl, write,
          List.headD_eq_head?_getD,
          List.head?_cons, Option.getD_some, List.tail_cons, Expr.eval_mul, Expr.eval_reg,
          Expr.eval_const, Expr.eval_add, pow_succ] at hk ⊢
      all_goals first | omega | (and_intros <;> first | omega | exact hpowa i hia.le |
        (rw [← pow_succ]; exact hpowa (i + 1) hia)))
  obtain ⟨x, hxr, ⟨i, hi, rfl⟩, hge⟩ := hloop _ ⟨0, Nat.zero_le _, rfl⟩
  have hia : i = a := by simp at hge; omega
  subst hia
  -- the entry and the flip
  have hsplit : tl = tl.take i ++ tl[i] :: tl.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons ha, List.take_append_drop]
  have hpre : ∀ z ∈ tl.take i, z < 2 := fun z hz => htl z (List.mem_of_mem_take hz)
  have hti := htl _ (List.getElem_mem ha)
  have hlen : (tl.take i).length = i := by simp; omega
  have hdig := ofDigits_digit (y := 1 - tl[i]) (l₂ := tl.drop (i + 1)) (by norm_num) hpre hti
  rw [← hsplit, hlen] at hdig
  have hget : tl.getD i 0 = tl[i] := by simp [ha]
  have hset : tl.set i (1 - tl.getD i 0) = tl.take i ++ (1 - tl[i]) :: tl.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left ha, hget]
  set L := [mode, i, 2 ^ i, i, Nat.ofDigits 2 tl] with hL
  have hbit : KeyBody.bit.eval L = tl.getD i 0 := by
    simp only [Expr.eval, hL]
    simp [-List.getD_eq_getElem?_getD, List.getD_cons_succ, List.getD_cons_zero, hdig.1, hget]
  have hflip : KeyBody.flip.eval L = Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0)) := by
    have := hdig.2
    simp only [Expr.eval] at hbit ⊢
    rw [hbit, hset, ← this, hget]
    simp [-List.getD_eq_getElem?_getD, List.getD_cons_succ, List.getD_cons_zero, hL,
      Nat.mul_comm]
  have hLb : Bounded K L := by
    simp only [Bounded, hL, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        ↓forallImpEq, forall_const]
    and_intros <;> omega
  have hF : Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0)) < 2 ^ K :=
    (Nat.ofDigits_lt_base_pow_length (by norm_num) (by
      intro z hz
      rw [hset] at hz
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with hz | rfl | hz
      exacts [htl z (List.mem_of_mem_take hz), by omega, htl z (List.mem_of_mem_drop hz)])).trans_le
      (by rw [List.length_set]; exact Nat.pow_le_pow_right (by norm_num) hK)
  have hg' := bounded_write hgK hF (j := table)
  have hl' := length_write_of_lt hslot (Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0)))
  have hite : P.Runs w W G (.ite (.reg 0) (.const 1) (.store table KeyBody.flip) .skip) (g, L) n
      ((if mode = 0 then write g table (Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0))) else g),
        L) := by
    by_cases h0 : mode = 0
    · subst h0
      exact .ite_lt (by simp [hL]) (runs_store' hflip (hfit hLb (by simp [hL]))
        (fits_of_bounded hg' (hl' ▸ hG) hLb (by simp [hL]; omega)))
    · rw [ite_eq_right h0]
      exact .ite_ge (by simp [hL]; omega) (.skip (hfit hLb (by simp [hL])))
  have hgK' : Bounded K (if mode = 0 then write g table
      (Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0))) else g) := by split <;> assumption
  have hlK' : (if mode = 0 then write g table
      (Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0))) else g).length = g.length := by
    split
    · exact hl'
    · rfl
  have h2K : 2 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' le_rfl
  have hb2 : tl.getD i 0 < 2 ^ K := by rw [hget]; omega
  have hLb' := bounded_write hLb hb2 (j := 0)
  refine ⟨_, .seq (.seq hstart hxr) (.seq hite (runs_of_eq (.assign (fits_of_bounded hgK'
    (hlK' ▸ hG) hLb (by simp [hL]; omega)) (fits_of_bounded hgK' (hlK' ▸ hG) (hbit ▸ hLb')
    (by simp [hL, write]; omega))) (by rw [hbit]))), ?_⟩
  simp [write, hL]

/-! ### The vertex test -/

/-- The procedures that the vertex test calls and the first of its twelve global registers. -/
structure VertexEqIndex where
  /-- The endpoints: called with the argument of the test and a side, `0` or `1`. -/
  visit : ℕ
  /-- The pass of the first stage, with body `sweepBody ix.stage₁`. -/
  sweep₁ : ℕ
  /-- The pass of the second stage, with body `sweepBody ix.stage₂`. -/
  sweep₂ : ℕ
  /-- The key test, with body `keyBody (ix.base + 4) (ix.base + 3)`. -/
  key : ℕ
  /-- The first global register of the test (`Cslib.Catalytic.vertexBlock`). -/
  base : ℕ

namespace VertexEqIndex

variable (ix : VertexEqIndex)

/-- The global registers of the first stage; its passes read the visited value. -/
abbrev stage₁ : SweepSlots := ⟨ix.base, ix.base + 1, ix.base + 6, ix.base + 7, ix.base + 8,
  ix.base + 5⟩

/-- The global registers of the second stage; its passes read the accumulator of the first. -/
abbrev stage₂ : SweepSlots := ⟨ix.base + 2, ix.base + 3, ix.base + 9, ix.base + 10, ix.base + 11,
  ix.base + 1⟩

end VertexEqIndex

/-- The twelve global registers of the vertex test, from `ix.base` on: the packed register and
the accumulator of each stage, the packed key table, the visited value, and the parameters of the
two stages. -/
@[expose] def vertexBlock (w : VertexWidths) (m : VertexMemory) (val : ℕ) : List ℕ :=
  [Nat.ofDigits (w.top₁ + 1) m.reg₁, m.acc₁, Nat.ofDigits (w.top₂ + 1) m.reg₂, m.acc₂,
    Nat.ofDigits 2 m.table, val, w.top₁, w.digitTop₁, w.len₁, w.top₂, w.digitTop₂, w.len₂]

/-- The coefficients of the squared-distance pass of a phase (`Cslib.Catalytic.sqDistSweep`), as
`a + b * top` by two numbers each. -/
@[expose] def sweepCoefs (neg : Bool) (q : ℕ) : List ℕ :=
  (if q = 0 then [1, 0] else if q = 2 then [0, 1] else [0, 0]) ++
  (if q < 2 then (if neg then [0, 1] else [1, 0]) else [0, 0]) ++
  (if q = 1 then (if neg then [2, 0] else [0, 2])
    else if q = 3 then (if neg then [0, 2] else [2, 0])
    else [0, 0])

private theorem sweepCoefs_spec (top digitTop len : ℕ) (neg : Bool) (q : Fin 4) :
    SweepCoefs (sqDistSweep top digitTop len neg q) (sweepCoefs neg q.val) := by
  fin_cases q <;> cases neg <;> simp [SweepCoefs, sqDistSweep, sweepCoefs] <;> ring

/-- A call of a pass with the coefficients of a phase. -/
abbrev callSweep (proc : ℕ) (neg : Bool) (q : ℕ) : Stmt :=
  .seq (.call 3 proc ((sweepCoefs neg q).map .const)) (.assign 3 (.const 0))

/-- A call of the key test in a mode: with `0` it flips the entry, with `1` it adds the entry
to the result bit (local register `2`). -/
abbrev callKey (proc mode : ℕ) : Stmt :=
  .seq (.call 3 proc [.const mode]) <|
  .seq (if mode = 1 then .assign 2 (.mod (.add (.reg 2) (.reg 3)) (.const 2)) else .skip)
    (.assign 3 (.const 0))

/-- The work of a phase of the vertex test once the visited value is in its global register: the
key test at the start of a block of sixteen phases; the pass of the second stage at the start of a
block of four; the pass of the first stage; and the visited value cleared. The local registers are
an argument, a cleared register, the result bit and a scratch register. -/
@[expose] def vertexPhaseRest (ix : VertexEqIndex) (p : Fin 64) : Stmt :=
  .seq (if p.val % 16 = 0 then callKey ix.key (p.val / 16 % 2) else .skip) <|
  .seq (if p.val % 4 = 0 then callSweep ix.sweep₂ (decide (p.val / 16 % 2 = 1)) (p.val / 4 % 4)
    else .skip) <|
  .seq (callSweep ix.sweep₁ (decide (p.val / 4 % 4 % 2 = 1)) (p.val % 4))
    (.store (ix.base + 5) (.const 0))

/-- One phase of the vertex test: the visit of an endpoint, stored in the global register of the
visited value, and the work of the phase (`Cslib.Catalytic.vertexPhaseRest`). The local registers
are the argument, the visited value, the result bit and a scratch register. -/
@[expose] def vertexEqPhase (ix : VertexEqIndex) (p : Fin 64) : Stmt :=
  .seq (.call 1 ix.visit [.reg 0, .const (p.val % 2)]) <|
  .seq (.store (ix.base + 5) (.reg 1)) <| .seq (.assign 1 (.const 0)) (vertexPhaseRest ix p)

/-- **The catalytic vertex test, as a procedure.** Its argument `u` is passed to the endpoints;
its value is `1` if the endpoints are equal and `0` otherwise. -/
@[expose] def vertexEqBody (ix : VertexEqIndex) : Stmt :=
  .seq (.assign 3 (.const 0)) <|
  .seq ((List.finRange 64).foldr (fun p s => .seq (vertexEqPhase ix p) s) .skip)
    (.assign 0 (.reg 2))

/-- The work of the phases `k ≤ p < k + n`, selected by the value `p` of local register `0`
(`Cslib.Catalytic.vertexPhaseRest`). -/
@[expose] def vertexPhaseSwitch (ix : VertexEqIndex) : ℕ → ℕ → Stmt
  | _, 0 => .skip
  | k, n + 1 => .ite (.reg 0) (.const (k + 1))
      (if h : k < 64 then vertexPhaseRest ix ⟨k, h⟩ else .skip) (vertexPhaseSwitch ix (k + 1) n)

/-- **A phase at an endpoint.** Called with a phase `p < 64` and a visited value `v`, the procedure
stores `v` in the global register of the visited value, does the work of phase `p` on the memory of
the test, and returns the bit that the phase adds to the result. A visit that runs at an endpoint
calls it there (`Cslib.Catalytic.vertexEqLeafBody`), so that the endpoint is never returned. -/
@[expose] def vertexPhaseBody (ix : VertexEqIndex) : Stmt :=
  .seq (.store (ix.base + 5) (.reg 1)) <| .seq (.assign 1 (.const 0)) <|
  .seq (.assign 3 (.const 0)) <| .seq (vertexPhaseSwitch ix 0 64) (.assign 0 (.reg 2))

/-- One phase of the vertex test whose visits run the phase at the endpoint: the visit, called with
the argument, the side and the phase, returns the bit of the phase, which is added to the result
bit. -/
@[expose] def vertexEqLeafPhase (ix : VertexEqIndex) (p : Fin 64) : Stmt :=
  .seq (.call 3 ix.visit [.reg 0, .const (p.val % 2), .const p.val]) <|
  .seq (.assign 2 (.mod (.add (.reg 2) (.reg 3)) (.const 2))) (.assign 3 (.const 0))

/-- **The catalytic vertex test with the phases at the endpoints, as a procedure.** As
`Cslib.Catalytic.vertexEqBody`, but no endpoint is returned to the test: phase `p` calls the visit
with the argument `u`, the side `p % 2` and `p`, and the visit is to run phase `p` while it is at
the endpoint (by a call of `Cslib.Catalytic.vertexPhaseBody`) and to return only the bit of the
phase. Across the visits the test keeps `u`, the result bit and a scratch register. -/
@[expose] def vertexEqLeafBody (ix : VertexEqIndex) : Stmt :=
  .seq (.assign 3 (.const 0)) <|
  .seq ((List.finRange 64).foldr (fun p s => .seq (vertexEqLeafPhase ix p) s) .skip)
    (.assign 0 (.reg 2))

/-- **Endpoints from primitives.** With side `0` (local register `1`) the procedure returns the
value of primitive `k₀` on the arguments `args₀`, with side `1` that of primitive `k₁` on `args₁`.
The arguments are expressions in the argument `u` of the test (local register `0`) and the side. -/
@[expose] def primVisitBody (k₀ k₁ : ℕ) (args₀ args₁ : List Expr) : Stmt :=
  .ite (.reg 1) (.const 1) (.prim 0 k₀ args₀) (.prim 0 k₁ args₁)

/-- The endpoint of `Cslib.Catalytic.primVisitBody` from primitive `k` on the arguments `args`, for
the argument `u` and the side `s`, on the input word `w`. -/
@[expose] def primEndpoint (P : WithCalls) (w : List Bool) (k : ℕ) (args : List Expr) (u s : ℕ) :
    ℕ :=
  (P.prim k).f (args.map (·.eval [u, s]), w)

/-! #### Registers of a block in a list of global registers -/

private theorem write_append (pre l : List ℕ) (k v : ℕ) :
    write (pre ++ l) (pre.length + k) v = pre ++ write l k v := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    rw [List.cons_append, List.length_cons, show pre.length + 1 + k = (pre.length + k) + 1 by omega]
    simp [write, ih]

private theorem write_append_zero (pre l : List ℕ) (v : ℕ) :
    write (pre ++ l) pre.length v = pre ++ write l 0 v := by
  simpa using write_append pre l 0 v

private theorem write_write (r : List ℕ) (i a b : ℕ) : write (write r i a) i b = write r i b := by
  induction i generalizing r with
  | zero => cases r <;> simp [write]
  | succ i ih => cases r <;> simp [write, ih]

private theorem getD_append_length (pre l : List ℕ) (k : ℕ) :
    (pre ++ l).getD (pre.length + k) 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-! #### Well-formed memories -/

/-- The lengths and bounds of the stored memory of a catalytic state. -/
private abbrev Wf (w : VertexWidths) (m : VertexMemory) : Prop :=
  m.reg₁.length = w.len₁ ∧ (∀ x ∈ m.reg₁, x < w.top₁ + 1) ∧ m.acc₁ < w.top₁ + 1 ∧
    m.reg₂.length = w.len₂ ∧ (∀ x ∈ m.reg₂, x < w.top₂ + 1) ∧ m.acc₂ < w.top₂ + 1 ∧
    m.table.length = w.top₂ + 1 ∧ ∀ x ∈ m.table, x < 2

private theorem wf_ofState {B n : ℕ} (T : VertexCatState B n) :
    Wf (vertexWidths B n) (.ofState T) := by
  obtain ⟨T₁, T₂, W⟩ := T
  have h₁ : 2 ^ outerAccBits B n - 1 + 1 = 2 ^ outerAccBits B n :=
    Nat.sub_add_cancel Nat.one_le_two_pow
  have h₂ : 2 ^ innerAccBits B n - 1 + 1 = 2 ^ innerAccBits B n :=
    Nat.sub_add_cancel Nat.one_le_two_pow
  simp only [Wf, VertexMemory.ofState, vertexWidths, residues, h₁, h₂, List.length_ofFn,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  and_intros <;> first | trivial | (intro i; exact ZMod.val_lt _) | exact ZMod.val_lt _

private theorem le_vertexCatBits' (B n : ℕ) :
    outerAccBits B n ≤ vertexCatBits B n ∧ innerAccBits B n ≤ vertexCatBits B n ∧
      outerDigits B n ≤ vertexCatBits B n ∧ innerDigits B n ≤ vertexCatBits B n ∧
      2 ^ innerAccBits B n ≤ vertexCatBits B n ∧
      outerDigits B n * outerAccBits B n ≤ vertexCatBits B n ∧
      innerDigits B n * innerAccBits B n ≤ vertexCatBits B n := by
  have h₁ := Nat.le_mul_of_pos_right (outerDigits B n)
    (show 0 < outerAccBits B n by simp [outerAccBits])
  have h₂ := Nat.le_mul_of_pos_right (innerDigits B n)
    (show 0 < innerAccBits B n by simp [innerAccBits])
  simp only [vertexCatBits, Nat.succ_mul]
  generalize 2 ^ innerAccBits B n = t
  omega

/-- The sizes of the parameters of the test, against the bits of the catalytic state. -/
private theorem vertexWidths_le (B n : ℕ) :
    let w := vertexWidths B n
    (w.top₁ + 1) ^ w.len₁ ≤ 2 ^ vertexCatBits B n ∧ w.top₁ + 1 ≤ 2 ^ vertexCatBits B n ∧
      w.digitTop₁ + 1 ≤ 2 ^ vertexCatBits B n ∧ w.len₁ ≤ vertexCatBits B n ∧
      (w.top₂ + 1) ^ w.len₂ ≤ 2 ^ vertexCatBits B n ∧ w.top₂ + 1 ≤ vertexCatBits B n ∧
      w.digitTop₂ + 1 ≤ 2 ^ vertexCatBits B n ∧ w.len₂ ≤ vertexCatBits B n ∧ 1 < w.top₁ + 1 ∧
      1 < w.top₂ + 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := le_vertexCatBits' B n
  have hq₁ : outerChunkBits B ≤ outerAccBits B n := by simp only [outerAccBits]; omega
  have hq₂ : innerChunkBits B ≤ innerAccBits B n := by simp only [innerAccBits]; omega
  have hk₁ : 0 < outerAccBits B n := by simp [outerAccBits]
  have hk₂ : 0 < innerAccBits B n := by simp [innerAccBits]
  have e (k : ℕ) : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
  have hp {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
  have h1 {k : ℕ} (hk : 0 < k) : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  simp only [vertexWidths, e, ← pow_mul]
  refine ⟨hp (by rw [Nat.mul_comm]; exact h₆), hp h₁, hp (hq₁.trans h₁), h₃,
    hp (by rw [Nat.mul_comm]; exact h₇), h₅, hp (hq₂.trans h₂), h₄, h1 hk₁, h1 hk₂⟩

private theorem bounded_block {B n K : ℕ} (hK : vertexCatBits B n < K) {m : VertexMemory}
    (hm : Wf (vertexWidths B n) m) {val : ℕ} (hval : val < 2 ^ K) :
    Bounded K (vertexBlock (vertexWidths B n) m val) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := vertexWidths_le B n
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := hm
  have hVK : 2 ^ vertexCatBits B n < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) hK
  have hV : vertexCatBits B n < 2 ^ vertexCatBits B n := Nat.lt_two_pow_self
  have p₁ := Nat.ofDigits_lt_base_pow_length e₉ m₂
  have p₂ := Nat.ofDigits_lt_base_pow_length e₁₀ m₅
  have p₃ := Nat.ofDigits_lt_base_pow_length (by norm_num) m₈
  rw [m₁] at p₁
  rw [m₄] at p₂
  rw [m₇] at p₃
  have p₄ : 2 ^ ((vertexWidths B n).top₂ + 1) ≤ 2 ^ vertexCatBits B n :=
    Nat.pow_le_pow_right (by norm_num) e₆
  simp only [Bounded, vertexBlock, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega

/-! #### The phases -/

private theorem width_le_one {u c : ℕ} (hc : c < 2) : width [u, 0, c, 0] ≤ width [u, 0, 1, 0] := by
  interval_cases c <;> simp


section Phase

variable {P : WithCalls} {word : List Bool} {W G K : ℕ} (ix : VertexEqIndex) {B n₀ : ℕ}
  {pre post : List ℕ}

/-- The global registers with the block of the test holding a memory and a visited value. -/
private abbrev glob (B n₀ : ℕ) (pre post : List ℕ) (m : VertexMemory) (val : ℕ) : List ℕ :=
  pre ++ (vertexBlock (vertexWidths B n₀) m val ++ post)

private theorem glob_getD (hpre : pre.length = ix.base) (m : VertexMemory) (val k : ℕ)
    (hk : k < 12) : (glob B n₀ pre post m val).getD (ix.base + k) 0 =
      (vertexBlock (vertexWidths B n₀) m val).getD k 0 := by
  rw [← hpre, getD_append_length]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [vertexBlock]; omega :
    k < (vertexBlock (vertexWidths B n₀) m val).length)]

private theorem glob_write (hpre : pre.length = ix.base) (m : VertexMemory) (val k z : ℕ) :
    write (glob B n₀ pre post m val) (ix.base + k) z =
      pre ++ write (vertexBlock (vertexWidths B n₀) m val ++ post) k z := by
  rw [← hpre, write_append]

private theorem glob_length (m : VertexMemory) (val : ℕ) :
    (glob B n₀ pre post m val).length = pre.length + 12 + post.length := by
  simp [vertexBlock]; omega

private theorem bounded_glob (hK : vertexCatBits B n₀ < K) (hpreK : Bounded K pre)
    (hpostK : Bounded K post) {m : VertexMemory} (hm : Wf (vertexWidths B n₀) m) {val : ℕ}
    (hval : val < 2 ^ K) : Bounded K (glob B n₀ pre post m val) := by
  intro z hz
  simp only [List.mem_append] at hz
  rcases hz with hz | hz | hz
  exacts [hpreK z hz, bounded_block hK hm hval z hz, hpostK z hz]

variable (hpre : pre.length = ix.base) (hK : vertexCatBits B n₀ < K) (hpreK : Bounded K pre)
  (hpostK : Bounded K post) (hG : (pre.length + 12 + post.length) * (2 * K + 1) ≤ G)
  (hW : 14 * (2 * K + 1) ≤ W)
include hpre hK hpreK hpostK hG hW

omit hpre in
private theorem fits_glob {m : VertexMemory} (hm : Wf (vertexWidths B n₀) m) {val : ℕ}
    (hval : val < 2 ^ K) {r : List ℕ} (hr : Bounded K r) (hl : r.length ≤ 14) :
    Fits W G (glob B n₀ pre post m val, r) :=
  fits_of_bounded (bounded_glob hK hpreK hpostK hm hval) (by rw [glob_length]; exact hG) hr
    ((Nat.mul_le_mul_right _ hl).trans hW)

/-- A call of the pass of the first stage. -/
private theorem runs_callOuter (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁) {m : VertexMemory}
    (hm : Wf (vertexWidths B n₀) m) {v : ℕ} (hv : v < 2 ^ K) (neg : Bool) (q : Fin 4)
    {r : List ℕ} (hr : Bounded K r) (hrl : r.length = 4) {nb : ℕ} (hn : width r + 1 ≤ nb) :
    P.Runs word W G (callSweep ix.sweep₁ neg q.val) (glob B n₀ pre post m v, r) nb
      (glob B n₀ pre post (m.outer (vertexWidths B n₀) neg q v) v, write r 3 0) ∧
      Wf (vertexWidths B n₀) (m.outer (vertexWidths B n₀) neg q v) := by
  set vw := vertexWidths B n₀
  obtain ⟨e₁, e₂, e₃, e₄, -, e₆, -, -, e₉, e₁₀⟩ := vertexWidths_le B n₀
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := hm
  have hVK : 2 ^ vertexCatBits B n₀ < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) hK
  have hV : vertexCatBits B n₀ < 2 ^ vertexCatBits B n₀ := Nat.lt_two_pow_self
  have hgd (k : ℕ) (hk : k < 12) := glob_getD (B := B) (n₀ := n₀) (post := post) ix hpre m v k hk
  have hcs := sweepCoefs_spec vw.top₁ vw.digitTop₁ vw.len₁ neg q
  set sw := sqDistSweep vw.top₁ vw.digitTop₁ vw.len₁ neg q
  have hcsK : Bounded K (sweepCoefs neg q.val) := by
    have h2 : 2 < 2 ^ K := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    intro z hz
    simp only [sweepCoefs, List.mem_append] at hz
    split_ifs at hz <;> simp at hz <;> omega
  obtain ⟨r', hr', hr'K⟩ := runs_sweepBody (P := P) (w := word) (n := 0) (K := K) (W := W) (G := G)
    ix.stage₁ (g := glob B n₀ pre post m v) (sw := sw) (rl := m.reg₁) (acc := m.acc₁) (v := v)
    hcs ((hgd 6 (by norm_num)).trans rfl) ((hgd 7 (by norm_num)).trans rfl)
    ((hgd 8 (by norm_num)).trans rfl) ((hgd 0 (by norm_num)).trans rfl)
    ((hgd 1 (by norm_num)).trans rfl) ((hgd 5 (by norm_num)).trans rfl) m₁ m₂ m₃ e₉
    (bounded_glob hK hpreK hpostK ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ hv)
    hcsK (by rw [glob_length]; exact hG) hW
    (by simp only [glob_length]; omega)
    (show (vw.top₁ + 1) ^ vw.len₁ < 2 ^ K ∧ vw.top₁ + 1 < 2 ^ K ∧ vw.digitTop₁ + 1 < 2 ^ K ∧
      vw.len₁ < 2 ^ K from ⟨lt_of_le_of_lt e₁ hVK, lt_of_le_of_lt e₂ hVK, lt_of_le_of_lt e₃ hVK,
        lt_of_le_of_lt e₄ (hV.trans hVK)⟩)
  have hm' : Wf vw (m.outer vw neg q v) := by
    obtain ⟨h₁, h₂, h₃, -⟩ := sweepState_bounds (v := v) sw m.reg₁ m₃ vw.len₁
    refine ⟨?_, h₂, h₃, m₄, m₅, m₆, m₇, m₈⟩
    simp only [VertexMemory.outer]
    rw [show sw.run m.reg₁ m.acc₁ v = sweepState sw m.reg₁ m.acc₁ v vw.len₁ from rfl, h₁, m₁]
    simp
  have hargs : ((sweepCoefs neg q.val).map Expr.const).map (·.eval r) = sweepCoefs neg q.val := by
    simp [List.map_map, Function.comp_def]
  have hg' : write (write (glob B n₀ pre post m v) ix.base
      (Nat.ofDigits (sw.top + 1) (sw.run m.reg₁ m.acc₁ v).reg)) (ix.base + 1)
      (sw.run m.reg₁ m.acc₁ v).acc = glob B n₀ pre post (m.outer vw neg q v) v := by
    rw [← hpre, glob, write_append_zero, write_append pre _ 1]
    simp only [glob, vertexBlock, write, List.tail_cons, List.headD_cons, VertexMemory.outer]
    rfl
  rw [hg'] at hr'
  have hr3 : Bounded K (write r 3 (r'.getD 0 0)) :=
    bounded_write hr (getD_lt_of_bounded hr'K 0)
  have hl3 : (write r 3 (r'.getD 0 0)).length ≤ 14 := by
    rw [length_write_of_lt (by omega)]; omega
  refine ⟨.seq (.call (fits_glob hK hpreK hpostK hG hW ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩
      hv hr (by omega)) (by rw [hs₁, hargs]; exact hr')
      (fits_glob hK hpreK hpostK hG hW hm' hv hr3 hl3) (by omega)) ?_, hm'⟩
  have := Runs.assign (P := P) (w := word) (n := nb) (i := 3) (e := .const 0)
    (fits_glob hK hpreK hpostK hG hW hm' hv hr3 hl3)
    (fits_glob hK hpreK hpostK hG hW hm' hv (bounded_write hr3 (Nat.two_pow_pos K))
      (by rw [length_write, length_write_of_lt (by omega)]; omega))
  simpa [write_write] using this

/-- A call of the pass of the second stage; it reads the accumulator of the first. -/
private theorem runs_callInner (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂) {m : VertexMemory}
    (hm : Wf (vertexWidths B n₀) m) {v : ℕ} (hv : v < 2 ^ K) (neg : Bool) (q : Fin 4)
    {r : List ℕ} (hr : Bounded K r) (hrl : r.length = 4) {nb : ℕ} (hn : width r + 1 ≤ nb) :
    P.Runs word W G (callSweep ix.sweep₂ neg q.val) (glob B n₀ pre post m v, r) nb
      (glob B n₀ pre post (m.inner (vertexWidths B n₀) neg q) v, write r 3 0) ∧
      Wf (vertexWidths B n₀) (m.inner (vertexWidths B n₀) neg q) := by
  set vw := vertexWidths B n₀
  obtain ⟨-, -, -, -, e₅, e₆, e₇, e₈, -, e₁₀⟩ := vertexWidths_le B n₀
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := hm
  have hVK : 2 ^ vertexCatBits B n₀ < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) hK
  have hV : vertexCatBits B n₀ < 2 ^ vertexCatBits B n₀ := Nat.lt_two_pow_self
  have hgd (k : ℕ) (hk : k < 12) := glob_getD (B := B) (n₀ := n₀) (post := post) ix hpre m v k hk
  have hcs := sweepCoefs_spec vw.top₂ vw.digitTop₂ vw.len₂ neg q
  set sw := sqDistSweep vw.top₂ vw.digitTop₂ vw.len₂ neg q
  have hcsK : Bounded K (sweepCoefs neg q.val) := by
    have h2 : 2 < 2 ^ K := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    intro z hz
    simp only [sweepCoefs, List.mem_append] at hz
    split_ifs at hz <;> simp at hz <;> omega
  obtain ⟨r', hr', hr'K⟩ := runs_sweepBody (P := P) (w := word) (n := 0) (K := K) (W := W) (G := G)
    ix.stage₂ (g := glob B n₀ pre post m v) (sw := sw) (rl := m.reg₂) (acc := m.acc₂)
    (v := m.acc₁)
    hcs ((hgd 9 (by norm_num)).trans rfl) ((hgd 10 (by norm_num)).trans rfl)
    ((hgd 11 (by norm_num)).trans rfl) ((hgd 2 (by norm_num)).trans rfl)
    ((hgd 3 (by norm_num)).trans rfl) ((hgd 1 (by norm_num)).trans rfl) m₄ m₅ m₆ e₁₀
    (bounded_glob hK hpreK hpostK ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ hv)
    hcsK (by rw [glob_length]; exact hG) hW
    (by simp only [glob_length]; omega)
    (show (vw.top₂ + 1) ^ vw.len₂ < 2 ^ K ∧ vw.top₂ + 1 < 2 ^ K ∧ vw.digitTop₂ + 1 < 2 ^ K ∧
      vw.len₂ < 2 ^ K from ⟨lt_of_le_of_lt e₅ hVK, lt_of_le_of_lt e₆ (hV.trans hVK),
        lt_of_le_of_lt e₇ hVK, lt_of_le_of_lt e₈ (hV.trans hVK)⟩)
  have hm' : Wf vw (m.inner vw neg q) := by
    obtain ⟨h₁, h₂, h₃, -⟩ := sweepState_bounds (v := m.acc₁) sw m.reg₂ m₆ vw.len₂
    refine ⟨m₁, m₂, m₃, ?_, h₂, h₃, m₇, m₈⟩
    simp only [VertexMemory.inner]
    rw [show sw.run m.reg₂ m.acc₂ m.acc₁ = sweepState sw m.reg₂ m.acc₂ m.acc₁ vw.len₂ from rfl, h₁,
      m₄]
    simp
  have hargs : ((sweepCoefs neg q.val).map Expr.const).map (·.eval r) = sweepCoefs neg q.val := by
    simp [List.map_map, Function.comp_def]
  have hg' : write (write (glob B n₀ pre post m v) (ix.base + 2)
      (Nat.ofDigits (sw.top + 1) (sw.run m.reg₂ m.acc₂ m.acc₁).reg)) (ix.base + 3)
      (sw.run m.reg₂ m.acc₂ m.acc₁).acc = glob B n₀ pre post (m.inner vw neg q) v := by
    rw [← hpre, glob, write_append pre _ 2, write_append pre _ 3]
    simp only [glob, vertexBlock, write, List.tail_cons, List.headD_cons, VertexMemory.inner]
    rfl
  rw [hg'] at hr'
  have hr3 : Bounded K (write r 3 (r'.getD 0 0)) :=
    bounded_write hr (getD_lt_of_bounded hr'K 0)
  have hl3 : (write r 3 (r'.getD 0 0)).length ≤ 14 := by
    rw [length_write_of_lt (by omega)]; omega
  refine ⟨.seq (.call (fits_glob hK hpreK hpostK hG hW ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩
      hv hr (by omega)) (by rw [hs₂, hargs]; exact hr')
      (fits_glob hK hpreK hpostK hG hW hm' hv hr3 hl3) (by omega)) ?_, hm'⟩
  have := Runs.assign (P := P) (w := word) (n := nb) (i := 3) (e := .const 0)
    (fits_glob hK hpreK hpostK hG hW hm' hv hr3 hl3)
    (fits_glob hK hpreK hpostK hG hW hm' hv (bounded_write hr3 (Nat.two_pow_pos K))
      (by rw [length_write, length_write_of_lt (by omega)]; omega))
  simpa [write_write] using this

/-- A call of the key test. -/
private theorem runs_callKey (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3))
    {m : VertexMemory} (hm : Wf (vertexWidths B n₀) m) {v : ℕ} (hv : v < 2 ^ K) (kp : Fin 4)
    (l : ZMod 2) {u : ℕ} (hu : u < 2 ^ K) {nb : ℕ} (hn : width [u, 0, l.val, 0] + 1 ≤ nb) :
    P.Runs word W G (callKey ix.key (kp.val % 2)) (glob B n₀ pre post m v, [u, 0, l.val, 0]) nb
      (glob B n₀ pre post (VertexMemory.key kp (m, l)).1 v,
        [u, 0, (VertexMemory.key kp (m, l)).2.val, 0]) ∧
      Wf (vertexWidths B n₀) (VertexMemory.key kp (m, l)).1 := by
  obtain ⟨-, -, -, -, -, e₆, -, -, -, -⟩ := vertexWidths_le B n₀
  set vw := vertexWidths B n₀
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := hm
  have hm : Wf vw m := ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩
  have hV : vertexCatBits B n₀ < 2 ^ vertexCatBits B n₀ := Nat.lt_two_pow_self
  have h2K : 2 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' le_rfl
  have hgd (k : ℕ) (hk : k < 12) := glob_getD (B := B) (n₀ := n₀) (post := post) ix hpre m v k hk
  have hl2 : l.val < 2 := ZMod.val_lt l
  set t := m.table.getD m.acc₂ 0 with ht
  have ht2 : t < 2 := by
    rw [ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact m₈ _ (List.getElem_mem _)
  have hloc {a b c d : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K) (hc : c < 2 ^ K) (hd : d < 2 ^ K) :
      Bounded K [a, b, c, d] := by
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) <;> assumption
  have hfit {m' : VertexMemory} (hm' : Wf vw m') (c d : ℕ) (hc : c < 2 ^ K) (hd : d < 2 ^ K) :
      Fits W G (glob B n₀ pre post m' v, [u, 0, c, d]) :=
    fits_glob hK hpreK hpostK hG hW hm' hv (hloc hu (by omega) hc hd) (by simp)
  have hmd : kp.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r', hr', hr'0⟩ := runs_keyBody (P := P) (w := word) (n := 0) (K := K) (W := W) (G := G)
    (ix.base + 4) (ix.base + 3) (g := glob B n₀ pre post m v) (tl := m.table) (a := m.acc₂)
    (mode := kp.val % 2) ((hgd 4 (by norm_num)).trans rfl) ((hgd 3 (by norm_num)).trans rfl)
    (by omega) m₈ hmd (bounded_glob hK hpreK hpostK hm hv) (by rw [glob_length]; exact hG)
    ((Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 14)).trans hW)
    (by simp only [glob_length]; omega) (by omega)
  have hcall := fun (hfit₂ : Fits W G (_, write [u, 0, l.val, 0] 3 (r'.getD 0 0))) =>
    Runs.call (i := 3) (args := [.const (kp.val % 2)]) (n := nb)
      (hfit hm _ _ (by omega) (by omega)) (by rw [hk]; exact hr') hfit₂ (by omega)
  rw [hr'0, ← ht] at hcall
  have hw3 : write [u, 0, l.val, 0] 3 t = [u, 0, l.val, t] := rfl
  rw [hw3] at hcall
  rcases Nat.mod_two_eq_zero_or_one kp.val with h | h
  · -- flip the entry
    have hm' : Wf vw { m with table := m.table.set m.acc₂ (1 - t) } := by
      refine ⟨m₁, m₂, m₃, m₄, m₅, m₆, by simpa using m₇, fun x hx => ?_⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      exacts [m₈ x hx, by omega]
    have hg : (if kp.val % 2 = 0 then write (glob B n₀ pre post m v) (ix.base + 4)
        (Nat.ofDigits 2 (m.table.set m.acc₂ (1 - t))) else glob B n₀ pre post m v) =
        glob B n₀ pre post { m with table := m.table.set m.acc₂ (1 - t) } v := by
      rw [ite_eq_left h, ← hpre, glob, write_append pre _ 4]
      simp only [glob, vertexBlock, List.cons_append, List.nil_append, write, List.tail_cons,
      List.headD_cons]
    have hkey :
        VertexMemory.key kp (m, l) = ({ m with table := m.table.set m.acc₂ (1 - t) }, l) := by
      simp [VertexMemory.key, h, ht]
    rw [hg] at hcall
    rw [hkey]
    refine ⟨?_, hm'⟩
    simp only [callKey, h, Nat.zero_ne_one, ↓reduceIte]
    rw [h] at hcall
    have h₁ := hfit hm' l.val t (by omega) (by omega)
    exact .seq (hcall h₁) (.seq (.skip h₁) (.assign h₁ (hfit hm' l.val 0 (by omega) (by omega))))
  · -- add the entry to the bit
    have hkey : VertexMemory.key kp (m, l) = (m, l + (t : ZMod 2)) := by
      simp [VertexMemory.key, h, ht]
    have hval : (l + (t : ZMod 2)).val = (l.val + t) % 2 := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt ht2]
    rw [ite_eq_right_of_eq_false _ _ (by simp [h])] at hcall
    rw [hkey, hval]
    refine ⟨?_, hm⟩
    simp only [callKey, h, ↓reduceIte]
    rw [h] at hcall
    have hc : (l.val + t) % 2 < 2 ^ K := by omega
    have h₁ := hfit hm l.val t (by omega) (by omega)
    have h₂ := hfit hm _ t hc (by omega)
    exact .seq (hcall h₁) (.seq (.assign h₁ h₂) (.assign h₂ (hfit hm _ 0 hc (by omega))))


/-- **The work of a phase** follows the visit of the vertex test on stored numbers, once the visited
value is in its global register. -/
private theorem runs_phaseRest (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁)
    (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂)
    (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3)) {u val nb : ℕ}
    (hu : u < 2 ^ K) (hvK : val < 2 ^ K) (hn : width [u, 0, 1, 0] + 1 ≤ nb) (p : Fin 64)
    (T : VertexCatState B n₀) (l : ZMod 2) :
    P.Runs word W G (vertexPhaseRest ix p) (glob B n₀ pre post (.ofState T) val, [u, 0, l.val, 0])
      nb (glob B n₀ pre post (.ofState ((vertexEqProc B n₀).step p val (T, l)).1) 0,
        [u, 0, ((vertexEqProc B n₀).step p val (T, l)).2.val, 0]) := by
  set vw := vertexWidths B n₀
  have hm := wf_ofState T
  have hl2 : l.val < 2 := ZMod.val_lt l
  have h2K : 2 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' le_rfl
  have hloc {a b c d : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K) (hc : c < 2 ^ K) (hd : d < 2 ^ K) :
      Bounded K [a, b, c, d] := by
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> assumption
  have hfit {m : VertexMemory} (hm : Wf vw m) (v : ℕ) (hv : v < 2 ^ K) (b c : ℕ)
      (hb : b < 2 ^ K) (hc : c < 2 ^ K) : Fits W G (glob B n₀ pre post m v, [u, b, c, 0]) :=
    fits_glob hK hpreK hpostK hG hW hm hv (hloc hu hb hc (by omega)) (by simp)
  have hw (c : ℕ) (hc : c < 2) : width [u, 0, c, 0] + 1 ≤ nb := by
    have := width_le_one (u := u) hc; omega
  -- the key test
  set s₁ := VertexMemory.keyStep p (.ofState T, l) with hs₁def
  have hkey : P.Runs word W G (if p.val % 16 = 0 then callKey ix.key (p.val / 16 % 2) else .skip)
      (glob B n₀ pre post (.ofState T) val, [u, 0, l.val, 0]) nb
      (glob B n₀ pre post s₁.1 val, [u, 0, s₁.2.val, 0]) ∧ Wf vw s₁.1 := by
    by_cases h : p.val % 16 = 0
    · rw [ite_eq_left h]
      have e : s₁ = VertexMemory.key (vertexPhase p).key (.ofState T, l) := by
        rw [hs₁def, VertexMemory.keyStep, ite_eq_left h]
      rw [e]
      exact runs_callKey ix hpre hK hpreK hpostK hG hW hk hm hvK (vertexPhase p).key l hu (hw _ hl2)
    · rw [ite_eq_right h]
      have e : s₁ = (.ofState T, l) := by rw [hs₁def, VertexMemory.keyStep, ite_eq_right h]
      rw [e]
      exact ⟨.skip (hfit hm val hvK 0 l.val (by omega) (by omega)), hm⟩
  obtain ⟨hkey, hm₁⟩ := hkey
  have hl₁ : s₁.2.val < 2 := ZMod.val_lt _
  -- the second stage
  set m₂ := s₁.1.innerStep vw p with hm₂def
  have hinner : P.Runs word W G (if p.val % 4 = 0 then
      callSweep ix.sweep₂ (decide (p.val / 16 % 2 = 1)) (p.val / 4 % 4) else .skip)
      (glob B n₀ pre post s₁.1 val, [u, 0, s₁.2.val, 0]) nb
      (glob B n₀ pre post m₂ val, [u, 0, s₁.2.val, 0]) ∧ Wf vw m₂ := by
    by_cases h : p.val % 4 = 0
    · rw [ite_eq_left h]
      have e :
          m₂ = s₁.1.inner vw (decide ((vertexPhase p).key.val % 2 = 1)) (vertexPhase p).inner := by
        rw [hm₂def, VertexMemory.innerStep, ite_eq_left h]
      rw [e]
      exact runs_callInner ix hpre hK hpreK hpostK hG hW hs₂ hm₁ hvK _ (vertexPhase p).inner
        (hloc hu (by omega) (by omega) (by omega)) rfl (hw _ hl₁)
    · rw [ite_eq_right h]
      have e : m₂ = s₁.1 := by rw [hm₂def, VertexMemory.innerStep, ite_eq_right h]
      rw [e]
      exact ⟨.skip (hfit hm₁ val hvK 0 _ (by omega) (by omega)), hm₁⟩
  obtain ⟨hinner, hm₂⟩ := hinner
  -- the first stage
  obtain ⟨houter, hm₃⟩ := runs_callOuter ix hpre hK hpreK hpostK hG hW hs₁ hm₂ hvK
    (decide ((vertexPhase p).inner.val % 2 = 1)) (vertexPhase p).outer
    (hloc hu (by omega) (by omega) (by omega)) rfl (hw _ hl₁)
  set m₃ := m₂.outer vw (decide ((vertexPhase p).inner.val % 2 = 1)) (vertexPhase p).outer val
  have hst' : write (glob B n₀ pre post m₃ val) (ix.base + 5) 0 = glob B n₀ pre post m₃ 0 := by
    rw [← hpre, glob, write_append pre _ 5]
    simp only [glob, vertexBlock, List.cons_append, List.nil_append, write, List.tail_cons,
      List.headD_cons]
  have hstep : (m₃, s₁.2) = _ :=
    (show (nativeVertexProc vw).step p val (.ofState T, l) = (m₃, s₁.2) from rfl).symm.trans
      (nativeVertexProc_step B n₀ p val (T, l))
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj hstep
  rw [← e₁, ← e₂]
  have hclear : P.Runs word W G (.store (ix.base + 5) (.const 0))
      (glob B n₀ pre post m₃ val, [u, 0, s₁.2.val, 0]) nb
      (glob B n₀ pre post m₃ 0, [u, 0, s₁.2.val, 0]) :=
    hst' ▸ runs_store' rfl (hfit hm₃ val hvK 0 _ (by omega) (by omega))
      (hst' ▸ hfit hm₃ 0 (by omega) 0 _ (by omega) (by omega))
  exact .seq hkey (.seq hinner (.seq houter hclear))

/-- **One phase of the test** follows the visit of the vertex test on stored numbers. -/
private theorem runs_phase (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁)
    (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂)
    (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3)) {u x y Bv nb : ℕ}
    (hu : u < 2 ^ K) (hx : x < 2 ^ K) (hy : y < 2 ^ K)
    (hvisit : ∀ (T : VertexCatState B n₀) (s : ℕ), s < 2 →
      P.Triple word W G Bv (· = (glob B n₀ pre post (.ofState T) 0, [u, s])) (P.body ix.visit)
        fun z => z.1 = glob B n₀ pre post (.ofState T) 0 ∧ z.2.getD 0 0 = if s = 0 then x else y)
    (hn : width [u, 0, 1, 0] + 1 + Bv ≤ nb) (p : Fin 64) (T : VertexCatState B n₀) (l : ZMod 2) :
    P.Runs word W G (vertexEqPhase ix p) (glob B n₀ pre post (.ofState T) 0, [u, 0, l.val, 0]) nb
      (glob B n₀ pre post (.ofState ((vertexEqProc B n₀).step p
          (bif decide (p.val % 2 = 1) then y else x) (T, l)).1) 0,
        [u, 0, ((vertexEqProc B n₀).step p (bif decide (p.val % 2 = 1) then y else x) (T, l)).2.val,
          0]) := by
  set val := bif decide (p.val % 2 = 1) then y else x with hval
  have hvK : val < 2 ^ K := by rw [hval]; cases decide (p.val % 2 = 1) <;> assumption
  have hm := wf_ofState T
  have hl2 : l.val < 2 := ZMod.val_lt l
  have h2K : 2 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' le_rfl
  have hfit (v : ℕ) (hv : v < 2 ^ K) (b : ℕ) (hb : b < 2 ^ K) :
      Fits W G (glob B n₀ pre post (.ofState T) v, [u, b, l.val, 0]) := by
    refine fits_glob hK hpreK hpostK hG hW hm hv ?_ (by simp)
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> omega
  -- the visit
  have hside : (if p.val % 2 = 0 then x else y) = val := by
    rw [hval]; rcases Nat.mod_two_eq_zero_or_one p.val with h | h <;> simp [h]
  obtain ⟨⟨g₁, r₁⟩, hr₁, hg₁, hv₁⟩ := hvisit T (p.val % 2) (Nat.mod_lt _ (by norm_num)) _ rfl
  simp only at hg₁ hv₁
  subst hg₁
  rw [hside] at hv₁
  have hcall : P.Runs word W G (.call 1 ix.visit [.reg 0, .const (p.val % 2)])
      (glob B n₀ pre post (.ofState T) 0, [u, 0, l.val, 0]) nb
      (glob B n₀ pre post (.ofState T) 0, [u, val, l.val, 0]) := by
    have := Runs.call (i := 1) (p := ix.visit) (args := [.reg 0, .const (p.val % 2)]) (n := nb)
      (hfit 0 (by omega) 0 (by omega)) hr₁ (by rw [hv₁]; exact hfit 0 (by omega) val hvK)
      (by have := width_le_one (u := u) hl2; omega)
    rwa [hv₁] at this
  have hst : write (glob B n₀ pre post (.ofState T) 0) (ix.base + 5) val =
      glob B n₀ pre post (.ofState T) val := by
    rw [← hpre, glob, write_append pre _ 5]
    simp only [glob, vertexBlock, List.cons_append, List.nil_append, write, List.tail_cons,
      List.headD_cons]
  have hstore : P.Runs word W G (.store (ix.base + 5) (.reg 1))
      (glob B n₀ pre post (.ofState T) 0, [u, val, l.val, 0]) nb
      (glob B n₀ pre post (.ofState T) val, [u, val, l.val, 0]) :=
    hst ▸ runs_store' rfl (hfit 0 (by omega) val hvK) (hst ▸ hfit val hvK val hvK)
  exact .seq hcall (.seq hstore (.seq (.assign (hfit val hvK val hvK) (hfit val hvK 0 (by omega)))
    (runs_phaseRest ix hpre hK hpreK hpostK hG hW hs₁ hs₂ hk hu hvK (by omega) p T l)))

/-- The phases of a list run the vertex test on stored numbers. -/
private theorem runs_phases (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁)
    (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂)
    (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3)) {u x y Bv nb : ℕ}
    (hu : u < 2 ^ K) (hx : x < 2 ^ K) (hy : y < 2 ^ K)
    (hvisit : ∀ (T : VertexCatState B n₀) (s : ℕ), s < 2 →
      P.Triple word W G Bv (· = (glob B n₀ pre post (.ofState T) 0, [u, s])) (P.body ix.visit)
        fun z => z.1 = glob B n₀ pre post (.ofState T) 0 ∧ z.2.getD 0 0 = if s = 0 then x else y)
    (hn : width [u, 0, 1, 0] + 1 + Bv ≤ nb) (ps : List (Fin 64)) (T : VertexCatState B n₀)
    (l : ZMod 2) :
    ∃ (T' : VertexCatState B n₀) (l' : ZMod 2),
      ps.foldl (fun s p => (nativeVertexProc (vertexWidths B n₀)).step p
        (bif (nativeVertexProc (vertexWidths B n₀)).side p then y else x) s) (.ofState T, l) =
        (.ofState T', l') ∧
      P.Runs word W G (ps.foldr (fun p s => .seq (vertexEqPhase ix p) s) .skip)
        (glob B n₀ pre post (.ofState T) 0, [u, 0, l.val, 0]) nb
        (glob B n₀ pre post (.ofState T') 0, [u, 0, l'.val, 0]) := by
  induction ps generalizing T l with
  | nil =>
    refine ⟨T, l, rfl, .skip (fits_glob hK hpreK hpostK hG hW (wf_ofState T)
      (Nat.two_pow_pos K) ?_ (by simp))⟩
    have h2K : 2 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' le_rfl
    have := ZMod.val_lt l
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> omega
  | cons p ps ih =>
    obtain ⟨T', l', h, hr⟩ := ih ((vertexEqProc B n₀).step p
      (bif decide (p.val % 2 = 1) then y else x) (T, l)).1
      ((vertexEqProc B n₀).step p (bif decide (p.val % 2 = 1) then y else x) (T, l)).2
    refine ⟨T', l', ?_, .seq (runs_phase ix hpre hK hpreK hpostK hG hW hs₁ hs₂ hk hu hx hy hvisit
      hn p T l) hr⟩
    rw [List.foldl_cons, ← h]
    exact congrArg (ps.foldl _) (nativeVertexProc_step B n₀ p _ (T, l))

omit hpre in
/-- The endpoints from primitives meet the specification of `visit`. -/
private theorem primVisit_triple {k₀ k₁ : ℕ} {args₀ args₁ : List Expr}
    (hv : P.body ix.visit = primVisitBody k₀ k₁ args₀ args₁) {u : ℕ} (hu : u < 2 ^ K)
    (hx : primEndpoint P word k₀ args₀ u 0 < 2 ^ K)
    (hy : primEndpoint P word k₁ args₁ u 1 < 2 ^ K) (T : VertexCatState B n₀) (s : ℕ)
    (hs : s < 2) :
    P.Triple word W G 0 (· = (glob B n₀ pre post (.ofState T) 0, [u, s])) (P.body ix.visit)
      fun z => z.1 = glob B n₀ pre post (.ofState T) 0 ∧ z.2.getD 0 0 =
        if s = 0 then primEndpoint P word k₀ args₀ u 0 else primEndpoint P word k₁ args₁ u 1 := by
  rintro _ rfl
  rw [hv]
  have h2K : 2 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' le_rfl
  have hfit (a b : ℕ) (ha : a < 2 ^ K) (hb : b < 2 ^ K) :
      Fits W G (glob B n₀ pre post (.ofState T) 0, [a, b]) := by
    refine fits_glob hK hpreK hpostK hG hW (wf_ofState T) (Nat.two_pow_pos K) ?_ (by simp)
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> assumption
  interval_cases s
  · exact ⟨_, .ite_lt (by simp) (.prim (hfit u 0 hu (by omega)) (hfit _ 0 hx (by omega))),
      rfl, rfl⟩
  · exact ⟨_, .ite_ge (by simp) (.prim (hfit u 1 hu (by omega)) (hfit _ 1 hy (by omega))),
      rfl, rfl⟩

end Phase

/-- **The catalytic vertex test.** Let the program have the bodies of the test at the indices
`ix`, and let the endpoint procedure `ix.visit`, called with `u` and a side `s`, return `x` for
`s = 0` and `y` for `s = 1` and leave the global registers unchanged, while the twelve global
registers from `ix.base` on hold the stored form of any catalytic state `T`. Then the test, called
with `u`, returns `1` if `x = y` and `0` otherwise, and it restores all global registers. The
budget covers four local registers and the budget of the endpoints. -/
theorem vertexEqBody_triple {P : WithCalls} {word : List Bool} {W G K : ℕ} (ix : VertexEqIndex)
    {B n₀ : ℕ} {pre post : List ℕ} (hpre : pre.length = ix.base) (hK : vertexCatBits B n₀ < K)
    (hpreK : Bounded K pre) (hpostK : Bounded K post)
    (hG : (pre.length + 12 + post.length) * (2 * K + 1) ≤ G) (hW : 14 * (2 * K + 1) ≤ W)
    (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁) (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂)
    (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3)) {u x y Bv nb : ℕ}
    (hu : u < 2 ^ K) (hxK : x < 2 ^ K) (hyK : y < 2 ^ K) (hx : x < 2 ^ n₀) (hy : y < 2 ^ n₀)
    (hvisit : ∀ (T : VertexCatState B n₀) (s : ℕ), s < 2 →
      P.Triple word W G Bv
        (· = (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), [u, s]))
        (P.body ix.visit) fun z =>
          z.1 = pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post) ∧
            z.2.getD 0 0 = if s = 0 then x else y)
    (hn : width [u, 0, 1, 0] + 1 + Bv ≤ nb) (T : VertexCatState B n₀) :
    P.Triple word W G nb
      (· = (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), [u]))
      (vertexEqBody ix) fun z =>
        z.1 = pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post) ∧
          z.2.getD 0 0 = if x = y then 1 else 0 := by
  rintro _ rfl
  have h2K : 2 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' le_rfl
  obtain ⟨T', l', h, hr⟩ := runs_phases ix hpre hK hpreK hpostK hG hW hs₁ hs₂ hk hu hxK hyK hvisit
    hn (List.finRange 64) T 0
  have hrun := run_nativeVertexProc B n₀ hx hy T 0
  simp only [ExcursionProc.run, Fin.foldl_eq_finRange_foldl] at hrun
  rw [hrun] at h
  obtain ⟨hT, hl⟩ := Prod.mk.inj h
  rw [← hT, ← hl] at hr
  have hfit (a c : ℕ) (ha : a < 2 ^ K) (hc : c < 2 ^ K) {r : List ℕ} (hr : r = [a, 0, c, 0]) :
      Fits W G (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), r) := by
    subst hr
    refine fits_glob hK hpreK hpostK hG hW (wf_ofState T) (Nat.two_pow_pos K) ?_ (by simp)
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> omega
  have hv : ((0 : ZMod 2) + if x = y then 1 else 0).val = if x = y then 1 else 0 := by
    split <;> rfl
  rw [hv] at hr
  have hb : (if x = y then 1 else 0) < 2 ^ K := by split <;> omega
  have hfit₀ : Fits W G (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), [u]) :=
    fits_glob hK hpreK hpostK hG hW (wf_ofState T) (Nat.two_pow_pos K)
      (by simpa [Bounded] using hu) (by simp)
  exact ⟨_, .seq (.assign hfit₀ (hfit u 0 hu (by omega) rfl))
    (.seq hr (.assign (hfit u _ hu hb rfl) (hfit _ _ hb hb rfl))), rfl, rfl⟩


/-! ### The test with the phases at the endpoints -/

/-- The key test of a phase adds a bit to the result bit that does not depend on it. -/
private theorem keyStep_add (p : Fin 64) (m : VertexMemory) (l : ZMod 2) :
    VertexMemory.keyStep p (m, l) =
      ((VertexMemory.keyStep p (m, 0)).1, l + (VertexMemory.keyStep p (m, 0)).2) := by
  unfold VertexMemory.keyStep VertexMemory.key
  split_ifs <;> simp

/-- A phase of the vertex test adds a bit to the result bit that does not depend on it. -/
private theorem vertexEqProc_step_add {B n : ℕ} (p : Fin 64) (v : ℕ) (T : VertexCatState B n)
    (l : ZMod 2) :
    VertexMemory.ofState ((vertexEqProc B n).step p v (T, l)).1 =
        VertexMemory.ofState ((vertexEqProc B n).step p v (T, 0)).1 ∧
      ((vertexEqProc B n).step p v (T, l)).2 = l + ((vertexEqProc B n).step p v (T, 0)).2 := by
  have h₁ := nativeVertexProc_step B n p v (T, l)
  have h₀ := nativeVertexProc_step B n p v (T, 0)
  simp only [nativeVertexProc, VertexMemory.step] at h₁ h₀
  rw [keyStep_add p _ l] at h₁
  dsimp only at h₁
  obtain ⟨a₁, b₁⟩ := Prod.mk.inj h₁
  obtain ⟨a₀, b₀⟩ := Prod.mk.inj h₀
  exact ⟨a₁.symm.trans a₀, by rw [← b₁, ← b₀]⟩

section LeafPhase

variable {P : WithCalls} {word : List Bool} {W G K : ℕ} (ix : VertexEqIndex) {B n₀ : ℕ}
  {pre post : List ℕ}

/-- The selection of the work of a phase runs the work of the selected phase. -/
private theorem runs_vertexPhaseSwitch {p : ℕ} (hp : p < 64) {g r : List ℕ} (hr : r.getD 0 0 = p)
    {nb : ℕ} {x' : List ℕ × List ℕ}
    (h : P.Runs word W G (vertexPhaseRest ix ⟨p, hp⟩) (g, r) nb x') :
    ∀ k n, k ≤ p → p < k + n → P.Runs word W G (vertexPhaseSwitch ix k n) (g, r) nb x'
  | _, 0, _, h₂ => by omega
  | k, n + 1, h₁, h₂ => by
    by_cases hk : p < k + 1
    · obtain rfl : k = p := by omega
      exact .ite_lt (by change r.getD 0 0 < k + 1; omega) (by simpa [hp] using h)
    · exact .ite_ge (by change k + 1 ≤ r.getD 0 0; omega)
        (runs_vertexPhaseSwitch hp hr h (k + 1) n (by omega) (by omega))

variable (hpre : pre.length = ix.base) (hK : vertexCatBits B n₀ < K) (hpreK : Bounded K pre)
  (hpostK : Bounded K post) (hG : (pre.length + 12 + post.length) * (2 * K + 1) ≤ G)
  (hW : 14 * (2 * K + 1) ≤ W)
include hpre hK hpreK hpostK hG hW

omit hpre in
/-- One phase of the test whose visits run the phase at the endpoint. -/
private theorem runs_leafPhase {u x y Bv nb : ℕ} (hu : u < 2 ^ K)
    (hvisit : ∀ (T : VertexCatState B n₀) (p : Fin 64),
      P.Triple word W G Bv (· = (glob B n₀ pre post (.ofState T) 0, [u, p.val % 2, p.val]))
        (P.body ix.visit) fun z =>
          z.1 = glob B n₀ pre post (.ofState ((vertexEqProc B n₀).step p
            (if p.val % 2 = 0 then x else y) (T, 0)).1) 0 ∧
          z.2.getD 0 0 =
            ((vertexEqProc B n₀).step p (if p.val % 2 = 0 then x else y) (T, 0)).2.val)
    (hn : width [u, 0, 1, 0] + 1 + Bv ≤ nb) (p : Fin 64) (T : VertexCatState B n₀) (l : ZMod 2) :
    P.Runs word W G (vertexEqLeafPhase ix p) (glob B n₀ pre post (.ofState T) 0, [u, 0, l.val, 0])
      nb (glob B n₀ pre post (.ofState ((vertexEqProc B n₀).step p
          (bif decide (p.val % 2 = 1) then y else x) (T, l)).1) 0,
        [u, 0, ((vertexEqProc B n₀).step p (bif decide (p.val % 2 = 1) then y else x) (T, l)).2.val,
          0]) := by
  have hside : (if p.val % 2 = 0 then x else y) = bif decide (p.val % 2 = 1) then y else x := by
    rcases Nat.mod_two_eq_zero_or_one p.val with h | h <;> simp [h]
  obtain ⟨⟨g₁, r₁⟩, hr₁, hg₁, hv₁⟩ := hvisit T p _ rfl
  simp only at hg₁ hv₁
  rw [hside] at hg₁ hv₁
  set val := bif decide (p.val % 2 = 1) then y else x
  obtain ⟨e₁, e₂⟩ := vertexEqProc_step_add p val T l
  rw [e₁, e₂]
  set s₀ := (vertexEqProc B n₀).step p val (T, 0)
  subst hg₁
  have h2K : 2 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' le_rfl
  have hb : s₀.2.val < 2 := ZMod.val_lt _
  have hl : l.val < 2 := ZMod.val_lt _
  have hlb : (l + s₀.2).val < 2 := ZMod.val_lt _
  have hfit (T' : VertexCatState B n₀) (a b : ℕ) (ha : a < 2) (hb : b < 2) :
      Fits W G (glob B n₀ pre post (.ofState T') 0, [u, 0, a, b]) := by
    refine fits_glob hK hpreK hpostK hG hW (wf_ofState T') (Nat.two_pow_pos K) ?_ (by simp)
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> omega
  have hcall := Runs.call (i := 3) (p := ix.visit)
    (args := [.reg 0, .const (p.val % 2), .const p.val]) (n := nb) (hfit T _ 0 hl (by omega)) hr₁
    (by rw [hv₁]; simpa [write] using hfit s₀.1 _ _ hl hb)
    (by have := width_le_one (u := u) hl; omega)
  rw [hv₁] at hcall
  simp only [write, List.tail_cons, List.headD_cons] at hcall
  have hval : (l.val + s₀.2.val) % 2 = (l + s₀.2).val := (ZMod.val_add l s₀.2).symm
  refine .seq hcall (.seq (runs_of_eq (.assign (hfit _ _ _ hl hb) ?_) ?_)
    (runs_of_eq (.assign (hfit s₀.1 _ _ hlb hb) ?_) ?_))
  · simpa [write, hval] using hfit s₀.1 _ _ hlb hb
  · simp [write, hval]
  · simpa [write] using hfit s₀.1 _ _ hlb (by omega : 0 < 2)
  · simp [write]

omit hpre in
/-- The phases of a list of the test whose visits run the phase at the endpoint. -/
private theorem runs_leafPhases {u x y Bv nb : ℕ} (hu : u < 2 ^ K)
    (hvisit : ∀ (T : VertexCatState B n₀) (p : Fin 64),
      P.Triple word W G Bv (· = (glob B n₀ pre post (.ofState T) 0, [u, p.val % 2, p.val]))
        (P.body ix.visit) fun z =>
          z.1 = glob B n₀ pre post (.ofState ((vertexEqProc B n₀).step p
            (if p.val % 2 = 0 then x else y) (T, 0)).1) 0 ∧
          z.2.getD 0 0 =
            ((vertexEqProc B n₀).step p (if p.val % 2 = 0 then x else y) (T, 0)).2.val)
    (hn : width [u, 0, 1, 0] + 1 + Bv ≤ nb) (ps : List (Fin 64)) (T : VertexCatState B n₀)
    (l : ZMod 2) :
    ∃ (T' : VertexCatState B n₀) (l' : ZMod 2),
      ps.foldl (fun s p => (nativeVertexProc (vertexWidths B n₀)).step p
        (bif (nativeVertexProc (vertexWidths B n₀)).side p then y else x) s) (.ofState T, l) =
        (.ofState T', l') ∧
      P.Runs word W G (ps.foldr (fun p s => .seq (vertexEqLeafPhase ix p) s) .skip)
        (glob B n₀ pre post (.ofState T) 0, [u, 0, l.val, 0]) nb
        (glob B n₀ pre post (.ofState T') 0, [u, 0, l'.val, 0]) := by
  induction ps generalizing T l with
  | nil =>
    refine ⟨T, l, rfl, .skip (fits_glob hK hpreK hpostK hG hW (wf_ofState T)
      (Nat.two_pow_pos K) ?_ (by simp))⟩
    have h2K : 2 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' le_rfl
    have := ZMod.val_lt l
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> omega
  | cons p ps ih =>
    obtain ⟨T', l', h, hr⟩ := ih ((vertexEqProc B n₀).step p
      (bif decide (p.val % 2 = 1) then y else x) (T, l)).1
      ((vertexEqProc B n₀).step p (bif decide (p.val % 2 = 1) then y else x) (T, l)).2
    refine ⟨T', l', ?_, .seq (runs_leafPhase ix hK hpreK hpostK hG hW hu hvisit hn p T l) hr⟩
    rw [List.foldl_cons, ← h]
    exact congrArg (ps.foldl _) (nativeVertexProc_step B n₀ p _ (T, l))

end LeafPhase

/-- **A phase at an endpoint.** Let the program have the bodies of the passes and the key test at
the indices `ix`. Called with a phase `p < 64` and a value `v`, while the twelve global registers
from `ix.base` on hold the stored form of any catalytic state `T`, the procedure
`Cslib.Catalytic.vertexPhaseBody` returns the bit that phase `p` of the vertex test with visited
value `v` adds to the result bit, and leaves the stored form of the state after that phase; the
other global registers are unchanged. The budget covers four local registers. -/
theorem vertexPhaseBody_triple {P : WithCalls} {word : List Bool} {W G K : ℕ}
    (ix : VertexEqIndex) {B n₀ : ℕ} {pre post : List ℕ} (hpre : pre.length = ix.base)
    (hK : vertexCatBits B n₀ < K) (hpreK : Bounded K pre) (hpostK : Bounded K post)
    (hG : (pre.length + 12 + post.length) * (2 * K + 1) ≤ G) (hW : 14 * (2 * K + 1) ≤ W)
    (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁) (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂)
    (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3)) (p : Fin 64) {v nb : ℕ}
    (hv : v < 2 ^ K) (hn : width [p.val, 0, 1, 0] + 1 ≤ nb) (T : VertexCatState B n₀) :
    P.Triple word W G nb
      (· = (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), [p.val, v]))
      (vertexPhaseBody ix) fun z =>
        z.1 = pre ++ (vertexBlock (vertexWidths B n₀)
          (.ofState ((vertexEqProc B n₀).step p v (T, 0)).1) 0 ++ post) ∧
          z.2.getD 0 0 = ((vertexEqProc B n₀).step p v (T, 0)).2.val := by
  rintro _ rfl
  have h2K : 2 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' le_rfl
  have h64 : 64 ≤ 2 ^ K := by
    have h₁ : 3 ≤ innerAccBits B n₀ := by
      have := le_max_left 1 (outerChunkBits B / 2)
      simp only [innerAccBits, innerChunkBits]; omega
    have h₂ : 2 ^ 3 ≤ 2 ^ innerAccBits B n₀ := Nat.pow_le_pow_right (by norm_num) h₁
    have h₃ : 2 ^ innerAccBits B n₀ ≤ vertexCatBits B n₀ := by simp only [vertexCatBits]; omega
    have h₄ : K < 2 ^ K := Nat.lt_two_pow_self
    have h₅ : 2 ^ 9 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp : p.val < 2 ^ K := by have := p.isLt; omega
  set s₀ := (vertexEqProc B n₀).step p v (T, 0)
  have hb : s₀.2.val < 2 := ZMod.val_lt _
  have hfit (T' : VertexCatState B n₀) (a : ℕ) (ha : a < 2 ^ K) {r : List ℕ} (hr : Bounded K r)
      (hl : r.length ≤ 14) : Fits W G (glob B n₀ pre post (.ofState T') a, r) :=
    fits_glob hK hpreK hpostK hG hW (wf_ofState T') ha hr hl
  have hbd {a b c d : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K) (hc : c < 2 ^ K) (hd : d < 2 ^ K) :
      Bounded K [a, b, c, d] := by
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> assumption
  have hbd₂ : Bounded K [p.val, v] := by
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> assumption
  have hst : write (glob B n₀ pre post (.ofState T) 0) (ix.base + 5) v =
      glob B n₀ pre post (.ofState T) v := by
    rw [← hpre, glob, write_append pre _ 5]
    simp only [glob, vertexBlock, List.cons_append, List.nil_append, write, List.tail_cons,
      List.headD_cons]
  have hrest :=
    runs_phaseRest (word := word) ix hpre hK hpreK hpostK hG hW hs₁ hs₂ hk hp hv hn p T 0
  rw [ZMod.val_zero] at hrest
  have hbK : s₀.2.val < 2 ^ K := by omega
  have hl₁ : Bounded K [p.val, 0, s₀.2.val, 0] :=
    hbd hp (Nat.two_pow_pos K) hbK (Nat.two_pow_pos K)
  have hl₂ : Bounded K [s₀.2.val, 0, s₀.2.val, 0] :=
    hbd hbK (Nat.two_pow_pos K) hbK (Nat.two_pow_pos K)
  refine ⟨_, .seq (hst ▸ runs_store' rfl (hfit T 0 (Nat.two_pow_pos K) hbd₂ (by simp))
      (hst ▸ hfit T v hv hbd₂ (by simp))) <|
    .seq (runs_of_eq (.assign (hfit T v hv hbd₂ (by simp)) ?_) ?_) <|
    .seq (runs_of_eq (.assign (hfit T v hv (r := [p.val, 0]) ?_ (by simp)) ?_) ?_) <|
    .seq (runs_vertexPhaseSwitch ix p.isLt rfl hrest 0 64 (Nat.zero_le _) (by omega))
      (.assign (hfit _ 0 (Nat.two_pow_pos K) hl₁ (by simp)) ?_), rfl, ?_⟩
  · simpa [write] using hfit T v hv (r := [p.val, 0]) (by
      simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl) <;> omega) (by simp)
  · simp [write]
  · simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> omega
  · simpa [write] using hfit T v hv (hbd hp (Nat.two_pow_pos K) (Nat.two_pow_pos K)
      (Nat.two_pow_pos K)) (by simp)
  · simp [write]
  · simpa [write] using hfit s₀.1 0 (Nat.two_pow_pos K) hl₂ (by simp)
  · simp only [write, List.getD_cons_zero]; rfl

/-- **The catalytic vertex test with the phases at the endpoints.** Let the program have the bodies
of the test at the indices `ix`, and let the visit `ix.visit`, called with `u`, the side `p % 2`
and a phase `p`, while the twelve global registers after `pre` hold the stored form of any
catalytic state `T`, return the bit that phase `p` adds to the result bit on the endpoint of the
side (`x` for side `0`, `y` for side `1`), leave the stored form of the state after the phase, and
leave the other global registers unchanged. Then the test, called with `u`, returns `1` if `x = y`
and `0` otherwise, and it restores all global registers. The visit never hands an endpoint back
to the test: it is to run the phase where it finds the endpoint, by a call of
`Cslib.Catalytic.vertexPhaseBody` (`Cslib.Catalytic.vertexPhaseBody_triple`). The budget covers
four local registers and the budget of the visits. -/
theorem vertexEqLeafBody_triple {P : WithCalls} {word : List Bool} {W G K : ℕ}
    (ix : VertexEqIndex) {B n₀ : ℕ} {pre post : List ℕ} (hK : vertexCatBits B n₀ < K)
    (hpreK : Bounded K pre) (hpostK : Bounded K post)
    (hG : (pre.length + 12 + post.length) * (2 * K + 1) ≤ G) (hW : 14 * (2 * K + 1) ≤ W)
    {u x y Bv nb : ℕ} (hu : u < 2 ^ K) (hx : x < 2 ^ n₀) (hy : y < 2 ^ n₀)
    (hvisit : ∀ (T : VertexCatState B n₀) (p : Fin 64),
      P.Triple word W G Bv
        (· = (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post),
          [u, p.val % 2, p.val]))
        (P.body ix.visit) fun z =>
          z.1 = pre ++ (vertexBlock (vertexWidths B n₀) (.ofState ((vertexEqProc B n₀).step p
            (if p.val % 2 = 0 then x else y) (T, 0)).1) 0 ++ post) ∧
          z.2.getD 0 0 =
            ((vertexEqProc B n₀).step p (if p.val % 2 = 0 then x else y) (T, 0)).2.val)
    (hn : width [u, 0, 1, 0] + 1 + Bv ≤ nb) (T : VertexCatState B n₀) :
    P.Triple word W G nb
      (· = (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), [u]))
      (vertexEqLeafBody ix) fun z =>
        z.1 = pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post) ∧
          z.2.getD 0 0 = if x = y then 1 else 0 := by
  rintro _ rfl
  have h2K : 2 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ K)).trans' le_rfl
  obtain ⟨T', l', h, hr⟩ := runs_leafPhases ix hK hpreK hpostK hG hW hu hvisit hn
    (List.finRange 64) T 0
  have hrun := run_nativeVertexProc B n₀ hx hy T 0
  simp only [ExcursionProc.run, Fin.foldl_eq_finRange_foldl] at hrun
  rw [hrun] at h
  obtain ⟨hT, hl⟩ := Prod.mk.inj h
  rw [← hT, ← hl] at hr
  have hfit (a c : ℕ) (ha : a < 2 ^ K) (hc : c < 2 ^ K) {r : List ℕ} (hr : r = [a, 0, c, 0]) :
      Fits W G (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), r) := by
    subst hr
    refine fits_glob hK hpreK hpostK hG hW (wf_ofState T) (Nat.two_pow_pos K) ?_ (by simp)
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> omega
  have hv : ((0 : ZMod 2) + if x = y then 1 else 0).val = if x = y then 1 else 0 := by
    split <;> rfl
  rw [hv] at hr
  have hb : (if x = y then 1 else 0) < 2 ^ K := by split <;> omega
  have hfit₀ : Fits W G (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), [u]) :=
    fits_glob hK hpreK hpostK hG hW (wf_ofState T) (Nat.two_pow_pos K)
      (by simpa [Bounded] using hu) (by simp)
  exact ⟨_, .seq (.assign hfit₀ (hfit u 0 hu (by omega) rfl))
    (.seq hr (.assign (hfit u _ hu hb rfl) (hfit _ _ hb hb rfl))), rfl, rfl⟩

/-! ### In logarithmic space -/

section LogSpace

open MultiTapeTM ComputableInSpaceWithOutput

private theorem vertexBlock_zero (B n : ℕ) :
    vertexBlock (vertexWidths B n) (.ofState (0 : VertexCatState B n)) 0 =
      [0, 0, 0, 0, 0, 0, (vertexWidths B n).top₁, (vertexWidths B n).digitTop₁,
        (vertexWidths B n).len₁, (vertexWidths B n).top₂, (vertexWidths B n).digitTop₂,
        (vertexWidths B n).len₂] := by
  simp [vertexBlock, VertexMemory.ofState, residues, List.ofFn_const, Nat.ofDigits_replicate_zero]

/-- **The catalytic vertex test in logarithmic space.** Let procedure `p` be the vertex test with
the endpoints from primitives (`Cslib.Catalytic.primVisitBody`), and let the primitives be
computed in the space of primitives (`Turing.CounterProgram.WithCalls.Prim.InSpace`), such as
those of `Cslib.Complexity.PairedTimeLayerFamily`. Let the endpoints have `n a ≤ S a` bits and
the argument `u a` have at most `S a` bits, where `S` is logarithmic. Started with the stored form
of the zero catalytic state, after `ix.base` zeros, the test computes the equality of the
endpoints in logarithmic space. The registers have `K = vertexCatBits (n a) (n a) + S a + 1` bits,
which is `O(log N)` on inputs of length `N`. -/
theorem vertexEqBody_computableInLogSpace {α : Type} {encA : α ↪ List Bool} (P : WithCalls)
    (p : ℕ) (ix : VertexEqIndex) (hp : P.body p = vertexEqBody ix)
    (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁) (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂)
    (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3)) {k₀ k₁ : ℕ}
    {args₀ args₁ : List Expr} (hv : P.body ix.visit = primVisitBody k₀ k₁ args₀ args₁)
    (hP : ∀ q ∈ P.prims, q.InSpace encA) {S n u : α → ℕ}
    (hS : S ≼ fun a => Nat.log2 (encA a).length) (hn : ComputableInSpaceWithOutput n encA encNat S)
    (hnS : ∀ a, n a ≤ S a) (hu : ComputableInSpaceWithOutput u encA encNat S)
    (huS : ∀ a, u a < 2 ^ S a)
    (hx : ∀ a, primEndpoint P (encA a) k₀ args₀ (u a) 0 < 2 ^ n a)
    (hy : ∀ a, primEndpoint P (encA a) k₁ args₁ (u a) 1 < 2 ^ n a) :
    ComputableInLogSpace (fun a => if primEndpoint P (encA a) k₀ args₀ (u a) 0 =
      primEndpoint P (encA a) k₁ args₁ (u a) 1 then 1 else 0) encA encNat := by
  obtain ⟨K, hKdef⟩ : ∃ K : α → ℕ, ∀ a, K a = vertexCatBits (n a) (n a) + S a + 1 :=
    ⟨_, fun _ => rfl⟩
  have hcat : (fun a => vertexCatBits (n a) (n a)) ≼ S :=
    BigOLe.trans ⟨vertexCatLinearConst 1, fun a => vertexCatBits_le (by omega)⟩ (.of_le hnS)
  obtain ⟨c, hc⟩ := hcat
  have hKS (a : α) : K a ≤ (c + 2) * (S a + 1) := by
    have := hc a
    rw [hKdef]
    nlinarith
  have hlt {a : α} {v m : ℕ} (hv : v < 2 ^ m) (hm : m ≤ K a) : v < 2 ^ K a :=
    hv.trans_le (Nat.pow_le_pow_right (by norm_num) hm)
  have hglob : ComputableInSpaceWithOutput (fun a => List.replicate ix.base 0 ++
      (vertexBlock (vertexWidths (n a) (n a)) (.ofState (0 : VertexCatState (n a) (n a))) 0 ++ []))
      encA (encList encNat) S := by
    have hw := vertexWidthsList_inSpace hn hn ⟨c, hc⟩
    simp only [vertexBlock_zero, List.append_nil]
    space
  refine P.computableInLogSpace p hP hglob (args := fun a => [u a]) (by space)
    (W := fun a => 14 * (2 * K a + 1))
    (G := fun a => (ix.base + 12 + 0) * (2 * K a + 1))
    (B := fun a => width [u a, 0, 1, 0] + 1 + 0) (fun a => ?_) hS ?_ ?_ ?_
  · have hpre : (List.replicate ix.base 0).length = ix.base := List.length_replicate
    have hKa' := hKdef a
    have hnSa := hnS a
    have hKa : vertexCatBits (n a) (n a) < K a := by omega
    have hpreK : Bounded (K a) (List.replicate ix.base 0) := by
      intro z hz
      rw [List.eq_of_mem_replicate hz]
      exact Nat.two_pow_pos _
    have hpostK : Bounded (K a) [] := by simp [Bounded]
    have hux := hlt (huS a) (by omega : S a ≤ K a)
    obtain ⟨z, hz, hz₁, hz₂⟩ := vertexEqBody_triple ix hpre hKa hpreK hpostK
      (by rw [hpre]) le_rfl hs₁ hs₂ hk (u := u a) hux
      (hlt (hx a) (by omega)) (hlt (hy a) (by omega)) (hx a) (hy a)
      (fun T s hs => primVisit_triple ix hKa hpreK hpostK (by rw [hpre]) le_rfl hv
        hux (hlt (hx a) (by omega)) (hlt (hy a) (by omega)) T s hs) le_rfl 0 _ rfl
    exact ⟨z, hp ▸ hz, hz₂⟩
  · exact BigOLe.trans ⟨14 * (2 * c + 5), fun a => by nlinarith [hKS a]⟩ hS
  · exact BigOLe.trans ⟨(ix.base + 12) * (2 * c + 5), fun a => by nlinarith [hKS a]⟩ hS
  · refine BigOLe.trans ⟨7, fun a => ?_⟩ hS
    have h₀ : (encNat 0).length = 0 := rfl
    have h₁ : (encNat 1).length = 1 := rfl
    have := length_encNat_le_of_lt_two_pow (huS a)
    simp only [width_cons, width_nil, h₀, h₁]
    omega

end LogSpace

end Cslib.Catalytic
