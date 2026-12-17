/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsModules

/-!
# Nested capped digits as counter programs with calls

A *capped digit* moves a cursor through a port, computes a digit at the moved cursor, and moves the
cursor back with the token of the move: `withCap p (call right)`. Nested to depth `J`, the digit
of one level is the capped digit of the next one, and the last level calls a digit procedure.

Here this is one procedure of a counter program with calls (`Turing.CounterProgram.WithCalls`),
a module in the sense of `Turing.CounterProgram.WithCalls.Spec.call_of_holdsAt`: it calls a
*move* procedure and a *digit* procedure by number, and uses a primitive for the port of a level.
The cursor and the level live in the global registers, described by a relation `Cur d g x`
(cursor `x` at level `d`); the level is a global register that the procedure raises around the
nested call (`Turing.CounterProgram.WithCalls.Stmt.withMoved`). While a call waits, the procedure
keeps only the argument, the port, the token and the digit, so a level costs a constant `c` of the
budget, which depends only on the bound `S` of these values and not on the cursor, the depth or
the rest of the global registers: the budget at depth `j` is `N + j * c`.

The move procedure is specified by a move `up` of cursors at each level, with ports and tokens
below `K`; its inverse move from the token is only asked to return to the cursor that the move
came from. The capped move of a predecessor tour is such a move.

## Main definitions

* `Turing.CounterProgram.WithCalls.capBody`: the body of the procedure.
* `Turing.CounterProgram.WithCalls.capVal`: the value that it computes.
* `Turing.CounterProgram.WithCalls.CapHyp`: the hypotheses on the procedures it calls.
* `Turing.CounterProgram.WithCalls.capSpec`: its specification.

## Main results

* `Turing.CounterProgram.WithCalls.cap_holdsAt`: the procedure meets its specification: it
  restores the global registers and returns `capVal`, within the budget
  `c * (J - d) + c + n` from level `d`.
-/

public section

namespace Turing.CounterProgram.WithCalls

open MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_succ List.getD_cons_zero

/-- The numbers that the nested capped digit uses: its own procedure, the move procedure, the
digit procedure of the last level, the primitive of the port, and the global register of the
level. -/
structure CapIdx where
  /-- The procedure itself. -/
  self : ℕ
  /-- The move procedure, on the arguments `[0, p]` (move through port `p`) and `[1, q]` (move
  back with token `q`). -/
  move : ℕ
  /-- The digit procedure of the last level. -/
  digit : ℕ
  /-- The primitive of the port, on the level and the argument. -/
  port : ℕ
  /-- The global register of the level. -/
  level : ℕ

/-- The nested capped digit on the argument `b` (local register `0`). Below the last level `J`,
it moves through the port of the level (register `2`), keeps the token plus one (register `3`),
raises the level, calls itself (value in register `4`), lowers the level and moves back; a failed
move gives `0`. At level `J` it calls the digit procedure. Register `1` holds the level only
while no call waits. -/
@[expose] def capBody (a : CapIdx) (J : ℕ) : Stmt :=
  .seq (.load 1 a.level) <|
  .ite (.reg 1) (.const J)
    (.seq (.prim 2 a.port [.reg 1, .reg 0]) <| .seq (.assign 1 (.const 0)) <|
      .seq (.call 3 a.move [.const 0, .reg 2]) <|
      .ite (.reg 3) (.const 1) (.assign 0 (.const 0)) <|
        .seq (.withMoved a.level 1 (.const 1)
          (.seq (.assign 1 (.const 0)) (.call 4 a.self [.reg 0]))) <|
        .seq (.assign 1 (.const 0)) <|
        .seq (.call 3 a.move [.const 1, .sub (.reg 3) (.const 1)]) <| .assign 0 (.reg 4))
    (.seq (.assign 1 (.const 0)) (.call 0 a.digit [.reg 0]))

variable {σ : Type}

/-- The value of the nested capped digit at level `d` below `J`, at the cursor `x` on the
argument `b`: through the port `pt d b` by the move `up d` and the value at the next level, `0`
if the move fails, and the digit `f x b` at level `J`. -/
@[expose] def capVal (up : ℕ → ℕ → σ → Option (ℕ × σ)) (pt : ℕ → ℕ → ℕ) (f : σ → ℕ → ℕ)
    (J d : ℕ) (x : σ) (b : ℕ) : ℕ :=
  if d < J then
    match up d (pt d b) x with
    | none => 0
    | some (_, y) => capVal up pt f J (d + 1) y b
  else f x b
termination_by J - d

theorem capVal_le {up : ℕ → ℕ → σ → Option (ℕ × σ)} {pt : ℕ → ℕ → ℕ} {f : σ → ℕ → ℕ} {J S : ℕ}
    (hf : ∀ x b, f x b ≤ S) (d : ℕ) (x : σ) (b : ℕ) : capVal up pt f J d x b ≤ S := by
  induction h : J - d using Nat.strong_induction_on generalizing d x with
  | _ k ih =>
    rw [capVal]
    split
    · split
      · exact Nat.zero_le _
      · exact ih (J - (d + 1)) (by omega) _ _ rfl
    · exact hf x b

/-- The hypotheses of the nested capped digit in the program `P`, at the numbers `a`, with
depth `J`, ports and tokens below `K` and values at most `S`. `Cur d g x`: the global registers
`g` hold the cursor `x` at level `d`; they determine the level and the cursor, store the level
in register `a.level`, and fit. The move procedure meets `SM` and makes the move `up d` through
the port `pt d b`, or fails and keeps the cursor; with the token it moves back. The digit
procedure meets `SD`, returns `f x b` and keeps the global registers. -/
structure CapHyp (P : WithCalls) (w : List Bool) (W G : ℕ) (a : CapIdx) (J K S : ℕ)
    (Cur : ℕ → List ℕ → σ → Prop) (up : ℕ → ℕ → σ → Option (ℕ × σ)) (pt : ℕ → ℕ → ℕ)
    (f : σ → ℕ → ℕ) (SM SD : Spec) (nM nD : ℕ) : Prop where
  level {d : ℕ} {g : List ℕ} {x : σ} : Cur d g x → g.getD a.level 0 = d ∧ a.level < g.length
  descend {d : ℕ} {g : List ℕ} {x : σ} : Cur d g x → d < J →
    Cur (d + 1) (write g a.level (d + 1)) x
  inj {d : ℕ} {g g' : List ℕ} {x : σ} : Cur d g x → Cur d g' x → g' = g
  func {d : ℕ} {g : List ℕ} {x x' : σ} : Cur d g x → Cur d g x' → x' = x
  fits {d : ℕ} {g : List ℕ} {x : σ} : Cur d g x → d ≤ J → width g ≤ G
  port {d b : ℕ} : (P.prim a.port).f ([d, b], w) = pt d b
  port_lt (d b : ℕ) : pt d b < K
  K_le : K ≤ S
  move (g args : List ℕ) : SM.HoldsAt P w W G a.move g args
  up_pre {d : ℕ} {g : List ℕ} {x : σ} {p : ℕ} : Cur d g x → d < J → p < K →
    SM.pre a.move g [0, p] ∧ SM.need a.move g [0, p] ≤ nM
  up_post {d : ℕ} {g : List ℕ} {x : σ} {p : ℕ} {g' : List ℕ} {v : ℕ} : Cur d g x → d < J →
    p < K → SM.post a.move g [0, p] g' v →
      match up d p x with
      | none => v = 0 ∧ Cur d g' x
      | some (q, y) => v = q + 1 ∧ q < K ∧ Cur d g' y
  down_pre {d : ℕ} {g : List ℕ} {x y : σ} {p q : ℕ} : Cur d g y → d < J → p < K →
    up d p x = some (q, y) → SM.pre a.move g [1, q] ∧ SM.need a.move g [1, q] ≤ nM
  down_post {d : ℕ} {g : List ℕ} {x y : σ} {p q : ℕ} {g' : List ℕ} {v : ℕ} : Cur d g y → d < J →
    p < K → up d p x = some (q, y) → SM.post a.move g [1, q] g' v → Cur d g' x ∧ v ≤ K
  digit (g args : List ℕ) : SD.HoldsAt P w W G a.digit g args
  digit_pre {g : List ℕ} {x : σ} {b : ℕ} : Cur J g x → b ≤ S →
    SD.pre a.digit g [b] ∧ SD.need a.digit g [b] ≤ nD
  digit_post {g : List ℕ} {x : σ} {b : ℕ} {g' : List ℕ} {v : ℕ} : Cur J g x → b ≤ S →
    SD.post a.digit g [b] g' v → g' = g ∧ v = f x b
  f_le (x : σ) (b : ℕ) : f x b ≤ S

/-- The cost of a waiting frame of the nested capped digit: five registers with values at most
`S`, plus one. -/
abbrev capCost (S : ℕ) : ℕ := 5 * (2 * (encNat S).length + 1) + 1

/-- The specification of the nested capped digit: from the cursor `x` at level `d ≤ J` and an
argument `b ≤ S`, it restores the global registers and returns `capVal`, within the budget
`capCost S * (J - d) + capCost S + n`. -/
@[expose] def capSpec (a : CapIdx) (J S n : ℕ) (Cur : ℕ → List ℕ → σ → Prop)
    (up : ℕ → ℕ → σ → Option (ℕ × σ)) (pt : ℕ → ℕ → ℕ) (f : σ → ℕ → ℕ) : Spec where
  pre p g args := p = a.self ∧ ∃ d x b, Cur d g x ∧ d ≤ J ∧ args = [b] ∧ b ≤ S
  post _ g args g' v := g' = g ∧ ∀ d x, Cur d g x → v = capVal up pt f J d x (args.getD 0 0)
  need _ g _ := capCost S * (J - g.getD a.level 0) + capCost S + n

/-- **The nested capped digit as a module.** In every program that has `capBody a J` at
`a.self` and meets the hypotheses `Turing.CounterProgram.WithCalls.CapHyp`, procedure `a.self`
meets `Turing.CounterProgram.WithCalls.capSpec`: from level `d` it restores the global registers
and returns `capVal`, within the budget `capCost S * (J - d) + capCost S + n`. The cost of a level
depends only on `S`; the depth `J` and the cursor enter only the widths `W` and `G`. -/
theorem cap_holdsAt {P : WithCalls} {w : List Bool} {W G : ℕ} {a : CapIdx} {J K S nM nD n : ℕ}
    {Cur : ℕ → List ℕ → σ → Prop} {up : ℕ → ℕ → σ → Option (ℕ × σ)} {pt : ℕ → ℕ → ℕ}
    {f : σ → ℕ → ℕ} {SM SD : Spec} (h : CapHyp P w W G a J K S Cur up pt f SM SD nM nD)
    (hb : P.body a.self = capBody a J) (hW : 5 * (2 * (encNat (S + J)).length + 1) ≤ W)
    (hnM : nM ≤ n) (hnD : nD ≤ n) (p : ℕ) (g args : List ℕ) :
    (capSpec a J S n Cur up pt f).HoldsAt P w W G p g args := by
  have hK := h.K_le
  have hc : 5 * (2 * (encNat S).length + 1) ≤ 5 * (2 * (encNat (S + J)).length + 1) := by
    have := length_encNat_mono (show S ≤ S + J by omega); omega
  refine Spec.holdsAt wellFounded_lt (fun _ g _ => J - g.getD a.level 0)
    (fun p g args hpre hS => ?_) p g args
  obtain ⟨rfl, d, x, b, hcur, hd, rfl, hbS⟩ := hpre
  obtain ⟨hlev, -⟩ := h.level hcur
  have hG := h.fits hcur hd
  have hp := h.port_lt d b
  simp only [capSpec, hlev, hb]
  -- the final postcondition from the value at the cursor `x`
  have hpost : ∀ g' v, g' = g → v = capVal up pt f J d x b →
      g' = g ∧ ∀ d' x', Cur d' g x' → v = capVal up pt f J d' x' ([b].getD 0 0) := by
    rintro g' v rfl rfl
    refine ⟨rfl, fun d' x' h' => ?_⟩
    obtain rfl : d' = d := (h.level h').1.symm.trans hlev
    rw [h.func hcur h']
    rfl
  refine .seq (mid := (· = (g, [b, d]))) (.load fun _ _ e => ?_) ?_
  · cases e
    simp only [hlev]
    exact ⟨⟨hG, by fits (S + J)⟩, ⟨hG, by fits (S + J)⟩, by simp [write]⟩
  by_cases hlt : d < J
  · refine Triple.ite_of_lt (by simpa [List.getD_cons_succ, List.getD_cons_zero] using hlt) ?_
    refine .seq (mid := (· = (g, [b, d, pt d b]))) (.prim fun _ _ e => ?_) ?_
    · cases e
      exact ⟨⟨hG, by fits (S + J)⟩, ⟨hG, by fits (S + J) [List.map_cons, List.map_nil, h.port]⟩,
        by simp [write, h.port]⟩
    refine .seq (mid := (· = (g, [b, 0, pt d b]))) (.assign fun _ _ e => ?_) ?_
    · cases e
      exact ⟨⟨hG, by fits (S + J)⟩, ⟨hG, by fits (S + J)⟩, by simp [write]⟩
    obtain ⟨hpre₁, hn₁⟩ := h.up_pre hcur hlt hp
    rcases hup : up d (pt d b) x with _ | ⟨q, y⟩
    · -- the move fails
      refine .seq (mid := (· = (g, [b, 0, pt d b, 0])))
        (Spec.call_of_holdsAt (S := SM) fun _ _ e => ?_) ?_
      · cases e
        refine ⟨⟨hG, by fits (S + J)⟩, h.move _ _, hpre₁, ?_, fun g' v hq => ?_⟩
        · have : width [b, 0, pt d b] ≤ 5 * (2 * (encNat S).length + 1) := by fits S
          simp only [List.map, Expr.eval_const, Expr.eval_reg, List.getD_cons_succ,
            List.getD_cons_zero] at hn₁ ⊢
          have := Nat.mul_le_mul_left (5 * (2 * (encNat S).length + 1) + 1)
            (show 1 ≤ J - d + 1 by omega)
          nlinarith
        · have hq := h.up_post hcur hlt hp (by simpa using hq)
          rw [hup] at hq
          obtain ⟨rfl, hc'⟩ := hq
          obtain rfl := h.inj hcur hc'
          exact ⟨⟨hG, by fits (S + J)⟩, by simp [write]⟩
      refine Triple.ite_of_lt (by simp) (.assign fun _ _ e => ?_)
      cases e
      refine ⟨⟨hG, by fits (S + J)⟩, ⟨hG, by fits (S + J)⟩, hpost _ _ rfl ?_⟩
      simp [write, capVal, hlt, hup]
    · -- the move succeeds
      refine .seq (mid := fun z => ∃ g₁, Cur d g₁ y ∧ q < K ∧ z = (g₁, [b, 0, pt d b, q + 1]))
        (Spec.call_of_holdsAt (S := SM) fun _ _ e => ?_) ?_
      · cases e
        refine ⟨⟨hG, by fits (S + J)⟩, h.move _ _, hpre₁, ?_, fun g' v hq => ?_⟩
        · have : width [b, 0, pt d b] ≤ 5 * (2 * (encNat S).length + 1) := by fits S
          simp only [List.map, Expr.eval_const, Expr.eval_reg, List.getD_cons_succ,
            List.getD_cons_zero] at hn₁ ⊢
          have := Nat.mul_le_mul_left (5 * (2 * (encNat S).length + 1) + 1)
            (show 1 ≤ J - d + 1 by omega)
          nlinarith
        · have hq := h.up_post hcur hlt hp (by simpa using hq)
          rw [hup] at hq
          obtain ⟨rfl, hqK, hc'⟩ := hq
          exact ⟨⟨h.fits hc' hd, by fits (S + J)⟩, g', hc', hqK, by simp [write]⟩
      rintro _ ⟨g₁, hc₁, hqK, rfl⟩
      obtain ⟨hlev₁, hlen₁⟩ := h.level hc₁
      have hG₁ := h.fits hc₁ hd
      have hc₂ := h.descend hc₁ hlt
      have hG₂ := h.fits hc₂ hlt
      have hV : capVal up pt f J (d + 1) y b ≤ S := capVal_le h.f_le _ _ _
      have hJd : J - d = J - (d + 1) + 1 := by omega
      have hw5 : width [b, 0, pt d b, q + 1] ≤ 5 * (2 * (encNat S).length + 1) := by fits S
      refine Triple.run (Triple.ite_of_ge (by simp) ?_)
      refine .seq (mid := (· = (g₁, [b, d + 1, pt d b, q + 1, capVal up pt f J (d + 1) y b])))
        (Triple.withMoved hlen₁ rfl ?_ ?_) ?_
      · simp only [hlev₁]
        exact ⟨⟨hG₁, by fits (S + J)⟩, ⟨hG₁, by fits (S + J)⟩, ⟨hG₂, by fits (S + J)⟩⟩
      · simp only [hlev₁, Expr.eval_const]
        refine .seq (mid := (· = (write g₁ a.level (d + 1), [b, 0, pt d b, q + 1])))
          (.assign fun _ _ e => ?_)
          (Spec.call_of_holdsAt (S := capSpec a J S n Cur up pt f) fun _ _ e => ?_)
        · cases e
          exact ⟨⟨hG₂, by fits (S + J)⟩, ⟨hG₂, by fits (S + J)⟩, by simp [write]⟩
        · cases e
          have hl₂ : (write g₁ a.level (d + 1)).getD a.level 0 = d + 1 := by simp [getD_write]
          refine ⟨⟨hG₂, by fits (S + J)⟩, hS a.self _ [b] (by simp only [hl₂, hlev]; omega),
            ⟨rfl, d + 1, y, b, hc₂, by omega, by simp, hbS⟩, ?_, fun g' v hq => ?_⟩
          · simp only [capSpec, List.map, Expr.eval_reg, List.getD_cons_zero, hl₂, hJd,
              Nat.mul_succ]
            simp only [capCost]
            omega
          · simp only [capSpec, List.map, Expr.eval_reg, List.getD_cons_zero] at hq
            obtain ⟨rfl, hv⟩ := hq
            obtain rfl := hv (d + 1) y hc₂
            exact ⟨⟨hG₂, by fits (S + J)⟩, rfl, trivial, ⟨hG₂, by fits (S + J)⟩,
              ⟨hG₁, by fits (S + J)⟩, by simp [write]⟩
      refine .seq (mid := (· = (g₁, [b, 0, pt d b, q + 1, capVal up pt f J (d + 1) y b])))
        (.assign fun _ _ e => ?_) ?_
      · cases e
        exact ⟨⟨hG₁, by fits (S + J)⟩, ⟨hG₁, by fits (S + J)⟩, by simp [write]⟩
      obtain ⟨hpre₂, hn₂⟩ := h.down_pre hc₁ hlt hp hup
      refine .seq (mid := fun z => ∃ v, v ≤ K ∧
          z = (g, [b, 0, pt d b, v, capVal up pt f J (d + 1) y b]))
        (Spec.call_of_holdsAt (S := SM) fun _ _ e => ?_) ?_
      · cases e
        have hw5' : width [b, 0, pt d b, q + 1, capVal up pt f J (d + 1) y b] ≤
            5 * (2 * (encNat S).length + 1) := by fits S
        refine ⟨⟨hG₁, by fits (S + J)⟩, h.move _ _, by simpa using hpre₂, ?_, fun g' v hq => ?_⟩
        · simp only [List.map, Expr.eval_const, Expr.eval_reg, Expr.eval_sub, List.getD_cons_succ,
            List.getD_cons_zero, Nat.add_sub_cancel] at hn₂ ⊢
          have := Nat.mul_le_mul_left (5 * (2 * (encNat S).length + 1) + 1)
            (show 1 ≤ J - d + 1 by omega)
          nlinarith
        · obtain ⟨hc', hv⟩ := h.down_post hc₁ hlt hp hup (by simpa using hq)
          obtain rfl := h.inj hcur hc'
          exact ⟨⟨hG, by fits (S + J)⟩, v, hv, by simp [write]⟩
      rintro _ ⟨v, hv, rfl⟩
      refine Triple.run (.assign fun _ _ e => ?_)
      cases e
      refine ⟨⟨hG, by fits (S + J)⟩, ⟨hG, by fits (S + J)⟩, hpost _ _ rfl ?_⟩
      simp only [write, List.tail_cons, Expr.eval_reg, List.getD_cons_succ,
        List.getD_cons_zero]
      conv_rhs => rw [capVal]; simp only [hlt, ↓reduceIte, hup]
  · refine Triple.ite_of_ge (by simpa [List.getD_cons_succ, List.getD_cons_zero] using hlt) ?_
    obtain rfl : d = J := by omega
    obtain ⟨hpre₁, hn₁⟩ := h.digit_pre hcur hbS
    refine .seq (mid := (· = (g, [b, 0]))) (.assign fun _ _ e => ?_)
      (Spec.call_of_holdsAt (S := SD) fun _ _ e => ?_)
    · cases e
      exact ⟨⟨hG, by fits (S + d)⟩, ⟨hG, by fits (S + d)⟩, by simp [write]⟩
    · cases e
      have := h.f_le x b
      refine ⟨⟨hG, by fits (S + d)⟩, h.digit _ _, by simpa using hpre₁, ?_, fun g' v hq => ?_⟩
      · have : width [b, 0] ≤ 5 * (2 * (encNat S).length + 1) := by fits S
        simp only [List.map, Expr.eval_reg, List.getD_cons_zero, Nat.sub_self, Nat.mul_zero]
          at hn₁ ⊢
        simp only [capCost]; omega
      · obtain ⟨rfl, rfl⟩ := h.digit_post hcur hbS (by simpa using hq)
        refine ⟨⟨hG, by fits (S + d)⟩, hpost _ _ rfl ?_⟩
        simp [write, capVal]

end Turing.CounterProgram.WithCalls
