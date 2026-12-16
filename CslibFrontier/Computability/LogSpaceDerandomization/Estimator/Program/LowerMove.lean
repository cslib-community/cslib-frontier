/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedDescentEdge

/-!
# The move of a line along a lower row

A line of the capped descent that ends at, or passes through, the capped position of a lower row
of correction kind (the left factor of a product, a negative correction, the preparation of a
correction row) moves the cursor by the capped move of that row, guarded by a test of the source
and a test of the target (`guardMove`). The capped move of the lower row is the move of its own
tour, made by the same procedures as the tour of the current row
(`Turing.CounterProgram.WithCalls.Tour.move_holdsAt`); they learn the root row of the tour from
the context register of the layout (`CtxRb`). So the move of the line *enters* the line: it puts
the group code, the term and the records of the line in front of the context (`pushCtx`), calls
the move, and takes them off again; the context then names the lower row through this line.

This file gives the procedures of the two directions of such a move, for the step and the
predecessor step of the descent:

* `lowUpBody`: if the source test holds, enter, move up from the port of the line and leave; if
  the target test fails, enter again and move back down with the token. This is the forward move
  `(guardMove M g).up` of the line with the guard `g x z = src x && guard z`.
* `lowBackBody`: if the target test holds at the cursor, enter, move down with the token and
  leave; if the port is not that of the line or the source test fails, enter again and move back
  up. This is the cursor before the move whose forward move reproduces the cursor and the token.

The procedures keep only the arguments, the port, a token and test bits in their local
registers while the move runs, and the context in the global registers, so they cost a constant
width of registers more than the move. The tests, the port and the move are hypotheses: calls of
procedures at numbers (`LowerIdx`).

## Main definitions

* `pushCtx`: the context of a lower row entered through a line.
* `LowerIdx`: the numbers of the procedures.
* `pushBody`, `popBody`: enter and leave a line in the context register.
* `lowUpBody`, `lowBackBody`: the two directions of the move of a line along a lower row.

## Main results

* `pushBody_triple`, `popBody_triple`: entering and leaving a line.
* `lowUp_triple`: the forward move of the line.
* `lowBack_triple`: the cursor before the move of the line, and `guardMove_back`: it is the
  predecessor check of the descent for a guarded move.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open PositionDescent

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

/-- The context of the lower row entered through the line of term `e` of group code `ℓ` of the
records with encoding `R`, in front of the context `c`. -/
def pushCtx (ℓ e R c : ℕ) : ℕ := Nums.cons ℓ (Nums.cons e (Nums.cons R c))

@[simp] theorem drop_pushCtx (ℓ e R c : ℕ) : Nums.drop 3 (pushCtx ℓ e R c) = c := by
  simp [pushCtx]

/-- The numbers of the procedures, primitives and the context register of the move of a line
along a lower row. -/
structure LowerIdx where
  /-- The context register. -/
  ctx : ℕ
  /-- Enter the line, on `[ℓ, e, R]`. -/
  push : ℕ
  /-- Leave the line, on `[]`. -/
  pop : ℕ
  /-- The capped move of the lower row, on `[d, a]`. -/
  move : ℕ
  /-- The source test at the cursor, on `[ℓ, e, R]`. -/
  src : ℕ
  /-- The target test at the cursor, on `[ℓ, e, R]`. -/
  guard : ℕ
  /-- The port of the line, on `[ℓ, e, R]`. -/
  port : ℕ
  /-- The primitive `Turing.CounterProgram.WithCalls.Nums.consPrim`. -/
  cons : ℕ
  /-- The primitive `Turing.CounterProgram.WithCalls.Nums.dropPrim`. -/
  drop : ℕ

section Bodies

variable (a : LowerIdx)

/-- Enter a line: put the arguments `[ℓ, e, R]` in front of the context. -/
def pushBody : Stmt :=
  .seq (.load 3 a.ctx) (.seq (.prim 3 a.cons [.reg 2, .reg 3])
    (.seq (.prim 3 a.cons [.reg 1, .reg 3]) (.seq (.prim 3 a.cons [.reg 0, .reg 3])
      (.seq (.store a.ctx (.reg 3)) (.assign 0 (.const 0))))))

/-- Leave a line: drop the three numbers in front of the context. -/
def popBody : Stmt :=
  .seq (.load 0 a.ctx) (.seq (.prim 0 a.drop [.const 3, .reg 0])
    (.seq (.store a.ctx (.reg 0)) (.assign 0 (.const 0))))

/-- Enter the line, make the move in direction `d` with the port or token `t`, store its value
in register `i`, and leave the line. -/
def lowGo (i : ℕ) (d t : Expr) (k : Stmt) : Stmt :=
  .seq (.call i a.push [.reg 0, .reg 1, .reg 2]) (.seq (.call i a.move [d, t])
    (.seq (.call (i + 1) a.pop []) k))

/-- **The forward move of a line along a lower row**, on `[ℓ, e, R]`: the source test, the port
`q`, the move up from `q`, the target test, and the move back down if it fails. -/
def lowUpBody : Stmt :=
  .seq (.call 3 a.src [.reg 0, .reg 1, .reg 2]) (.ite (.reg 3) (.const 1) (.assign 0 (.const 0))
    (.seq (.call 4 a.port [.reg 0, .reg 1, .reg 2]) (lowGo a 5 (.const 0) (.reg 4)
      (.ite (.reg 5) (.const 1) (.assign 0 (.const 0))
        (.seq (.call 7 a.guard [.reg 0, .reg 1, .reg 2]) (.ite (.reg 7) (.const 1)
          (lowGo a 8 (.const 1) (.sub (.reg 5) (.const 1)) (.assign 0 (.const 0)))
          (.assign 0 (.reg 5))))))))

/-- **The cursor before the move of a line along a lower row**, on `[ℓ, e, R, u]`: the target
test, the move down with the token `u`, the check of the port and the source test, and the move
back up if they fail. -/
def lowBackBody : Stmt :=
  .seq (.call 4 a.guard [.reg 0, .reg 1, .reg 2]) (.ite (.reg 4) (.const 1) (.assign 0 (.const 0))
    (.seq (.call 5 a.port [.reg 0, .reg 1, .reg 2]) (lowGo a 6 (.const 1) (.reg 3)
      (.ite (.reg 6) (.const 1) (.assign 0 (.const 0))
        (.seq (.call 8 a.src [.reg 0, .reg 1, .reg 2])
          (.ite (.mul (.reg 8) (.sub (.const 1) (.add (.sub (.reg 6) (.add (.reg 5) (.const 1)))
              (.sub (.add (.reg 5) (.const 1)) (.reg 6))))) (.const 1)
            (lowGo a 9 (.const 0) (.sub (.reg 6) (.const 1)) (.assign 0 (.const 0)))
            (.assign 0 (.const 1))))))))

end Bodies

/-! ### The layout with a context -/

section Layout

variable {Lg cur node ctx : ℕ}

/-- Writing the context register changes the context of the layout. -/
theorem EdgeRb.write_ctx {v v' : ℕ} {g : List ℕ} {x : ℕ}
    (h : EdgeRb (CtxRb Lg cur node ctx v) node g x) (hc : ctx < Lg) (hcc : ctx ≠ cur)
    (hcn : ctx ≠ node) : EdgeRb (CtxRb Lg cur node ctx v') node (write g ctx v') x := by
  refine ⟨⟨⟨by rw [length_write_of_lt (h.1.1.1 ▸ hc), h.1.1.1], ?_, fun j hj => ?_⟩, by
    simp [getD_write]⟩, by rw [getD_write_ne (Ne.symm hcn), h.2]⟩
  · rw [getD_write_ne (Ne.symm hcc), h.1.1.2.1]
  · rw [getD_write_ne hj.2.2, h.1.1.2.2 j hj]

/-- **The layout determines the global registers**: the cursor and the context fix them. -/
theorem EdgeRb.ctx_eq {v : ℕ} {g g' : List ℕ} {x : ℕ}
    (h : EdgeRb (CtxRb Lg cur node ctx v) node g x)
    (h' : EdgeRb (CtxRb Lg cur node ctx v) node g' x) : g = g' := by
  refine eq_of_getD (h.1.1.1.trans h'.1.1.1.symm) fun j => ?_
  by_cases hc : j = cur
  · rw [hc, h.1.1.2.1, h'.1.1.2.1]
  by_cases hn : j = node
  · rw [hn, h.2, h'.2]
  by_cases hr : j = ctx
  · rw [hr, h.1.2, h'.1.2]
  · rw [h.1.1.2.2 j ⟨hc, hn, hr⟩, h'.1.1.2.2 j ⟨hc, hn, hr⟩]

end Layout

/-! ### Entering and leaving a line -/

section PushPop

variable {P : WithCalls} {w : List Bool} {W G n s : ℕ} {a : LowerIdx}

/-- **Entering a line** puts the arguments in front of the context. -/
theorem pushBody_triple (hcons : P.prim a.cons = Nums.consPrim) {g : List ℕ} {ℓ e R : ℕ}
    (hW : 16 * (2 * s + 1) ≤ W) (hs : pushCtx ℓ e R (g.getD a.ctx 0) < 2 ^ s)
    (hg : width g ≤ G) (hg' : width (write g a.ctx (pushCtx ℓ e R (g.getD a.ctx 0))) ≤ G) :
    P.Triple w W G n (· = (g, [ℓ, e, R])) (pushBody a) fun y =>
      y.1 = write g a.ctx (pushCtx ℓ e R (g.getD a.ctx 0)) ∧ y.2.getD 0 0 = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, g.getD a.ctx 0 = c := ⟨_, rfl⟩
  rw [hc] at hs hg' ⊢
  have h1 : Nums.cons R c ≤ pushCtx ℓ e R c :=
    (Nums.le_cons_right _ _).trans (Nums.le_cons_right _ _)
  have h2 : Nums.cons e (Nums.cons R c) ≤ pushCtx ℓ e R c := Nums.le_cons_right _ _
  have h0 : c ≤ pushCtx ℓ e R c := (Nums.le_cons_right _ _).trans h1
  have hl : ℓ ≤ pushCtx ℓ e R c := Nums.le_cons_left _ _
  have he : e ≤ pushCtx ℓ e R c := (Nums.le_cons_left _ _).trans h2
  have hR : R ≤ pushCtx ℓ e R c := (Nums.le_cons_left _ _).trans h1
  have hp : Nums.cons ℓ (Nums.cons e (Nums.cons R c)) = pushCtx ℓ e R c := rfl
  have hr : Small s [ℓ, e, R] := ⟨by simp, by simp; omega⟩
  unfold pushBody
  refine tLoad hW hg hr (by omega) (by omega) fun hr₁ => ?_
  refine tPrim hW hg hr₁ (by omega) (by simp [hcons, Nums.consPrim, getD_write, hc]; omega)
    fun hr₂ => ?_
  refine tPrim hW hg hr₂ (by omega) (by simp [hcons, Nums.consPrim, getD_write, hc]; omega)
    fun hr₃ => ?_
  refine tPrim hW hg hr₃ (by omega) (by simp [hcons, Nums.consPrim, getD_write, hc]; omega)
    fun hr₄ => ?_
  refine tStore hW hg (by simpa [hcons, Nums.consPrim, getD_write, pushCtx, hc] using hg') hr₄
    (tAssignEnd hW (by simpa [hcons, Nums.consPrim, getD_write, pushCtx, hc] using hg') hr₄
      (by omega) (by simp) fun _ => ?_)
  simp [hcons, Nums.consPrim, getD_write, pushCtx, hc]

/-- **Leaving a line** drops the three numbers in front of the context. -/
theorem popBody_triple (hdrop : P.prim a.drop = Nums.dropPrim) {g : List ℕ}
    (hW : 16 * (2 * s + 1) ≤ W) (hs : g.getD a.ctx 0 < 2 ^ s) (hg : width g ≤ G)
    (hg' : width (write g a.ctx (Nums.drop 3 (g.getD a.ctx 0))) ≤ G) :
    P.Triple w W G n (· = (g, [])) (popBody a) fun y =>
      y.1 = write g a.ctx (Nums.drop 3 (g.getD a.ctx 0)) ∧ y.2.getD 0 0 = 0 := by
  have hr : Small s [] := ⟨by simp, by simp⟩
  have hd := Nums.drop_le 3 (g.getD a.ctx 0)
  unfold popBody
  refine tLoad hW hg hr (by omega) hs fun hr₁ => ?_
  refine tPrim hW hg hr₁ (by omega) (by simp [hdrop, Nums.dropPrim, getD_write]; omega)
    fun hr₂ => ?_
  refine tStore hW hg (by simpa [hdrop, Nums.dropPrim, getD_write] using hg') hr₂
    (tAssignEnd hW (by simpa [hdrop, Nums.dropPrim, getD_write] using hg') hr₂
      (by omega) (by simp) fun _ => ?_)
  simp [hdrop, Nums.dropPrim, getD_write]

end PushPop

/-! ### The move of a line -/

section Move

variable {S : Spec} {P : WithCalls} {w : List Bool} {W G n s : ℕ} {a : LowerIdx}
  {Lg cur node : ℕ} {Mv : Move ℕ} {src guard : ℕ → Bool} {K Pc v ℓ e R q nC : ℕ}

variable (S P w W G Lg cur node a Mv src guard K Pc v ℓ e R q nC) in
/-- **The hypotheses of the move of the line** of term `e` of group code `ℓ` of the records `R`
along a lower row, in the layout with the context `v`: the move `Mv` of the lower row is a
partial bijection on the cursors below `Pc` with tokens below `K`; the port `q` of the line is
below `K`; the procedures of the source test `src`, the target test `guard` and the port leave
the global registers as they are; entering and leaving the line change the context; the move
procedure makes the move `Mv` in the layout with the context of the lower row; and the global
registers fit in both layouts. Every call needs at most `nC`. -/
structure LowerHyp : Prop where
  valid : Mv.Valid K (· < Pc)
  port_lt : q < K
  src {g : List ℕ} {x : ℕ} : EdgeRb (CtxRb Lg cur node a.ctx v) node g x → x < Pc →
    Call S P w W G a.src g [ℓ, e, R] nC fun g' u => g' = g ∧ u = (src x).toNat
  guard {g : List ℕ} {x : ℕ} : EdgeRb (CtxRb Lg cur node a.ctx v) node g x → x < Pc →
    Call S P w W G a.guard g [ℓ, e, R] nC fun g' u => g' = g ∧ u = (guard x).toNat
  port {g : List ℕ} {x : ℕ} : EdgeRb (CtxRb Lg cur node a.ctx v) node g x → x < Pc →
    Call S P w W G a.port g [ℓ, e, R] nC fun g' u => g' = g ∧ u = q
  push {g : List ℕ} {x : ℕ} : EdgeRb (CtxRb Lg cur node a.ctx v) node g x → x < Pc →
    Call S P w W G a.push g [ℓ, e, R] nC fun g' u =>
      g' = write g a.ctx (pushCtx ℓ e R v) ∧ u = 0
  pop {g : List ℕ} {x : ℕ} :
    EdgeRb (CtxRb Lg cur node a.ctx (pushCtx ℓ e R v)) node g x → x < Pc →
    Call S P w W G a.pop g [] nC fun g' u => g' = write g a.ctx v ∧ u = 0
  move {g : List ℕ} {x d b : ℕ} :
    EdgeRb (CtxRb Lg cur node a.ctx (pushCtx ℓ e R v)) node g x → x < Pc → d ≤ 1 → b < K →
    Call S P w W G a.move g [d, b] nC fun g' u =>
      EdgeRb (CtxRb Lg cur node a.ctx (pushCtx ℓ e R v)) node g' (Move.cur x (Mv.go d b x)) ∧
        u = Move.tok (Mv.go d b x)
  fit {g : List ℕ} {x : ℕ} : EdgeRb (CtxRb Lg cur node a.ctx v) node g x → x < Pc →
    width g ≤ G
  fit_push {g : List ℕ} {x : ℕ} :
    EdgeRb (CtxRb Lg cur node a.ctx (pushCtx ℓ e R v)) node g x → x < Pc → width g ≤ G
  ctx_lt : a.ctx < Lg
  ctx_ne_cur : a.ctx ≠ cur
  ctx_ne_node : a.ctx ≠ node

/-- Entering the line, making the move in direction `d` with `b`, and leaving it. -/
private theorem lowGo_triple (h : LowerHyp S P w W G a Lg cur node Mv src guard K Pc v ℓ e R q nC)
    (hW : 16 * (2 * s + 1) ≤ W) (hn : 16 * (2 * s + 1) + 1 + nC ≤ n) (hK : K + 1 < 2 ^ s)
    {g r : List ℕ} {x i d b : ℕ} {dE bE : Expr} {k : Stmt} {Q : List ℕ × List ℕ → Prop}
    (hx : EdgeRb (CtxRb Lg cur node a.ctx v) node g x) (hxP : x < Pc) (hr : Small s r)
    (hi : i + 1 < 16) (hargs : [Expr.reg 0, .reg 1, .reg 2].map (·.eval r) = [ℓ, e, R])
    (hd : dE.eval (write r i 0) = d) (hb : bE.eval (write r i 0) = b) (hd1 : d ≤ 1) (hbK : b < K)
    (hk : ∀ g', EdgeRb (CtxRb Lg cur node a.ctx v) node g' (Move.cur x (Mv.go d b x)) →
      Small s (write (write (write r i 0) i (Move.tok (Mv.go d b x))) (i + 1) 0) →
      P.Triple w W G n
        (· = (g', write (write (write r i 0) i (Move.tok (Mv.go d b x))) (i + 1) 0)) k Q) :
    P.Triple w W G n (· = (g, r)) (lowGo a i dE bE k) Q := by
  unfold lowGo
  refine tCallC hW le_rfl hargs (h.push hx hxP) (h.fit hx hxP) hr hn (by omega) ?_
  rintro g₁ u ⟨rfl, rfl⟩
  have hx₁ := EdgeRb.write_ctx (v' := pushCtx ℓ e R v) hx h.ctx_lt h.ctx_ne_cur h.ctx_ne_node
  refine ⟨h.fit_push hx₁ hxP, Nat.two_pow_pos s, fun hr₁ => ?_⟩
  refine tCallC hW le_rfl (vals := [d, b]) (by simp [hd, hb]) (h.move hx₁ hxP hd1 hbK)
    (h.fit_push hx₁ hxP) hr₁ hn (by omega) ?_
  rintro g₂ u ⟨hx₂, rfl⟩
  obtain ⟨htok, hcur⟩ := h.valid.go (d := d) hbK hxP
  refine ⟨h.fit_push hx₂ hcur, by omega, fun hr₂ => ?_⟩
  refine tCallC hW le_rfl (vals := []) (by simp) (h.pop hx₂ hcur) (h.fit_push hx₂ hcur) hr₂ hn
    (by omega) ?_
  rintro g₃ u ⟨rfl, rfl⟩
  have hx₃ := EdgeRb.write_ctx (v' := v) hx₂ h.ctx_lt h.ctx_ne_cur h.ctx_ne_node
  exact ⟨h.fit hx₃ hcur, Nat.two_pow_pos s, fun hr₃ => hk _ hx₃ hr₃⟩

/-- **The forward move of a line along a lower row**: from the cursor `x` in the layout with the
context `v`, the procedure makes the move `(guardMove Mv fun x z => src x && guard z).up q x` of
the line. -/
theorem lowUp_triple (h : LowerHyp S P w W G a Lg cur node Mv src guard K Pc v ℓ e R q nC)
    {g : List ℕ} {x : ℕ} (hx : EdgeRb (CtxRb Lg cur node a.ctx v) node g x) (hxP : x < Pc)
    (hW : 16 * (2 * s + 1) ≤ W) (hs : ℓ < 2 ^ s ∧ e < 2 ^ s ∧ R < 2 ^ s ∧ K + 1 < 2 ^ s)
    (hn : 16 * (2 * s + 1) + 1 + nC ≤ n) :
    P.Triple w W G n (· = (g, [ℓ, e, R])) (lowUpBody a) fun y =>
      Moved (CtxRb Lg cur node a.ctx v) node g y.1 (y.2.getD 0 0)
        ((Mv.up q x).filter fun tz => src x && guard tz.2) := by
  obtain ⟨hℓ, he, hR, hK⟩ := hs
  have hr : Small s [ℓ, e, R] := ⟨by simp, by simp; omega⟩
  have hq := h.port_lt
  have hg := h.fit hx hxP
  unfold lowUpBody
  refine tCallC hW le_rfl (vals := [ℓ, e, R]) (by simp) (h.src hx hxP) hg hr hn (by omega) ?_
  rintro g' u ⟨rfl, rfl⟩
  refine ⟨hg, lt_of_le_of_lt (Bool.toNat_le _) (by omega), fun hr₁ => ?_⟩
  cases hsx : src x <;> rw [hsx] at hr₁
  · refine Triple.ite_of_lt (by simp [getD_write]) (tAssignEnd hW hg hr₁ (by omega)
      (Nat.two_pow_pos s) fun _ => ?_)
    simp [Moved, getD_write]
  refine Triple.ite_of_ge (by simp [getD_write]) ?_
  refine tCallC hW le_rfl (vals := [ℓ, e, R]) (by simp [getD_write]) (h.port hx hxP) hg hr₁ hn
    (by omega) ?_
  rintro g' u ⟨rfl, hu⟩
  rw [hu]
  refine ⟨hg, by omega, fun hr₂ => ?_⟩
  refine lowGo_triple h hW hn hK hx hxP hr₂ (by omega) (by simp [getD_write]) (d := 0) (b := q)
    (by simp) (by simp [getD_write]) (by omega) hq fun g₃ hx₃ hr₃ => ?_
  simp only [Move.go, ↓reduceIte] at hx₃ hr₃ ⊢
  have hup' : ∀ t z, Mv.up q x = some (t, z) → t < K ∧ z < Pc ∧ Mv.down t z = some (q, x) :=
    fun _ _ hu => h.valid.up_eq hq hxP hu
  generalize hup : Mv.up q x = o at hx₃ hr₃ hup' ⊢
  rcases o with _ | ⟨t, z⟩
  · refine Triple.ite_of_lt (by simp [getD_write, Move.tok]) (tAssignEnd hW (h.fit hx₃ hxP) hr₃
      (by omega) (Nat.two_pow_pos s) fun _ => ?_)
    exact ⟨EdgeRb.ctx_eq hx₃ hx, rfl⟩
  obtain ⟨ht, hzP, hdown⟩ := hup' t z rfl
  simp only [Move.cur] at hx₃
  refine Triple.ite_of_ge (by simp [getD_write, Move.tok]) ?_
  refine tCallC hW le_rfl (vals := [ℓ, e, R]) (by simp [getD_write]) (h.guard hx₃ hzP)
    (h.fit hx₃ hzP) hr₃ hn (by omega) ?_
  rintro g' u ⟨rfl, rfl⟩
  refine ⟨h.fit hx₃ hzP, lt_of_le_of_lt (Bool.toNat_le _) (by omega), fun hr₄ => ?_⟩
  cases hgz : guard z <;> rw [hgz] at hr₄
  · refine Triple.ite_of_lt (by simp [getD_write]) ?_
    refine lowGo_triple h hW hn hK hx₃ hzP hr₄ (by omega) (by simp [getD_write]) (d := 1)
      (b := t) (by simp) (by simp [getD_write, Move.tok]) le_rfl ht fun g₆ hx₆ hr₆ => ?_
    simp only [Move.go, one_ne_zero, ↓reduceIte, hdown, Move.cur] at hx₆
    refine tAssignEnd hW (h.fit hx₆ hxP) hr₆ (by omega) (Nat.two_pow_pos s) fun _ => ?_
    simp only [Moved, Option.filter_some, hgz, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨EdgeRb.ctx_eq hx₆ hx, rfl⟩
  · refine Triple.ite_of_ge (by simp [getD_write]) (tAssignEnd hW (h.fit hx₃ hzP) hr₄ (by omega)
      (by simp [getD_write, Move.tok]; omega) fun _ => ?_)
    simp only [Moved, Option.filter_some, hgz]
    exact ⟨hx₃, by simp [getD_write, Move.tok]⟩

open Classical in
/-- **The cursor before the move of a line along a lower row**: from the cursor `x` in the layout
with the context `v`, with the token `u`, the procedure moves to the cursor before the move whose
port is that of the line and whose source and target tests hold, if there is one. -/
theorem lowBack_triple (h : LowerHyp S P w W G a Lg cur node Mv src guard K Pc v ℓ e R q nC)
    {g : List ℕ} {x u : ℕ} (hx : EdgeRb (CtxRb Lg cur node a.ctx v) node g x) (hxP : x < Pc)
    (hu : u < K) (hW : 16 * (2 * s + 1) ≤ W)
    (hs : ℓ < 2 ^ s ∧ e < 2 ^ s ∧ R < 2 ^ s ∧ K + 1 < 2 ^ s)
    (hn : 16 * (2 * s + 1) + 1 + nC ≤ n) :
    P.Triple w W G n (· = (g, [ℓ, e, R, u])) (lowBackBody a) fun y =>
      Moved (CtxRb Lg cur node a.ctx v) node g y.1 (y.2.getD 0 0)
        (((Mv.down u x).filter fun pz => decide (pz.1 = q ∧ src pz.2 = true ∧ guard x = true)).map
          fun pz => (0, pz.2)) := by
  obtain ⟨hℓ, he, hR, hK⟩ := hs
  have hr : Small s [ℓ, e, R, u] := ⟨by simp, by simp; omega⟩
  have hq := h.port_lt
  have hg := h.fit hx hxP
  unfold lowBackBody
  refine tCallC hW le_rfl (vals := [ℓ, e, R]) (by simp) (h.guard hx hxP) hg hr hn (by omega) ?_
  rintro g' b ⟨rfl, rfl⟩
  refine ⟨hg, lt_of_le_of_lt (Bool.toNat_le _) (by omega), fun hr₁ => ?_⟩
  cases hgx : guard x <;> rw [hgx] at hr₁
  · refine Triple.ite_of_lt (by simp [getD_write]) (tAssignEnd hW hg hr₁ (by omega)
      (Nat.two_pow_pos s) fun _ => ?_)
    simp [Moved, getD_write]
  refine Triple.ite_of_ge (by simp [getD_write]) ?_
  refine tCallC hW le_rfl (vals := [ℓ, e, R]) (by simp [getD_write]) (h.port hx hxP) hg hr₁ hn
    (by omega) ?_
  rintro g' b ⟨rfl, hb⟩
  rw [hb]
  refine ⟨hg, by omega, fun hr₂ => ?_⟩
  refine lowGo_triple h hW hn hK hx hxP hr₂ (by omega) (by simp [getD_write]) (d := 1) (b := u)
    (by simp) (by simp [getD_write]) le_rfl hu fun g₃ hx₃ hr₃ => ?_
  simp only [Move.go, one_ne_zero, ↓reduceIte] at hx₃ hr₃ ⊢
  have hdown' : ∀ p z, Mv.down u x = some (p, z) → p < K ∧ z < Pc ∧ Mv.up p z = some (u, x) :=
    fun _ _ hd => h.valid.down_eq hu hxP hd
  generalize hdown : Mv.down u x = o at hx₃ hr₃ hdown' ⊢
  rcases o with _ | ⟨p, z⟩
  · refine Triple.ite_of_lt (by simp [getD_write, Move.tok]) (tAssignEnd hW (h.fit hx₃ hxP) hr₃
      (by omega) (Nat.two_pow_pos s) fun _ => ?_)
    exact ⟨EdgeRb.ctx_eq hx₃ hx, rfl⟩
  obtain ⟨hp, hzP, hup⟩ := hdown' p z rfl
  simp only [Move.cur] at hx₃
  refine Triple.ite_of_ge (by simp [getD_write, Move.tok]) ?_
  refine tCallC hW le_rfl (vals := [ℓ, e, R]) (by simp [getD_write]) (h.src hx₃ hzP)
    (h.fit hx₃ hzP) hr₃ hn (by omega) ?_
  rintro g' b ⟨rfl, rfl⟩
  refine ⟨h.fit hx₃ hzP, lt_of_le_of_lt (Bool.toNat_le _) (by omega), fun hr₄ => ?_⟩
  by_cases hok : p = q ∧ src z = true
  · obtain ⟨rfl, hsz⟩ := hok
    refine Triple.ite_of_ge (by simp [getD_write, Move.tok, hsz]) (tAssignEnd hW (h.fit hx₃ hzP)
      hr₄ (by omega) (show 1 < 2 ^ s by omega) fun _ => ?_)
    simp only [Moved, Option.filter_some, hsz, and_self, decide_true, ↓reduceIte,
      Option.map_some]
    exact ⟨hx₃, by simp [getD_write]⟩
  · refine Triple.ite_of_lt ?_ ?_
    · by_cases hpq : p = q
      · have hsz : src z = false := by simpa [hpq] using hok
        simp [getD_write, Move.tok, hsz]
      · simp [getD_write, Move.tok]
        omega
    refine lowGo_triple h hW hn hK hx₃ hzP hr₄ (by omega) (by simp [getD_write]) (d := 0)
      (b := p) (by simp) (by simp [getD_write, Move.tok]) (by omega) hp fun g₆ hx₆ hr₆ => ?_
    simp only [Move.go, ↓reduceIte, hup, Move.cur] at hx₆
    refine tAssignEnd hW (h.fit hx₆ hxP) hr₆ (by omega) (Nat.two_pow_pos s) fun _ => ?_
    simp only [Moved, Option.filter_some]
    rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact fun h' => hok ⟨h'.1, h'.2.1⟩)]
    exact ⟨EdgeRb.ctx_eq hx₆ hx, rfl⟩

/-- The cursor before the guarded move of a valid move: the inverse move whose port is that of
the line and whose guard holds. -/
theorem guardMove_back {Mv : Move ℕ} {K Pc q u x : ℕ} {src guard : ℕ → Bool}
    (hv : Mv.Valid K (· < Pc)) (hu : u < K) (hq : q < K) (hxP : x < Pc) :
    (((guardMove Mv fun x z => src x && guard z).down u x).map Prod.snd).filter
        (fun px => (guardMove Mv fun x z => src x && guard z).up q px = some (u, x)) =
      ((Mv.down u x).filter fun pz => decide (pz.1 = q ∧ src pz.2 = true ∧ guard x = true)).map
        Prod.snd := by
  change ((Mv.down u x).map Prod.snd).filter _ = _
  rcases hd : Mv.down u x with _ | ⟨p, z⟩
  · rfl
  obtain ⟨-, hz, hup⟩ := hv.down_eq hu hxP hd
  have key : (guardMove Mv fun x z => src x && guard z).up q z = some (u, x) ↔
      p = q ∧ src z = true ∧ guard x = true := by
    simp only [guardMove, Option.filter_eq_some_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := (hv.up_eq hq hz h1).2.2
      rw [hd] at this
      exact ⟨(Prod.mk.inj (Option.some.inj this)).1, h2, h3⟩
    · rintro ⟨rfl, h2, h3⟩
      exact ⟨hup, h2, h3⟩
  simp only [Option.map_some, Option.filter_some]
  have hk : decide ((guardMove Mv fun x z => src x && guard z).up q z = some (u, x)) =
      decide (p = q ∧ src z = true ∧ guard x = true) := decide_eq_decide.mpr key
  rw [hk]
  by_cases hc : p = q ∧ src z = true ∧ guard x = true <;> simp [hc]

end Move

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
