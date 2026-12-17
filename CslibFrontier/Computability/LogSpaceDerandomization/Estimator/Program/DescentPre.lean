/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStepNeed

/-!
# The predecessor step of the descent tour as a procedure

The edge procedure of a predecessor tour (`Turing.CounterProgram.WithCalls.Tour.edgeHyp`) calls a
*predecessor procedure* on the number `i` of a candidate: it replaces the state held in the global
registers by its predecessor with index `i`, if there is one, and else changes nothing. For the
descent of a position (`PositionDescent`) this file gives that procedure.

A predecessor of the descent tour is a candidate (`PositionDescent.cand`) that is a legal node,
has index `i` and from which the forward step reproduces the state. The procedure does not save
the cursor: it makes every check that does not move the cursor first, and the candidates that move
the cursor (`PositionDescent.back`, `PositionDescent.unclose`) are made by row procedures that
check, before they move, that the forward step from the moved cursor reproduces the old one
(`PositionDescent.backAt`, `PositionDescent.uncloseAt`). So a failed check never moves the cursor.
The checks that depend on the rows — the inverse route with its forward check
(`PositionDescent.routeBackAt`) and the bounds of a pop node (`PositionDescent.popOk`) — are row
procedures too (`PositionDescent.PreRowHyp`); the checks that depend only on the node are made by
the procedure. On a legal state these checks are exactly the filter of the tour
(`PositionDescent.pre_walk_nil` and the following lemmas).

The frame discipline is that of the step: a row procedure is called with the node in its register,
gets only the numbers that name its group and line (and, for the undone move at the first walk
node of a child row, the number of records to skip), and restores the node register; the procedure
clears the node from its local registers across the call (`PositionDescent.rowCall`). So while it
calls a row procedure, the local registers hold only the number of the candidate and numbers that
name the group (`PositionDescent.sPre`), and its need has the form of that of the step
(`PositionDescent.pre_need_le`).

## Main definitions

* `PositionDescent.PreRowHyp`: the hypotheses on the row procedures of the predecessor step.
* `PositionDescent.preBody`: the predecessor procedure.

## Main results

* `PositionDescent.pre_walk_nil` and the following lemmas: on a legal state, the predecessors of
  the tour are given by the checks of the row procedures.
* `PositionDescent.pre_triple`, `PositionDescent.PrePost.edgeOK`: the predecessor procedure makes
  the predecessor step of the tour.
* `PositionDescent.pre_need_le`: the need of the predecessor procedure, by the budget of the root.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

namespace PositionDescent

variable {ρ σ : Type} (D : PositionDescent ρ σ) (root : ρ)

/-! ### The checks of the row procedures -/

open Classical in
/-- The cursor before the move of the line of term `e` of group code `ℓ`, at the moved cursor `x`
and with the token `u`, if the move from it reproduces `x` with token `u` and the child of the
line has the code `ch` (`PositionDescent.childCode`). -/
noncomputable def backAt (rs : List Record) (ℓ e u ch : ℕ) (x : σ) : Option σ :=
  (D.lineAt root rs ℓ e).bind fun l => ((l.move.down u x).map Prod.snd).filter fun px =>
    decide (l.move.up l.port px = some (u, x) ∧ D.childCode (some l) = ch)

/-- The number of the list before the group with code `ℓ` from which the route reaches `r`, if it
is below the bound of the group. -/
def routeBackAt (rs : List Record) (ℓ : ℕ) (r : ℕ ⊕ ℕ) (x : σ) : Option ℕ :=
  (D.row root rs).bind fun c => (D.routeBack c x ℓ r).filter fun o =>
    decide (D.route c x ℓ o = some r ∧ o < D.ordinals c ℓ)

/-- The bounds of a pop node with group code `ℓ` and digits `n` in the row of the records. -/
def popOk (rs : List Record) (ℓ n : ℕ) : Bool :=
  ((D.row root rs).map fun c =>
    decide (ℓ < D.groups c ∧ n ≤ Nat.pair (D.terms c ℓ) D.tokens + 1)).getD false

open Classical in
/-- The cursor before the final map of the record of group code `ℓ` with digits `n`, at the
endpoint `y`, if the final map and the terminal test from it reproduce `y`, the record is within
the bounds of its row, and the line has a child unless `leaf`. -/
noncomputable def uncloseAt (rs : List Record) (ℓ n : ℕ) (leaf : Bool) (y : σ) : Option σ :=
  (D.row root rs).bind fun c => (D.line c ℓ (Record.unpack ℓ n).term).bind fun l =>
    (l.postBack y).filter fun x => decide ((l.post x).filter l.fits = some y ∧
      D.RecordOk c (Record.unpack ℓ n) ∧ (leaf = true ∨ l.child.isSome))

/-! ### The predecessors of the tour by the checks -/

variable {D root} {Lb : σ → Prop}

/-- A filter on one value by a decided predicate, by an equivalent proposition. -/
private theorem filter_some_of_iff {α : Type} {a : α} {Q : α → Prop} {inst : DecidablePred Q}
    {P : Prop} [Decidable P] (h : Q a ↔ P) :
    (some a).filter (fun z => @decide (Q z) (inst z)) = if P then some a else none := by
  by_cases hP : P
  · simp [Option.filter_some, h.mpr hP, hP]
  · have : ¬ Q a := fun hq => hP (h.mp hq)
    simp [Option.filter_some, this, hP]

theorem pre_walk_nil {x : σ} {o : ℕ} :
    (D.tour root).pre (x, .walk [] 0 o) 0 =
      if o < D.ports ∧ D.admits x o = true then some (x, .start o) else none := by
  simp only [tour, cand]
  by_cases h : D.admits x o = true <;> by_cases ho : o < D.ports <;>
    simp [Option.filter, step, idx, NodeLegal, h, ho]

open Classical in
/-- The filter of the tour on the candidates of an inverse route. -/
private theorem filter_route {rs : List Record} {c : ρ} {ℓ : ℕ} {r : ℕ ⊕ ℕ} {x : σ}
    {y : σ × Node} (hs : D.Stack root rs) (hc : D.row root rs = some c) (hℓ : ℓ < D.groups c)
    (hy : ∀ o', D.step root (x, .walk rs ℓ o') = some y ↔ D.route c x ℓ o' = some r) :
    ((D.routeBack c x ℓ r).map fun o => (x, Node.walk rs ℓ o)).filter (fun z =>
      decide (D.step root z = some y ∧ idx z.2 = 0 ∧ D.NodeLegal root z.2)) =
      (D.routeBackAt root rs ℓ r x).map (x, .walk rs ℓ ·) := by
  simp only [routeBackAt, hc, Option.bind_some]
  cases D.routeBack c x ℓ r with
  | none => simp
  | some o' =>
    have e : (D.step root (x, .walk rs ℓ o') = some y ∧ idx (Node.walk rs ℓ o') = 0 ∧
        D.NodeLegal root (.walk rs ℓ o')) ↔ (D.route c x ℓ o' = some r ∧ o' < D.ordinals c ℓ) := by
      simp only [hy, idx, true_and, NodeLegal, hs, hc, Option.some.injEq, exists_eq_left', hℓ]
    simp only [Option.map_some, Option.filter_some]
    split_ifs with h1 h2 h2 <;>
      simp only [decide_eq_true_eq] at h1 h2 <;> first | rfl | (exfalso; tauto)

open Classical in
/-- The filter of the tour on the candidate of an undone move. -/
private theorem filter_back {rs : List Record} {ℓ e u ch : ℕ} {l : DescentLine ρ σ} {x : σ}
    {y : σ × Node} (hl : D.lineAt root rs ℓ e = some l)
    (hleg : D.NodeLegal root (.chosen rs ℓ e))
    (hy : ∀ x', D.step root (x', .chosen rs ℓ e) = some y ↔
      (l.move.up l.port x' = some (u, x) ∧ D.childCode (some l) = ch)) :
    (D.back root rs ⟨ℓ, e, u⟩ x).filter (fun z =>
      decide (D.step root z = some y ∧ idx z.2 = 0 ∧ D.NodeLegal root z.2)) =
      (D.backAt root rs ℓ e u ch x).map (·, .chosen rs ℓ e) := by
  simp only [back, backAt, hl, Option.bind_some]
  cases l.move.down u x with
  | none => simp
  | some px =>
    obtain ⟨p, x'⟩ := px
    have e : (D.step root (x', .chosen rs ℓ e) = some y ∧ idx (Node.chosen rs ℓ e) = 0 ∧
        D.NodeLegal root (.chosen rs ℓ e)) ↔
        (l.move.up l.port x' = some (u, x) ∧ D.childCode (some l) = ch) := by
      simp only [hy, idx, hleg, and_true]
    simp only [Option.map_some, Option.filter_some]
    split_ifs with h1 h2 h2 <;>
      simp only [decide_eq_true_eq] at h1 h2 <;> first | rfl | (exfalso; tauto)

theorem pre_walk_succ {rs : List Record} {ℓ o : ℕ} (hy : D.NodeLegal root (.walk rs (ℓ + 1) o))
    {x : σ} : (D.tour root).pre (x, .walk rs (ℓ + 1) o) 0 =
      (D.routeBackAt root rs ℓ (.inl o) x).map (x, .walk rs ℓ ·) := by
  obtain ⟨hs, c, hc, hℓ, -⟩ := hy
  simp only [tour, cand, hc, Option.bind_some]
  refine filter_route hs hc (by omega) fun o' => ?_
  simp only [step, hc, Option.bind_some]
  cases D.route c x ℓ o' with
  | none => simp
  | some r => cases r <;> simp

theorem pre_chosen {rs : List Record} {ℓ e : ℕ} (hy : D.NodeLegal root (.chosen rs ℓ e))
    {x : σ} : (D.tour root).pre (x, .chosen rs ℓ e) 0 =
      (D.routeBackAt root rs ℓ (.inr e) x).map (x, .walk rs ℓ ·) := by
  obtain ⟨hs, c, hc, hℓ, -⟩ := hy
  simp only [tour, cand, hc, Option.bind_some]
  refine filter_route hs hc hℓ fun o' => ?_
  simp only [step, hc, Option.bind_some]
  cases D.route c x ℓ o' with
  | none => simp
  | some r => cases r <;> simp

theorem pre_arrived {rs : List Record} {rc : Record} (hy : D.NodeLegal root (.arrived rs rc))
    {x : σ} : (D.tour root).pre (x, .arrived rs rc) 0 =
      (D.backAt root rs rc.code rc.term rc.token 1 x).map (·, .chosen rs rc.code rc.term) := by
  obtain ⟨hs, c, hc, hrc⟩ := hy
  simp only [tour, cand]
  cases hl : D.lineAt root rs rc.code rc.term with
  | none => simp [back, backAt, hl]
  | some l =>
    refine filter_back hl ⟨hs, c, hc, hrc.1, hrc.2.1⟩ fun x' => ?_
    simp only [step, hl, Option.bind_some, childCode]
    cases hu : l.move.up l.port x' with
    | none => simp
    | some tx =>
      obtain ⟨t, y⟩ := tx
      cases hch : l.child with
      | none => simp [Record.eq_iff]; tauto
      | some cq => obtain ⟨c', q⟩ := cq; simp; split_ifs <;> simp

theorem pre_walk_cons {rc : Record} {rs : List Record} {o : ℕ}
    (hy : D.NodeLegal root (.walk (rc :: rs) 0 o)) {x : σ} :
    (D.tour root).pre (x, .walk (rc :: rs) 0 o) 0 =
      (D.backAt root rs rc.code rc.term rc.token (o + 2) x).map
        (·, .chosen rs rc.code rc.term) := by
  obtain ⟨hs, c', hc', -, ho⟩ := hy
  obtain ⟨l, hl, q, hq⟩ := row_cons_eq_some.mp hc'
  obtain ⟨c, hc, -⟩ := lineAt_eq_some.mp hl
  simp only [tour, cand]
  refine filter_back hl ⟨hs.1, c, hc, (hs.2 c hc).1, (hs.2 c hc).2.1⟩ fun x' => ?_
  simp only [step, hl, Option.bind_some, childCode, hq]
  cases hu : l.move.up l.port x' with
  | none => simp
  | some tx =>
    obtain ⟨t, y⟩ := tx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Node.walk.injEq,
      List.cons.injEq, Record.eq_iff, true_and, and_true]
    split_ifs with hqo
    · simp only [Nat.add_right_cancel_iff]; tauto
    · simp only [and_false, iff_false]
      rintro ⟨-, -, rfl⟩
      exact hqo ho

theorem popOk_iff {rs : List Record} {ℓ n : ℕ} : D.popOk root rs ℓ n = true ↔
    ∃ c, D.row root rs = some c ∧ ℓ < D.groups c ∧ n ≤ Nat.pair (D.terms c ℓ) D.tokens + 1 := by
  unfold popOk
  cases D.row root rs <;> simp

private theorem pop_legal {rs : List Record} {ℓ n : ℕ} (hs : D.Stack root rs) (hn : 0 < n) :
    D.NodeLegal root (.pop rs ℓ n) ↔ D.popOk root rs ℓ n = true := by
  rw [popOk_iff]
  simp only [NodeLegal, hs, hn, true_and]

theorem pre_done {rs : List Record} (hy : D.NodeLegal root (.done rs)) {y : σ} :
    (D.tour root).pre (y, .done rs) 0 =
      if D.popOk root rs 0 1 then some (y, .pop rs 0 1) else none := by
  simp only [tour, cand]
  refine filter_some_of_iff ?_
  simp only [step, idx, pop_legal hy.1 Nat.one_pos]
  simp

theorem pre_pop_digit {rs : List Record} {ℓ n b : ℕ} (hy : D.NodeLegal root (.pop rs ℓ n))
    (hb : b < 2) {y : σ} : (D.tour root).pre (y, .pop rs ℓ n) b =
      if D.popOk root rs ℓ (2 * n + b) then some (y, .pop rs ℓ (2 * n + b)) else none := by
  obtain ⟨hs, c, hc, hℓ, hn, -⟩ := hy
  have hst : D.step root (y, .pop rs ℓ (2 * n + b)) = some (y, .pop rs ℓ n) := by
    simp only [step, show 2 ≤ 2 * n + b by omega, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
      Node.pop.injEq, true_and]
    omega
  have hidx : idx (.pop rs ℓ (2 * n + b)) = b := by
    simp only [idx, show 2 ≤ 2 * n + b by omega, ↓reduceIte]
    omega
  have hcand : D.cand root (y, .pop rs ℓ n) b = some (y, .pop rs ℓ (2 * n + b)) := by
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp [cand]
  simp only [tour, hcand]
  refine filter_some_of_iff ?_
  simp only [hst, hidx, pop_legal hs (show 0 < 2 * n + b by omega)]
  simp

theorem pre_pop_up {rs : List Record} {ℓ n : ℕ} (hy : D.NodeLegal root (.pop rs ℓ n)) {y : σ} :
    (D.tour root).pre (y, .pop rs ℓ n) 2 =
      if n < 2 ∧ D.popOk root rs (ℓ + 1) 1 then some (y, .pop rs (ℓ + 1) 1) else none := by
  obtain ⟨hs, c, hc, hℓ, hn, -⟩ := hy
  simp only [tour, cand]
  refine filter_some_of_iff ?_
  simp only [step, idx, pop_legal hs Nat.one_pos]
  simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Option.some.injEq, Prod.mk.injEq, Node.pop.injEq, true_and]
  exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

open Classical in
theorem pre_pop_unclose {rs : List Record} {ℓ n : ℕ} (hy : D.NodeLegal root (.pop rs ℓ n))
    (leaf : Bool) {y : σ} : (D.tour root).pre (y, .pop rs ℓ n) (if leaf then 3 else 4) =
      (D.uncloseAt root rs ℓ n leaf y).map
        (·, if leaf then .arrived rs (Record.unpack ℓ n) else .done (Record.unpack ℓ n :: rs)) := by
  obtain ⟨hs, c, hc, hℓ, hn, -⟩ := hy
  set rc := Record.unpack ℓ n with hrc
  have hpack : rc.pack = n := by
    simp only [hrc, Record.unpack, Record.pack, Nat.pair_unpair]
    omega
  have hcode : rc.code = ℓ := rfl
  have hcand : D.cand root (y, .pop rs ℓ n) (if leaf then 3 else 4) =
      D.unclose root rs ℓ n leaf y := by cases leaf <;> rfl
  simp only [tour, hcand, unclose, uncloseAt, lineAt, hc, Option.bind_some]
  cases hl : D.line c ℓ rc.term with
  | none => simp
  | some l =>
    simp only [Option.bind_some]
    cases l.postBack y with
    | none => simp
    | some x =>
      have e : (D.step root (x, if leaf then .arrived rs rc else .done (rc :: rs)) =
            some (y, .pop rs ℓ n) ∧
          idx (if leaf then Node.arrived rs rc else .done (rc :: rs)) = (if leaf then 3 else 4) ∧
          D.NodeLegal root (if leaf then .arrived rs rc else .done (rc :: rs))) ↔
          ((l.post x).filter l.fits = some y ∧ D.RecordOk c rc ∧
            (leaf = true ∨ l.child.isSome)) := by
        have hcl : D.close root rs rc x = ((l.post x).filter l.fits).map (·, .pop rs ℓ n) := by
          simp [close, lineAt, hcode, hc, hl, hpack]
        have hst : D.step root (x, if leaf then .arrived rs rc else .done (rc :: rs)) =
            D.close root rs rc x := by cases leaf <;> rfl
        have hcl' : D.close root rs rc x = some (y, .pop rs ℓ n) ↔
            (l.post x).filter l.fits = some y := by
          rw [hcl]
          cases (l.post x).filter l.fits <;> simp
        rw [hst, hcl']
        cases leaf with
        | true =>
          simp only [↓reduceIte, idx, true_and, NodeLegal, hs, hc, Option.some.injEq,
            exists_eq_left', true_or, and_true]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, idx, true_and, NodeLegal, Stack, hs, hc,
            Option.some.injEq, forall_eq', false_or, row, Option.bind_some, hcode, hl]
          cases l.child <;> simp
      simp only [Option.map_some]
      refine (filter_some_of_iff (Q := fun z => D.step root z = some (y, .pop rs ℓ n) ∧
        idx z.2 = (if leaf then 3 else 4) ∧ D.NodeLegal root z.2) e).trans ?_
      by_cases h : (l.post x).filter l.fits = some y ∧ D.RecordOk c rc ∧
          (leaf = true ∨ l.child.isSome)
      · rw [ite_eq_left h, Option.filter_some, ite_eq_left (decide_eq_true h)]
        rfl
      · rw [ite_eq_right h, Option.filter_some, ite_eq_right (fun h' => h (of_decide_eq_true h'))]
        rfl

/-! ### The row procedures of the predecessor step -/

/-- The numbers of the procedures and primitives that the predecessor procedure uses besides those
of the step. -/
structure PreIdx extends DescentIdx where
  /-- The undone move of a line with its forward check, on `[ℓ, e, u, ch, d]`. -/
  back : ℕ
  /-- The inverse route with its forward check, on `[ℓ, routeCode r]`. -/
  routeBack : ℕ
  /-- The bounds of a pop node, on `[ℓ, n]`. -/
  popOk : ℕ
  /-- The undone final map with its forward check, on `[ℓ, n, leaf]`. -/
  unclose : ℕ
  /-- The primitive `Turing.CounterProgram.WithCalls.Nums.unpairPrim`. -/
  unpair : ℕ

variable (D root) in
/-- **The hypotheses on the row procedures of the predecessor step.** As for the step
(`PositionDescent.RowHyp`), a row procedure is called at a legal state held in the global
registers, with the node `k` in its register, gets only the numbers that name its group and line,
and restores the node register. Its row is that of the records of `k`, except for the undone move
of a line at the first walk node of a child row, whose row is that of the records below the top
one: the undone move gets the number `d` of records to skip, a constant. Each meets its
specification `S` within the budget `nRow rs ℓ` at the records `rs` of its row and the group code
`ℓ`, and ends as the checks say: the procedures that may move the cursor move it only if the
forward step from the moved cursor reproduces `x`. -/
structure PreRowHyp (S : Spec) (P : WithCalls) (w : List Bool) (W G : ℕ) (Lb : σ → Prop)
    (Rb' : List ℕ → σ → Prop) (a : PreIdx) (B : ℕ) (nRow : List Record → ℕ → ℕ) : Prop where
  back {g : List ℕ} {x : σ} {k : Node} {rs : List Record} {ℓ e u ch d : ℕ} :
    EdgeR Rb' a.node (D.pk root B) g (x, k) → D.Legal root Lb (x, k) → k.records.drop d = rs →
    Call S P w W G a.back g [ℓ, e, u, ch, d] (nRow rs ℓ) fun g' v =>
      Moved Rb' a.node g g' v ((D.backAt root rs ℓ e u ch x).map ((0, ·)))
  routeBack {g : List ℕ} {x : σ} {k : Node} {rs : List Record} {ℓ : ℕ} {r : ℕ ⊕ ℕ} :
    EdgeR Rb' a.node (D.pk root B) g (x, k) → D.Legal root Lb (x, k) → k.records = rs →
    Call S P w W G a.routeBack g [ℓ, routeCode (some r)] (nRow rs ℓ) fun g' v =>
      g' = g ∧ v = (D.routeBackAt root rs ℓ r x).elim 0 (· + 1)
  popOk {g : List ℕ} {x : σ} {k : Node} {rs : List Record} {ℓ n : ℕ} :
    EdgeR Rb' a.node (D.pk root B) g (x, k) → D.Legal root Lb (x, k) → k.records = rs →
    Call S P w W G a.popOk g [ℓ, n] (nRow rs ℓ) fun g' v =>
      g' = g ∧ v = (D.popOk root rs ℓ n).toNat
  unclose {g : List ℕ} {x : σ} {k : Node} {rs : List Record} {ℓ n : ℕ} {leaf : Bool} :
    EdgeR Rb' a.node (D.pk root B) g (x, k) → D.Legal root Lb (x, k) → k.records = rs →
    Call S P w W G a.unclose g [ℓ, n, leaf.toNat] (nRow rs ℓ) fun g' v =>
      Moved Rb' a.node g g' v ((D.uncloseAt root rs ℓ n leaf x).map ((0, ·)))

/-- The binary digits of the numbers that the predecessor procedure passes to a row procedure at
a node: its own numbers, and the record that a walk node at the start of a child row pushed. -/
def Node.preBits : Node → ℕ
  | .walk (r :: _) 0 o => Nat.size o + r.bits
  | .done _ => 0
  | k => k.own

theorem Node.walk_own_le_preBits (rs : List Record) (ℓ o : ℕ) :
    (Node.walk rs ℓ o).own ≤ (Node.walk rs ℓ o).preBits := by
  cases rs <;> cases ℓ <;> simp [Node.own, Node.preBits]

variable (D) in
/-- The binary digits of each local register of the predecessor procedure while it calls a row
procedure: the numbers that it passes, a tag, the number of the candidate and a token. -/
def sPre (k : Node) : ℕ := 2 * k.preBits + Nums.len D.tokens + 8

variable (D root) in
/-- The binary digits of the local registers of the predecessor procedure at a node; they bound
those of the step procedure too (`PositionDescent.sz`). -/
noncomputable def szPre (B : ℕ) (k : Node) : ℕ :=
  9 * Nums.len (D.pk root B k) + 16 * Nums.len (D.bnd root k) + 4 * Nums.len B + 64 +
    2 * k.preBits + k.callBits

/-- The budget of the row procedure that the predecessor procedure calls at a node and a number of
a candidate. -/
def preNeed (nRow : List Record → ℕ → ℕ) : Node → ℕ → ℕ
  | .walk [] 0 _, _ => nRow [] 0
  | .walk (r :: rs) 0 _, _ => nRow rs r.code
  | .walk rs (ℓ + 1) _, _ => nRow rs ℓ
  | .chosen rs ℓ _, _ => nRow rs ℓ
  | .arrived rs r, _ => nRow rs r.code
  | .done rs, _ => nRow rs 0
  | .pop rs ℓ _, i => if i = 2 then nRow rs (ℓ + 1) else nRow rs ℓ
  | .start _, _ => 0

/-! ### The predecessor procedure -/

section Body

variable (a : PreIdx) (B ports : ℕ)

/-- No predecessor: return `0` without a change. -/
def preNone : Stmt := .assign 0 (.const 0)

/-- The start with the port in register `12`: its bound and its start test. -/
def preStart : Stmt :=
  .ite (.reg 12) (.const ports)
    (.seq (rowCall a.toDescentIdx B 13 a.admits [.reg 12])
      (.ite (.reg 13) (.const 1) preNone
        (.seq (.store a.node (.mul (.const (2 * B * B)) (.reg 12))) (.assign 0 (.const 1)))))
    preNone

/-- The chosen node before the move of the record in registers `5`, `6`, `7`, with the child code
`ch`, skipping `d` records; its records are those behind the first `dc` numbers of register `4`. -/
def preBack (dc d : ℕ) (ch : Expr) : Stmt :=
  .seq (rowCall a.toDescentIdx B 13 a.back [.reg 5, .reg 6, .reg 7, ch, .const d])
    (.ite (.reg 13) (.const 1) preNone
      (.seq (.prim 10 a.drop [.const dc, .reg 4])
        (build a.toDescentIdx B [.const 2, .reg 5, .reg 6] (.reg 10) (.const 2) (.const 0)
          (.const 0))))

/-- The walk node before the route at the group code in register `5`, to the route value `r`; its
records are those behind the first two numbers of register `4`. -/
def preRoute (r : Expr) : Stmt :=
  .seq (rowCall a.toDescentIdx B 13 a.routeBack [.reg 5, r])
    (.ite (.reg 13) (.const 1) preNone
      (.seq (.prim 7 a.drop [.const 2, .reg 4])
        (build a.toDescentIdx B [.const 1, .reg 5, .sub (.reg 13) (.const 1)] (.reg 7) (.const 2)
          (.const 0) (.const 0))))

/-- The pop node with the group code in register `5` and the digits in register `6`, if it is
within the bounds; its records are those behind the first `dc` numbers of register `4`. -/
def prePop (dc : ℕ) : Stmt :=
  .seq (rowCall a.toDescentIdx B 13 a.popOk [.reg 5, .reg 6])
    (.ite (.reg 13) (.const 1) preNone
      (.seq (.prim 7 a.drop [.const dc, .reg 4])
        (build a.toDescentIdx B [.const 5, .reg 5, .reg 6] (.reg 7) (.const 6)
          (popIdxE (.reg 5) (.reg 6)) (.const 0))))

/-- The arrived leaf (candidate `3`) or the finished child row (candidate `4`) before the final
map of the record with group code in register `5` and digits in register `6`; its records are
those behind the first two numbers of register `4`. -/
def preUnclose : Stmt :=
  .seq (rowCall a.toDescentIdx B 13 a.unclose [.reg 5, .reg 6, .sub (.const 4) (.reg 0)])
    (.ite (.reg 13) (.const 1) preNone
      (.seq (.prim 7 a.drop [.const 2, .reg 4])
        (.seq (.prim 8 a.unpair [.sub (.reg 6) (.const 1), .const 0])
          (.seq (.prim 10 a.unpair [.sub (.reg 6) (.const 1), .const 1])
            (.ite (.reg 0) (.const 4)
              (build a.toDescentIdx B [.const 3, .reg 5, .reg 8, .reg 10] (.reg 7) (.const 2)
                (.const 3) (.const 0))
              (build a.toDescentIdx B [.const 4, .reg 5, .reg 8, .reg 10] (.reg 7) (.const 2)
                (.const 4) (.const 0)))))))

/-- At a walk node: the start, the undone move of the last record, or the inverse route. The
records are tested in register `14`, which is cleared before a call. -/
def preWalk : Stmt :=
  .seq (.prim 5 a.nth [.const 0, .reg 4]) (.seq (.prim 12 a.nth [.const 1, .reg 4])
    (.ite (.reg 5) (.const 1)
      (.seq (.prim 14 a.drop [.const 2, .reg 4])
        (.ite (.reg 14) (.const 1) (preStart a B ports)
          (.seq (.assign 14 (.const 0))
            (.seq (.prim 5 a.nth [.const 2, .reg 4]) (.seq (.prim 6 a.nth [.const 3, .reg 4])
              (.seq (.prim 7 a.nth [.const 4, .reg 4])
                (preBack a B 5 1 (.add (.reg 12) (.const 2)))))))))
      (.seq (.assign 5 (.sub (.reg 5) (.const 1)))
        (preRoute a B (.add (.mul (.const 2) (.reg 12)) (.const 1))))))

/-- At a chosen node: the inverse route. -/
def preChosen : Stmt :=
  .seq (.prim 5 a.nth [.const 0, .reg 4]) (.seq (.prim 6 a.nth [.const 1, .reg 4])
    (preRoute a B (.add (.mul (.const 2) (.reg 6)) (.const 2))))

/-- At a pop node: a longer digit string (candidates `0`, `1`), the next group code
(candidate `2`), or the undone final map (candidates `3`, `4`). -/
def prePopNode : Stmt :=
  .seq (.prim 5 a.nth [.const 0, .reg 4]) (.seq (.prim 6 a.nth [.const 1, .reg 4])
    (.ite (.reg 0) (.const 2)
      (.seq (.assign 6 (.add (.mul (.const 2) (.reg 6)) (.reg 0))) (prePop a B 2))
      (.ite (.reg 0) (.const 3)
        (.ite (.reg 6) (.const 2)
          (.seq (.assign 5 (.add (.reg 5) (.const 1))) (.seq (.assign 6 (.const 1))
            (prePop a B 2)))
          preNone)
        (preUnclose a B))))

/-- **The predecessor procedure**: load the node, and dispatch on its tag. -/
def preBody : Stmt :=
  .seq (.load 1 a.node) (.ite (.mod (.reg 1) (.const B)) (.const 1) preNone
    (.seq (.assign 2 (.div (.reg 1) (.const (2 * B * B * B))))
      (.seq (.prim 3 a.nth [.const 0, .reg 2]) (.seq (.prim 4 a.drop [.const 1, .reg 2])
        (.ite (.reg 3) (.const 2) (.ite (.reg 3) (.const 1) preNone (preWalk a B ports))
          (.ite (.reg 3) (.const 3) (preChosen a B)
            (.ite (.reg 3) (.const 4) (readRecord a.toDescentIdx (preBack a B 3 0 (.const 1)))
              (.ite (.reg 3) (.const 5)
                (.seq (.assign 5 (.const 0)) (.seq (.assign 6 (.const 1)) (prePop a B 0)))
                (.ite (.reg 3) (.const 6) (prePopNode a B) preNone)))))))))

end Body

variable (D root) in
/-- The end of the predecessor procedure from the global registers `g` at the state `z` and the
candidate `i`: the predecessor of the tour in the global registers with value `1`, or no change
and value `0`. -/
def PrePost (Rb' : List ℕ → σ → Prop) (node B : ℕ) (g : List ℕ) (z : σ × Node) (i : ℕ)
    (y : List ℕ × List ℕ) : Prop :=
  ((D.tour root).pre z i).elim (y.1 = g ∧ y.2.getD 0 0 = 0) fun z' =>
    EdgeR Rb' node (D.pk root B) y.1 z' ∧ y.2.getD 0 0 = 1

/-- With a unique cursor and an injective packing, the end of the predecessor procedure is the
predecessor step of `Turing.CounterProgram.WithCalls.Tour.EdgeOK`. -/
theorem PrePost.edgeOK {Rb' : List ℕ → σ → Prop} {node B : ℕ} (hB : 7 ≤ B)
    (hu : ∀ {g x x'}, Rb' g x → Rb' g x' → x = x') {start : ℕ → Node} {sink : Node}
    {port' : Node → ℕ} {g : List ℕ} {z : σ × Node} {i : ℕ} {y : List ℕ × List ℕ}
    (hR : EdgeR Rb' node (D.pk root B) g z) (h : D.PrePost root Rb' node B g z i y) :
    EdgeOK (D.tour root) (EdgeR Rb' node (D.pk root B)) (EdgeRb Rb' node) start sink port' 1 i
      g y.1 (y.2.getD 0 0) := by
  intro z' hR'
  have : z' = z := Prod.ext (hu hR'.1 hR.1) (pk_injective hB (hR'.2.symm.trans hR.2))
  subst this
  exact h

/-! ### Bounds -/

theorem len_add_le (u v : ℕ) : Nums.len (u + v) ≤ Nums.len u + Nums.len v + 1 := by
  refine Nums.len_le_of_lt_two_pow ?_
  have h1 := Nums.lt_two_pow_len u
  have h2 := Nums.lt_two_pow_len v
  have h3 : 2 ^ Nums.len u ≤ 2 ^ (Nums.len u + Nums.len v) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ Nums.len v ≤ 2 ^ (Nums.len u + Nums.len v) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]
  omega

theorem lt_len_U {v U : ℕ} (h : v ≤ 2 * U + 7) : v < 2 ^ (Nums.len U + 3) := by
  have h1 := Nums.lt_two_pow_len U
  have h2 : 2 ^ (Nums.len U + 3) = 8 * 2 ^ Nums.len U := by rw [pow_add]; ring
  have h3 := Nat.one_le_two_pow (n := Nums.len U)
  omega

theorem le_enc_of_mem {v : ℕ} {l : List ℕ} (h : v ∈ l) : v ≤ Nums.enc l := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  rw [← Nums.nth_enc j l hj]
  exact Nums.nth_le _ _

theorem enc_drop_le (j : ℕ) (l : List ℕ) : Nums.enc (l.drop j) ≤ Nums.enc l := by
  by_cases h : j ≤ l.length
  · rw [← Nums.drop_enc j l h]
    exact Nums.drop_le _ _
  · rw [List.drop_eq_nil_of_le (by omega)]
    simp [Nums.enc]

theorem szPre_bound {B : ℕ} (k : Node) :
    D.sPre k ≤ D.szPre root B k ∧
      9 * Nums.len (D.pk root B k + D.bnd root k) + 36 ≤ D.szPre root B k := by
  have h1 := len_add_le (D.pk root B k) (D.bnd root k)
  have h2 : Nums.len D.tokens ≤ Nums.len (D.bnd root k) := len_mono (D.tokens_le_bnd root k)
  simp only [sPre, szPre]
  omega

/-! ### The predecessor procedure makes the predecessor step -/

@[local simp] private theorem getD_write_same (r : List ℕ) (i v : ℕ) :
    (write r i v).getD i 0 = v := by
  rw [getD_write]; simp

private theorem write_write_same (r : List ℕ) (i a b : ℕ) :
    write (write r i a) i b = write r i b := by
  induction i generalizing r with
  | zero => cases r <;> rfl
  | succ i ih => cases r <;> simp [write, ih]

private theorem lt_two_pow_of_size {v s : ℕ} (h : Nat.size v ≤ s) : v < 2 ^ s :=
  lt_of_lt_of_le (Nat.lt_size_self v) (Nat.pow_le_pow_right (by omega) h)

private theorem lt_two_pow_succ_of_size {v s : ℕ} (h : Nat.size v + 1 ≤ s) {u : ℕ}
    (hu : u ≤ 2 * v + 1) : u < 2 ^ s := by
  have h1 := Nat.lt_size_self v
  have h2 : 2 ^ (Nat.size v + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) h
  rw [pow_succ] at h2
  omega

section Pre

variable {S : Spec} {P : WithCalls} {w : List Bool} {W G : ℕ}
  {Rb' : List ℕ → σ → Prop} {a : PreIdx} {B : ℕ} {nRow : List Record → ℕ → ℕ} {nS : ℕ}
  (hv : D.Valid root Lb) (hrow : D.RowHyp root S P w W G Lb Rb' a.toDescentIdx B nRow)
  (hpr : D.PreRowHyp root S P w W G Lb Rb' a B nRow) (hB : 7 ≤ B)
  (hnth : P.prim a.nth = Nums.nthPrim) (hdrop : P.prim a.drop = Nums.dropPrim)
  (hcons : P.prim a.cons = Nums.consPrim) (hunpair : P.prim a.unpair = Nums.unpairPrim)
  (hRbw : ∀ {g x v}, Rb' g x → Rb' (write g a.node v) x)
  (hfit : ∀ {g z}, EdgeR Rb' a.node (D.pk root B) g z → D.Legal root Lb z → width g ≤ G)
  (hW : ∀ {z}, D.Legal root Lb z → 16 * (2 * D.szPre root B z.2 + 1) ≤ W)

private theorem none_case {z : σ × Node} {i s : ℕ} {g r : List ℕ} (hg : width g ≤ G)
    (hr : Small s r) (hWs : 16 * (2 * s + 1) ≤ W) (hnone : (D.tour root).pre z i = none) :
    P.Triple w W G nS (· = (g, r)) preNone (D.PrePost root Rb' a.node B g z i) :=
  tAssignEnd hWs hg hr (by omega) (by simp) fun _ => by simp [PrePost, hnone]

include hv hpr hdrop hcons hRbw hfit hW in
private theorem route_case {k : Node} {x : σ} {i : ℕ} {rs : List Record} {ℓ : ℕ} {r : ℕ ⊕ ℕ}
    {g rr : List ℕ} {rE : Expr}
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, k)) (hz : D.Legal root Lb (x, k))
    (hi : i < nc k) (hr : Small (D.szPre root B k) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre k) rr)
    (h5 : rr.getD 5 0 = ℓ) (hrE : rE.eval (cleared rr) = routeCode (some r))
    (h4 : Nums.drop 2 (rr.getD 4 0) = recEnc rs) (hrs : k.records = rs)
    (hpre : (D.tour root).pre (x, k) i = (D.routeBackAt root rs ℓ r x).map (x, .walk rs ℓ ·))
    (hneed : 16 * (2 * D.sPre k + 1) + 1 + nRow rs ℓ ≤ nS)
    (hob : ∀ o, D.routeBackAt root rs ℓ r x = some o → o ≤ D.bnd root k)
    (hℓb : ℓ ≤ D.pk root B k) (hrsb : recEnc rs ≤ D.pk root B k) :
    P.Triple w W G nS (· = (g, rr)) (preRoute a B rE)
      (D.PrePost root Rb' a.node B g (x, k) i) := by
  have hWs := hW hz
  simp only at hWs
  obtain ⟨hsc, hsU⟩ := szPre_bound (D := D) (root := root) (B := B) k
  have hg := hfit hR hz
  set U := D.pk root B k + D.bnd root k
  have hlt : ∀ {v}, v ≤ 2 * U + 7 → v < 2 ^ D.szPre root B k := fun h =>
    lt_of_lt_of_le (lt_len_U h) (Nat.pow_le_pow_right (by omega) (by omega))
  unfold preRoute preNone
  refine tRowCall hWs hsc hdrop (vals := [ℓ, routeCode (some r)])
    (by simp only [List.map_cons, List.map_nil, hrE]; simp [cleared, getD_write, h5])
    (hpr.routeBack hR hz hrs) hg hr hN hneed
    (by omega) (by omega) (by omega) (by omega) ?_
  rintro g' v ⟨rfl, rfl⟩
  cases hrb : D.routeBackAt root rs ℓ r x with
  | none =>
    refine ⟨rfl, hg, by simp, fun hr' => Triple.ite_of_lt (by simp)
      (tAssignEnd hWs hg hr' (by omega) (by simp) fun _ => ?_)⟩
    simp [PrePost, hpre, hrb]
  | some o =>
    have hpre' : (D.tour root).pre (x, k) i = some (x, .walk rs ℓ o) := by rw [hpre, hrb]; rfl
    have hz' := (sound hv).pre_legal hz hi hpre'
    have ho := hob o hrb
    refine ⟨rfl, hg, hlt (by simp; omega), fun hr' => Triple.ite_of_ge (by simp) ?_⟩
    refine tDrop hWs hdrop hg hr' (i := 7) (by omega) fun hr₇ => ?_
    refine tBuild hWs (by omega) hcons hg hr₇ (by simp [No9, getD_write])
      (by simp [No9]) (by simp [No9]) (by simp [No9])
      (build_bound (t := Nums.len U + 3) (b := Nums.len U) ?_ ?_ (by simp; omega))
      (pkv := D.pk root B (.walk rs ℓ o)) ?_ (hfit (store_next hRbw hR.1) hz') ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨lt_len_U (by simp), lt_len_U ?_, lt_len_U ?_⟩ <;>
        simp [getD_write, h5] <;> omega
    · simp only [Expr.eval, getD_write, Nat.reduceEqDiff, ↓reduceIte, h4]
      exact lt_of_le_of_lt (by omega) (Nums.lt_two_pow_len U)
    · rw [pk_eq (k := .walk rs ℓ o) (c := 2) (i := 0) (f := 0) (by simp) rfl rfl rfl]
      simp [getD_write, h5, h4, consAll, Node.nums, Nums.enc, recEnc]
    · simp [PrePost, hpre', store_next hRbw hR.1]

include hv hpr hdrop hcons hRbw hfit hW in
private theorem pop_case {k : Node} {x : σ} {i : ℕ} {rs : List Record} {ℓ m : ℕ}
    {g rr : List ℕ} {dc : ℕ}
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, k)) (hz : D.Legal root Lb (x, k))
    (hi : i < nc k) (hr : Small (D.szPre root B k) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre k) rr)
    (h5 : rr.getD 5 0 = ℓ) (h6 : rr.getD 6 0 = m)
    (h4 : Nums.drop dc (rr.getD 4 0) = recEnc rs) (hrs : k.records = rs)
    (hpre : (D.tour root).pre (x, k) i =
      if D.popOk root rs ℓ m then some (x, .pop rs ℓ m) else none)
    (hneed : 16 * (2 * D.sPre k + 1) + 1 + nRow rs ℓ ≤ nS)
    (hℓb : ℓ ≤ D.pk root B k + 1) (hmb : m ≤ 2 * D.pk root B k + 1)
    (hrsb : recEnc rs ≤ D.pk root B k) :
    P.Triple w W G nS (· = (g, rr)) (prePop a B dc) (D.PrePost root Rb' a.node B g (x, k) i) := by
  have hWs := hW hz
  simp only at hWs
  obtain ⟨hsc, hsU⟩ := szPre_bound (D := D) (root := root) (B := B) k
  have hg := hfit hR hz
  set U := D.pk root B k + D.bnd root k
  have hlt : ∀ {v}, v ≤ 2 * U + 7 → v < 2 ^ D.szPre root B k := fun h =>
    lt_of_lt_of_le (lt_len_U h) (Nat.pow_le_pow_right (by omega) (by omega))
  unfold prePop preNone
  refine tRowCall hWs hsc hdrop (vals := [ℓ, m]) (by simp [cleared, getD_write, h5, h6])
    (hpr.popOk hR hz hrs) hg hr hN hneed (by omega) (by omega) (by omega) (by omega) ?_
  rintro g' v ⟨rfl, rfl⟩
  refine ⟨rfl, hg, hlt (by cases D.popOk root rs ℓ m <;> simp), fun hr' => ?_⟩
  cases hok : D.popOk root rs ℓ m with
  | false =>
    simp only [hok, Bool.toNat_false] at hr' ⊢
    refine Triple.ite_of_lt (by simp) (tAssignEnd hWs hg hr' (by omega) (by simp) fun _ => ?_)
    simp [PrePost, hpre, hok]
  | true =>
    simp only [hok, Bool.toNat_true] at hr' ⊢
    have hpre' : (D.tour root).pre (x, k) i = some (x, .pop rs ℓ m) := by rw [hpre, hok]; rfl
    have hz' := (sound hv).pre_legal hz hi hpre'
    refine Triple.ite_of_ge (by simp) ?_
    refine tDrop hWs hdrop hg hr' (i := 7) (by omega) fun hr₇ => ?_
    refine tBuild hWs (by omega) hcons hg hr₇ (by simp [No9, getD_write])
      (by simp [No9]) (by simp [No9, popIdxE, bigE, getD_write]) (by simp [No9])
      (build_bound (t := Nums.len U + 3) (b := Nums.len U) ?_ ?_ (by simp; omega))
      (pkv := D.pk root B (.pop rs ℓ m)) ?_ (hfit (store_next hRbw hR.1) hz') ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨lt_len_U (by simp), lt_len_U ?_, lt_len_U ?_⟩ <;>
        simp [getD_write, h5, h6] <;> omega
    · simp only [Expr.eval, getD_write, Nat.reduceEqDiff, ↓reduceIte, h4]
      exact lt_of_le_of_lt (by omega) (Nums.lt_two_pow_len U)
    · rw [pk_eq (k := .pop rs ℓ m) (c := 6) (i := idx (.pop rs ℓ m)) (f := 0) (by simp) rfl rfl
        rfl, popIdxE_eval (rs := rs)]
      simp [getD_write, h5, h6, h4, consAll, Node.nums, Nums.enc, recEnc]
    · simp [PrePost, hpre', store_next hRbw hR.1]

include hv hrow hdrop hRbw hfit hW in
private theorem start_case {x : σ} {o : ℕ} {g rr : List ℕ}
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .walk [] 0 o))
    (hz : D.Legal root Lb (x, .walk [] 0 o)) (hr : Small (D.szPre root B (.walk [] 0 o)) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre (.walk [] 0 o)) rr) (h12 : rr.getD 12 0 = o)
    (hneed : 16 * (2 * D.sPre (.walk [] 0 o) + 1) + 1 + nRow [] 0 ≤ nS) :
    P.Triple w W G nS (· = (g, rr)) (preStart a B D.ports)
      (D.PrePost root Rb' a.node B g (x, .walk [] 0 o) 0) := by
  have hWs := hW hz
  simp only at hWs
  obtain ⟨hsc, hsU⟩ := szPre_bound (D := D) (root := root) (B := B) (.walk [] 0 o)
  have hg := hfit hR hz
  have hpre := pre_walk_nil (D := D) (root := root) (x := x) (o := o)
  unfold preStart preNone
  by_cases ho : o < D.ports
  · refine Triple.ite_of_lt (by simpa [h12] using ho) ?_
    refine tRowCall hWs hsc hdrop (vals := [o]) (by simp [cleared, getD_write, h12])
      (hrow.admits hR.1 hz.1) hg hr hN hneed (by omega) (by omega) (by omega) (by omega) ?_
    rintro g' v ⟨rfl, rfl⟩
    refine ⟨rfl, hg, lt_of_lt_of_le (by cases D.admits x o <;> simp)
      (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ D.szPre root B (.walk [] 0 o)), fun hr' => ?_⟩
    cases hadm : D.admits x o with
    | false =>
      simp only [hadm, Bool.toNat_false] at hr' ⊢
      refine Triple.ite_of_lt (by simp) (tAssignEnd hWs hg hr' (by omega) (by simp) fun _ => ?_)
      simp [PrePost, hpre, hadm]
    | true =>
      simp only [hadm, Bool.toNat_true] at hr' ⊢
      have hpre' : (D.tour root).pre (x, .walk [] 0 o) 0 = some (x, .start o) := by
        rw [hpre]; simp [hadm, ho]
      have hz' := (sound hv).pre_legal hz (by simp [tour, nc]) hpre'
      have hpk : (Expr.mul (.const (2 * B * B)) (.reg 12)).eval (write rr 13 1) =
          D.pk root B (.start o) := by
        simp [getD_write, h12, pk_start]
        ring
      have hg' := hfit (store_next hRbw hR.1) hz'
      refine Triple.ite_of_ge (by simp) ?_
      refine tStore hWs hg (by rw [hpk]; exact hg') hr'
        (tAssignEnd hWs (by rw [hpk]; exact hg') hr' (by omega) (by simp; omega) fun _ => ?_)
      rw [hpk]
      simp [PrePost, hpre', store_next hRbw hR.1]
  · refine Triple.ite_of_ge (by simpa [h12] using ho) ?_
    exact none_case hg hr hWs (by rw [hpre]; simp [ho])

include hv hpr hdrop hcons hRbw hfit hW in
private theorem back_case {k : Node} {x : σ} {i : ℕ} {rs : List Record} {rc : Record}
    {chE : Expr} {chv dc d : ℕ} {g rr : List ℕ}
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, k)) (hz : D.Legal root Lb (x, k))
    (hi : i < nc k) (hr : Small (D.szPre root B k) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre k) rr)
    (h5 : rr.getD 5 0 = rc.code) (h6 : rr.getD 6 0 = rc.term) (h7 : rr.getD 7 0 = rc.token)
    (h4 : Nums.drop dc (rr.getD 4 0) = recEnc rs) (hrs : k.records.drop d = rs)
    (hch : chE.eval (cleared rr) = chv)
    (hpre : (D.tour root).pre (x, k) i =
      (D.backAt root rs rc.code rc.term rc.token chv x).map (·, .chosen rs rc.code rc.term))
    (hneed : 16 * (2 * D.sPre k + 1) + 1 + nRow rs rc.code ≤ nS)
    (hcb : rc.code ≤ D.pk root B k) (htb : rc.term ≤ D.pk root B k)
    (hrsb : recEnc rs ≤ D.pk root B k) :
    P.Triple w W G nS (· = (g, rr)) (preBack a B dc d chE)
      (D.PrePost root Rb' a.node B g (x, k) i) := by
  have hWs := hW hz
  simp only at hWs
  obtain ⟨hsc, hsU⟩ := szPre_bound (D := D) (root := root) (B := B) k
  have hg := hfit hR hz
  set U := D.pk root B k + D.bnd root k
  have hlt : ∀ {v}, v ≤ 2 * U + 7 → v < 2 ^ D.szPre root B k := fun h =>
    lt_of_lt_of_le (lt_len_U h) (Nat.pow_le_pow_right (by omega) (by omega))
  unfold preBack preNone
  refine tRowCall hWs hsc hdrop (vals := [rc.code, rc.term, rc.token, chv, d])
    (by simp only [List.map_cons, List.map_nil, hch]; simp [cleared, getD_write, h5, h6, h7])
    (hpr.back hR hz hrs) hg hr hN hneed
    (by omega) (by omega) (by omega) (by omega) ?_
  intro g' v hm
  cases hb : D.backAt root rs rc.code rc.term rc.token chv x with
  | none =>
    simp only [hb, Option.map_none, Moved] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨rfl, hg, by simp, fun hr' => Triple.ite_of_lt (by simp)
      (tAssignEnd hWs hg hr' (by omega) (by simp) fun _ => ?_)⟩
    simp [PrePost, hpre, hb]
  | some px =>
    simp only [hb, Option.map_some, Moved] at hm
    obtain ⟨hb', hnode, rfl⟩ := hm
    have hpre' : (D.tour root).pre (x, k) i = some (px, .chosen rs rc.code rc.term) := by
      rw [hpre, hb]; rfl
    have hz' := (sound hv).pre_legal hz hi hpre'
    have hg' := hfit (z := (px, k)) ⟨hb', by rw [hnode]; exact hR.2⟩ ⟨hz'.1, hz.2⟩
    refine ⟨hnode, hg', hlt (by simp), fun hr' => Triple.ite_of_ge (by simp) ?_⟩
    refine tDrop hWs hdrop hg' hr' (i := 10) (by omega) fun hr₁₀ => ?_
    refine tBuild hWs (by omega) hcons hg' hr₁₀ (by simp [No9, getD_write])
      (by simp [No9]) (by simp [No9]) (by simp [No9])
      (build_bound (t := Nums.len U + 3) (b := Nums.len U) ?_ ?_ (by simp; omega))
      (pkv := D.pk root B (.chosen rs rc.code rc.term)) ?_ (hfit (store_next hRbw hb') hz') ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨lt_len_U (by simp), lt_len_U ?_, lt_len_U ?_⟩ <;>
        simp [getD_write, h5, h6] <;> omega
    · simp only [Expr.eval, getD_write, Nat.reduceEqDiff, ↓reduceIte, h4]
      exact lt_of_le_of_lt (by omega) (Nums.lt_two_pow_len U)
    · rw [pk_eq (k := .chosen rs rc.code rc.term) (c := 2) (i := 0) (f := 0) (by simp) rfl rfl
        rfl]
      simp [getD_write, h5, h6, h4, consAll, Node.nums, Nums.enc, recEnc]
    · simp [PrePost, hpre', store_next hRbw hb']

theorem tUnpair {s n : ℕ} {g r : List ℕ} {st : Stmt} {Q : List ℕ × List ℕ → Prop}
    (hW : 16 * (2 * s + 1) ≤ W) (hunpair : P.prim a.unpair = Nums.unpairPrim) {i b : ℕ}
    {e : Expr} (hg : width g ≤ G) (hr : Small s r) (hi : i < 16)
    (hv : e.eval r < 2 ^ s)
    (k : Small s (write r i (if b = 0 then (Nat.unpair (e.eval r)).1 else
        (Nat.unpair (e.eval r)).2)) →
      P.Triple w W G n (· = (g, write r i (if b = 0 then (Nat.unpair (e.eval r)).1 else
        (Nat.unpair (e.eval r)).2))) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.prim i a.unpair [e, .const b]) st) Q := by
  have he : (P.prim a.unpair).f ([e, .const b].map (·.eval r), w) =
      if b = 0 then (Nat.unpair (e.eval r)).1 else (Nat.unpair (e.eval r)).2 := by
    simp [hunpair, Nums.unpairPrim]
  refine tPrim hW hg hr hi (he ▸ lt_of_le_of_lt ?_ hv) (he ▸ k)
  split_ifs
  · exact Nat.unpair_left_le _
  · exact Nat.unpair_right_le _

include hv hpr hdrop hcons hunpair hRbw hfit hW in
private theorem unclose_case {k : Node} {x : σ} {i : ℕ} {rs : List Record} {ℓ n : ℕ}
    {g rr : List ℕ} (leaf : Bool) (hleaf : i = if leaf then 3 else 4)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, k)) (hz : D.Legal root Lb (x, k))
    (hi : i < nc k) (hr : Small (D.szPre root B k) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre k) rr)
    (h0 : rr.getD 0 0 = i) (h5 : rr.getD 5 0 = ℓ) (h6 : rr.getD 6 0 = n)
    (h4 : Nums.drop 2 (rr.getD 4 0) = recEnc rs) (hrs : k.records = rs)
    (hpre : (D.tour root).pre (x, k) i = (D.uncloseAt root rs ℓ n leaf x).map
      (·, if leaf then .arrived rs (Record.unpack ℓ n) else .done (Record.unpack ℓ n :: rs)))
    (hneed : 16 * (2 * D.sPre k + 1) + 1 + nRow rs ℓ ≤ nS)
    (hℓb : ℓ ≤ D.pk root B k) (hnb : n ≤ D.pk root B k) (hrsb : recEnc rs ≤ D.pk root B k) :
    P.Triple w W G nS (· = (g, rr)) (preUnclose a B) (D.PrePost root Rb' a.node B g (x, k) i) := by
  have hWs := hW hz
  simp only at hWs
  obtain ⟨hsc, hsU⟩ := szPre_bound (D := D) (root := root) (B := B) k
  have hg := hfit hR hz
  set U := D.pk root B k + D.bnd root k
  have hlt : ∀ {v}, v ≤ 2 * U + 7 → v < 2 ^ D.szPre root B k := fun h =>
    lt_of_lt_of_le (lt_len_U h) (Nat.pow_le_pow_right (by omega) (by omega))
  unfold preUnclose preNone
  refine tRowCall hWs hsc hdrop (vals := [ℓ, n, leaf.toNat])
    (by cases leaf <;> simp [cleared, getD_write, h0, h5, h6, hleaf]) (hpr.unclose hR hz hrs) hg
    hr hN hneed (by omega) (by omega) (by omega) (by omega) ?_
  intro g' v hm
  cases hb : D.uncloseAt root rs ℓ n leaf x with
  | none =>
    simp only [hb, Option.map_none, Moved] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨rfl, hg, by simp, fun hr' => Triple.ite_of_lt (by simp)
      (tAssignEnd hWs hg hr' (by omega) (by simp) fun _ => ?_)⟩
    simp [PrePost, hpre, hb]
  | some x' =>
    simp only [hb, Option.map_some, Moved] at hm
    obtain ⟨hb', hnode, rfl⟩ := hm
    set rc := Record.unpack ℓ n with hrc
    have hpre' : (D.tour root).pre (x, k) i =
        some (x', if leaf then .arrived rs rc else .done (rc :: rs)) := by
      rw [hpre, hb]; rfl
    have hz' := (sound hv).pre_legal hz hi hpre'
    have hg' := hfit (z := (x', k)) ⟨hb', by rw [hnode]; exact hR.2⟩ ⟨hz'.1, hz.2⟩
    have hte : rc.term ≤ n := (Nat.unpair_left_le _).trans (Nat.sub_le _ _)
    have hto : rc.token ≤ n := (Nat.unpair_right_le _).trans (Nat.sub_le _ _)
    refine ⟨hnode, hg', hlt (by simp), fun hr' => Triple.ite_of_ge (by simp) ?_⟩
    refine tDrop hWs hdrop hg' hr' (i := 7) (by omega) fun hr₇ => ?_
    refine tUnpair hWs hunpair hg' hr₇ (i := 8) (b := 0) (by omega)
      (hlt (by simp [getD_write, h6]; omega)) fun hr₈ => ?_
    refine tUnpair hWs hunpair hg' hr₈ (i := 10) (b := 1) (by omega)
      (hlt (by simp [getD_write, h6]; omega)) fun hr₁₀ => ?_
    set r₇ := write (write rr 13 (0 + 1)) 7 (Nums.drop 2 ((write rr 13 (0 + 1)).getD 4 0))
      with hr₇def
    have e8 : (Nat.unpair (Expr.eval r₇ ((Expr.reg 6).sub (.const 1)))).1 = rc.term := by
      simp [hr₇def, getD_write, h6, hrc, Record.unpack]
    have e10 : (Nat.unpair (Expr.eval (write r₇ 8 rc.term) ((Expr.reg 6).sub (.const 1)))).2 =
        rc.token := by
      simp [hr₇def, getD_write, h6, hrc, Record.unpack]
    simp only [↓reduceIte, one_ne_zero, e8] at hr₈ hr₁₀ ⊢
    rw [e10] at hr₁₀ ⊢
    have hvals : ∀ c, c ≤ 4 → ∀ v ∈ [Expr.const c, .reg 5, .reg 8, .reg 10],
        v.eval (write (write r₇ 8 rc.term) 10 rc.token) < 2 ^ (Nums.len U + 3) := by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨lt_len_U (by simp; omega), lt_len_U ?_, lt_len_U ?_, lt_len_U ?_⟩ <;>
        simp [hr₇def, getD_write, h5] <;> omega
    have hbase : (Expr.reg 7).eval (write (write r₇ 8 rc.term) 10 rc.token) <
        2 ^ Nums.len U := by
      simp only [hr₇def, Expr.eval, getD_write, Nat.reduceEqDiff, ↓reduceIte, h4]
      exact lt_of_le_of_lt (by omega) (Nums.lt_two_pow_len U)
    cases leaf with
    | true =>
      have hi3 : i = 3 := by simpa using hleaf
      refine Triple.ite_of_lt (by simp [hr₇def, getD_write, h0, hi3]) ?_
      refine tBuild hWs (by omega) hcons hg' hr₁₀ (by simp [No9, getD_write])
        (by simp [No9]) (by simp [No9]) (by simp [No9])
        (build_bound (t := Nums.len U + 3) (b := Nums.len U) (hvals 3 (by omega)) hbase
          (by simp; omega))
        (pkv := D.pk root B (.arrived rs rc)) ?_ (hfit (store_next hRbw hb') hz') ?_
      · rw [pk_eq (k := .arrived rs rc) (c := 2) (i := 3) (f := 0) (by simp) rfl rfl rfl]
        simp [hr₇def, getD_write, h5, h4, consAll, Node.nums, Nums.enc, recEnc, hrc,
          Record.unpack]
      · simp [PrePost, hpre', store_next hRbw hb']
    | false =>
      have hi4 : i = 4 := by simpa using hleaf
      refine Triple.ite_of_ge (by simp [hr₇def, getD_write, h0, hi4]) ?_
      refine tBuild hWs (by omega) hcons hg' hr₁₀ (by simp [No9, getD_write])
        (by simp [No9]) (by simp [No9]) (by simp [No9])
        (build_bound (t := Nums.len U + 3) (b := Nums.len U) (hvals 4 (by omega)) hbase
          (by simp; omega))
        (pkv := D.pk root B (.done (rc :: rs))) ?_ (hfit (store_next hRbw hb') hz') ?_
      · rw [pk_eq (k := .done (rc :: rs)) (c := 2) (i := 4) (f := 0) (by simp) rfl rfl rfl]
        simp [hr₇def, getD_write, h5, h4, consAll, Node.nums, Nums.enc, recEnc, recNums, hrc,
          Record.unpack]
      · simp [PrePost, hpre', store_next hRbw hb']

theorem routeBackAt_le {rs : List Record} {ℓ o : ℕ} {r : ℕ ⊕ ℕ} {x : σ}
    (h : D.routeBackAt root rs ℓ r x = some o) :
    ∃ c, D.row root rs = some c ∧ o < D.ordinals c ℓ := by
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, h⟩ := Option.filter_eq_some_iff.mp h
  simp only [decide_eq_true_eq] at h
  exact ⟨c, hc, h.2⟩

/-- The local registers of the predecessor procedure after it read a node other than a start. -/
private theorem pre_nodeRegs {B : ℕ} (hB : 7 ≤ B) {k : Node} (hk : ∀ j, k ≠ .start j) {i pkv : ℕ}
    (hp : pkv = D.pk root B k) (hi : i ≤ 4) :
    NodeRegs B pkv (D.sPre k) (write (write (write (write [i] 1 (D.pk root B k)) 2
      (Nums.enc k.nums)) 3 (Nums.nth 0 (Nums.enc k.nums))) 4 (Nums.drop 1 (Nums.enc k.nums))) := by
  subst hp
  obtain ⟨-, hdiv⟩ := pk_mod_div (D := D) (root := root) hB hk
  have h8 : 2 ^ 8 ≤ 2 ^ D.sPre k := Nat.pow_le_pow_right (by omega) (by simp [sPre])
  have htag : Nums.nth 0 (Nums.enc k.nums) < 2 ^ D.sPre k := by
    have : Nums.nth 0 (Nums.enc k.nums) ≤ 5 := by
      cases k <;> simp [Node.nums, Nums.enc]
    omega
  refine ⟨by simp [getD_write], by simp [getD_write, hdiv], by simp [getD_write],
    by simp [write], fun j h1 h2 h4 => ?_⟩
  simp only [getD_write, h1, h2, h4, ite_false]
  split_ifs
  · exact htag
  · cases j with
    | zero => simp; omega
    | succ j => simp

include hv hrow hpr hB hnth hdrop hcons hunpair hRbw hfit hW in
/-- **The predecessor procedure** makes the predecessor step of the descent tour: from a legal
state stored in the global registers and the number of a candidate, it ends as
`PositionDescent.PrePost` says. -/
theorem pre_triple {g : List ℕ} {z : σ × Node} {i : ℕ}
    (hR : EdgeR Rb' a.node (D.pk root B) g z) (hz : D.Legal root Lb z) (hi : i < nc z.2)
    (hn : 16 * (2 * D.sPre z.2 + 1) + 1 + preNeed nRow z.2 i ≤ nS) :
    P.Triple w W G nS (· = (g, [i])) (preBody a B D.ports)
      (D.PrePost root Rb' a.node B g z i) := by
  obtain ⟨x, k⟩ := z
  have hWs := hW hz
  simp only at hWs hn hi
  obtain ⟨hsc, hsU⟩ := szPre_bound (D := D) (root := root) (B := B) k
  have hg := hfit hR hz
  have hszd : 9 * Nums.len (D.pk root B k) + 16 * Nums.len (D.bnd root k) + 4 * Nums.len B + 64 +
      2 * k.preBits + k.callBits = D.szPre root B k := rfl
  have hpk : D.pk root B k < 2 ^ D.szPre root B k :=
    lt_of_lt_of_le (Nums.lt_two_pow_len _) (Nat.pow_le_pow_right (by omega) (by omega))
  have hnc : nc k ≤ 5 := by cases k <;> simp [nc]
  have hi2 : i < 2 ^ D.szPre root B k :=
    lt_of_lt_of_le (by omega : i < 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega))
  have hs8 : 8 ≤ D.sPre k := by simp [sPre]
  have hsP : D.sPre k = 2 * k.preBits + Nums.len D.tokens + 8 := rfl
  unfold preBody
  refine tLoad hWs hg (s := D.szPre root B k) ⟨by simp, by simpa using hi2⟩ (i := 1) (by omega)
    (by rw [hR.2]; exact hpk) fun hr => ?_
  rw [hR.2] at hr ⊢
  by_cases hs : ∃ j, k = .start j
  · obtain ⟨j, rfl⟩ := hs
    simp [nc] at hi
  push Not at hs
  obtain ⟨hmod, hdiv⟩ := pk_mod_div (D := D) (root := root) hB hs
  have hE := enc_le_pk (D := D) (root := root) hB hs
  have hmem : ∀ v ∈ k.nums, v ≤ D.pk root B k := fun v hv => (le_enc_of_mem hv).trans hE
  have hdl : ∀ j, Nums.enc (k.nums.drop j) ≤ D.pk root B k := fun j => (enc_drop_le j _).trans hE
  refine Triple.ite_of_ge (by simp only [Expr.eval, getD_write]; simp [hmod]) ?_
  refine tAssign hWs hg hr (i := 2) (by omega)
    (by simp only [Expr.eval, getD_write]; simp only [↓reduceIte, hdiv]; omega) fun hr₂ => ?_
  have e2 : (Expr.div (.reg 1) (.const (2 * B * B * B))).eval (write [i] 1 (D.pk root B k)) =
      Nums.enc k.nums := by simp only [Expr.eval, getD_write]; simp [hdiv]
  rw [e2] at hr₂ ⊢
  refine tNth hWs hnth hg hr₂ (i := 3) (by omega) fun hr₃ => ?_
  refine tDrop hWs hdrop hg hr₃ (i := 4) (by omega) fun hr₄ => ?_
  simp only [getD_write, Nat.reduceEqDiff, ↓reduceIte] at hr₄ ⊢
  set E := Nums.enc k.nums with hEdef
  set R := write (write (write (write [i] 1 (D.pk root B k)) 2 E) 3 (Nums.nth 0 E)) 4
    (Nums.drop 1 E) with hRdef
  have hN : NodeRegs B (g.getD a.node 0) (D.sPre k) R :=
    pre_nodeRegs (D := D) (root := root) hB hs hR.2 (by omega)
  have r0 : R.getD 0 0 = i := by simp [hRdef, getD_write]
  have r3 : R.getD 3 0 = Nums.nth 0 E := by simp [hRdef, getD_write]
  have r4 : R.getD 4 0 = Nums.drop 1 E := by simp [hRdef]
  have hneedS : ∀ {m}, preNeed nRow k i = m → 16 * (2 * D.sPre k + 1) + 1 + m ≤ nS :=
    fun h => h ▸ hn
  have hsz : ∀ {v}, Nat.size v ≤ k.preBits → v < 2 ^ D.sPre k := fun h =>
    lt_two_pow_of_size (by omega)
  have hsz1 : ∀ {v u}, Nat.size v ≤ k.preBits → u ≤ 2 * v + 1 → u < 2 ^ D.sPre k :=
    fun h hu => lt_two_pow_succ_of_size (by omega) hu
  have hLk := hz.2
  cases k with
  | start j => exact absurd rfl (hs j)
  | walk rs ℓ o =>
    have hi0 : i = 0 := by simp [nc] at hi; omega
    subst hi0
    refine Triple.ite_of_lt (by simp [r3, hEdef, Node.nums, Nums.enc])
      (Triple.ite_of_ge (by simp [r3, hEdef, Node.nums, Nums.enc]) ?_)
    have h4 : R.getD 4 0 = Nums.cons ℓ (Nums.cons o (recEnc rs)) := by
      simp [r4, hEdef, Node.nums, Nums.enc, recEnc]
    have hown := Node.walk_own_le_preBits rs ℓ o
    simp only [Node.own] at hown
    unfold preWalk
    refine tNth hWs hnth hg hr₄ (i := 5) (by omega) fun hr₅ => ?_
    refine tNth hWs hnth hg hr₅ (i := 12) (by omega) fun hr₁₂ => ?_
    simp only [getD_write, h4, Nat.reduceEqDiff, ↓reduceIte, Nums.nth_zero_cons,
      Nums.nth_succ_cons] at hr₁₂ ⊢
    have hN₁₂ : NodeRegs B (g.getD a.node 0) (D.sPre (.walk rs ℓ o)) (write (write R 5 ℓ) 12 o) :=
      (hN.write (by omega) (by omega) (by omega) (hsz (by omega))).write (by omega) (by omega)
        (by omega) (hsz (by omega))
    have hrsb : recEnc rs ≤ D.pk root B (.walk rs ℓ o) := by
      simpa [Node.nums, recEnc] using hdl 3
    cases ℓ with
    | zero =>
      refine Triple.ite_of_lt (by simp [getD_write]) ?_
      refine tDrop hWs hdrop hg hr₁₂ (i := 14) (by omega) fun hr₁₄ => ?_
      simp only [getD_write, h4, Nat.reduceEqDiff, ↓reduceIte, Nums.drop_succ_cons,
        Nums.drop_zero] at hr₁₄ ⊢
      cases rs with
      | nil =>
        refine Triple.ite_of_lt (by simp [recEnc, recNums, Nums.enc]) ?_
        exact start_case hv hrow hdrop hRbw hfit hW hR hz hr₁₄
          (hN₁₂.write (by omega) (by omega) (by omega) (by simp [recEnc, recNums, Nums.enc]))
          (by simp [getD_write]) (hneedS rfl)
      | cons rc rs =>
        refine Triple.ite_of_ge (by
          simp only [Expr.eval, getD_write, ↓reduceIte, recEnc, recNums, Nums.enc]
          exact Nums.cons_pos_lt _ _) ?_
        refine tAssign hWs hg hr₁₄ (i := 14) (by omega) (by simp) fun hr₀ => ?_
        simp only [Expr.eval, write_write_same] at hr₀ ⊢
        have h4' : (write (write (write R 5 0) 12 o) 14 0).getD 4 0 =
            Nums.cons 0 (Nums.cons o (Nums.cons rc.code (Nums.cons rc.term
              (Nums.cons rc.token (recEnc rs))))) := by
          simp [getD_write, h4, recEnc, recNums, Nums.enc]
        refine tNth hWs hnth hg hr₀ (i := 5) (by omega) fun hr₅' => ?_
        refine tNth hWs hnth hg hr₅' (i := 6) (by omega) fun hr₆ => ?_
        refine tNth hWs hnth hg hr₆ (i := 7) (by omega) fun hr₇ => ?_
        simp only [getD_write, h4', Nat.reduceEqDiff, ↓reduceIte, Nums.nth_zero_cons,
          Nums.nth_succ_cons] at hr₇ ⊢
        have hbits : rc.bits ≤ (Node.walk (rc :: rs) 0 o).preBits := by
          simp [Node.preBits]
        have hNb := ((((hN₁₂.write (j := 14) (v := 0) (by omega) (by omega) (by omega)
          (by simp)).write (j := 5) (by omega) (by omega) (by omega)
            (hsz (v := rc.code) (by simp only [Record.bits] at hbits; omega))).write (j := 6)
              (by omega) (by omega) (by omega)
                (hsz (v := rc.term) (by simp only [Record.bits] at hbits; omega))).write
                  (j := 7) (by omega) (by omega) (by omega)
                    (hsz (v := rc.token) (by simp only [Record.bits] at hbits; omega)))
        refine back_case hv hpr hdrop hcons hRbw hfit hW (chv := o + 2) (dc := 5) (d := 1) hR hz
          (by simp [nc]) hr₇ hNb (by simp [getD_write]) (by simp [getD_write])
          (by simp) (by simp [getD_write, h4']) (by simp [Node.records])
          (by simp [cleared, getD_write]) (pre_walk_cons hLk) (hneedS rfl) ?_ ?_ ?_
        · exact hmem _ (by simp [Node.nums, recNums])
        · exact hmem _ (by simp [Node.nums, recNums])
        · simpa [Node.nums, recEnc, recNums] using hdl 6
    | succ ℓ =>
      refine Triple.ite_of_ge (by simp [getD_write]) ?_
      have hℓb := hmem (ℓ + 1) (by simp [Node.nums])
      refine tAssign hWs hg hr₁₂ (i := 5) (by omega)
        (lt_of_le_len (U := D.pk root B (.walk rs (ℓ + 1) o)) (by simp [getD_write]; omega)
          (by omega)) fun hr₅' => ?_
      have hp : (Node.walk rs (ℓ + 1) o).preBits = Nat.size (ℓ + 1) + Nat.size o := by
        cases rs <;> rfl
      have hN₅ := hN₁₂.write (j := 5) (v := ℓ) (by omega) (by omega) (by omega)
        (hsz (by have := Nat.size_le_size (Nat.le_add_right ℓ 1); omega))
      refine route_case hv hpr hdrop hcons hRbw hfit hW (r := .inl o) hR hz (by simp [nc]) hr₅'
        (by simpa [getD_write] using hN₅) (by simp [getD_write])
        (by simp [cleared, getD_write, routeCode]) (by simp [getD_write, h4])
        (by simp [Node.records]) (pre_walk_succ hLk) (hneedS (by cases rs <;> rfl)) ?_
        (by omega) hrsb
      intro o' ho'
      obtain ⟨c, hc, hlt⟩ := routeBackAt_le ho'
      obtain ⟨-, c', hc', -, -⟩ := hLk
      rw [hc] at hc'
      cases hc'
      simp only [bnd, bndAt, hc, Option.elim, rowBnd, add_tsub_cancel_right]
      omega
  | chosen rs ℓ e =>
    have hi0 : i = 0 := by simp [nc] at hi; omega
    subst hi0
    refine Triple.ite_of_ge (by simp [r3, hEdef, Node.nums, Nums.enc])
      (Triple.ite_of_lt (by simp [r3, hEdef, Node.nums, Nums.enc]) ?_)
    have h4 : R.getD 4 0 = Nums.cons ℓ (Nums.cons e (recEnc rs)) := by
      simp [r4, hEdef, Node.nums, Nums.enc, recEnc]
    unfold preChosen
    refine tNth hWs hnth hg hr₄ (i := 5) (by omega) fun hr₅ => ?_
    refine tNth hWs hnth hg hr₅ (i := 6) (by omega) fun hr₆ => ?_
    simp only [getD_write, h4, Nat.reduceEqDiff, ↓reduceIte, Nums.nth_zero_cons,
      Nums.nth_succ_cons] at hr₆ ⊢
    have hN₆ := (hN.write (j := 5) (v := ℓ) (by omega) (by omega) (by omega)
      (hsz (by simp [Node.preBits, Node.own]))).write (j := 6) (v := e) (by omega) (by omega)
        (by omega) (hsz (by simp [Node.preBits, Node.own]))
    refine route_case hv hpr hdrop hcons hRbw hfit hW (r := .inr e) hR hz (by simp [nc]) hr₆
      hN₆ (by simp [getD_write]) (by simp [cleared, getD_write, routeCode])
      (by simp [getD_write, h4]) (by simp [Node.records]) (pre_chosen hLk) (hneedS rfl) ?_
      (hmem _ (by simp [Node.nums])) (by simpa [Node.nums, recEnc] using hdl 3)
    intro o' ho'
    obtain ⟨c, hc, hlt⟩ := routeBackAt_le ho'
    simp only [bnd, bndAt, hc, Option.elim, rowBnd]
    omega
  | arrived rs rc =>
    have hi0 : i = 0 := by simp [nc] at hi; omega
    subst hi0
    refine Triple.ite_of_ge (by simp [r3, hEdef, Node.nums, Nums.enc])
      (Triple.ite_of_ge (by simp [r3, hEdef, Node.nums, Nums.enc])
        (Triple.ite_of_lt (by simp [r3, hEdef, Node.nums, Nums.enc]) ?_))
    have h4 : R.getD 4 0 =
        Nums.cons rc.code (Nums.cons rc.term (Nums.cons rc.token (recEnc rs))) := by
      simp [r4, hEdef, Node.nums, Nums.enc, recEnc]
    have hbits : rc.bits ≤ (Node.arrived rs rc).preBits := by simp [Node.preBits, Node.own]
    simp only [Record.bits] at hbits
    unfold readRecord
    refine tNth hWs hnth hg hr₄ (i := 5) (by omega) fun hr₅ => ?_
    refine tNth hWs hnth hg hr₅ (i := 6) (by omega) fun hr₆ => ?_
    refine tNth hWs hnth hg hr₆ (i := 7) (by omega) fun hr₇ => ?_
    simp only [getD_write, h4, Nat.reduceEqDiff, ↓reduceIte, Nums.nth_zero_cons,
      Nums.nth_succ_cons] at hr₇ ⊢
    have hNb := ((hN.write (j := 5) (v := rc.code) (by omega) (by omega) (by omega)
      (hsz (by omega))).write (j := 6) (v := rc.term) (by omega) (by omega) (by omega)
        (hsz (by omega))).write (j := 7) (v := rc.token) (by omega) (by omega) (by omega)
          (hsz (by omega))
    exact back_case hv hpr hdrop hcons hRbw hfit hW (chv := 1) (dc := 3) (d := 0) hR hz
      (by simp [nc]) hr₇ hNb (by simp [getD_write]) (by simp [getD_write])
      (by simp) (by simp [getD_write, h4]) (by simp [Node.records])
      (by simp) (pre_arrived hLk) (hneedS rfl) (hmem _ (by simp [Node.nums]))
      (hmem _ (by simp [Node.nums])) (by simpa [Node.nums, recEnc] using hdl 4)
  | done rs =>
    have hi0 : i = 0 := by simp [nc] at hi; omega
    subst hi0
    refine Triple.ite_of_ge (by simp [r3, hEdef, Node.nums, Nums.enc])
      (Triple.ite_of_ge (by simp [r3, hEdef, Node.nums, Nums.enc])
        (Triple.ite_of_ge (by simp [r3, hEdef, Node.nums, Nums.enc])
          (Triple.ite_of_lt (by simp [r3, hEdef, Node.nums, Nums.enc]) ?_)))
    have h4 : R.getD 4 0 = recEnc rs := by simp [r4, hEdef, Node.nums, Nums.enc, recEnc]
    have h1s : (1 : ℕ) < 2 ^ D.sPre (.done rs) := Nat.one_lt_two_pow (by omega)
    refine tAssign hWs hg hr₄ (i := 5) (by omega) (by simp) fun hr₅ => ?_
    refine tAssign hWs hg hr₅ (i := 6) (by omega)
      (by simp only [Expr.eval]; exact Nat.one_lt_two_pow (by omega)) fun hr₆ => ?_
    simp only [Expr.eval] at hr₆ ⊢
    have hN₆ := (hN.write (j := 5) (v := 0) (by omega) (by omega) (by omega)
      (by simp)).write (j := 6) (v := 1) (by omega) (by omega) (by omega) h1s
    exact pop_case hv hpr hdrop hcons hRbw hfit hW (dc := 0) hR hz
      (by simp [nc]) hr₆ hN₆ (by simp [getD_write]) (by simp)
      (by simp [getD_write, h4]) (by simp [Node.records]) (pre_done hLk) (hneedS rfl)
      (by omega) (by omega) (by simpa [Node.nums, recEnc] using hdl 1)
  | pop rs ℓ n =>
    refine Triple.ite_of_ge (by simp [r3, hEdef, Node.nums, Nums.enc])
      (Triple.ite_of_ge (by simp [r3, hEdef, Node.nums, Nums.enc])
        (Triple.ite_of_ge (by simp [r3, hEdef, Node.nums, Nums.enc])
          (Triple.ite_of_ge (by simp [r3, hEdef, Node.nums, Nums.enc])
            (Triple.ite_of_lt (by simp [r3, hEdef, Node.nums, Nums.enc]) ?_))))
    have h4 : R.getD 4 0 = Nums.cons ℓ (Nums.cons n (recEnc rs)) := by
      simp [r4, hEdef, Node.nums, Nums.enc, recEnc]
    have hℓb := hmem ℓ (by simp [Node.nums])
    have hnb := hmem n (by simp [Node.nums])
    have hrsb : recEnc rs ≤ D.pk root B (.pop rs ℓ n) := by
      simpa [Node.nums, recEnc] using hdl 3
    have hi5 : i < 5 := by simpa [nc] using hi
    have hown : Nat.size ℓ + Nat.size n = (Node.pop rs ℓ n).preBits := rfl
    unfold prePopNode
    refine tNth hWs hnth hg hr₄ (i := 5) (by omega) fun hr₅ => ?_
    refine tNth hWs hnth hg hr₅ (i := 6) (by omega) fun hr₆ => ?_
    simp only [getD_write, h4, Nat.reduceEqDiff, ↓reduceIte, Nums.nth_zero_cons,
      Nums.nth_succ_cons] at hr₆ ⊢
    have hN₆ := (hN.write (j := 5) (v := ℓ) (by omega) (by omega) (by omega)
      (hsz (by omega))).write (j := 6) (v := n) (by omega) (by omega) (by omega) (hsz (by omega))
    have hlt : ∀ {v}, v ≤ 2 * D.pk root B (.pop rs ℓ n) + 7 →
        v < 2 ^ D.szPre root B (.pop rs ℓ n) := fun h =>
      lt_of_lt_of_le (lt_len_U h) (Nat.pow_le_pow_right (by omega) (by
        have := len_mono (show D.pk root B (.pop rs ℓ n) ≤ D.pk root B (.pop rs ℓ n) +
          D.bnd root (.pop rs ℓ n) by omega)
        omega))
    have h4d : Nums.drop 2 (R.getD 4 0) = recEnc rs := by simp [h4]
    by_cases hlo : i < 2
    · refine Triple.ite_of_lt (by simp [getD_write, r0, hlo]) ?_
      refine tAssign hWs hg hr₆ (i := 6) (by omega) (hlt (by simp [getD_write, r0]; omega))
        fun hr₆' => ?_
      have hN' := hN₆.write (j := 6) (v := 2 * n + i) (by omega) (by omega) (by omega)
        (hsz1 (v := n) (by omega) (by omega))
      exact pop_case hv hpr hdrop hcons hRbw hfit hW (dc := 2) hR
        hz (by simpa [nc] using hi) hr₆' (by simpa [getD_write, r0] using hN')
        (by simp [getD_write]) (by simp [getD_write, r0]) (by simp [getD_write, h4d])
        (by simp [Node.records]) (pre_pop_digit hLk hlo)
        (hneedS (by simp [preNeed]; omega)) (by omega) (by omega) hrsb
    refine Triple.ite_of_ge (by simp [getD_write, r0]; omega) ?_
    by_cases hi2 : i = 2
    · subst hi2
      refine Triple.ite_of_lt (by simp [getD_write, r0]) ?_
      have hpre := pre_pop_up (y := x) hLk
      by_cases hn2 : n < 2
      · refine Triple.ite_of_lt (by simp [hn2]) ?_
        refine tAssign hWs hg hr₆ (i := 5) (by omega) (hlt (by simp [getD_write]; omega))
          fun hr₅' => ?_
        refine tAssign hWs hg hr₅' (i := 6) (by omega) (hlt (by simp)) fun hr₆' => ?_
        have hN' := (hN₆.write (j := 5) (v := ℓ + 1) (by omega) (by omega) (by omega)
          (hsz1 (v := ℓ) (by omega) (by omega))).write (j := 6) (v := 1) (by omega) (by omega)
            (by omega) (Nat.one_lt_two_pow (by omega))
        exact pop_case hv hpr hdrop hcons hRbw hfit hW (dc := 2) (ℓ := ℓ + 1) (m := 1)
          hR hz (by simp [nc]) hr₆' (by simpa [getD_write] using hN')
          (by simp [getD_write]) (by simp [getD_write]) (by simp [getD_write, h4d])
          (by simp [Node.records]) (by rw [hpre]; simp [hn2])
          (hneedS (by simp [preNeed])) (by omega) (by omega) hrsb
      · refine Triple.ite_of_ge (by simp; omega) ?_
        exact none_case hg hr₆ hWs (by rw [hpre]; simp [hn2])
    · refine Triple.ite_of_ge (by simp [getD_write, r0]; omega) ?_
      have hleaf : i = if decide (i = 3) then 3 else 4 := by
        by_cases h3 : i = 3 <;> simp [h3]; omega
      have hpre := pre_pop_unclose (y := x) hLk (decide (i = 3))
      rw [← hleaf] at hpre
      exact unclose_case hv hpr hdrop hcons hunpair hRbw hfit hW (decide (i = 3)) hleaf
        hR hz (by simpa [nc] using hi) hr₆ hN₆ (by simp [getD_write, r0])
        (by simp [getD_write]) (by simp) (by simp [getD_write, h4d])
        (by simp [Node.records]) hpre (hneedS (by simp [preNeed, hi2])) hℓb hnb hrsb

end Pre

/-! ### The need of the predecessor step -/

section Need

variable {budget : ρ → ℕ} {slack : ρ → ℕ → ℕ} {α : ℕ}

/-- The row and the group code of the row procedure that the predecessor procedure calls at a legal
node, with the digits of the numbers that it passes, by the slack of that group. -/
theorem pre_data (hBud : D.Budgeted budget slack α) (hs0 : ∀ c, slack c 0 ≤ 1)
    (hs1 : ∀ c ℓ, slack c ℓ ≤ slack c (ℓ + 1)) (hs2 : ∀ c ℓ, slack c (ℓ + 1) ≤ 2 * slack c ℓ)
    {nRow : List Record → ℕ → ℕ} {k : Node} {i : ℕ} (hk : D.NodeLegal root k) (hi : i < nc k) :
    ∃ rs c ℓ, D.row root rs = some c ∧ preNeed nRow k i = nRow rs ℓ ∧
      k.preBits ≤ 2 * (α * slack c ℓ) + α ∧ budget c ≤ budget root := by
  have hb : ∀ {rs c}, D.row root rs = some c → budget c ≤ budget root := fun hc => by
    have := length_add_budget_le (D := D) (root := root) hBud hc
    omega
  cases k with
  | start j => simp [nc] at hi
  | walk rs ℓ o =>
    obtain ⟨hs, c, hc, hℓ, ho⟩ := hk
    have h3 := hBud.walk_le hℓ ho
    cases ℓ with
    | zero =>
      cases rs with
      | nil =>
        exact ⟨[], c, 0, hc, rfl, by simp only [Node.preBits, Node.own] at h3 ⊢; omega, hb hc⟩
      | cons r rs =>
        obtain ⟨l, hl, q, hq⟩ := row_cons_eq_some.mp hc
        obtain ⟨c₀, hc₀, -⟩ := lineAt_eq_some.mp hl
        have h2 := hBud.record_le (hs.2 c₀ hc₀)
        have h5 : α * slack c 0 ≤ α := by simpa using Nat.mul_le_mul_left α (hs0 c)
        refine ⟨rs, c₀, r.code, hc₀, rfl, ?_, hb hc₀⟩
        simp only [Node.preBits, Nat.size_zero, zero_add] at h3 ⊢
        omega
    | succ ℓ =>
      have h4 : α * slack c (ℓ + 1) ≤ 2 * (α * slack c ℓ) := by
        have := Nat.mul_le_mul_left α (hs2 c ℓ)
        linarith
      refine ⟨rs, c, ℓ, hc, by cases rs <;> rfl, ?_, hb hc⟩
      have : (Node.walk rs (ℓ + 1) o).preBits = Nat.size (ℓ + 1) + Nat.size o := by
        cases rs <;> rfl
      omega
  | chosen rs ℓ e =>
    obtain ⟨-, c, hc, hℓ, he⟩ := hk
    have := hBud.term_le hℓ he
    exact ⟨rs, c, ℓ, hc, rfl, by simp only [Node.preBits, Node.own]; omega, hb hc⟩
  | arrived rs r =>
    obtain ⟨-, c, hc, hr⟩ := hk
    have := hBud.record_le hr
    exact ⟨rs, c, r.code, hc, rfl, by simp only [Node.preBits, Node.own]; omega, hb hc⟩
  | done rs =>
    obtain ⟨-, hrow⟩ := hk
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hrow
    exact ⟨rs, c, 0, hc, rfl, by simp [Node.preBits], hb hc⟩
  | pop rs ℓ n =>
    obtain ⟨-, c, hc, hℓ, -, hn⟩ := hk
    have h3 := hBud.pop_le hℓ hn
    have hp : (Node.pop rs ℓ n).preBits = Nat.size ℓ + Nat.size n := rfl
    by_cases h2 : i = 2
    · have h4 : α * slack c ℓ ≤ α * slack c (ℓ + 1) := Nat.mul_le_mul_left α (hs1 c ℓ)
      exact ⟨rs, c, ℓ + 1, hc, by simp [preNeed, h2], by omega, hb hc⟩
    · exact ⟨rs, c, ℓ, hc, by simp [preNeed, h2], by omega, hb hc⟩

/-- **The need of the predecessor procedure**: as for the step (`PositionDescent.step_need_le`), if
the row procedure at a row `c` and group code `ℓ` needs at most `A` times the budget of `c` plus
`cR`, less `β ≥ 128 α` times the slack of `ℓ`, then the predecessor procedure at every legal node
needs at most `A` times the budget of the root plus a constant. The slacks must start at `1`,
grow, and at most double from one group code to the next, so that the numbers of a neighbouring
group or of the record of a parent row are paid as well. -/
theorem pre_need_le (hBud : D.Budgeted budget slack α) (hs0 : ∀ c, slack c 0 ≤ 1)
    (hs1 : ∀ c ℓ, slack c ℓ ≤ slack c (ℓ + 1)) (hs2 : ∀ c ℓ, slack c (ℓ + 1) ≤ 2 * slack c ℓ)
    {nRow : List Record → ℕ → ℕ} {β A cR : ℕ} (hnRow : ∀ {rs c ℓ}, D.row root rs = some c →
      nRow rs ℓ + β * slack c ℓ ≤ A * budget c + cR)
    (hβ : 128 * α ≤ β) {k : Node} {i : ℕ} (hk : D.NodeLegal root k) (hi : i < nc k) :
    16 * (2 * D.sPre k + 1) + 1 + preNeed nRow k i ≤
      A * budget root + cR + 64 * α + 32 * Nums.len D.tokens + 273 := by
  obtain ⟨rs, c, ℓ, hc, hst, hbits, hMc⟩ := pre_data hBud hs0 hs1 hs2 (nRow := nRow) hk hi
  have hrow := hnRow (ℓ := ℓ) hc
  have hS : 128 * α * slack c ℓ ≤ β * slack c ℓ := Nat.mul_le_mul_right _ hβ
  have hA : A * budget c ≤ A * budget root := Nat.mul_le_mul_left A hMc
  have e : 128 * α * slack c ℓ = 128 * (α * slack c ℓ) := by ring
  simp only [sPre]
  rw [hst]
  omega

end Need

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
