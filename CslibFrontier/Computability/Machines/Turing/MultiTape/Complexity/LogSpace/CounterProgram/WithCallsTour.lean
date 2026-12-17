/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.PredecessorTour
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsModules
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Predecessor tours as counter programs with calls

The search of a predecessor tour (`Turing.CounterProgram.WithCalls.Tour`) as a procedure of a
counter program with calls (`Turing.CounterProgram.WithCalls`): the state lives in the global
registers, and every step and every test of a candidate is a call of one *edge* procedure, which
acts on the global registers. The search keeps in its local registers only a direction, a phase,
two counters up to `K + 1` and one candidate, so a call of the edge procedure charges a width that
depends only on `K` and the number of candidates, not on the state.

The tour is a module (`Turing.CounterProgram.WithCalls.Tour.move_holdsAt`): its procedure
`moveBody E K` meets its specification in every program that has it at its number, assuming only
the specification of the edge procedure at `E` (`Turing.CounterProgram.WithCalls.Tour.EdgeHyp`).
It makes the capped move `Turing.CounterProgram.WithCalls.Tour.capMove`, a partial bijection of
shared parts, so tours nest: the move of one tour is a step of the next.

## Main definitions

* `Turing.CounterProgram.WithCalls.Tour.walk`: the search, as a statement.
* `Turing.CounterProgram.WithCalls.Tour.moveBody`: both directions of the capped move.
* `Turing.CounterProgram.WithCalls.Tour.EdgeHyp`: the hypotheses on the edge procedure.
* `Turing.CounterProgram.WithCalls.Tour.moveSpec`: the specification of the move procedure.

## Main results

* `Turing.CounterProgram.WithCalls.Tour.walk_triple`: the statement runs the search.
* `Turing.CounterProgram.WithCalls.Tour.move_up`, `Turing.CounterProgram.WithCalls.Tour.move_down`:
  the procedure makes the capped move, or fails and restores the state.
* `Turing.CounterProgram.WithCalls.Tour.move_holdsAt`: the capped move as a module.
-/

@[expose] public section

namespace Turing.CounterProgram.WithCalls

/-! ### Statements with an exact start -/

attribute [-simp] List.getD_eq_getElem?_getD

private theorem length_write (r : List ℕ) (i v : ℕ) :
    (CounterProgram.write r i v).length = max r.length (i + 1) := by
  induction i generalizing r with
  | zero => cases r <;> simp [CounterProgram.write]
  | succ i ih => cases r <;> simp [CounterProgram.write, ih]

private theorem forall_mem_write {p : ℕ → Prop} {r : List ℕ} {i v : ℕ} (hr : ∀ u ∈ r, p u)
    (h0 : p 0) (hv : p v) : ∀ u ∈ CounterProgram.write r i v, p u := by
  induction i generalizing r with
  | zero => cases r <;> simp_all [CounterProgram.write]
  | succ i ih =>
    cases r with
    | nil => simpa [CounterProgram.write] using ⟨h0, ih (r := []) (by simp)⟩
    | cons a r =>
      simpa [CounterProgram.write] using
        ⟨hr a List.mem_cons_self, ih fun u hu => hr u (by simp [hu])⟩

/-- At most `16` local registers, each below `2 ^ s`. -/
def Small (s : ℕ) (r : List ℕ) : Prop := r.length ≤ 16 ∧ ∀ v ∈ r, v < 2 ^ s

theorem Small.write {s : ℕ} {r : List ℕ} {i v : ℕ} (h : Small s r) (hi : i < 16) (hv : v < 2 ^ s) :
    Small s (CounterProgram.write r i v) :=
  ⟨by rw [length_write]; exact max_le h.1 hi, forall_mem_write h.2 (Nat.two_pow_pos s) hv⟩

theorem Small.width_le {s : ℕ} {r : List ℕ} (h : Small s r) : width r ≤ 16 * (2 * s + 1) :=
  width_le_of_le (N := 2 ^ s - 1) (fun v hv => by have := h.2 v hv; omega)
    ((Nat.mul_le_mul_right _ h.1).trans (Nat.mul_le_mul_left _ (by
      have := MultiTapeTM.length_encNat_le_of_lt_two_pow (a := 2 ^ s - 1) (p := s)
        (by have := Nat.two_pow_pos s; omega)
      omega)))

section Exact

variable {P : WithCalls} {w : List Bool} {W G n s : ℕ} {g r : List ℕ} {Q : List ℕ × List ℕ → Prop}
  {st : Stmt}

theorem fits_of_small (hW : 16 * (2 * s + 1) ≤ W) (hg : width g ≤ G) (hr : Small s r) :
    Fits W G (g, r) :=
  ⟨hg, hr.width_le.trans hW⟩

theorem tAssign (hW : 16 * (2 * s + 1) ≤ W) {i : ℕ} {e : Expr} (hg : width g ≤ G) (hr : Small s r)
    (hi : i < 16) (hv : e.eval r < 2 ^ s)
    (k : Small s (CounterProgram.write r i (e.eval r)) →
      P.Triple w W G n (· = (g, CounterProgram.write r i (e.eval r))) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.assign i e) st) Q :=
  Triple.seq (Triple.assign fun _ _ h => by
    cases h
    exact ⟨fits_of_small hW hg hr, fits_of_small hW hg (hr.write hi hv), rfl⟩) (k (hr.write hi hv))

theorem tAssignEnd (hW : 16 * (2 * s + 1) ≤ W) {i : ℕ} {e : Expr} (hg : width g ≤ G)
    (hr : Small s r) (hi : i < 16) (hv : e.eval r < 2 ^ s)
    (k : Small s (CounterProgram.write r i (e.eval r)) →
      Q (g, CounterProgram.write r i (e.eval r))) :
    P.Triple w W G n (· = (g, r)) (.assign i e) Q :=
  Triple.assign fun _ _ h => by
    cases h
    exact ⟨fits_of_small hW hg hr, fits_of_small hW hg (hr.write hi hv), k (hr.write hi hv)⟩

variable {S : Spec}

theorem tCallEnd (hW : 16 * (2 * s + 1) ≤ W) {i p : ℕ} {args : List Expr}
    (hS : S.HoldsAt P w W G p g (args.map (·.eval r)))
    (hpre : S.pre p g (args.map (·.eval r))) (hg : width g ≤ G) (hr : Small s r)
    (hn : 16 * (2 * s + 1) + 1 + S.need p g (args.map (·.eval r)) ≤ n) (hi : i < 16)
    (k : ∀ g' v, S.post p g (args.map (·.eval r)) g' v → width g' ≤ G ∧ v < 2 ^ s ∧
      (Small s (CounterProgram.write r i v) → Q (g', CounterProgram.write r i v))) :
    P.Triple w W G n (· = (g, r)) (.call i p args) Q :=
  Spec.call_of_holdsAt fun _ _ h => by
    cases h
    refine ⟨fits_of_small hW hg hr, hS, hpre, by have := hr.width_le; omega, fun g' v hp => ?_⟩
    obtain ⟨hg', hv, hq⟩ := k g' v hp
    exact ⟨fits_of_small hW hg' (hr.write hi hv), hq (hr.write hi hv)⟩

theorem tCall (hW : 16 * (2 * s + 1) ≤ W) {i p : ℕ} {args : List Expr}
    (hS : S.HoldsAt P w W G p g (args.map (·.eval r)))
    (hpre : S.pre p g (args.map (·.eval r))) (hg : width g ≤ G) (hr : Small s r)
    (hn : 16 * (2 * s + 1) + 1 + S.need p g (args.map (·.eval r)) ≤ n) (hi : i < 16)
    (k : ∀ g' v, S.post p g (args.map (·.eval r)) g' v → width g' ≤ G ∧ v < 2 ^ s ∧
      (Small s (CounterProgram.write r i v) →
        P.Triple w W G n (· = (g', CounterProgram.write r i v)) st Q)) :
    P.Triple w W G n (· = (g, r)) (.seq (.call i p args) st) Q :=
  Triple.seq (post := Q) (mid := fun x => ∃ g' v, S.post p g (args.map (·.eval r)) g' v ∧
      Small s x.2 ∧ x = (g', CounterProgram.write r i v))
    (tCallEnd hW hS hpre hg hr hn hi fun g' v hp =>
      ⟨(k g' v hp).1, (k g' v hp).2.1, fun hs => ⟨g', v, hp, hs, rfl⟩⟩)
    fun x ⟨g', v, hp, hs, h⟩ => by subst h; exact (k g' v hp).2.2 hs _ rfl

end Exact

namespace Tour

variable {σ κ : Type}

/-! ### The search as a statement -/

/-- What the edge procedure does, by its kind `k` and argument `i`, from the global registers `g`
to `g'` with value `v`. `R g z`: the global registers hold the state `z`; `Rb g x`: they hold the
shared part `x` and no node. Kinds: `0` a step, `1` the predecessor `i`, `2` the code of the node
(`0` for a start, else one more than the number of candidates), `3` the index, `4` finality,
`5` the port of a start, `6` and `7` add the start `start i` or the node `sink`, `8` removes the
node. -/
def EdgeOK (t : Tour σ κ) (R : List ℕ → σ × κ → Prop) (Rb : List ℕ → σ → Prop)
    (start : ℕ → κ) (sink : κ) (port : κ → ℕ) (k i : ℕ) (g g' : List ℕ) (v : ℕ) : Prop :=
  match k with
  | 0 => ∀ z, R g z → (t.step z).elim (g' = g ∧ v = 0) fun y => R g' y ∧ v = 1
  | 1 => ∀ z, R g z → (t.pre z i).elim (g' = g ∧ v = 0) fun y => R g' y ∧ v = 1
  | 2 => ∀ z, R g z → g' = g ∧ v = if t.mark z.2 then 0 else t.nc z.2 + 1
  | 3 => ∀ z, R g z → g' = g ∧ v = t.idx z.2
  | 4 => ∀ z, R g z → g' = g ∧ v = (t.final z.2).toNat
  | 5 => ∀ z, R g z → g' = g ∧ v = port z.2
  | 6 => ∀ x, Rb g x → R g' (x, start i) ∧ v = 0
  | 7 => ∀ x, Rb g x → R g' (x, sink) ∧ v = 0
  | _ => ∀ z, R g z → Rb g' z.1 ∧ v = 0

/-- The hypotheses on the edge procedure `E` in the context `R`, `Rb`: at every state it meets
the specification `S`, its postcondition is `Turing.CounterProgram.WithCalls.Tour.EdgeOK`, and it
needs at most `nE`. Only the specification of `E` at its number is assumed, so the tour is proved
in every program that has a procedure meeting it there. -/
structure EdgeHyp (S : Spec) (P : WithCalls) (w : List Bool) (W G : ℕ) (t : Tour σ κ)
    (L : σ × κ → Prop) (Lb : σ → Prop) (R : List ℕ → σ × κ → Prop) (Rb : List ℕ → σ → Prop)
    (start : ℕ → κ) (sink : κ) (port : κ → ℕ) (K E nE : ℕ) : Prop where
  holds {g : List ℕ} (args : List ℕ) : (∃ z, R g z) ∨ (∃ x, Rb g x) → S.HoldsAt P w W G E g args
  pre {g : List ℕ} {z : σ × κ} {k i : ℕ} : R g z → L z → k ≤ 5 ∨ k = 8 → (k = 1 → i < t.nc z.2) →
    i ≤ t.nc z.2 → S.pre E g [k, i]
  pre_base {g : List ℕ} {x : σ} {k i : ℕ} : Rb g x → Lb x → (k = 6 ∧ i < K ∨ k = 7 ∧ i = 0) →
    S.pre E g [k, i]
  need {g : List ℕ} (args : List ℕ) : (∃ z, R g z) ∨ (∃ x, Rb g x) → S.need E g args ≤ nE
  post {g : List ℕ} {k i : ℕ} {g' : List ℕ} {v : ℕ} : S.post E g [k, i] g' v →
    EdgeOK t R Rb start sink port k i g g' v
  fits {g : List ℕ} {z : σ × κ} : R g z → L z → width g ≤ G
  fits_base {g : List ℕ} {x : σ} : Rb g x → Lb x → width g ≤ G

/-- The code of a control point. -/
def Ctl.code : Ctl → ℕ
  | .enter => 0
  | .ask _ => 1
  | .exit => 2

/-- After a candidate: the next candidate in direction `b` (register `5`), with the candidate in
register `9` and one more than the number of candidates in register `10`. -/
def walkAdvance : Stmt :=
  .ite (.reg 5) (.const 1)
    (.ite (.const 0) (.reg 9) (.seq (.assign 9 (.sub (.reg 9) (.const 1))) (.assign 6 (.const 1)))
      (.assign 6 (.const 2)))
    (.ite (.add (.reg 9) (.const 2)) (.reg 10)
      (.seq (.assign 9 (.add (.reg 9) (.const 1))) (.assign 6 (.const 1))) (.assign 6 (.const 2)))

/-- At a start: count it, and stop if the cap (register `7`, `0` for none) is reached. -/
def walkMark : Stmt :=
  .ite (.reg 7) (.const 1) (.assign 6 (.const 2))
    (.seq (.assign 8 (.add (.reg 8) (.const 1)))
      (.ite (.reg 8) (.reg 7) (.assign 6 (.const 2))
        (.seq (.assign 12 (.const 1)) (.assign 11 (.const 0)))))

/-- At another node: the first candidate, if any. -/
def walkOpen : Stmt :=
  .ite (.const 1) (.reg 10)
    (.seq (.assign 6 (.const 1))
      (.ite (.reg 5) (.const 1) (.assign 9 (.sub (.reg 10) (.const 2))) (.assign 9 (.const 0))))
    (.assign 6 (.const 2))

/-- One step of the search, with the control point in register `6`: `0` entered, `1` asking
the candidate in register `9`, `2` left. -/
def walkIter (E : ℕ) : Stmt :=
  .ite (.reg 6) (.const 1)
    (.seq (.call 10 E [.const 2, .const 0]) (.ite (.reg 10) (.const 1) walkMark walkOpen))
    (.ite (.reg 6) (.const 2)
      (.seq (.call 10 E [.const 1, .reg 9])
        (.ite (.reg 10) (.const 1) (.seq (.call 10 E [.const 2, .const 0]) walkAdvance)
          (.assign 6 (.const 0))))
      (.seq (.call 9 E [.const 3, .const 0])
        (.seq (.call 10 E [.const 0, .const 0])
          (.ite (.reg 10) (.const 1) (.assign 11 (.const 0))
            (.seq (.call 10 E [.const 2, .const 0]) walkAdvance)))))

/-- The search in direction `b` from control point `c` (entered or left), stopping at the
`cap`-th start (never for `0`). Its value, in register `2`, is twice the number of starts met,
plus one if it stopped. It uses registers `5` to `12`. -/
def walk (E : ℕ) (b : Bool) (c : Ctl) (cap : Expr) : Stmt :=
  .seq (.assign 7 cap) <| .seq (.assign 5 (.const b.toNat)) <| .seq (.assign 6 (.const c.code)) <|
    .seq (.assign 8 (.const 0)) <| .seq (.assign 12 (.const 0)) <| .seq (.assign 11 (.const 1)) <|
    .seq (.loop (.const 0) (.reg 11) (walkIter E)) <|
      .assign 2 (.add (.mul (.reg 8) (.const 2)) (.reg 12))

/-- The registers `0`, `1`, `3` and `4` of `r₀` and `r` agree. -/
def Frame (r₀ r : List ℕ) : Prop :=
  r.getD 0 0 = r₀.getD 0 0 ∧ r.getD 1 0 = r₀.getD 1 0 ∧ r.getD 3 0 = r₀.getD 3 0 ∧
    r.getD 4 0 = r₀.getD 4 0

/-- The registers of the search at control point `c`, with `cnt` starts counted, and the
registers `0`, `1`, `3` and `4` of `r₀`. -/
def WalkRegs (b : Bool) (c : Ctl) (cap cnt : ℕ) (r₀ r : List ℕ) : Prop :=
  r.getD 5 0 = b.toNat ∧ r.getD 6 0 = c.code ∧ (∀ i, c = .ask i → r.getD 9 0 = i) ∧
    r.getD 7 0 = cap ∧ r.getD 8 0 = cnt ∧ r.getD 11 0 = 1 ∧ r.getD 12 0 = 0 ∧ Frame r₀ r

section Walk

variable {S : Spec} {P : WithCalls} {w : List Bool} {W G n s : ℕ} {t : Tour σ κ} {L : σ × κ → Prop}
  {Lb : σ → Prop} {R : List ℕ → σ × κ → Prop} {Rb : List ℕ → σ → Prop} {start : ℕ → κ}
  {sink : κ} {port : κ → ℕ} {K Nc h E nE : ℕ}

theorem walkAdvance_triple (hW : 16 * (2 * s + 1) ≤ W) {g r : List ℕ} {b : Bool} {nn i : ℕ}
    (hg : width g ≤ G) (hr : Small s r) (h5 : r.getD 5 0 = b.toNat) (h9 : r.getD 9 0 = i)
    (h10 : r.getD 10 0 = nn + 1) (hi : i < nn) (hs : nn + 2 ≤ 2 ^ s) :
    P.Triple w W G n (· = (g, r)) walkAdvance fun x => x.1 = g ∧ Small s x.2 ∧
      x.2.getD 6 0 = (adv b nn i).code ∧ (∀ j, adv b nn i = .ask j → x.2.getD 9 0 = j) ∧
      ∀ j, j ≠ 6 → j ≠ 9 → x.2.getD j 0 = r.getD j 0 := by
  cases b
  · refine Triple.ite_of_lt (by simp [h5]) ?_
    by_cases h0 : 0 < i
    · refine Triple.ite_of_lt (by simpa [h9]) (tAssign hW hg hr (by omega) (by simp [h9]; omega)
        fun hr' => tAssignEnd hW hg hr' (by omega) (by simp only [Expr.eval_const]; omega)
          fun hr'' => ?_)
      refine ⟨rfl, hr'', ?_, ?_, ?_⟩ <;> simp_all [adv, getD_write, Ctl.code]
    · refine Triple.ite_of_ge (by simp [h9]; omega) (tAssignEnd hW hg hr (by omega)
        (by simp only [Expr.eval_const]; omega)
        fun hr' => ⟨rfl, hr', ?_⟩)
      simp_all [adv, getD_write, Ctl.code]
  · refine Triple.ite_of_ge (by simp [h5]) ?_
    by_cases h1 : i + 1 < nn
    · refine Triple.ite_of_lt (by simp [h9, h10]; omega) (tAssign hW hg hr (by omega)
        (by simp [h9]; omega) fun hr' => tAssignEnd hW hg hr' (by omega)
          (by simp only [Expr.eval_const]; omega) fun hr'' => ?_)
      refine ⟨rfl, hr'', ?_, ?_, ?_⟩ <;> simp_all [adv, getD_write, Ctl.code]
    · refine Triple.ite_of_ge (by simp [h9, h10]; omega) (tAssignEnd hW hg hr (by omega)
        (by simp only [Expr.eval_const]; omega) fun hr' => ⟨rfl, hr', ?_⟩)
      simp_all [adv, getD_write, Ctl.code, show ¬i + 1 < nn by omega]

variable (hT : t.Hyp L Lb start sink port K Nc h)
  (hE : EdgeHyp S P w W G t L Lb R Rb start sink port K E nE)
  (hW : 16 * (2 * s + 1) ≤ W) (hs : 2 * K + Nc + 6 ≤ 2 ^ s)
  (hn : 16 * (2 * s + 1) + 1 + nE ≤ n)
include hE hW hn

/-- A call of the edge procedure at a legal state. -/
theorem callE {g r : List ℕ} {z : σ × κ} {k i j : ℕ} {a b : Expr} {st : Stmt}
    {Q : List ℕ × List ℕ → Prop} (hR : R g z) (hz : L z) (hr : Small s r) (hk : k ≤ 5 ∨ k = 8)
    (hk1 : k = 1 → i < t.nc z.2) (hi0 : i ≤ t.nc z.2) (ha : a.eval r = k) (hb : b.eval r = i) (hj
        : j < 16)
    (cont : ∀ g' v, EdgeOK t R Rb start sink port k i g g' v → width g' ≤ G ∧ v < 2 ^ s ∧
      (Small s (CounterProgram.write r j v) →
        P.Triple w W G n (· = (g', CounterProgram.write r j v)) st Q)) :
    P.Triple w W G n (· = (g, r)) (.seq (.call j E [a, b]) st) Q := by
  have hargs : [a, b].map (·.eval r) = [k, i] := by simp [ha, hb]
  refine tCall hW (by rw [hargs]; exact hE.holds _ (.inl ⟨z, hR⟩))
    (by rw [hargs]; exact hE.pre hR hz hk hk1 hi0) (hE.fits hR hz) hr ?_ hj fun g' v hp => ?_
  · have := hE.need ([a, b].map (·.eval r)) (.inl ⟨z, hR⟩); omega
  · rw [hargs] at hp; exact cont g' v (hE.post hp)

include hT hs

/-- One step of the search runs as one iteration of its loop, or stops at a start. -/
theorem iter_triple {b : Bool} {c c' : (σ × κ) × Ctl} {e : Option (σ × κ)} {cap cnt : ℕ}
    {g r r₀ : List ℕ} (hstep : t.Step b c e c') (hc : t.LegalCtl L c) (hR : R g c.1)
    (hr : WalkRegs b c.2 cap cnt r₀ r) (hsm : Small s r) (hcap : cap ≤ K + 1)
    (hcnt : cap = 0 ∨ cnt < cap) :
    P.Triple w W G n (· = (g, r)) (walkIter E) fun x => Small s x.2 ∧
      ((x.2.getD 11 0 = 0 ∧ x.2.getD 12 0 = 1 ∧ x.2.getD 8 0 = cap ∧
          x.2.getD 5 0 = b.toNat ∧ Frame r₀ x.2 ∧
          ∃ z, e = some z ∧ cap ≠ 0 ∧ cnt + 1 = cap ∧ R x.1 z) ∨
        (R x.1 c'.1 ∧ (cap = 0 ∨ cnt + e.toList.length < cap) ∧
          WalkRegs b c'.2 cap (if cap = 0 then cnt else cnt + e.toList.length) r₀ x.2)) := by
  obtain ⟨h5, h6, h9, h7, h8, h11, h12, hfr⟩ := hr
  obtain ⟨hz, hci⟩ := hc
  have hg := hE.fits hR hz
  cases hstep with
  | @mark z hm =>
    dsimp only at hz hci hR h6 h9
    refine Triple.ite_of_lt (by simp [h6, Ctl.code]) (callE (k := 2) (i := 0) hE hW hn hR hz hsm
        (by omega)
        (by simp) (Nat.zero_le _)
      (by simp) (by simp) (by omega) fun g' v hok => ?_)
    obtain ⟨rfl, rfl⟩ := hok z hR
    simp only [hm, ↓reduceIte]
    refine ⟨hg, by omega, fun hr' => Triple.ite_of_lt (by simp [getD_write]) ?_⟩
    rcases Nat.eq_zero_or_pos cap with rfl | hcp
    · refine Triple.ite_of_lt (by simp [getD_write, h7]) (tAssignEnd hW hg hr' (by omega)
        (by simp only [Expr.eval_const]; omega)
        fun hr'' => ⟨hr'', .inr ⟨hR, by simp_all, ?_⟩⟩)
      simp_all [WalkRegs, Frame, getD_write, Ctl.code]
    · have hlt : cnt < cap := by omega
      refine Triple.ite_of_ge (by simp [getD_write, h7]; omega) (tAssign hW hg hr' (by omega)
        (by simp [getD_write, h8]; omega) fun hr'' => ?_)
      by_cases hc1 : cnt + 1 < cap
      · refine Triple.ite_of_lt (by simp [getD_write, h7, h8]; omega) (tAssignEnd hW hg hr''
          (by omega)
          (by simp only [Expr.eval_const]; omega) fun hr3 => ⟨hr3, .inr ⟨hR, by simp_all, ?_⟩⟩)
        simp_all [WalkRegs, Frame, getD_write, Ctl.code, Nat.pos_iff_ne_zero.1 hcp]
      · refine Triple.ite_of_ge (by simp [getD_write, h7, h8]; omega) (tAssign hW hg hr'' (by omega)
          (by simp only [Expr.eval_const]; omega) fun hr3 => tAssignEnd hW hg hr3 (by omega)
            (by simp only [Expr.eval_const]; omega) fun hr4 => ⟨hr4, .inl ?_⟩)
        refine ⟨by simp [getD_write], by simp [getD_write], by simp [getD_write, h8]; omega,
          by simp [getD_write, h5], by simp_all [Frame, getD_write], z, rfl, by omega, by omega, hR⟩
  | @expand z hm =>
    dsimp only at hz hci hR h6 h9
    refine Triple.ite_of_lt (by simp [h6, Ctl.code]) (callE (k := 2) (i := 0) hE hW hn hR hz hsm
        (by omega)
        (by simp) (Nat.zero_le _)
      (by simp) (by simp) (by omega) fun g' v hok => ?_)
    obtain ⟨rfl, rfl⟩ := hok z hR
    have hnc := hT.nc_le hz
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hg, by omega, fun hr' => Triple.ite_of_ge (by simp [getD_write]) ?_⟩
    by_cases h0 : 0 < t.nc z.2
    · refine Triple.ite_of_lt (by simp [getD_write]; omega) (tAssign hW hg hr' (by omega)
        (by simp only [Expr.eval_const]; omega)
        fun hr'' => ?_)
      cases b
      · refine Triple.ite_of_lt (by simp [getD_write, h5]) (tAssignEnd hW hg hr'' (by omega)
          (by simp [getD_write]; omega) fun hr3 => ⟨hr3, .inr ⟨hR, by simp_all, ?_⟩⟩)
        simp_all [WalkRegs, Frame, getD_write, Ctl.code, first, Nat.pos_iff_ne_zero.1 h0]
      · refine Triple.ite_of_ge (by simp [getD_write, h5]) (tAssignEnd hW hg hr'' (by omega)
          (by simp only [Expr.eval_const]; omega) fun hr3 => ⟨hr3, .inr ⟨hR, by simp_all, ?_⟩⟩)
        simp_all [WalkRegs, Frame, getD_write, Ctl.code, first, Nat.pos_iff_ne_zero.1 h0]
    · refine Triple.ite_of_ge (by simp [getD_write]; omega) (tAssignEnd hW hg hr' (by omega)
        (by simp only [Expr.eval_const]; omega) fun hr'' => ⟨hr'', .inr ⟨hR, by simp_all, ?_⟩⟩)
      simp_all [WalkRegs, Frame, getD_write, Ctl.code, first, show t.nc z.2 = 0 by omega]
  | @down z x i hp =>
    dsimp only at hz hci hR h6 h9
    have hi := hci i rfl
    refine Triple.ite_of_ge (by simp [h6, Ctl.code]) (Triple.ite_of_lt (by simp [h6, Ctl.code])
      (callE (k := 1) hE hW hn hR hz hsm (by omega) (fun _ => hi) hi.le (by simp)
          (by simp [h9 i rfl])
        (by omega) fun g' v hok => ?_))
    have hok := hok z hR
    rw [hp] at hok
    obtain ⟨hR', rfl⟩ := hok
    have hx := hT.sound.pre_legal hz hi hp
    refine ⟨hE.fits hR' hx, by omega, fun hr' => Triple.ite_of_ge (by simp [getD_write])
      (tAssignEnd hW (hE.fits hR' hx) hr' (by omega) (by simp only [Expr.eval_const]; omega)
        fun hr'' => ⟨hr'', .inr ⟨hR', by simp_all, ?_⟩⟩)⟩
    simp_all [WalkRegs, Frame, getD_write, Ctl.code]
  | @skip z i hp =>
    dsimp only at hz hci hR h6 h9
    have hi := hci i rfl
    refine Triple.ite_of_ge (by simp [h6, Ctl.code]) (Triple.ite_of_lt (by simp [h6, Ctl.code])
      (callE (k := 1) hE hW hn hR hz hsm (by omega) (fun _ => hi) hi.le (by simp)
          (by simp [h9 i rfl])
        (by omega) fun g' v hok => ?_))
    have hok := hok z hR
    rw [hp] at hok
    obtain ⟨rfl, rfl⟩ := hok
    refine ⟨hg, by omega, fun hr' => Triple.ite_of_lt (by simp [getD_write]) (callE (k := 2)
        (i := 0) hE hW
        hn hR hz hr'
      (by omega) (by simp) (Nat.zero_le _) (by simp) (by simp) (by omega) fun g' v hok => ?_)⟩
    obtain ⟨rfl, rfl⟩ := hok z hR
    have hm : t.mark z.2 = false := by
      by_contra hc'; rw [hT.sound.mark_nc (by simpa using hc')] at hi; omega
    have hnc := hT.nc_le hz
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hg, by omega, fun hr'' => ?_⟩
    refine (walkAdvance_triple (n := n) (b := b) hW hg hr'' (by simp [getD_write, h5])
      (by simp [getD_write, h9 i rfl]) (by simp [getD_write]) hi (by omega)).conseq
      (fun _ h => h) fun x ⟨hx1, hxs, hx6, hx9, hxf⟩ => ⟨hxs, .inr ⟨hx1 ▸ hR, by simp_all, ?_⟩⟩
    simp_all [WalkRegs, Frame, getD_write]
  | @up z y hy =>
    dsimp only at hz hci hR h6 h9
    have hyl := hT.sound.step_legal hz hy
    obtain ⟨hi, hp⟩ := hT.sound.pre_eq hz hy
    have hidx := hT.idx_le hz
    refine Triple.ite_of_ge (by simp [h6, Ctl.code]) (Triple.ite_of_ge (by simp [h6, Ctl.code])
      (callE (k := 3) (i := 0) hE hW hn hR hz hsm (by omega) (by simp) (Nat.zero_le _) (by simp)
          (by simp)
        (by omega) fun g' v hok => ?_))
    obtain ⟨rfl, rfl⟩ := hok z hR
    refine ⟨hg, by omega, fun hr' => callE (k := 0) (i := 0) hE hW hn hR hz hr' (by omega)
        (by simp) (Nat.zero_le _) (by simp)
      (by simp) (by omega) fun g' v hok => ?_⟩
    have hok := hok z hR
    rw [hy] at hok
    obtain ⟨hR', rfl⟩ := hok
    have hg' := hE.fits hR' hyl
    refine ⟨hg', by omega, fun hr'' => Triple.ite_of_ge (by simp [getD_write]) (callE (k := 2)
        (i := 0) hE
        hW hn hR' hyl hr''
      (by omega) (by simp) (Nat.zero_le _) (by simp) (by simp) (by omega) fun g'' v hok => ?_)⟩
    obtain ⟨rfl, rfl⟩ := hok y hR'
    have hm : t.mark y.2 = false := by
      by_contra hc'; rw [hT.sound.mark_nc (by simpa using hc')] at hi; omega
    have hnc := hT.nc_le hyl
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hg', by omega, fun hr3 => ?_⟩
    refine (walkAdvance_triple (n := n) (b := b) hW hg' hr3 (by simp [getD_write, h5])
      (by simp [getD_write]) (by simp [getD_write]) hi (by omega)).conseq
      (fun _ h => h) fun x ⟨hx1, hxs, hx6, hx9, hxf⟩ => ⟨hxs, .inr ⟨hx1 ▸ hR', by simp_all, ?_⟩⟩
    simp_all [WalkRegs, Frame, getD_write]

/-- At the last state the loop of the search ends. -/
theorem iter_last {b : Bool} {y : σ × κ} {cap cnt : ℕ} {g r r₀ : List ℕ}
    (hy : t.step y = none) (hyl : L y) (hR : R g y) (hr : WalkRegs b .exit cap cnt r₀ r)
    (hsm : Small s r) :
    P.Triple w W G n (· = (g, r)) (walkIter E) fun x => Small s x.2 ∧ x.1 = g ∧
      x.2.getD 11 0 = 0 ∧ x.2.getD 12 0 = 0 ∧ x.2.getD 8 0 = cnt ∧ x.2.getD 5 0 = b.toNat ∧
      Frame r₀ x.2 := by
  obtain ⟨h5, h6, h9, h7, h8, h11, h12, hfr⟩ := hr
  have hg := hE.fits hR hyl
  have hidx := hT.idx_le hyl
  refine Triple.ite_of_ge (by simp [h6, Ctl.code]) (Triple.ite_of_ge (by simp [h6, Ctl.code])
    (callE (k := 3) (i := 0) hE hW hn hR hyl hsm (by omega) (by simp) (Nat.zero_le _) (by simp)
        (by simp)
      (by omega) fun g' v hok => ?_))
  obtain ⟨rfl, rfl⟩ := hok y hR
  refine ⟨hg, by omega, fun hr' => callE (k := 0) (i := 0) hE hW hn hR hyl hr' (by omega)
    (by simp) (Nat.zero_le _) (by simp) (by simp) (by omega) fun g' v hok => ?_⟩
  have hok := hok y hR
  rw [hy] at hok
  obtain ⟨rfl, rfl⟩ := hok
  refine ⟨hg, by omega, fun hr'' => Triple.ite_of_lt (by simp [getD_write])
    (tAssignEnd hW hg hr'' (by omega) (by simp only [Expr.eval_const]; omega)
      fun hr3 => ⟨hr3, rfl, ?_⟩)⟩
  simp_all [Frame, getD_write]

/-- The end of a search with cap `cap`, from `cnt` starts counted, over the starts `l` met before
the last state `y`: the last state, or the start at which the cap is reached. -/
def WalkOut (R : List ℕ → σ × κ → Prop) (y : σ × κ) (l : List (σ × κ)) (cap cnt : ℕ)
    (x : List ℕ × List ℕ) : Prop :=
  ((cap = 0 ∨ cnt + l.length < cap) ∧ R x.1 y ∧ x.2.getD 12 0 = 0 ∧
      x.2.getD 8 0 = if cap = 0 then cnt else cnt + l.length) ∨
    (cap ≠ 0 ∧ ∃ u z v, l = u ++ z :: v ∧ cnt + u.length + 1 = cap ∧ R x.1 z ∧
      x.2.getD 12 0 = 1 ∧ x.2.getD 8 0 = cap)

/-- The loop of the search follows a run of the search to a last state. -/
theorem loop_triple {b : Bool} {c : (σ × κ) × Ctl} {l : List (σ × κ)} {y : σ × κ}
    (hrun : t.Run b c l (y, .exit)) (hy : t.step y = none) {cap cnt : ℕ} {g r r₀ : List ℕ}
    (hc : t.LegalCtl L c) (hR : R g c.1) (hr : WalkRegs b c.2 cap cnt r₀ r) (hsm : Small s r)
    (hcap : cap ≤ K + 1) (hcnt : cap = 0 ∨ cnt < cap) :
    P.Triple w W G n (· = (g, r)) (.loop (.const 0) (.reg 11) (walkIter E)) fun x =>
      Small s x.2 ∧ x.2.getD 5 0 = b.toNat ∧ Frame r₀ x.2 ∧ WalkOut R y l cap cnt x := by
  generalize hcy : (y, Ctl.exit) = cy at hrun
  induction hrun generalizing cnt g r with
  | refl c =>
    subst hcy
    rintro x rfl
    have h11 := hr.2.2.2.2.2.1
    obtain ⟨x₁, hr₁, hs₁, rfl, h₁₁, h₁₂, h₁₈, h₁₅, hf₁⟩ :=
      iter_last hT hE hW hs hn hy hc.1 hR hr hsm _ rfl
    exact ⟨_, .loop_lt (by simp [h11]) hr₁ (.loop_ge (fits_of_small hW (hE.fits hR hc.1) hs₁)
      (by simp [h₁₁])), hs₁, h₁₅, hf₁, .inl ⟨by simp; omega, hR, h₁₂, by simp [h₁₈]⟩⟩
  | @cons c c' c'' e l' hstep hrest ih =>
    subst hcy
    rintro x rfl
    have h11 := hr.2.2.2.2.2.1
    obtain ⟨x₁, hr₁, hs₁, hpost⟩ := iter_triple hT hE hW hs hn hstep hc hR hr hsm hcap hcnt _ rfl
    rcases hpost with ⟨h₁₁, h₁₂, h₁₈, h₁₅, hf₁, z, rfl, hcp, hcz, hRz⟩ | ⟨hR₁, hcnt₁, hr₁'⟩
    · have hz : L z := by cases hstep; exact hc.1
      exact ⟨_, .loop_lt (by simp [h11]) hr₁ (.loop_ge (fits_of_small hW (hE.fits hRz hz) hs₁)
        (by simp [h₁₁])), hs₁, h₁₅, hf₁, .inr ⟨hcp, [], z, l', rfl, by simp [hcz], hRz, h₁₂,
          h₁₈⟩⟩
    · obtain ⟨x₂, hr₂, hs₂, h₂₅, hf₂, hout⟩ := ih (hT.sound.step_legal_ctl hstep hc) hR₁ hr₁'
        hs₁ (by rcases hcnt₁ with h | h <;> [exact .inl h; (split <;> omega)]) rfl _ rfl
      refine ⟨x₂, .loop_lt (by simp [h11]) hr₁ hr₂, hs₂, h₂₅, hf₂, ?_⟩
      rcases hout with ⟨hlt, hRy, h12, h8⟩ | ⟨hcp, u, z, v, rfl, hu, hRz, h12, h8⟩
      · refine .inl ⟨?_, hRy, h12, ?_⟩
        · rcases hlt with h | h
          · exact .inl h
          · right; split at h <;> simp_all; omega
        · rw [h8]; split <;> simp_all; omega
      · refine .inr ⟨hcp, e.toList ++ u, z, v, by simp, ?_, hRz, h12, h8⟩
        simp only [hcp, ↓reduceIte, List.length_append] at hu ⊢
        omega

/-- The search: from the state `z` at control point `ctl` in direction `b` with cap `cap`, along
a run that meets the starts `l` before the last state `y`. The value in register `2` is twice
the number of starts met, plus one if the cap was reached; the state is then the start at which
it was reached, and otherwise `y`. -/
theorem walk_triple {b : Bool} {z y : σ × κ} {ctl : Ctl} {l : List (σ × κ)} {cap : ℕ}
    {ecap : Expr} {g r : List ℕ} (hctl : ctl = .enter ∨ ctl = .exit)
    (hrun : t.Run b (z, ctl) l (y, .exit)) (hy : t.step y = none) (hz : L z) (hR : R g z)
    (hsm : Small s r) (hcap : ecap.eval r = cap) (hcapK : cap ≤ K + 1) :
    P.Triple w W G n (· = (g, r)) (walk E b ctl ecap) fun x => Small s x.2 ∧ Frame r x.2 ∧
      (((cap = 0 ∨ l.length < cap) ∧ R x.1 y ∧
          x.2.getD 2 0 = 2 * if cap = 0 then 0 else l.length) ∨
        (cap ≠ 0 ∧ ∃ u m v, l = u ++ m :: v ∧ u.length + 1 = cap ∧ R x.1 m ∧
          x.2.getD 2 0 = 2 * cap + 1)) := by
  have hg := hE.fits hR hz
  have hlc : t.LegalCtl L (z, ctl) := ⟨hz, by rcases hctl with rfl | rfl <;> simp⟩
  obtain ⟨hl, hyl⟩ := hT.sound.run_legal hrun hlc
  have hcode : ctl.code ≤ 2 := by rcases hctl with rfl | rfl <;> simp [Ctl.code]
  refine tAssign hW hg hsm (by omega) (by rw [hcap]; omega) fun h1 => ?_
  refine tAssign hW hg h1 (by omega)
    (by simp only [Expr.eval_const]; have := Bool.toNat_le b; omega) fun h2 => ?_
  refine tAssign hW hg h2 (by omega) (by simp only [Expr.eval_const]; omega) fun h3 => ?_
  refine tAssign hW hg h3 (by omega) (by simp only [Expr.eval_const]; omega) fun h4 => ?_
  refine tAssign hW hg h4 (by omega) (by simp only [Expr.eval_const]; omega) fun h5 => ?_
  refine tAssign hW hg h5 (by omega) (by simp only [Expr.eval_const]; omega) fun h6 => ?_
  refine Triple.seq (loop_triple hT hE hW hs hn hrun hy hlc hR (r₀ := r) (cnt := 0) ?_ h6 hcapK
    (by omega)) ?_
  · rcases hctl with rfl | rfl <;> simp [WalkRegs, Frame, getD_write, hcap, Ctl.code]
  · rintro x ⟨hxs, -, hxf, hout⟩
    have hgx : width x.1 ≤ G := by
      rcases hout with ⟨-, hRy, -⟩ | ⟨-, u, m, v, rfl, -, hRm, -⟩
      · exact hE.fits hRy hyl.1
      · exact hE.fits hRm (hl m (by simp))
    have h8 : x.2.getD 8 0 ≤ K + 1 := by
      rcases hout with ⟨hlt, -, -, h8⟩ | ⟨-, -, -, -, -, -, -, -, h8⟩ <;> rw [h8]
      · split <;> omega
      · omega
    have h12 : x.2.getD 12 0 ≤ 1 := by
      rcases hout with ⟨-, -, h12, -⟩ | ⟨-, -, -, -, -, -, -, h12, -⟩ <;> omega
    refine tAssignEnd hW hgx hxs (by omega) (by simp; omega) (fun hx' => ⟨hx', ?_, ?_⟩) x rfl
    · simp_all [Frame, getD_write]
    · rcases hout with ⟨hlt, hRy, h12, h8⟩ | ⟨hcp, u, m, v, rfl, hu, hRm, h12, h8⟩
      · refine .inl ⟨by simpa using hlt, hRy, ?_⟩
        simp only [getD_write, ↓reduceIte, Expr.eval_add, Expr.eval_mul, Expr.eval_reg,
          Expr.eval_const, h8, h12]
        split <;> omega
      · refine .inr ⟨hcp, u, m, v, rfl, by omega, hRm, ?_⟩
        simp only [getD_write, ↓reduceIte, Expr.eval_add, Expr.eval_mul, Expr.eval_reg,
          Expr.eval_const, h8, h12]
        omega

end Walk

/-! ### The capped move as a procedure -/

theorem out_stop {X : Type} {P₁ : Prop} {Rx : X → Prop} {val cap : ℕ} {l u v : List X} {m : X}
    (h : ((cap = 0 ∨ l.length < cap) ∧ P₁) ∨ (cap ≠ 0 ∧ ∃ u' m' v', l = u' ++ m' :: v' ∧
      u'.length + 1 = cap ∧ Rx m' ∧ val = 2 * cap + 1))
    (hl : l = u ++ m :: v) (hu : u.length + 1 = cap) : Rx m ∧ val = 2 * cap + 1 := by
  subst hl
  rcases h with ⟨h | h, -⟩ | ⟨-, u', m', v', hl, hu', hR, hv⟩
  · omega
  · simp at h; omega
  · have := (List.append_inj hl (by omega)).2
    simp only [List.cons.injEq] at this
    exact this.1 ▸ ⟨hR, hv⟩

theorem out_done {X : Type} {P₁ : Prop} {Rx : X → Prop} {val cap : ℕ} {l : List X}
    (h : ((cap = 0 ∨ l.length < cap) ∧ P₁) ∨ (cap ≠ 0 ∧ ∃ u' m' v', l = u' ++ m' :: v' ∧
      u'.length + 1 = cap ∧ Rx m' ∧ val = 2 * cap + 1)) (hl : cap = 0 ∨ l.length < cap) : P₁ := by
  rcases h with ⟨-, h⟩ | ⟨hc, u', m', v', rfl, hu, -⟩
  · exact h
  · simp at hl; omega

/-- Search forward to the last state, then decide; the result is in register `0`. -/
def moveUp (E K : ℕ) : Stmt :=
  .seq (.call 4 E [.const 6, .reg 1]) <| .seq (walk E true .exit (.const K)) <|
    .seq (.ite (.mod (.reg 2) (.const 2)) (.const 1)
      (.seq (.assign 3 (.div (.reg 2) (.const 2))) <| .seq (.call 4 E [.const 4, .const 0]) <|
        .ite (.reg 4) (.const 1)
          (.seq (walk E false .enter (.add (.reg 3) (.const 1))) (.assign 0 (.const 0)))
          (.seq (walk E false .enter (.const (K + 1)))
            (.ite (.mod (.reg 2) (.const 2)) (.const 1) (.assign 0 (.add (.reg 3) (.const 1)))
              (.seq (walk E true .exit (.sub (.const K) (.reg 3))) (.assign 0 (.const 0))))))
      (.seq (walk E false .exit (.const K)) (.assign 0 (.const 0)))) <|
    .call 4 E [.const 8, .const 0]

/-- Count the starts of the last state, then search the start with the token. -/
def moveDown (E K : ℕ) : Stmt :=
  .seq (.call 4 E [.const 7, .const 0]) <| .seq (walk E false .enter (.const (K + 1))) <|
    .seq (.ite (.mod (.reg 2) (.const 2)) (.const 1)
      (.ite (.reg 1) (.div (.reg 2) (.const 2))
        (.seq (walk E false .enter (.add (.reg 1) (.const 1)))
          (.seq (.call 4 E [.const 5, .const 0]) (.assign 0 (.add (.reg 4) (.const 1)))))
        (.assign 0 (.const 0)))
      (.seq (walk E true .exit (.const 0)) (.assign 0 (.const 0)))) <|
    .call 4 E [.const 8, .const 0]

/-- The capped move of a tour whose edge procedure is `E`: on the arguments `[0, p]` the move
from the start `start p` at the shared part in the global registers, on `[1, q]` the inverse
move with token `q` from the `sink`. The value is one more than the token or the port, or `0`
for a failure. -/
def moveBody (E K : ℕ) : Stmt :=
  .ite (.reg 0) (.const 1) (moveUp E K) (moveDown E K)

section Move

variable {S : Spec} {P : WithCalls} {w : List Bool} {W G n s : ℕ} {t : Tour σ κ} {L : σ × κ → Prop}
  {Lb : σ → Prop} {R : List ℕ → σ × κ → Prop} {Rb : List ℕ → σ → Prop} {start : ℕ → κ}
  {sink : κ} {port : κ → ℕ} {K Nc h E nE : ℕ}
  (hT : t.Hyp L Lb start sink port K Nc h)
  (hE : EdgeHyp S P w W G t L Lb R Rb start sink port K E nE)
  (hW : 16 * (2 * s + 1) ≤ W) (hs : 2 * K + Nc + 6 ≤ 2 ^ s)
  (hn : 16 * (2 * s + 1) + 1 + nE ≤ n)
include hT hE hW hs hn

/-- Add a node: a call of the edge procedure at a shared part without a node. -/
theorem callB {g r : List ℕ} {x : σ} {k i : ℕ} {a b : Expr} {st : Stmt}
    {Q : List ℕ × List ℕ → Prop} (hRb : Rb g x) (hx : Lb x) (hr : Small s r)
    (hk : k = 6 ∧ i < K ∨ k = 7 ∧ i = 0) (ha : a.eval r = k) (hb : b.eval r = i)
    (cont : ∀ g' v, EdgeOK t R Rb start sink port k i g g' v →
      (Small s (CounterProgram.write r 4 v) →
        P.Triple w W G n (· = (g', CounterProgram.write r 4 v)) st Q)) :
    P.Triple w W G n (· = (g, r)) (.seq (.call 4 E [a, b]) st) Q := by
  have hargs : [a, b].map (·.eval r) = [k, i] := by simp [ha, hb]
  refine tCall hW (by rw [hargs]; exact hE.holds _ (.inr ⟨x, hRb⟩))
    (by rw [hargs]; exact hE.pre_base hRb hx hk) (hE.fits_base hRb hx) hr ?_ (by omega)
    fun g' v hp => ?_
  · have := hE.need ([a, b].map (·.eval r)) (.inr ⟨x, hRb⟩); omega
  · rw [hargs] at hp
    have hok := hE.post hp
    rcases hk with ⟨rfl, hi⟩ | ⟨rfl, rfl⟩
    · exact ⟨hE.fits (hok x hRb).1 (hT.start_legal hx hi), by rw [(hok x hRb).2]; omega,
        cont _ _ hok⟩
    · exact ⟨hE.fits (hok x hRb).1 (hT.sink_legal hx), by rw [(hok x hRb).2]; omega,
        cont _ _ hok⟩

/-- Remove the node. -/
theorem callPop {g r : List ℕ} {z : σ × κ} (hR : R g z) (hz : L z) (hr : Small s r) :
    P.Triple w W G n (· = (g, r)) (.call 4 E [.const 8, .const 0]) fun x =>
      Rb x.1 z.1 ∧ x.2.getD 0 0 = r.getD 0 0 := by
  have hargs : [Expr.const 8, .const 0].map (·.eval r) = [8, 0] := rfl
  refine tCallEnd hW (by rw [hargs]; exact hE.holds _ (.inl ⟨z, hR⟩))
    (by rw [hargs]; exact hE.pre hR hz (by omega) (by omega) (Nat.zero_le _)) (hE.fits hR
        hz) hr ?_ (by omega)
    fun g' v hp => ?_
  · have := hE.need ([Expr.const 8, .const 0].map (·.eval r)) (.inl ⟨z, hR⟩); omega
  · rw [hargs] at hp
    obtain ⟨hRb, rfl⟩ := (hE.post hp : EdgeOK t R Rb start sink port 8 0 g g' v) z hR
    exact ⟨hE.fits_base hRb (hT.base hz), by omega, fun _ => ⟨hRb, by simp [getD_write]⟩⟩

omit hT hE hW hs hn in
theorem exists_split {X : Type} {l : List X} {k : ℕ} (hk : k < l.length) :
    ∃ u m v, l = u ++ m :: v ∧ u.length = k :=
  ⟨l.take k, l[k], l.drop (k + 1), by simp, by simp; omega⟩

omit hT hE hW hs hn in
/-- No move from `x₀` if the tree of its last state has more than `K` starts or a last state
that is not final. -/
theorem not_up {x₀ y : σ × κ} {nn : ℕ} (hn' : t.stepN nn x₀ = some y)
    (hy : t.step y = none) (hbad : t.final y.2 = false ∨ K < (t.marks true h y).length) :
    ¬∃ y' q, t.Up h K x₀ y' q := by
  rintro ⟨y', q, ⟨n₁, hn₁⟩, hy', hf, u, v, hl, -, hK⟩
  obtain rfl := stepN_end_unique hn' hy hn₁ hy'
  rcases hbad with hb | hb
  · rw [hf] at hb; cases hb
  · rw [hl] at hb; simp at hb; omega

/-- **The forward move.** From the shared part `x` and port `p < K`, the procedure moves to the
last shared part with the token plus one, or fails with value `0` and restores `x`. -/
theorem move_up {g : List ℕ} {x : σ} {p : ℕ} (hRb : Rb g x) (hx : Lb x) (hp : p < K)
    (hK : 0 < K) :
    P.Triple w W G n (· = (g, [0, p])) (moveBody E K) fun y =>
      UpPost t h K Rb start x p y.1 (y.2.getD 0 0) := by
  have hsm0 : Small s [0, p] := ⟨by simp, by simp; omega⟩
  refine Triple.ite_of_lt Nat.zero_lt_one (callB hT hE hW hs hn hRb hx hsm0 (.inl ⟨rfl, hp⟩) rfl rfl
    fun g₁ v₁ hok hs₁ => ?_)
  obtain ⟨hR₁, rfl⟩ := (hok : EdgeOK t R Rb start sink port 6 p g g₁ v₁) x hRb
  have hx₀ : L (x, start p) := hT.start_legal hx hp
  obtain ⟨nn, y, hn', hy⟩ := hT.ends hx₀
  have hyl := hT.sound.legal_stepN hx₀ hn'
  have hb := hT.below hyl hy
  obtain ⟨u, v, huv⟩ := List.append_of_mem
    (hT.sound.mem_marks_of_stepN true hx₀ (hT.start_mark hp) hn' hb)
  have hrT := hT.sound.run_marks true hyl hb
  have hrF := hT.sound.run_marks false hyl hb
  have hnu := not_up (K := K) (h := h) hn' hy
  -- the mid condition before the node is removed
  let mid : List ℕ × List ℕ → Prop := fun x' =>
    Small s x'.2 ∧ ((∃ q, t.Up h K (x, start p) y q ∧ x'.2.getD 0 0 = q + 1 ∧ R x'.1 y) ∨
      ((¬∃ y' q, t.Up h K (x, start p) y' q) ∧ x'.2.getD 0 0 = 0 ∧ R x'.1 (x, start p)))
  have hpop : P.Triple w W G n mid (.call 4 E [.const 8, .const 0]) fun y' =>
      UpPost t h K Rb start x p y'.1 (y'.2.getD 0 0) := by
    rintro ⟨g', r'⟩ ⟨hs', ⟨q, hup, h0, hR'⟩ | ⟨hnot, h0, hR'⟩⟩
    · obtain ⟨x', hr', hRb', h0'⟩ := callPop hT hE hW hs hn hR' hyl hs' _ rfl
      exact ⟨x', hr', .inl ⟨y, q, hup, by rw [h0', h0], hRb'⟩⟩
    · obtain ⟨x', hr', hRb', h0'⟩ := callPop hT hE hW hs hn hR' hx₀ hs' _ rfl
      exact ⟨x', hr', .inr ⟨hnot, by rw [h0', h0], hRb'⟩⟩
  refine Triple.seq (walk_triple hT hE hW hs hn (.inr rfl)
    (Run.split (u := u) (v := v) (by rw [← huv]; exact hrT)).2 hy hx₀ hR₁ hs₁ (cap :=
        K) (by simp) (by omega))
    (Triple.seq ?_ hpop)
  rintro ⟨g₂, r₂⟩ ⟨hs₂, hf₂, hout⟩
  refine Triple.run ?_
  by_cases hv : v.length < K
  · -- the forward search reached the last state
    obtain ⟨hR₂, h₂⟩ := out_done hout (.inr hv)
    simp only [Nat.pos_iff_ne_zero.1 hK, ↓reduceIte] at h₂
    have hg₂ := hE.fits hR₂ hyl
    refine Triple.ite_of_lt (by simp [h₂]) (tAssign hW hg₂ hs₂ (by omega) (by simp [h₂]; omega)
      fun hs₃ => callE (k := 4) (i := 0) hE hW hn hR₂ hyl hs₃ (by omega) (by simp) (Nat.zero_le
          _) (by simp)
        (by simp) (by omega) fun g₄ v₄ hok => ?_)
    obtain ⟨rfl, rfl⟩ := (hok : EdgeOK t R Rb start sink port 4 0 g₂ g₄ v₄) y hR₂
    refine ⟨hg₂, by have := Bool.toNat_le (t.final y.2); omega, fun hs₄ => ?_⟩
    have hl : (marks t false h y).length = u.length + 1 + v.length := by
      rw [marks_false, huv]; simp; omega
    cases hfy : t.final y.2
    · -- not final: back to the start
      rw [hfy] at hs₄
      refine Triple.ite_of_lt (by simp [getD_write]) (Triple.seq (walk_triple hT hE hW hs hn
          (.inl rfl)
        hrF hy hyl hR₂ hs₄ (cap := v.length + 1) (by simp [getD_write, h₂]) (by omega)) ?_)
      rintro ⟨g₅, r₅⟩ ⟨hs₅, -, hout₅⟩
      refine Triple.run ?_
      obtain ⟨hR₅, -⟩ := out_stop hout₅ (u := v.reverse) (m := (x, start p)) (v := u.reverse)
        (by rw [marks_false, huv]; simp) (by simp)
      exact tAssignEnd hW (hE.fits hR₅ hx₀) hs₅ (by omega) (by simp only [Expr.eval_const]; omega)
        (fun hs₆ => ⟨hs₆, .inr ⟨hnu (.inl hfy), by simp [getD_write], hR₅⟩⟩)
    · -- final: count all starts
      rw [hfy] at hs₄
      refine Triple.ite_of_ge (by simp [getD_write]) (Triple.seq (walk_triple hT hE hW hs hn
          (.inl rfl)
        hrF hy hyl hR₂ hs₄ (cap := K + 1) (by simp) (by omega)) ?_)
      rintro ⟨g₅, r₅⟩ ⟨hs₅, hf₅, hout₅⟩
      refine Triple.run ?_
      have h₃ : r₅.getD 3 0 = v.length := by
        rw [hf₅.2.2.1]; simp [getD_write, h₂]
      by_cases htot : u.length + 1 + v.length ≤ K
      · obtain ⟨hR₅, h₅⟩ := out_done hout₅ (.inr (by omega))
        simp only [Nat.add_one_ne_zero, ↓reduceIte] at h₅
        refine Triple.ite_of_lt (by simp [h₅]) (tAssignEnd hW (hE.fits hR₅ hyl) hs₅ (by omega)
          (by simp [h₃]; omega) fun hs₆ => ⟨hs₆, .inl ⟨v.length, ⟨⟨nn, hn'⟩, hy, hfy, u, v, huv,
            rfl, htot⟩, by simp [getD_write, h₃], hR₅⟩⟩)
      · obtain ⟨u', m', v', hsplit, hu'⟩ := exists_split (l := (marks t false h y)) (k := K)
          (by omega)
        obtain ⟨hR₅, h₅⟩ := out_stop hout₅ hsplit (by omega)
        have hm' : L m' := (hT.sound.mem_marks (b := false) hyl (by rw [hsplit]; simp)).2.1
        -- the start is among the starts after `m'`
        have hrev : (marks t false h y) = v.reverse ++ (x, start p) :: u.reverse := by
          rw [marks_false, huv]; simp
        obtain ⟨w', hw₁, hw₂⟩ : ∃ w', u' = v.reverse ++ (x, start p) :: w' ∧
            u.reverse = w' ++ m' :: v' := by
          rw [hrev] at hsplit
          rcases List.append_eq_append_iff.1 hsplit with ⟨a, ha, hb'⟩ | ⟨c, hc, -⟩
          · rcases a with _ | ⟨a, w'⟩
            · simp only [List.append_nil] at ha; subst ha; simp at hu'; omega
            · simp only [List.cons_append, List.cons.injEq] at hb'
              exact ⟨w', by rw [ha, hb'.1], hb'.2⟩
          · have := congrArg List.length hc; simp at this; omega
        have hT' : marks t true h y = v'.reverse ++ m' :: (w'.reverse ++ (x, start p) :: v) := by
          rw [← List.reverse_reverse (marks t true h y), ← marks_false, hsplit, hw₁]; simp
        refine Triple.ite_of_ge (by simp [h₅]) (Triple.seq (walk_triple hT hE hW hs hn (.inr rfl)
          (Run.split (u := v'.reverse) (v := w'.reverse ++ (x, start p) :: v)
            (by rw [← hT']; exact hrT)).2
          hy hm' hR₅ hs₅ (cap := K - v.length) (by simp [h₃]) (by omega)) ?_)
        rintro ⟨g₆, r₆⟩ ⟨hs₆, -, hout₆⟩
        refine Triple.run ?_
        obtain ⟨hR₆, -⟩ := out_stop hout₆ (u := w'.reverse) (m := (x, start p)) (v := v) rfl (by
          have := congrArg List.length hw₁; simp at this; simp; omega)
        exact tAssignEnd hW (hE.fits hR₆ hx₀) hs₆ (by omega)
          (by simp only [Expr.eval_const]; omega) (fun hs₇ => ⟨hs₇, .inr ⟨hnu (.inr (by
            rw [← List.length_reverse, ← marks_false, hsplit]; simp; omega)),
            by simp [getD_write], hR₆⟩⟩)
  · -- the forward search met `K` starts after the start: back to it
    obtain ⟨v₁, m', v₂, hv₁, hlen⟩ := exists_split (l := v) (k := K - 1) (by omega)
    obtain ⟨hR₂, h₂⟩ := out_stop hout hv₁ (by omega)
    have hm' : L m' := (hT.sound.mem_marks hyl (by rw [huv, hv₁]; simp)).2.1
    have hF : marks t false h y = v₂.reverse ++ m' :: (v₁.reverse ++ (x, start p) ::
        u.reverse) := by
      rw [marks_false, huv, hv₁]; simp
    refine Triple.ite_of_ge (by simp [h₂]) (Triple.seq (walk_triple hT hE hW hs hn (.inr rfl)
      (Run.split (u := v₂.reverse) (v := v₁.reverse ++ (x, start p) :: u.reverse)
        (by rw [← hF]; exact hrF)).2
      hy hm' hR₂ hs₂ (cap := K) (by simp) (by omega)) ?_)
    rintro ⟨g₃, r₃⟩ ⟨hs₃, -, hout₃⟩
    refine Triple.run ?_
    obtain ⟨hR₃, -⟩ := out_stop hout₃ (u := v₁.reverse) (m := (x, start p)) (v := u.reverse) rfl
      (by rw [List.length_reverse, hlen, Nat.sub_add_cancel hK])
    exact tAssignEnd hW (hE.fits hR₃ hx₀) hs₃ (by decide) (Nat.two_pow_pos s)
      (fun hs₄ => ⟨hs₄, .inr ⟨hnu (.inr (by rw [huv]; simp; omega)), by simp [getD_write],
        hR₃⟩⟩)

/-- **The inverse move.** From the shared part `y` and a token `q < K`, the procedure moves to
the shared part of the start with that token, with its port plus one, or fails with value `0`
and restores `y`. -/
theorem move_down {g : List ℕ} {y : σ} {q : ℕ} (hRb : Rb g y) (hy : Lb y) (hq : q < K) :
    P.Triple w W G n (· = (g, [1, q])) (moveBody E K) fun x =>
      DownPost t h K Rb sink port y q x.1 (x.2.getD 0 0) := by
  have hsm0 : Small s [1, q] :=
    ⟨by simp, by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> omega⟩
  refine Triple.ite_of_ge (le_refl 1) (callB hT hE hW hs hn hRb hy hsm0 (k := 7) (i := 0)
      (.inr ⟨rfl, rfl⟩)
      rfl
    rfl fun g₁ v₁ hok hs₁ => ?_)
  obtain ⟨hR₁, rfl⟩ := (hok : EdgeOK t R Rb start sink port 7 0 g g₁ v₁) y hRb
  have hy₀ : L (y, sink) := hT.sink_legal hy
  have hst := hT.sink_step hy
  have hb := hT.below hy₀ hst
  have hrT := hT.sound.run_marks true hy₀ hb
  have hrF := hT.sound.run_marks false hy₀ hb
  let mid : List ℕ × List ℕ → Prop := fun x' =>
    Small s x'.2 ∧ ((∃ z, t.Down h K (y, sink) z q ∧ x'.2.getD 0 0 = port z.2 + 1 ∧ R x'.1 z ∧
      L z) ∨ ((¬∃ z, t.Down h K (y, sink) z q) ∧ x'.2.getD 0 0 = 0 ∧ R x'.1 (y, sink)))
  have hpop : P.Triple w W G n mid (.call 4 E [.const 8, .const 0]) fun x' =>
      DownPost t h K Rb sink port y q x'.1 (x'.2.getD 0 0) := by
    rintro ⟨g', r'⟩ ⟨hs', ⟨z, hdn, h0, hR', hz⟩ | ⟨hnot, h0, hR'⟩⟩
    · obtain ⟨x', hr', hRb', h0'⟩ := callPop hT hE hW hs hn hR' hz hs' _ rfl
      exact ⟨x', hr', .inl ⟨z, hdn, by rw [h0', h0], hRb'⟩⟩
    · obtain ⟨x', hr', hRb', h0'⟩ := callPop hT hE hW hs hn hR' hy₀ hs' _ rfl
      exact ⟨x', hr', .inr ⟨hnot, by rw [h0', h0], hRb'⟩⟩
  have hlen : (marks t false h (y, sink)).length = (marks t true h (y, sink)).length := by
    rw [marks_false, List.length_reverse]
  refine Triple.seq (walk_triple hT hE hW hs hn (.inl rfl) hrF hst hy₀ hR₁ hs₁ (cap := K + 1)
    (by simp) (by omega)) (Triple.seq ?_ hpop)
  rintro ⟨g₂, r₂⟩ ⟨hs₂, hf₂, hout⟩
  refine Triple.run ?_
  have h₁ : r₂.getD 1 0 = q := by rw [hf₂.2.1]; simp [getD_write]; rfl
  by_cases htot : (marks t false h (y, sink)).length < K + 1
  · obtain ⟨hR₂, h₂⟩ := out_done hout (.inr htot)
    simp only [Nat.add_one_ne_zero, ↓reduceIte] at h₂
    have hg₂ := hE.fits hR₂ hy₀
    refine Triple.ite_of_lt (by simp [h₂]) ?_
    by_cases hqn : q < (marks t false h (y, sink)).length
    · obtain ⟨u, z, v, hsplit, hu⟩ := exists_split hqn
      have hzm := hT.sound.mem_marks (b := false) (x := z) hy₀ (by rw [hsplit]; simp)
      obtain ⟨hzk, hzp⟩ := hT.port_start hzm.2.1 hzm.1
      refine Triple.ite_of_lt (by simp [h₁, h₂]; omega) (Triple.seq (walk_triple hT hE hW hs hn
          (.inl rfl)
        hrF hst hy₀ hR₂ hs₂ (cap := q + 1) (by simp [h₁]) (by omega)) ?_)
      rintro ⟨g₃, r₃⟩ ⟨hs₃, -, hout₃⟩
      refine Triple.run ?_
      obtain ⟨hR₃, -⟩ := out_stop hout₃ hsplit (by omega)
      refine callE (k := 5) (i := 0) hE hW hn hR₃ hzm.2.1 hs₃ (by omega) (by simp) (Nat.zero_le
          _) (by simp)
        (by simp) (by omega) fun g₄ v₄ hok => ?_
      obtain ⟨rfl, rfl⟩ := (hok : EdgeOK t R Rb start sink port 5 0 g₃ g₄ v₄) z hR₃
      refine ⟨hE.fits hR₃ hzm.2.1, by omega, fun hs₄ => tAssignEnd hW (hE.fits hR₃ hzm.2.1) hs₄
        (by omega) (by simp [getD_write]; omega) fun hs₅ => ⟨hs₅, .inl ⟨z, ?_, by
          simp [getD_write], hR₃, hzm.2.1⟩⟩⟩
      refine ⟨v.reverse, u.reverse, ?_, by simp [hu], by
        have := congrArg List.length hsplit; simp at this ⊢; omega⟩
      rw [← List.reverse_reverse (marks t true h _), ← marks_false, hsplit]; simp
    · refine Triple.ite_of_ge (by simp [h₁, h₂]; omega) (tAssignEnd hW hg₂ hs₂ (by omega)
        (Nat.two_pow_pos s) fun hs₃ => ⟨hs₃, .inr ⟨?_, by simp [getD_write], hR₂⟩⟩)
      rintro ⟨z, u, v, hl, rfl, -⟩
      rw [hlen, hl] at hqn; simp at hqn; omega
  · obtain ⟨u, m', v, hsplit, hu⟩ := exists_split (l := marks t false h (y, sink)) (k := K)
      (by omega)
    obtain ⟨hR₂, h₂⟩ := out_stop hout hsplit (by omega)
    have hm' := hT.sound.mem_marks (b := false) (x := m') hy₀ (by rw [hsplit]; simp)
    have hT' : marks t true h (y, sink) = v.reverse ++ m' :: u.reverse := by
      rw [← List.reverse_reverse (marks t true h _), ← marks_false, hsplit]; simp
    refine Triple.ite_of_ge (by simp [h₂]) (Triple.seq (walk_triple hT hE hW hs hn (.inr rfl)
      (Run.split (by rw [← hT']; exact hrT)).2 hst hm'.2.1 hR₂ hs₂ (cap := 0) (by simp)
        (by omega)) ?_)
    rintro ⟨g₃, r₃⟩ ⟨hs₃, -, hout₃⟩
    refine Triple.run ?_
    obtain ⟨hR₃, -⟩ := out_done hout₃ (.inl rfl)
    refine tAssignEnd hW (hE.fits hR₃ hy₀) hs₃ (by decide) (Nat.two_pow_pos s)
      fun hs₄ => ⟨hs₄, .inr ⟨?_, by simp [getD_write], hR₃⟩⟩
    rintro ⟨z, u', v', hl, -, hK'⟩
    have := congrArg List.length (hl.symm.trans hT')
    simp at this
    omega

end Move

/-! ### The capped move as a module -/

/-- The specification of the capped move at the legal shared parts `Lb` held in the global
registers as `Rb` says: on the arguments `[d, a]` with `d ≤ 1` and `a < K`, the procedure makes
the move `Turing.CounterProgram.WithCalls.Tour.capMove` in direction `d`, with value
`Turing.CounterProgram.WithCalls.Move.tok`, within the budget `n`. -/
noncomputable def moveSpec (t : Tour σ κ) (h K : ℕ) (Lb : σ → Prop) (Rb : List ℕ → σ → Prop)
    (start : ℕ → κ) (sink : κ) (n : ℕ) : Spec where
  pre _ g args := (∃ x, Rb g x ∧ Lb x) ∧ ∃ d a, args = [d, a] ∧ d ≤ 1 ∧ a < K
  post _ g args g' v := ∀ x, Rb g x →
    Rb g' (Move.cur x ((t.capMove h K start sink).go (args.getD 0 0) (args.getD 1 0) x)) ∧
      v = Move.tok ((t.capMove h K start sink).go (args.getD 0 0) (args.getD 1 0) x)
  need _ _ _ := n

/-- **The capped move as a module.** In every program that has `moveBody E K` at `M` and a
procedure `E` that meets the hypotheses `Turing.CounterProgram.WithCalls.Tour.EdgeHyp`, procedure
`M` meets `Turing.CounterProgram.WithCalls.Tour.moveSpec`, if the global registers hold at most
one shared part. -/
theorem move_holdsAt {S : Spec} {P : WithCalls} {w : List Bool} {W G n s : ℕ} {t : Tour σ κ}
    {L : σ × κ → Prop} {Lb : σ → Prop} {R : List ℕ → σ × κ → Prop} {Rb : List ℕ → σ → Prop}
    {start : ℕ → κ} {sink : κ} {port : κ → ℕ} {K Nc h E M : ℕ}
    (hT : t.Hyp L Lb start sink port K Nc h)
    (hE : EdgeHyp S P w W G t L Lb R Rb start sink port K E n)
    (hW : 16 * (2 * s + 1) ≤ W) (hs : 2 * K + Nc + 6 ≤ 2 ^ s)
    (hRb : ∀ {g x x'}, Rb g x → Rb g x' → x = x') (hb : P.body M = moveBody E K)
    (g args : List ℕ) :
    (moveSpec t h K Lb Rb start sink (16 * (2 * s + 1) + 1 + n)).HoldsAt P w W G M g args := by
  rintro ⟨⟨x, hx, hxl⟩, d, a, rfl, hd, ha⟩
  rw [hb]
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · exact (move_up hT hE hW hs le_rfl hx hxl ha (by omega)).conseq (fun _ h => h)
      fun y hy x' hx' => (hRb hx hx') ▸ UpPost.go hT hxl ha hy
  · exact (move_down hT hE hW hs le_rfl hx hxl ha).conseq (fun _ h => h)
      fun y hy x' hx' => (hRb hx hx') ▸ DownPost.go hT hxl hy

end Tour

end Turing.CounterProgram.WithCalls
