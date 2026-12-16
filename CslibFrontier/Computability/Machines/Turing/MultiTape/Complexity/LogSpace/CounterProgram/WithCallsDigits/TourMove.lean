/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Moved
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsModules
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTour

/-!
# The capped move of a tour at a moved cursor

The move procedure of a predecessor tour (`Turing.CounterProgram.WithCalls.Tour.moveBody`) makes
the capped move of the tour on the shared parts held in the global registers
(`Turing.CounterProgram.WithCalls.Tour.move_holdsAt`). Its specification says only that the
global registers hold the moved shared part. The digits at a moved cursor
(`Turing.CounterProgram.WithCalls.Digits.MovedHyp`) need more: the move changes the global
registers of the cursor and nothing else, and the move back restores them exactly. Both follow
from the frame rule (`Turing.CounterProgram.WithCalls.Triple.frame`) when the procedures that the
move reaches store only global registers of the cursor and the node, and these registers,
together with the shared part they hold, determine the global registers.

The search of the tour also counts the starts of a shared part at the `sink`, capped at `K + 1`:
this is the number of shared parts that the capped move takes there, when at most `K`.

## Main definitions

* `Turing.CounterProgram.WithCalls.Spec.keeping`: a specification with the frame.
* `Turing.CounterProgram.WithCalls.Tour.countBody`: the number of starts at the sink, capped.
* `Turing.CounterProgram.WithCalls.Tour.countSpec`: its specification.

## Main results

* `Turing.CounterProgram.WithCalls.Spec.HoldsAt.keeping`: the frame rule for a specification.
* `Turing.CounterProgram.WithCalls.Tour.movedHyp`: the move procedure of a tour meets the
  hypotheses of the digits at a moved cursor, with the capped move of the tour.
* `Turing.CounterProgram.WithCalls.Tour.count_holdsAt`: the count as a module.
-/

@[expose] public section

namespace Turing.CounterProgram.WithCalls

attribute [-simp] List.getD_eq_getElem?_getD

/-- The specification `S` whose postcondition also keeps the global registers outside `St`. -/
def Spec.keeping (S : Spec) (St : ℕ → Prop) : Spec where
  pre := S.pre
  post p g args g' v := S.post p g args g' v ∧ ∀ j, ¬ St j → g'.getD j 0 = g.getD j 0
  need := S.need

/-- **The frame rule for a specification.** If the procedures in `D` call only procedures in `D`
and store only global registers in `St`, a procedure in `D` that meets `S` meets `S.keeping St`. -/
theorem Spec.HoldsAt.keeping {S : Spec} {P : WithCalls} {w : List Bool} {W G : ℕ}
    {D St : ℕ → Prop}
    (hD : ∀ p, D p → (∀ q ∈ (P.body p).calls, D q) ∧ ∀ j ∈ (P.body p).stores, St j) {p : ℕ}
    (hp : D p) {g args : List ℕ} (h : S.HoldsAt P w W G p g args) :
    (S.keeping St).HoldsAt P w W G p g args := fun hpre =>
  Triple.frame hD (hD p hp).1 (hD p hp).2 (h hpre)

namespace Tour

variable {σ κ : Type}

/-! ### The capped move at a moved cursor -/

section Moved

variable {S : Spec} {P : WithCalls} {w : List Bool} {W G : ℕ} {t : Tour σ κ}
  {L : σ × κ → Prop} {Lb : σ → Prop} {R : List ℕ → σ × κ → Prop} {Rb : List ℕ → σ → Prop}
  {start : ℕ → κ} {sink : κ} {port : κ → ℕ} {K Nc h E n s : ℕ}

/-- **The move procedure of a tour at a moved cursor.** Let the move procedure `a.move` have the
body `moveBody E K` of the tour `t`, whose edge procedure `E` meets
`Turing.CounterProgram.WithCalls.Tour.EdgeHyp`, and let the procedures it reaches (`D`) store
only global registers in `St`. Let the base global registers `Ok`
hold the cursor `get g` as a legal shared part at every place, `set g z` hold `z` and change only
registers in `St`, and let a shared part and the registers outside `St` determine the global
registers. Then `a.move` meets `Turing.CounterProgram.WithCalls.Digits.MovedHyp` with the capped
move of the tour through port `p`, the specification `moveSpec` kept outside `St`, and its
budget. -/
theorem movedHyp (hT : t.Hyp L Lb start sink port K Nc h)
    (hE : EdgeHyp S P w W G t L Lb R Rb start sink port K E n)
    (hW : 16 * (2 * s + 1) ≤ W) (hs : 2 * K + Nc + 6 ≤ 2 ^ s) {a : Digits.MovedIdx}
    (hb : P.body a.move = moveBody E K) {D St : ℕ → Prop}
    (hD : ∀ q, D q → (∀ q' ∈ (P.body q).calls, D q') ∧ ∀ j ∈ (P.body q).stores, St j)
    (hMD : D a.move) {pl p : ℕ} (hp : p < K) {Ok : List ℕ → Prop}
    {get : List ℕ → σ} {set : List ℕ → σ → List ℕ}
    (hport : ∀ {g} j, Ok g → (write g pl j).getD a.port 0 = p)
    (hOk : ∀ {g}, Ok g → Lb (get g) ∧ ∀ j, Rb (write g pl j) (get g))
    (hset : ∀ {g q z}, Ok g → (t.capMove h K start sink).up p (get g) = some (q, z) →
      ∀ j, Rb (write (set g z) pl j) z)
    (hsetSt : ∀ {g z} j, ¬ St j → (set g z).getD j 0 = g.getD j 0)
    (hRb : ∀ {g x x'}, Rb g x → Rb g x' → x = x')
    (hdet : ∀ {g g' x}, Rb g x → Rb g' x → (∀ j, ¬ St j → g.getD j 0 = g'.getD j 0) → g = g') :
    Digits.MovedHyp P w W G a pl Ok get set ((t.capMove h K start sink).up p) p K
      ((moveSpec t h K Lb Rb start sink (16 * (2 * s + 1) + 1 + n)).keeping St)
      (16 * (2 * s + 1) + 1 + n) := by
  have hV := capMove_valid hT (h := h)
  have hagree : ∀ {g z} j (i : ℕ), ¬ St i →
      (write (set g z) pl j).getD i 0 = (write g pl j).getD i 0 := fun {g z} j i hi => by
    rw [getD_write, getD_write]
    split_ifs
    · rfl
    · exact hsetSt i hi
  refine
    { port := fun j hg => hport j hg
      p_lt := hp
      move := fun g args => Spec.HoldsAt.keeping hD hMD
        (move_holdsAt hT hE hW hs hRb hb g args)
      up_pre := fun j hg => ⟨⟨⟨get _, (hOk hg).2 j, (hOk hg).1⟩, 0, p, rfl, by omega, hp⟩, le_rfl⟩
      up_post := fun {g j g' v} hg hpost => ?_
      down_pre := fun {g j q z} hg hu =>
        ⟨⟨⟨z, hset hg hu j, (hV.up_eq hp (hOk hg).1 hu).2.1⟩, 1, q, rfl, le_rfl,
          (hV.up_eq hp (hOk hg).1 hu).1⟩, le_rfl⟩
      down_post := fun {g j q z g' v} hg hu hpost => ?_ }
  · obtain ⟨hmv, hfr⟩ := hpost
    obtain ⟨hR', hv⟩ := hmv (get g) ((hOk hg).2 j)
    simp only [List.getD_cons_zero, List.getD_cons_succ, Move.go, ↓reduceIte] at hR' hv
    rcases hu : (t.capMove h K start sink).up p (get g) with _ | ⟨q, z⟩
    · simp only [hu, Move.cur, Move.tok] at hR' hv
      exact ⟨hdet hR' ((hOk hg).2 j) hfr, hv⟩
    · simp only [hu, Move.cur, Move.tok] at hR' hv
      refine ⟨hdet hR' (hset hg hu j) fun i hi => (hfr i hi).trans (hagree j i hi).symm, hv,
        (hV.up_eq hp (hOk hg).1 hu).1⟩
  · obtain ⟨hq, hz, hdn⟩ := hV.up_eq hp (hOk hg).1 hu
    obtain ⟨hmv, hfr⟩ := hpost
    obtain ⟨hR', hv⟩ := hmv z (hset hg hu j)
    simp only [List.getD_cons_zero, List.getD_cons_succ, Move.go, one_ne_zero, ↓reduceIte,
      hdn, Move.cur, Move.tok] at hR' hv
    exact ⟨hdet hR' ((hOk hg).2 j) fun i hi => (hfr i hi).trans (hagree j i hi), by omega⟩

end Moved

/-! ### The number of starts at the sink -/

/-- The number of starts at the sink of the shared part in the global registers, capped at
`K + 1`: add the sink, search backward with cap `K + 1`, return to the sink if the cap was reached,
and remove the node. The value is the number of starts met. -/
def countBody (E K : ℕ) : Stmt :=
  .seq (.call 4 E [.const 7, .const 0]) <| .seq (walk E false .enter (.const (K + 1))) <|
    .seq (.assign 0 (.div (.reg 2) (.const 2))) <|
    .seq (.ite (.mod (.reg 2) (.const 2)) (.const 1) .skip (walk E true .exit (.const 0))) <|
    .call 4 E [.const 8, .const 0]

section Count

variable {S : Spec} {P : WithCalls} {w : List Bool} {W G n s : ℕ} {t : Tour σ κ} {L : σ × κ → Prop}
  {Lb : σ → Prop} {R : List ℕ → σ × κ → Prop} {Rb : List ℕ → σ → Prop} {start : ℕ → κ}
  {sink : κ} {port : κ → ℕ} {K Nc h E nE : ℕ}
  (hT : t.Hyp L Lb start sink port K Nc h)
  (hE : EdgeHyp S P w W G t L Lb R Rb start sink port K E nE)
  (hW : 16 * (2 * s + 1) ≤ W) (hs : 2 * K + Nc + 6 ≤ 2 ^ s)
  (hn : 16 * (2 * s + 1) + 1 + nE ≤ n)
include hT hE hW hs hn

/-- **The count.** From the legal shared part `y` held in the global registers, the procedure
returns the number of starts of the tree of `(y, sink)`, capped at `K + 1`, and restores `y`. -/
theorem count_triple {g r : List ℕ} {y : σ} (hRb : Rb g y) (hy : Lb y) (hr : Small s r) :
    P.Triple w W G n (· = (g, r)) (countBody E K) fun x =>
      Rb x.1 y ∧ x.2.getD 0 0 = min (t.marks true h (y, sink)).length (K + 1) := by
  refine callB hT hE hW hs hn hRb hy hr (k := 7) (i := 0) (.inr ⟨rfl, rfl⟩) rfl rfl
    fun g₁ v₁ hok hs₁ => ?_
  obtain ⟨hR₁, rfl⟩ := (hok : EdgeOK t R Rb start sink port 7 0 g g₁ v₁) y hRb
  have hy₀ : L (y, sink) := hT.sink_legal hy
  have hst := hT.sink_step y
  have hb := hT.below hy₀ hst
  have hrT := hT.sound.run_marks true hy₀ hb
  have hrF := hT.sound.run_marks false hy₀ hb
  have hlen : (marks t false h (y, sink)).length = (marks t true h (y, sink)).length := by
    rw [marks_false, List.length_reverse]
  set c := min (t.marks true h (y, sink)).length (K + 1) with hc
  have hpop : P.Triple w W G n
      (fun x => Small s x.2 ∧ R x.1 (y, sink) ∧ x.2.getD 0 0 = c)
      (.call 4 E [.const 8, .const 0]) fun x => Rb x.1 y ∧ x.2.getD 0 0 = c := by
    rintro ⟨g', r'⟩ ⟨hs', hR', h0⟩
    obtain ⟨x', hr', hRb', h0'⟩ := callPop hT hE hW hs hn hR' hy₀ hs' _ rfl
    exact ⟨x', hr', hRb', h0'.trans h0⟩
  refine Triple.seq (walk_triple hT hE hW hs hn (.inl rfl) hrF hst hy₀ hR₁ hs₁ (cap := K + 1)
    (by simp) (by omega)) ?_
  rintro ⟨g₂, r₂⟩ ⟨hs₂, hf₂, hout⟩
  refine Triple.run ?_
  by_cases htot : (marks t false h (y, sink)).length < K + 1
  · obtain ⟨hR₂, h₂⟩ := out_done hout (.inr htot)
    simp only [Nat.add_one_ne_zero, ↓reduceIte] at h₂
    have hg₂ := hE.fits hR₂ hy₀
    refine tAssign hW hg₂ hs₂ (by omega) (by simp [h₂]; omega) fun hs₃ => ?_
    refine Triple.seq (Triple.ite_of_lt (by simp [getD_write, h₂])
      (Triple.skip fun x hx => ⟨hx ▸ fits_of_small hW hg₂ hs₃, hx ▸ ?_⟩)) hpop
    refine ⟨hs₃, hR₂, ?_⟩
    simp only [getD_write, ↓reduceIte, Expr.eval_div, Expr.eval_reg, Expr.eval_const, h₂, hc]
    rw [Nat.mul_div_cancel_left _ two_pos, hlen, Nat.min_eq_left (by rw [← hlen]; exact htot.le)]
  · obtain ⟨u, m', v, hsplit, hu⟩ := exists_split (l := marks t false h (y, sink)) (k := K)
      (by omega)
    obtain ⟨hR₂, h₂⟩ := out_stop hout hsplit (by omega)
    have hm' := hT.sound.mem_marks (b := false) (x := m') hy₀ (by rw [hsplit]; simp)
    have hT' : marks t true h (y, sink) = v.reverse ++ m' :: u.reverse := by
      rw [← List.reverse_reverse (marks t true h _), ← marks_false, hsplit]; simp
    have hg₂ := hE.fits hR₂ hm'.2.1
    refine tAssign hW hg₂ hs₂ (by omega) (by simp [h₂]; omega) fun hs₃ => ?_
    refine Triple.seq (Triple.ite_of_ge (by simp [getD_write, h₂])
      (walk_triple hT hE hW hs hn (.inr rfl) (Run.split (by rw [← hT']; exact hrT)).2 hst
        hm'.2.1 hR₂ hs₃ (cap := 0) (by simp) (by omega))) ?_
    rintro x ⟨hs₄, hf₄, hout₄⟩
    obtain ⟨hR₄, -⟩ := out_done hout₄ (.inl rfl)
    refine hpop x ⟨hs₄, hR₄, ?_⟩
    rw [hf₄.1]
    simp only [getD_write, ↓reduceIte, Expr.eval_div, Expr.eval_reg, Expr.eval_const, h₂, hc]
    rw [Nat.min_eq_right (by rw [← hlen]; exact Nat.le_of_not_lt htot)]
    omega

end Count

/-- The specification of the count at the legal shared parts `Lb` held in the global registers
as `Rb` says: without arguments, the procedure returns the number of starts of the tree of the
sink, capped at `K + 1`, and keeps the shared part, within the budget `n`. -/
noncomputable def countSpec (t : Tour σ κ) (h K : ℕ) (Lb : σ → Prop) (Rb : List ℕ → σ → Prop)
    (sink : κ) (n : ℕ) : Spec where
  pre _ g args := (∃ y, Rb g y ∧ Lb y) ∧ args = []
  post _ g _ g' v := ∀ y, Rb g y → Rb g' y ∧ v = min (t.marks true h (y, sink)).length (K + 1)
  need _ _ _ := n

/-- **The count as a module.** In every program that has `countBody E K` at `C` and a procedure
`E` that meets `Turing.CounterProgram.WithCalls.Tour.EdgeHyp`, procedure `C` meets
`Turing.CounterProgram.WithCalls.Tour.countSpec`, if the global registers hold at most one shared
part. -/
theorem count_holdsAt {S : Spec} {P : WithCalls} {w : List Bool} {W G n s : ℕ} {t : Tour σ κ}
    {L : σ × κ → Prop} {Lb : σ → Prop} {R : List ℕ → σ × κ → Prop} {Rb : List ℕ → σ → Prop}
    {start : ℕ → κ} {sink : κ} {port : κ → ℕ} {K Nc h E C : ℕ}
    (hT : t.Hyp L Lb start sink port K Nc h)
    (hE : EdgeHyp S P w W G t L Lb R Rb start sink port K E n)
    (hW : 16 * (2 * s + 1) ≤ W) (hs : 2 * K + Nc + 6 ≤ 2 ^ s)
    (hRb : ∀ {g x x'}, Rb g x → Rb g x' → x = x') (hb : P.body C = countBody E K)
    (g args : List ℕ) :
    (countSpec t h K Lb Rb sink (16 * (2 * s + 1) + 1 + n)).HoldsAt P w W G C g args := by
  rintro ⟨⟨y, hy, hyl⟩, rfl⟩
  rw [hb]
  exact (count_triple hT hE hW hs le_rfl hy hyl ⟨by simp, by simp⟩).conseq (fun _ h => h)
    fun x hx y' hy' => (hRb hy hy') ▸ hx

end Tour

end Turing.CounterProgram.WithCalls
