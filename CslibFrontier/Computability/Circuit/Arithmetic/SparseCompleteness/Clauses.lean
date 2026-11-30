/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SparseCompleteness.Formula
public import Cslib.Computability.Circuit.Basic

/-!
# Exactly-one clauses for a Boolean circuit

The first step of [OpenAI, proof of Lemma 3.4][OpenAI2026HamiltonianPermanent]: a Boolean circuit
of fan-in two whose output `0` accepts and whose outputs `1, …, L` are weighted becomes a weighted
exactly-one formula (`Cslib.Circuits.SparseCompleteness.Encoding.formula`). Its variables are the
wires and, for each gate, an indicator for each row of its truth table. A function gate has the
clauses "exactly one row", "the row agrees with argument `a`" (the negated argument and the rows
where it is true) and "the row agrees with the output"; a constant gate fixes its wire and clears
its rows; a unit clause requires acceptance; and the weights sit on the wires of the outputs. Every
accepted guess has exactly one extension to a satisfying assignment, the computation on it
(`Cslib.Circuits.SparseCompleteness.Encoding.sat_enc_iff`,
`Cslib.Circuits.SparseCompleteness.Encoding.eq_enc`, from
`Cslib.Circuits.Program.eq_eval_of_forall_lines_eval`), so the value of the formula is the weighted
sum of the circuit over its accepted guesses
(`Cslib.Circuits.SparseCompleteness.Encoding.value_formula`), and its graph has at most
`148 (s + G + L + 1)` vertices (`Cslib.Circuits.SparseCompleteness.Encoding.card_vtx_le`).

The paper gives each listed bit a private copy carrying its weight; here the weight sits on the
path of the output wire itself, which needs no extra clause.
-/

public section

namespace Cslib.Circuits.SparseCompleteness

open Finset

/-- The clauses of one gate: exactly one row of its truth table; agreement of the row with each
argument; agreement with the output; and one clause per row (fixing the rows of a constant). -/
inductive GKind where
  | one
  | arg (a : Fin 2)
  | out
  | row (r : Fin 2 → Bool)
  deriving DecidableEq

/-- The clause kinds, as a sum type. -/
@[expose] def GKind.equiv : GKind ≃ Unit ⊕ Fin 2 ⊕ Unit ⊕ (Fin 2 → Bool) where
  toFun
    | .one => .inl ()
    | .arg a => .inr (.inl a)
    | .out => .inr (.inr (.inl ()))
    | .row r => .inr (.inr (.inr r))
  invFun
    | .inl _ => .one
    | .inr (.inl a) => .arg a
    | .inr (.inr (.inl _)) => .out
    | .inr (.inr (.inr r)) => .row r
  left_inv k := by cases k <;> rfl
  right_inv k := by rcases k with _ | a | _ | r <;> rfl

instance : Fintype GKind := Fintype.ofEquiv _ GKind.equiv.symm

theorem GKind.card : Fintype.card GKind = 8 := by
  rw [Fintype.card_congr GKind.equiv]
  simp

variable {G L : ℕ} (C : Circuit (fullSignature 2 Bool) G (L + 1))

namespace Encoding

/-- The variables: the wires, and a row indicator for each row of each gate. -/
abbrev Var := Wire G C.size ⊕ (Fin C.size × (Fin 2 → Bool))

/-- The clauses: those of each gate, and acceptance. -/
abbrev Cl := (Fin C.size × GKind) ⊕ Unit

/-- The literal "row `r` of gate `j` is selected". -/
@[expose] def rowLit (j : Fin C.size) : (Fin 2 → Bool) ↪ Var C × Bool where
  toFun r := (.inr (j, r), true)
  inj' r r' h := by simpa using h

/-- A clause with exactly one true literal under every assignment. -/
@[expose] def taut (v : Var C) : Finset (Var C × Bool) := {(v, true), (v, false)}

/-- The clauses of a gate with line `ℓ`. -/
@[expose] def gateClause (j : Fin C.size) : Line (fullSignature 2 Bool) G C.size → GKind →
    Finset (Var C × Bool)
  | ⟨.fn _, _⟩, .one => univ.map (rowLit C j)
  | ⟨.fn _, ws⟩, .arg a =>
      insert (.inl (ws a), false)
        ((univ.filter fun r : Fin 2 → Bool => r a = true).map (rowLit C j))
  | ⟨.fn f, _⟩, .out =>
      insert (.inl (.gate j), false) ((univ.filter fun r => f r = true).map (rowLit C j))
  | ⟨.fn _, _⟩, .row r => taut C (.inr (j, r))
  | ⟨.con b, _⟩, .one => {(.inl (.gate j), b)}
  | ⟨.con _, _⟩, .arg _ => taut C (.inr (j, fun _ => false))
  | ⟨.con _, _⟩, .out => taut C (.inr (j, fun _ => false))
  | ⟨.con _, _⟩, .row r => {(.inr (j, r), false)}

/-- **The exactly-one formula of a circuit**: the clauses of the gates, acceptance at output `0`,
and the weights on the wires of the other outputs. -/
@[expose] noncomputable def formula : Formula (Var C) (Cl C) where
  clause
    | .inl (j, k) => gateClause C j (C.program.lines j) k
    | .inr _ => {(.inl (C.outputs 0), true)}
  L := L
  wvar j := .inl (C.outputs j.succ)

/-! ### Counting true literals -/

/-- The number of literals of `s` true under `z`. -/
abbrev tc {α : Type*} (z : α → Bool) (s : Finset (α × Bool)) : ℕ :=
  (s.filter fun l => z l.1 = l.2).card

theorem tc_taut (z : Var C → Bool) (v : Var C) : tc z (taut C v) = 1 := by
  cases h : z v <;> simp [tc, taut, Finset.filter_insert, Finset.filter_singleton, h]

theorem tc_singleton {α : Type*} (z : α → Bool) (l : α × Bool) :
    tc z {l} = if z l.1 = l.2 then 1 else 0 := by
  by_cases h : z l.1 = l.2 <;> simp [tc, Finset.filter_singleton, h]

theorem tc_insert {α : Type*} [DecidableEq α] (z : α → Bool) {l : α × Bool}
    {s : Finset (α × Bool)} (hl : l ∉ s) :
    tc z (insert l s) = (if z l.1 = l.2 then 1 else 0) + tc z s := by
  rw [tc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => hl (Finset.mem_filter.1 h').1), add_comm]
  · simp

theorem tc_rows (z : Var C → Bool) (j : Fin C.size) (P : (Fin 2 → Bool) → Prop)
    [DecidablePred P] :
    tc z ((univ.filter P).map (rowLit C j)) =
      (univ.filter fun r => P r ∧ z (.inr (j, r)) = true).card := by
  rw [tc, Finset.filter_map, Finset.card_map, Finset.filter_filter]
  rfl

theorem wire_notMem_rows (j : Fin C.size) (w : Wire G C.size) (p : Bool)
    (s : Finset (Fin 2 → Bool)) : ((.inl w, p) : Var C × Bool) ∉ s.map (rowLit C j) := by
  rw [Finset.mem_map]
  rintro ⟨r, -, h⟩
  change ((.inr (j, r), true) : Var C × Bool) = _ at h
  cases h

/-! ### The computation of a guess -/

/-- The value of every wire on the guesses `g`. -/
abbrev val (g : Fin G → Bool) : Wire G C.size → Bool :=
  C.program.trace fullInterpretation g

/-- The row indicators of the computation on `g`: the row of a function gate given by the values
of its arguments; no row for a constant. -/
@[expose] def isRow (g : Fin G → Bool) (j : Fin C.size) (r : Fin 2 → Bool) : Bool :=
  match C.program.lines j with
  | ⟨.fn _, ws⟩ => decide (r = fun a : Fin 2 => val C g (ws a))
  | ⟨.con _, _⟩ => false

/-- **The computation on the guesses `g`**: the values of the wires and the row indicators. -/
@[expose] def enc (g : Fin G → Bool) : Var C → Bool
  | .inl w => val C g w
  | .inr (j, r) => isRow C g j r

/-- The value of a gate is its function of the values of its arguments. -/
private theorem val_gate (g : Fin G → Bool) (j : Fin C.size) :
    val C g (.gate j) = (C.program.lines j).eval fullInterpretation g
      (C.program.eval fullInterpretation g) :=
  (Program.lines_eval _ _ _ j).symm

private theorem elim_eval (g : Fin G → Bool) (w : Wire G C.size) :
    Wire.elim g (C.program.eval fullInterpretation g) w = val C g w := by
  cases w <;> rfl

/-- **The computation of a guess satisfies every gate clause.** -/
private theorem tc_gate_enc (g : Fin G → Bool) (j : Fin C.size) (k : GKind) :
    tc (enc C g) (gateClause C j (C.program.lines j) k) = 1 := by
  have hv := val_gate C g j
  rcases hl : C.program.lines j with ⟨op, ws⟩
  have hrow (r : Fin 2 → Bool) : enc C g (.inr (j, r)) = isRow C g j r := rfl
  rw [hl] at hv
  rcases op with f | b
  · have hr (r : Fin 2 → Bool) : isRow C g j r = decide (r = fun a : Fin 2 => val C g (ws a)) := by
      simp only [isRow, hl]
    have hgate : val C g (.gate j) = f fun a : Fin 2 => val C g (ws a) := by
      rw [hv]
      simp only [Line.eval]
      congr 1
    rcases k with _ | a | _ | r
    · simp only [gateClause]
      rw [show (univ.map (rowLit C j)) = (univ.filter fun _ => True).map (rowLit C j) by simp,
        tc_rows]
      simp only [true_and, hrow, hr, decide_eq_true_eq]
      exact Finset.card_eq_one.2 ⟨fun a : Fin 2 => val C g (ws a), Finset.ext fun r => by
        simp only [mem_filter, mem_univ, true_and, mem_singleton]⟩
    · simp only [gateClause]
      rw [tc_insert _ (wire_notMem_rows C j _ _ _), tc_rows]
      simp only [hrow, hr, decide_eq_true_eq]
      have : (univ.filter fun r : Fin 2 → Bool =>
          r a = true ∧ r = fun a : Fin 2 => val C g (ws a)).card =
            if val C g (ws a) then 1 else 0 := by
        split_ifs with h
        · rw [Finset.card_eq_one]
          exact ⟨_, Finset.ext fun r => by
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            exact ⟨fun h' => h'.2, fun h' => ⟨by rw [h']; exact h, h'⟩⟩⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro r - ⟨h1, rfl⟩
          exact h h1
      rw [this]
      change (if val C g (ws a) = false then 1 else 0) + _ = 1
      cases val C g (ws a) <;> simp
    · simp only [gateClause]
      rw [tc_insert _ (wire_notMem_rows C j _ _ _), tc_rows]
      simp only [hrow, hr, decide_eq_true_eq]
      have : (univ.filter fun r : Fin 2 → Bool =>
          f r = true ∧ r = fun a : Fin 2 => val C g (ws a)).card =
            if val C g (.gate j) then 1 else 0 := by
        rw [hgate]
        split_ifs with h
        · rw [Finset.card_eq_one]
          exact ⟨_, Finset.ext fun r => by
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            exact ⟨fun h' => h'.2, fun h' => ⟨by rw [h']; exact h, h'⟩⟩⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro r - ⟨h1, rfl⟩
          exact h h1
      rw [this]
      change (if val C g (.gate j) = false then 1 else 0) + _ = 1
      cases val C g (.gate j) <;> simp
    · exact tc_taut C _ _
  · have hgate : val C g (.gate j) = b := hv
    rcases k with _ | a | _ | r
    · simp only [gateClause]
      rw [tc_singleton]
      simp [enc, hgate]
    · exact tc_taut C _ _
    · exact tc_taut C _ _
    · simp only [gateClause]
      rw [tc_singleton]
      simp [enc, isRow, hl]

/-- **The computation of a guess satisfies the formula exactly when the guess is accepted.** -/
theorem sat_enc_iff (g : Fin G → Bool) :
    (formula C).Sat (enc C g) ↔ val C g (C.outputs 0) = true := by
  constructor
  · intro h
    have := h (.inr ())
    change tc (enc C g) {(.inl (C.outputs 0), true)} = 1 at this
    rw [tc_singleton] at this
    split_ifs at this with h1
    exact h1
  · intro h c
    rcases c with ⟨j, k⟩ | _
    · exact tc_gate_enc C g j k
    · change tc (enc C g) {(.inl (C.outputs 0), true)} = 1
      rw [tc_singleton]
      simp [enc, h]

/-- The row selected under a satisfying assignment. -/
private theorem exists_row {z : Var C → Bool} (hz : (formula C).Sat z) (j : Fin C.size)
    {f : (Fin 2 → Bool) → Bool} {ws} (hl : C.program.lines j = ⟨.fn f, ws⟩) :
    ∃ r₀, ∀ r, z (.inr (j, r)) = true ↔ r = r₀ := by
  have h := hz (.inl (j, .one))
  change tc z (gateClause C j (C.program.lines j) .one) = 1 at h
  rw [hl] at h
  simp only [gateClause] at h
  rw [show (univ.map (rowLit C j)) = (univ.filter fun _ => True).map (rowLit C j) by simp,
    tc_rows] at h
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.1 h
  refine ⟨r₀, fun r => ?_⟩
  have := Finset.ext_iff.1 hr₀ r
  simpa using this

private theorem card_rows {z : Var C → Bool} {j : Fin C.size} {r₀ : Fin 2 → Bool}
    (hr₀ : ∀ r, z (.inr (j, r)) = true ↔ r = r₀) (P : (Fin 2 → Bool) → Prop) [DecidablePred P] :
    (univ.filter fun r => P r ∧ z (.inr (j, r)) = true).card = if P r₀ then 1 else 0 := by
  split_ifs with h
  · refine Finset.card_eq_one.2 ⟨r₀, Finset.ext fun r => ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact fun h' => (hr₀ r).1 h'.2
    · rintro rfl
      exact ⟨h, (hr₀ _).2 rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro r - ⟨h1, h2⟩
    exact h ((hr₀ r).1 h2 ▸ h1)

/-- A function gate under a satisfying assignment: the selected row is given by the arguments and
the output is the function of it. -/
private theorem fn_gate {z : Var C → Bool} (hz : (formula C).Sat z) (j : Fin C.size)
    {f : (Fin 2 → Bool) → Bool} {ws} (hl : C.program.lines j = ⟨.fn f, ws⟩) :
    z (.inl (.gate j)) = f (fun a : Fin 2 => z (.inl (ws a))) ∧
      ∀ r, z (.inr (j, r)) = decide (r = fun a : Fin 2 => z (.inl (ws a))) := by
  obtain ⟨r₀, hr₀⟩ := exists_row C hz j hl
  have harg (a : Fin 2) : z (.inl (ws a)) = r₀ a := by
    have h := hz (.inl (j, .arg a))
    change tc z (gateClause C j (C.program.lines j) (.arg a)) = 1 at h
    rw [hl] at h
    simp only [gateClause] at h
    rw [tc_insert _ (wire_notMem_rows C j _ _ _), tc_rows, card_rows C hr₀] at h
    cases h1 : z (.inl (ws a)) <;> cases h2 : r₀ a <;> simp [h1, h2] at h ⊢
  have hr : r₀ = fun a : Fin 2 => z (.inl (ws a)) := funext fun a => (harg a).symm
  refine ⟨?_, fun r => ?_⟩
  · have h := hz (.inl (j, .out))
    change tc z (gateClause C j (C.program.lines j) .out) = 1 at h
    rw [hl] at h
    simp only [gateClause] at h
    rw [tc_insert _ (wire_notMem_rows C j _ _ _), tc_rows, card_rows C hr₀] at h
    rw [← hr]
    cases h1 : z (.inl (.gate j)) <;> cases h2 : f r₀ <;> simp [h1, h2] at h ⊢
  · rw [← hr]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hr₀ r

/-- A constant gate under a satisfying assignment. -/
private theorem con_gate {z : Var C → Bool} (hz : (formula C).Sat z) (j : Fin C.size) {b : Bool}
    {ws} (hl : C.program.lines j = ⟨.con b, ws⟩) :
    z (.inl (.gate j)) = b ∧ ∀ r, z (.inr (j, r)) = false := by
  refine ⟨?_, fun r => ?_⟩
  · have h := hz (.inl (j, .one))
    change tc z (gateClause C j (C.program.lines j) .one) = 1 at h
    rw [hl] at h
    simp only [gateClause] at h
    rw [tc_singleton] at h
    simpa using h
  · have h := hz (.inl (j, .row r))
    change tc z (gateClause C j (C.program.lines j) (.row r)) = 1 at h
    rw [hl] at h
    simp only [gateClause] at h
    rw [tc_singleton] at h
    simpa using h

/-- **A satisfying assignment is the computation on its guesses.** -/
theorem eq_enc {z : Var C → Bool} (hz : (formula C).Sat z) :
    z = enc C fun i => z (.inl (.input i)) := by
  set g : Fin G → Bool := fun i => z (.inl (.input i))
  have hvals : (fun j => z (.inl (.gate j))) = C.program.eval fullInterpretation g := by
    refine Program.eq_eval_of_forall_lines_eval _ _ _ _ fun j => ?_
    have helim (w : Wire G C.size) :
        Wire.elim g (fun j => z (.inl (.gate j))) w = z (.inl w) := by
      cases w <;> rfl
    rcases hl : C.program.lines j with ⟨op, ws⟩
    rcases op with f | b
    · rw [(fn_gate C hz j hl).1]
      simp only [Line.eval]
      change f (fun a => Wire.elim g (fun j => z (.inl (.gate j))) (ws a)) = _
      simp only [helim]
    · rw [(con_gate C hz j hl).1]
      rfl
  have hwire (w : Wire G C.size) : z (.inl w) = val C g w := by
    cases w with
    | input i => rfl
    | gate j => exact congrFun hvals j
  funext v
  rcases v with w | ⟨j, r⟩
  · exact hwire w
  · change z (.inr (j, r)) = isRow C g j r
    unfold isRow
    rcases hl : C.program.lines j with ⟨op, ws⟩
    rcases op with f | b
    · rw [(fn_gate C hz j hl).2]
      simp only [hwire]
    · exact (con_gate C hz j hl).2 r

/-- **The value of the formula of a circuit** is the sum, over the guesses accepted at output `0`,
of the product of the weights of the true outputs `1, …, L`. -/
theorem value_formula {R : Type*} [CommSemiring R] (w : Fin L → R) :
    (formula C).value w = ∑ g, if C.eval fullInterpretation g 0 then
      ∏ j, (if C.eval fullInterpretation g j.succ then w j else 1) else 0 := by
  classical
  rw [← Finset.sum_filter]
  unfold Formula.value
  refine Finset.sum_bij' (fun z _ => fun i => z (.inl (.input i))) (fun g _ => enc C g)
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    have := (sat_enc_iff C _).1 (eq_enc C hz ▸ hz)
    exact this
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    exact (sat_enc_iff C g).2 hg
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    exact (eq_enc C hz).symm
  · intro g _
    rfl
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    refine prod_congr rfl fun j _ => ?_
    conv_lhs => rw [eq_enc C hz]
    rfl

/-- Every clause has at most five literals. -/
private theorem card_clause_le (c : Cl C) : ((formula C).clause c).card ≤ 5 := by
  rcases c with ⟨j, k⟩ | _
  · change (gateClause C j (C.program.lines j) k).card ≤ 5
    rcases C.program.lines j with ⟨op, ws⟩
    rcases op with f | b <;> rcases k with _ | a | _ | r <;> simp only [gateClause, taut]
    · simp
    · refine (Finset.card_insert_le _ _).trans ?_
      simp only [card_map]
      have := Finset.card_le_univ (univ.filter fun r : Fin 2 → Bool => r a = true)
      simp at this ⊢
      omega
    · refine (Finset.card_insert_le _ _).trans ?_
      simp only [card_map]
      have := Finset.card_le_univ (univ.filter fun r : Fin 2 → Bool => f r = true)
      simp at this ⊢
      omega
    all_goals simp
  · simp [formula]

/-- **The formula of a circuit is small**: its graph has at most `148 (s + G + L + 1)` vertices for
a circuit with `s` gates on `G` inputs with `L` weighted outputs. -/
theorem card_vtx_le :
    Fintype.card (formula C).toSpec.Vtx ≤ 148 * (C.size + G + L + 1) := by
  rw [Formula.card_vtx_toSpec]
  have h1 : ∑ c, ((formula C).clause c).card ≤ 5 * (8 * C.size + 1) := by
    calc ∑ c, ((formula C).clause c).card ≤ ∑ _c : Cl C, 5 :=
          Finset.sum_le_sum fun c _ => card_clause_le C c
      _ = 5 * (8 * C.size + 1) := by
          simp [Fintype.card_sum, GKind.card]
          omega
  have h2 : Fintype.card (Var C) = G + 5 * C.size := by
    simp [Fintype.card_sum]
    omega
  have h3 : Fintype.card (Cl C) = 8 * C.size + 1 := by
    simp [Fintype.card_sum, GKind.card]
    omega
  change 3 * (_ + L) + 4 * Fintype.card (Var C) + Fintype.card (Cl C) ≤ _
  rw [h2, h3]
  omega

end Encoding

end Cslib.Circuits.SparseCompleteness
