/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Defs
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
import CslibFrontier.Computability.Communication.Lifting.DagLifting.Lifting
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Monotone Boolean Circuit Lower Bounds via DAG-like Lifting

Compiles any monotone Boolean circuit separating Alice's local clause encodings (`aliceEncode`)
from Bob's falsified block encodings (`bobEncode`) into a depth-`3` `DagProtocol` solving
`CnfSearch φ m` (`exists_dagProtocol_of_monotone_circuit`), and combines this compilation with the
GGKS DAG-like lifting theorem (`two_pow_lt_dagProtocol_of_duplicatorStrategy`) to obtain
exponential monotone circuit size lower bounds from Duplicator strategy width
(`two_pow_lt_monotone_circuit_size_of_duplicatorStrategy`) [GargGoosKamathSokolov2020].

## Main definitions

* `Cslib.Communication.Lifting.liftedMonoInput`: index type of local clause assignments `(i, α)`.
* `Cslib.Communication.Lifting.liftedMonoDim`: input bit length `|liftedMonoInput φ m|`.
* `Cslib.Communication.Lifting.aliceEncode`, `Cslib.Communication.Lifting.bobEncode`: Alice and
  Bob encodings of gadget inputs into `BitString (liftedMonoDim φ m)`.
* `Cslib.Communication.Lifting.liftedMonoFn`: canonical monotone Boolean function separating
  Alice's encodings (`true`) from Bob's encodings (`false`) for unsatisfiable `φ`.

## Main results

* `Cslib.Communication.Lifting.liftedMonoDim_le` and
  `Cslib.Communication.Lifting.le_liftedMonoDim_of_exists_nonempty`: upper and lower bounds on the
  input dimension `liftedMonoDim φ m`.
* `Cslib.Communication.Lifting.monotone_liftedMonoFn`,
  `Cslib.Communication.Lifting.liftedMonoFn_aliceEncode`,
  `Cslib.Communication.Lifting.liftedMonoFn_bobEncode`: monotonicity and separation of
  `liftedMonoFn`.
* `Cslib.Communication.Lifting.exists_dagProtocol_of_monotone_circuit`: compilation from monotone
  Boolean circuits to depth-`3` `DagProtocol`.
* `Cslib.Communication.Lifting.two_pow_lt_monotone_circuit_size_of_duplicatorStrategy`:
  exponential monotone circuit size lower bound from Duplicator strategy width.

## Implementation notes

Each gate `j : Fin C.size` of a monotone circuit `C` is extracted via `programLineAt C.program j`
and turned into a depth-`≤ 3` tree protocol (`monoCircuitDagProtocol`): Alice checks that gate `j`
evaluates to `true` on `aliceEncode φ m x`, Bob checks that it evaluates to `false` on
`bobEncode φ m y`, and the player owning the gate's connective (`and` for Bob, `or` for Alice)
sends one bit selecting an input wire that preserves the `(true, false)` invariant.

## References

* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from
  Resolution*][GargGoosKamathSokolov2020]
-/

public section

namespace Cslib.Communication.Lifting

open Cslib Cslib.BitString Cslib.Circuits Cslib.Communication Cslib.Logic.PL
open Finset

/-! ### Monotone CSP encoding and dimension bounds -/

/-- Variable domain for the monotone CSP function separating Alice's local clause assignments from
Bob's falsifying block truth tables. -/
@[expose] def liftedMonoInput {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) : Type :=
  Σ i : Fin φ.length, ({v : Fin n // ∃ b, (v, b) ∈ φ[i]} → Fin m)

noncomputable instance instFintypeLiftedMonoInput {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) :
    Fintype (liftedMonoInput φ m) :=
  inferInstanceAs (Fintype (Σ i : Fin φ.length, ({v : Fin n // ∃ b, (v, b) ∈ φ[i]} → Fin m)))

/-- Boolean input length of the monotone CSP function for `(φ, m)`. -/
@[expose] noncomputable def liftedMonoDim {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) : ℕ :=
  Fintype.card (liftedMonoInput φ m)

private theorem liftedMonoDim_eq_sum {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) :
    liftedMonoDim φ m =
      ∑ i : Fin φ.length, Fintype.card ({v : Fin n // ∃ b, (v, b) ∈ φ[i]} → Fin m) :=
  (Fintype.card_congr (Equiv.refl _ : liftedMonoInput φ m ≃
    Σ i : Fin φ.length, ({v : Fin n // ∃ b, (v, b) ∈ φ[i]} → Fin m))).trans Fintype.card_sigma

/-- Cardinality bound on `liftedMonoDim φ m` when `0 < m` and every clause of `φ` has length
at most `W`. -/
theorem liftedMonoDim_le {n : ℕ} (φ : CNF (Fin n)) {m : ℕ} (hm : 0 < m) (W : ℕ)
    (hW : ∀ c ∈ φ, c.length ≤ W) : liftedMonoDim φ m ≤ φ.length * m ^ W := by
  classical
  rw [liftedMonoDim_eq_sum]
  have hclause : ∀ i : Fin φ.length,
      Fintype.card ({v : Fin n // ∃ b, (v, b) ∈ φ[i]} → Fin m) ≤ m ^ W := by
    intro i
    rw [Fintype.card_fun, Fintype.card_fin]
    have hcard_le : Fintype.card {v : Fin n // ∃ b, (v, b) ∈ φ[i]} ≤ W := by
      have h1 : Fintype.card {v : Fin n // ∃ b, (v, b) ∈ φ[i]} =
          ((φ[i]).toFinset.image Prod.fst).card := by
        refine Fintype.card_of_subtype ((φ[i]).toFinset.image Prod.fst) fun v => ?_
        simp [mem_image, List.mem_toFinset]
      rw [h1]
      exact (card_image_le.trans (List.toFinset_card_le _)).trans (hW _ (List.getElem_mem i.isLt))
    exact Nat.pow_le_pow_right hm hcard_le
  calc (∑ i : Fin φ.length, Fintype.card ({v : Fin n // ∃ b, (v, b) ∈ φ[i]} → Fin m))
      ≤ ∑ _i : Fin φ.length, m ^ W := sum_le_sum fun i _ => hclause i
    _ = φ.length * m ^ W := by simp

/-- Lower bound on `liftedMonoDim φ m` whenever `φ` contains a nonempty clause. -/
theorem le_liftedMonoDim_of_exists_nonempty {n m : ℕ} {φ : CNF (Fin n)}
    (hc : ∃ c ∈ φ, c ≠ []) :
    m ≤ liftedMonoDim φ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  obtain ⟨c, hc_mem, hc_ne⟩ := hc
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.1 hc_mem
  obtain ⟨l, ls, hcls⟩ := List.exists_cons_of_ne_nil hc_ne
  rw [liftedMonoDim_eq_sum]
  let j : Fin φ.length := ⟨i, hi_lt⟩
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [Fintype.card_fun, Fintype.card_fin]
  have hpos : 1 ≤ Fintype.card {v : Fin n // ∃ pol, (v, pol) ∈ φ[j]} := by
    refine Fintype.card_pos_iff.2 ⟨⟨l.1, l.2, ?_⟩⟩
    change (l.1, l.2) ∈ φ[i]
    rw [hi_eq, hcls]
    exact List.mem_cons_self
  calc m = m ^ 1 := (pow_one m).symm
    _ ≤ m ^ Fintype.card {v : Fin n // ∃ pol, (v, pol) ∈ φ[j]} := Nat.pow_le_pow_right hm hpos

/-- Alice's monotone CSP encoding `u_x`. -/
@[expose] noncomputable def aliceEncode {n : ℕ} (φ : CNF (Fin n)) (m : ℕ)
    (x : Fin n → Fin m) : BitString (liftedMonoDim φ m) :=
  let e := Fintype.equivFin (liftedMonoInput φ m)
  fun idx =>
    let p := e.symm idx
    decide (∀ v, x v.val = p.2 v)

/-- Bob's monotone CSP encoding `v_y`: bit `(i, α)` is `true` iff `φ[i]` holds under `y` at `α`. -/
@[expose] noncomputable def bobEncode {n : ℕ} (φ : CNF (Fin n)) (m : ℕ)
    (y : Fin n → Fin m → Bool) : BitString (liftedMonoDim φ m) :=
  let e := Fintype.equivFin (liftedMonoInput φ m)
  fun idx =>
    let p := e.symm idx
    φ[p.1].eval fun v => if h : ∃ b, (v, b) ∈ φ[p.1] then y v (p.2 ⟨v, h⟩) else false

/-- The canonical monotone Boolean function separating `Set.range (aliceEncode φ m)` (`true`) from
`Set.range (bobEncode φ m)` (`false`) whenever `φ` is unsatisfiable. -/
@[expose] noncomputable def liftedMonoFn {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) :
    BitString (liftedMonoDim φ m) → Bool :=
  fun w => decide (∃ x : Fin n → Fin m, ∀ idx, aliceEncode φ m x idx ≤ w idx)

theorem monotone_liftedMonoFn {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) :
    Monotone (liftedMonoFn φ m) := by
  intro w₁ w₂ hw
  simp only [liftedMonoFn]
  by_cases h : ∃ x, ∀ idx, aliceEncode φ m x idx ≤ w₁ idx
  · rcases h with ⟨x, hx⟩
    have h2 : decide (∃ x, ∀ idx, aliceEncode φ m x idx ≤ w₂ idx) = true :=
      decide_eq_true ⟨x, fun idx => (hx idx).trans (hw idx)⟩
    rw [h2]
    exact Bool.le_true _
  · have h1 : decide (∃ x, ∀ idx, aliceEncode φ m x idx ≤ w₁ idx) = false := decide_eq_false h
    rw [h1]
    exact Bool.false_le _

theorem liftedMonoFn_aliceEncode {n : ℕ} (φ : CNF (Fin n)) (m : ℕ) (x : Fin n → Fin m) :
    liftedMonoFn φ m (aliceEncode φ m x) = true :=
  decide_eq_true ⟨x, fun _ => le_rfl⟩

private theorem cnfSearch_of_alice_le_not_bob {n : ℕ} {φ : CNF (Fin n)} {m : ℕ}
    {x : Fin n → Fin m} {y : Fin n → Fin m → Bool} {idx : Fin (liftedMonoDim φ m)}
    (ha : aliceEncode φ m x idx = true) (hb : bobEncode φ m y idx = false) :
    CnfSearch φ m x y (φ[((Fintype.equivFin (liftedMonoInput φ m)).symm idx).1]) := by
  classical
  let p : liftedMonoInput φ m := (Fintype.equivFin (liftedMonoInput φ m)).symm idx
  let i : Fin φ.length := p.1
  have hax : ∀ v, x v.val = p.2 v := by simpa [aliceEncode] using ha
  have heq : φ[i].eval (fun v => if h : ∃ b, (v, b) ∈ φ[i] then y v (p.2 ⟨v, h⟩) else false) =
      φ[i].eval (ind x y) := by
    refine Clause.eval_congr fun l hl => ?_
    have hex : ∃ b, (l.1, b) ∈ φ[i] := ⟨l.2, hl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), ind_apply, hax ⟨l.1, hex⟩]
  refine ⟨List.getElem_mem i.isLt, ?_⟩
  have hb' : φ[i].eval (fun v => if h : ∃ b, (v, b) ∈ φ[i] then y v (p.2 ⟨v, h⟩) else false) =
      false := by
    simpa [bobEncode, p, i] using hb
  rw [heq] at hb'
  exact hb'

private theorem aliceEncode_eq_of_eq {n : ℕ} {φ : CNF (Fin n)} {m : ℕ}
    (x : Fin n → Fin m) {p₁ p₂ : liftedMonoInput φ m} (h : p₁ = p₂) :
    decide (∀ v, x v.val = p₁.2 v) = decide (∀ v, x v.val = p₂.2 v) := by
  subst h
  rfl

private theorem bobEncode_eq_of_eq {n : ℕ} {φ : CNF (Fin n)} {m : ℕ}
    (y : Fin n → Fin m → Bool) {p₁ p₂ : liftedMonoInput φ m} (h : p₁ = p₂) :
    φ[p₁.1].eval
        (fun v => if h : ∃ b, (v, b) ∈ φ[p₁.1] then y v (p₁.2 ⟨v, h⟩) else false) =
      φ[p₂.1].eval
        (fun v => if h : ∃ b, (v, b) ∈ φ[p₂.1] then y v (p₂.2 ⟨v, h⟩) else false) := by
  subst h
  rfl

theorem liftedMonoFn_bobEncode {n : ℕ} {φ : CNF (Fin n)} (hunsat : ¬ φ.Satisfiable) (m : ℕ)
    (y : Fin n → Fin m → Bool) : liftedMonoFn φ m (bobEncode φ m y) = false := by
  by_contra h
  simp only [liftedMonoFn, Bool.not_eq_false, decide_eq_true_eq] at h
  obtain ⟨x, hx⟩ := h
  refine hunsat ⟨ind x y, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  let e := Fintype.equivFin (liftedMonoInput φ m)
  let idx := e ⟨⟨i, hi⟩, fun v => x v.val⟩
  have hp : e.symm idx = ⟨⟨i, hi⟩, fun v => x v.val⟩ := Equiv.symm_apply_apply e _
  have ha : aliceEncode φ m x idx = true := by
    dsimp only [aliceEncode]
    rw [aliceEncode_eq_of_eq x hp]
    exact decide_eq_true (fun _ => rfl)
  have hb : bobEncode φ m y idx = true := by
    have hle := hx idx
    rw [ha] at hle
    cases hb' : bobEncode φ m y idx
    · rw [hb'] at hle
      exact absurd hle (by decide)
    · rfl
  have heval : φ[i].eval (fun v => if h : ∃ b, (v, b) ∈ φ[i] then y v (x v) else false) =
      true := by
    dsimp only [bobEncode] at hb
    rw [bobEncode_eq_of_eq y hp] at hb
    exact hb
  have heq : φ[i].eval (fun v => if h : ∃ b, (v, b) ∈ φ[i] then y v (x v) else false) =
      φ[i].eval (ind x y) := by
    refine Clause.eval_congr fun l hl => ?_
    have hex : ∃ b, (l.1, b) ∈ φ[i] := ⟨l.2, hl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), ind_apply]
  rw [← heq]
  exact heval

/-! ### Compiling monotone Boolean circuits to depth-`3` `DagProtocol`s -/

section Compilation

private def programLineAt {M : ℕ} :
    ∀ {g : ℕ}, Program Monotone.signature M g → (j : Fin g) → Line Monotone.signature M j.val
  | 0, _, j => Fin.elim0 j
  | g + 1, .gate p line, j =>
    Fin.lastCases (motive := fun x => Line Monotone.signature M x.val)
      (Fin.val_last g ▸ line) (fun j' => programLineAt p j') j

private theorem programLineAt_eval {M : ℕ} :
    ∀ {g : ℕ} (p : Program Monotone.signature M g) (u : Fin M → Bool) (j : Fin g),
      (programLineAt p j).eval Monotone.interpretation u
          (fun i => p.eval Monotone.interpretation u ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) =
        p.eval Monotone.interpretation u j
  | 0, _, _, j => Fin.elim0 j
  | g + 1, .gate p line, u, j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [programLineAt, Fin.lastCases_last]
      rw [Program.eval_gate_last]
      congr 1
      funext i
      exact Program.eval_gate_castSucc p line Monotone.interpretation u ⟨i.val, i.isLt⟩
    · simp only [programLineAt, Fin.lastCases_castSucc, Program.eval_gate_castSucc]
      convert programLineAt_eval p u j' using 2
      · exact Fin.val_castSucc j'
      · funext i
        exact Program.eval_gate_castSucc p line Monotone.interpretation u
          ⟨i.val, Nat.lt_trans i.isLt j'.isLt⟩

private theorem line_eval_eq_of_op {M g : ℕ} (l : Line Monotone.signature M g)
    {op : Monotone.signature.Op} (hop : l.op = op) (u : Fin M → Bool) (v : Fin g → Bool) :
    l.eval Monotone.interpretation u v =
      Monotone.interpretation op (fun k => Wire.elim u v (l.wires (hop ▸ k))) := by
  subst hop
  rfl

variable {n m : ℕ}

private noncomputable def monoCircuitEvalW {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    (u : Fin (liftedMonoDim φ m) → Bool) (j : Fin C.size) :
    Wire (liftedMonoDim φ m) j.val → Bool :=
  Wire.elim u fun i =>
    C.program.eval Monotone.interpretation u ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩

private noncomputable def monoCircuitTgt (φ : CNF (Fin n))
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1) (j : Fin C.size) :
    Wire (liftedMonoDim φ m) j.val → Option (Fin j.val ⊕ Clause (Fin n))
  | .input idx => some (.inr φ[((Fintype.equivFin (liftedMonoInput φ m)).symm idx).1])
  | .gate i => some (.inl i)

private noncomputable def monoCircuitDagProtocol (φ : CNF (Fin n))
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1) :
    DagProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) (Clause (Fin n)) C.size :=
  let stepProto (j : Fin C.size) :
      Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) (Option (Fin j.val ⊕ Clause (Fin n))) :=
    let l := programLineAt C.program j
    let branch :=
      if hand : l.op = .and then
        .bob (fun y => monoCircuitEvalW C (bobEncode φ m y) j (l.wires (hand ▸ (0 : Fin 2))))
          (.output (monoCircuitTgt φ C j (l.wires (hand ▸ (0 : Fin 2)))))
          (.output (monoCircuitTgt φ C j (l.wires (hand ▸ (1 : Fin 2)))))
      else if hor : l.op = .or then
        .alice (fun x => monoCircuitEvalW C (aliceEncode φ m x) j (l.wires (hor ▸ (0 : Fin 2))))
          (.output (monoCircuitTgt φ C j (l.wires (hor ▸ (1 : Fin 2)))))
          (.output (monoCircuitTgt φ C j (l.wires (hor ▸ (0 : Fin 2)))))
      else .output none
    .alice (fun x => C.program.eval Monotone.interpretation (aliceEncode φ m x) j) (.output none)
      (.bob (fun y => !(C.program.eval Monotone.interpretation (bobEncode φ m y) j))
        (.output none) branch)
  let rootNode : Fin C.size ⊕ Clause (Fin n) := match C.outputs 0 with
    | .input idx => .inr φ[((Fintype.equivFin (liftedMonoInput φ m)).symm idx).1]
    | .gate j => .inl j
  ⟨stepProto, rootNode⟩

private theorem monoCircuitDagProtocol_depth_le (φ : CNF (Fin n))
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1) :
    (monoCircuitDagProtocol φ C).depth ≤ 3 := by
  refine Finset.sup_le fun j _ => ?_
  dsimp only [monoCircuitDagProtocol]
  simp only [Protocol.depth_alice, Protocol.depth_output, Protocol.depth_bob]
  split_ifs <;> simp [Protocol.depth]

private theorem monoCircuitDagProtocol_run_ne_none {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    {x : Fin n → Fin m} {y : Fin n → Fin m → Bool} {j : Fin C.size}
    (hne : ((monoCircuitDagProtocol φ C).step j).run x y ≠ none) :
    C.program.eval Monotone.interpretation (aliceEncode φ m x) j = true ∧
      C.program.eval Monotone.interpretation (bobEncode φ m y) j = false := by
  dsimp only [monoCircuitDagProtocol] at hne
  cases ha : C.program.eval Monotone.interpretation (aliceEncode φ m x) j
  · simp [ha] at hne
  · cases hb : C.program.eval Monotone.interpretation (bobEncode φ m y) j
    · exact ⟨rfl, rfl⟩
    · simp [ha, hb] at hne

private theorem monoCircuitDagProtocol_consistent_gate {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    {x : Fin n → Fin m} {y : Fin n → Fin m → Bool} {j : Fin C.size}
    (ha : C.program.eval Monotone.interpretation (aliceEncode φ m x) j = true)
    (hb : C.program.eval Monotone.interpretation (bobEncode φ m y) j = false) :
    (monoCircuitDagProtocol φ C).Consistent (CnfSearch φ m) (.inl j) x y := by
  rw [DagProtocol.consistent_inl]
  dsimp only [monoCircuitDagProtocol]
  simp only [Protocol.run_alice, ha, Bool.cond_true, Protocol.run_bob, hb, Bool.not_false]
  let l := programLineAt C.program j
  have hla := (programLineAt_eval C.program (aliceEncode φ m x) j).trans ha
  have hlb := (programLineAt_eval C.program (bobEncode φ m y) j).trans hb
  have htgt_ne : ∀ w, monoCircuitTgt φ C j w ≠ none := fun w => by
    cases w <;> simp [monoCircuitTgt]
  by_cases hand : l.op = .and
  · rw [dite_eq_left hand]
    simp only [Protocol.run_bob, Protocol.run_output]
    cases monoCircuitEvalW C (bobEncode φ m y) j (l.wires (hand ▸ (0 : Fin 2))) <;> exact htgt_ne _
  · by_cases hor : l.op = .or
    · rw [dite_eq_right hand, dite_eq_left hor]
      simp only [Protocol.run_alice, Protocol.run_output]
      cases monoCircuitEvalW C (aliceEncode φ m x) j (l.wires (hor ▸ (0 : Fin 2))) <;>
        exact htgt_ne _
    · -- A constant gate cannot evaluate to `true` on Alice's input and `false` on Bob's.
      have hconst : ∃ b : Bool, l.op = .const b := by
        cases h : l.op with
        | const b => exact ⟨b, rfl⟩
        | and => exact absurd h hand
        | or => exact absurd h hor
      rcases hconst with ⟨b, hbop⟩
      rw [line_eval_eq_of_op l hbop] at hla hlb
      simp only [Monotone.interpretation] at hla hlb
      rw [hla] at hlb
      exact absurd hlb (by decide)

private theorem monoCircuitDagProtocol_step_wire {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    {x : Fin n → Fin m} {y : Fin n → Fin m → Bool} {j : Fin C.size}
    {s : Fin j.val ⊕ Clause (Fin n)} (w : Wire (liftedMonoDim φ m) j.val)
    (hw : monoCircuitTgt φ C j w = some s)
    (hwa : monoCircuitEvalW C (aliceEncode φ m x) j w = true)
    (hwb : monoCircuitEvalW C (bobEncode φ m y) j w = false) :
    (monoCircuitDagProtocol φ C).Consistent (CnfSearch φ m) (DagProtocol.node j s) x y := by
  cases w with
  | input idx =>
    simp only [monoCircuitTgt, Option.some.injEq] at hw
    subst hw
    exact cnfSearch_of_alice_le_not_bob hwa hwb
  | gate i =>
    simp only [monoCircuitTgt, Option.some.injEq] at hw
    subst hw
    exact monoCircuitDagProtocol_consistent_gate C hwa hwb

private theorem monoCircuitDagProtocol_step_consistent {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    {j : Fin C.size} {x : Fin n → Fin m} {y : Fin n → Fin m → Bool}
    {s : Fin j.val ⊕ Clause (Fin n)}
    (hs : ((monoCircuitDagProtocol φ C).step j).run x y = some s) :
    (monoCircuitDagProtocol φ C).Consistent (CnfSearch φ m) (DagProtocol.node j s) x y := by
  have hne : ((monoCircuitDagProtocol φ C).step j).run x y ≠ none := by
    rw [hs]
    simp
  obtain ⟨ha, hb⟩ := monoCircuitDagProtocol_run_ne_none C hne
  dsimp only [monoCircuitDagProtocol] at hs
  simp only [Protocol.run_alice, ha, Bool.cond_true, Protocol.run_bob, hb, Bool.not_false] at hs
  let l := programLineAt C.program j
  have hla := (programLineAt_eval C.program (aliceEncode φ m x) j).trans ha
  have hlb := (programLineAt_eval C.program (bobEncode φ m y) j).trans hb
  by_cases hand : l.op = .and
  -- `and` gate: Bob routes to whichever input wire evaluates to `false` on `bobEncode φ m y`.
  · rw [dite_eq_left hand] at hs
    rw [line_eval_eq_of_op l hand] at hla hlb
    simp only [Monotone.interpretation, Bool.and_eq_true, Bool.and_eq_false_iff] at hla hlb
    simp only [Protocol.run_bob, Protocol.run_output] at hs
    cases hb0 : monoCircuitEvalW C (bobEncode φ m y) j (l.wires (hand ▸ (0 : Fin 2)))
    · rw [hb0, Bool.cond_false] at hs
      exact monoCircuitDagProtocol_step_wire C _ hs hla.1 hb0
    · have hb0' :
          ¬ monoCircuitEvalW C (bobEncode φ m y) j (l.wires (hand ▸ (0 : Fin 2))) = false := by
        simp [hb0]
      have hb1 : monoCircuitEvalW C (bobEncode φ m y) j (l.wires (hand ▸ (1 : Fin 2))) = false :=
        hlb.resolve_left hb0'
      rw [hb0, Bool.cond_true] at hs
      exact monoCircuitDagProtocol_step_wire C _ hs hla.2 hb1
  · by_cases hor : l.op = .or
    -- `or` gate: Alice routes to whichever input wire evaluates to `true` on `aliceEncode φ m x`.
    · rw [dite_eq_right hand, dite_eq_left hor] at hs
      rw [line_eval_eq_of_op l hor] at hla hlb
      simp only [Monotone.interpretation, Bool.or_eq_true, Bool.or_eq_false_iff] at hla hlb
      simp only [Protocol.run_alice, Protocol.run_output] at hs
      cases ha0 : monoCircuitEvalW C (aliceEncode φ m x) j (l.wires (hor ▸ (0 : Fin 2)))
      · have ha0' :
            ¬ monoCircuitEvalW C (aliceEncode φ m x) j (l.wires (hor ▸ (0 : Fin 2))) = true := by
          simp [ha0]
        have ha1 :
            monoCircuitEvalW C (aliceEncode φ m x) j (l.wires (hor ▸ (1 : Fin 2))) = true :=
          hla.resolve_left ha0'
        rw [ha0, Bool.cond_false] at hs
        exact monoCircuitDagProtocol_step_wire C _ hs ha1 hlb.2
      · rw [ha0, Bool.cond_true] at hs
        exact monoCircuitDagProtocol_step_wire C _ hs ha0 hlb.1
    · rw [dite_eq_right hand, dite_eq_right hor, Protocol.run_output] at hs
      simp at hs

/-- Any monotone Boolean circuit separating Alice's encodings from Bob's encodings compiles to a
depth-`3` `DagProtocol` with `C.size` inner nodes solving `CnfSearch φ m`. -/
theorem exists_dagProtocol_of_monotone_circuit {φ : CNF (Fin n)}
    (C : Circuit Monotone.signature (liftedMonoDim φ m) 1)
    (hU : ∀ x, C.eval Monotone.interpretation (aliceEncode φ m x) 0 = true)
    (hV : ∀ y, C.eval Monotone.interpretation (bobEncode φ m y) 0 = false) :
    ∃ P : DagProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) (Clause (Fin n)) C.size,
      P.depth ≤ 3 ∧ P.Solves (CnfSearch φ m) Set.univ Set.univ := by
  refine ⟨monoCircuitDagProtocol φ C, monoCircuitDagProtocol_depth_le φ C, ?_, ?_⟩
  · intro x _ y _
    have hua := hU x
    have hvb := hV y
    dsimp only [Circuit.eval, Function.comp_apply, Program.trace] at hua hvb
    dsimp only [monoCircuitDagProtocol]
    cases hc : C.outputs 0 with
    | input idx =>
      rw [hc] at hua hvb
      exact cnfSearch_of_alice_le_not_bob hua hvb
    | gate j =>
      rw [hc] at hua hvb
      exact monoCircuitDagProtocol_consistent_gate C hua hvb
  · intro j x _ y _ s hs
    exact monoCircuitDagProtocol_step_consistent C hs

/-- Exponential monotone Boolean circuit size lower bound from Duplicator strategy width. -/
theorem two_pow_lt_monotone_circuit_size_of_duplicatorStrategy {w₀ d cWidth : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (C : Circuit Monotone.signature (liftedMonoDim φ (2 ^ (1000 * Nat.clog 2 n))) 1)
    (hU : ∀ x, C.eval Monotone.interpretation (aliceEncode φ _ x) 0 = true)
    (hV : ∀ y, C.eval Monotone.interpretation (bobEncode φ _ y) 0 = false) :
    2 ^ (Nat.clog 2 n * d) < (C.size * 8 + 1) * 16 := by
  obtain ⟨P, ht, hP⟩ := exists_dagProtocol_of_monotone_circuit C hU hV
  simpa using two_pow_lt_dagProtocol_of_duplicatorStrategy S hn2 hd1 hd hdc hcw hP ht

end Compilation

end Cslib.Communication.Lifting
