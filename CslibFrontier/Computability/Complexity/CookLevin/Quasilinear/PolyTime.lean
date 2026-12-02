/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Clause
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.GateEncoding
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# The clauses of the quasilinear formula in polynomial time

The clause function `Cslib.Complexity.CookLevin.Quasilinear.Layout.clauseAt` computes clause `i`
of the formula from the input `x` and the binary index `i` in polynomial time on multi-tape Turing
machines. The sizes `N = 2 ^ τ`, `MAXI`, `AUX` are numbers of polynomially many bits, written in
binary; the lengths of the lists of gates and literals are polynomial, written in unary. Each
gadget, literal list and family of gates is built by the list combinators of the polynomial-time
calculus, assembled by `fun_prop`, and the gate at the requested position is then read off and
turned into its clause.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.computableInPolyTime_clauseAt`: the clause
  function is polynomial-time.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.computableInPolyTime_addressBits`,
  `Cslib.Complexity.CookLevin.Quasilinear.Layout.computableInPolyTime_variableBits`: the numbers
  of bits of a clause index and of a variable, in unary, are polynomial-time in the input.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.BitonicSort

namespace Layout

/-- The encoding of layouts used to compute their derived parameters: the four parameters in
unary. -/
private enc_structure encLayout : Layout where
  k : encUnary, S : encUnary, n : encUnary, κ : encUnary

-- Keep `fun_prop` and unification from unfolding the definitions that have their own rules.
attribute [local irreducible] encUnary encNat Layout.τ Layout.N Layout.W Layout.I Layout.C
  Layout.RB Layout.P Layout.L Layout.inner Layout.AUX Layout.MAXI Layout.A Layout.G
  BitString.lowBits encGate
  Layout.fieldLits Layout.initLits Layout.finalLits Layout.stepPats Layout.inMoveLits
  Layout.inNextLits Layout.inAtLits Layout.inSymLits Layout.posPairs Layout.keyPairs
  Layout.samePairs Layout.arrAt Layout.pay0 Layout.vRec Layout.vArr Layout.vFlag Layout.vAux
  Layout.expo Layout.offTape Layout.offPos Layout.offIn Layout.two Layout.count eqGadget ltGadget
  addGadget matchGadget tableGadget matchOut eqOut ltOut addOut tableOut

variable {γ : Type} {encIn : γ ↪ List Bool}

/-! ### Rules for `fun_prop`

The goals are certificates of polynomial time of explicit terms, assembled by `fun_prop` from
the rules of the polynomial-time calculus and from the local rules below, one for each
definition of `Layout` and of the gadgets that the proofs treat as a unit. The layout is a
hypothesis `Λ : γ → Layout` computed from the input, and its derived parameters are rules about
`encLayout`. -/

/-- A number computed in unary is computed in binary. -/
private theorem u2b {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime f encIn encNat :=
  unary_to_binary.comp hf

/-- The layers of the sorting network, as a sum over the merge levels. -/
private theorem schedule_eq (τ : ℕ) : schedule τ = (List.range τ).flatMap fun d =>
    ((List.range (d + 1)).reverse.map fun e => (d + 1, e)) := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    rw [schedule, ih, List.range_succ (n := τ), List.flatMap_append]
    simp [List.range_succ]

/-- **The layers of the sorting network** are polynomial-time from their number in unary. -/
private theorem poly_schedule : ComputableInPolyTime schedule encUnary
    (encList (encProd encUnary encUnary)) := by
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range (p.2 + 1)).reverse.map
      fun e => (p.2 + 1, e)) (encProd encUnary encUnary) (encList (encProd encUnary encUnary)) :=
    mapWithInput ((listReverse encUnary).comp (range.comp (unary_succ.comp (snd _ _))))
      ((unary_succ.comp ((snd _ _).comp (fst _ _))).prod (snd _ _))
  have := flatMapWithInput (f := fun _ d => (List.range (d + 1)).reverse.map fun e => (d + 1, e))
    range h2
  simp only [← schedule_eq] at this
  exact this

/-- A bit of a binary number at a binary position is polynomial-time. -/
private theorem poly_testBit {t b : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a => (t a).testBit (b a)) encIn encBool :=
  bne (binary_and' (const 1) (binary_shiftRight' ht hb)) (const 0)

/-- A bit of a binary number at a binary position, as a decision. -/
private theorem poly_testBit_decide {t b : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a => decide ((t a).testBit (b a) = true)) encIn encBool := by
  simpa only [Bool.decide_eq_true] using poly_testBit ht hb

/-- A bit of a word at a binary position, with a default, is polynomial-time. -/
private theorem poly_getD_bits {d : Bool} {l : γ → List Bool}
    {n : γ → ℕ} (hl : ComputableInPolyTime l encIn (encList encBool))
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun a => (l a).getD (n a) d) encIn encBool :=
  listGetD_binary (encA := encBool) (encL := encList encBool) d hl hn

attribute [local fun_prop] u2b poly_schedule poly_testBit poly_testBit_decide poly_getD_bits
  binary_mod' cons' listAppend'

private theorem poly_τ : ComputableInPolyTime Layout.τ encLayout encUnary := by
  unfold Layout.τ; fun_prop

attribute [local fun_prop] poly_τ

private theorem poly_W : ComputableInPolyTime Layout.W encLayout encUnary := by
  unfold Layout.W; fun_prop

attribute [local fun_prop] poly_W

private theorem poly_I : ComputableInPolyTime Layout.I encLayout encUnary := by
  unfold Layout.I; fun_prop

attribute [local fun_prop] poly_I

private theorem poly_C : ComputableInPolyTime Layout.C encLayout encUnary := by
  unfold Layout.C; fun_prop

attribute [local fun_prop] poly_C

private theorem poly_RB : ComputableInPolyTime Layout.RB encLayout encUnary := by
  unfold Layout.RB; fun_prop

private theorem poly_P : ComputableInPolyTime Layout.P encLayout encUnary := by
  unfold Layout.P; fun_prop

private theorem poly_L : ComputableInPolyTime Layout.L encLayout encUnary := by
  unfold Layout.L; fun_prop

private theorem poly_N : ComputableInPolyTime Layout.N encLayout encNat := by
  unfold Layout.N; fun_prop

attribute [local fun_prop] poly_RB poly_P poly_L poly_N

private theorem poly_MAXI : ComputableInPolyTime Layout.MAXI encLayout encNat := by
  unfold Layout.MAXI; fun_prop

private theorem poly_AUX : ComputableInPolyTime Layout.AUX encLayout encNat := by
  unfold Layout.AUX Layout.inner; fun_prop

attribute [local fun_prop] poly_MAXI poly_AUX

/-- The number of fresh variables of a constraint is polynomial-time in unary. -/
private theorem poly_A {Λ : γ → Layout} {R : γ → ℕ}
    (hΛ : ComputableInPolyTime Λ encIn encLayout)
    (hR : ComputableInPolyTime R encIn encUnary) :
    ComputableInPolyTime (fun a => (Λ a).A (R a)) encIn encUnary := by
  unfold Layout.A; fun_prop

/-- The bound on the number of gates of a constraint is polynomial-time in binary. -/
private theorem poly_G {Λ : γ → Layout} {R : γ → ℕ}
    (hΛ : ComputableInPolyTime Λ encIn encLayout)
    (hR : ComputableInPolyTime R encIn encUnary) :
    ComputableInPolyTime (fun a => (Λ a).G (R a)) encIn encNat := by
  have := poly_A hΛ hR
  unfold Layout.G; fun_prop

attribute [local fun_prop] poly_A poly_G

/-- The exponent of a layer is polynomial-time. -/
private theorem poly_expo {Λ : γ → Layout} {ℓ : γ → ℕ}
    (hΛ : ComputableInPolyTime Λ encIn encLayout) (hℓ : ComputableInPolyTime ℓ encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).expo (ℓ a)) encIn encUnary := by
  unfold Layout.expo
  exact (snd encUnary encUnary).comp
    (listGetD_binary (0, 0) (poly_schedule.comp (by fun_prop)) hℓ)

attribute [local fun_prop] poly_expo

/-! ### Literals and gadgets -/

/-- The encoding of a literal. -/
private abbrev encLit : (ℕ × Bool) ↪ List Bool := encProd encNat encBool

variable {Λ : γ → Layout}

/-- **The literals of a field of a record** are polynomial-time. -/
private theorem poly_fieldLits {t off : γ → ℕ} {bs : γ → List Bool}
    (hΛ : ComputableInPolyTime Λ encIn encLayout)
    (ht : ComputableInPolyTime t encIn encNat) (ho : ComputableInPolyTime off encIn encNat)
    (hb : ComputableInPolyTime bs encIn (encList encBool)) :
    ComputableInPolyTime (fun a => (Λ a).fieldLits (t a) (off a) (bs a)) encIn
      (encList encLit) := by
  unfold Layout.fieldLits Layout.vRec
  fun_prop

/-- **The binary digits of a number** are polynomial-time. -/
private theorem poly_digits {w v : γ → ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => BitString.lowBits (w a) (v a)) encIn (encList encBool) := by
  unfold BitString.lowBits
  fun_prop

/-- **The equality gadget** is polynomial-time. -/
private theorem poly_eqGadget {β tt : γ → ℕ} {ps : γ → List (ℕ × ℕ)}
    (hβ : ComputableInPolyTime β encIn encNat) (htt : ComputableInPolyTime tt encIn encNat)
    (hps : ComputableInPolyTime ps encIn (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun a => eqGadget (β a) (tt a) (ps a)) encIn (encList encGate) := by
  unfold eqGadget
  fun_prop

/-- **The comparison gadget** is polynomial-time. -/
private theorem poly_ltGadget {β ff : γ → ℕ} {ps : γ → List (ℕ × ℕ)}
    (hβ : ComputableInPolyTime β encIn encNat) (hff : ComputableInPolyTime ff encIn encNat)
    (hps : ComputableInPolyTime ps encIn (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun a => ltGadget (β a) (ff a) (ps a)) encIn (encList encGate) := by
  unfold ltGadget
  fun_prop

/-- **The increment gadget** is polynomial-time. -/
private theorem poly_addGadget {β tt P Q : γ → ℕ} {ps : γ → List (ℕ × ℕ)}
    (hβ : ComputableInPolyTime β encIn encNat) (htt : ComputableInPolyTime tt encIn encNat)
    (hP : ComputableInPolyTime P encIn encNat) (hQ : ComputableInPolyTime Q encIn encNat)
    (hps : ComputableInPolyTime ps encIn (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun a => addGadget (β a) (tt a) (P a) (Q a) (ps a)) encIn
      (encList encGate) := by
  unfold addGadget
  fun_prop

/-- **The match gadget** is polynomial-time. -/
private theorem poly_matchGadget {β tt : γ → ℕ} {lits : γ → List (ℕ × Bool)}
    (hβ : ComputableInPolyTime β encIn encNat) (htt : ComputableInPolyTime tt encIn encNat)
    (hl : ComputableInPolyTime lits encIn (encList encLit)) :
    ComputableInPolyTime (fun a => matchGadget (β a) (tt a) (lits a)) encIn
      (encList encGate) := by
  unfold matchGadget
  fun_prop

/-- **The variable holding a bit of an array of a sorting network** is polynomial-time. -/
private theorem poly_arrAt {j ℓ w b : γ → ℕ} (hΛ : ComputableInPolyTime Λ encIn encLayout)
    (hj : ComputableInPolyTime j encIn encNat) (hℓ : ComputableInPolyTime ℓ encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).arrAt (j a) (ℓ a) (w a) (b a)) encIn encNat := by
  unfold Layout.arrAt Layout.pay0 Layout.vArr Layout.vRec Layout.vTT Layout.vFF Layout.offPos
    Layout.offTape
  fun_prop

attribute [local fun_prop] poly_fieldLits poly_digits poly_eqGadget poly_ltGadget poly_addGadget
  poly_matchGadget poly_arrAt

/-- **The match against a table of patterns** is polynomial-time. -/
private theorem poly_tableGadget {β tt ff w : γ → ℕ} {pats : γ → List (List (ℕ × Bool))}
    (hβ : ComputableInPolyTime β encIn encNat) (htt : ComputableInPolyTime tt encIn encNat)
    (hff : ComputableInPolyTime ff encIn encNat) (hw : ComputableInPolyTime w encIn encNat)
    (hl : ComputableInPolyTime pats encIn (encList (encList encLit))) :
    ComputableInPolyTime (fun a => tableGadget (β a) (tt a) (ff a) (w a) (pats a)) encIn
      (encList encGate) := by
  unfold tableGadget matchOut
  fun_prop

attribute [local fun_prop] poly_tableGadget

/-! ### Helper identities -/

/-- The two bits of a move, by its code. -/
private theorem two_moveBit (m : ℕ) :
    Layout.two (moveBit (moveCode m)) = [decide (m = 1), decide (m = 2)] := by
  unfold Layout.two Layout.moveCode
  split_ifs with h1 h2 <;> simp [moveBit] <;> omega

/-- The input head after a move, by the code of the move. -/
private theorem moveIn_moveCode (n z m : ℕ) : StepRecord.moveIn n z (Layout.moveCode m) =
    if m = 1 then min (n + 1) (z + 1)
      else if m = 2 then min (n + 1) (z - 1) else min (n + 1) z := by
  unfold StepRecord.moveIn Layout.moveCode
  split_ifs with h1 h2 <;> simp <;> omega

/-- The two bits of the symbol under the input head, by lookups. -/
private theorem two_symBit_inSym (x : List Bool) (z : ℕ) :
    Layout.two (symBit (StepRecord.inSym x z)) =
      [if z = 0 then false else (!x.getD (z - 1) false && !x.getD (z - 1) true),
        if z = 0 then false else (x.getD (z - 1) false && x.getD (z - 1) true)] := by
  unfold Layout.two StepRecord.inSym
  by_cases hz : z = 0
  · simp [hz, symBit]
  · simp only [hz, List.getD_eq_getElem?_getD]
    rcases h : x[z - 1]? with _ | _ | _ <;> simp [symBit]

/-! ### Literal lists -/

/-- **The literals of the first record** are polynomial-time. -/
private theorem poly_initLits (D : MachineData) (hΛ : ComputableInPolyTime Λ encIn encLayout) :
    ComputableInPolyTime (fun a => (Λ a).initLits D) encIn (encList encLit) := by
  unfold Layout.initLits Layout.offIn Layout.offPos Layout.two
  fun_prop

/-- **The literals of the last record** are polynomial-time. -/
private theorem poly_finalLits (D : MachineData) (hΛ : ComputableInPolyTime Λ encIn encLayout) :
    ComputableInPolyTime (fun a => (Λ a).finalLits D) encIn (encList encLit) := by
  unfold Layout.finalLits Layout.two
  fun_prop

/-- **The patterns of the finite parts of two records** are polynomial-time. -/
private theorem poly_stepPats (D : MachineData) (hΛ : ComputableInPolyTime Λ encIn encLayout)
    {t : γ → ℕ} (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).stepPats D (t a)) encIn (encList (encList encLit)) := by
  unfold Layout.stepPats Layout.vRec
  fun_prop

/-- **The literals of the antecedent of an input-head move** are polynomial-time. -/
private theorem poly_inMoveLits (hΛ : ComputableInPolyTime Λ encIn encLayout) {t z m : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encNat) (hz : ComputableInPolyTime z encIn encNat)
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).inMoveLits (t a) (z a) (m a)) encIn
      (encList encLit) := by
  unfold Layout.inMoveLits Layout.offIn
  simp only [two_moveBit]
  fun_prop

/-- **The literals of the consequent of an input-head move** are polynomial-time. -/
private theorem poly_inNextLits (hΛ : ComputableInPolyTime Λ encIn encLayout) {t z m : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encNat) (hz : ComputableInPolyTime z encIn encNat)
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).inNextLits (t a) (z a) (m a)) encIn
      (encList encLit) := by
  unfold Layout.inNextLits Layout.offIn
  simp only [moveIn_moveCode]
  fun_prop

/-- **The literals of the input head at a position** are polynomial-time. -/
private theorem poly_inAtLits (hΛ : ComputableInPolyTime Λ encIn encLayout) {t z : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encNat) (hz : ComputableInPolyTime z encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).inAtLits (t a) (z a)) encIn (encList encLit) := by
  unfold Layout.inAtLits Layout.offIn
  fun_prop

/-- **The literals of the symbol under the input head** are polynomial-time. -/
private theorem poly_inSymLits (hΛ : ComputableInPolyTime Λ encIn encLayout)
    {x : γ → List Bool} {t z : γ → ℕ}
    (hx : ComputableInPolyTime x encIn (encList encBool))
    (ht : ComputableInPolyTime t encIn encNat) (hz : ComputableInPolyTime z encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).inSymLits (x a) (t a) (z a)) encIn
      (encList encLit) := by
  have e : (fun a => (Λ a).inSymLits (x a) (t a) (z a)) = fun a => (Λ a).fieldLits (t a) (Λ a).S
      [if z a = 0 then false else (!(x a).getD (z a - 1) false && !(x a).getD (z a - 1) true),
        if z a = 0 then false else ((x a).getD (z a - 1) false && (x a).getD (z a - 1) true)] := by
    funext a
    unfold Layout.inSymLits
    rw [two_symBit_inSym]
  rw [e]
  fun_prop

/-- **The pairs of the positions of a work head in two records** are polynomial-time. -/
private theorem poly_posPairs (hΛ : ComputableInPolyTime Λ encIn encLayout) {t j : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encNat) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).posPairs (t a) (j a)) encIn
      (encList (encProd encNat encNat)) := by
  unfold Layout.posPairs Layout.vRec Layout.offPos
  fun_prop

/-- **The pairs of the keys of two sorted positions** are polynomial-time. -/
private theorem poly_keyPairs (hΛ : ComputableInPolyTime Λ encIn encLayout) {j u : γ → ℕ}
    (hj : ComputableInPolyTime j encIn encNat) (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).keyPairs (j a) (u a)) encIn
      (encList (encProd encNat encNat)) := by
  unfold Layout.keyPairs
  fun_prop

/-- **The pairs of the positions of two sorted positions** are polynomial-time. -/
private theorem poly_samePairs (hΛ : ComputableInPolyTime Λ encIn encLayout) {j u : γ → ℕ}
    (hj : ComputableInPolyTime j encIn encNat) (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).samePairs (j a) (u a)) encIn
      (encList (encProd encNat encNat)) := by
  unfold Layout.samePairs
  fun_prop


attribute [local fun_prop] poly_initLits poly_finalLits poly_stepPats poly_inMoveLits
  poly_inNextLits poly_inAtLits poly_inSymLits poly_posPairs poly_keyPairs poly_samePairs

/-! ### The constraints -/

variable {x : γ → List Bool} {inst : γ → ℕ}

/-- **A fresh variable of a constraint** is polynomial-time. -/
private theorem poly_vAux {R : ℕ} {i : γ → ℕ} (hΛ : ComputableInPolyTime Λ encIn encLayout)
    (hi : ComputableInPolyTime i encIn encNat)
    (hinst : ComputableInPolyTime inst encIn encNat) (fam : Family) :
    ComputableInPolyTime (fun a => (Λ a).vAux R fam (inst a) (i a)) encIn encNat := by
  unfold Layout.vAux
  simp only [Family.index]
  cases fam <;> fun_prop

attribute [local fun_prop] poly_vAux

/-- **The gates defining the fresh variables of a constraint of a family** are polynomial-time. -/
private theorem poly_famDefs (D : MachineData) (hΛ : ComputableInPolyTime Λ encIn encLayout)
    (hx : ComputableInPolyTime x encIn (encList encBool))
    (hinst : ComputableInPolyTime inst encIn encNat) (fam : Family) :
    ComputableInPolyTime (fun a => (Λ a).famDefs D (x a) fam (inst a)) encIn
      (encList encGate) := by
  cases fam <;>
  · unfold Layout.famDefs
    simp only [Layout.vFF, Layout.vTT, Layout.vRec, Layout.offTape]
    fun_prop

/-- **The switch of a layer of a sorting network** is polynomial-time, for a position given by
its tape, layer, position and bit. -/
private theorem poly_switchGates {j ℓ w b : γ → ℕ}
    (hΛ : ComputableInPolyTime Λ encIn encLayout)
    (hj : ComputableInPolyTime j encIn encNat) (hℓ : ComputableInPolyTime ℓ encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a => [(⟨.mux, (Λ a).arrAt (j a) (ℓ a + 1) (w a) (b a),
      (Λ a).arrAt (j a) (ℓ a) (partner ((Λ a).expo (ℓ a)) (w a)) (b a),
      (Λ a).arrAt (j a) (ℓ a) (w a) (b a),
      (Λ a).vFlag (j a) (ℓ a) (low ((Λ a).expo (ℓ a)) (w a))⟩ : Gate)]) encIn
      (encList encGate) := by
  unfold partner low Layout.vFlag
  fun_prop

/-- **The assertion gates of a constraint of a family** are polynomial-time. -/
private theorem poly_famCons (D : MachineData) (hΛ : ComputableInPolyTime Λ encIn encLayout)
    (hx : ComputableInPolyTime x encIn (encList encBool))
    (hinst : ComputableInPolyTime inst encIn encNat) (fam : Family) :
    ComputableInPolyTime (fun a => (Λ a).famCons D (x a) fam (inst a)) encIn
      (encList encGate) := by
  cases fam
  case switch =>
    unfold Layout.famCons
    exact poly_switchGates hΛ (j := fun a => inst a / (Λ a).P / (Λ a).N / (Λ a).L)
      (ℓ := fun a => inst a / (Λ a).P / (Λ a).N % (Λ a).L)
      (w := fun a => inst a / (Λ a).P % (Λ a).N) (b := fun a => inst a % (Λ a).P)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  all_goals
    unfold Layout.famCons
    simp only [Layout.vFF, Layout.vTT, matchOut, tableOut, addOut, eqOut, ltOut]
    fun_prop

attribute [local fun_prop] poly_famDefs poly_famCons

/-- **All gates of a constraint** are polynomial-time. -/
private theorem poly_famGates (D : MachineData) (hΛ : ComputableInPolyTime Λ encIn encLayout)
    (hx : ComputableInPolyTime x encIn (encList encBool)) {fam : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn encNat)
    (hinst : ComputableInPolyTime inst encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).famGatesAt D (x a) (fam a) (inst a)) encIn
      (encList encGate) := by
  unfold Layout.famGatesAt Layout.famDefsAt Layout.famConsAt Family.all
  simp only [List.map_cons, List.map_nil]
  exact listAppend' (listGetD_binary (encL := encList (encList encGate)) [] (by fun_prop) hfam)
    (listGetD_binary (encL := encList (encList encGate)) [] (by fun_prop) hfam)

/-- **The clause of a gate** is polynomial-time. -/
private theorem poly_clause {g : γ → Gate} {s : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGate)
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun a => (g a).clause (s a)) encIn (encList encLit) := by
  have h1 : ComputableInPolyTime (fun a => (g a).op) encIn encGateOp := encGate_op_polyTime hg
  have hi : ComputableInPolyTime (fun a => (g a).op.index) encIn encUnary :=
    h1.of_enc_eq fun a => rfl
  have hop : ∀ o : Gate.Op, ComputableInPolyTime (fun a => decide ((g a).op = o)) encIn encBool :=
    fun o => by
      have := hi.decide_eq' (const o.index)
      simpa only [Gate.Op.index_injective.eq_iff] using this
  have c0 := hop .and
  have c1 := hop .or
  have c2 := hop .xor
  have c3 := hop .xnor
  have c4 := hop .not
  have c5 := hop .mux
  have c6 := hop .assert
  have s0 : ComputableInPolyTime (fun a => decide (s a = 0)) encIn encBool :=
    hs.decide_eq' (const 0)
  have s1 : ComputableInPolyTime (fun a => decide (s a = 1)) encIn encBool :=
    hs.decide_eq' (const 1)
  have s2 : ComputableInPolyTime (fun a => decide (s a = 2)) encIn encBool :=
    hs.decide_eq' (const 2)
  have h2 := encGate_out_polyTime hg
  have h3 := encGate_a_polyTime hg
  have h4 := encGate_b_polyTime hg
  have h5 := encGate_c_polyTime hg
  unfold Gate.clause
  dsimp only
  fun_prop

/-- **The number of constraints of a family number** is polynomial-time. -/
private theorem poly_countAt (hΛ : ComputableInPolyTime Λ encIn encLayout) {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).countAt (n a)) encIn encNat := by
  have e : (fun a => (Λ a).countAt (n a)) = fun a => [1, 1, 1, (Λ a).N - 1,
      ((Λ a).N - 1) * (Λ a).I * 3, (Λ a).N * (Λ a).I, ((Λ a).N - 1) * (Λ a).k,
      (Λ a).k * (Λ a).L * (Λ a).N * (Λ a).P, (Λ a).k * (Λ a).N].getD (n a) 0 :=
    funext fun a => Layout.countAt_eq_getD _ _
  rw [e]
  refine listGetD_binary (encL := encList encNat) 0 ?_ hn
  fun_prop

/-- **The clause of the formula** is polynomial-time, for a layout computed from the input. -/
private theorem poly_clauseAt (D : MachineData) (hΛ : ComputableInPolyTime Λ encIn encLayout)
    (hx : ComputableInPolyTime x encIn (encList encBool)) {i : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun a => (Λ a).clauseAt D (x a) (i a)) encIn (encList encLit) := by
  have hF : ComputableInPolyTime (fun a => (Λ a).famGatesAt D (x a)
      (i a / 4 / (Λ a).G D.pairs.length / (Λ a).MAXI)
      (i a / 4 / (Λ a).G D.pairs.length % (Λ a).MAXI)) encIn (encList encGate) :=
    poly_famGates D hΛ hx (by fun_prop) (by fun_prop)
  have hC : ComputableInPolyTime (fun a => (Λ a).countAt
      (i a / 4 / (Λ a).G D.pairs.length / (Λ a).MAXI)) encIn encNat :=
    poly_countAt hΛ (by fun_prop)
  unfold Layout.clauseAt
  refine ite_decide ?_ ?_ ?_
  · fun_prop
  · exact poly_clause (listGetD_binary (encL := encList encGate) _ hF (by fun_prop))
      (by fun_prop)
  · exact const _

/-- **The number of bits of a clause index** is polynomial-time, for a layout computed from the
input. -/
private theorem poly_addressBits (hΛ : ComputableInPolyTime Λ encIn encLayout) (R : ℕ) :
    ComputableInPolyTime (fun a => (Λ a).addressBits R) encIn encUnary := by
  unfold Layout.addressBits
  refine comp' binary_clog_two ?_
  fun_prop

/-- **The number of bits of a variable** is polynomial-time, for a layout computed from the
input. -/
private theorem poly_variableBits (hΛ : ComputableInPolyTime Λ encIn encLayout) (R : ℕ) :
    ComputableInPolyTime (fun a => (Λ a).variableBits R) encIn encUnary := by
  unfold Layout.variableBits
  refine comp' binary_clog_two ?_
  fun_prop

/-- The layout of the input is polynomial-time. -/
private theorem poly_layout (k S κ : ℕ) :
    ComputableInPolyTime (fun x : List Bool => Layout.mk k S x.length κ) encBits encLayout := by
  fun_prop

/-- **Clause `i` of the quasilinear formula is polynomial-time.** On the input word `x` and the
binary index `i` the machine writes the clause as a list of pairs of a binary variable and its
sign, in time polynomial in the length of `x` and of the binary encoding of `i`. -/
theorem computableInPolyTime_clauseAt (k S κ : ℕ) (D : MachineData) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × ℕ => (Layout.mk k S p.1.length κ).clauseAt D p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat)
      (Cslib.Logic.PL.encClause Turing.MultiTapeTM.encNat) :=
  poly_clauseAt D ((poly_layout k S κ).comp (fst _ _)) (bitsToList.comp (fst _ _)) (snd _ _)

/-- **The number of bits of a clause index is polynomial-time in the input**, in unary. -/
theorem computableInPolyTime_addressBits (k S κ R : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : List Bool => (Layout.mk k S x.length κ).addressBits R)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
  poly_addressBits (poly_layout k S κ) R

/-- **The number of bits of a variable is polynomial-time in the input**, in unary. -/
theorem computableInPolyTime_variableBits (k S κ R : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : List Bool => (Layout.mk k S x.length κ).variableBits R)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
  poly_variableBits (poly_layout k S κ) R

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
