/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Complexity.Classes.EXP.SuccinctTableau
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Computability.Language
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.Data.List.GetD

/-!
# The canonical assignment of the succinct tableau of a problem in `EXP`

Let `E` be the succinct tableau of a problem `A ∈ EXP` (`Cslib.Complexity.ExpTableau`). The
**canonical assignment** of the instance `a` gives every label the value of its wire in the tableau
of the machine on the canonical input `delimit (enc a) ++ 1 ^ (2 ^ f |enc a|)`. It satisfies the
succinct tableau formula when `a ∈ A`.

For a problem of bit strings, this assignment, as a language of pairs of an instance and the bits
of a label, is again in `EXP`: write the canonical input, which has exponential length, and then
evaluate the tableau on it in time polynomial in that length. Hence, if every problem in `EXP` is in
`P/poly`, then circuits of size polynomial in `|a|` compute satisfying assignments of the formula:
hardwire `delimit a` into a circuit for the assignment language. So `a ∈ A` exactly when the formula
of the decoder circuit has a satisfying assignment computed by a circuit of that size.

This is the circuit step of Meyer's theorem, that `EXP ⊆ P/poly` implies `EXP = Σ₂ᵖ`
[Arora and Barak, Theorem 6.14, web draft 2007-01-08][AroraBarak07], proved in
`CslibFrontier.Computability.Complexity.Classes.PH.Meyer`. The circuits compute the variables of
the succinct tableau formula of a multi-tape machine on a padded input, a formula of exponential
length as in the tableau reduction of
[Babai, Fortnow and Lund, §4.2, Proposition 4.2][BabaiFortnowLund1991]; guessing a small circuit
for its satisfying assignment is the step used in
[Williams, proof of Theorem 6.1, p. 20][Williams2010].

## Main definitions

* `Cslib.Complexity.ExpTableau.assignment`: the canonical assignment of an instance.
* `Cslib.Complexity.ExpTableau.assignmentLanguage`: the language of the canonical assignments.

## Main results

* `Cslib.Complexity.ExpTableau.eval_succinctCNF_assignment`: the canonical assignment of an
  instance in `A` satisfies its succinct tableau formula.
* `Cslib.Complexity.ExpTableau.assignmentLanguage_mem_EXP`: the assignment language is in `EXP`.
* `Cslib.Complexity.ExpTableau.exists_polynomial_mem_iff_exists_circuit`: if `EXP ⊆ P/poly`, then
  `a ∈ A` exactly when the formula of a decoder circuit of `a` has a satisfying assignment computed
  by a circuit of size polynomial in `|a|`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, 2007 web draft][AroraBarak07]
* [L. Babai, L. Fortnow, C. Lund, *Non-deterministic exponential time has two-prover interactive
  protocols*][BabaiFortnowLund1991]
* [R. Williams, *Improving exhaustive search implies superpolynomial lower bounds*][Williams2010]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime

/-! ### The wire of a label in polynomial time -/

section Wire

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State] {β : Type}
  {encIn : β ↪ List Bool}

omit [DecidableEq State] in
/-- The wire of a fixed position `l`, in block `t` and column `c`, is computable in polynomial time
from `n`, `T`, `t` and `c` in binary. -/
private theorem computableInPolyTime_wire (l : Tableau.Loc k State) {n T t c : β → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hT : ComputableInPolyTime T encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun b => Tableau.wire (n b) (T b) (t b) l (c b)) encIn encNat := by
  have hcols : ComputableInPolyTime (fun b => Tableau.numCols (T b)) encIn encNat :=
    binary_add' (binary_mul' (const 2) hT) (const 1)
  have hglob : ComputableInPolyTime (fun b => Tableau.globStart k (T b)) encIn encNat :=
    binary_mul' hcols (const (Tableau.scanWidth k))
  have hgf : ComputableInPolyTime (fun b => Tableau.gfStart k State (T b)) encIn encNat :=
    binary_add' hglob (const (Tableau.globWidth k State))
  have hcol : ComputableInPolyTime (fun b => Tableau.colStart k State (T b)) encIn encNat :=
    binary_add' hgf (const (Tableau.gfWidth State))
  have hblock : ComputableInPolyTime (fun b => Tableau.blockSize k State (T b)) encIn encNat :=
    binary_add' hcol (binary_mul' hcols (const (Tableau.colWidth k)))
  have hoff : ComputableInPolyTime (fun b => l.offset (T b) (c b)) encIn encNat := by
    cases l with
    | scan l => exact binary_add' (binary_mul' hc (const (Tableau.scanWidth k))) (const l.idx)
    | glob l => exact binary_add' hglob (const l.idx)
    | gf f b j => exact binary_add' hgf (const (Tableau.gadgetIdx f.idx b j))
    | col f b j =>
      exact binary_add' (binary_add' hcol (binary_mul' hc (const (Tableau.colWidth k))))
        (const (Tableau.gadgetIdx f.idx b j))
  exact binary_add' (binary_add' (binary_add' hn (const 2)) (binary_mul' ht hblock)) hoff

omit [DecidableEq State] in
/-- The wire of a label (`Cslib.Circuits.Boolean.Tableau.wireOf`) is computable in polynomial time
from `n`, `T` and the label in binary: the fields of the label are read by divisions, its position
from the finite table of slots, and its wire by arithmetic. -/
private theorem computableInPolyTime_wireOf {n T lab : β → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hT : ComputableInPolyTime T encIn encNat)
    (hlab : ComputableInPolyTime lab encIn encNat) :
    ComputableInPolyTime (fun b => Tableau.wireOf (k := k) (State := State) (n b) (T b) (lab b))
      encIn encNat := by
  classical
  have hq : ComputableInPolyTime (fun b => lab b / 4) encIn encNat := binary_div' hlab (const 4)
  have htag : ComputableInPolyTime (fun b => lab b % 4) encIn encNat := binary_mod' hlab (const 4)
  have hhi : ComputableInPolyTime (fun b => lab b / 4 / 2 ^ Tableau.slotBits k State)
      encIn encNat := binary_div' hq (const _)
  have hslot : ComputableInPolyTime (fun b => lab b / 4 % 2 ^ Tableau.slotBits k State)
      encIn encNat := binary_mod' hq (const _)
  have hcb : ComputableInPolyTime (fun b => 2 ^ Tableau.colBits (T b)) encIn encNat :=
    binary_two_pow.comp (binary_size.comp (binary_mul' (const 2) hT))
  -- the position with the slot of the label, from the table of the slots
  have hloc : ComputableInPolyTime (fun b => Tableau.Loc.ofSlot (k := k) (State := State)
      (lab b / 4 % 2 ^ Tableau.slotBits k State)) encIn
      (encFinite (Option (Tableau.Loc k State))) := by
    refine (listGetD_binary (encA := encFinite (Option (Tableau.Loc k State)))
      (encL := encList (encFinite (Option (Tableau.Loc k State)))) none
      (const ((List.range (2 ^ Tableau.slotBits k State)).map
        (Tableau.Loc.ofSlot (k := k) (State := State)))) hslot).of_enc_eq
      fun b => congrArg _ ?_
    rw [List.getD_eq_getElem _ _ (by simpa using Nat.mod_lt _ (Nat.two_pow_pos _)),
      List.getElem_map, List.getElem_range]
  -- the wire of that position, by cases on the finitely many positions
  have hwire := finite_cases (branch := fun (o : Option (Tableau.Loc k State)) b =>
      o.elim (n b) fun l => Tableau.wire (n b) (T b)
        (lab b / 4 / 2 ^ Tableau.slotBits k State / 2 ^ Tableau.colBits (T b)) l
        (lab b / 4 / 2 ^ Tableau.slotBits k State % 2 ^ Tableau.colBits (T b))) hloc fun o => by
    cases o with
    | none => exact hn
    | some l => exact computableInPolyTime_wire l hn hT (binary_div' hhi hcb) (binary_mod' hhi hcb)
  refine (ComputableInPolyTime.ite (htag.decide_eq' (const 0)) (binary_add' hn hq)
    (ComputableInPolyTime.ite (htag.decide_eq' (const 1)) hq hwire)).of_enc_eq
      fun b => congrArg _ ?_
  simp only [Tableau.wireOf, decide_eq_true_eq]
  split_ifs <;> try rfl
  cases Tableau.Loc.ofSlot (k := k) (State := State) (lab b / 4 % 2 ^ Tableau.slotBits k State) <;>
    rfl

/-- The pairs `(y, v)` such that, in the tableau of `tm` for `timeBound C d |y|` steps on the input
`y`, the wire of the label read little-endian from `v` is true form a problem in `P`: the gate list
is written from `|y|` (`Cslib.Complexity.CircuitValue.computableInPolyTime_tableauCode`), evaluated
on `y` and read at that wire. -/
private theorem setOf_val_wireOf_mem_P (tm : MultiTapeTM k Bool State) (C d : ℕ) :
    {p : List Bool × List Bool | Tableau.val tm (CircuitValue.timeBound C d p.1.length) p.1
      (Tableau.wireOf (k := k) (State := State) p.1.length
        (CircuitValue.timeBound C d p.1.length) (ofBits p.2)) = true} ∈
      P (encProd encBits encBits) := by
  have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
      (encProd encBits encBits) encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
      (encProd encBits encBits) encNat := unary_to_binary.comp hlen
  have hT : ComputableInPolyTime
      (fun p : List Bool × List Bool => CircuitValue.timeBound C d p.1.length)
      (encProd encBits encBits) encNat :=
    binary_add' (binary_add' (binary_mul' (const C) (binary_pow' (binary_add' hn (const 1))
      (const d))) hn) (const 1)
  have hwire := computableInPolyTime_wireOf (k := k) (State := State) hn hT
    (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd encBits encBits))
  -- the gate list of the tableau on inputs of length `|y|`
  have hgates : ComputableInPolyTime (fun p : List Bool × List Bool =>
      Tableau.gates tm p.1.length (CircuitValue.timeBound C d p.1.length))
      (encProd encBits encBits) (encList encGate) :=
    ((CircuitValue.computableInPolyTime_tableauCode tm C d).comp hlen).fst'.of_enc_eq fun p =>
      congrArg (encList encGate) (congrArg Prod.fst (Tableau.code_circuit tm p.1.length _)).symm
  exact ⟨_, computableInPolyTime_evalOutput (ComputableInPolyTime.fst encBits encBits) hgates
    hwire, fun _ => Iff.rfl⟩

end Wire

/-! ### The canonical assignment -/

namespace ExpTableau

/-- **The canonical assignment** of the succinct tableau formula of an instance `a`: each label
takes the value of its wire (`Cslib.Circuits.Boolean.Tableau.wireOf`) in the tableau of `E.tm` on
the canonical input `delimit (enc a) ++ 1 ^ (2 ^ E.f |enc a|)`. -/
@[expose] noncomputable def assignment {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (E : ExpTableau enc A) (a : α) (lab : ℕ) : Bool :=
  Tableau.val E.tm (E.T a) (delimit (enc a) ++ List.replicate (2 ^ E.f (enc a).length) true)
    (Tableau.wireOf (k := E.k) (State := E.State) (E.n a) (E.T a) lab)

/-- **The canonical assignment satisfies the succinct tableau formula** of an instance in `A`. -/
theorem eval_succinctCNF_assignment {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (E : ExpTableau enc A) {a : α} (ha : a ∈ A) :
    (Tableau.succinctCNF E.tm (delimit (enc a)) (E.n a) (E.T a)).eval (E.assignment a) = true :=
  Tableau.eval_succinctCNF_val E.tm (E.n_lt a)
    (by rw [E.n_eq, List.length_append, List.length_replicate]) (List.prefix_append _ _)
    (E.accepts a ha)

variable {A : Set (List Bool)} (E : ExpTableau encBits A)

/-- **The assignment language** of the succinct tableau of a problem of bit strings: the words `w`
such that the canonical assignment of `undelimit w` is true at the label that the bits of
`dropDelimited w` read little-endian. Every word is read through these total functions; on a word
`delimit a ++ v` the instance is `a` and the label is the value of `v`. -/
@[expose] def assignmentLanguage : Language Bool :=
  {w | E.assignment (undelimit w) (ofBits (dropDelimited w)) = true}

/-- **The assignment language is in `EXP`**: pull the problem of reading a wire of the tableau,
which is in `P`, back along the exponential padding of an instance into the canonical input
(`Cslib.Complexity.preimage_pad_prod_id_mem_EXP`). -/
theorem assignmentLanguage_mem_EXP : (E.assignmentLanguage : Set (List Bool)) ∈ EXP encBits := by
  refine PolyTimeReducible.mem_EXP ⟨fun w => (undelimit w, dropDelimited w),
    ComputableInPolyTime.undelimit.prod ComputableInPolyTime.dropDelimited, fun w => ?_⟩
    (preimage_pad_prod_id_mem_EXP (enc := encBits) (setOf_val_wireOf_mem_P E.tm E.C E.d)
      E.f_polyTime)
  have hn : (delimit (undelimit w)).length + 2 ^ E.f (undelimit w).length = E.n (undelimit w) :=
    (E.n_eq (undelimit w)).symm
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, encBits_apply, List.length_append,
    List.length_replicate, hn, ← E.T_eq]
  rfl

/-- **Polynomial-size witness circuits from `EXP ⊆ P/poly`**, the circuit step of Meyer's theorem
(`Cslib.Complexity.EXP_eq_SigmaP_two_of_EXP_subset_PPoly`). If every language in `EXP` is in
`P/poly`, there is a polynomial `p` such that, for every instance `a` and every circuit `c`
decoding the succinct tableau formula of `a` (as in `E.decoder a`), `a ∈ A` exactly when the
formula `Cslib.Circuits.Boolean.SuccinctVerifier.toCNF c` is satisfied by the truth table of a
circuit with at most `p |a|` gates. For `a ∈ A`, such a circuit is a circuit for
`E.assignmentLanguage` with `delimit a` hardwired. -/
theorem exists_polynomial_mem_iff_exists_circuit
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ PPoly) :
    ∃ p : Polynomial ℕ, ∀ (a : List Bool)
      (c : Circuit signature (Tableau.clauseBits E.k E.State (E.T a))
        (3 * (Tableau.labelBits E.k E.State (E.T a) + 1))),
      (∀ idx < 2 ^ Tableau.clauseBits E.k E.State (E.T a),
        List.ofFn (c.eval interpretation fun i => idx.testBit i) =
          (Tableau.clauseAt E.tm (delimit a) (E.n a) (E.T a) idx).flatMap
            (Tableau.Decoder.litBits (Tableau.labelBits E.k E.State (E.T a)))) →
      (a ∈ A ↔ ∃ W : Circuit signature (Tableau.labelBits E.k E.State (E.T a)) 1,
        W.size ≤ p.eval a.length ∧
          (SuccinctVerifier.toCNF c).eval (fun v => W.eval interpretation v 0) = true) := by
  obtain ⟨C, s, hs, hC⟩ := mem_PPoly_iff_exists_circuits.1 (h _ E.assignmentLanguage_mem_EXP)
  obtain ⟨c₁, d₁, hs⟩ := polynomiallyBounded_iff_le.1 hs
  obtain ⟨c₂, d₂, hlab⟩ := E.labelBits_polyTime.polyBounded_length.exists_le
  refine ⟨Polynomial.C c₁ * (2 * Polynomial.X + 2 + Polynomial.C c₂ * (Polynomial.X + 1) ^ d₂) ^ d₁
    + 2, fun a c hc => ⟨fun ha => ?_, fun ⟨_, _, hW⟩ => (E.satisfiable_iff a).2
      ((MIP.satisfiable_toCNF_iff_succinctCNF E.tm (E.n_lt a) (E.length_delimit_le a) c hc).1
        ⟨_, hW⟩)⟩⟩
  -- a circuit for the assignment language, on `delimit a` followed by the bits of a label
  obtain ⟨hsize, hcomp⟩ := hC ((delimit a).length + Tableau.labelBits E.k E.State (E.T a))
  generalize C ((delimit a).length + Tableau.labelBits E.k E.State (E.T a)) = D at hsize hcomp
  refine ⟨prefixCircuit (delimit a) D, ?_, ?_⟩
  · have hm : (delimit a).length + Tableau.labelBits E.k E.State (E.T a) + 1 ≤
        2 * a.length + 2 + c₂ * (a.length + 1) ^ d₂ := by
      have := hlab a
      simp only [encUnary_apply, List.length_replicate, encBits_apply] at this
      rw [length_delimit]
      omega
    have := (hsize.trans (hs _)).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hm d₁))
    simp only [size_prefixCircuit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    omega
  · have hW : (fun v => (prefixCircuit (delimit a) D).eval interpretation v 0) =
        fun v => E.assignment a (Nat.ofBits v) := by
      funext v
      rw [Bool.eq_iff_iff, eval_prefixCircuit, congrFun (hcomp _) 0]
      simp only [single, Language.slice_eq_true_iff, List.ofFn_fin_append, List.ofFn_getElem]
      change E.assignment (undelimit (delimit a ++ List.ofFn v))
        (ofBits (dropDelimited (delimit a ++ List.ofFn v))) = true ↔ _
      rw [undelimit_delimit_append, dropDelimited_delimit_append, ofBits_ofFn,
        Cslib.BitString.val_equivFin_eq_ofBits]
    rw [hW]
    exact MIP.eval_toCNF_ofBits_of_eval_succinctCNF E.tm (E.n_lt a) (E.length_delimit_le a) c hc
      (E.eval_succinctCNF_assignment ha)

end ExpTableau

end Cslib.Complexity
