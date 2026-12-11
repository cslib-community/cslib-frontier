/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ProofSystem.Optimal
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import CslibFrontier.Logics.Propositional.ExtendedFrege.Conjectures
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum

/-!
# Frege and Extended Frege as Cook–Reckhow proof systems

Following Cook and Reckhow [CookReckhow1979] and Krajíček [Krajicek2019], this module packages the
Hilbert-style Frege calculus (`Cslib.Logic.PL.Frege.IsProof`) and Extended Frege calculus
(`Cslib.Logic.PL.EF.IsProof`) over `ℕ`-indexed atoms as concrete Cook–Reckhow proof systems
`ProofSystem encCNF UNSAT` (`Cslib.Logic.PL.Frege.proofSystem`, `Cslib.Logic.PL.EF.proofSystem`).

## Encoding and polynomial-time verification

1. **Postfix (RPN) formula encoding** (`Cslib.Logic.PL.encProposition`,
   `Cslib.Logic.PL.propositionDecoder`): a formula `F : Proposition ℕ` is encoded as the framed
   list of its Reverse Polish Notation tokens (`encNat` for atoms, 2-bit tags for `⊥`, `∧`, `∨`,
   `→`). Unlike nested tree framing (which would double bit-length at every level of formula depth),
   RPN keeps encoded bit-length strictly additive across subformulas:
   `F.size ≤ (encProposition F).length ≤ (2 * B + 7) * F.size` whenever every atom `v ∈ F.atoms` has
   `(encNat v).length ≤ B`. A stack machine fold equips `encProposition` with a total
   polynomial-time `Decoder` and polynomial-time constructors and subformula projections.
2. **Refutation certificates** (`Cslib.Logic.PL.RefutationCertificate`,
   `Cslib.Logic.PL.encRefutationCertificate`, `Cslib.Logic.PL.refutationCertificateDecoder`): a
   certificate pairs `formula : CNF ℕ` with `lines : List (Proposition ℕ)`. Polynomial-time Boolean
   checkers decide `Frege.IsProof (formula.map Clause.toFormula) lines ∧ ⊥ ∈ lines` and
   `EF.IsProof (formula.map Clause.toFormula) ⊥ lines ∧ ⊥ ∈ lines` directly on the decoded
   certificate, outputting `formula` when valid and the fixed unsatisfiable CNF `[[]]` otherwise.
3. **Atom compaction**: any `Frege` or `EF` refutation `L` of `φ.map Clause.toFormula` with
   `Frege.proofSize L ≤ S` has at most `S` atom occurrences outside `φ.vars`. Injectively renaming
   non-`φ` atoms above `maxVar(φ)` preserves `Frege.IsProof`, `EF.IsProof`, `⊥ ∈ L`, and
   `Frege.proofSize` while bounding every atom's binary encoding length by
   `(encCNF φ).length + Frege.proofSize L + 1`. Consequently, Cook–Reckhow polynomial boundedness of
   `Frege.proofSystem` and `EF.proofSystem` is equivalent to `Frege.SymbolPolynomiallyBounded` and
   `EF.PolynomiallyBounded`.

## Main definitions

* `Cslib.Logic.PL.encProposition`, `Cslib.Logic.PL.propositionDecoder`: RPN bit-string encoding and
  total polynomial-time decoder for `Proposition ℕ`.
* `Cslib.Logic.PL.RefutationCertificate`, `Cslib.Logic.PL.encRefutationCertificate`,
  `Cslib.Logic.PL.refutationCertificateDecoder`: certificate record, `enc_structure` encoding, and
  total decoder.
* `Cslib.Logic.PL.Frege.proofSystem`, `Cslib.Logic.PL.EF.proofSystem`: Frege and Extended Frege as
  `ProofSystem encCNF UNSAT` [CookReckhow1979].
* `Cslib.Logic.PL.FregeNotSimulatesExtendedFrege`,
  `Cslib.Logic.PL.FregeNotPSimulatesExtendedFrege`: the conjectures that Frege does not simulate
  (or p-simulate) Extended Frege [CookReckhow1979], [Krajicek2019].

## Main results

* `Cslib.Logic.PL.EF.proofSystem_psimulates_frege`: `EF.proofSystem` p-simulates
  `Frege.proofSystem`.
* `Cslib.Logic.PL.Frege.proofSystem_polynomiallyBounded_iff`,
  `Cslib.Logic.PL.EF.proofSystem_polynomiallyBounded_iff`: equivalence between Cook–Reckhow
  polynomial bit-length boundedness and polynomial symbol-size boundedness.
* `Cslib.Complexity.ProofSystem.ef_superpolynomialLowerBound_of_not_exists_isOptimal`,
  `Cslib.Complexity.ProofSystem.frege_superpolynomialSymbolLowerBound_of_not_exists_isOptimal`:
  absence of an optimal proof system for `UNSAT` implies superpolynomial `EF` and `Frege`
  symbol-size lower bounds.
* `Cslib.Logic.PL.FregeNotSimulatesExtendedFrege.not_psimulates`,
  `Cslib.Logic.PL.FregeNotSimulatesExtendedFrege.frege_superpolynomialSymbolLowerBound`:
  separating Frege from Extended Frege rules out p-simulation and implies superpolynomial Frege
  symbol-size lower bounds.

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
* [J. Krajíček, *The Cook-Reckhow definition*][Krajicek2019]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Postfix (RPN) encoding and total decoder for `Proposition ℕ` -/

/-- Connective tags for RPN serialization of `Proposition`. -/
private inductive PropConn : Type
  | falsum
  | and
  | or
  | imp
  deriving DecidableEq

private instance : Fintype PropConn :=
  ⟨{.falsum, .and, .or, .imp}, fun c => by cases c <;> simp⟩

private instance : Finite PropConn := Finite.of_fintype PropConn

private def propConnToSum : PropConn → Bool ⊕ Bool
  | .falsum => .inl false
  | .and => .inl true
  | .or => .inr false
  | .imp => .inr true

private def propConnOfSum : Bool ⊕ Bool → PropConn
  | .inl false => .falsum
  | .inl true => .and
  | .inr false => .or
  | .inr true => .imp

private theorem propConnOfSum_toSum (c : PropConn) : propConnOfSum (propConnToSum c) = c := by
  cases c <;> rfl

private theorem propConnToSum_ofSum (s : Bool ⊕ Bool) : propConnToSum (propConnOfSum s) = s := by
  rcases s with (_ | _) | (_ | _) <;> rfl

private def encPropConn : PropConn ↪ List Bool :=
  ⟨fun c => encSum encBool encBool (propConnToSum c),
    fun a b h => by
      have hs := (encSum encBool encBool).injective h
      rw [← propConnOfSum_toSum a, ← propConnOfSum_toSum b, hs]⟩

private def propConnDecoder : Decoder encPropConn :=
  (Decoder.sum .bool .bool).map propConnOfSum propConnToSum propConnOfSum_toSum
    fun s => by
      change encSum encBool encBool (propConnToSum (propConnOfSum s)) = encSum encBool encBool s
      rw [propConnToSum_ofSum]

/-- Single token in the postfix (RPN) representation of a `Proposition ℕ`. -/
private inductive PropToken : Type
  | atom (v : ℕ)
  | conn (c : PropConn)
  deriving DecidableEq

private def propTokenToSum : PropToken → ℕ ⊕ PropConn
  | .atom v => .inl v
  | .conn c => .inr c

private def propTokenOfSum : ℕ ⊕ PropConn → PropToken
  | .inl v => .atom v
  | .inr c => .conn c

private theorem propTokenOfSum_toSum (t : PropToken) : propTokenOfSum (propTokenToSum t) = t := by
  cases t <;> rfl

private theorem propTokenToSum_ofSum (s : ℕ ⊕ PropConn) :
    propTokenToSum (propTokenOfSum s) = s := by
  cases s <;> rfl

private def encPropToken : PropToken ↪ List Bool :=
  ⟨fun t => encSum encNat encPropConn (propTokenToSum t),
    fun a b h => by
      have hs := (encSum encNat encPropConn).injective h
      rw [← propTokenOfSum_toSum a, ← propTokenOfSum_toSum b, hs]⟩

private def propTokenDecoder : Decoder encPropToken :=
  (Decoder.sum .nat propConnDecoder).map propTokenOfSum propTokenToSum propTokenOfSum_toSum
    fun s => by
      change encSum encNat encPropConn (propTokenToSum (propTokenOfSum s)) =
        encSum encNat encPropConn s
      rw [propTokenToSum_ofSum]

private theorem length_encPropToken_atom (v : ℕ) :
    (encPropToken (.atom v)).length = (encNat v).length + 1 := rfl

private theorem length_encPropToken_conn (c : PropConn) :
    (encPropToken (.conn c)).length = 3 := by
  cases c <;> rfl

private theorem computableInPolyTime_propToken_toSum :
    ComputableInPolyTime propTokenToSum encPropToken (encSum encNat encPropConn) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_propToken_atom :
    ComputableInPolyTime PropToken.atom encNat encPropToken :=
  (sumInl encNat encPropConn).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_propToken_conn :
    ComputableInPolyTime PropToken.conn encPropConn encPropToken :=
  ComputableInPolyTime.of_finite _

/-- Postfix (RPN) token list of a propositional formula. -/
private def toRPN : Proposition ℕ → List PropToken
  | .atom v => [.atom v]
  | .falsum => [.conn .falsum]
  | .and A B => toRPN A ++ toRPN B ++ [.conn .and]
  | .or A B => toRPN A ++ toRPN B ++ [.conn .or]
  | .imp A B => toRPN A ++ toRPN B ++ [.conn .imp]

private theorem length_toRPN (F : Proposition ℕ) : (toRPN F).length = F.size := by
  induction F with
  | atom _ | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [toRPN, Proposition.size, List.length_append, List.length_cons, List.length_nil,
      ihA, ihB]

private def applyConn (c : PropConn) (stk : List (Proposition ℕ)) : List (Proposition ℕ) :=
  match c with
  | .falsum => .falsum :: stk
  | .and =>
    match stk with
    | B :: A :: rest => .and A B :: rest
    | _ => stk
  | .or =>
    match stk with
    | B :: A :: rest => .or A B :: rest
    | _ => stk
  | .imp =>
    match stk with
    | B :: A :: rest => .imp A B :: rest
    | _ => stk

private def evalRPNStep (stk : List (Proposition ℕ)) : PropToken → List (Proposition ℕ)
  | .atom v => .atom v :: stk
  | .conn c => applyConn c stk

private def evalRPNStack (ts : List PropToken) : List (Proposition ℕ) :=
  ts.foldl evalRPNStep []

private def evalRPN (ts : List PropToken) : Proposition ℕ :=
  (evalRPNStack ts).headD .falsum

private theorem foldl_evalRPNStep_toRPN (F : Proposition ℕ) (stk : List (Proposition ℕ)) :
    (toRPN F).foldl evalRPNStep stk = F :: stk := by
  induction F generalizing stk with
  | atom _ | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [toRPN, List.foldl_append, ihA, ihB, List.foldl_cons, List.foldl_nil,
      evalRPNStep, applyConn]

private theorem evalRPN_toRPN (F : Proposition ℕ) : evalRPN (toRPN F) = F := by
  simp only [evalRPN, evalRPNStack, foldl_evalRPNStep_toRPN, List.headD_cons]

private theorem toRPN_injective : Function.Injective toRPN :=
  Function.LeftInverse.injective evalRPN_toRPN

/-- Postfix (Reverse Polish Notation) bit-string encoding of `Proposition ℕ`: each formula is
encoded as the framed list of its RPN tokens, keeping encoded bit-length additive across
subformulas. -/
def encProposition : Proposition ℕ ↪ List Bool :=
  ⟨fun F => encList encPropToken (toRPN F),
    fun _ _ h => toRPN_injective ((encList encPropToken).injective h)⟩

private theorem encProposition_apply (F : Proposition ℕ) :
    encProposition F = encList encPropToken (toRPN F) := rfl

private theorem length_encProposition_conn_singleton (c : PropConn) :
    (encList encPropToken [.conn c]).length = 7 := by
  simp only [encList_cons, encList_nil, List.append_nil, length_delimit, length_encPropToken_conn]

/-- Encoded bit-length of `⊥` under `encProposition`. -/
theorem length_encProposition_falsum :
    (encProposition .falsum).length = 7 :=
  length_encProposition_conn_singleton .falsum

/-- Encoded bit-length of `.atom v` under `encProposition`. -/
theorem length_encProposition_atom (v : ℕ) :
    (encProposition (.atom v)).length = 2 * (encNat v).length + 3 := by
  simp only [encProposition_apply, toRPN, encList_cons, encList_nil, List.append_nil,
    length_delimit, length_encPropToken_atom]
  omega

/-- Encoded bit-length of `A ∧ B` under `encProposition`. -/
theorem length_encProposition_and (A B : Proposition ℕ) :
    (encProposition (.and A B)).length =
      (encProposition A).length + (encProposition B).length + 7 := by
  simp only [encProposition_apply, toRPN, encList_append, List.length_append,
    length_encProposition_conn_singleton]

/-- Encoded bit-length of `A ∨ B` under `encProposition`. -/
theorem length_encProposition_or (A B : Proposition ℕ) :
    (encProposition (.or A B)).length =
      (encProposition A).length + (encProposition B).length + 7 := by
  simp only [encProposition_apply, toRPN, encList_append, List.length_append,
    length_encProposition_conn_singleton]

/-- Encoded bit-length of `A → B` under `encProposition`. -/
theorem length_encProposition_imp (A B : Proposition ℕ) :
    (encProposition (.imp A B)).length =
      (encProposition A).length + (encProposition B).length + 7 := by
  simp only [encProposition_apply, toRPN, encList_append, List.length_append,
    length_encProposition_conn_singleton]

/-- Every proposition has symbol size at most the bit-length of its `encProposition` encoding. -/
theorem Proposition.size_le_length_encProposition (F : Proposition ℕ) :
    F.size ≤ (encProposition F).length := by
  rw [← length_toRPN F, encProposition_apply]
  exact length_le_length_encList encPropToken (toRPN F)

private theorem computableInPolyTime_toRPN :
    ComputableInPolyTime toRPN encProposition (encList encPropToken) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Constructing an atomic proposition from a binary variable index is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_atom :
    ComputableInPolyTime (Proposition.atom (Atom := ℕ)) encNat encProposition :=
  ((cons encPropToken).comp
    (computableInPolyTime_propToken_atom.prod (const []))).of_enc_eq fun _ => rfl

/-- Constructing an atomic proposition from a computed binary variable index is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_atom' {α : Type} {input : α ↪ List Bool}
    {v : α → ℕ} (hv : ComputableInPolyTime v input encNat) :
    ComputableInPolyTime (fun x => Proposition.atom (v x)) input encProposition :=
  Proposition.computableInPolyTime_atom.comp hv

/-- Constructing a conjunction of two propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_and :
    ComputableInPolyTime (fun p : Proposition ℕ × Proposition ℕ => Proposition.and p.1 p.2)
      (encProd encProposition encProposition) encProposition := by
  have hl := computableInPolyTime_toRPN.comp (fst encProposition encProposition)
  have hr := computableInPolyTime_toRPN.comp (snd encProposition encProposition)
  exact (listAppend' (listAppend' hl hr) (const [.conn .and])).of_enc_eq fun _ => rfl

/-- Constructing a conjunction of two computed propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_and' {α : Type} {input : α ↪ List Bool}
    {f g : α → Proposition ℕ}
    (hf : ComputableInPolyTime f input encProposition)
    (hg : ComputableInPolyTime g input encProposition) :
    ComputableInPolyTime (fun x => Proposition.and (f x) (g x)) input encProposition :=
  Proposition.computableInPolyTime_and.comp (hf.prod hg)

/-- Constructing a disjunction of two propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_or :
    ComputableInPolyTime (fun p : Proposition ℕ × Proposition ℕ => Proposition.or p.1 p.2)
      (encProd encProposition encProposition) encProposition := by
  have hl := computableInPolyTime_toRPN.comp (fst encProposition encProposition)
  have hr := computableInPolyTime_toRPN.comp (snd encProposition encProposition)
  exact (listAppend' (listAppend' hl hr) (const [.conn .or])).of_enc_eq fun _ => rfl

/-- Constructing a disjunction of two computed propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_or' {α : Type} {input : α ↪ List Bool}
    {f g : α → Proposition ℕ}
    (hf : ComputableInPolyTime f input encProposition)
    (hg : ComputableInPolyTime g input encProposition) :
    ComputableInPolyTime (fun x => Proposition.or (f x) (g x)) input encProposition :=
  Proposition.computableInPolyTime_or.comp (hf.prod hg)

/-- Constructing an implication of two propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_imp :
    ComputableInPolyTime (fun p : Proposition ℕ × Proposition ℕ => Proposition.imp p.1 p.2)
      (encProd encProposition encProposition) encProposition := by
  have hl := computableInPolyTime_toRPN.comp (fst encProposition encProposition)
  have hr := computableInPolyTime_toRPN.comp (snd encProposition encProposition)
  exact (listAppend' (listAppend' hl hr) (const [.conn .imp])).of_enc_eq fun _ => rfl

/-- Constructing an implication of two computed propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_imp' {α : Type} {input : α ↪ List Bool}
    {f g : α → Proposition ℕ}
    (hf : ComputableInPolyTime f input encProposition)
    (hg : ComputableInPolyTime g input encProposition) :
    ComputableInPolyTime (fun x => Proposition.imp (f x) (g x)) input encProposition :=
  Proposition.computableInPolyTime_imp.comp (hf.prod hg)

private def applyBinaryStack (op : Proposition ℕ → Proposition ℕ → Proposition ℕ)
    (stk : List (Proposition ℕ)) : List (Proposition ℕ) :=
  if stk.isEmpty || stk.tail.isEmpty then
    stk
  else
    op (stk.tail.headD .falsum) (stk.headD .falsum) :: stk.tail.tail

private theorem applyConn_eq (c : PropConn) (stk : List (Proposition ℕ)) :
    applyConn c stk =
      if c = .falsum then
        .falsum :: stk
      else if c = .and then
        applyBinaryStack Proposition.and stk
      else if c = .or then
        applyBinaryStack Proposition.or stk
      else
        applyBinaryStack Proposition.imp stk := by
  cases c <;> rcases stk with _ | ⟨B, _ | ⟨A, rest⟩⟩ <;> rfl

private theorem computableInPolyTime_applyConn :
    ComputableInPolyTime (fun p : PropConn × List (Proposition ℕ) => applyConn p.1 p.2)
      (encProd encPropConn (encList encProposition)) (encList encProposition) := by
  have heq : (fun p : PropConn × List (Proposition ℕ) => applyConn p.1 p.2) =
      fun p =>
        if decide (p.1 = .falsum) then
          .falsum :: p.2
        else if decide (p.1 = .and) then
          applyBinaryStack Proposition.and p.2
        else if decide (p.1 = .or) then
          applyBinaryStack Proposition.or p.2
        else
          applyBinaryStack Proposition.imp p.2 := by
    funext ⟨c, stk⟩
    simpa only [decide_eq_true_eq] using applyConn_eq c stk
  rw [heq]
  unfold applyBinaryStack
  fun_prop

private theorem computableInPolyTime_evalRPNStep :
    ComputableInPolyTime (fun p : List (Proposition ℕ) × PropToken => evalRPNStep p.1 p.2)
      (encProd (encList encProposition) encPropToken) (encList encProposition) := by
  have heq : (fun p : List (Proposition ℕ) × PropToken => evalRPNStep p.1 p.2) =
      fun p => (propTokenToSum p.2).elim (fun v => Proposition.atom v :: p.1)
        (fun c => applyConn c p.1) := by
    funext ⟨stk, tok⟩
    cases tok <;> rfl
  rw [heq]
  exact sumElimWithInput
    (computableInPolyTime_propToken_toSum.comp (snd (encList encProposition) encPropToken))
    (by fun_prop)
    (computableInPolyTime_applyConn.comp ((snd _ _).prod (fst _ _).fst'))

private theorem length_evalRPNStep_le {ts : List PropToken} (stk : List (Proposition ℕ))
    {tok : PropToken} (htok : tok ∈ ts) :
    (encList encProposition (evalRPNStep stk tok)).length ≤
      (encList encProposition stk).length + (4 * (encList encPropToken ts).length + 15) := by
  cases tok with
  | atom v =>
    have hmem := length_le_encList_of_mem encPropToken htok
    simp only [length_encPropToken_atom] at hmem
    simp only [evalRPNStep, encList_cons, length_delimit, length_encProposition_atom,
      List.length_append]
    omega
  | conn c =>
    cases c with
    | falsum =>
      simp only [evalRPNStep, applyConn, encList_cons, length_delimit, length_encProposition_falsum,
        List.length_append]
      omega
    | and =>
      rcases stk with _ | ⟨B, _ | ⟨A, rest⟩⟩
      · simp only [evalRPNStep, applyConn]; omega
      · simp only [evalRPNStep, applyConn]; omega
      · simp only [evalRPNStep, applyConn, encList_cons, length_delimit, length_encProposition_and,
          List.length_append]
        omega
    | or =>
      rcases stk with _ | ⟨B, _ | ⟨A, rest⟩⟩
      · simp only [evalRPNStep, applyConn]; omega
      · simp only [evalRPNStep, applyConn]; omega
      · simp only [evalRPNStep, applyConn, encList_cons, length_delimit, length_encProposition_or,
          List.length_append]
        omega
    | imp =>
      rcases stk with _ | ⟨B, _ | ⟨A, rest⟩⟩
      · simp only [evalRPNStep, applyConn]; omega
      · simp only [evalRPNStep, applyConn]; omega
      · simp only [evalRPNStep, applyConn, encList_cons, length_delimit, length_encProposition_imp,
          List.length_append]
        omega

private theorem computableInPolyTime_evalRPNStack :
    ComputableInPolyTime evalRPNStack (encList encPropToken) (encList encProposition) := by
  refine foldlWithInput_of_bounded_growth (encIn := encList encPropToken)
    (encA := encPropToken) (encL := encList encPropToken) (encB := encList encProposition)
    (list := id) (init := fun _ => []) (step := fun _ stk tok => evalRPNStep stk tok)
    (const []) ⟨id', computableInPolyTime_evalRPNStep.comp
      ((fst _ _).snd'.prod (snd _ _)), inferInstance, inferInstance⟩
    (growth := fun ts => 4 * (encList encPropToken ts).length + 15)
    ⟨((PolyBounded.const 4).mul .self).add (.const 15),
      fun _ stk _ htok => length_evalRPNStep_le stk htok⟩

private theorem computableInPolyTime_evalRPN :
    ComputableInPolyTime evalRPN (encList encPropToken) encProposition :=
  (headD Proposition.falsum).comp computableInPolyTime_evalRPNStack

/-- Total polynomial-time decoder for `encProposition`, evaluating any decoded RPN token sequence on
the formula stack machine with fallback `⊥`. -/
def propositionDecoder : Decoder encProposition where
  decode w := evalRPN ((Decoder.list propTokenDecoder).decode w)
  decode_enc F := by
    change evalRPN ((Decoder.list propTokenDecoder).decode (encList encPropToken (toRPN F))) = F
    rw [(Decoder.list propTokenDecoder).decode_enc, evalRPN_toRPN]
  computable :=
    (computableInPolyTime_evalRPN.comp
      (Decoder.list propTokenDecoder).computableInPolyTime).exists_degree

/-! ### Polynomial-time variable extraction, subformula projections, and `Clause.toFormula` -/

private def tokenVars : PropToken → List ℕ
  | .atom v => [v]
  | .conn _ => []

private theorem atoms_eq_flatMap_toRPN (F : Proposition ℕ) :
    F.atoms = (toRPN F).flatMap tokenVars := by
  induction F with
  | atom v => simp only [Proposition.atoms, toRPN, List.flatMap_cons, List.flatMap_nil,
      tokenVars, List.append_nil]
  | falsum => simp only [Proposition.atoms, toRPN, List.flatMap_cons, List.flatMap_nil,
      tokenVars, List.append_nil]
  | and A B ihA ihB =>
    simp only [Proposition.atoms, toRPN, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, tokenVars, List.append_nil, ihA, ihB]
  | or A B ihA ihB =>
    simp only [Proposition.atoms, toRPN, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, tokenVars, List.append_nil, ihA, ihB]
  | imp A B ihA ihB =>
    simp only [Proposition.atoms, toRPN, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, tokenVars, List.append_nil, ihA, ihB]

private theorem computableInPolyTime_tokenVars :
    ComputableInPolyTime tokenVars encPropToken (encList encNat) := by
  have heq : tokenVars = fun t => (propTokenToSum t).elim (fun v => [v]) (fun _ => []) := by
    funext t
    cases t <;> rfl
  rw [heq]
  exact sumElimWithInput computableInPolyTime_propToken_toSum (by fun_prop) (const [])

/-- Listing all atom occurrences of a `Proposition ℕ` is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_atoms :
    ComputableInPolyTime (Proposition.atoms (Atom := ℕ)) encProposition (encList encNat) := by
  have heq : (Proposition.atoms (Atom := ℕ)) = fun F => (toRPN F).flatMap tokenVars :=
    funext atoms_eq_flatMap_toRPN
  rw [heq]
  exact flatMapWithInput computableInPolyTime_toRPN
    (computableInPolyTime_tokenVars.comp (snd encProposition encPropToken))

private theorem toRPN_subst (f : ℕ → Proposition ℕ) (F : Proposition ℕ) :
    toRPN (F.subst f) = (toRPN F).flatMap fun
      | .atom v => toRPN (f v)
      | .conn c => [.conn c] := by
  induction F with
  | atom v => simp only [Proposition.subst, toRPN, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  | falsum => simp only [Proposition.subst, toRPN, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  | and A B ihA ihB =>
    change toRPN (.and (A.subst f) (B.subst f)) = _
    simp only [toRPN, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ihA, ihB]
  | or A B ihA ihB =>
    change toRPN (.or (A.subst f) (B.subst f)) = _
    simp only [toRPN, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ihA, ihB]
  | imp A B ihA ihB =>
    change toRPN (.imp (A.subst f) (B.subst f)) = _
    simp only [toRPN, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ihA, ihB]

/-- Substituting atoms in a `Proposition ℕ` by a polynomial-time formula map is polynomial-time. -/
theorem Proposition.computableInPolyTime_subst {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ → Proposition ℕ}
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encProd enc encNat) encProposition) :
    ComputableInPolyTime (fun p : α × Proposition ℕ => p.2.subst (f p.1))
      (encProd enc encProposition) encProposition := by
  have heq : (fun p : α × Proposition ℕ => toRPN (p.2.subst (f p.1))) =
      fun p => (toRPN p.2).flatMap fun t =>
        (propTokenToSum t).elim (fun v => toRPN (f p.1 v)) (fun c => [.conn c]) := by
    funext ⟨a, F⟩
    rw [toRPN_subst]
    refine List.flatMap_congr fun t _ => ?_
    cases t <;> rfl
  have hstep : ComputableInPolyTime
      (fun q : (α × Proposition ℕ) × PropToken =>
        (propTokenToSum q.2).elim (fun v => toRPN (f q.1.1 v)) (fun c => [.conn c]))
      (encProd (encProd enc encProposition) encPropToken) (encList encPropToken) :=
    sumElimWithInput
      (computableInPolyTime_propToken_toSum.comp (snd (encProd enc encProposition) encPropToken))
      (computableInPolyTime_toRPN.comp
        (hf.comp (((fst enc encProposition).comp
          ((fst (encProd enc encProposition) encPropToken).comp (fst _ _))).prod (snd _ _))))
      ((cons encPropToken).comp
        ((computableInPolyTime_propToken_conn.comp (snd _ _)).prod (const [])))
  exact (flatMapWithInput (computableInPolyTime_toRPN.comp (snd enc encProposition)) hstep)
    |>.of_enc_eq fun p => congrArg (encList encPropToken) (congrFun heq p)

private def atomVal : Proposition ℕ → ℕ
  | .atom v => v
  | _ => 0

private theorem atomVal_eq (F : Proposition ℕ) :
    atomVal F =
      (propTokenToSum ((toRPN F).reverse.headD (.conn .falsum))).elim id (fun _ => 0) := by
  cases F <;> simp [toRPN, atomVal, propTokenToSum]

@[fun_prop]
private theorem computableInPolyTime_atomVal :
    ComputableInPolyTime atomVal encProposition encNat := by
  rw [funext atomVal_eq]
  have hhead : ComputableInPolyTime (fun l : List PropToken => l.headD (PropToken.conn .falsum))
      (encList encPropToken) encPropToken :=
    headD (encA := encPropToken) (encL := encList encPropToken) (PropToken.conn .falsum)
  have hlast : ComputableInPolyTime
      (fun F : Proposition ℕ => propTokenToSum ((toRPN F).reverse.headD (.conn .falsum)))
      encProposition (encSum encNat encPropConn) :=
    computableInPolyTime_propToken_toSum.comp
      (hhead.comp ((listReverse encPropToken).comp computableInPolyTime_toRPN))
  exact sumElimWithInput hlast (snd _ _) (const 0)

private def leftSub : Proposition ℕ → Proposition ℕ
  | .and A _ | .or A _ | .imp A _ => A
  | _ => .falsum

private def rightSub : Proposition ℕ → Proposition ℕ
  | .and _ B | .or _ B | .imp _ B => B
  | _ => .falsum

private def subStack (F : Proposition ℕ) : List (Proposition ℕ) :=
  evalRPNStack (toRPN F).reverse.tail.reverse

private theorem subStack_binary (A B : Proposition ℕ) (c : PropConn) :
    evalRPNStack (toRPN A ++ toRPN B ++ [PropToken.conn c]).reverse.tail.reverse = [B, A] := by
  have hrev : (toRPN A ++ toRPN B ++ [PropToken.conn c]).reverse.tail.reverse =
      toRPN A ++ toRPN B := by
    rw [List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.tail_cons, List.reverse_reverse]
  rw [hrev, evalRPNStack, List.foldl_append, foldl_evalRPNStep_toRPN, foldl_evalRPNStep_toRPN]

private theorem leftSub_eq (F : Proposition ℕ) :
    leftSub F = (subStack F).tail.headD .falsum := by
  cases F with
  | atom _ | falsum => rfl
  | and A B => rw [leftSub, subStack, toRPN, subStack_binary]; rfl
  | or A B => rw [leftSub, subStack, toRPN, subStack_binary]; rfl
  | imp A B => rw [leftSub, subStack, toRPN, subStack_binary]; rfl

private theorem rightSub_eq (F : Proposition ℕ) :
    rightSub F = (subStack F).headD .falsum := by
  cases F with
  | atom _ | falsum => rfl
  | and A B => rw [rightSub, subStack, toRPN, subStack_binary]; rfl
  | or A B => rw [rightSub, subStack, toRPN, subStack_binary]; rfl
  | imp A B => rw [rightSub, subStack, toRPN, subStack_binary]; rfl

private theorem computableInPolyTime_subStack :
    ComputableInPolyTime subStack encProposition (encList encProposition) := by
  unfold subStack
  exact computableInPolyTime_evalRPNStack.comp
    ((listReverse encPropToken).comp
      ((listTail encPropToken).comp ((listReverse encPropToken).comp computableInPolyTime_toRPN)))

@[fun_prop]
private theorem computableInPolyTime_leftSub :
    ComputableInPolyTime leftSub encProposition encProposition := by
  rw [funext leftSub_eq]
  have hhead : ComputableInPolyTime (fun l : List (Proposition ℕ) => l.headD Proposition.falsum)
      (encList encProposition) encProposition :=
    headD (encA := encProposition) (encL := encList encProposition) Proposition.falsum
  exact hhead.comp ((listTail encProposition).comp computableInPolyTime_subStack)

@[fun_prop]
private theorem computableInPolyTime_rightSub :
    ComputableInPolyTime rightSub encProposition encProposition := by
  rw [funext rightSub_eq]
  have hhead : ComputableInPolyTime (fun l : List (Proposition ℕ) => l.headD Proposition.falsum)
      (encList encProposition) encProposition :=
    headD (encA := encProposition) (encL := encList encProposition) Proposition.falsum
  exact hhead.comp computableInPolyTime_subStack

private theorem dedup_eq_foldl_reverse {α : Type*} [DecidableEq α] (l : List α) :
    l.dedup = l.reverse.foldl (fun acc a => if decide (a ∈ acc) then acc else a :: acc) [] := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    by_cases h : a ∈ xs
    · have hd : a ∈ xs.dedup := List.mem_dedup.2 h
      simp only [List.dedup_cons_of_mem h, hd, decide_true, ↓reduceIte]
    · have hd : a ∉ xs.dedup := mt List.mem_dedup.1 h
      simp only [List.dedup_cons_of_notMem h, hd, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem computableInPolyTime_dedup {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (List.dedup (α := α)) (encList enc) (encList enc) := by
  rw [funext dedup_eq_foldl_reverse]
  have hrev := listReverse enc
  refine foldlWithInput_of_bounded_growth (encIn := encList enc) (encA := enc)
    (encL := encList enc) (encB := encList enc) (list := List.reverse) (init := fun _ => [])
    (step := fun _ acc a => if decide (a ∈ acc) then acc else a :: acc)
    (const []) ⟨hrev, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun l => 2 * (encList enc l.reverse).length + 1)
    ⟨((PolyBounded.const 2).mul hrev.polyBounded_length).add (.const 1),
      fun l acc a ha => by
        have hmem := length_le_encList_of_mem enc ha
        split_ifs
        · omega
        · simp only [encList_cons, length_delimit, List.length_append]
          omega⟩

private theorem imps_bot_eq_foldl_reverse (Δ : List (Proposition ℕ)) :
    Frege.Formula.imps Δ ⊥ =
      Δ.reverse.foldl (fun acc δ => Proposition.imp δ acc) Proposition.falsum := by
  induction Δ with
  | nil => rfl
  | cons δ rest ih =>
    rw [Frege.Formula.imps_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ← ih]

private theorem computableInPolyTime_imps_bot :
    ComputableInPolyTime (fun Δ : List (Proposition ℕ) => Frege.Formula.imps Δ ⊥)
      (encList encProposition) encProposition := by
  rw [funext imps_bot_eq_foldl_reverse]
  have hrev := listReverse encProposition
  refine foldlWithInput_of_bounded_growth (encIn := encList encProposition)
    (encA := encProposition) (encL := encList encProposition) (encB := encProposition)
    (list := List.reverse) (init := fun _ => Proposition.falsum)
    (step := fun _ acc δ => Proposition.imp δ acc)
    (const Proposition.falsum) ⟨hrev, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun Δ => (encList encProposition Δ.reverse).length + 7)
    ⟨hrev.polyBounded_length.add (.const 7),
      fun Δ acc δ hδ => by
        have hmem := length_le_encList_of_mem encProposition hδ
        rw [length_encProposition_imp]
        omega⟩

@[fun_prop]
private theorem computableInPolyTime_negFormula :
    ComputableInPolyTime (Literal.negFormula (V := ℕ)) (encProd encNat encBool) encProposition := by
  unfold Literal.negFormula Proposition.neg Frege.Formula.var
  fun_prop

/-- Translating a `Clause ℕ` to its `Proposition ℕ` implication formula is polynomial-time. -/
@[fun_prop]
theorem Clause.computableInPolyTime_toFormula :
    ComputableInPolyTime (Clause.toFormula (V := ℕ)) (encClause encNat) encProposition :=
  computableInPolyTime_imps_bot.comp
    ((ComputableInPolyTime.map computableInPolyTime_negFormula).comp
      (computableInPolyTime_dedup (encProd encNat encBool)))

/-! ### Polynomial-time verification of `Frege.IsProof` and `EF.IsProof` -/

/-- A candidate refutation certificate: a `CNF ℕ` formula together with a list of propositional
derivation lines (listed from conclusion to premises, matching `Frege.IsProof` and
`EF.IsProof`). -/
@[ext]
structure RefutationCertificate where
  /-- The CNF formula being refuted. -/
  formula : CNF ℕ
  /-- The derivation lines, ordered from last line to first. -/
  lines : List (Proposition ℕ)
  deriving DecidableEq

/-- Framed `encCNF` followed by `encList encProposition`, encoding `RefutationCertificate`. -/
enc_structure encRefutationCertificate : RefutationCertificate where
  formula : encCNF,
  lines : (encList encProposition)

attribute [fun_prop] encRefutationCertificate_formula_polyTime
  encRefutationCertificate_lines_polyTime encRefutationCertificate_mk_polyTime

/-- Total polynomial-time decoder for `encRefutationCertificate`. -/
def refutationCertificateDecoder : Decoder encRefutationCertificate :=
  (Decoder.pair cnfDecoder (Decoder.list propositionDecoder)).map
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.formula, c.lines))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

/-- Boolean decision procedure for canonical Frege axiom instances (`Cslib.Logic.PL.Frege.IsAxiom`).
-/
def isAxiomBool (χ : Proposition ℕ) : Bool :=
  let aK := leftSub χ
  let bK := leftSub (rightSub χ)
  let aS := leftSub (leftSub χ)
  let bS := leftSub (rightSub (leftSub χ))
  let cS := rightSub (rightSub (leftSub χ))
  let aD := rightSub χ
  let aAnd := leftSub (leftSub χ)
  let bAnd := rightSub (leftSub χ)
  let bOrL := rightSub (rightSub χ)
  let aOrR := leftSub (rightSub χ)
  let bOrElim := leftSub (leftSub (rightSub χ))
  let cOrElim := rightSub (leftSub χ)
  decide (χ = .imp aK (.imp bK aK)) ||
    decide (χ = .imp (.imp aS (.imp bS cS)) (.imp (.imp aS bS) (.imp aS cS))) ||
    decide (χ = .imp (Proposition.neg (Proposition.neg aD)) aD) ||
    decide (χ = .imp (.and aAnd bAnd) aAnd) ||
    decide (χ = .imp (.and aAnd bAnd) bAnd) ||
    decide (χ = .imp aK (.imp bK (.and aK bK))) ||
    decide (χ = .imp aK (.or aK bOrL)) ||
    decide (χ = .imp aK (.or aOrR aK)) ||
    decide (χ = .imp (.imp aAnd cOrElim) (.imp (.imp bOrElim cOrElim)
      (.imp (.or aAnd bOrElim) cOrElim)))

/-- `isAxiomBool` decides `Frege.IsAxiom`. -/
theorem isAxiomBool_eq_true_iff {χ : Proposition ℕ} :
    isAxiomBool χ = true ↔ Frege.IsAxiom χ := by
  simp only [isAxiomBool, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> rw [h]
    · exact .k _ _
    · exact .s _ _ _
    · exact .dne _
    · exact .andElimL _ _
    · exact .andElimR _ _
    · exact .andIntro _ _
    · exact .orIntroL _ _
    · exact .orIntroR _ _
    · exact .orElim _ _ _
  · intro h
    cases h with
    | k φ ψ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))))
    | s φ ψ ξ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))
    | dne φ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
    | andElimL φ ψ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
    | andElimR φ ψ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    | andIntro φ ψ => exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    | orIntroL φ ψ => exact Or.inl (Or.inl (Or.inr rfl))
    | orIntroR φ ψ => exact Or.inl (Or.inr rfl)
    | orElim φ ψ ξ => exact Or.inr rfl

/-- `isAxiomBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isAxiomBool :
    ComputableInPolyTime isAxiomBool encProposition encBool := by
  unfold isAxiomBool Proposition.neg
  fun_prop

private theorem atoms_imps_bot (Δ : List (Proposition ℕ)) :
    (Frege.Formula.imps Δ ⊥).atoms = Δ.flatMap Proposition.atoms := by
  induction Δ with
  | nil => simp only [Frege.Formula.imps_nil, Bot.bot, Proposition.atoms, List.flatMap_nil]
  | cons a rest ih =>
    simp only [Frege.Formula.imps_cons, Frege.Formula.imp, Proposition.atoms, ih,
      List.flatMap_cons]

private theorem atoms_negFormula (l : Literal ℕ) : (l.negFormula).atoms = [l.1] := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [Literal.negFormula, Proposition.neg, Bot.bot, Proposition.atoms,
    Frege.Formula.var]

private theorem mem_atoms_toFormula_iff {c : Clause ℕ} {v : ℕ} :
    v ∈ c.toFormula.atoms ↔ ∃ b, (v, b) ∈ c := by
  simp only [Clause.toFormula, atoms_imps_bot, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨u, b⟩, hmem, rfl⟩, hv⟩
    simp only [atoms_negFormula, List.mem_singleton] at hv
    exact ⟨b, hv ▸ List.mem_dedup.1 hmem⟩
  · rintro ⟨b, hmem⟩
    exact ⟨(Literal.negFormula (v, b)), ⟨(v, b), List.mem_dedup.2 hmem, rfl⟩,
      by simp [atoms_negFormula]⟩

private theorem exists_mem_atoms_map_toFormula_iff {φ : CNF ℕ} {v : ℕ} :
    (∃ γ ∈ φ.map Clause.toFormula, v ∈ γ.atoms) ↔ v ∈ φ.vars := by
  rw [CNF.mem_vars]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hv⟩
    obtain ⟨b, hb⟩ := mem_atoms_toFormula_iff.1 hv
    exact ⟨c, hc, b, hb⟩
  · rintro ⟨c, hc, b, hb⟩
    exact ⟨c.toFormula, ⟨c, hc, rfl⟩, mem_atoms_toFormula_iff.2 ⟨b, hb⟩⟩

private def isFregeStepBool (φ : CNF ℕ) (earlier : List (Proposition ℕ))
    (χ : Proposition ℕ) : Bool :=
  φ.any (fun c => decide (χ = c.toFormula)) ||
    isAxiomBool χ ||
    earlier.any (fun α => decide (Proposition.imp α χ ∈ earlier))

private def isExtStepBool (φ : CNF ℕ) (earlier : List (Proposition ℕ))
    (χ : Proposition ℕ) : Bool :=
  let v := atomVal (leftSub (leftSub χ))
  let rhs := rightSub (leftSub χ)
  decide (χ = Frege.Formula.iff (.atom v) rhs) &&
    decide (v ∉ rhs.atoms) &&
    decide (v ∉ φ.vars) &&
    earlier.all (fun ξ => decide (v ∉ ξ.atoms))

private def isEFStepBool (φ : CNF ℕ) (earlier : List (Proposition ℕ))
    (χ : Proposition ℕ) : Bool :=
  isFregeStepBool φ earlier χ || isExtStepBool φ earlier χ

private theorem isFregeStepBool_eq_true_iff {φ : CNF ℕ} {earlier : List (Proposition ℕ)}
    {χ : Proposition ℕ} :
    isFregeStepBool φ earlier χ = true ↔
      χ ∈ φ.map Clause.toFormula ∨ Frege.IsAxiom χ ∨
        ∃ α ∈ earlier, Proposition.imp α χ ∈ earlier := by
  simp only [isFregeStepBool, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    isAxiomBool_eq_true_iff, List.mem_map]
  constructor
  · rintro ((⟨c, hc, rfl⟩ | hax) | ⟨α, hα, himp⟩)
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr (Or.inl hax)
    · exact Or.inr (Or.inr ⟨α, hα, himp⟩)
  · rintro (⟨c, hc, rfl⟩ | hax | ⟨α, hα, himp⟩)
    · exact Or.inl (Or.inl ⟨c, hc, rfl⟩)
    · exact Or.inl (Or.inr hax)
    · exact Or.inr ⟨α, hα, himp⟩

private theorem isExtStepBool_eq_true_iff {φ : CNF ℕ} {earlier : List (Proposition ℕ)}
    {χ : Proposition ℕ} :
    isExtStepBool φ earlier χ = true ↔
      ∃ (v : ℕ) (rhs : Proposition ℕ),
        χ = Frege.Formula.iff (.atom v) rhs ∧
        v ∉ rhs.atoms ∧
        (∀ γ ∈ φ.map Clause.toFormula, v ∉ γ.atoms) ∧
        (∀ ξ ∈ earlier, v ∉ ξ.atoms) := by
  simp only [isExtStepBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hχ, hvrhs⟩, hvφ⟩, hvL⟩
    refine ⟨atomVal (leftSub (leftSub χ)), rightSub (leftSub χ), hχ, hvrhs,
      fun γ hγ hvγ => hvφ (exists_mem_atoms_map_toFormula_iff.1 ⟨γ, hγ, hvγ⟩), hvL⟩
  · rintro ⟨v, rhs, rfl, hvrhs, hvΓ, hvL⟩
    have hv : atomVal (leftSub (leftSub (Frege.Formula.iff (.atom v) rhs))) = v := rfl
    have hrhs : rightSub (leftSub (Frege.Formula.iff (.atom v) rhs)) = rhs := rfl
    rw [hv, hrhs]
    refine ⟨⟨⟨rfl, hvrhs⟩, fun hvφ => ?_⟩, hvL⟩
    obtain ⟨γ, hγ, hvγ⟩ := exists_mem_atoms_map_toFormula_iff.2 hvφ
    exact hvΓ γ hγ hvγ

private def checkLinesRec (step : List (Proposition ℕ) → Proposition ℕ → Bool) :
    List (Proposition ℕ) → Bool
  | [] => true
  | χ :: rest => step rest χ && checkLinesRec step rest

private theorem tail_drop {α : Type*} :
    ∀ (k : ℕ) (full : List α), (full.drop k).tail = full.drop (k + 1)
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => tail_drop k xs

private theorem all_zipIdx_eq_checkLinesRec
    (step : List (Proposition ℕ) → Proposition ℕ → Bool) :
    ∀ (lines full : List (Proposition ℕ)) (k : ℕ), full.drop k = lines →
      (lines.zipIdx k).all (fun p => step (full.drop (p.2 + 1)) p.1) =
        checkLinesRec step lines
  | [], _, _, _ => rfl
  | χ :: rest, full, k, hdrop => by
    have hnext : full.drop (k + 1) = rest := by
      rw [← tail_drop k full, hdrop]
      rfl
    simp only [List.zipIdx_cons, List.all_cons, checkLinesRec, hnext,
      all_zipIdx_eq_checkLinesRec step rest full (k + 1) hnext]

private theorem checkLinesRec_frege_iff (φ : CNF ℕ) (L : List (Proposition ℕ)) :
    checkLinesRec (isFregeStepBool φ) L = true ↔
      Frege.IsProof (φ.map Clause.toFormula) L := by
  induction L with
  | nil => simp only [checkLinesRec, true_iff]; exact .nil
  | cons χ rest ih =>
    simp only [checkLinesRec, Bool.and_eq_true, isFregeStepBool_eq_true_iff, ih]
    constructor
    · rintro ⟨hstep, hrest⟩
      rcases hstep with hhyp | hax | ⟨α, hα, himp⟩
      · exact hrest.hyp hhyp
      · exact hrest.ax hax
      · exact hrest.mp hα himp
    · intro h
      cases h with
      | hyp hrest hhyp => exact ⟨Or.inl hhyp, hrest⟩
      | ax hrest hax => exact ⟨Or.inr (Or.inl hax), hrest⟩
      | mp hrest hα himp => exact ⟨Or.inr (Or.inr ⟨_, hα, himp⟩), hrest⟩

private theorem checkLinesRec_ef_iff (φ : CNF ℕ) (L : List (Proposition ℕ)) :
    checkLinesRec (isEFStepBool φ) L = true ↔
      EF.IsProof (φ.map Clause.toFormula) ⊥ L := by
  induction L with
  | nil => simp only [checkLinesRec, true_iff]; exact .nil
  | cons χ rest ih =>
    simp only [checkLinesRec, Bool.and_eq_true, isEFStepBool, Bool.or_eq_true,
      isFregeStepBool_eq_true_iff, isExtStepBool_eq_true_iff, ih]
    constructor
    · rintro ⟨hstep | ⟨v, rhs, rfl, hvrhs, hvΓ, hvL⟩, hrest⟩
      · rcases hstep with hhyp | hax | ⟨α, hα, himp⟩
        · exact hrest.hyp hhyp
        · exact hrest.ax hax
        · exact hrest.mp hα himp
      · exact hrest.ext hvrhs hvΓ (by simp [Proposition.atoms]) hvL
    · intro h
      cases h with
      | hyp hrest hhyp => exact ⟨Or.inl (Or.inl hhyp), hrest⟩
      | ax hrest hax => exact ⟨Or.inl (Or.inr (Or.inl hax)), hrest⟩
      | mp hrest hα himp => exact ⟨Or.inl (Or.inr (Or.inr ⟨_, hα, himp⟩)), hrest⟩
      | ext hrest hvrhs hvΓ _ hvL => exact ⟨Or.inr ⟨_, _, rfl, hvrhs, hvΓ, hvL⟩, hrest⟩

/-- Boolean checker verifying that a `RefutationCertificate` is a valid canonical Frege refutation.
-/
def checkFrege (cert : RefutationCertificate) : Bool :=
  (cert.lines.zipIdx.all fun p =>
    isFregeStepBool cert.formula (cert.lines.drop (p.2 + 1)) p.1) &&
    decide ((⊥ : Proposition ℕ) ∈ cert.lines)

/-- Boolean checker verifying that a `RefutationCertificate` is a valid Extended Frege refutation.
-/
def checkEF (cert : RefutationCertificate) : Bool :=
  (cert.lines.zipIdx.all fun p =>
    isEFStepBool cert.formula (cert.lines.drop (p.2 + 1)) p.1) &&
    decide ((⊥ : Proposition ℕ) ∈ cert.lines)

/-- `checkFrege` accepts a certificate iff its lines form a valid Frege refutation of `formula`. -/
theorem checkFrege_eq_true_iff (cert : RefutationCertificate) :
    checkFrege cert = true ↔
      Frege.IsProof (cert.formula.map Clause.toFormula) cert.lines ∧
        (⊥ : Proposition ℕ) ∈ cert.lines := by
  simp only [checkFrege, Bool.and_eq_true, decide_eq_true_eq,
    all_zipIdx_eq_checkLinesRec (isFregeStepBool cert.formula) cert.lines cert.lines 0 rfl,
    checkLinesRec_frege_iff]

/-- `checkEF` accepts a certificate iff its lines form a valid Extended Frege refutation of
`formula`. -/
theorem checkEF_eq_true_iff (cert : RefutationCertificate) :
    checkEF cert = true ↔
      EF.IsProof (cert.formula.map Clause.toFormula) ⊥ cert.lines ∧
        (⊥ : Proposition ℕ) ∈ cert.lines := by
  simp only [checkEF, Bool.and_eq_true, decide_eq_true_eq,
    all_zipIdx_eq_checkLinesRec (isEFStepBool cert.formula) cert.lines cert.lines 0 rfl,
    checkLinesRec_ef_iff]

private theorem computableInPolyTime_isFregeStep :
    ComputableInPolyTime
      (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
        isFregeStepBool q.1.formula (q.1.lines.drop (q.2.2 + 1)) q.2.1)
      (encProd encRefutationCertificate (encProd encProposition encUnary)) encBool := by
  unfold isFregeStepBool
  let encQ := encProd encRefutationCertificate (encProd encProposition encUnary)
  have hcert := fst encRefutationCertificate (encProd encProposition encUnary)
  have hchi := (snd encRefutationCertificate (encProd encProposition encUnary)).fst'
  have hidx := (snd encRefutationCertificate (encProd encProposition encUnary)).snd'
  have hform : ComputableInPolyTime
      (fun q : RefutationCertificate × (Proposition ℕ × ℕ) => q.1.formula) encQ encCNF :=
    encRefutationCertificate_formula_polyTime hcert
  have hearlier : ComputableInPolyTime
      (fun q : RefutationCertificate × (Proposition ℕ × ℕ) => q.1.lines.drop (q.2.2 + 1))
      encQ (encList encProposition) :=
    listDropWithInput (encRefutationCertificate_lines_polyTime hcert)
      (unary_add' hidx (const 1))
  have hhyp : ComputableInPolyTime
      (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
        q.1.formula.any fun c => decide (q.2.1 = c.toFormula)) encQ encBool :=
    anyWithInput hform
      (decide_eq' (hchi.comp (fst _ _)) (Clause.computableInPolyTime_toFormula.comp (snd _ _)))
  have hax := computableInPolyTime_isAxiomBool.comp hchi
  have hmp : ComputableInPolyTime
      (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
        (q.1.lines.drop (q.2.2 + 1)).any fun α =>
          decide (Proposition.imp α q.2.1 ∈ q.1.lines.drop (q.2.2 + 1))) encQ encBool :=
    anyWithInput hearlier
      (decide_mem (hearlier.comp (fst _ _))
        (Proposition.computableInPolyTime_imp' (snd _ _) (hchi.comp (fst _ _))))
  exact bool_or' (bool_or' hhyp hax) hmp

/-- `checkFrege` is computable in polynomial time. -/
theorem computableInPolyTime_checkFrege :
    ComputableInPolyTime checkFrege encRefutationCertificate encBool := by
  unfold checkFrege
  have hlines := encRefutationCertificate_lines_polyTime id'
  have hzip : ComputableInPolyTime (fun cert : RefutationCertificate => cert.lines.zipIdx)
      encRefutationCertificate (encList (encProd encProposition encUnary)) :=
    (zipIdx encProposition).comp hlines
  exact bool_and' (allWith computableInPolyTime_isFregeStep id' hzip) (decide_mem hlines (const ⊥))

/-- `checkEF` is computable in polynomial time. -/
theorem computableInPolyTime_checkEF :
    ComputableInPolyTime checkEF encRefutationCertificate encBool := by
  unfold checkEF isEFStepBool
  let encQ := encProd encRefutationCertificate (encProd encProposition encUnary)
  have hlines := encRefutationCertificate_lines_polyTime id'
  have hzip : ComputableInPolyTime (fun cert : RefutationCertificate => cert.lines.zipIdx)
      encRefutationCertificate (encList (encProd encProposition encUnary)) :=
    (zipIdx encProposition).comp hlines
  have hext : ComputableInPolyTime
      (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
        isExtStepBool q.1.formula (q.1.lines.drop (q.2.2 + 1)) q.2.1) encQ encBool := by
    unfold isExtStepBool Frege.Formula.iff
    have hcert := fst encRefutationCertificate (encProd encProposition encUnary)
    have hchi := (snd encRefutationCertificate (encProd encProposition encUnary)).fst'
    have hidx := (snd encRefutationCertificate (encProd encProposition encUnary)).snd'
    have hform : ComputableInPolyTime
        (fun q : RefutationCertificate × (Proposition ℕ × ℕ) => q.1.formula) encQ encCNF :=
      encRefutationCertificate_formula_polyTime hcert
    have hearlier : ComputableInPolyTime
        (fun q : RefutationCertificate × (Proposition ℕ × ℕ) => q.1.lines.drop (q.2.2 + 1))
        encQ (encList encProposition) :=
      listDropWithInput (encRefutationCertificate_lines_polyTime hcert)
        (unary_add' hidx (const 1))
    have hv : ComputableInPolyTime
        (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
          atomVal (leftSub (leftSub q.2.1))) encQ encNat :=
      computableInPolyTime_atomVal.comp
        (computableInPolyTime_leftSub.comp (computableInPolyTime_leftSub.comp hchi))
    have hrhs : ComputableInPolyTime
        (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
          rightSub (leftSub q.2.1)) encQ encProposition :=
      computableInPolyTime_rightSub.comp (computableInPolyTime_leftSub.comp hchi)
    have hatom := Proposition.computableInPolyTime_atom' hv
    have hiff : ComputableInPolyTime
        (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
          decide (q.2.1 = Proposition.and
            (Proposition.imp (Proposition.atom (atomVal (leftSub (leftSub q.2.1))))
              (rightSub (leftSub q.2.1)))
            (Proposition.imp (rightSub (leftSub q.2.1))
              (Proposition.atom (atomVal (leftSub (leftSub q.2.1))))))) encQ encBool :=
      decide_eq' hchi
        (Proposition.computableInPolyTime_and'
          (Proposition.computableInPolyTime_imp' hatom hrhs)
          (Proposition.computableInPolyTime_imp' hrhs hatom))
    have hnot_rhs : ComputableInPolyTime
        (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
          decide (atomVal (leftSub (leftSub q.2.1)) ∉ (rightSub (leftSub q.2.1)).atoms))
        encQ encBool :=
      decide_not (decide_mem (Proposition.computableInPolyTime_atoms.comp hrhs) hv)
    have hnot_form : ComputableInPolyTime
        (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
          decide (atomVal (leftSub (leftSub q.2.1)) ∉ q.1.formula.vars)) encQ encBool :=
      decide_not (decide_mem (SAT.computableInPolyTime_vars.comp hform) hv)
    have hnot_earlier : ComputableInPolyTime
        (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
          (q.1.lines.drop (q.2.2 + 1)).all fun ξ =>
            decide (atomVal (leftSub (leftSub q.2.1)) ∉ ξ.atoms)) encQ encBool :=
      allWith
        (decide_not
          (decide_mem (Proposition.computableInPolyTime_atoms.comp (snd _ _))
            (hv.comp (fst _ _))))
        id' hearlier
    exact bool_and' (bool_and' (bool_and' hiff hnot_rhs) hnot_form) hnot_earlier
  exact bool_and'
    (allWith (bool_or' computableInPolyTime_isFregeStep hext) id' hzip)
    (decide_mem hlines (const ⊥))

/-! ### `Frege.proofSystem`, `EF.proofSystem`, and p-simulation -/

private theorem empty_clause_mem_UNSAT : ([[]] : CNF ℕ) ∈ UNSAT :=
  fun ⟨_, h⟩ => by simp at h

/-- **Frege as a Cook–Reckhow proof system** for `UNSAT` [CookReckhow1979]: decodes a
`RefutationCertificate` and outputs its `CNF ℕ` formula when its lines form a valid Frege
refutation of `formula.map Clause.toFormula`, or `[[]]` otherwise. -/
def Frege.proofSystem : ProofSystem encCNF UNSAT where
  toFun π :=
    let cert := refutationCertificateDecoder.decode π
    if checkFrege cert then cert.formula else [[]]
  computable :=
    (computableInPolyTime_checkFrege.comp refutationCertificateDecoder.computableInPolyTime).ite'
      (encRefutationCertificate_formula_polyTime refutationCertificateDecoder.computableInPolyTime)
      (const [[]])
  range_eq := by
    refine Set.Subset.antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with h
      · obtain ⟨hL, hbot⟩ := (checkFrege_eq_true_iff _).1 h
        exact CNF.exists_frege_refutation_iff_not_satisfiable.1 ⟨_, hL, hbot⟩
      · exact empty_clause_mem_UNSAT
    · obtain ⟨L, hL, hbot⟩ := CNF.exists_frege_refutation_iff_not_satisfiable.2 hφ
      refine ⟨encRefutationCertificate ⟨φ, L⟩, ?_⟩
      dsimp only
      have hchk : checkFrege ⟨φ, L⟩ = true := (checkFrege_eq_true_iff _).2 ⟨hL, hbot⟩
      simp only [refutationCertificateDecoder.decode_enc, hchk, ↓reduceIte]

/-- **Extended Frege (`EF`) as a Cook–Reckhow proof system** for `UNSAT` [CookReckhow1979]: decodes
a `RefutationCertificate` and outputs its `CNF ℕ` formula when its lines form a valid Extended
Frege refutation of `formula.map Clause.toFormula`, or `[[]]` otherwise. -/
def EF.proofSystem : ProofSystem encCNF UNSAT where
  toFun π :=
    let cert := refutationCertificateDecoder.decode π
    if checkEF cert then cert.formula else [[]]
  computable :=
    (computableInPolyTime_checkEF.comp refutationCertificateDecoder.computableInPolyTime).ite'
      (encRefutationCertificate_formula_polyTime refutationCertificateDecoder.computableInPolyTime)
      (const [[]])
  range_eq := by
    refine Set.Subset.antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with h
      · obtain ⟨hL, hbot⟩ := (checkEF_eq_true_iff _).1 h
        exact CNF.exists_ef_refutation_iff_not_satisfiable.1 ⟨_, hL, hbot⟩
      · exact empty_clause_mem_UNSAT
    · obtain ⟨L, hL, hbot⟩ := CNF.exists_ef_refutation_iff_not_satisfiable.2 hφ
      refine ⟨encRefutationCertificate ⟨φ, L⟩, ?_⟩
      dsimp only
      have hchk : checkEF ⟨φ, L⟩ = true := (checkEF_eq_true_iff _).2 ⟨hL, hbot⟩
      simp only [refutationCertificateDecoder.decode_enc, hchk, ↓reduceIte]

/-- Unfolding `Frege.proofSystem` on a proof bit-string. -/
theorem Frege.proofSystem_apply (π : List Bool) :
    Frege.proofSystem π =
      let cert := refutationCertificateDecoder.decode π
      if checkFrege cert then cert.formula else [[]] := by
  rw [Frege.proofSystem]

/-- Unfolding `EF.proofSystem` on a proof bit-string. -/
theorem EF.proofSystem_apply (π : List Bool) :
    EF.proofSystem π =
      let cert := refutationCertificateDecoder.decode π
      if checkEF cert then cert.formula else [[]] := by
  rw [EF.proofSystem]

/-- Encoding a valid Frege refutation `(φ, L)` produces a `Frege.proofSystem` proof of `φ`. -/
theorem Frege.proofSystem_encRefutationCertificate {φ : CNF ℕ} {L : List (Proposition ℕ)}
    (hL : Frege.IsProof (φ.map Clause.toFormula) L) (hbot : (⊥ : Proposition ℕ) ∈ L) :
    Frege.proofSystem (encRefutationCertificate ⟨φ, L⟩) = φ := by
  change (if checkFrege (refutationCertificateDecoder.decode (encRefutationCertificate ⟨φ, L⟩))
    then (refutationCertificateDecoder.decode (encRefutationCertificate ⟨φ, L⟩)).formula
    else [[]]) = φ
  have hchk : checkFrege ⟨φ, L⟩ = true := (checkFrege_eq_true_iff _).2 ⟨hL, hbot⟩
  simp only [refutationCertificateDecoder.decode_enc, hchk, ↓reduceIte]

/-- Encoding a valid Extended Frege refutation `(φ, L)` produces an `EF.proofSystem` proof of
`φ`. -/
theorem EF.proofSystem_encRefutationCertificate {φ : CNF ℕ} {L : List (Proposition ℕ)}
    (hL : EF.IsProof (φ.map Clause.toFormula) ⊥ L) (hbot : (⊥ : Proposition ℕ) ∈ L) :
    EF.proofSystem (encRefutationCertificate ⟨φ, L⟩) = φ := by
  change (if checkEF (refutationCertificateDecoder.decode (encRefutationCertificate ⟨φ, L⟩))
    then (refutationCertificateDecoder.decode (encRefutationCertificate ⟨φ, L⟩)).formula
    else [[]]) = φ
  have hchk : checkEF ⟨φ, L⟩ = true := (checkEF_eq_true_iff _).2 ⟨hL, hbot⟩
  simp only [refutationCertificateDecoder.decode_enc, hchk, ↓reduceIte]

private theorem ef_proofSystem_nil : EF.proofSystem [] = [[]] := by
  have hlines : (refutationCertificateDecoder.decode []).lines = [] := by
    simp [refutationCertificateDecoder, Decoder.map, Decoder.pair, Decoder.list,
      Cslib.Encoding.dropDelimited]
  have hchk : checkEF (refutationCertificateDecoder.decode []) = false := by
    simp [checkEF, hlines]
  change (if checkEF (refutationCertificateDecoder.decode [])
    then (refutationCertificateDecoder.decode []).formula else [[]]) = [[]]
  simp only [hchk, Bool.false_eq_true, ↓reduceIte]

/-- **Extended Frege p-simulates Frege** [CookReckhow1979]: valid `Frege.proofSystem` proof words
are accepted unchanged by `EF.proofSystem`, and invalid words map in polynomial time to `[]`. -/
theorem EF.proofSystem_psimulates_frege : EF.proofSystem.PSimulates Frege.proofSystem := by
  let t : List Bool → List Bool := fun π =>
    if checkFrege (refutationCertificateDecoder.decode π) then π else []
  have ht : ComputableInPolyTime t encBits encBits :=
    (computableInPolyTime_checkFrege.comp refutationCertificateDecoder.computableInPolyTime).ite'
      id' (const [])
  refine ⟨t, ht, fun π => ?_⟩
  dsimp only [t]
  split_ifs with hF
  · obtain ⟨hL, hbot⟩ := (checkFrege_eq_true_iff _).1 hF
    have hE : checkEF (refutationCertificateDecoder.decode π) = true :=
      (checkEF_eq_true_iff _).2 ⟨hL.toEF ⊥, hbot⟩
    change (if checkEF (refutationCertificateDecoder.decode π) then _ else [[]]) =
      (if checkFrege (refutationCertificateDecoder.decode π) then _ else [[]])
    simp only [hE, hF, ↓reduceIte]
  · rw [ef_proofSystem_nil]
    change [[]] = (if checkFrege (refutationCertificateDecoder.decode π) then _ else [[]])
    simp only [hF, Bool.false_eq_true, ↓reduceIte]

/-! ### Atom compaction and polynomial-boundedness equivalence -/

private def mapAtoms (f : ℕ → ℕ) : Proposition ℕ → Proposition ℕ
  | .atom v => .atom (f v)
  | .falsum => .falsum
  | .and A B => .and (mapAtoms f A) (mapAtoms f B)
  | .or A B => .or (mapAtoms f A) (mapAtoms f B)
  | .imp A B => .imp (mapAtoms f A) (mapAtoms f B)

private theorem mapAtoms_size (f : ℕ → ℕ) (F : Proposition ℕ) : (mapAtoms f F).size = F.size := by
  induction F with
  | atom _ | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [mapAtoms, Proposition.size, ihA, ihB]

private theorem proofSize_map_mapAtoms (f : ℕ → ℕ) (L : List (Proposition ℕ)) :
    Frege.proofSize (L.map (mapAtoms f)) = Frege.proofSize L := by
  induction L with
  | nil => rfl
  | cons F rest ih => simp only [List.map_cons, Frege.proofSize_cons, mapAtoms_size, ih]

private theorem atoms_mapAtoms (f : ℕ → ℕ) (F : Proposition ℕ) :
    (mapAtoms f F).atoms = F.atoms.map f := by
  induction F with
  | atom v => simp only [mapAtoms, Proposition.atoms, List.map_cons, List.map_nil]
  | falsum => simp only [mapAtoms, Proposition.atoms, List.map_nil]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [mapAtoms, Proposition.atoms, ihA, ihB, List.map_append]

private theorem mapAtoms_eq_self {f : ℕ → ℕ} {F : Proposition ℕ}
    (hf : ∀ v ∈ F.atoms, f v = v) : mapAtoms f F = F := by
  induction F with
  | atom v =>
    exact congrArg Proposition.atom
      (hf v (by simp only [Proposition.atoms, List.mem_singleton]))
  | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [mapAtoms,
      ihA fun v hv => hf v (by rw [Proposition.atoms]; exact List.mem_append_left _ hv),
      ihB fun v hv => hf v (by rw [Proposition.atoms]; exact List.mem_append_right _ hv)]

private theorem isAxiom_mapAtoms (f : ℕ → ℕ) {ψ : Proposition ℕ} (h : Frege.IsAxiom ψ) :
    Frege.IsAxiom (mapAtoms f ψ) := by
  cases h with
  | k A B => exact .k (mapAtoms f A) (mapAtoms f B)
  | s A B C => exact .s (mapAtoms f A) (mapAtoms f B) (mapAtoms f C)
  | dne A => exact .dne (mapAtoms f A)
  | andElimL A B => exact .andElimL (mapAtoms f A) (mapAtoms f B)
  | andElimR A B => exact .andElimR (mapAtoms f A) (mapAtoms f B)
  | andIntro A B => exact .andIntro (mapAtoms f A) (mapAtoms f B)
  | orIntroL A B => exact .orIntroL (mapAtoms f A) (mapAtoms f B)
  | orIntroR A B => exact .orIntroR (mapAtoms f A) (mapAtoms f B)
  | orElim A B C => exact .orElim (mapAtoms f A) (mapAtoms f B) (mapAtoms f C)

private theorem frege_isProof_mapAtoms {Γ L : List (Proposition ℕ)} (f : ℕ → ℕ)
    (h : Frege.IsProof Γ L) (hfΓ : ∀ γ ∈ Γ, ∀ v ∈ γ.atoms, f v = v) :
    Frege.IsProof Γ (L.map (mapAtoms f)) := by
  induction h with
  | nil => exact .nil
  | @hyp L₀ ψ _ hmem ih =>
    rw [List.map_cons, mapAtoms_eq_self (hfΓ ψ hmem)]
    exact ih.hyp hmem
  | ax _ hax ih => exact ih.ax (isAxiom_mapAtoms f hax)
  | @mp L₀ ψ χ _ h₁ h₂ ih =>
    exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem (f := mapAtoms f) h₂)

private theorem ef_isProof_mapAtoms {Γ L : List (Proposition ℕ)} {f : ℕ → ℕ}
    (h : EF.IsProof Γ ⊥ L)
    (hfΓ : ∀ γ ∈ Γ, ∀ v ∈ γ.atoms, f v = v)
    (hfinj : ∀ u ∈ Γ.flatMap Proposition.atoms ++ L.flatMap Proposition.atoms,
      ∀ v ∈ Γ.flatMap Proposition.atoms ++ L.flatMap Proposition.atoms,
      f u = f v → u = v) :
    EF.IsProof Γ ⊥ (L.map (mapAtoms f)) := by
  induction h with
  | nil => exact .nil
  | @hyp L₀ ψ _ hmem ih =>
    have hsub : ∀ x ∈ Γ.flatMap Proposition.atoms ++ L₀.flatMap Proposition.atoms,
        x ∈ Γ.flatMap Proposition.atoms ++ (ψ :: L₀).flatMap Proposition.atoms := by
      intro x hx
      rcases List.mem_append.1 hx with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_right _ h2)
    rw [List.map_cons, mapAtoms_eq_self (hfΓ ψ hmem)]
    exact (ih fun u hu v hv => hfinj u (hsub u hu) v (hsub v hv)).hyp hmem
  | @ax L₀ ψ _ hax ih =>
    have hsub : ∀ x ∈ Γ.flatMap Proposition.atoms ++ L₀.flatMap Proposition.atoms,
        x ∈ Γ.flatMap Proposition.atoms ++ (ψ :: L₀).flatMap Proposition.atoms := by
      intro x hx
      rcases List.mem_append.1 hx with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_right _ h2)
    exact (ih fun u hu v hv => hfinj u (hsub u hu) v (hsub v hv)).ax (isAxiom_mapAtoms f hax)
  | @mp L₀ ψ χ _ h₁ h₂ ih =>
    have hsub : ∀ x ∈ Γ.flatMap Proposition.atoms ++ L₀.flatMap Proposition.atoms,
        x ∈ Γ.flatMap Proposition.atoms ++ (χ :: L₀).flatMap Proposition.atoms := by
      intro x hx
      rcases List.mem_append.1 hx with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_right _ h2)
    exact (ih fun u hu v hv => hfinj u (hsub u hu) v (hsub v hv)).mp
      (List.mem_map_of_mem h₁) (List.mem_map_of_mem (f := mapAtoms f) h₂)
  | @ext L₀ v rhs _ hvrhs hvΓ _ hvL₀ ih =>
    let line := Frege.Formula.iff (.atom v) rhs
    have hsub : ∀ x ∈ Γ.flatMap Proposition.atoms ++ L₀.flatMap Proposition.atoms,
        x ∈ Γ.flatMap Proposition.atoms ++ (line :: L₀).flatMap Proposition.atoms := by
      intro x hx
      rcases List.mem_append.1 hx with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_right _ h2)
    have hv_mem : v ∈ Γ.flatMap Proposition.atoms ++ (line :: L₀).flatMap Proposition.atoms := by
      refine List.mem_append_right _ (List.mem_append_left _ ?_)
      simp [line, Frege.Formula.iff, Proposition.atoms]
    have ih' := ih fun u hu w hw => hfinj u (hsub u hu) w (hsub w hw)
    refine ih'.ext ?_ ?_ (by simp [Proposition.atoms]) ?_
    · rw [atoms_mapAtoms, List.mem_map]
      rintro ⟨u, hu, heq⟩
      have hu_mem : u ∈ Γ.flatMap Proposition.atoms ++ (line :: L₀).flatMap Proposition.atoms := by
        refine List.mem_append_right _ (List.mem_append_left _ ?_)
        simp only [line, Frege.Formula.iff, Proposition.atoms, List.mem_append]
        exact Or.inl (Or.inr hu)
      exact hvrhs (hfinj u hu_mem v hv_mem heq ▸ hu)
    · intro γ hγ hmem
      have hf_eq : f (f v) = f v := hfΓ γ hγ (f v) hmem
      have hfv_mem : f v ∈ Γ.flatMap Proposition.atoms ++ (line :: L₀).flatMap Proposition.atoms :=
        List.mem_append_left _ (List.mem_flatMap.2 ⟨γ, hγ, hmem⟩)
      exact hvΓ γ hγ (hfinj (f v) hfv_mem v hv_mem hf_eq ▸ hmem)
    · intro χ' hχ' hmem
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hχ'
      rw [atoms_mapAtoms, List.mem_map] at hmem
      obtain ⟨u, hu, heq⟩ := hmem
      have hu_mem : u ∈ Γ.flatMap Proposition.atoms ++ (line :: L₀).flatMap Proposition.atoms :=
        hsub u (List.mem_append_right _ (List.mem_flatMap.2 ⟨χ, hχ, hu⟩))
      exact hvL₀ χ hχ (hfinj u hu_mem v hv_mem heq ▸ hu)

private theorem length_atoms_le_size (F : Proposition ℕ) : F.atoms.length ≤ F.size := by
  induction F with
  | atom _ | falsum => simp [Proposition.atoms, Proposition.size]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [Proposition.atoms, Proposition.size, List.length_append]
    omega

private theorem length_flatMap_atoms_le_proofSize (L : List (Proposition ℕ)) :
    (L.flatMap Proposition.atoms).length ≤ Frege.proofSize L := by
  induction L with
  | nil => simp
  | cons F rest ih =>
    have hF := length_atoms_le_size F
    simp only [List.flatMap_cons, List.length_append, Frege.proofSize_cons]
    omega

private theorem length_encNat_le_length_encCNF {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.vars) :
    (encNat v).length ≤ (encCNF φ).length := by
  obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.1 hv
  have h1 : (encNat v).length ≤ (encProd encNat encBool (v, b)).length :=
    length_le_encProd_left encNat encBool (v, b)
  have h2 : (encProd encNat encBool (v, b)).length ≤ (encClause encNat c).length :=
    length_le_encList_of_mem (encProd encNat encBool) hb
  have h3 : (encClause encNat c).length ≤ (encCNF φ).length :=
    length_le_encList_of_mem (encClause encNat) hc
  exact h1.trans (h2.trans h3)

private theorem foldr_max_lt_two_pow {l : List ℕ} {N : ℕ}
    (hl : ∀ u ∈ l, (encNat u).length ≤ N) : l.foldr max 0 < 2 ^ N := by
  induction l with
  | nil => exact Nat.two_pow_pos N
  | cons u us ih =>
    simp only [List.foldr_cons, max_lt_iff]
    refine ⟨?_, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)⟩
    have hu := hl u List.mem_cons_self
    simp only [encNat_apply, Nat.size_eq_bits_len] at hu
    exact Nat.size_le.1 hu

private theorem le_foldr_max {l : List ℕ} {u : ℕ} (hu : u ∈ l) : u ≤ l.foldr max 0 := by
  induction l with
  | nil => nomatch hu
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hu with rfl | hu'
    · exact le_max_left _ _
    · exact (ih hu').trans (le_max_right _ _)

/-- Upper bound on the encoded bit-length of a proposition in terms of its size and atom
encoding bound. -/
theorem length_encProposition_le_of_atoms {F : Proposition ℕ} {B : ℕ}
    (hB : ∀ v ∈ F.atoms, (encNat v).length ≤ B) :
    (encProposition F).length ≤ (2 * B + 7) * F.size := by
  induction F with
  | atom v =>
    have hv := hB v (by simp only [Proposition.atoms, List.mem_singleton])
    simp only [length_encProposition_atom, Proposition.size]
    omega
  | falsum =>
    simp only [length_encProposition_falsum, Proposition.size]
    omega
  | and A₁ A₂ ih₁ ih₂ =>
    have h₁ := ih₁ fun v hv => hB v (by rw [Proposition.atoms]; exact List.mem_append_left _ hv)
    have h₂ :=
      ih₂ fun v hv => hB v (by rw [Proposition.atoms]; exact List.mem_append_right _ hv)
    rw [length_encProposition_and, Proposition.size]
    calc (encProposition A₁).length + (encProposition A₂).length + 7
        ≤ (2 * B + 7) * A₁.size + (2 * B + 7) * A₂.size + (2 * B + 7) * 1 := by omega
      _ = (2 * B + 7) * (A₁.size + A₂.size + 1) := by ring
  | or A₁ A₂ ih₁ ih₂ =>
    have h₁ := ih₁ fun v hv => hB v (by rw [Proposition.atoms]; exact List.mem_append_left _ hv)
    have h₂ :=
      ih₂ fun v hv => hB v (by rw [Proposition.atoms]; exact List.mem_append_right _ hv)
    rw [length_encProposition_or, Proposition.size]
    calc (encProposition A₁).length + (encProposition A₂).length + 7
        ≤ (2 * B + 7) * A₁.size + (2 * B + 7) * A₂.size + (2 * B + 7) * 1 := by omega
      _ = (2 * B + 7) * (A₁.size + A₂.size + 1) := by ring
  | imp A₁ A₂ ih₁ ih₂ =>
    have h₁ := ih₁ fun v hv => hB v (by rw [Proposition.atoms]; exact List.mem_append_left _ hv)
    have h₂ :=
      ih₂ fun v hv => hB v (by rw [Proposition.atoms]; exact List.mem_append_right _ hv)
    rw [length_encProposition_imp, Proposition.size]
    calc (encProposition A₁).length + (encProposition A₂).length + 7
        ≤ (2 * B + 7) * A₁.size + (2 * B + 7) * A₂.size + (2 * B + 7) * 1 := by omega
      _ = (2 * B + 7) * (A₁.size + A₂.size + 1) := by ring

private theorem length_encList_encProposition_le {L : List (Proposition ℕ)} {B : ℕ}
    (hB : ∀ F ∈ L, ∀ v ∈ F.atoms, (encNat v).length ≤ B) :
    (encList encProposition L).length ≤ (4 * B + 15) * Frege.proofSize L := by
  induction L with
  | nil => simp
  | cons F rest ih =>
    have hF := length_encProposition_le_of_atoms (hB F List.mem_cons_self)
    have hrest := ih fun G hG => hB G (List.mem_cons_of_mem _ hG)
    have hpos : 1 ≤ F.size := by cases F <;> simp only [Proposition.size] <;> omega
    simp only [encList_cons, length_delimit, List.length_append, Frege.proofSize_cons]
    calc 2 * (encProposition F).length + 1 + (encList encProposition rest).length
        ≤ 2 * ((2 * B + 7) * F.size) + F.size + (4 * B + 15) * Frege.proofSize rest := by omega
      _ = (4 * B + 15) * (F.size + Frege.proofSize rest) := by ring

private def compactAtomFn (φ : CNF ℕ) (pool : List ℕ) (v : ℕ) : ℕ :=
  if v ∈ φ.vars then v else (φ.vars.foldr max 0 + 1) + pool.idxOf v

private theorem compactAtomFn_eq_of_mem {φ : CNF ℕ} {pool : List ℕ} {v : ℕ} (hv : v ∈ φ.vars) :
    compactAtomFn φ pool v = v := by
  simp only [compactAtomFn, hv, ↓reduceIte]

private theorem compactAtomFn_inj {φ : CNF ℕ} {pool : List ℕ}
    {u v : ℕ} (hu : u ∈ φ.vars ∨ u ∈ pool) (hv : v ∈ φ.vars ∨ v ∈ pool)
    (heq : compactAtomFn φ pool u = compactAtomFn φ pool v) : u = v := by
  dsimp only [compactAtomFn] at heq
  by_cases huφ : u ∈ φ.vars <;> by_cases hvφ : v ∈ φ.vars
  · simp only [huφ, hvφ, ↓reduceIte] at heq
    exact heq
  · simp only [huφ, hvφ, ↓reduceIte] at heq
    have humax := le_foldr_max huφ
    omega
  · simp only [huφ, hvφ, ↓reduceIte] at heq
    have hvmax := le_foldr_max hvφ
    omega
  · simp only [huφ, hvφ, ↓reduceIte] at heq
    have hidx : pool.idxOf u = pool.idxOf v := by omega
    have hup : u ∈ pool := hu.resolve_left huφ
    have hvp : v ∈ pool := hv.resolve_left hvφ
    have hget_u : pool[pool.idxOf u]? = some u := List.getElem?_idxOf hup
    have hget_v : pool[pool.idxOf v]? = some v := List.getElem?_idxOf hvp
    exact Option.some.inj (hget_u.symm.trans (hidx ▸ hget_v))

private theorem length_encNat_compactAtomFn_le (φ : CNF ℕ) (L : List (Proposition ℕ))
    {v : ℕ} (hv : v ∈ L.flatMap Proposition.atoms) :
    (encNat (compactAtomFn φ (L.flatMap Proposition.atoms) v)).length ≤
      (encCNF φ).length + Frege.proofSize L + 1 := by
  dsimp only [compactAtomFn]
  split_ifs with hvφ
  · exact (length_encNat_le_length_encCNF hvφ).trans (by omega)
  · simp only [encNat_apply, Nat.size_eq_bits_len]
    refine Nat.size_le.2 ?_
    have hM : φ.vars.foldr max 0 + 1 ≤ 2 ^ (encCNF φ).length :=
      foldr_max_lt_two_pow fun u hu => length_encNat_le_length_encCNF hu
    have hidx : (L.flatMap Proposition.atoms).idxOf v < Frege.proofSize L :=
      (List.idxOf_lt_length_of_mem hv).trans_le (length_flatMap_atoms_le_proofSize L)
    have hpowS : Frege.proofSize L < 2 ^ Frege.proofSize L := Nat.lt_two_pow_self
    have h1 : 2 ^ (encCNF φ).length ≤ 2 ^ ((encCNF φ).length + Frege.proofSize L) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ Frege.proofSize L ≤ 2 ^ ((encCNF φ).length + Frege.proofSize L) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ]
    omega

private theorem proofSize_le_length_encList_encProposition (L : List (Proposition ℕ)) :
    Frege.proofSize L ≤ (encList encProposition L).length := by
  calc Frege.proofSize L
      = (L.map Proposition.size).sum := rfl
    _ ≤ (L.map fun F => (encProposition F).length).sum :=
        List.sum_le_sum fun F _ => F.size_le_length_encProposition
    _ ≤ (encList encProposition L).length := sum_length_le_length_encList encProposition L

/-- Every Frege refutation of `φ.map Clause.toFormula` of symbol size at most `s` compiles via atom
compaction into a `Frege.proofSystem` bit-string proof of length at most
`2 * (encCNF φ).length + 1 + (4 * ((encCNF φ).length + s + 1) + 15) * s`. -/
theorem Frege.exists_proofSystem_of_symbolSize {φ : CNF ℕ} {L : List (Proposition ℕ)} {s : ℕ}
    (hL : Frege.IsProof (φ.map Clause.toFormula) L) (hbot : (⊥ : Proposition ℕ) ∈ L)
    (hsize : Frege.proofSize L ≤ s) :
    ∃ π : List Bool, Frege.proofSystem π = φ ∧
      π.length ≤ 2 * (encCNF φ).length + 1 + (4 * ((encCNF φ).length + s + 1) + 15) * s := by
  let f := compactAtomFn φ (L.flatMap Proposition.atoms)
  let L' := L.map (mapAtoms f)
  have hfΓ : ∀ γ ∈ φ.map Clause.toFormula, ∀ v ∈ γ.atoms, f v = v := fun γ hγ v hv =>
    compactAtomFn_eq_of_mem (exists_mem_atoms_map_toFormula_iff.1 ⟨γ, hγ, hv⟩)
  have hL' : Frege.IsProof (φ.map Clause.toFormula) L' := frege_isProof_mapAtoms f hL hfΓ
  have hbot' : (⊥ : Proposition ℕ) ∈ L' := List.mem_map_of_mem (f := mapAtoms f) hbot
  refine ⟨encRefutationCertificate ⟨φ, L'⟩,
    Frege.proofSystem_encRefutationCertificate hL' hbot', ?_⟩
  have hB : ∀ F' ∈ L', ∀ w ∈ F'.atoms,
      (encNat w).length ≤ (encCNF φ).length + Frege.proofSize L + 1 := by
    intro F' hF' w hw
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hF'
    rw [atoms_mapAtoms, List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact length_encNat_compactAtomFn_le φ L (List.mem_flatMap.2 ⟨F, hF, hv⟩)
  have hlenL' := length_encList_encProposition_le hB
  rw [proofSize_map_mapAtoms] at hlenL'
  simp only [encRefutationCertificate_apply, encRefutationCertificateFields, length_encProd]
  have hsub2 : 4 * ((encCNF φ).length + Frege.proofSize L + 1) + 15 ≤
      4 * ((encCNF φ).length + s + 1) + 15 := by omega
  exact (Nat.add_le_add_left hlenL' _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul hsub2 hsize) _)

/-- **Cook–Reckhow polynomial boundedness of `Frege.proofSystem` is equivalent to
`Frege.SymbolPolynomiallyBounded`** [CookReckhow1979]. -/
theorem Frege.proofSystem_polynomiallyBounded_iff :
    Frege.proofSystem.PolynomiallyBounded ↔ Frege.SymbolPolynomiallyBounded := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨c, d, hdec⟩ :=
      refutationCertificateDecoder.computableInPolyTime.polyBounded_length.exists_le
    refine ⟨.C c * (p + 1) ^ d + 1, fun φ hφ => ?_⟩
    by_cases hnil : φ = [[]]
    · subst hnil
      refine ⟨[⊥], Frege.IsProof.nil.hyp (by simp [Clause.toFormula_nil]), List.mem_cons_self, ?_⟩
      simp only [Frege.proofSize_cons, Frege.proofSize_nil, Proposition.size, Polynomial.eval_add,
        Polynomial.eval_one]
      omega
    · obtain ⟨π, hπ, hlen⟩ := hp φ hφ
      change (if checkFrege (refutationCertificateDecoder.decode π) then _ else [[]]) = φ at hπ
      split_ifs at hπ with hchk
      · subst hπ
        obtain ⟨hL, hbot⟩ := (checkFrege_eq_true_iff _).1 hchk
        refine ⟨_, hL, hbot, ?_⟩
        have h1 := proofSize_le_length_encList_encProposition
          (refutationCertificateDecoder.decode π).lines
        have h2 := encRefutationCertificate_lines_length_le (refutationCertificateDecoder.decode π)
        have h3 := hdec π
        simp only [encBits_apply] at h3
        have h4 : c * (π.length + 1) ^ d ≤
            (.C c * (p + 1) ^ d : Polynomial ℕ).eval
              (encCNF (refutationCertificateDecoder.decode π).formula).length := by
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_one]
          exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
        simp only [Polynomial.eval_add, Polynomial.eval_one]
        exact (h1.trans (h2.trans (h3.trans h4))).trans (Nat.le_add_right _ 1)
      · exact absurd hπ.symm hnil
  · rintro ⟨p, hp⟩
    let q : Polynomial ℕ := 2 * .X + 1 + (4 * (.X + p + 1) + 15) * p
    refine ⟨q, fun φ hφ => ?_⟩
    obtain ⟨L, hL, hbot, hsize⟩ := hp φ hφ
    obtain ⟨π, hπ, hlen⟩ := Frege.exists_proofSystem_of_symbolSize hL hbot hsize
    refine ⟨π, hπ, hlen.trans_eq ?_⟩
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one, Polynomial.eval_X]

/-- Every Extended Frege refutation of `φ.map Clause.toFormula` of symbol size at most `s` compiles
via atom compaction into an `EF.proofSystem` bit-string proof of length at most
`2 * (encCNF φ).length + 1 + (4 * ((encCNF φ).length + s + 1) + 15) * s`. -/
theorem EF.exists_proofSystem_of_refutableInSize {φ : CNF ℕ} {s : ℕ}
    (h : EF.RefutableInSize (φ.map Clause.toFormula) s) :
    ∃ π : List Bool, EF.proofSystem π = φ ∧
      π.length ≤ 2 * (encCNF φ).length + 1 + (4 * ((encCNF φ).length + s + 1) + 15) * s := by
  obtain ⟨L, hL, hbot, hsize⟩ := h
  let pool := L.flatMap Proposition.atoms
  let f := compactAtomFn φ pool
  let L' := L.map (mapAtoms f)
  have hfΓ : ∀ γ ∈ φ.map Clause.toFormula, ∀ v ∈ γ.atoms, f v = v := fun γ hγ v hv =>
    compactAtomFn_eq_of_mem (exists_mem_atoms_map_toFormula_iff.1 ⟨γ, hγ, hv⟩)
  have hfinj : ∀ u ∈ (φ.map Clause.toFormula).flatMap Proposition.atoms ++ pool,
      ∀ v ∈ (φ.map Clause.toFormula).flatMap Proposition.atoms ++ pool,
      f u = f v → u = v := by
    intro u hu v hv heq
    have hu' : u ∈ φ.vars ∨ u ∈ pool :=
      (List.mem_append.1 hu).imp_left fun h =>
        let ⟨γ, hγ, huγ⟩ := List.mem_flatMap.1 h
        exists_mem_atoms_map_toFormula_iff.1 ⟨γ, hγ, huγ⟩
    have hv' : v ∈ φ.vars ∨ v ∈ pool :=
      (List.mem_append.1 hv).imp_left fun h =>
        let ⟨γ, hγ, hvγ⟩ := List.mem_flatMap.1 h
        exists_mem_atoms_map_toFormula_iff.1 ⟨γ, hγ, hvγ⟩
    exact compactAtomFn_inj hu' hv' heq
  have hL' : EF.IsProof (φ.map Clause.toFormula) ⊥ L' := ef_isProof_mapAtoms hL hfΓ hfinj
  have hbot' : (⊥ : Proposition ℕ) ∈ L' := List.mem_map_of_mem (f := mapAtoms f) hbot
  refine ⟨encRefutationCertificate ⟨φ, L'⟩,
    EF.proofSystem_encRefutationCertificate hL' hbot', ?_⟩
  have hB : ∀ F' ∈ L', ∀ w ∈ F'.atoms,
      (encNat w).length ≤ (encCNF φ).length + Frege.proofSize L + 1 := by
    intro F' hF' w hw
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hF'
    rw [atoms_mapAtoms, List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact length_encNat_compactAtomFn_le φ L (List.mem_flatMap.2 ⟨F, hF, hv⟩)
  have hlenL' := length_encList_encProposition_le hB
  rw [proofSize_map_mapAtoms] at hlenL'
  simp only [encRefutationCertificate_apply, encRefutationCertificateFields, length_encProd]
  have hsub2 : 4 * ((encCNF φ).length + Frege.proofSize L + 1) + 15 ≤
      4 * ((encCNF φ).length + s + 1) + 15 := by omega
  exact (Nat.add_le_add_left hlenL' _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul hsub2 hsize) _)

/-- **Cook–Reckhow polynomial boundedness of `EF.proofSystem` is equivalent to
`EF.PolynomiallyBounded`** [CookReckhow1979]. -/
theorem EF.proofSystem_polynomiallyBounded_iff :
    EF.proofSystem.PolynomiallyBounded ↔ EF.PolynomiallyBounded := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨c, d, hdec⟩ :=
      refutationCertificateDecoder.computableInPolyTime.polyBounded_length.exists_le
    refine ⟨.C c * (p + 1) ^ d + 1, fun φ hφ => ?_⟩
    by_cases hnil : φ = [[]]
    · subst hnil
      refine ⟨[⊥], (Frege.IsProof.nil.hyp (by simp [Clause.toFormula_nil])).toEF ⊥,
        List.mem_cons_self, ?_⟩
      simp only [Frege.proofSize_cons, Frege.proofSize_nil, Proposition.size, Polynomial.eval_add,
        Polynomial.eval_one]
      omega
    · obtain ⟨π, hπ, hlen⟩ := hp φ hφ
      change (if checkEF (refutationCertificateDecoder.decode π) then _ else [[]]) = φ at hπ
      split_ifs at hπ with hchk
      · subst hπ
        obtain ⟨hL, hbot⟩ := (checkEF_eq_true_iff _).1 hchk
        refine ⟨_, hL, hbot, ?_⟩
        have h1 := proofSize_le_length_encList_encProposition
          (refutationCertificateDecoder.decode π).lines
        have h2 := encRefutationCertificate_lines_length_le (refutationCertificateDecoder.decode π)
        have h3 := hdec π
        simp only [encBits_apply] at h3
        have h4 : c * (π.length + 1) ^ d ≤
            (.C c * (p + 1) ^ d : Polynomial ℕ).eval
              (encCNF (refutationCertificateDecoder.decode π).formula).length := by
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_one]
          exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
        simp only [Polynomial.eval_add, Polynomial.eval_one]
        exact (h1.trans (h2.trans (h3.trans h4))).trans (Nat.le_add_right _ 1)
      · exact absurd hπ.symm hnil
  · rintro ⟨p, hp⟩
    let q : Polynomial ℕ := 2 * .X + 1 + (4 * (.X + p + 1) + 15) * p
    refine ⟨q, fun φ hφ => ?_⟩
    obtain ⟨π, hπ, hlen⟩ := EF.exists_proofSystem_of_refutableInSize (hp φ hφ)
    refine ⟨π, hπ, hlen.trans (le_of_eq ?_)⟩
    simp [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_X]

/-! ### Consequences for optimality and `Frege` vs. `Extended Frege` -/

/-- **Frege does not simulate Extended Frege**, as a hypothesis [CookReckhow1979],
[Krajicek2019]: no polynomial bounds the `Frege.proofSystem` proof bit-length needed to translate
arbitrary `EF.proofSystem` refutations. -/
@[expose] def FregeNotSimulatesExtendedFrege : Prop :=
  ¬Frege.proofSystem.Simulates EF.proofSystem

/-- **Frege does not p-simulate Extended Frege**, as a hypothesis [CookReckhow1979],
[Krajicek2019]. -/
@[expose] def FregeNotPSimulatesExtendedFrege : Prop :=
  ¬Frege.proofSystem.PSimulates EF.proofSystem

/-- Failure of simulation implies failure of p-simulation between Frege and Extended Frege. -/
theorem FregeNotSimulatesExtendedFrege.not_psimulates (h : FregeNotSimulatesExtendedFrege) :
    FregeNotPSimulatesExtendedFrege :=
  fun hpsim => h hpsim.simulates

/-- **Separating Frege from Extended Frege implies superpolynomial Frege symbol-size lower bounds**:
if Frege were polynomially bounded in symbol size, `Frege.proofSystem` would be polynomially
bounded, hence optimal, and would therefore simulate `EF.proofSystem`. -/
theorem FregeNotSimulatesExtendedFrege.frege_superpolynomialSymbolLowerBound
    (h : FregeNotSimulatesExtendedFrege) : Frege.SuperpolynomialSymbolLowerBound :=
  fun hF => h ((Frege.proofSystem_polynomiallyBounded_iff.2 hF).isOptimal EF.proofSystem)

end Cslib.Logic.PL

namespace Cslib.Complexity.ProofSystem

open Cslib.Logic.PL

/-- **No optimal proof system for `UNSAT` implies superpolynomial Extended Frege lower bounds**
[KrajicekPudlak1989], [Krajicek2019]: if `EF` were polynomially bounded, `EF.proofSystem` would be
polynomially bounded and hence optimal. -/
theorem ef_superpolynomialLowerBound_of_not_exists_isOptimal
    (h : ¬∃ P : ProofSystem encCNF UNSAT, P.IsOptimal) :
    EF.SuperpolynomialLowerBound :=
  fun hEF => h ⟨EF.proofSystem, (EF.proofSystem_polynomiallyBounded_iff.2 hEF).isOptimal⟩

/-- **No optimal proof system for `UNSAT` implies superpolynomial Frege symbol-size lower
bounds.** -/
theorem frege_superpolynomialSymbolLowerBound_of_not_exists_isOptimal
    (h : ¬∃ P : ProofSystem encCNF UNSAT, P.IsOptimal) :
    Frege.SuperpolynomialSymbolLowerBound :=
  (ef_superpolynomialLowerBound_of_not_exists_isOptimal h).frege

end Cslib.Complexity.ProofSystem
