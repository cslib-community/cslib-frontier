/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.RealizePPT
public meta import Lean.Elab.Command

/-!
# Port, decoder, and state-codec generators for typed UC interfaces

Library infrastructure for UC constructions (`WordPort`, `WordCodec`, and `PPTCertificate`; no
cited result). Complements `enc_structure` and `enc_inductive` with declaration commands deriving
total `Turing.MultiTapeTM.Decoder`s and bijective payload `Equiv`s without repeating field tuples
or projection chains, together with shared codec and lowered-call certificate helpers.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordPort.ofDecoder`, `Cslib.Crypto.Protocols.UC.WordPort.ofEquiv`:
  construct a `WordPort` from total query and reply decoders (optionally transported along
  equivalences), inferring both word injections.
* `Cslib.Crypto.Protocols.UC.WordCodec.ofDecoder`: build a `WordCodec` from a total `Decoder`.
* `Cslib.Crypto.Protocols.UC.clampWord`: clamp a bitstring to `[]` if its length exceeds a bound.

## Declaration commands

* `dec_enc%`: extract the underlying encoding `α ↪ List Bool` from a term `d : Decoder enc`.
* `port_equiv%`, `port_equiv`: construct or declare an `Equiv` from a bijective pattern table.
* `dec_structure`: invoke `enc_structure` and declare its matching total `Decoder`.
* `dec_inductive`: invoke `enc_inductive` and declare its right-nested sum `Equiv`, matching total
  `Decoder`, and `@[simp] *_toSum_symm` bridge.

## Main results

* `Cslib.Crypto.Protocols.UC.WordCodec.computable_normalize_ofDecoder`: polynomial-time state-word
  normalization `enc ∘ decode` for `WordCodec.ofDecoder` (for `PPTCertificate.normalize`).
* `Cslib.Crypto.Protocols.UC.WordPort.isOraclePPTOn_netCall`: uniform strict oracle PPT for a
  lowered `queryNet` call on `WordInterface.net port`.
* `Cslib.Crypto.Protocols.UC.WordPort.lowerWith_pure`, `.lowerWith_sample`, `.lowerWith_bind`,
  `.lowerWith_queryPure`, `.lowerWith_forwardParty`: port-parameterized `ProbOracleComp.lowerWith`
  combinators over `WordInterface.net port`.
* `Cslib.Crypto.Protocols.UC.clampWord_clampWord`: clamping an already-clamped word is idempotent.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_clampWord`: clamping a word to a unary bound is
  computable in polynomial time.
-/

public section

namespace Cslib.Crypto.Protocols.UC
open Turing.MultiTapeTM Cslib.Probability

/-- Construct a `WordPort` from total query and reply decoders, inferring both injections. -/
abbrev WordPort.ofDecoder {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (dQ : Decoder encQ) (dR : Decoder encR) : WordPort Q R := ⟨encQ, dQ, encR, dR⟩

/-- Construct a `WordPort` by transporting total decoders along payload equivalences. -/
abbrev WordPort.ofEquiv {Q R Q' R' : Type} {encQ : Q' ↪ List Bool} {encR : R' ↪ List Bool}
    (eQ : Q ≃ Q') (dQ : Decoder encQ) (eR : R ≃ R') (dR : Decoder encR) : WordPort Q R :=
  WordPort.ofDecoder (dQ.mapEquiv eQ) (dR.mapEquiv eR)

/-- Build a `WordCodec` from a total `Decoder`. -/
abbrev WordCodec.ofDecoder {α : Type} {enc : α ↪ List Bool} (D : Decoder enc) : WordCodec α :=
  ⟨enc, D.decode, D.decode_enc⟩

/-- Polynomial-time state-word normalization `enc ∘ decode` for `WordCodec.ofDecoder`. -/
theorem WordCodec.computable_normalize_ofDecoder {n : ℕ} {α : Type} {enc : α ↪ List Bool}
    (D : Decoder enc) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        (WordCodec.ofDecoder D).enc ((WordCodec.ofDecoder D).decode x.2))
      (encProd (encPPTParam n) encBits) encBits :=
  D.computableInPolyTime.encoding_comp.comp (ComputableInPolyTime.snd (encPPTParam n) encBits)

/-- Lowered `queryNet` call on `WordInterface.net port` is uniform strict oracle PPT. -/
@[fun_prop]
theorem WordPort.isOraclePPTOn_netCall {Q R α : Type} (port : WordPort Q R)
    {input : α ↪ List Bool} {q : α → Q} {limit : α → ℕ}
    (hq : ComputableInPolyTime q input port.query)
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn (Operation := Unit) input port.reply
      (fun a => ProbOracleComp.lowerWith (WordInterface.net port) (limit a) (queryNet (q a))) :=
  ((IsOraclePPTOn.query_take () hq.encoding_comp hlimit).map
    port.replyDecoder.computableInPolyTime).congr fun _ _ _ _ => by
      simp only [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery, WordInterface.net]

/-- Lifting a deterministic polynomial-time output into `WordInterface.net port` via
`ProbOracleComp.lowerWith` is uniform strict oracle PPT. -/
theorem WordPort.lowerWith_pure {Q R α β : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} {f : α → β} (hf : ComputableInPolyTime f ea eb) :
    IsOraclePPTOn (Operation := Unit) ea eb fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x) (pure (f x)) :=
  hf.isOraclePPTOn.congr fun _ _ _ _ => by rw [ProbOracleComp.lowerWith_pure]; rfl

/-- Lifting a uniform strict-PPT `ProbComp` sampler into `WordInterface.net port` via
`ProbOracleComp.lowerWith` is uniform strict oracle PPT. -/
theorem WordPort.lowerWith_sample {Q R α β : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} {p : α → ProbComp β} (hp : IsPPTOn ea eb p) :
    IsOraclePPTOn (Operation := Unit) ea eb fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x)
        (ProbOracleComp.sample (p x)) :=
  (hp.isOraclePPTOn (Operation := Unit)).congr fun _ _ _ _ => by
    rw [ProbOracleComp.lowerWith_sample]; rfl

/-- Monadic `bind` under `WordInterface.net port` preserves uniform strict oracle PPT with
captured input. -/
theorem WordPort.lowerWith_bind {Q R α β γ : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {p : α → ProbOracleComp (netSpec Q R) β}
    {k : α → β → ProbOracleComp (netSpec Q R) γ}
    (hp : IsOraclePPTOn ea eb fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x) (p x))
    (hk : IsOraclePPTOn (encProd ea eb) ec fun z =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim z.1) (k z.1 z.2)) :
    IsOraclePPTOn (Operation := Unit) ea ec fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x) (p x >>= k x) :=
  (hp.bind_with hk).congr fun _ _ _ _ => by rw [ProbOracleComp.lowerWith_bind]

/-- A lowered `queryNet` call followed by a deterministic polynomial-time output under
`WordInterface.net port` is uniform strict oracle PPT. -/
theorem WordPort.lowerWith_queryPure {Q R α γ : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {q : α → Q} {out : α → γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea port.query)
    (hout : ComputableInPolyTime out ea ec) :
    IsOraclePPTOn (Operation := Unit) ea ec fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x)
        (queryNet (q x) >>= fun _ => pure (out x)) :=
  port.lowerWith_bind (port.isOraclePPTOn_netCall hq hlim)
    (port.lowerWith_pure (hout.comp (ComputableInPolyTime.fst ea port.reply)))

/-- Forwarding a left-injected party query over `WordPort.sum partyPort backPort`, retaining a
party reply, mapping non-party replies to `.inl none`, and preserving the encoded state is uniform
strict oracle PPT. -/
theorem WordPort.lowerWith_forwardParty {PQ PO BQ BR NQ NR α S : Type}
    (partyPort : WordPort PQ (Option PO)) (backPort : WordPort BQ BR)
    (netPort : WordPort NQ NR)
    {ea : α ↪ List Bool} {es : S ↪ List Bool}
    {lim : α → ℕ} {state : α → S}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hstate : ComputableInPolyTime state ea es) :
    IsOraclePPTOn (Operation := Unit) (encProd ea partyPort.query)
      (encProd (WordPort.sum partyPort netPort).reply es)
      fun x =>
        ProbOracleComp.lowerWith (WordInterface.net (WordPort.sum partyPort backPort)) (lim x.1)
          (queryNet (.inl x.2) >>= fun r =>
            match r with
            | .inl o => pure (.inl o, state x.1)
            | .inr _ => pure (.inl none, state x.1)) := by
  have hq : ComputableInPolyTime (fun x : α × PQ => (.inl x.2 : PQ ⊕ BQ))
      (encProd ea partyPort.query) (WordPort.sum partyPort backPort).query := by
    unfold WordPort.sum
    realize_ppt
  have hOut : ComputableInPolyTime
      (fun z : (α × PQ) × (Option PO ⊕ BR) =>
        (Sum.elim Sum.inl (fun _ => (.inl none : Option PO ⊕ NR)) z.2, state z.1.1))
      (encProd (encProd ea partyPort.query) (WordPort.sum partyPort backPort).reply)
      (encProd (WordPort.sum partyPort netPort).reply es) := by
    unfold WordPort.sum
    realize_ppt
  exact (WordPort.sum partyPort backPort).lowerWith_bind
    ((WordPort.sum partyPort backPort).isOraclePPTOn_netCall hq (by realize_ppt))
    (((WordPort.sum partyPort backPort).lowerWith_pure
      (lim := fun z => lim z.1.1) hOut).congr fun z _ _ _ => by cases z.2 <;> rfl)

/-- Clamp a bitstring to `[]` if its length exceeds `bound`. -/
@[expose] def clampWord (bound : ℕ) (w : List Bool) : List Bool :=
  if w.length ≤ bound then w else []

/-- Clamping is the identity on words of length at most `bound`. -/
theorem clampWord_of_le {bound : ℕ} {w : List Bool} (h : w.length ≤ bound) :
    clampWord bound w = w := by
  simp only [clampWord, h, ↓reduceIte]

/-- A clamped word has at most `bound` bits. -/
theorem length_clampWord_le (bound : ℕ) (w : List Bool) : (clampWord bound w).length ≤ bound := by
  unfold clampWord
  split_ifs with h
  · exact h
  · exact Nat.zero_le _

/-- Clamping an already-clamped word is idempotent. -/
theorem clampWord_clampWord (bound : ℕ) (w : List Bool) :
    clampWord bound (clampWord bound w) = clampWord bound w :=
  clampWord_of_le (length_clampWord_le bound w)

/-- Clamping a computed word to a computed unary bound is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_clampWord {α : Type} {enc : α ↪ List Bool}
    {bound : α → ℕ} {w : α → List Bool} (hb : ComputableInPolyTime bound enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => clampWord (bound a) (w a)) enc encBits :=
  ComputableInPolyTime.ite_decide ((ComputableInPolyTime.length_bits_comp hw).unary_le' hb) hw
    (.const [])

end Cslib.Crypto.Protocols.UC

end

public meta section

namespace Cslib.Crypto.Protocols.UC.PortCodec
open Lean Elab Command Term Meta

/-- Extract the underlying encoding `enc : α ↪ List Bool` from a term `d : Decoder enc`. -/
syntax (name := decEncTerm) "dec_enc%" term:max : term
/-- Elaborator for `dec_enc%`. -/
@[term_elab decEncTerm] def elabDecEncTerm : TermElab := fun stx _ => do
  let `(dec_enc% $d) := stx | throwUnsupportedSyntax
  let dExpr ← Term.elabTerm d none; Term.synthesizeSyntheticMVarsNoPostponing
  let dTy ← whnf (← instantiateMVars (← inferType dExpr))
  let some (_, enc) := dTy.app2? ``Turing.MultiTapeTM.Decoder |
    throwErrorAt d "dec_enc%: expected a `Turing.MultiTapeTM.Decoder`, got{indentExpr dTy}"
  Core.betaReduce enc

/-- One bidirectional pattern arm `| lhs <=> rhs` of `port_equiv` / `port_equiv%`. -/
syntax portEquivArm := " | " term " <=> " term
/-- Construct an `Equiv` from a bijective pattern table `| lhs <=> rhs`. -/
syntax (name := portEquivTerm) "port_equiv%" "(" term:26 " ≃ " term ")" portEquivArm+ : term
/-- Macro expander for `port_equiv%`. -/
@[macro portEquivTerm] def expandPortEquivTerm : Macro := fun stx => do
  let `(port_equiv% ($A ≃ $B) $arms:portEquivArm*) := stx | Macro.throwUnsupported
  let mut (lhss, rhss) := ((#[] : Array Term), (#[] : Array Term))
  for arm in arms do
    let `(portEquivArm| | $l <=> $r) := arm | Macro.throwUnsupported
    lhss := lhss.push l; rhss := rhss.push r
  let toAlts ← lhss.zipWithM (fun l r => `(Lean.Parser.Term.matchAltExpr| | $l => $r)) rhss
  let invAlts ← rhss.zipWithM (fun r l => `(Lean.Parser.Term.matchAltExpr| | $r => $l)) lhss
  let leftAlts ← lhss.mapM fun l => `(Lean.Parser.Term.matchAltExpr| | $l => (rfl : ($l : $A) = _))
  let rightAlts ← rhss.mapM fun r => `(Lean.Parser.Term.matchAltExpr| | $r => (rfl : ($r : $B) = _))
  `(({ toFun := fun $toAlts:matchAlt*, invFun := fun $invAlts:matchAlt*,
       left_inv := fun $leftAlts:matchAlt*, right_inv := fun $rightAlts:matchAlt* } : $A ≃ $B))

/-- Declare an `Equiv` from a bijective pattern table `| lhs <=> rhs`. -/
syntax (name := portEquivCmd) declModifiers "port_equiv " ident " : " term:26 " ≃ " term " where"
  portEquivArm+ : command
/-- Macro expander for `port_equiv`. -/
@[macro portEquivCmd] def expandPortEquivCmd : Macro := fun stx => do
  let `($mods:declModifiers port_equiv $name:ident : $A ≃ $B where $arms:portEquivArm*) := stx |
    Macro.throwUnsupported
  `($mods:declModifiers def $name : $A ≃ $B := port_equiv% ($A ≃ $B) $arms:portEquivArm*)

private def foldRight (empty : MacroM Term) (comb : Term → Term → MacroM Term)
    (xs : Array Term) : MacroM Term := if xs.isEmpty then empty else xs.pop.foldrM comb xs.back!

private def freshIdent (base : Name) : CommandElabM Ident := do
  return mkIdent (← withFreshMacroScope <| MonadQuotation.addMacroScope base)

/-- Declare `enc_structure encName` and its total `Decoder` `decName` from field decoders. -/
syntax (name := decStructureCmd) (docComment)? (visibility)?
  "dec_structure " ident ident " : " term " where " (ident " : " term:max),+ : command
/-- Elaborator for `dec_structure`. -/
@[command_elab decStructureCmd] def elabDecStructure : CommandElab := fun stx => do
  let `($[$doc:docComment]? $[$vis?:visibility]?
      dec_structure $encName:ident $decName:ident : $S:term where
      $[$fs:ident : $ds:term],*) := stx | throwUnsupportedSyntax
  let (fs, ds) := (fs.map (⟨·⟩ : _ → Ident), ds.map (⟨·⟩ : _ → Term))
  let vis : TSyntax ``Lean.Parser.Command.visibility ← match vis? with
    | some v => pure v
    | none => `(visibility| public)
  let isPriv := match vis with | `(visibility| private) => true | _ => false
  let encFields ← ds.mapM fun d => `(dec_enc% $d)
  elabCommand (← `($[$doc]? $vis:visibility enc_structure $encName : $S where
    $[$fs:ident : ($encFields:term)],*))
  let (n, p, s) := (fs.size, ← freshIdent `p, ← freshIdent `s)
  let comps ← (Array.range n).mapM fun i => do
    let mut t : Term := p; for _ in [0:i] do t ← `(($t).2)
    if i + 1 < n then `(($t).1) else pure t
  let reads := fs.map fun f => (⟨mkNode ``Lean.Parser.Term.proj #[s, mkAtom ".", f]⟩ : Term)
  let toTuple ← liftMacroM <| foldRight `(()) (fun a b => `(($a, $b))) reads
  let pairDec ← liftMacroM <| foldRight `(Turing.MultiTapeTM.Decoder.unit)
    (fun a b => `(Turing.MultiTapeTM.Decoder.pair $a $b)) ds
  let body ← `(($pairDec).map (fun $p => { $[$fs:ident := $comps],* })
    (fun $s => $toTuple) (fun _ => rfl) fun _ => rfl)
  if isPriv then
    elabCommand (← `($vis:visibility def $decName : Turing.MultiTapeTM.Decoder $encName := $body))
  else
    elabCommand (← `(@[expose] $vis:visibility def $decName :
      Turing.MultiTapeTM.Decoder $encName := $body))
    addDocStringCore ((← getCurrNamespace) ++ decName.getId) s!"Total decoder for `{encName}`."

private def injectSum (t : Term) (i n : Nat) : MacroM Term := do
  let mut r := t; if i + 1 < n then r ← `(Sum.inl $r)
  for _ in [0:i] do r ← `(Sum.inr $r)
  return r

/-- Declare `enc_inductive encName`, sum `equivName`, total `Decoder` `decName`, and simp lemma. -/
syntax (name := decInductiveCmd) (docComment)?
  "dec_inductive " ident ident ident " : " ident " where" (" | " ident (" : " term:max,+)?)+ :
  command
/-- Elaborator for `dec_inductive`. -/
@[command_elab decInductiveCmd] def elabDecInductive : CommandElab := fun stx => do
  let `($[$doc:docComment]? dec_inductive $encName:ident $decName:ident $equivName:ident :
      $T:ident where $[ | $cs:ident $[: $dss,*]?]*) := stx | throwUnsupportedSyntax
  let n := cs.size
  let decss := dss.map fun o => (o.map fun xs => xs.getElems.map (⟨·⟩ : _ → Term)).getD #[]
  let encOpt ← decss.mapM fun ds => if ds.isEmpty then return none else
    return some (Syntax.TSepArray.ofElems (← ds.mapM fun d => `(term| (dec_enc% $d))))
  elabCommand (← `($[$doc]? enc_inductive $encName : $T where $[ | $cs:ident $[: $encOpt,*]?]*))
  let toSum := mkIdent (encName.getId.appendAfter "_toSum")
  let elimName := mkIdent (encName.getId.appendAfter "_elim")
  elabCommand (← `(attribute [nolint defsWithUnderscore] $toSum $elimName))
  let sumTy ← liftTermElabM do
    let some c := (← getEnv).find? ((← getCurrNamespace) ++ toSum.getId) |
      throwError "dec_inductive: missing `{toSum}`"
    let .forallE _ _ body _ ← whnfR (← instantiateMVars c.type) |
      throwError "dec_inductive: unexpected type for `{toSum}`"
    PrettyPrinter.delab body
  let mkTuple := foldRight `(()) (fun a b => `(($a, $b)))
  let invAlts ← (Array.range n).mapM fun i => do
    let xs ← (Array.range decss[i]!.size).mapM fun j => freshIdent (Name.mkSimple s!"x{j}")
    let pat ← liftMacroM do
      let inner ← if xs.isEmpty then `(_) else mkTuple xs
      injectSum inner i n
    let rhs : Term := Syntax.mkApp (mkIdent (T.getId ++ cs[i]!.getId)) xs
    `(Lean.Parser.Term.matchAltExpr| | $pat => $rhs)
  let rightAlts ← liftMacroM <| (Array.range n).mapM fun i => do
    let wilds ← (Array.range decss[i]!.size).mapM fun _ => `(_)
    `(Lean.Parser.Term.matchAltExpr| | $(← injectSum (← mkTuple wilds) i n) => rfl)
  elabCommand (← `(@[expose] public def $equivName : $T ≃ $sumTy where
    toFun := $toSum
    invFun := fun $invAlts:matchAlt*
    left_inv x := by cases x <;> rfl
    right_inv := fun $rightAlts:matchAlt*))
  addDocStringCore ((← getCurrNamespace) ++ equivName.getId) s!"Sum equivalence for `{T}`."
  let payDecs ← liftMacroM <| decss.mapM <| foldRight `(Turing.MultiTapeTM.Decoder.unit)
    (fun a b => `(Turing.MultiTapeTM.Decoder.pair $a $b))
  let sumDec ← liftMacroM <| foldRight `(Turing.MultiTapeTM.Decoder.unit)
    (fun a b => `(Turing.MultiTapeTM.Decoder.sum $a $b)) payDecs
  elabCommand (← `(@[expose] public def $decName : Turing.MultiTapeTM.Decoder $encName :=
    ($sumDec).mapEquiv $equivName))
  addDocStringCore ((← getCurrNamespace) ++ decName.getId) s!"Total decoder for `{encName}`."
  let symmApply := mkIdent (encName.getId.appendAfter "_toSum_symm")
  elabCommand (← `(@[simp] public theorem $symmApply (a : $sumTy) :
      $toSum (($equivName).symm a) = a := ($equivName).apply_symm_apply a))
  addDocStringCore ((← getCurrNamespace) ++ symmApply.getId)
    s!"Applying `{toSum}` to `{equivName}.symm a` returns `a`."

end Cslib.Crypto.Protocols.UC.PortCodec
end
