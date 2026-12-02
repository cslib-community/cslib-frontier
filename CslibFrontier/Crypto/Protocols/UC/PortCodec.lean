/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public meta import Lean.Elab.Command

/-!
# Port, decoder, and state-codec generators for typed UC interfaces

Library infrastructure for UC constructions (`WordPort`, `WordCodec`, and `PPTCertificate`; no
cited result). Complements `enc_structure` with declaration commands deriving total
`Turing.MultiTapeTM.Decoder`s and bijective payload `Equiv`s without repeating field tuples or
projection chains, together with shared codec and lowered-call certificate helpers.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordPort.ofDecoder`, `Cslib.Crypto.Protocols.UC.WordPort.ofEquiv`:
  construct a `WordPort` from total query and reply decoders (optionally transported along
  equivalences), inferring both word injections.
* `Cslib.Crypto.Protocols.UC.WordCodec.ofDecoder`: build a `WordCodec` from a total `Decoder`.
* `dec_enc%`: extract the underlying encoding `α ↪ List Bool` from a term `d : Decoder enc`.
* `port_equiv%`, `port_equiv`: construct or declare an `Equiv` from a bijective pattern table.
* `dec_structure`: invoke `enc_structure` and declare its matching total `Decoder`.

## Main results

* `Cslib.Crypto.Protocols.UC.WordCodec.computable_normalize_ofDecoder`: polynomial-time state-word
  normalization `enc ∘ decode` for `WordCodec.ofDecoder` (for `PPTCertificate.normalize`).
* `Cslib.Crypto.Protocols.UC.WordPort.isOraclePPTOn_netCall`: uniform strict oracle PPT for a
  lowered `queryNet` call on `WordInterface.net port`.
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
  return enc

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
syntax (name := decStructureCmd) (docComment)? (visibility)? ("protected")?
  "dec_structure " ident ident " : " term " where " (ident " : " term:max),+ : command
/-- Elaborator for `dec_structure`. -/
@[command_elab decStructureCmd] def elabDecStructure : CommandElab := fun stx => do
  let `($[$doc:docComment]? $[$vis?:visibility]? $[protected%$prot?]?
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
  else if prot?.isSome then
    elabCommand (← `(@[expose] $vis:visibility protected def $decName :
      Turing.MultiTapeTM.Decoder $encName := $body))
    addDocStringCore ((← getCurrNamespace) ++ decName.getId) s!"Total decoder for `{encName}`."
  else
    elabCommand (← `(@[expose] $vis:visibility def $decName :
      Turing.MultiTapeTM.Decoder $encName := $body))
    addDocStringCore ((← getCurrNamespace) ++ decName.getId) s!"Total decoder for `{encName}`."

end Cslib.Crypto.Protocols.UC.PortCodec
end
