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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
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
* `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_lowerWith_pure`,
  `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_lowerWith_sample`,
  `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_lowerWith_bind_with`: uniform strict
  oracle PPT closure for lowered pure values, private sampling, and monadic bind.
* `Cslib.Probability.IsOraclePPTOn.of_eq`, `.seq`, `.map_discard`, `.optionElim`, `.sumElimSnd`,
  `.sumElim`: pointwise-equality, sequencing, result-discarding, and `Option`/`Sum`-dispatch
  combinators for uniform strict oracle PPT programs.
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

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Pointwise program equality preserves uniform strict oracle PPT. -/
theorem IsOraclePPTOn.of_eq {Op α β : Type} [DecidableEq Op]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {f g : α → WordOracleComp Op β}
    (hf : IsOraclePPTOn input output f) (h : ∀ a, f a = g a) :
    IsOraclePPTOn input output g :=
  hf.congr fun a _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) (h a)

/-- Sequence two uniform strict oracle PPT programs, discarding the first result. -/
theorem IsOraclePPTOn.seq {Op α β γ : Type} [DecidableEq Op]
    {input : α ↪ List Bool} {mid : β ↪ List Bool} {output : γ ↪ List Bool}
    {first : α → WordOracleComp Op β} {second : α → WordOracleComp Op γ}
    (hfirst : IsOraclePPTOn input mid first) (hsecond : IsOraclePPTOn input output second) :
    IsOraclePPTOn input output (fun a => first a >>= fun _ => second a) :=
  hfirst.bind_with (second := fun a _ => second a)
    (hsecond.preprocess (ComputableInPolyTime.fst input mid))

/-- Discard the result of a strict oracle PPT program and return a polynomial-time function of
the input. -/
theorem IsOraclePPTOn.map_discard {Op α β γ : Type} [DecidableEq Op]
    {input : α ↪ List Bool} {mid : β ↪ List Bool} {output : γ ↪ List Bool}
    {program : α → WordOracleComp Op β} {f : α → γ}
    (hprogram : IsOraclePPTOn input mid program)
    (hf : ComputableInPolyTime f input output) :
    IsOraclePPTOn input output (fun a => (fun _ => f a) <$> program a) :=
  hprogram.map_with (f := fun a _ => f a) (hf.comp (ComputableInPolyTime.fst input mid))

/-- Dispatch a uniform strict oracle PPT program on a polynomial-time `Option` value, supplying
the unwrapped payload to the `some` branch (`default` pads the unused branch and is never
returned). -/
theorem IsOraclePPTOn.optionElim {Op α β γ : Type} [DecidableEq Op]
    {input : α ↪ List Bool} {payload : β ↪ List Bool} {output : γ ↪ List Bool}
    (default : β) {opt : α → Option β} (hopt : ComputableInPolyTime opt input (encOption payload))
    {onNone : α → WordOracleComp Op γ} {onSome : α × β → WordOracleComp Op γ}
    (hNone : IsOraclePPTOn input output onNone)
    (hSome : IsOraclePPTOn (encProd input payload) output onSome) :
    IsOraclePPTOn input output (fun a => (opt a).elim (onNone a) fun b => onSome (a, b)) :=
  (IsOraclePPTOn.cond hopt.optionIsSome
    (hSome.preprocess (ComputableInPolyTime.id'.prod
      ((ComputableInPolyTime.optionGetD payload).comp
        (hopt.prod (ComputableInPolyTime.const default)))))
    hNone).of_eq fun a => by dsimp only [Function.comp_apply]; cases opt a <;> rfl

/-- Dispatch a uniform strict oracle PPT program on the `Sum` second component of its input pair
(`db`, `dc` pad the unused branches and are never returned). -/
theorem IsOraclePPTOn.sumElimSnd {Op α β γ δ : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool} {ed : δ ↪ List Bool}
    (db : β) (dc : γ) {onLeft : α × β → WordOracleComp Op δ}
    {onRight : α × γ → WordOracleComp Op δ}
    (hL : IsOraclePPTOn (encProd ea eb) ed onLeft)
    (hR : IsOraclePPTOn (encProd ea ec) ed onRight) :
    IsOraclePPTOn (encProd ea (encSum eb ec)) ed
      (fun z => z.2.elim (fun b => onLeft (z.1, b)) fun c => onRight (z.1, c)) :=
  (IsOraclePPTOn.cond
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const true)
      (ComputableInPolyTime.const false)).comp (ComputableInPolyTime.snd ea (encSum eb ec)))
    (hL.preprocess ((ComputableInPolyTime.fst ea _).prod
      ((ComputableInPolyTime.sumElim ComputableInPolyTime.id'
        (ComputableInPolyTime.const db)).comp (ComputableInPolyTime.snd ea _))))
    (hR.preprocess ((ComputableInPolyTime.fst ea _).prod
      ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const dc)
        ComputableInPolyTime.id').comp (ComputableInPolyTime.snd ea _))))).of_eq
    fun ⟨_, v⟩ => by cases v <;> rfl

/-- Dispatch a uniform strict oracle PPT program on a polynomial-time `Sum` value, supplying the
unwrapped payload to the selected branch (`dL`, `dR` pad the unused branches and are never
returned). -/
theorem IsOraclePPTOn.sumElim {Op α β γ δ : Type} [DecidableEq Op]
    {input : α ↪ List Bool} {encL : β ↪ List Bool} {encR : γ ↪ List Bool} {output : δ ↪ List Bool}
    (dL : β) (dR : γ) {s : α → β ⊕ γ} (hs : ComputableInPolyTime s input (encSum encL encR))
    {onLeft : α × β → WordOracleComp Op δ} {onRight : α × γ → WordOracleComp Op δ}
    (hL : IsOraclePPTOn (encProd input encL) output onLeft)
    (hR : IsOraclePPTOn (encProd input encR) output onRight) :
    IsOraclePPTOn input output
      (fun a => (s a).elim (fun b => onLeft (a, b)) fun c => onRight (a, c)) :=
  (IsOraclePPTOn.sumElimSnd dL dR hL hR).preprocess (ComputableInPolyTime.id'.prod hs)

end Cslib.Probability

namespace Cslib.Crypto.Protocols.UC
open Turing.MultiTapeTM Cslib.Probability

/-- A lowered `pure` value is uniform strict oracle PPT when computed in polynomial time. -/
theorem WordInterface.isOraclePPTOn_lowerWith_pure {ι α β : Type} {E : ι → Type}
    (I : WordInterface E) {input : α ↪ List Bool} {output : β ↪ List Bool}
    {limit : α → ℕ} {f : α → β} (hf : ComputableInPolyTime f input output) :
    IsOraclePPTOn (Operation := I.Channel) input output
      (fun a => ProbOracleComp.lowerWith I (limit a) (pure (f a))) :=
  hf.isOraclePPTOn

/-- A lowered private `ProbOracleComp.sample` is uniform strict oracle PPT when the sampled
closed program is uniform strict PPT. -/
theorem WordInterface.isOraclePPTOn_lowerWith_sample {ι α β : Type} {E : ι → Type}
    (I : WordInterface E) {input : α ↪ List Bool} {output : β ↪ List Bool}
    {limit : α → ℕ} {program : α → ProbComp β}
    (h : IsPPTOn input output program) :
    IsOraclePPTOn (Operation := I.Channel) input output
      (fun a => ProbOracleComp.lowerWith I (limit a) (ProbOracleComp.sample (program a))) :=
  h.isOraclePPTOn.of_eq fun _ => by
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample]

/-- Monadic bind of lowered typed oracle programs preserves uniform strict oracle PPT. -/
theorem WordInterface.isOraclePPTOn_lowerWith_bind_with {ι α β γ : Type} {E : ι → Type}
    (I : WordInterface E) {input : α ↪ List Bool} {mid : β ↪ List Bool} {output : γ ↪ List Bool}
    {limit : α → ℕ} {first : α → ProbOracleComp E β} {second : α → β → ProbOracleComp E γ}
    (hfirst : IsOraclePPTOn (Operation := I.Channel) input mid
      (fun a => ProbOracleComp.lowerWith I (limit a) (first a)))
    (hsecond : IsOraclePPTOn (Operation := I.Channel) (encProd input mid) output
      (fun p => ProbOracleComp.lowerWith I (limit p.1) (second p.1 p.2))) :
    IsOraclePPTOn (Operation := I.Channel) input output
      (fun a => ProbOracleComp.lowerWith I (limit a) (first a >>= second a)) :=
  (hfirst.bind_with (second := fun a b => ProbOracleComp.lowerWith I (limit a) (second a b))
    hsecond).of_eq fun _ => by
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]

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
