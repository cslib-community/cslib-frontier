/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.PolyTime

/-!
# Certified Word Ports and Strict-PPT Emulation for Malicious `fAuthGMW`-Hybrid GMW

Upgrades `maliciousGMWAuthProtocol n wIn wOut C := compose (maliciousGMWAuthHybrid n wIn wOut C)
(fAuthGMW n (gmwCap n wIn wOut C)).toProtocol` from call-bounded `Realizes` to uniform strict-PPT
`Computational.EmulatesOn` against `fsfe (MPC.circuitFunctionality n wIn wOut C)` with zero
computational hardness assumption and completely unrestricted adversary and tester profiles
(`Computational.Profile.all`), for every `n ≥ 1` (`[NeZero n]`), `wIn`, `wOut`, and Boolean circuit
`C : Circuit Boolean.signature (n * wIn) (n * wOut)`.

## Port layout and finite clamping

* Every port uses `WordPort.party`, `WordPort.sum`, and `WordPort.ofEquiv` so `gmwRealNetPort`
  matches `Computational.outerNetPort` and composes with future realizations of `fAuthGMW`.
* Although `AuthGMWInput n` and `AuthGMWBackQ n` carry binary-encoded wire IDs `w : ℕ`, every
  `fAuthGMW` transition ignores wire IDs `≥ M := gmwCapVal n wIn wOut C`. Clamping every `w : ℕ`
  via `clampFin M w = min w M ∈ Fin (M + 1)` is computable in polynomial time and preserves
  `maliciousGMWAuthSim`'s behavior identically on every state.
* Combined with the finite simulator state `BoundedAuthState n (gmwCapVal n wIn wOut C)`, finite
  branch dispatch (`IsOraclePPTOn.finite_cases`) certifies `maliciousGMWAuthSimCertificate` with
  constant reply and state length bounds, yielding `isPPT_compSim_maliciousGMWAuthSim` via
  `PPTCertificate.isPPT_comp_of_replyBounded_boundedState`.

Scoped to this library's static-corruption, fixed-party, single-session, pull-based word model
(certifying the simulator, composed adversary, and testers; ideal `fAuthGMW` and selective
delivery/abort are model assumptions); no equivalence with polynomial-time ITM UC ([Canetti2020])
is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gmwPartyPort`, `Cslib.Crypto.Protocols.UC.gmwSFEBackPort`,
  `Cslib.Crypto.Protocols.UC.gmwIdealNetPort`, `Cslib.Crypto.Protocols.UC.gmwHybridNetPort`,
  `Cslib.Crypto.Protocols.UC.authGMWPartyPort`, `Cslib.Crypto.Protocols.UC.authGMWBackPort`,
  `Cslib.Crypto.Protocols.UC.gmwRealNetPort`: certified binary word ports.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSimCertificate`: uniform strict-PPT `PPTCertificate`
  for `maliciousGMWAuthSim n wIn wOut C`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthTarget`: unrestricted `Computational.Profile`s.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWAuthSim`: constant reply bound and
  unrestricted PPT simulator composition.
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWAuth_compSim_eq`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_witness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_emulatesOn`: exact pointwise law equality and
  uniform strict-PPT `Computational.EmulatesOn`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC emulation framework
  (here in this library's static pull-based word model, not ITM UC).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.BitString Cslib.Probability Turing.MultiTapeTM

/-! ### Finite-function decoder and payload equivalences -/

/-- Head-tail equivalence `(Fin (k + 1) → α) ≃ α × (Fin k → α)` used to encode fixed-length
tuples and `BitString k` recursively. -/
@[expose] def finSuccEquiv (α : Type) (k : ℕ) : (Fin (k + 1) → α) ≃ α × (Fin k → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := funext fun i => by cases i using Fin.cases <;> rfl
  right_inv _ := rfl

/-- Recursive framed binary encoding of `Fin k → α` via `encProd` and `finSuccEquiv`. -/
@[expose] def finFnEnc {α : Type} (enc : α ↪ List Bool) : (k : ℕ) → (Fin k → α) ↪ List Bool
  | 0 => ⟨fun _ => [], fun _ _ _ => funext fun i => i.elim0⟩
  | k + 1 => (finSuccEquiv α k).toEmbedding.trans (encProd enc (finFnEnc enc k))

/-- Total polynomial-time decoder for `finFnEnc enc k`. -/
@[expose] def finFnDecoder {α : Type} {enc : α ↪ List Bool} (D : Decoder enc) :
    (k : ℕ) → Decoder (finFnEnc enc k)
  | 0 => Decoder.unit.map (fun _ => Fin.elim0) (fun _ => ()) (fun _ => funext fun i => i.elim0)
      (fun _ => rfl)
  | k + 1 => (D.pair (finFnDecoder D k)).mapEquiv (finSuccEquiv α k)

/-- Bijective payload representation of `SFEInput α` as `Option α` (`query ↦ none`,
`input x ↦ some x`). -/
@[expose] def sfeInputEquiv (α : Type) : SFEInput α ≃ Option α where
  toFun | .query => none | .input x => some x
  invFun | none => .query | some x => .input x
  left_inv | .query => rfl | .input _ => rfl
  right_inv | none => rfl | some _ => rfl

/-- Bijective payload representation of `SFEOutput α` as `Option α` (`aborted ↦ none`,
`output y ↦ some y`). -/
@[expose] def sfeOutputEquiv (α : Type) : SFEOutput α ≃ Option α where
  toFun | .aborted => none | .output y => some y
  invFun | none => .aborted | some y => .output y
  left_inv | .aborted => rfl | .output _ => rfl
  right_inv | none => rfl | some _ => rfl

/-- Bijective payload representation of `SFEBackdoor n` as `Option (Option (Fin n))`
(`query ↦ none`, `abort ↦ some none`, `deliver i ↦ some (some i)`). -/
@[expose] def sfeBackdoorEquiv (n : ℕ) : SFEBackdoor n ≃ Option (Option (Fin n)) where
  toFun | .query => none | .abort => some none | .deliver i => some (some i)
  invFun | none => .query | some none => .abort | some (some i) => .deliver i
  left_inv | .query => rfl | .abort => rfl | .deliver _ => rfl
  right_inv | none => rfl | some none => rfl | some (some _) => rfl

/-- Bijective payload representation of `SFEStatus n` as `(submitted, delivered, aborted)`. -/
@[expose] def sfeStatusEquiv (n : ℕ) : SFEStatus n ≃ (Fin n → Bool) × (Fin n → Bool) × Bool where
  toFun s := (s.submitted, s.delivered, s.aborted)
  invFun | (sub, del, ab) => ⟨sub, del, ab⟩
  left_inv _ := rfl
  right_inv | (_, _, _) => rfl

/-- Bijective payload representation of `SFEBackdoorReply n` as `Option (SFEStatus n)`. -/
@[expose] def sfeBackdoorReplyEquiv (n : ℕ) : SFEBackdoorReply n ≃ Option (SFEStatus n) where
  toFun | .ack => none | .status s => some s
  invFun | none => .ack | some s => .status s
  left_inv | .ack => rfl | .status _ => rfl
  right_inv | none => rfl | some _ => rfl

/-- Sum-product representation of `AuthGMWGateOp` parameterized by wire-ID type `W`. -/
abbrev GateOpRep (W : Type) := (Bool ⊕ W) ⊕ ((W × W) ⊕ (W × W))

/-- Sum-product representation of `AuthGMWWireOp n` parameterized by wire-ID type `W`. -/
abbrev WireOpRep (n : ℕ) (W : Type) := Fin n ⊕ GateOpRep W

/-- Sum-product representation of `AuthGMWInput n` parameterized by wire-ID type `W`. -/
abbrev AuthInRep (n : ℕ) (W : Type) :=
  ((W × Fin n × Bool) ⊕ (W × GateOpRep W)) ⊕ ((W × Fin n) ⊕ (W ⊕ W))

/-- Sum-product representation of `AuthGMWBackQ n` parameterized by wire-ID type `W`. -/
abbrev AuthBackQRep (n : ℕ) (W : Type) :=
  ((W × WireOpRep n W) ⊕ (W × Fin n)) ⊕ (((W × WireOpRep n W) ⊕ (W × Fin n)) ⊕ Unit)

/-- Sum-product representation of `AuthGMWBackR n`. -/
abbrev AuthBackRRep (n : ℕ) :=
  Option (((Fin n → Bool) × Bool × Bool) ⊕ ((Fin n → Bool) × Bool × Bool))

/-- Bijective payload representation of `AuthGMWGateOp` as `GateOpRep ℕ`. -/
@[expose] def authGateOpEquiv : AuthGMWGateOp ≃ GateOpRep ℕ where
  toFun
    | .const b => .inl (.inl b)
    | .not w => .inl (.inr w)
    | .xor w₁ w₂ => .inr (.inl (w₁, w₂))
    | .and w₁ w₂ => .inr (.inr (w₁, w₂))
  invFun
    | .inl (.inl b) => .const b
    | .inl (.inr w) => .not w
    | .inr (.inl (w₁, w₂)) => .xor w₁ w₂
    | .inr (.inr (w₁, w₂)) => .and w₁ w₂
  left_inv | .const _ => rfl | .not _ => rfl | .xor _ _ => rfl | .and _ _ => rfl
  right_inv
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr (_, _)) => rfl

/-- Bijective payload representation of `AuthGMWWireOp n` as `WireOpRep n ℕ`. -/
@[expose] def authWireOpEquiv (n : ℕ) : AuthGMWWireOp n ≃ WireOpRep n ℕ where
  toFun | .input o => .inl o | .gate op => .inr (authGateOpEquiv op)
  invFun | .inl o => .input o | .inr op => .gate (authGateOpEquiv.symm op)
  left_inv | .input _ => rfl | .gate op => by simp
  right_inv | .inl _ => rfl | .inr op => by simp

/-- Bijective payload representation of `AuthGMWInput n` as `AuthInRep n ℕ`. -/
@[expose] def authInputEquiv (n : ℕ) : AuthGMWInput n ≃ AuthInRep n ℕ where
  toFun
    | .commitInput w o b => .inl (.inl (w, o, b))
    | .gate w op => .inl (.inr (w, authGateOpEquiv op))
    | .openTo w r => .inr (.inl (w, r))
    | .queryWire w => .inr (.inr (.inl w))
    | .queryOpen w => .inr (.inr (.inr w))
  invFun
    | .inl (.inl (w, o, b)) => .commitInput w o b
    | .inl (.inr (w, op)) => .gate w (authGateOpEquiv.symm op)
    | .inr (.inl (w, r)) => .openTo w r
    | .inr (.inr (.inl w)) => .queryWire w
    | .inr (.inr (.inr w)) => .queryOpen w
  left_inv
    | .commitInput _ _ _ => rfl
    | .gate _ _ => by simp
    | .openTo _ _ => rfl
    | .queryWire _ => rfl
    | .queryOpen _ => rfl
  right_inv
    | .inl (.inl (_, _, _)) => rfl
    | .inl (.inr (_, _)) => by simp
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr (.inl _)) => rfl
    | .inr (.inr (.inr _)) => rfl

/-- Bijective payload representation of `AuthGMWOutput` as `Option (Option Bool)`
(`wireReady ↦ none`, `aborted ↦ some none`, `opened b ↦ some (some b)`). -/
@[expose] def authOutputEquiv : AuthGMWOutput ≃ Option (Option Bool) where
  toFun | .wireReady => none | .aborted => some none | .opened b => some (some b)
  invFun | none => .wireReady | some none => .aborted | some (some b) => .opened b
  left_inv | .wireReady => rfl | .aborted => rfl | .opened _ => rfl
  right_inv | none => rfl | some none => rfl | some (some _) => rfl

/-- Bijective payload representation of `AuthGMWBackQ n` as `AuthBackQRep n ℕ`. -/
@[expose] def authBackQEquiv (n : ℕ) : AuthGMWBackQ n ≃ AuthBackQRep n ℕ where
  toFun
    | .queryWire w op => .inl (.inl (w, authWireOpEquiv n op))
    | .queryOpen w r => .inl (.inr (w, r))
    | .deliverWire w op => .inr (.inl (.inl (w, authWireOpEquiv n op)))
    | .deliverOpen w r => .inr (.inl (.inr (w, r)))
    | .abort => .inr (.inr ())
  invFun
    | .inl (.inl (w, op)) => .queryWire w ((authWireOpEquiv n).symm op)
    | .inl (.inr (w, r)) => .queryOpen w r
    | .inr (.inl (.inl (w, op))) => .deliverWire w ((authWireOpEquiv n).symm op)
    | .inr (.inl (.inr (w, r))) => .deliverOpen w r
    | .inr (.inr ()) => .abort
  left_inv
    | .queryWire _ _ => by simp
    | .queryOpen _ _ => rfl
    | .deliverWire _ _ => by simp
    | .deliverOpen _ _ => rfl
    | .abort => rfl
  right_inv
    | .inl (.inl (_, _)) => by simp
    | .inl (.inr (_, _)) => rfl
    | .inr (.inl (.inl (_, _))) => by simp
    | .inr (.inl (.inr (_, _))) => rfl
    | .inr (.inr ()) => rfl

/-- Bijective payload representation of `AuthGMWBackR n` as `AuthBackRRep n`. -/
@[expose] def authBackREquiv (n : ℕ) : AuthGMWBackR n ≃ AuthBackRRep n where
  toFun
    | .ack => none
    | .wireStatus v d a => some (.inl (v, d, a))
    | .openStatus v o a => some (.inr (v, o, a))
  invFun
    | none => .ack
    | some (.inl (v, d, a)) => .wireStatus v d a
    | some (.inr (v, o, a)) => .openStatus v o a
  left_inv | .ack => rfl | .wireStatus _ _ _ => rfl | .openStatus _ _ _ => rfl
  right_inv | none => rfl | some (.inl (_, _, _)) => rfl | some (.inr (_, _, _)) => rfl

/-- Total polynomial-time decoder for `GateOpRep W` parameterized by a wire-ID decoder `dW`. -/
@[expose] def gateOpRepDecoder {W : Type} {encW : W ↪ List Bool} (dW : Decoder encW) :=
  (Decoder.bool.sum dW).sum ((dW.pair dW).sum (dW.pair dW))

/-- Total polynomial-time decoder for `WireOpRep n W` parameterized by a wire-ID decoder `dW`. -/
@[expose] def wireOpRepDecoder (n : ℕ) [NeZero n] {W : Type} {encW : W ↪ List Bool}
    (dW : Decoder encW) :=
  (WordPort.finDecoder n).sum (gateOpRepDecoder dW)

/-- Total polynomial-time decoder for `AuthInRep n W` parameterized by a wire-ID decoder `dW`. -/
@[expose] def authInRepDecoder (n : ℕ) [NeZero n] {W : Type} {encW : W ↪ List Bool}
    (dW : Decoder encW) :=
  ((dW.pair ((WordPort.finDecoder n).pair Decoder.bool)).sum
      (dW.pair (gateOpRepDecoder dW))).sum
    ((dW.pair (WordPort.finDecoder n)).sum (dW.sum dW))

/-- Total polynomial-time decoder for `AuthBackQRep n W` parameterized by a wire-ID decoder `dW`. -/
@[expose] def authBackQRepDecoder (n : ℕ) [NeZero n] {W : Type} {encW : W ↪ List Bool}
    (dW : Decoder encW) :=
  ((dW.pair (wireOpRepDecoder n dW)).sum (dW.pair (WordPort.finDecoder n))).sum
    (((dW.pair (wireOpRepDecoder n dW)).sum (dW.pair (WordPort.finDecoder n))).sum Decoder.unit)

/-! ### Certified binary word ports -/

/-- Certified binary word presentation of the `n`-party SFE party port
`(Fin n × SFEInput (BitString wIn)) → Option (SFEOutput (BitString wOut))`. -/
@[expose] def gmwPartyPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (Fin n × SFEInput (BitString wIn)) (Option (SFEOutput (BitString wOut))) :=
  WordPort.party (.ofEquiv
    (sfeInputEquiv (BitString wIn)) (Decoder.option (finFnDecoder Decoder.bool wIn))
    (sfeOutputEquiv (BitString wOut)) (Decoder.option (finFnDecoder Decoder.bool wOut)))

/-- Certified binary word presentation of the `fsfe` backdoor port
`SFEBackdoor n → SFEBackdoorReply n`. -/
@[expose] def gmwSFEBackPort (n : ℕ) [NeZero n] :
    WordPort (SFEBackdoor n) (SFEBackdoorReply n) :=
  WordPort.ofEquiv
    (sfeBackdoorEquiv n) (Decoder.option (Decoder.option (WordPort.finDecoder n)))
    (sfeBackdoorReplyEquiv n)
    (Decoder.option ((finFnDecoder Decoder.bool n).pair
      ((finFnDecoder Decoder.bool n).pair Decoder.bool) |>.mapEquiv (sfeStatusEquiv n)))

/-- Certified routed ideal network word port for `fsfe (MPC.circuitFunctionality n wIn wOut C)`. -/
@[expose] def gmwIdealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) :=
  WordPort.sum (gmwPartyPort n wIn wOut) (gmwSFEBackPort n)

/-- Certified trivial binary word presentation of the `maliciousGMWAuthHybrid` network port
`Unit → Unit`. -/
@[expose] def gmwHybridNetPort : WordPort Unit Unit :=
  WordPort.ofEquiv (Equiv.refl Unit) Decoder.unit (Equiv.refl Unit) Decoder.unit

/-- Certified binary word presentation of the `fAuthGMW` party port
`(Fin n × AuthGMWInput n) → Option AuthGMWOutput`. -/
@[expose] def authGMWPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × AuthGMWInput n) (Option AuthGMWOutput) :=
  WordPort.party (.ofEquiv
    (authInputEquiv n) (authInRepDecoder n Decoder.nat)
    authOutputEquiv (Decoder.option (Decoder.option Decoder.bool)))

/-- Certified binary word presentation of the `fAuthGMW` backdoor port
`AuthGMWBackQ n → AuthGMWBackR n`. -/
@[expose] def authGMWBackPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWBackQ n) (AuthGMWBackR n) :=
  WordPort.ofEquiv
    (authBackQEquiv n) (authBackQRepDecoder n Decoder.nat)
    (authBackREquiv n)
    (Decoder.option (((finFnDecoder Decoder.bool n).pair (Decoder.bool.pair Decoder.bool)).sum
      ((finFnDecoder Decoder.bool n).pair (Decoder.bool.pair Decoder.bool))))

/-- Certified routed real network word port for `maliciousGMWAuthProtocol n wIn wOut C`, matching
the sum layout of `Computational.outerNetPort`. -/
@[expose] def gmwRealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) :=
  Computational.outerNetPort (gmwPartyPort n wIn wOut) gmwHybridNetPort
    (authGMWPartyPort n) (authGMWBackPort n)

/-! ### Finite simulator-state codec and finite-query clamping -/

private def finGateOpEquiv (M : ℕ) : FinGateOp M ≃ GateOpRep (Fin M) where
  toFun
    | .const b => .inl (.inl b)
    | .not w => .inl (.inr w)
    | .xor w₁ w₂ => .inr (.inl (w₁, w₂))
    | .and w₁ w₂ => .inr (.inr (w₁, w₂))
  invFun
    | .inl (.inl b) => .const b
    | .inl (.inr w) => .not w
    | .inr (.inl (w₁, w₂)) => .xor w₁ w₂
    | .inr (.inr (w₁, w₂)) => .and w₁ w₂
  left_inv | .const _ => rfl | .not _ => rfl | .xor _ _ => rfl | .and _ _ => rfl
  right_inv
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr (_, _)) => rfl

private def finWireOpEquiv (n M : ℕ) : FinWireOp n M ≃ WireOpRep n (Fin M) where
  toFun | .input o => .inl o | .gate op => .inr (finGateOpEquiv M op)
  invFun | .inl o => .input o | .inr op => .gate ((finGateOpEquiv M).symm op)
  left_inv | .input _ => rfl | .gate _ => by simp
  right_inv | .inl _ => rfl | .inr _ => by simp

private def boundedAuthEquiv (n M : ℕ) :
    BoundedAuthState n M ≃
      (Fin M → Option Bool) × (Fin M → Fin n → Option Bool) ×
      (Fin M → Fin n → Option (FinWireOp n M)) ×
      (Fin M → Fin n → Fin n → Bool) × (Fin M → Fin n → Bool) × Bool where
  toFun s := (s.wires, s.inputVal, s.wireCmd, s.openVote, s.opened, s.aborted)
  invFun | (w, iv, wc, ov, op, ab) => ⟨w, iv, wc, ov, op, ab⟩
  left_inv _ := rfl
  right_inv | (_, _, _, _, _, _) => rfl

private instance instNeZeroGmwCapVal (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : NeZero (gmwCapVal n wIn wOut C) :=
  ⟨by unfold gmwCapVal gmwOutBase gmwGateBase; omega⟩

private def simStateDecoder (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :=
  let M := gmwCapVal n wIn wOut C
  let dWireOp := (wireOpRepDecoder n (WordPort.finDecoder M)).mapEquiv (finWireOpEquiv n M)
  ((finFnDecoder (Decoder.option Decoder.bool) M).pair
    ((finFnDecoder (finFnDecoder (Decoder.option Decoder.bool) n) M).pair
      ((finFnDecoder (finFnDecoder (Decoder.option dWireOp) n) M).pair
        ((finFnDecoder (finFnDecoder (finFnDecoder Decoder.bool n) n) M).pair
          ((finFnDecoder (finFnDecoder Decoder.bool n) M).pair
            Decoder.bool))))).mapEquiv (boundedAuthEquiv n M)

private abbrev simStateEnc (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    BoundedAuthState n (gmwCapVal n wIn wOut C) ↪ List Bool :=
  dec_enc% (simStateDecoder n wIn wOut C)

private instance instFintypeFinGateOp (M : ℕ) : Fintype (FinGateOp M) :=
  Fintype.ofEquiv _ (finGateOpEquiv M).symm

private instance instFintypeFinWireOp (n M : ℕ) : Fintype (FinWireOp n M) :=
  Fintype.ofEquiv _ (finWireOpEquiv n M).symm

private instance instFintypeBoundedAuthState (n M : ℕ) : Fintype (BoundedAuthState n M) :=
  Fintype.ofEquiv _ (boundedAuthEquiv n M).symm

private instance instFintypeSFEInput (α : Type) [Fintype α] : Fintype (SFEInput α) :=
  Fintype.ofEquiv _ (sfeInputEquiv α).symm

private instance instFintypeSFEOutput (α : Type) [Fintype α] : Fintype (SFEOutput α) :=
  Fintype.ofEquiv _ (sfeOutputEquiv α).symm

private instance instFintypeSFEStatus (n : ℕ) : Fintype (SFEStatus n) :=
  Fintype.ofEquiv _ (sfeStatusEquiv n).symm

private instance instFintypeSFEBackdoorReply (n : ℕ) : Fintype (SFEBackdoorReply n) :=
  Fintype.ofEquiv _ (sfeBackdoorReplyEquiv n).symm

private instance instFintypeAuthOutput : Fintype AuthGMWOutput :=
  Fintype.ofEquiv _ authOutputEquiv.symm

private instance instFintypeAuthBackR (n : ℕ) : Fintype (AuthGMWBackR n) :=
  Fintype.ofEquiv _ (authBackREquiv n).symm

private def clampFin : (M : ℕ) → ℕ → Fin (M + 1)
  | 0, _ => 0
  | M + 1, w => if w ≤ M then (clampFin M w).castSucc else Fin.last (M + 1)

private theorem clampFin_val (M w : ℕ) : (clampFin M w).val = min w M := by
  induction M with
  | zero => simp [clampFin]
  | succ M ih =>
    dsimp only [clampFin]
    split_ifs with h <;> [simp [ih]; simp] <;> omega

private theorem computable_clampFin (M : ℕ) :
    ComputableInPolyTime (clampFin M) encNat (encFinEnum (Fin (M + 1))) := by
  induction M with
  | zero => exact ComputableInPolyTime.const 0
  | succ M ih =>
    have hle : ComputableInPolyTime (fun w : ℕ => decide (w ≤ M)) encNat encBool :=
      ComputableInPolyTime.binary_le' ComputableInPolyTime.id' (ComputableInPolyTime.const M)
    have hcast : ComputableInPolyTime (fun w : ℕ => (clampFin M w).castSucc)
        encNat (encFinEnum (Fin (M + 2))) :=
      (ComputableInPolyTime.of_finite Fin.castSucc).comp ih
    exact ComputableInPolyTime.ite_decide hle hcast (ComputableInPolyTime.const (Fin.last (M + 1)))

private def mapGateOpRep {W₁ W₂ : Type} (f : W₁ → W₂) : GateOpRep W₁ → GateOpRep W₂ :=
  Sum.map (Sum.map id f) (Sum.map (Prod.map f f) (Prod.map f f))

private def mapWireOpRep {n : ℕ} {W₁ W₂ : Type} (f : W₁ → W₂) : WireOpRep n W₁ → WireOpRep n W₂ :=
  Sum.map id (mapGateOpRep f)

private def mapAuthInRep {n : ℕ} {W₁ W₂ : Type} (f : W₁ → W₂) : AuthInRep n W₁ → AuthInRep n W₂ :=
  Sum.map (Sum.map (Prod.map f id) (Prod.map f (mapGateOpRep f)))
    (Sum.map (Prod.map f id) (Sum.map f f))

private def mapAuthBackQRep {n : ℕ} {W₁ W₂ : Type} (f : W₁ → W₂) :
    AuthBackQRep n W₁ → AuthBackQRep n W₂ :=
  let half := Sum.map (Prod.map f (mapWireOpRep f)) (Prod.map f id)
  Sum.map half (Sum.map half id)

private abbrev ClampedRealQ (n wIn M : ℕ) : Type :=
  (Fin n × SFEInput (BitString wIn)) ⊕
    (Unit ⊕ ((Fin n × AuthInRep n (Fin (M + 1))) ⊕ AuthBackQRep n (Fin (M + 1))))

private def clampRealQ (n wIn M : ℕ) : GMWAuthRealQ n wIn → ClampedRealQ n wIn M :=
  Sum.map id (Sum.map id (Sum.map
    (Prod.map id fun x => mapAuthInRep (clampFin M) (authInputEquiv n x))
    fun q => mapAuthBackQRep (clampFin M) (authBackQEquiv n q)))

private def unclampRealQ (n wIn M : ℕ) : ClampedRealQ n wIn M → GMWAuthRealQ n wIn :=
  Sum.map id (Sum.map id (Sum.map
    (Prod.map id fun x => (authInputEquiv n).symm (mapAuthInRep Fin.val x))
    fun q => (authBackQEquiv n).symm (mapAuthBackQRep Fin.val q)))

private theorem clamp_lt_iff (M w : ℕ) : (clampFin M w).val < M ↔ w < M := by
  rw [clampFin_val]
  omega

private theorem clamp_inBounds_gate (M : ℕ) (op : AuthGMWGateOp) :
    (authGateOpEquiv.symm
      (mapGateOpRep (fun w => (clampFin M w).val) (authGateOpEquiv op))).inBounds M =
      op.inBounds M := by
  cases op <;> simp [authGateOpEquiv, mapGateOpRep, AuthGMWGateOp.inBounds, clamp_lt_iff]

private theorem clamp_gate_eq_of_inBounds {M : ℕ} {op : AuthGMWGateOp}
    (h : op.inBounds M = true) :
    authGateOpEquiv.symm
      (mapGateOpRep (fun w => (clampFin M w).val) (authGateOpEquiv op)) = op := by
  cases op with
  | const _ => rfl
  | not w₁ =>
    simp only [AuthGMWGateOp.inBounds, decide_eq_true_eq] at h
    simp [authGateOpEquiv, mapGateOpRep, clampFin_val, Nat.min_eq_left (Nat.le_of_lt h)]
  | xor w₁ w₂ | and w₁ w₂ =>
    simp only [AuthGMWGateOp.inBounds, decide_eq_true_eq] at h
    simp [authGateOpEquiv, mapGateOpRep, clampFin_val, Nat.min_eq_left (Nat.le_of_lt h.1),
      Nat.min_eq_left (Nat.le_of_lt h.2)]

private theorem clamp_wire_eq_of_inBounds {n M : ℕ} {op : AuthGMWWireOp n}
    (h : op.inBounds M = true) :
    (authWireOpEquiv n).symm (mapWireOpRep (fun w => (clampFin M w).val) (authWireOpEquiv n op)) =
      op := by
  cases op with
  | input _ => rfl
  | gate g =>
    simp only [AuthGMWWireOp.inBounds] at h
    simp [authWireOpEquiv, mapWireOpRep, clamp_gate_eq_of_inBounds h]

private theorem onInput_clamp {n M : ℕ} {s : AuthGMWState n} (hcap : s.cap = M) (i : Fin n)
    (x : AuthGMWInput n) :
    s.onInput i ((authInputEquiv n).symm (mapAuthInRep (fun w => (clampFin M w).val)
      (authInputEquiv n x))) = s.onInput i x := by
  cases x with
  | commitInput w o b =>
    dsimp only [authInputEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, mapAuthInRep, Sum.map,
      Prod.map, id, AuthGMWState.onInput]
    rw [hcap]
    by_cases hw : w < M
    · simp [clampFin_val, Nat.min_eq_left (Nat.le_of_lt hw)]
    · simp [hw, show ¬ (clampFin M w).val < M from mt (clamp_lt_iff M w).mp hw]
  | gate w op =>
    dsimp only [authInputEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, mapAuthInRep, Sum.map,
      Sum.elim, Prod.map, Function.comp_def, id, AuthGMWState.onInput]
    rw [hcap]
    by_cases h : w < M ∧ op.inBounds M = true
    · rw [clamp_gate_eq_of_inBounds h.2]
      simp [clampFin_val, Nat.min_eq_left (Nat.le_of_lt h.1)]
    · have h1 : ¬ ((clampFin M w).val < M ∧
          (authGateOpEquiv.symm (mapGateOpRep (fun w => (clampFin M w).val)
            (authGateOpEquiv op))).inBounds M = true) := by
        rwa [clamp_lt_iff, clamp_inBounds_gate]
      rw [ite_eq_right (fun ha => h1 ⟨ha.1, ha.2.1⟩), ite_eq_right (fun ha => h ⟨ha.1, ha.2.1⟩)]
  | openTo w r | queryWire w | queryOpen w =>
    dsimp only [authInputEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, mapAuthInRep, Sum.map,
      Prod.map, id, AuthGMWState.onInput]
    rw [hcap]
    by_cases hw : w < M
    · simp [clampFin_val, Nat.min_eq_left (Nat.le_of_lt hw)]
    · simp [hw, show ¬ (clampFin M w).val < M from mt (clamp_lt_iff M w).mp hw]

private theorem onBackdoor_clamp {n M : ℕ} {s : AuthGMWState n} (hcap : s.cap = M)
    (bq : AuthGMWBackQ n) :
    s.onBackdoor ((authBackQEquiv n).symm (mapAuthBackQRep (fun w => (clampFin M w).val)
      (authBackQEquiv n bq))) = s.onBackdoor bq := by
  have hinb : ∀ op : AuthGMWWireOp n,
      ((authWireOpEquiv n).symm (mapWireOpRep (fun w => (clampFin M w).val)
        (authWireOpEquiv n op))).inBounds M = op.inBounds M := fun op => by
    cases op with
    | input _ => rfl
    | gate g => simp [authWireOpEquiv, mapWireOpRep, AuthGMWWireOp.inBounds, clamp_inBounds_gate]
  cases bq with
  | queryWire w op =>
    dsimp only [authBackQEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, mapAuthBackQRep, Sum.map,
      Prod.map, AuthGMWState.onBackdoor]
    rw [hcap]
    by_cases hw : w < M
    · have hw' : (clampFin M w).val = w := by simp [clampFin_val, Nat.min_eq_left (Nat.le_of_lt hw)]
      by_cases hop : op.inBounds M = true
      · simp [hw', clamp_wire_eq_of_inBounds hop]
      · have hopF : op.inBounds M = false := by cases e : op.inBounds M <;> simp_all
        simp [hw', hw, hinb op, hopF]
    · simp [hw, show ¬ (clampFin M w).val < M from mt (clamp_lt_iff M w).mp hw]
  | deliverWire w op =>
    dsimp only [authBackQEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, mapAuthBackQRep, Sum.map,
      Sum.elim, Prod.map, Function.comp_def, id, AuthGMWState.onBackdoor]
    rw [hcap]
    by_cases h : w < M ∧ op.inBounds M = true
    · rw [clamp_wire_eq_of_inBounds h.2]
      simp [clampFin_val, Nat.min_eq_left (Nat.le_of_lt h.1)]
    · have h1 : ¬ ((clampFin M w).val < M ∧
          ((authWireOpEquiv n).symm (mapWireOpRep (fun w => (clampFin M w).val)
            (authWireOpEquiv n op))).inBounds M = true) := by
        rwa [clamp_lt_iff, hinb]
      rw [ite_eq_right (fun ha => h1 ⟨ha.1, ha.2.1⟩), ite_eq_right (fun ha => h ⟨ha.1, ha.2.1⟩)]
  | queryOpen w r | deliverOpen w r =>
    dsimp only [authBackQEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, mapAuthBackQRep, Sum.map,
      Prod.map, id, AuthGMWState.onBackdoor]
    rw [hcap]
    by_cases hw : w < M
    · simp [clampFin_val, Nat.min_eq_left (Nat.le_of_lt hw)]
    · simp [hw, show ¬ (clampFin M w).val < M from mt (clamp_lt_iff M w).mp hw]
  | abort => rfl

private theorem maliciousGMWAuthSim_handle_clamp {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (q : GMWAuthRealQ n wIn) (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    ((maliciousGMWAuthSim n wIn wOut C 0 Cset).handle
      (unclampRealQ n wIn (gmwCapVal n wIn wOut C)
        (clampRealQ n wIn (gmwCapVal n wIn wOut C) q))).run b =
      ((maliciousGMWAuthSim n wIn wOut C 0 Cset).handle q).run b := by
  let M := gmwCapVal n wIn wOut C
  have hmapIn : ∀ x : AuthGMWInput n,
      mapAuthInRep Fin.val (mapAuthInRep (clampFin M) (authInputEquiv n x)) =
        mapAuthInRep (fun w => (clampFin M w).val) (authInputEquiv n x) := fun x => by
    cases x with | gate _ op => cases op <;> rfl | _ => rfl
  have hmapBq : ∀ bq : AuthGMWBackQ n,
      mapAuthBackQRep Fin.val (mapAuthBackQRep (clampFin M) (authBackQEquiv n bq)) =
        mapAuthBackQRep (fun w => (clampFin M w).val) (authBackQEquiv n bq) := fun bq => by
    cases bq with
    | queryWire _ op | deliverWire _ op =>
      cases op with | input _ => rfl | gate g => cases g <;> rfl
    | _ => rfl
  rcases q with _ | _ | ⟨i, ax⟩ | bq
  · rfl
  · rfl
  · have harg : unclampRealQ n wIn M (clampRealQ n wIn M (.inr (.inr (.inl (i, ax))))) =
        .inr (.inr (.inl (i, (authInputEquiv n).symm (mapAuthInRep (fun w => (clampFin M w).val)
          (authInputEquiv n ax))))) := by
      simp only [unclampRealQ, clampRealQ, Sum.map, Sum.elim, Prod.map, Function.comp_def, id,
        hmapIn]
    rw [show gmwCapVal n wIn wOut C = M from rfl, harg]
    dsimp only [maliciousGMWAuthSim, StateT.run]
    by_cases hU : Cset = Finset.univ
    · simp only [hU, ↓reduceIte, onInput_clamp (s := b.toAuthState) (M := M) rfl]
    · simp only [hU, ↓reduceIte]
      by_cases hi : i ∈ Cset
      · simp only [hi, ↓reduceIte]
        congr 1
        funext st
        set aS₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        have hcl := onInput_clamp (s := aS₁) (M := M) rfl i ax
        cases ax with
        | queryOpen w =>
          dsimp only [authInputEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, mapAuthInRep, Sum.map,
            Sum.elim, Function.comp_def]
          congr 1
          unfold gmwSimCorruptOpenReply
          rw [show aS₁.cap = M from rfl]
          by_cases hw : w < M
          · simp [clampFin_val, Nat.min_eq_left (Nat.le_of_lt hw)]
          · simp [hw, show ¬ (clampFin M w).val < M from mt (clamp_lt_iff M w).mp hw]
        | commitInput _ _ _ | gate _ _ | openTo _ _ | queryWire _ =>
          dsimp only [authInputEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, mapAuthInRep, Sum.map,
            Sum.elim, Prod.map, Function.comp_def, id] at hcl ⊢
          rw [hcl]
      · simp only [hi, ↓reduceIte]
  · have harg : unclampRealQ n wIn M (clampRealQ n wIn M (.inr (.inr (.inr bq)))) =
        .inr (.inr (.inr ((authBackQEquiv n).symm (mapAuthBackQRep (fun w => (clampFin M w).val)
          (authBackQEquiv n bq))))) := by
      simp only [unclampRealQ, clampRealQ, Sum.map, Sum.elim, Prod.map, Function.comp_def, id,
        hmapBq]
    rw [show gmwCapVal n wIn wOut C = M from rfl, harg]
    dsimp only [maliciousGMWAuthSim, StateT.run]
    by_cases hU : Cset = Finset.univ
    · simp only [hU, ↓reduceIte, onBackdoor_clamp (s := b.toAuthState) (M := M) rfl]
    · simp only [hU, ↓reduceIte]
      congr 1
      funext st
      set aS₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
      have hcl := onBackdoor_clamp (s := aS₁) (M := M) rfl bq
      cases bq with
      | deliverOpen w r =>
        dsimp only [authBackQEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, mapAuthBackQRep, Sum.map,
          Sum.elim, Prod.map, Function.comp_def, id]
        by_cases hw : w < M
        · simp [clampFin_val, Nat.min_eq_left (Nat.le_of_lt hw)]
        · have hno : ¬ (clampFin M w).val < M := mt (clamp_lt_iff M w).mp hw
          have h1 : (aS₁.onBackdoor (.deliverOpen w r)).2 = aS₁ := by
            simp [AuthGMWState.onBackdoor, show aS₁.cap = M from rfl, hw]
          have h2 : (aS₁.onBackdoor (.deliverOpen (clampFin M w).val r)).2 = aS₁ := by
            simp [AuthGMWState.onBackdoor, show aS₁.cap = M from rfl, hno]
          simp [h1, h2]
      | abort => rfl
      | queryWire _ _ | queryOpen _ _ | deliverWire _ _ =>
        dsimp only [authBackQEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, mapAuthBackQRep, Sum.map,
          Sum.elim, Prod.map, Function.comp_def, id] at hcl ⊢
        rw [hcl]

private theorem computable_sumMap {α₁ α₂ β₁ β₂ : Type}
    {ea₁ : α₁ ↪ List Bool} {ea₂ : α₂ ↪ List Bool} {eb₁ : β₁ ↪ List Bool} {eb₂ : β₂ ↪ List Bool}
    {f : α₁ → β₁} {g : α₂ → β₂}
    (hf : ComputableInPolyTime f ea₁ eb₁) (hg : ComputableInPolyTime g ea₂ eb₂) :
    ComputableInPolyTime (Sum.map f g) (encSum ea₁ ea₂) (encSum eb₁ eb₂) :=
  (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInl eb₁ eb₂).comp hf)
    ((ComputableInPolyTime.sumInr eb₁ eb₂).comp hg)).of_enc_eq fun s => by cases s <;> rfl

private theorem computable_prodMap {α₁ α₂ β₁ β₂ : Type}
    {ea₁ : α₁ ↪ List Bool} {ea₂ : α₂ ↪ List Bool} {eb₁ : β₁ ↪ List Bool} {eb₂ : β₂ ↪ List Bool}
    {f : α₁ → β₁} {g : α₂ → β₂}
    (hf : ComputableInPolyTime f ea₁ eb₁) (hg : ComputableInPolyTime g ea₂ eb₂) :
    ComputableInPolyTime (Prod.map f g) (encProd ea₁ ea₂) (encProd eb₁ eb₂) :=
  (hf.comp (ComputableInPolyTime.fst ea₁ ea₂)).prod (hg.comp (ComputableInPolyTime.snd ea₁ ea₂))

private theorem computable_clampRealQ (n wIn wOut M : ℕ) [NeZero n] :
    ComputableInPolyTime (clampRealQ n wIn M) (gmwRealNetPort n wIn wOut).query
      (encFinite (ClampedRealQ n wIn M)) := by
  have hc := computable_clampFin M
  have hGate : ComputableInPolyTime (mapGateOpRep (clampFin M))
      (dec_enc% (gateOpRepDecoder Decoder.nat))
      (dec_enc% (gateOpRepDecoder (WordPort.finDecoder (M + 1)))) :=
    computable_sumMap (computable_sumMap ComputableInPolyTime.id' hc)
      (computable_sumMap (computable_prodMap hc hc) (computable_prodMap hc hc))
  have hWire : ComputableInPolyTime (mapWireOpRep (n := n) (clampFin M))
      (dec_enc% (wireOpRepDecoder n Decoder.nat))
      (dec_enc% (wireOpRepDecoder n (WordPort.finDecoder (M + 1)))) :=
    computable_sumMap ComputableInPolyTime.id' hGate
  have hInRep : ComputableInPolyTime (mapAuthInRep (n := n) (clampFin M))
      (dec_enc% (authInRepDecoder n Decoder.nat))
      (dec_enc% (authInRepDecoder n (WordPort.finDecoder (M + 1)))) :=
    computable_sumMap
      (computable_sumMap (computable_prodMap hc ComputableInPolyTime.id')
        (computable_prodMap hc hGate))
      (computable_sumMap (computable_prodMap hc ComputableInPolyTime.id')
        (computable_sumMap hc hc))
  have hBqHalf := computable_sumMap (computable_prodMap hc hWire)
    (computable_prodMap hc (ComputableInPolyTime.id' (encIn := encFinEnum (Fin n))))
  have hBqRep : ComputableInPolyTime (mapAuthBackQRep (n := n) (clampFin M))
      (dec_enc% (authBackQRepDecoder n Decoder.nat))
      (dec_enc% (authBackQRepDecoder n (WordPort.finDecoder (M + 1)))) :=
    computable_sumMap hBqHalf (computable_sumMap hBqHalf ComputableInPolyTime.id')
  let encClamped : ClampedRealQ n wIn M ↪ List Bool :=
    encSum (gmwPartyPort n wIn wOut).query
      (encSum gmwHybridNetPort.query
        (encSum (encProd (encFinEnum (Fin n))
            (dec_enc% (authInRepDecoder n (WordPort.finDecoder (M + 1)))))
          (dec_enc% (authBackQRepDecoder n (WordPort.finDecoder (M + 1))))))
  have hstep : ComputableInPolyTime (clampRealQ n wIn M)
      (gmwRealNetPort n wIn wOut).query encClamped :=
    computable_sumMap ComputableInPolyTime.id'
      (computable_sumMap ComputableInPolyTime.id'
        (computable_sumMap
          (computable_prodMap ComputableInPolyTime.id'
            (hInRep.comp (ComputableInPolyTime.of_eq fun _ => rfl)))
          (hBqRep.comp (ComputableInPolyTime.of_eq fun _ => rfl))))
  exact (ComputableInPolyTime.of_finite (encIn := encClamped) id).comp hstep

/-! ### Zero-coin lowered oracle PPT and simulator certificate -/

private abbrev NoCoins (n wIn : ℕ) : ℕ ⊕ GMWAuthIdealQ n wIn → Prop :=
  Sum.elim (fun _ => False) (fun _ => True)

private theorem isOraclePPTOn_lowerWith_noCoins {n wIn wOut : ℕ} [NeZero n] {α : Type}
    {out : α ↪ List Bool}
    (p : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) α)
    (hp : OracleComp.QueriesSatisfy (NoCoins n wIn) p) :
    IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith
        (WordInterface.net (gmwIdealNetPort n wIn wOut)) limit p) := by
  induction p with
  | pure a =>
    exact ((ComputableInPolyTime.const (encIn := encUnary) (encOut := out) a).isPPTOn.isOraclePPTOn
      (Operation := Unit)).congr fun _ _ _ _ => rfl
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    cases q with
    | inl k => exact False.elim hq
    | inr req =>
      have hqPPT := (gmwIdealNetPort n wIn wOut).isOraclePPTOn_netCall
        (ComputableInPolyTime.const (encIn := encUnary) req) ComputableInPolyTime.id'
      have hbind : IsOraclePPTOn (Operation := Unit) encUnary out (fun limit =>
          ProbOracleComp.lowerWith (WordInterface.net (gmwIdealNetPort n wIn wOut)) limit
            (queryNet req) >>= fun r =>
          ProbOracleComp.lowerWith (WordInterface.net (gmwIdealNetPort n wIn wOut)) limit
            (cont r)) :=
        hqPPT.bind_with (IsOraclePPTOn.finite_cases (tag := Prod.snd)
          (ComputableInPolyTime.snd encUnary (gmwIdealNetPort n wIn wOut).reply)
          (fun r => (ih r (hcont r)).preprocess
            (ComputableInPolyTime.fst encUnary (gmwIdealNetPort n wIn wOut).reply)))
      exact hbind.congr fun _ _ _ _ => rfl

private theorem noCoins_queryNet {n wIn wOut : ℕ} (q : GMWAuthIdealQ n wIn) :
    OracleComp.QueriesSatisfy (NoCoins n wIn)
      (queryNet (NetR := GMWAuthIdealR n wOut) q) :=
  OracleComp.QueriesSatisfy.query (p := NoCoins n wIn) (q := Sum.inr q) trivial

private theorem noCoins_pollSFEStatus {n wIn wOut : ℕ} :
    OracleComp.QueriesSatisfy (NoCoins n wIn)
      (gmwPollSFEStatus (n := n) (wIn := wIn) (wOut := wOut)) :=
  (noCoins_queryNet (.inr .query)).bind fun r => by
    cases r <;> [exact .pure _; (rename_i br; cases br <;> exact .pure _)]

private theorem noCoins_flushCorruptAux {n wIn wOut : ℕ} (Cset : Finset (Fin n))
    (a : AuthGMWState n) (cs : List (Fin n)) :
    OracleComp.QueriesSatisfy (NoCoins n wIn)
      (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset a cs) := by
  induction cs with
  | nil => exact .pure _
  | cons c cs ih =>
    dsimp only [gmwSimFlushCorruptAux]
    split_ifs
    · exact (noCoins_queryNet _).bind fun _ => ih
    · exact ih

private theorem noCoins_simStep {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (q : GMWAuthRealQ n wIn) (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    OracleComp.QueriesSatisfy (NoCoins n wIn)
      (((maliciousGMWAuthSim n wIn wOut C 0 Cset).handle q).run b) := by
  dsimp only [maliciousGMWAuthSim, StateT.run]
  by_cases hU : Cset = Finset.univ
  · simp only [hU, ↓reduceIte]
    rcases q with _ | _ | ⟨_, _⟩ | _ <;> exact .pure _
  · simp only [hU, ↓reduceIte]
    rcases q with _ | _ | ⟨i, x⟩ | bq
    · exact .pure _
    · exact .pure _
    · by_cases hi : i ∈ Cset
      · simp only [hi, ↓reduceIte]
        refine noCoins_pollSFEStatus.bind fun _ => ?_
        cases x with
        | queryOpen w =>
          refine OracleComp.QueriesSatisfy.bind ?_ (fun _ => .pure _)
          dsimp only [gmwSimCorruptOpenReply]
          split_ifs
          · exact .pure _
          · exact (noCoins_queryNet _).bind fun r => by
              cases r <;> [(rename_i o; cases o <;> [exact .pure _;
                (rename_i y; cases y <;> exact .pure _)]); exact .pure _]
          · exact .pure _
          · exact .pure _
          · exact .pure _
        | _ => exact .pure _
      · simp only [hi, ↓reduceIte]; exact .pure _
    · refine noCoins_pollSFEStatus.bind fun st => ?_
      cases bq with
      | abort => exact (noCoins_queryNet _).bind fun _ => .pure _
      | deliverOpen w r =>
        dsimp only
        let aS₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        by_cases hflip :
            ((aS₁.onBackdoor (.deliverOpen w r)).2.opened w r && !aS₁.opened w r) = true
        · simp only [aS₁] at hflip
          rw [ite_eq_left hflip]
          refine (noCoins_flushCorruptAux Cset _ _).bind fun _ => ?_
          by_cases hdel : r ∈ Cset ∨
              (gmwPartyOpenWires n wIn wOut C r).all
                ((aS₁.onBackdoor (.deliverOpen w r)).2.opened · r) = true
          · simp only [aS₁] at hdel
            rw [ite_eq_left hdel]
            exact (noCoins_queryNet _).bind fun _ => .pure _
          · simp only [aS₁] at hdel
            rw [ite_eq_right hdel]; exact .pure _
        · simp only [aS₁] at hflip
          rw [ite_eq_right hflip]; exact .pure _
      | _ => exact .pure _

private def simStateCap (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : ℕ :=
  Finset.univ.sup fun s : BoundedAuthState n (gmwCapVal n wIn wOut C) =>
    (simStateEnc n wIn wOut C s).length

private theorem length_simStateEnc_le (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (s : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    (simStateEnc n wIn wOut C s).length ≤ simStateCap n wIn wOut C :=
  Finset.le_sup
    (f := fun t : BoundedAuthState n (gmwCapVal n wIn wOut C) =>
      (simStateEnc n wIn wOut C t).length)
    (Finset.mem_univ s)

/-- Uniform strict-PPT `PPTCertificate` for the straight-line `fAuthGMW`-hybrid GMW simulator
`maliciousGMWAuthSim n wIn wOut C` across `gmwIdealNetPort` and `gmwRealNetPort` in the
static-corruption, fixed-party, pull-based word model (not ITM UC [Canetti2020]). -/
def maliciousGMWAuthSimCertificate (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    PPTCertificate (maliciousGMWAuthSim n wIn wOut C)
      (WordInterface.net (gmwIdealNetPort n wIn wOut))
      (WordInterface.net (gmwRealNetPort n wIn wOut)) where
  codec _ _ := WordCodec.ofDecoder (simStateDecoder n wIn wOut C)
  init := (ComputableInPolyTime.const (encIn := encPPTParam n) (encOut := encBits)
    (simStateEnc n wIn wOut C {})).isPPTOn
  normalize := WordCodec.computable_normalize_ofDecoder (simStateDecoder n wIn wOut C)
  handle := by
    let M := gmwCapVal n wIn wOut C
    let real := gmwRealNetPort n wIn wOut
    let ideal := gmwIdealNetPort n wIn wOut
    let dec := simStateDecoder n wIn wOut C
    let enc := simStateEnc n wIn wOut C
    let Call := PPTParam n × (Unit × List Bool) × List Bool
    let encCall := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
    have _ := real.queryDecoder.computableInPolyTime
    have _ := dec.computableInPolyTime
    have _ := computable_clampRealQ n wIn wOut M
    let tag : Call → Finset (Fin n) × ClampedRealQ n wIn M × BoundedAuthState n M :=
      fun ⟨param, ⟨_, qbits⟩, sbits⟩ =>
        (param.corrupted, clampRealQ n wIn M (real.queryDecoder.decode qbits), dec.decode sbits)
    let branch : Finset (Fin n) × ClampedRealQ n wIn M × BoundedAuthState n M →
        Call → WordOracleComp Unit (List Bool × List Bool) :=
      fun ⟨Cset, cq, s⟩ ⟨param, _, _⟩ => (fun r : GMWAuthRealR n wOut × BoundedAuthState n M =>
          (real.reply r.1, enc r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net ideal) param.replyBound
          (((maliciousGMWAuthSim n wIn wOut C 0 Cset).handle (unclampRealQ n wIn M cq)).run s)
    have hcases : IsOraclePPTOn encCall (encProd encBits encBits) (fun x => branch (tag x) x) :=
      IsOraclePPTOn.finite_cases
        (tagEncoding := encProd (encFinite (Finset (Fin n)))
          (encProd (encFinite (ClampedRealQ n wIn M)) enc))
        (tag := tag) (branch := branch) (by polytime [encCall, encHandlerCall, tag])
        (fun ⟨Cset, cq, s⟩ =>
          ((isOraclePPTOn_lowerWith_noCoins (out := encProd real.reply enc) _
              (noCoins_simStep C Cset (unclampRealQ n wIn M cq) s)).map
            (f := fun r : GMWAuthRealR n wOut × BoundedAuthState n M =>
              (real.reply r.1, enc r.2))
            (ComputableInPolyTime.of_eq (encOut := encProd encBits encBits)
              fun _ => rfl)).preprocess
            (input := encCall) (prepare := fun ⟨param, _, _⟩ => param.replyBound)
            (by polytime [encCall, encHandlerCall]))
    exact hcases.congr fun ⟨param, ⟨_, qbits⟩, sbits⟩ _ _ _ => by
      dsimp only [branch, tag]
      rw [maliciousGMWAuthSim_handle_clamp C param.corrupted (real.queryDecoder.decode qbits)
        (dec.decode sbits)]
      rfl
  growth _ _ := simStateCap n wIn wOut C
  growth_poly := PolyBounded.const (simStateCap n wIn wOut C)
  preserve _ _ _ _ hr := by
    obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact (length_simStateEnc_le n wIn wOut C v.2).trans (Nat.le_add_left _ _)

/-! ### Reply bound, PPT simulator composition, and `Computational.EmulatesOn` -/

/-- Every encoded reply exported by `maliciousGMWAuthSim n wIn wOut C` on `gmwRealNetPort` fits in a
constant length bound, giving `Machine.IsReplyBounded`. -/
theorem maliciousGMWAuthSim_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (maliciousGMWAuthSim n wIn wOut C)
      (WordInterface.net (gmwIdealNetPort n wIn wOut))
      (WordInterface.net (gmwRealNetPort n wIn wOut)) := by
  let cap := Finset.univ.sup fun r : GMWAuthRealR n wOut =>
    ((gmwRealNetPort n wIn wOut).reply r).length
  exact ⟨fun _ => cap, PolyBounded.const cap, fun _ _ _ r _ =>
    Finset.le_sup (f := fun t : GMWAuthRealR n wOut =>
      ((gmwRealNetPort n wIn wOut).reply t).length) (Finset.mem_univ r.1)⟩

/-- Composing `maliciousGMWAuthSim n wIn wOut C` with any uniform strict-PPT real adversary `A`
yields a uniform strict-PPT ideal adversary `compSim (maliciousGMWAuthSim n wIn wOut C) A` with no
extra admissibility restriction. -/
theorem isPPT_compSim_maliciousGMWAuthSim {n wIn wOut : ℕ} [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) Q R}
    (hA : A.IsPPT (gmwRealNetPort n wIn wOut) ctl) :
    (compSim (maliciousGMWAuthSim n wIn wOut C) A).IsPPT (gmwIdealNetPort n wIn wOut) ctl := by
  obtain ⟨certA⟩ := hA
  exact certA.isPPT_comp_of_replyBounded_boundedState
    (maliciousGMWAuthSimCertificate n wIn wOut C)
    (maliciousGMWAuthSim_isReplyBounded n wIn wOut C)
    (fun _ => simStateCap n wIn wOut C) (PolyBounded.const (simStateCap n wIn wOut C))
    (fun _ _ _ y _ => (length_simStateEnc_le n wIn wOut C y.2).trans (le_max_left _ _))

/-- Unrestricted real-world `Computational.Profile` for `maliciousGMWAuthProtocol` at
`gmwRealNetPort`: every uniform strict-PPT adversary and tester is admitted. -/
@[expose] def maliciousGMWAuthSource (n wIn wOut : ℕ) [NeZero n] (Q R : Type) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) Q R :=
  Computational.Profile.all (gmwRealNetPort n wIn wOut)

/-- Unrestricted ideal-world `Computational.Profile` for `fsfe` at `gmwIdealNetPort`: every
uniform strict-PPT simulator and tester is admitted. -/
@[expose] def maliciousGMWAuthTarget (n wIn wOut : ℕ) [NeZero n] (Q R : Type) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) Q R :=
  Computational.Profile.all (gmwIdealNetPort n wIn wOut)

/-- Exact pointwise output-law equality between `maliciousGMWAuthProtocol` with any adversary `A`
and `fsfe (MPC.circuitFunctionality n wIn wOut C)` with `compSim (maliciousGMWAuthSim ...) A`, for
every static corruption set `Cset`, environment `Z`, security parameter `κ`, and auxiliary input
`z`. -/
theorem eval_exec_maliciousGMWAuth_compSim_eq {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim n wIn wOut C) A) Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy (maliciousGMWAuthProtocol n wIn wOut C) A, exec_compSim]
  exact congrArg ProbComp.eval (exec_maliciousGMWAuth_eq C Cset (absorbAdversary Cset A Z) κ z)

/-- Explicit uniform strict-PPT `Computational.Witness` certifying
`compSim (maliciousGMWAuthSim n wIn wOut C) A` for any eligible adversary `A` over arbitrary control
port `ctl : WordPort Q R`, with zero hardness assumption and unrestricted profiles. -/
theorem maliciousGMWAuth_witness {n wIn wOut : ℕ} [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) Q R}
    (hA : (maliciousGMWAuthSource n wIn wOut Q R).Eligible ctl A) :
    Computational.Witness (gmwPartyPort n wIn wOut) ctl
      (maliciousGMWAuthSource n wIn wOut Q R) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      A (compSim (maliciousGMWAuthSim n wIn wOut C) A) :=
  ⟨⟨isPPT_compSim_maliciousGMWAuthSim C ctl hA.1, trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun Cset Z _ => Computational.Close.of_eval_eq
      (eval_exec_maliciousGMWAuth_compSim_eq C A Cset Z)⟩

/-- Uniform strict-PPT computational UC emulation (`Computational.EmulatesOn`, proved via exact
pointwise equality `eval_exec_maliciousGMWAuth_compSim_eq`) of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWAuthProtocol n wIn wOut C` over any
control port `ctl : WordPort Q R`, with zero computational hardness assumption and unrestricted
profiles `maliciousGMWAuthSource` / `maliciousGMWAuthTarget`.

Holds in this library's static-corruption, fixed-party, single-session, pull-based word model
(certifying the simulator, composed adversary, and testers; ideal `fAuthGMW` and selective
delivery/abort are model assumptions); no equivalence with polynomial-time ITM UC ([Canetti2020])
is claimed. -/
theorem maliciousGMWAuth_emulatesOn (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn (gmwPartyPort n wIn wOut) ctl
      (maliciousGMWAuthSource n wIn wOut Q R) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun A hA => ⟨compSim (maliciousGMWAuthSim n wIn wOut C) A, maliciousGMWAuth_witness C ctl hA⟩

end Cslib.Crypto.Protocols.UC

end
