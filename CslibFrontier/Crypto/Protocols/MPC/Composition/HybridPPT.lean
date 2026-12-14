/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridProg
public import CslibFrontier.Crypto.Protocols.MPC.Composition.ViewEncoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT certification of `composeRoundEnv` and asymptotic fixed-schedule composition

`CslibFrontier/Crypto/Protocols/MPC/Composition/HybridGame.lean` defines the `j`-th hybrid round
environment `composeRoundEnv` for composing an outer `m`-party protocol `P` with subprotocols `Sub`,
and bounds the composed semi-honest advantage by the outer protocol advantage against
`composeDistinguisher` plus the sum over oracle rounds `j` of the ideal-vs-real round-game
advantage of `composeRoundEnv … j` (`advantage_bind_compose_le_add_sum_roundGame`).

This module certifies `composeRoundEnv` as a uniform strict-PPT `ProtocolFamily` environment
(`CompositionSystem.composeRoundEnvToSubEnv`, `CompositionSystem.isPPT_composeRoundEnvToSubEnv`),
proves the exact distribution equality linking it to `composeRoundEnv` across any subprotocol kernel
`κ` (covering both the real and ideal worlds simultaneously,
`CompositionSystem.eval_composeRoundEnvToSubEnv_eq`), certifies the outer reduction
`CompositionSystem.composeEnvToOuterEnv` (`CompositionSystem.isPPT_composeEnvToOuterEnv`,
`CompositionSystem.eval_composeEnvToOuterEnv_eq`) and composed simulator
`CompositionSystem.composeSimFamily` (`CompositionSystem.isPPT_composeSimFamily`), and derives the
asymptotic semi-honest composition theorem `ProtocolFamily.SemiHonestSecure.compose` for fixed-shape
outer schedules (`ScheduleFamily`).

## Scope and relation to Goldreich Theorem 7.5.7

`ProtocolFamily.SemiHonestSecure.compose` is a step toward [Goldreich2004], Section 7.5.2.1,
Theorem 7.5.7 (pp. 702–703; locator inherited from `Composition.lean`, not re-verified against the
print copy here), not the full theorem (#6045):

* **Fixed schedule shape:** `ScheduleFamily` fixes the outer round skeleton (message sender/receiver
  pairs and oracle operations/party embeddings, hence a constant number of oracle rounds independent
  of the security parameter `n`), while permitting every party input, coin, message, query, answer,
  output, and subprotocol type to depend on `(n, d)`. Polynomially growing sequential batched OT is
  left to a stacked follow-up module (#6045).
* **Uniform strict-PPT stand-alone model:** security uses `ProtocolFamily.SemiHonestSecure` (uniform
  strict-PPT two-stage environments choosing inputs after setup) rather than non-uniform PPT
  distinguishers.
* **Explicit component efficiency:** honest execution of the outer protocol (`OuterStepsPPT` and
  PPT coin samplers), the ideal sub-functionalities, and the subprotocols' real executions are
  supplied as explicit uniform strict-PPT hypotheses (`CompositionSystem.ComponentsPPT`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ParamValue`, `Cslib.Crypto.Protocols.MPC.encParamValue`: dependent
  `(n, d, val)` record and its structural word encoding.
* `Cslib.Crypto.Protocols.MPC.ScheduleFamily`: fixed round skeleton with `(n, d)`-dependent message,
  query, and answer types.
* `Cslib.Crypto.Protocols.MPC.SubViewWords`, `Cslib.Crypto.Protocols.MPC.encSubViewWords`,
  `Cslib.Crypto.Protocols.MPC.SubProtocolEncoding`: decomposed word-level subprotocol view
  encodings supporting arbitrary (possibly oracle-hybrid) subprotocols.
* `Cslib.Crypto.Protocols.MPC.OuterStepsPPT`, `Cslib.Crypto.Protocols.MPC.CompositionSystem`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.composedFamily`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.Encoding.composedEncoding`: composed protocol
  family, structural composed-view encoding, and step-by-step polynomial-time outer-protocol
  witness.
* `Cslib.Crypto.Protocols.MPC.CompositionSystem.composeSimFamily`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.composeEnvToOuterEnv`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.composeRoundEnvToSubEnv`: certified composed
  simulator, outer-protocol reduction environment, and `j`-th subprotocol hybrid environment.

## Main results

* `Cslib.Crypto.Protocols.MPC.CompositionSystem.isPPT_composeSimFamily`: uniform strict-PPT
  certificate for `composeSimFamily`.
* `Cslib.Crypto.Protocols.MPC.CompositionSystem.isPPT_composeEnvToOuterEnv`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.eval_composeEnvToOuterEnv_eq`: uniform strict-PPT
  certificate and exact distribution equality for the outer-protocol reduction.
* `Cslib.Crypto.Protocols.MPC.CompositionSystem.isPPT_composeRoundEnvToSubEnv`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.eval_composeRoundEnvToSubEnv_eq`: uniform strict-PPT
  certificate and exact distribution equality linking `composeRoundEnvToSubEnv` to
  `composeRoundEnv` across every subprotocol kernel (both real and ideal worlds).
* `Cslib.Crypto.Protocols.MPC.CompositionSystem.advantage_compose_le_add_sum_subEnv`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestSecure.compose`: concrete hybrid advantage
  bound and asymptotic semi-honest composition theorem for fixed-shape outer protocol families.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Cambridge University Press, 2004, Section 7.5.2.1 (Definitions 7.5.5–7.5.6 and Theorem 7.5.7,
  pp. 701–703).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open _root_.Cslib.Crypto.Protocols.MPC.Composition Turing.MultiTapeTM
open scoped NNReal

/-! ### Part 1: Parameterized records and word-extension helpers -/

/-- A `(n, d)`-dependent value bundled with its security parameter and public parameters. -/
structure ParamValue (Desc : Type) (Val : ℕ → Desc → Type) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public parameters. -/
  desc : Desc
  /-- Dependent payload at `(secParam, desc)`. -/
  val : Val secParam desc

section ParamValueEnc

variable {Desc : Type} {Val : ℕ → Desc → Type}

/-- Structural encoding of `ParamValue`: unary `secParam`, `encDesc desc`, and `encVal n d val`,
each framed except the last. -/
enc_structure encParamValue (encDesc : Desc ↪ List Bool)
    (encVal : (n : ℕ) → (d : Desc) → Val n d ↪ List Bool) : ParamValue Desc Val where
  secParam : encUnary, desc : encDesc,
  val : (encVal secParam desc) using (encVal secParam desc).injective

end ParamValueEnc

namespace Detail

/-- Decode a framed finite table `encPi encBits f : List Bool` back to `Index → List Bool`. -/
private noncomputable def decodePiBits (Index : Type) [Fintype Index] (w : List Bool) :
    Index → List Bool :=
  fun i => (frames w).getD (Fintype.equivFin Index i).val []

/-- `decodePiBits` is a left inverse to `encPi encBits`. -/
private theorem decodePiBits_encPi (Index : Type) [Fintype Index] (f : Index → List Bool) :
    decodePiBits Index (encPi encBits f) = f := by
  funext i
  simp only [decodePiBits, encPi_apply, frames_encList, List.map_ofFn, Function.comp_def,
    encBits_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, ↓reduceDIte,
    Option.getD_some, Fin.eta, Equiv.symm_apply_apply]

/-- `decodePiBits` is computable in polynomial time. -/
private theorem decodePiBits_polyTime (Index : Type) [Fintype Index] :
    ComputableInPolyTime (decodePiBits Index) encBits (encPi encBits) :=
  ComputableInPolyTime.pi fun i => by dsimp only [decodePiBits]; polytime

/-- Unfold `PartyEncoding.encAll` as `encPi encBits` of the per-party encoded words. -/
private theorem encAll_eq_encPi {Desc : Type} {m : ℕ} {Val : ℕ → Desc → Fin m → Type}
    (e : PartyEncoding Desc m Val) (n : ℕ) (d : Desc) (x : (i : Fin m) → Val n d i) :
    e.encAll n d x = encPi (Index := Fin m) encBits fun i => e.enc i (e.rep n d i (x i)) := by
  simp only [PartyEncoding.encAll, Function.Embedding.coeFn_mk, encDPi_apply]

/-- Unfold `PartyEncoding.encCoalition` as `encPi encBits` of the coalition's encoded words. -/
private theorem encCoalition_eq_encPi {Desc : Type} {m : ℕ} {Val : ℕ → Desc → Fin m → Type}
    (e : PartyEncoding Desc m Val) (n : ℕ) (d : Desc) (I : Finset (Fin m))
    (x : (i : I) → Val n d i.val) :
    e.encCoalition n d I x =
      encPi (Index := I) encBits fun i => e.enc i.val (e.rep n d i.val (x i)) := by
  simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_apply]

/-- `decodePiBits` recovers party `s`'s encoded word from `PartyEncoding.encAll`. -/
private theorem decodePiBits_encAll {Desc : Type} {m : ℕ} {X : ℕ → Desc → Fin m → Type}
    (e : PartyEncoding Desc m X) (n : ℕ) (d : Desc) (x : (i : Fin m) → X n d i) (s : Fin m) :
    decodePiBits (Fin m) (e.encAll n d x) s = e.enc s (e.rep n d s (x s)) := by
  rw [encAll_eq_encPi, decodePiBits_encPi]

/-- `decodePiBits` recovers party `s`'s encoded word from `PartyEncoding.encCoalition`. -/
private theorem decodePiBits_encCoalition {Desc : Type} {m : ℕ} {X : ℕ → Desc → Fin m → Type}
    (e : PartyEncoding Desc m X) (n : ℕ) (d : Desc) (I : Finset (Fin m))
    (x : (i : I) → X n d i.val) (s : I) :
    decodePiBits I (e.encCoalition n d I x) s = e.enc s.val (e.rep n d s.val (x s)) := by
  rw [encCoalition_eq_encPi, decodePiBits_encPi]

/-- Total word-level extension of a strict-PPT program into `encBits`. -/
private noncomputable def pptWordExt {α : Type} {enc : α ↪ List Bool}
    {f : α → ProbComp (List Bool)} (hf : IsPPTOn enc encBits f) :
    List Bool → ProbComp (List Bool) :=
  Classical.choose (hf.exists_extension ComputableInPolyTime.id' fun _ => rfl)

/-- `pptWordExt hf` is uniform strict PPT on raw bit words. -/
private theorem isPPTOn_pptWordExt {α : Type} {enc : α ↪ List Bool}
    {f : α → ProbComp (List Bool)} (hf : IsPPTOn enc encBits f) :
    IsPPTOn encBits encBits (pptWordExt hf) :=
  (Classical.choose_spec (hf.exists_extension ComputableInPolyTime.id' fun _ => rfl)).1

/-- On encoded inputs `enc a`, `pptWordExt hf` has the exact distribution of `f a`. -/
private theorem eval_pptWordExt {α : Type} {enc : α ↪ List Bool}
    {f : α → ProbComp (List Bool)} (hf : IsPPTOn enc encBits f) (a : α) :
    ProbComp.eval (pptWordExt hf (enc a)) = ProbComp.eval (f a) :=
  (Classical.choose_spec (hf.exists_extension ComputableInPolyTime.id' fun _ => rfl)).2 a

/-- Total word-level extension of a strict-PPT Boolean program. -/
private noncomputable def pptBoolExt {α : Type} {enc : α ↪ List Bool} {f : α → ProbComp Bool}
    (hf : IsPPTOn enc encBool f) : List Bool → ProbComp Bool :=
  Classical.choose hf.exists_bool_extension

/-- `pptBoolExt hf` is uniform strict PPT on raw bit words. -/
private theorem isPPTOn_pptBoolExt {α : Type} {enc : α ↪ List Bool} {f : α → ProbComp Bool}
    (hf : IsPPTOn enc encBool f) :
    IsPPTOn encBits encBool (pptBoolExt hf) :=
  (Classical.choose_spec hf.exists_bool_extension).1

/-- On encoded inputs `enc a`, `pptBoolExt hf` has the exact distribution of `f a`. -/
private theorem eval_pptBoolExt {α : Type} {enc : α ↪ List Bool} {f : α → ProbComp Bool}
    (hf : IsPPTOn enc encBool f) (a : α) :
    ProbComp.eval (pptBoolExt hf (enc a)) = ProbComp.eval (f a) :=
  (Classical.choose_spec hf.exists_bool_extension).2 a

/-- Transport `IsPPTOn` across pointwise-equal output encodings. -/
private theorem isPPTOn_of_enc_eq {α β : Type} {encIn : α ↪ List Bool}
    {encOut₁ encOut₂ : β ↪ List Bool} {f : α → ProbComp β}
    (h : IsPPTOn encIn encOut₁ f) (heq : ∀ b, encOut₁ b = encOut₂ b) :
    IsPPTOn encIn encOut₂ f :=
  isPPTOn_iff_encoded.mpr ((isPPTOn_iff_encoded.mp h).congr fun a => by
    simp only [ProbComp.eval_map]; exact congrArg (PMF.map · _) (funext heq))

/-- Dependent table encoding with a constant element encoding equals `encPi`. -/
private theorem encDPi_const_eq_encPi {Index α : Type} [Fintype Index] (e : α ↪ List Bool)
    (f : Index → α) :
    encDPi (fun _ : Index => e) f = encPi e f := by
  rw [encDPi_apply, encPi_apply, encPi_apply, encList_eq_encList_bits_map e, List.map_ofFn]
  rfl

/-- Decoding a framed pair `encProd e₁ e₂ p` with `Decoder.pair Decoder.bits Decoder.bits` recovers
`(e₁ p.1, e₂ p.2)`. -/
private theorem decode_encProd_bits {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (p : α × β) :
    (Decoder.pair Decoder.bits Decoder.bits).decode (encProd e₁ e₂ p) = (e₁ p.1, e₂ p.2) := by
  simpa only [encProd_apply, encBits_apply] using
    (Decoder.pair Decoder.bits Decoder.bits).decode_enc (e₁ p.1, e₂ p.2)

/-- Pulling an embedded schedule transcript back to an embedded slot is injective. -/
private theorem pullScheduleReceived_injective {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) {s : Fin k} {i : Fin m} (hs : parties s = i) :
    (sc : Schedule k spec) → Function.Injective (pullScheduleReceived parties sc hs)
  | [], _, _, _ => rfl
  | .message _ r₀ _ :: rest, r₁, r₂, h => by
    rcases Prod.mk.inj h with ⟨h₁, h₂⟩
    refine Prod.ext (funext fun hr => ?_) (pullScheduleReceived_injective parties hs rest h₂)
    have hsr : s = r₀ := parties.injective (hs.trans hr)
    subst hsr
    exact congrFun h₁ rfl
  | .oracle _ subParties :: rest, r₁, r₂, h => by
    rcases Prod.mk.inj h with ⟨h₁, h₂⟩
    refine Prod.ext (funext fun t => funext fun ht => ?_)
      (pullScheduleReceived_injective parties hs rest h₂)
    have hst : subParties t = s := parties.injective (ht.trans hs.symm)
    exact congrFun (congrFun h₁ t) hst

end Detail

open Detail

/-- Total word-level extension of a deterministic polynomial-time function into `encBits`. -/
private noncomputable def detWordExt {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) : List Bool → List Bool :=
  Classical.choose hf.exists_bits_extension

private theorem detWordExt_polyTime {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (detWordExt hf) encBits encBits :=
  (Classical.choose_spec hf.exists_bits_extension).1

private theorem detWordExt_apply {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) (a : α) :
    detWordExt hf (enc a) = f a :=
  (Classical.choose_spec hf.exists_bits_extension).2 a

private theorem detWordExt_param_apply {Desc : Type} {encDesc : Desc ↪ List Bool}
    {Val : ℕ → Desc → Type} {encVal : (n : ℕ) → (d : Desc) → Val n d ↪ List Bool}
    {f : ParamValue Desc Val → List Bool}
    (hf : ComputableInPolyTime f (encParamValue encDesc encVal) encBits)
    (n : ℕ) (d : Desc) (v : Val n d) :
    detWordExt hf (encProd encUnary (encProd encDesc encBits) (n, d, encVal n d v)) =
      f ⟨n, d, v⟩ :=
  detWordExt_apply hf ⟨n, d, v⟩

/-! ### Part 2: `ScheduleFamily`, slot encodings, and `SubProtocolEncoding` -/

/-- The `MultiOracleSpec` at `(n, d)` with fixed operation set `Op` and arities `arity`, and
`(n, d)`-dependent query and answer types. -/
@[expose, reducible] def indexedOracleSpec {Desc : Type} (Op : Type) (arity : Op → ℕ)
    (Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type)
    (n : ℕ) (d : Desc) : MultiOracleSpec where
  Op := Op
  arity := arity
  Query := Query n d
  Answer := Answer n d

/-- Static round skeleton of an `m`-party protocol family calling `indexedOracleSpec`, with
`(n, d)`-dependent message types. -/
inductive ScheduleFamily (m : ℕ) (Desc : Type) (Op : Type) (arity : Op → ℕ)
    (Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type) : Type 1 where
  /-- End of the protocol. -/
  | nil
  /-- Point-to-point message from `sender` to `receiver` of `(n, d)`-dependent type `Msg n d`. -/
  | message (sender receiver : Fin m) (Msg : ℕ → Desc → Type)
      (rest : ScheduleFamily m Desc Op arity Query Answer)
  /-- Ideal oracle call to `op` by parties `parties`. -/
  | oracle (op : Op) (parties : Fin (arity op) ↪ Fin m)
      (rest : ScheduleFamily m Desc Op arity Query Answer)

namespace ScheduleFamily

variable {m : ℕ} {Desc Op : Type} {arity : Op → ℕ}
  {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}

/-- Instantiate a `ScheduleFamily` at security parameter `n` and public parameters `d`. -/
@[expose, reducible] def atParam :
    ScheduleFamily m Desc Op arity Query Answer → (n : ℕ) → (d : Desc) →
      Schedule m (indexedOracleSpec Op arity Query Answer n d)
  | .nil, _, _ => []
  | .message s r Msg rest, n, d => .message s r (Msg n d) :: rest.atParam n d
  | .oracle op parties rest, n, d => .oracle op parties :: rest.atParam n d

/-- Static count of oracle rounds in a `ScheduleFamily`. -/
@[expose, reducible] def oracleRounds : ScheduleFamily m Desc Op arity Query Answer → ℕ
  | .nil => 0
  | .message _ _ _ rest => rest.oracleRounds
  | .oracle _ _ rest => rest.oracleRounds + 1

/-- Every instantiation `sc.atParam n d` has `sc.oracleRounds` oracle rounds. -/
@[simp] theorem oracleRounds_atParam (sc : ScheduleFamily m Desc Op arity Query Answer)
    (n : ℕ) (d : Desc) : (sc.atParam n d).oracleRounds = sc.oracleRounds := by
  induction sc with
  | nil => rfl
  | message _ _ _ _ ih => exact ih
  | oracle _ _ _ ih => exact congrArg (· + 1) ih

/-- Operation invoked at the `j`-th oracle round (`j < sc.oracleRounds`). -/
@[expose, reducible] def nthOp : (sc : ScheduleFamily m Desc Op arity Query Answer) →
    (j : ℕ) → j < sc.oracleRounds → Op
  | .nil, _, hj => absurd hj (Nat.not_lt_zero _)
  | .message _ _ _ rest, j, hj => rest.nthOp j hj
  | .oracle op _ _, 0, _ => op
  | .oracle _ _ rest, j + 1, hj => rest.nthOp j (Nat.lt_of_succ_lt_succ hj)

/-- Party embedding of the `j`-th oracle round (`j < sc.oracleRounds`). -/
@[expose, reducible] def nthParties : (sc : ScheduleFamily m Desc Op arity Query Answer) →
    (j : ℕ) → (hj : j < sc.oracleRounds) → Fin (arity (sc.nthOp j hj)) ↪ Fin m
  | .nil, _, hj => absurd hj (Nat.not_lt_zero _)
  | .message _ _ _ rest, j, hj => rest.nthParties j hj
  | .oracle _ parties _, 0, _ => parties
  | .oracle _ _ rest, j + 1, hj => rest.nthParties j (Nat.lt_of_succ_lt_succ hj)

/-- Remaining schedule after the `j`-th oracle round (`j < sc.oracleRounds`). -/
private def nthRest : (sc : ScheduleFamily m Desc Op arity Query Answer) →
    (j : ℕ) → j < sc.oracleRounds → ScheduleFamily m Desc Op arity Query Answer
  | .nil, _, hj => absurd hj (Nat.not_lt_zero _)
  | .message _ _ _ rest, j, hj => rest.nthRest j hj
  | .oracle _ _ rest, 0, _ => rest
  | .oracle _ _ rest, j + 1, hj => rest.nthRest j (Nat.lt_of_succ_lt_succ hj)

/-- Corrupted sub-coalition of the `j`-th oracle round (`j < sc.oracleRounds`). -/
@[expose, reducible] def nthSubCoalition (I : Finset (Fin m))
    (sc : ScheduleFamily m Desc Op arity Query Answer) (j : ℕ) (hj : j < sc.oracleRounds) :
    Finset (Fin (arity (sc.nthOp j hj))) :=
  subCoalition (sc.nthParties j hj) I

end ScheduleFamily

/-! #### Slot encodings for embedded rounds and proof-domain indexed tuples -/

/-- The unique slot `s : Fin k` with `parties s = i`, if any. -/
@[expose] noncomputable def slotOf {k m : ℕ} (parties : Fin k ↪ Fin m) (i : Fin m) :
    Option { s : Fin k // parties s = i } :=
  if h : ∃ s : Fin k, parties s = i then some ⟨Classical.choose h, Classical.choose_spec h⟩
  else none

/-- If `parties s = i`, then `slotOf parties i` returns `some ⟨s, hs⟩`. -/
theorem slotOf_eq_some {k m : ℕ} (parties : Fin k ↪ Fin m) {i : Fin m} {s : Fin k}
    (hs : parties s = i) : slotOf parties i = some ⟨s, hs⟩ := by
  have hex : ∃ s' : Fin k, parties s' = i := ⟨s, hs⟩
  simp only [slotOf, hex, ↓reduceDIte, Option.some.injEq]
  exact Subtype.ext (parties.injective ((Classical.choose_spec hex).trans hs.symm))

/-- Encode a proof-domain indexed slot tuple `(s : Fin k) → parties s = i → F s` into a single
word: the word of the unique slot mapped to `i`, or `[]` when `i` is outside the image of
`parties`. -/
@[expose] noncomputable def encSlotTuple {k m : ℕ} (parties : Fin k ↪ Fin m) {F : Fin k → Type}
    (encF : (s : Fin k) → F s ↪ List Bool) (i : Fin m) :
    ((s : Fin k) → parties s = i → F s) ↪ List Bool where
  toFun f := match slotOf parties i with
    | none => []
    | some ⟨s, hs⟩ => encF s (f s hs)
  inj' f₁ f₂ h := funext fun s => funext fun hs => by
    rw [slotOf_eq_some parties hs] at h
    exact (encF s).injective h

private theorem encSlotTuple_apply {k m : ℕ} (parties : Fin k ↪ Fin m) {F : Fin k → Type}
    (encF : (s : Fin k) → F s ↪ List Bool) (i : Fin m) (f : (s : Fin k) → parties s = i → F s) :
    encSlotTuple parties encF i f = match slotOf parties i with
      | none => []
      | some ⟨s, hs⟩ => encF s (f s hs) := rfl

private theorem subsingleton_embedded_received {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) {i : Fin m} (hi : ∀ s, parties s ≠ i) :
    (sc : Schedule k spec) → ∀ r₁ r₂ : Schedule.Received (sc.map (Round.embed parties)) i, r₁ = r₂
  | [], _, _ => rfl
  | .message _ r₀ _ :: rest, r₁, r₂ =>
    Prod.ext (funext fun h => absurd h.symm (hi r₀))
      (subsingleton_embedded_received parties hi rest r₁.2 r₂.2)
  | .oracle _ subParties :: rest, r₁, r₂ =>
    Prod.ext (funext fun t => funext fun h => absurd h (hi (subParties t)))
      (subsingleton_embedded_received parties hi rest r₁.2 r₂.2)

/-- Encode an embedded subprotocol transcript `Schedule.Received (sc.map (Round.embed parties)) i`
via the subprotocol's per-slot transcript encoding `encR`: uses `pullScheduleReceived` at the unique
slot mapped to `i`, or `[]` outside the image of `parties`. Works for arbitrary (possibly
oracle-hybrid) subschedules `sc`. -/
@[expose] noncomputable def encEmbeddedReceived {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) (sc : Schedule k spec)
    (encR : (s : Fin k) → sc.Received s ↪ List Bool) (i : Fin m) :
    Schedule.Received (sc.map (Round.embed parties)) i ↪ List Bool where
  toFun r := match slotOf parties i with
    | none => []
    | some ⟨s, hs⟩ => encR s (pullScheduleReceived parties sc hs r)
  inj' r₁ r₂ h := by
    by_cases hex : ∃ s, parties s = i
    · obtain ⟨s, hs⟩ := hex
      rw [slotOf_eq_some parties hs] at h
      exact pullScheduleReceived_injective parties hs sc ((encR s).injective h)
    · exact subsingleton_embedded_received parties (fun s hs => hex ⟨s, hs⟩) sc r₁ r₂

private theorem encEmbeddedReceived_apply {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) (sc : Schedule k spec)
    (encR : (s : Fin k) → sc.Received s ↪ List Bool) (i : Fin m)
    (r : Schedule.Received (sc.map (Round.embed parties)) i) :
    encEmbeddedReceived parties sc encR i r = match slotOf parties i with
      | none => []
      | some ⟨s, hs⟩ => encR s (pullScheduleReceived parties sc hs r) := rfl

/-- Word representation of a subprotocol party's view: its encoded input, coins, and received
transcript. -/
structure SubViewWords where
  /-- The party's encoded input word. -/
  input : List Bool
  /-- The party's encoded coin word. -/
  coins : List Bool
  /-- The party's encoded received-transcript word. -/
  received : List Bool

/-- Framing encoding for `SubViewWords`: `input` and `coins` framed, then `received`. -/
enc_structure encSubViewWords : SubViewWords where
  input : encBits, coins : encBits, received : encBits

/-- Total decoder for `encSubViewWords`. -/
private def decSubViewWords : Decoder encSubViewWords :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).map
    (fun (i, c, r) => ⟨i, c, r⟩)
    (fun s => (s.input, (s.coins, s.received)))
    (fun _ => rfl) fun _ => rfl

/-- Decomposed encoding of a subprotocol family `Sub`: encodes public parameters, inputs, outputs,
coins, and received transcripts separately so composed protocols can embed arbitrary (possibly
oracle-hybrid) subprotocols without flattening their internal schedules. -/
structure SubProtocolEncoding {k : ℕ} (Sub : ProtocolFamily k) where
  /-- Encoding of public parameters. -/
  desc : Sub.Desc ↪ List Bool
  /-- Encoding of subprotocol party inputs. -/
  input : PartyEncoding Sub.Desc k Sub.In
  /-- Encoding of subprotocol party outputs. -/
  output : PartyEncoding Sub.Desc k Sub.Out
  /-- Encoding of subprotocol party coins. -/
  coins : PartyEncoding Sub.Desc k Sub.Coins
  /-- Encoding of subprotocol party received transcripts. -/
  received : PartyEncoding Sub.Desc k fun n d s => (Sub.sc n d).Received s

/-- Turn a `SubProtocolEncoding` into a `ProtocolFamily.Encoding` whose view representation is
`SubViewWords`. -/
@[expose, reducible] noncomputable def SubProtocolEncoding.toEncoding {k : ℕ}
    {Sub : ProtocolFamily k} (E : SubProtocolEncoding Sub) : Sub.Encoding where
  desc := E.desc
  input := E.input
  output := E.output
  view :=
    { Rep := fun _ => SubViewWords
      enc := fun _ => encSubViewWords
      rep := fun n d s =>
        { toFun v := ⟨E.input.enc s (E.input.rep n d s v.input),
            E.coins.enc s (E.coins.rep n d s v.coins),
            E.received.enc s (E.received.rep n d s v.received)⟩
          inj' v₁ v₂ h := by
            rcases SubViewWords.mk.inj h with ⟨hi, hc, hr⟩
            exact PartyView.ext ((E.input.rep n d s).injective ((E.input.enc s).injective hi))
              ((E.coins.rep n d s).injective ((E.coins.enc s).injective hc))
              ((E.received.rep n d s).injective ((E.received.enc s).injective hr)) } }

/-- Extract a corrupted slot's `SubViewWords` from a coalition view word encoded by
`E.toEncoding.view.encCoalition`. -/
private noncomputable def Detail.decodeSubViewWords {k : ℕ} (J : Finset (Fin k))
    (s : J) (vWord : List Bool) : SubViewWords :=
  decSubViewWords.decode (decodePiBits J vWord s)

/-- `Detail.decodeSubViewWords` recovers a corrupted slot's encoded view components. -/
private theorem Detail.decodeSubViewWords_encCoalition {k : ℕ} {Sub : ProtocolFamily k}
    (E : SubProtocolEncoding Sub) (n : ℕ) (d : Sub.Desc) (J : Finset (Fin k))
    (v : (s : J) → PartyView (Sub.In n d) (Sub.Coins n d) (Sub.sc n d) s) (s : J) :
    decodeSubViewWords J s (E.toEncoding.view.encCoalition n d J v) =
      ⟨E.input.enc s (E.input.rep n d s (v s).input),
       E.coins.enc s (E.coins.rep n d s (v s).coins),
       E.received.enc s (E.received.rep n d s (v s).received)⟩ := by
  simp only [decodeSubViewWords, PartyEncoding.encCoalition, Function.Embedding.coeFn_mk,
    encDPi_apply, decodePiBits_encPi]
  exact decSubViewWords.decode_enc _

/-- `Detail.decodeSubViewWords` is computable in polynomial time. -/
private theorem Detail.decodeSubViewWords_polyTime {k : ℕ} (J : Finset (Fin k)) (s : J) :
    ComputableInPolyTime (decodeSubViewWords J s) encBits encSubViewWords :=
  decSubViewWords.computableInPolyTime.comp
    ((ComputableInPolyTime.pi_apply encBits s).comp (decodePiBits_polyTime J))

/-! ### Part 3: Structural composed-view encodings and `OuterStepsPPT` -/

/-- Step-by-step polynomial-time witness and message-encoding bundle for a family of `Steps`
along a `ScheduleFamily`: supplies an encoding `encMsg` for each `.message` round alongside
`ComputableInPolyTime` certificates for `send`, `query`, and `output` relative to the inductively
built per-party state encodings `encState`. -/
inductive OuterStepsPPT {m : ℕ} {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    (encDesc : Desc ↪ List Bool)
    (qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op))
    (aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op))
    {Out : ℕ → Desc → Fin m → Type} (outEnc : PartyEncoding Desc m Out) :
    (sc : ScheduleFamily m Desc Op arity Query Answer) →
    (State : ℕ → Desc → Fin m → Type) →
    ((n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool) →
    ((n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)) → Type 1 where
  /-- Final output computation for each party is computable in polynomial time. -/
  | done {State : ℕ → Desc → Fin m → Type}
      {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
      (output : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i → Out n d i)
      (houtput : ∀ i : Fin m, ComputableInPolyTime
        (fun p : ParamValue Desc (fun n d => State n d i) =>
          outEnc.enc i (outEnc.rep p.secParam p.desc i (output p.secParam p.desc i p.val)))
        (encParamValue encDesc (fun n d => encState n d i)) encBits) :
      OuterStepsPPT encDesc qEnc aEnc outEnc .nil State encState (fun n d => .done (output n d))
  /-- Message round: message encoding `encMsg` and polynomial-time `send`, plus continuation. -/
  | message {s₀ r₀ : Fin m} {Msg : ℕ → Desc → Type}
      {rest : ScheduleFamily m Desc Op arity Query Answer}
      {State : ℕ → Desc → Fin m → Type}
      {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
      (encMsg : (n : ℕ) → (d : Desc) → Msg n d ↪ List Bool)
      (send : (n : ℕ) → (d : Desc) → State n d s₀ → Msg n d)
      {nextSteps : (n : ℕ) → (d : Desc) →
        Steps (fun i => State n d i ×
          (Round.message (spec := indexedOracleSpec Op arity Query Answer n d) s₀ r₀
            (Msg n d)).Received i) (Out n d) (rest.atParam n d)}
      (hsend : ComputableInPolyTime
        (fun p : ParamValue Desc (fun n d => State n d s₀) =>
          encMsg p.secParam p.desc (send p.secParam p.desc p.val))
        (encParamValue encDesc (fun n d => encState n d s₀)) encBits)
      (next : OuterStepsPPT encDesc qEnc aEnc outEnc rest
        (fun n d i => State n d i ×
          (Round.message (spec := indexedOracleSpec Op arity Query Answer n d) s₀ r₀
            (Msg n d)).Received i)
        (fun n d i => encProd (encState n d i) (encRoundMessageReceived (encMsg n d) i))
        nextSteps) :
      OuterStepsPPT encDesc qEnc aEnc outEnc (.message s₀ r₀ Msg rest) State encState
        (fun n d => .message (send n d) (nextSteps n d))
  /-- Oracle round: polynomial-time per-slot `query`, plus continuation. -/
  | oracle {op : Op} {parties : Fin (arity op) ↪ Fin m}
      {rest : ScheduleFamily m Desc Op arity Query Answer}
      {State : ℕ → Desc → Fin m → Type}
      {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
      (query : (n : ℕ) → (d : Desc) → (s : Fin (arity op)) →
        State n d (parties s) → Query n d op s)
      {nextSteps : (n : ℕ) → (d : Desc) →
        Steps (fun i => State n d i ×
          (Round.oracle (spec := indexedOracleSpec Op arity Query Answer n d) op parties).Received
            i) (Out n d) (rest.atParam n d)}
      (hquery : ∀ s : Fin (arity op), ComputableInPolyTime
        (fun p : ParamValue Desc (fun n d => State n d (parties s)) =>
          (qEnc op).enc s ((qEnc op).rep p.secParam p.desc s
            (query p.secParam p.desc s p.val)))
        (encParamValue encDesc (fun n d => encState n d (parties s))) encBits)
      (next : OuterStepsPPT encDesc qEnc aEnc outEnc rest
        (fun n d i => State n d i ×
          (Round.oracle (spec := indexedOracleSpec Op arity Query Answer n d) op parties).Received
            i)
        (fun n d i => encProd (encState n d i)
          (encSlotTuple parties (fun s => ((aEnc op).rep n d s).trans ((aEnc op).enc s)) i))
        nextSteps) :
      OuterStepsPPT encDesc qEnc aEnc outEnc (.oracle op parties rest) State encState
        (fun n d => .oracle (query n d) (nextSteps n d))

namespace OuterStepsPPT

variable {m : ℕ} {Desc Op : Type} {arity : Op → ℕ}
  {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
  {encDesc : Desc ↪ List Bool}
  {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
  {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
  {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}

/-- Structural encoding of an outer party's received transcript `(sc.atParam n d).Received i`. -/
@[expose] noncomputable def encOuterReceived :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    (n : ℕ) → (d : Desc) → (i : Fin m) → (sc.atParam n d).Received i ↪ List Bool
  | .nil, _, _, _, .done _ _, _, _, _ => encUnit
  | .message _ _ _ _, _, _, _, .message encMsg _ _ next, n, d, i =>
    encProd (encRoundMessageReceived (encMsg n d) i) (encOuterReceived next n d i)
  | .oracle op parties _, _, _, _, .oracle _ _ next, n, d, i =>
    encProd
      (encSlotTuple parties (fun s => ((aEnc op).rep n d s).trans ((aEnc op).enc s)) i)
      (encOuterReceived next n d i)

/-- Structural encoding of a party's composed subprotocol coins and composed received transcript
along `Schedule.compose (fun op => sc₂ op n d) (sc.atParam n d)`. -/
@[expose] noncomputable def encComposedSubView
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    (sc₂ : (op : Op) → (n : ℕ) → (d : Desc) → Schedule (arity op) (spec₂ n d))
    (Coins₂ : (op : Op) → (n : ℕ) → (d : Desc) → Fin (arity op) → Type)
    (cEnc : (op : Op) → PartyEncoding Desc (arity op) (Coins₂ op))
    (rEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d s => (sc₂ op n d).Received s)) :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    (n : ℕ) → (d : Desc) → (i : Fin m) →
    (Schedule.SubCoins (fun op => Coins₂ op n d) (sc.atParam n d) i ×
      Schedule.Received (Schedule.compose (fun op => sc₂ op n d) (sc.atParam n d)) i) ↪ List Bool
  | .nil, _, _, _, .done _ _, _, _, _ => encProd encUnit encUnit
  | .message _ _ _ _, _, _, _, .message encMsg _ _ next, n, d, i =>
    let eM := encRoundMessageReceived (encMsg n d) i
    let eNext := encComposedSubView sc₂ Coins₂ cEnc rEnc next n d i
    { toFun := fun (c, (msg, rTail)) => encProd encBits encBits (eM msg, eNext (c, rTail))
      inj' := fun (c₁, (m₁, r₁)) (c₂, (m₂, r₂)) h => by
        rcases Prod.mk.inj ((encProd encBits encBits).injective h) with ⟨hm, ht⟩
        rcases Prod.mk.inj (eNext.injective ht) with ⟨hc, hr⟩
        exact Prod.ext hc (Prod.ext (eM.injective hm) hr) }
  | .oracle op parties _, _, _, _, .oracle _ _ next, n, d, i =>
    let eC := encSlotTuple parties (fun s => ((cEnc op).rep n d s).trans ((cEnc op).enc s)) i
    let eR := encEmbeddedReceived parties (sc₂ op n d)
      (fun s => ((rEnc op).rep n d s).trans ((rEnc op).enc s)) i
    let eNext := encComposedSubView sc₂ Coins₂ cEnc rEnc next n d i
    { toFun := fun ((cHead, cTail), r) =>
        let (rHead, rTail) :=
          Schedule.Received.split (sc₁ := (sc₂ op n d).map (Round.embed parties)) r
        encProd (encProd encBits encBits) encBits ((eC cHead, eR rHead), eNext (cTail, rTail))
      inj' := fun ((cH₁, cT₁), r₁) ((cH₂, cT₂), r₂) h => by
        rcases Prod.mk.inj ((encProd (encProd encBits encBits) encBits).injective h) with ⟨hcr, ht⟩
        rcases Prod.mk.inj hcr with ⟨hc, hr⟩
        rcases Prod.mk.inj (eNext.injective ht) with ⟨hct, hrt⟩
        refine Prod.ext (Prod.ext (eC.injective hc) hct) ?_
        rw [← Schedule.Received.append_split (sc₁ := (sc₂ op n d).map (Round.embed parties)) r₁,
            ← Schedule.Received.append_split (sc₁ := (sc₂ op n d).map (Round.embed parties)) r₂]
        exact congrArg₂ Schedule.Received.append (eR.injective hr) hrt }

private theorem encComposedSubView_message
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    (sc₂ : (op : Op) → (n : ℕ) → (d : Desc) → Schedule (arity op) (spec₂ n d))
    (Coins₂ : (op : Op) → (n : ℕ) → (d : Desc) → Fin (arity op) → Type)
    (cEnc : (op : Op) → PartyEncoding Desc (arity op) (Coins₂ op))
    (rEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d s => (sc₂ op n d).Received s))
    {s₀ r₀ : Fin m} {Msg : ℕ → Desc → Type} {rest : ScheduleFamily m Desc Op arity Query Answer}
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    (encMsg : (n : ℕ) → (d : Desc) → Msg n d ↪ List Bool)
    (send : (n : ℕ) → (d : Desc) → State n d s₀ → Msg n d)
    {nextSteps : (n : ℕ) → (d : Desc) →
      Steps (fun i => State n d i ×
        (Round.message (spec := indexedOracleSpec Op arity Query Answer n d) s₀ r₀
          (Msg n d)).Received i) (Out n d) (rest.atParam n d)}
    (hsend : ComputableInPolyTime
      (fun p : ParamValue Desc (fun n d => State n d s₀) =>
        encMsg p.secParam p.desc (send p.secParam p.desc p.val))
      (encParamValue encDesc (fun n d => encState n d s₀)) encBits)
    (next : OuterStepsPPT encDesc qEnc aEnc outEnc rest
      (fun n d i => State n d i ×
        (Round.message (spec := indexedOracleSpec Op arity Query Answer n d) s₀ r₀
          (Msg n d)).Received i)
      (fun n d i => encProd (encState n d i) (encRoundMessageReceived (encMsg n d) i)) nextSteps)
    (n : ℕ) (d : Desc) (i : Fin m)
    (c : Schedule.SubCoins (fun op => Coins₂ op n d) (rest.atParam n d) i)
    (msg : (Round.message (spec := indexedOracleSpec Op arity Query Answer n d) s₀ r₀
      (Msg n d)).Received i)
    (rTail : Schedule.Received (Schedule.compose (fun op => sc₂ op n d) (rest.atParam n d)) i) :
    (OuterStepsPPT.message encMsg send hsend next).encComposedSubView sc₂ Coins₂ cEnc rEnc n d i
        (c, (msg, rTail)) =
      encProd encBits encBits
        (encRoundMessageReceived (encMsg n d) i msg,
         next.encComposedSubView sc₂ Coins₂ cEnc rEnc n d i (c, rTail)) := rfl

private theorem encComposedSubView_oracle
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    (sc₂ : (op : Op) → (n : ℕ) → (d : Desc) → Schedule (arity op) (spec₂ n d))
    (Coins₂ : (op : Op) → (n : ℕ) → (d : Desc) → Fin (arity op) → Type)
    (cEnc : (op : Op) → PartyEncoding Desc (arity op) (Coins₂ op))
    (rEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d s => (sc₂ op n d).Received s))
    {op : Op} {parties : Fin (arity op) ↪ Fin m}
    {rest : ScheduleFamily m Desc Op arity Query Answer}
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    (query : (n : ℕ) → (d : Desc) → (s : Fin (arity op)) → State n d (parties s) → Query n d op s)
    {nextSteps : (n : ℕ) → (d : Desc) →
      Steps (fun i => State n d i ×
        (Round.oracle (spec := indexedOracleSpec Op arity Query Answer n d) op parties).Received i)
        (Out n d) (rest.atParam n d)}
    (hquery : ∀ s : Fin (arity op), ComputableInPolyTime
      (fun p : ParamValue Desc (fun n d => State n d (parties s)) =>
        (qEnc op).enc s ((qEnc op).rep p.secParam p.desc s (query p.secParam p.desc s p.val)))
      (encParamValue encDesc (fun n d => encState n d (parties s))) encBits)
    (next : OuterStepsPPT encDesc qEnc aEnc outEnc rest
      (fun n d i => State n d i ×
        (Round.oracle (spec := indexedOracleSpec Op arity Query Answer n d) op parties).Received i)
      (fun n d i => encProd (encState n d i)
        (encSlotTuple parties (fun s => ((aEnc op).rep n d s).trans ((aEnc op).enc s)) i))
      nextSteps)
    (n : ℕ) (d : Desc) (i : Fin m)
    (cHead : (s : Fin (arity op)) → parties s = i → Coins₂ op n d s)
    (cTail : Schedule.SubCoins (fun op => Coins₂ op n d) (rest.atParam n d) i)
    (rHead : Schedule.Received ((sc₂ op n d).map (Round.embed parties)) i)
    (rTail : Schedule.Received (Schedule.compose (fun op => sc₂ op n d) (rest.atParam n d)) i) :
    (OuterStepsPPT.oracle query hquery next).encComposedSubView sc₂ Coins₂ cEnc rEnc n d i
        ((cHead, cTail), rHead.append rTail) =
      encProd (encProd encBits encBits) encBits
        ((encSlotTuple parties (fun s => ((cEnc op).rep n d s).trans ((cEnc op).enc s)) i cHead,
          encEmbeddedReceived parties (sc₂ op n d)
            (fun s => ((rEnc op).rep n d s).trans ((rEnc op).enc s)) i rHead),
         next.encComposedSubView sc₂ Coins₂ cEnc rEnc n d i (cTail, rTail)) := by
  change encProd (encProd encBits encBits) encBits
    ((encSlotTuple parties (fun s => ((cEnc op).rep n d s).trans ((cEnc op).enc s)) i cHead,
      encEmbeddedReceived parties (sc₂ op n d)
        (fun s => ((rEnc op).rep n d s).trans ((rEnc op).enc s)) i (rHead.append rTail).split.1),
     next.encComposedSubView sc₂ Coins₂ cEnc rEnc n d i (cTail, (rHead.append rTail).split.2)) = _
  rw [Schedule.Received.split_append]

/-- Bundled continuation state, encoding, steps, and `OuterStepsPPT` witness for a suffix. -/
private structure SuffixSteps (encDesc : Desc ↪ List Bool)
    (qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op))
    (aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op))
    (outEnc : PartyEncoding Desc m Out)
    (rest : ScheduleFamily m Desc Op arity Query Answer) : Type 1 where
  State : ℕ → Desc → Fin m → Type
  encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool
  steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (rest.atParam n d)
  witness : OuterStepsPPT encDesc qEnc aEnc outEnc rest State encState steps

/-- Continuation witness immediately after the `j`-th oracle round (`j < sc.oracleRounds`). -/
private noncomputable def nthSuffix :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    (j : ℕ) → (hj : j < sc.oracleRounds) →
    SuffixSteps encDesc qEnc aEnc outEnc (sc.nthRest j hj)
  | .nil, _, _, _, .done _ _, _, hj => absurd hj (Nat.not_lt_zero _)
  | .message _ _ _ _, _, _, _, .message _ _ _ next, j, hj => nthSuffix next j hj
  | .oracle _ _ _, _, _, _, .oracle _ _ next, 0, _ => ⟨_, _, _, next⟩
  | .oracle _ _ _, _, _, _, .oracle _ _ next, j + 1, hj =>
    nthSuffix next j (Nat.lt_of_succ_lt_succ hj)

end OuterStepsPPT

/-! ### Part 4: Composed protocol family, encodings, and component efficiency -/

/-- Bundle of a `ScheduleFamily`-shaped outer protocol family and compatible subprotocol families
sharing public parameters `Desc` and lower oracle spec `spec₂`. -/
structure CompositionSystem (m : ℕ) where
  /-- Shared public parameter type. -/
  Desc : Type
  /-- Operation index type of the intermediate oracle spec. -/
  Op : Type
  /-- Arity of each intermediate oracle operation. -/
  arity : Op → ℕ
  /-- Query types of the intermediate oracle spec at `(n, d)`. -/
  Query : ℕ → Desc → (op : Op) → Fin (arity op) → Type
  /-- Answer types of the intermediate oracle spec at `(n, d)`. -/
  Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type
  /-- Fixed outer schedule skeleton with `(n, d)`-dependent message types. -/
  sc₁ : ScheduleFamily m Desc Op arity Query Answer
  /-- Outer party input types. -/
  In : ℕ → Desc → Fin m → Type
  /-- Outer party coin types. -/
  Coins₁ : ℕ → Desc → Fin m → Type
  /-- Outer party output types. -/
  Out : ℕ → Desc → Fin m → Type
  /-- Outer protocol at `(n, d)`. -/
  outer : (n : ℕ) → (d : Desc) →
    Protocol m (indexedOracleSpec Op arity Query Answer n d) (sc₁.atParam n d)
      (In n d) (Coins₁ n d) (Out n d)
  /-- Lower-level oracle specification shared by all subprotocols at `(n, d)`. -/
  spec₂ : ℕ → Desc → MultiOracleSpec
  /-- Subprotocol schedule for operation `op` at `(n, d)`. -/
  sc₂ : (op : Op) → (n : ℕ) → (d : Desc) → Schedule (arity op) (spec₂ n d)
  /-- Subprotocol coin types for operation `op` at `(n, d)`. -/
  Coins₂ : (op : Op) → (n : ℕ) → (d : Desc) → Fin (arity op) → Type
  /-- Subprotocol for operation `op` at `(n, d)`. -/
  sub : (op : Op) → (n : ℕ) → (d : Desc) →
    Protocol (arity op) (spec₂ n d) (sc₂ op n d) (Query n d op) (Coins₂ op n d) (Answer n d op)

namespace CompositionSystem

variable {m : ℕ} (S : CompositionSystem m)

/-- The outer protocol of `S` as a `ProtocolFamily m`. -/
@[expose, reducible] noncomputable def outerFamily : ProtocolFamily m where
  Desc := S.Desc
  spec := indexedOracleSpec S.Op S.arity S.Query S.Answer
  sc := S.sc₁.atParam
  In := S.In
  Coins := S.Coins₁
  Out := S.Out
  protocol := S.outer

/-- The subprotocol for operation `op` of `S` as a `ProtocolFamily (S.arity op)`. -/
@[expose, reducible] noncomputable def subFamily (op : S.Op) : ProtocolFamily (S.arity op) where
  Desc := S.Desc
  spec := S.spec₂
  sc := S.sc₂ op
  In n d := S.Query n d op
  Coins := S.Coins₂ op
  Out n d := S.Answer n d op
  protocol := S.sub op

/-- The composed protocol `P.compose Sub` of `S` as a `ProtocolFamily m`. -/
@[expose, reducible] noncomputable def composedFamily : ProtocolFamily m where
  Desc := S.Desc
  spec := S.spec₂
  sc n d := Schedule.compose (fun op => S.sc₂ op n d) (S.sc₁.atParam n d)
  In := S.In
  Coins n d := Schedule.ComposedCoins (fun op => S.Coins₂ op n d) (S.Coins₁ n d) (S.sc₁.atParam n d)
  Out := S.Out
  protocol n d := (S.outer n d).compose fun op => S.sub op n d

/-- The ideal intermediate oracle world for `S.outerFamily` given sub-functionalities `f₂`. -/
@[expose, reducible] def idealWorld (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op)) :
    WorldFamily S.outerFamily :=
  fun n d op => f₂ op n d

/-- Machine encodings and step-by-step outer polynomial-time witness for a `CompositionSystem`. -/
structure Encoding (S : CompositionSystem m) : Type 1 where
  /-- Encoding of public parameters. -/
  desc : S.Desc ↪ List Bool
  /-- Encoding of outer party inputs. -/
  input : PartyEncoding S.Desc m S.In
  /-- Encoding of outer party coins. -/
  coins₁ : PartyEncoding S.Desc m S.Coins₁
  /-- Encoding of outer party outputs. -/
  output : PartyEncoding S.Desc m S.Out
  /-- Encoding of intermediate oracle queries. -/
  query : (op : S.Op) → PartyEncoding S.Desc (S.arity op) (fun n d => S.Query n d op)
  /-- Encoding of intermediate oracle answers. -/
  answer : (op : S.Op) → PartyEncoding S.Desc (S.arity op) (fun n d => S.Answer n d op)
  /-- Encoding of subprotocol party coins. -/
  coins₂ : (op : S.Op) → PartyEncoding S.Desc (S.arity op) (S.Coins₂ op)
  /-- Encoding of subprotocol party received transcripts. -/
  received₂ : (op : S.Op) → PartyEncoding S.Desc (S.arity op)
    (fun n d s => (S.sc₂ op n d).Received s)
  /-- Step-by-step polynomial-time witness and message encodings for `S.outer`. -/
  stepsPPT : OuterStepsPPT desc query answer output S.sc₁
    (fun n d i => S.In n d i × S.Coins₁ n d i)
    (fun n d i => encProd ((input.rep n d i).trans (input.enc i))
      ((coins₁.rep n d i).trans (coins₁.enc i)))
    (fun n d => (S.outer n d).steps)

namespace Encoding

variable {S} (E : S.Encoding)

/-- Decomposed encoding for the subprotocol `S.subFamily op`. -/
@[expose, reducible] noncomputable def subProtocolEncoding (op : S.Op) :
    SubProtocolEncoding (S.subFamily op) where
  desc := E.desc
  input := E.query op
  output := E.answer op
  coins := E.coins₂ op
  received := E.received₂ op

/-- `ProtocolFamily.Encoding` for `S.subFamily op`. -/
@[expose, reducible] noncomputable def subEncoding (op : S.Op) : (S.subFamily op).Encoding :=
  (E.subProtocolEncoding op).toEncoding

/-- `ProtocolFamily.Encoding` for `S.outerFamily`. -/
@[expose, reducible] noncomputable def outerEncoding : S.outerFamily.Encoding where
  desc := E.desc
  input := E.input
  output := E.output
  view :=
    { Rep := fun _ => SubViewWords
      enc := fun _ => encSubViewWords
      rep := fun n d i =>
        { toFun v := ⟨E.input.enc i (E.input.rep n d i v.input),
            E.coins₁.enc i (E.coins₁.rep n d i v.coins),
            E.stepsPPT.encOuterReceived n d i v.received⟩
          inj' v₁ v₂ h := by
            rcases SubViewWords.mk.inj h with ⟨hi, hc, hr⟩
            exact PartyView.ext ((E.input.rep n d i).injective ((E.input.enc i).injective hi))
              ((E.coins₁.rep n d i).injective ((E.coins₁.enc i).injective hc))
              ((E.stepsPPT.encOuterReceived n d i).injective hr) } }

/-- `ProtocolFamily.Encoding` for `S.composedFamily`. -/
@[expose, reducible] noncomputable def composedEncoding : S.composedFamily.Encoding where
  desc := E.desc
  input := E.input
  output := E.output
  view :=
    { Rep := fun _ => SubViewWords
      enc := fun _ => encSubViewWords
      rep := fun n d i =>
        { toFun v := ⟨E.input.enc i (E.input.rep n d i v.input),
            E.coins₁.enc i (E.coins₁.rep n d i v.coins.1),
            E.stepsPPT.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d i
              (v.coins.2, v.received)⟩
          inj' v₁ v₂ h := by
            rcases SubViewWords.mk.inj h with ⟨hi, hc, hr⟩
            have hsub := (E.stepsPPT.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d
              i).injective hr
            rcases Prod.mk.inj hsub with ⟨hsc, hsr⟩
            exact PartyView.ext ((E.input.rep n d i).injective ((E.input.enc i).injective hi))
              (Prod.ext ((E.coins₁.rep n d i).injective ((E.coins₁.enc i).injective hc)) hsc)
              hsr } }

end Encoding

/-- Uniform strict-PPT efficiency of the honest components of a `CompositionSystem`:
each outer party's coin sampler, each subprotocol's full real joint execution, and each ideal
sub-functionality. -/
structure ComponentsPPT (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op)) : Prop where
  /-- Each outer party's coin sampler is uniform strict PPT. -/
  outerCoins : ∀ i : Fin m, IsPPTOn (encProd encUnary E.desc) encBits fun p =>
    (fun c => E.coins₁.enc i (E.coins₁.rep p.1 p.2 i c)) <$> (S.outer p.1 p.2).sampleCoins i
  /-- Each subprotocol's full real joint execution is uniform strict PPT. -/
  subReal : ∀ op : S.Op, IsPPTOn
    (encParamValue E.desc (fun n d => (E.query op).encAll n d)) (encProd encBits encBits) fun p =>
      (fun r => ((E.subEncoding op).view.encCoalition p.secParam p.desc Finset.univ r.1,
          (E.answer op).encAll p.secParam p.desc r.2)) <$>
        (S.sub op p.secParam p.desc).realJointProg (W₂ p.secParam p.desc) Finset.univ p.val
  /-- Each ideal sub-functionality is uniform strict PPT. -/
  idealFunc : ∀ op : S.Op, IsPPTOn
    (encParamValue E.desc (fun n d => (E.query op).encAll n d)) encBits fun p =>
      (fun ans => (E.answer op).encAll p.secParam p.desc ans) <$>
        f₂ op p.secParam p.desc p.val

/-- Collection of subprotocol simulator families for every operation and sub-coalition of `S`. -/
abbrev SubSimulators (S : CompositionSystem m) : Type :=
  (op : S.Op) → (J : Finset (Fin (S.arity op))) → SimulatorFamily (S.subFamily op) J

/-- A `SubSimulators` collection is uniform strict PPT along `S.sc₁` for outer coalition `I` when
every `(op, J)` occurring at an oracle round of `S.sc₁` has a uniform strict-PPT simulator. -/
@[expose] def SubSimulatorsIsPPT (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : S.SubSimulators) : Prop :=
  ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
    (S₂ (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj)).IsPPT
      (E.subEncoding (S.sc₁.nthOp j hj))

/-! ### Part 5: Word-level step transformers -/

noncomputable section WordMachinery

/-- Prepend one oracle round's subprotocol `(coins, received)` words (decoded from a coalition view
word `vWord`) onto each corrupted party's composed sub-view word `tailWord`. -/
private def prependSubViewWord {k m : ℕ} (parties : Fin k ↪ Fin m) (I : Finset (Fin m))
    (vWord : List Bool) (tailWord : (i : I) → List Bool) (i : I) : List Bool :=
  let cr := match slotOf parties i.val with
    | none => ([], [])
    | some ⟨s, hs⟩ =>
      let w := decodeSubViewWords (subCoalition parties I)
        ⟨s, mem_subCoalition.2 (hs.symm ▸ i.property)⟩ vWord
      (w.coins, w.received)
  encProd (encProd encBits encBits) encBits (cr, tailWord i)

private theorem prependSubViewWord_polyTime {k m : ℕ} (parties : Fin k ↪ Fin m)
    (I : Finset (Fin m)) :
    ComputableInPolyTime
      (fun p : List Bool × ((i : I) → List Bool) => prependSubViewWord parties I p.1 p.2)
      (encProd encBits (encPi encBits)) (encPi encBits) := by
  refine ComputableInPolyTime.pi fun i => ?_
  have _ := (ComputableInPolyTime.pi_apply encBits i).comp
    (ComputableInPolyTime.snd encBits (encPi (Index := I) encBits))
  dsimp only [prependSubViewWord]
  cases hslot : slotOf parties i.val with
  | none => polytime
  | some s =>
    have hdec := (decodeSubViewWords_polyTime (subCoalition parties I)
      ⟨s.val, mem_subCoalition.2 (s.property.symm ▸ i.property)⟩).comp
      (ComputableInPolyTime.fst encBits (encPi (Index := I) encBits))
    have _ := encSubViewWords_coins_polyTime hdec
    have _ := encSubViewWords_received_polyTime hdec
    polytime

private theorem prependSubViewWord_eq {k m : ℕ} {Sub : ProtocolFamily k}
    (E : SubProtocolEncoding Sub) (n : ℕ) (d : Sub.Desc) (parties : Fin k ↪ Fin m)
    (I : Finset (Fin m))
    (v : (s : subCoalition parties I) → PartyView (Sub.In n d) (Sub.Coins n d) (Sub.sc n d) s)
    (tailWord : (i : I) → List Bool) (i : I) :
    prependSubViewWord parties I (E.toEncoding.view.encCoalition n d (subCoalition parties I) v)
        tailWord i =
      encProd (encProd encBits encBits) encBits
        ((encSlotTuple parties (fun s => ((E.coins.rep n d s).trans (E.coins.enc s))) i.val
            (pushTupleRestrict parties I (fun s => (v s).coins) i),
          encEmbeddedReceived parties (Sub.sc n d)
            (fun s => ((E.received.rep n d s).trans (E.received.enc s))) i.val
            (pushScheduleReceivedRestrict parties I (Sub.sc n d) (fun s => (v s).received) i)),
         tailWord i) := by
  rw [prependSubViewWord, encSlotTuple_apply, encEmbeddedReceived_apply]
  cases hslot : slotOf parties i.val with
  | none => rfl
  | some s =>
    rcases s with ⟨s, hs⟩
    rcases i with ⟨iVal, hi⟩
    dsimp only at hs ⊢
    subst hs
    rw [decodeSubViewWords_encCoalition, pullScheduleReceived_pushScheduleReceivedRestrict]
    rfl

/-- Prepend one message round's word `msgWord` onto `r₀`'s composed sub-view word in `I`. -/
private def prependMsgSubViewWord {m : ℕ} (r₀ : Fin m) (I : Finset (Fin m))
    (msgWord : List Bool) (tailWord : (i : I) → List Bool) (i : I) : List Bool :=
  encProd encBits encBits (if i.val = r₀ then msgWord else [], tailWord i)

private theorem prependMsgSubViewWord_polyTime {m : ℕ} (r₀ : Fin m) (I : Finset (Fin m)) :
    ComputableInPolyTime
      (fun p : List Bool × ((i : I) → List Bool) => prependMsgSubViewWord r₀ I p.1 p.2)
      (encProd encBits (encPi encBits)) (encPi encBits) := by
  refine ComputableInPolyTime.pi fun i => ?_
  have _ := (ComputableInPolyTime.pi_apply encBits i).comp
    (ComputableInPolyTime.snd encBits (encPi (Index := I) encBits))
  dsimp only [prependMsgSubViewWord]
  by_cases h : i.val = r₀ <;> simp only [h, ↓reduceIte] <;> polytime

private theorem prependMsgSubViewWord_eq {m : ℕ} {spec : MultiOracleSpec} {s₀ r₀ : Fin m}
    {Msg : Type} (encMsg : Msg ↪ List Bool) (I : Finset (Fin m)) (msg : Msg)
    (tailWord : (i : I) → List Bool) (i : I) :
    prependMsgSubViewWord r₀ I (encMsg msg) tailWord i =
      encProd encBits encBits
        (encRoundMessageReceived encMsg i.val (Round.deliverMessage (spec := spec) (sender := s₀)
          (receiver := r₀) msg i.val), tailWord i) := by
  dsimp only [prependMsgSubViewWord, encRoundMessageReceived, Round.deliverMessage]
  by_cases hi : i.val = r₀ <;> simp only [hi, ↓reduceIte, ↓reduceDIte] <;> rfl

/-- Deliver a message word `msgWord` to party `r₀` in the encoded state tuple `stWords`. -/
private def deliverMsgStateWord {m : ℕ} (r₀ : Fin m) (stWords : Fin m → List Bool)
    (msgWord : List Bool) (i : Fin m) : List Bool :=
  encProd encBits encBits (stWords i, if i = r₀ then msgWord else [])

private theorem deliverMsgStateWord_eq {m : ℕ} {spec : MultiOracleSpec} {s₀ r₀ : Fin m}
    {Msg : Type} {State : Fin m → Type} (encState : (i : Fin m) → State i ↪ List Bool)
    (encMsg : Msg ↪ List Bool) (st : (i : Fin m) → State i) (msg : Msg) :
    deliverMsgStateWord r₀ (fun i => encState i (st i)) (encMsg msg) =
      fun i => encProd (encState i) (encRoundMessageReceived encMsg i)
        (st i, Round.deliverMessage (spec := spec) (sender := s₀) (receiver := r₀) msg i) :=
  funext fun i => by
    dsimp only [deliverMsgStateWord, encRoundMessageReceived, Round.deliverMessage]
    by_cases hi : i = r₀ <;> simp only [hi, ↓reduceIte, ↓reduceDIte] <;> rfl

private theorem deliverMsgStateWord_polyTime {m : ℕ} (r₀ : Fin m) :
    ComputableInPolyTime
      (fun p : (Fin m → List Bool) × List Bool => deliverMsgStateWord r₀ p.1 p.2)
      (encProd (encPi encBits) encBits) (encPi encBits) := by
  refine ComputableInPolyTime.pi fun i => ?_
  have _ := (ComputableInPolyTime.pi_apply encBits i).comp
    (ComputableInPolyTime.fst (encPi (Index := Fin m) encBits) encBits)
  dsimp only [deliverMsgStateWord]
  by_cases h : i = r₀ <;> simp only [h, ↓reduceIte] <;> polytime

/-- Deliver an encoded oracle answer tuple `ansAllWord` to `parties` in `stWords`. -/
private def deliverOracleStateWord {k m : ℕ} (parties : Fin k ↪ Fin m)
    (stWords : Fin m → List Bool) (ansAllWord : List Bool) (i : Fin m) : List Bool :=
  encProd encBits encBits (stWords i, match slotOf parties i with
    | none => []
    | some ⟨s, _⟩ => decodePiBits (Fin k) ansAllWord s)

private theorem deliverOracleStateWord_polyTime {k m : ℕ} (parties : Fin k ↪ Fin m) :
    ComputableInPolyTime
      (fun p : (Fin m → List Bool) × List Bool => deliverOracleStateWord parties p.1 p.2)
      (encProd (encPi encBits) encBits) (encPi encBits) := by
  refine ComputableInPolyTime.pi fun i => ?_
  have _ := (ComputableInPolyTime.pi_apply encBits i).comp
    (ComputableInPolyTime.fst (encPi (Index := Fin m) encBits) encBits)
  dsimp only [deliverOracleStateWord]
  cases hslot : slotOf parties i with
  | none => polytime
  | some s =>
    have _ := (ComputableInPolyTime.pi_apply encBits s.val).comp
      ((decodePiBits_polyTime (Fin k)).comp
        (ComputableInPolyTime.snd (encPi (Index := Fin m) encBits) encBits))
    polytime

private theorem deliverOracleStateWord_eq {k m : ℕ} {Desc : Type}
    {Ans : ℕ → Desc → Fin k → Type} (aEnc : PartyEncoding Desc k Ans) (n : ℕ) (d : Desc)
    (parties : Fin k ↪ Fin m) (stWords : Fin m → List Bool) (ans : (s : Fin k) → Ans n d s)
    (i : Fin m) :
    deliverOracleStateWord parties stWords (aEnc.encAll n d ans) i =
      encProd encBits encBits (stWords i,
        encSlotTuple parties (fun s => ((aEnc.rep n d s).trans (aEnc.enc s))) i
          (Round.deliverOracle (spec := indexedOracleSpec Unit (fun _ => k)
            (fun _ _ _ _ => Unit) (fun n d _ => Ans n d) n d) (op := ()) parties ans i)) := by
  rw [deliverOracleStateWord, encSlotTuple_apply]
  have ha : aEnc.encAll n d ans = encPi encBits fun t => aEnc.enc t (aEnc.rep n d t (ans t)) := by
    simp only [PartyEncoding.encAll, Function.Embedding.coeFn_mk, encDPi_apply]
  rw [ha, decodePiBits_encPi]
  cases hslot : slotOf parties i with
  | none => rfl
  | some s => rcases s with ⟨s, hs⟩; rfl

/-- Extract the word-level simulator program for `(op, J)` from an optional subprotocol simulator
collection `S₂`; returns `fun _ => pure []` when `S₂ op J = none` or when the supplied simulator is
not uniform strict PPT for `E.subEncoding op`. -/
private def subSimWord (E : S.Encoding)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (op : S.Op) (J : Finset (Fin (S.arity op))) : List Bool → ProbComp (List Bool) :=
  match S₂ op J with
  | none => fun _ => pure []
  | some sim =>
    open Classical in
    if h : sim.IsPPT (E.subEncoding op) then
      pptWordExt (hf := (show IsPPTOn (encSimInput (E.subEncoding op)) encBits fun y =>
        (E.subEncoding op).view.encCoalition y.secParam y.desc J <$>
          sim y.secParam y.desc y.inputs y.outputs from
          (isPPTOn_iff_encoded.mp h).congr fun y => by
            simp only [ProbComp.eval_map, PMF.map_comp]; rfl))
    else fun _ => pure []

private theorem isPPTOn_subSimWord (E : S.Encoding)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (op : S.Op) (J : Finset (Fin (S.arity op))) :
    IsPPTOn encBits encBits (S.subSimWord E S₂ op J) := by
  classical
  dsimp only [subSimWord]
  cases hopt : S₂ op J with
  | none => exact (ComputableInPolyTime.const []).isPPTOn
  | some sim =>
    dsimp only
    split_ifs with h
    · exact isPPTOn_pptWordExt _
    · exact (ComputableInPolyTime.const []).isPPTOn

private theorem option_get_eq {α : Type*} {o : Option α} {a : α} (h : o = some a)
    (hs : o.isSome) : o.get hs = a := by
  subst h; rfl

private theorem eval_subSimWord_of_isPPT (E : S.Encoding)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (op : S.Op) (J : Finset (Fin (S.arity op))) (hsome : (S₂ op J).isSome)
    (h : ((S₂ op J).get hsome).IsPPT (E.subEncoding op))
    (n : ℕ) (d : S.Desc) (qJ : (s : J) → S.Query n d op s) (aJ : (s : J) → S.Answer n d op s) :
    ProbComp.eval (S.subSimWord E S₂ op J
        (encProd encUnary (encProd E.desc (encProd encBits encBits))
          (n, d, encPi encBits fun s => (E.query op).enc s.val ((E.query op).rep n d s.val (qJ s)),
            encPi encBits fun s => (E.answer op).enc s.val ((E.answer op).rep n d s.val (aJ s))))) =
      (ProbComp.eval ((S₂ op J).get hsome n d qJ aJ)).map
        ((E.subEncoding op).view.encCoalition n d J) := by
  classical
  obtain ⟨sim, hopt⟩ := Option.isSome_iff_exists.mp hsome
  rw [option_get_eq hopt] at h ⊢
  dsimp only [subSimWord]
  rw [hopt]
  dsimp only
  rw [dite_eq_left h]
  have harg : encSimInput (E.subEncoding op) ⟨n, d, qJ, aJ⟩ =
      encProd encUnary (encProd E.desc (encProd encBits encBits))
        (n, d, encPi encBits fun s => (E.query op).enc s.val ((E.query op).rep n d s.val (qJ s)),
          encPi encBits fun s => (E.answer op).enc s.val ((E.answer op).rep n d s.val (aJ s))) := by
    simp only [encSimInput_apply, encSimInputFields, PartyEncoding.encCoalition,
      Function.Embedding.coeFn_mk, encDPi_apply]
  rw [← harg, eval_pptWordExt]
  exact ProbComp.eval_map _ _

/-- Every `(op, J)` occurring along `sc` for outer coalition `I` is supplied by `S₂` with a uniform
strict-PPT simulator for `E.subEncoding op`. -/
private def PartialSubSimIsPPT (E : S.Encoding) (I : Finset (Fin m))
    (sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J)) : Prop :=
  ∀ (j : ℕ) (hj : j < sc.oracleRounds),
    ∃ sim, S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj) = some sim ∧
      sim.IsPPT (E.subEncoding (sc.nthOp j hj))

private theorem PartialSubSimIsPPT.isSome {S : CompositionSystem m} {E : S.Encoding}
    {I : Finset (Fin m)} {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J)}
    (h : S.PartialSubSimIsPPT E I sc S₂) (j : ℕ) (hj : j < sc.oracleRounds) :
    (S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).isSome := by
  rcases h j hj with ⟨_, hsim, _⟩
  simp only [hsim, Option.isSome_some]

private theorem PartialSubSimIsPPT.get_isPPT {S : CompositionSystem m} {E : S.Encoding}
    {I : Finset (Fin m)} {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J)}
    (h : S.PartialSubSimIsPPT E I sc S₂) (j : ℕ) (hj : j < sc.oracleRounds) :
    ((S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).get (h.isSome j hj)).IsPPT
      (E.subEncoding (sc.nthOp j hj)) := by
  rcases h j hj with ⟨_, hsim, hSim⟩
  simpa only [hsim, Option.get_some] using hSim

private theorem partialSubSimIsPPT_some (E : S.Encoding) (I : Finset (Fin m))
    {S₂ : S.SubSimulators} (hS₂ : S.SubSimulatorsIsPPT E I S₂) :
    S.PartialSubSimIsPPT E I S.sc₁ (fun op J => some (S₂ op J)) :=
  fun j hj => ⟨S₂ _ _, rfl, hS₂ j hj⟩

/-- Expand a simulated outer execution along `steps : Steps State (S.Out n d) (sc.atParam n d)`
invoking optional subprotocol simulators `S₂` only on `(op, J)` pairs occurring in `sc`. -/
private def expandSimStepsOpt (I : Finset (Fin m))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (n : ℕ) (d : S.Desc) :
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer} →
    {State : Fin m → Type} →
    (∀ (j : ℕ) (hj : j < sc.oracleRounds),
      (S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).isSome) →
    Steps State (S.Out n d) (sc.atParam n d) →
    ((i : I) → State i.val) → ((i : I) → (sc.atParam n d).Received i.val) →
    ProbComp ((i : I) → Schedule.SubCoins (fun op => S.Coins₂ op n d) (sc.atParam n d) i.val ×
      Schedule.Received (Schedule.compose (fun op => S.sc₂ op n d) (sc.atParam n d)) i.val)
  | .nil, _, _, .done _, _, _ => pure (fun _ => ((), ()))
  | .message _ _ _ rest, _, hSome, .message _ next, stI, recvI => do
    let tail ← expandSimStepsOpt I S₂ n d (sc := rest) hSome next
      (fun i => (stI i, (recvI i).1)) (fun i => (recvI i).2)
    return fun i => ((tail i).1, ((recvI i).1, (tail i).2))
  | .oracle op parties rest, _, hSome, .oracle query next, stI, recvI => do
    let J := subCoalition parties I
    let qJ : (s : J) → S.Query n d op s.val :=
      fun s => query s.val (stI ⟨parties s.val, mem_subCoalition.1 s.property⟩)
    let aJ : (s : J) → S.Answer n d op s.val :=
      fun s => (recvI ⟨parties s.val, mem_subCoalition.1 s.property⟩).1 s.val rfl
    let v_sub ← (S₂ op J).get (hSome 0 (Nat.zero_lt_succ _)) n d qJ aJ
    let tail ← expandSimStepsOpt I S₂ n d (sc := rest)
      (fun j hj => hSome (j + 1) (Nat.succ_lt_succ hj)) next
      (fun i => (stI i, (recvI i).1)) (fun i => (recvI i).2)
    return fun i =>
      ((pushTupleRestrict parties I (fun s => (v_sub s).coins) i, (tail i).1),
        Schedule.Received.append
          (pushScheduleReceivedRestrict parties I (S.sc₂ op n d) (fun s => (v_sub s).received) i)
          (tail i).2)

private theorem expandSimStepsOpt_some {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : Fin m → Type} (I : Finset (Fin m)) (S₂ : S.SubSimulators)
    (n : ℕ) (d : S.Desc) (steps : Steps State (S.Out n d) (sc.atParam n d))
    (stI : (i : I) → State i.val) (recvI : (i : I) → (sc.atParam n d).Received i.val) :
    S.expandSimStepsOpt I (fun op J => some (S₂ op J)) n d (fun _ _ => rfl) steps stI recvI =
      expandSimSteps (fun op J => S₂ op J n d) I steps stI recvI := by
  induction sc generalizing State with
  | nil => cases steps; rfl
  | message _ _ _ _ ih =>
    cases steps with
    | message _ next => simp only [expandSimStepsOpt, expandSimSteps, ih]
  | oracle _ _ _ ih =>
    cases steps with
    | oracle _ next => simp only [expandSimStepsOpt, expandSimSteps, Option.get_some, ih]

private theorem evalWith_bind_expandSimStepsOpt_eq_kernelRun
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer} {State : Fin m → Type}
    {n : ℕ} {d : S.Desc}
    (W₁ : MultiOracleWorld (indexedOracleSpec S.Op S.arity S.Query S.Answer n d))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m))
    (hSome : ∀ (j : ℕ) (hj : j < sc.oracleRounds),
      (S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).isSome)
    (μ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      ((s : Fin (S.arity op)) → S.Query n d op s) →
      PMF (((s : J) → PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s) ×
        ((s : Fin (S.arity op)) → S.Answer n d op s)))
    (hμ : ∀ (j : ℕ) (hj : j < sc.oracleRounds)
        (q : (s : Fin (S.arity (sc.nthOp j hj))) → S.Query n d (sc.nthOp j hj) s),
      μ (sc.nthOp j hj) (sc.nthSubCoalition I j hj) q =
        ProbComp.eval (idealJoint (W₁ (sc.nthOp j hj)) (sc.nthSubCoalition I j hj)
          ((S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).get (hSome j hj) n d) q))
    (steps : Steps State (S.Out n d) (sc.atParam n d)) (st : (i : Fin m) → State i) :
    ((steps.evalWith W₁ st).bind fun recv₁ =>
      (ProbComp.eval (S.expandSimStepsOpt I S₂ n d hSome steps (I.restrict st)
        (I.restrict recv₁))).map fun sub => (sub, fun i => steps.outputAt i (st i) (recv₁ i))) =
    kernelRun μ I steps st := by
  induction sc generalizing State with
  | nil =>
    cases steps with
    | done =>
      simp only [expandSimStepsOpt, Steps.evalWith_done, Steps.outputAt, kernelRun, pmf_norm]
  | message _ _ _ _ ih =>
    cases steps with
    | message _ next =>
      rw [kernelRun, ← ih hSome hμ]
      simp only [expandSimStepsOpt, Steps.evalWith_message, Steps.outputAt, Finset.restrict_def,
        pmf_norm]
      rfl
  | oracle op parties _ ih =>
    cases steps with
    | oracle query next =>
      rw [kernelRun, hμ 0 (Nat.zero_lt_succ _)]
      simp only [← ih (fun j hj => hSome (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj => hμ (j + 1) (Nat.succ_lt_succ hj)),
        expandSimStepsOpt, Steps.evalWith_oracle, idealJoint, Finset.restrict_def,
        Steps.outputAt, pmf_norm]
      refine congrArg (ProbComp.eval (W₁ op fun s => query s (st (parties s)))).bind
        (funext fun ans => ?_)
      rw [PMF.bind_comm]
      exact congrArg (ProbComp.eval _).bind (funext fun _ => rfl)

/-- Word-level ideal sub-functionality program for `op`. -/
private def idealFuncWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op) : List Bool → ProbComp (List Bool) :=
  pptWordExt (hComp.idealFunc op)

private theorem isPPTOn_idealFuncWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op) :
    IsPPTOn encBits encBits (S.idealFuncWord E W₂ f₂ hComp op) :=
  isPPTOn_pptWordExt (hComp.idealFunc op)

private theorem encParamValue_query_eq (E : S.Encoding) (op : S.Op) (n : ℕ) (d : S.Desc)
    (q : (s : Fin (S.arity op)) → S.Query n d op s) :
    encParamValue E.desc (fun n d => (E.query op).encAll n d) ⟨n, d, q⟩ =
      encProd encUnary (encProd E.desc encBits)
        (n, d, encPi encBits fun s => (E.query op).enc s ((E.query op).rep n d s (q s))) := by
  simp only [encParamValue_apply, PartyEncoding.encAll, Function.Embedding.coeFn_mk, encDPi_apply]

private theorem eval_idealFuncWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op)
    (n : ℕ) (d : S.Desc) (q : (s : Fin (S.arity op)) → S.Query n d op s) :
    ProbComp.eval (S.idealFuncWord E W₂ f₂ hComp op
        (encProd encUnary (encProd E.desc encBits)
          (n, d, encPi encBits fun s => (E.query op).enc s ((E.query op).rep n d s (q s))))) =
      (ProbComp.eval (f₂ op n d q)).map ((E.answer op).encAll n d) := by
  rw [idealFuncWord, ← S.encParamValue_query_eq E op n d q, eval_pptWordExt]
  exact ProbComp.eval_map _ _

/-- Word-level real joint subprotocol program for `op`, returning `(vUnivWord, ansAllWord)` encoded
as a pair word. -/
private def subRealWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op) : List Bool → ProbComp (List Bool × List Bool) :=
  fun w => (Decoder.pair Decoder.bits Decoder.bits).decode <$>
    pptWordExt (isPPTOn_iff_encoded.mp (hComp.subReal op)) w

private theorem isPPTOn_subRealWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op) :
    IsPPTOn encBits (encProd encBits encBits) (S.subRealWord E W₂ f₂ hComp op) :=
  (isPPTOn_pptWordExt _).map (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime

private theorem eval_subRealWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op)
    (n : ℕ) (d : S.Desc) (q : (s : Fin (S.arity op)) → S.Query n d op s) :
    ProbComp.eval (S.subRealWord E W₂ f₂ hComp op
        (encProd encUnary (encProd E.desc encBits)
          (n, d, encPi encBits fun s => (E.query op).enc s ((E.query op).rep n d s (q s))))) =
      (ProbComp.eval ((S.sub op n d).realJointProg (W₂ n d) Finset.univ q)).map
        (fun r => ((E.subEncoding op).view.encCoalition n d Finset.univ r.1,
          (E.answer op).encAll n d r.2)) := by
  rw [subRealWord, ProbComp.eval_map, ← S.encParamValue_query_eq E op n d q, eval_pptWordExt]
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def,
    (Decoder.pair Decoder.bits Decoder.bits).decode_enc]

/-! #### Word-level simulator expansion (`expandSimWord`) -/

private structure ExpandSimInput (Desc : Type) {m : ℕ} (I : Finset (Fin m)) where
  secParam : ℕ
  desc : Desc
  stI : (i : I) → List Bool
  recvI : (i : I) → List Bool

private enc_structure encExpandSimInput (Desc : Type) (encDesc : Desc ↪ List Bool)
    (I : Finset (Fin m)) : ExpandSimInput Desc I where
  secParam : encUnary, desc : encDesc,
  stI : (encPi (Index := I) encBits), recvI : (encPi (Index := I) encBits)

/-- Word-level simulator expansion along `OuterStepsPPT`, corresponding to `expandSimSteps`. -/
private def expandSimWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (simW : (op : Op) → (J : Finset (Fin (arity op))) → List Bool → ProbComp (List Bool)) :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    ExpandSimInput Desc I → ProbComp ((i : I) → List Bool)
  | .nil, _, _, _, .done _ _, _ => pure (fun _ => encProd encUnit encUnit ((), ()))
  | .message _ _ _ _, _, _, _, .message _ _ _ next, inp => do
    let dec := (Decoder.pair Decoder.bits Decoder.bits).decode
    let nextStI := fun i : I => encProd encBits encBits (inp.stI i, (dec (inp.recvI i)).1)
    let restRecv := fun i : I => (dec (inp.recvI i)).2
    let tail ← expandSimWord I simW next ⟨inp.secParam, inp.desc, nextStI, restRecv⟩
    return fun i : I => encProd encBits encBits ((dec (inp.recvI i)).1, tail i)
  | .oracle op parties _, _, _, _, .oracle _ hquery next, inp => do
    let dec := (Decoder.pair Decoder.bits Decoder.bits).decode
    let J := subCoalition parties I
    let qJ : J → List Bool := fun s =>
      detWordExt (hquery s.val) (encProd encUnary (encProd encDesc encBits)
        (inp.secParam, inp.desc, inp.stI ⟨parties s.val, mem_subCoalition.1 s.property⟩))
    let aJ : J → List Bool := fun s =>
      (dec (inp.recvI ⟨parties s.val, mem_subCoalition.1 s.property⟩)).1
    let vWord ← simW op J (encProd encUnary (encProd encDesc (encProd encBits encBits))
      (inp.secParam, inp.desc, encPi encBits qJ, encPi encBits aJ))
    let nextStI := fun i : I => encProd encBits encBits (inp.stI i, (dec (inp.recvI i)).1)
    let restRecv := fun i : I => (dec (inp.recvI i)).2
    let tail ← expandSimWord I simW next ⟨inp.secParam, inp.desc, nextStI, restRecv⟩
    return prependSubViewWord parties I vWord tail

private theorem expandSimNext_polyTime {Desc : Type} (encDesc : Desc ↪ List Bool)
    (I : Finset (Fin m)) :
    ComputableInPolyTime
      (fun inp : ExpandSimInput Desc I =>
        ExpandSimInput.mk inp.secParam inp.desc
          (fun i : I => encProd encBits encBits
            (inp.stI i, ((Decoder.pair Decoder.bits Decoder.bits).decode (inp.recvI i)).1))
          (fun i : I => ((Decoder.pair Decoder.bits Decoder.bits).decode (inp.recvI i)).2))
      (encExpandSimInput Desc encDesc I) (encExpandSimInput Desc encDesc I) := by
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have _ : ComputableInPolyTime
      (fun inp : ExpandSimInput Desc I => fun i : I => encProd encBits encBits
        (inp.stI i, ((Decoder.pair Decoder.bits Decoder.bits).decode (inp.recvI i)).1))
      (encExpandSimInput Desc encDesc I) (encPi encBits) :=
    ComputableInPolyTime.pi fun i => by
      have _ := (ComputableInPolyTime.pi_apply encBits i).comp
        (encExpandSimInput_stI_polyTime Desc encDesc I ComputableInPolyTime.id')
      have _ := (ComputableInPolyTime.pi_apply encBits i).comp
        (encExpandSimInput_recvI_polyTime Desc encDesc I ComputableInPolyTime.id')
      polytime
  have _ : ComputableInPolyTime
      (fun inp : ExpandSimInput Desc I => fun i : I =>
        ((Decoder.pair Decoder.bits Decoder.bits).decode (inp.recvI i)).2)
      (encExpandSimInput Desc encDesc I) (encPi encBits) :=
    ComputableInPolyTime.pi fun i => by
      have _ := (ComputableInPolyTime.pi_apply encBits i).comp
        (encExpandSimInput_recvI_polyTime Desc encDesc I ComputableInPolyTime.id')
      polytime
  polytime

private theorem isPPTOn_expandSimWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (simW : (op : Op) → (J : Finset (Fin (arity op))) → List Bool → ProbComp (List Bool))
    (hsimW : ∀ op J, IsPPTOn encBits encBits (simW op J))
    {sc : ScheduleFamily m Desc Op arity Query Answer}
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps) :
    IsPPTOn (encExpandSimInput Desc encDesc I) (encPi encBits) (expandSimWord I simW w) := by
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have _ := expandSimNext_polyTime encDesc I
  induction w with
  | done _ _ =>
    change IsPPTOn (encExpandSimInput Desc encDesc I) (encPi encBits) fun _ =>
      pure (fun _ => encProd encUnit encUnit ((), ()))
    realize_ppt
  | @message _ _ _ _ _ _ _ _ _ _ next ih =>
    have _ : ComputableInPolyTime
        (fun q : ExpandSimInput Desc I × ((i : I) → List Bool) => fun i : I =>
          encProd encBits encBits
            (((Decoder.pair Decoder.bits Decoder.bits).decode (q.1.recvI i)).1, q.2 i))
        (encProd (encExpandSimInput Desc encDesc I) (encPi (Index := I) encBits))
        (encPi (Index := I) encBits) :=
      ComputableInPolyTime.pi fun i => by
        have _ := (ComputableInPolyTime.pi_apply encBits i).comp
          (encExpandSimInput_recvI_polyTime Desc encDesc I
            (ComputableInPolyTime.fst (encExpandSimInput Desc encDesc I)
              (encPi (Index := I) encBits)))
        have _ := (ComputableInPolyTime.pi_apply encBits i).comp
          (ComputableInPolyTime.snd (encExpandSimInput Desc encDesc I)
            (encPi (Index := I) encBits))
        polytime
    change IsPPTOn (encExpandSimInput Desc encDesc I) (encPi (Index := I) encBits) fun inp => do
      let tail ← expandSimWord I simW next _
      return fun i : I => encProd encBits encBits
        (((Decoder.pair Decoder.bits Decoder.bits).decode (inp.recvI i)).1, tail i)
    realize_ppt
  | @oracle op parties _ _ _ _ _ hquery next ih =>
    have _ : ComputableInPolyTime
        (fun inp : ExpandSimInput Desc I => fun s : subCoalition parties I =>
          detWordExt (hquery s.val) (encProd encUnary (encProd encDesc encBits)
            (inp.secParam, inp.desc, inp.stI ⟨parties s.val, mem_subCoalition.1 s.property⟩)))
        (encExpandSimInput Desc encDesc I) (encPi encBits) :=
      ComputableInPolyTime.pi fun s => by
        have _ := detWordExt_polyTime (hquery s.val)
        have _ := (ComputableInPolyTime.pi_apply encBits
          ⟨parties s.val, mem_subCoalition.1 s.property⟩).comp
          (encExpandSimInput_stI_polyTime Desc encDesc I ComputableInPolyTime.id')
        polytime
    have _ : ComputableInPolyTime
        (fun inp : ExpandSimInput Desc I => fun s : subCoalition parties I =>
          ((Decoder.pair Decoder.bits Decoder.bits).decode
            (inp.recvI ⟨parties s.val, mem_subCoalition.1 s.property⟩)).1)
        (encExpandSimInput Desc encDesc I) (encPi encBits) :=
      ComputableInPolyTime.pi fun s => by
        have _ := (ComputableInPolyTime.pi_apply encBits
          ⟨parties s.val, mem_subCoalition.1 s.property⟩).comp
          (encExpandSimInput_recvI_polyTime Desc encDesc I ComputableInPolyTime.id')
        polytime
    have _ := hsimW op (subCoalition parties I)
    have _ := prependSubViewWord_polyTime parties I
    change IsPPTOn (encExpandSimInput Desc encDesc I) (encPi encBits) fun inp => do
      let vWord ← simW op (subCoalition parties I) _
      let tail ← expandSimWord I simW next _
      return prependSubViewWord parties I vWord tail
    realize_ppt

private theorem prependSubViewWord_oracle_eq (E : S.Encoding) (op : S.Op)
    (parties : Fin (S.arity op) ↪ Fin m) (I : Finset (Fin m))
    {rest : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : ℕ → S.Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {query : (n : ℕ) → (d : S.Desc) → (s : Fin (S.arity op)) →
      State n d (parties s) → S.Query n d op s}
    {hquery : ∀ s, ComputableInPolyTime
      (fun p : ParamValue S.Desc (fun n d => State n d (parties s)) =>
        (E.query op).enc s ((E.query op).rep p.secParam p.desc s (query p.secParam p.desc s p.val)))
      (encParamValue E.desc (fun n d => encState n d (parties s))) encBits}
    {nextSteps : (n : ℕ) → (d : S.Desc) → Steps (fun i => State n d i ×
      (Round.oracle (spec := indexedOracleSpec S.Op S.arity S.Query S.Answer n d)
        op parties).Received i)
      (S.Out n d) (rest.atParam n d)}
    (next : OuterStepsPPT E.desc E.query E.answer E.output rest _ _ nextSteps)
    (n : ℕ) (d : S.Desc)
    (v_sub : (s : subCoalition parties I) →
      PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s.val)
    (tail : (i : I) → Schedule.SubCoins (fun op => S.Coins₂ op n d) (rest.atParam n d) i.val ×
      (Schedule.compose (fun op => S.sc₂ op n d) (rest.atParam n d)).Received i.val) :
    prependSubViewWord parties I ((E.subEncoding op).view.encCoalition n d (subCoalition parties I)
        v_sub)
      (fun j => next.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d j.val (tail j)) =
      fun i => (OuterStepsPPT.oracle query hquery next).encComposedSubView S.sc₂ S.Coins₂
        E.coins₂ E.received₂ n d i.val
        ((pushTupleRestrict parties I (fun s => (v_sub s).coins) i, (tail i).1),
         (pushScheduleReceivedRestrict parties I (S.sc₂ op n d)
           (fun s => (v_sub s).received) i).append (tail i).2) :=
  funext fun i => (prependSubViewWord_eq (E.subProtocolEncoding op) n d parties I v_sub _ i).trans
    (OuterStepsPPT.encComposedSubView_oracle ..).symm

private theorem deliverOracleStateWord_eq' (E : S.Encoding) (op : S.Op)
    (parties : Fin (S.arity op) ↪ Fin m) {State : Fin m → Type}
    (encState : (i : Fin m) → State i ↪ List Bool) (n : ℕ) (d : S.Desc)
    (st : (i : Fin m) → State i) (ans : (s : Fin (S.arity op)) → S.Answer n d op s) :
    deliverOracleStateWord parties (fun i => encState i (st i)) ((E.answer op).encAll n d ans) =
      fun i => encProd (encState i)
        (encSlotTuple parties (fun s => ((E.answer op).rep n d s).trans ((E.answer op).enc s)) i)
        (st i, Round.deliverOracle
          (spec := indexedOracleSpec S.Op S.arity S.Query S.Answer n d) (op := op)
          parties ans i) :=
  funext fun i => deliverOracleStateWord_eq (E.answer op) n d parties _ ans i

private theorem eval_expandSimWord_eq (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : ℕ → S.Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : S.Desc) → Steps (State n d) (S.Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT E.desc E.query E.answer E.output sc State encState steps)
    (hSub : S.PartialSubSimIsPPT E I sc S₂)
    (n : ℕ) (d : S.Desc) (stI : (i : I) → State n d i.val)
    (recvI : (i : I) → (sc.atParam n d).Received i.val) :
    ProbComp.eval (expandSimWord I (S.subSimWord E S₂) w
        ⟨n, d, fun i => encState n d i.val (stI i),
          fun i => w.encOuterReceived n d i.val (recvI i)⟩) =
      (ProbComp.eval (S.expandSimStepsOpt I S₂ n d hSub.isSome (steps n d) stI recvI)).map
        (fun res i =>
          w.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d i.val (res i)) := by
  induction w with
  | done _ _ =>
    simp only [expandSimWord, expandSimStepsOpt, OuterStepsPPT.encComposedSubView, pmf_norm]
  | @message s₀ r₀ Msg rest State encState encMsg send _ _ next ih =>
    have hdec (i : I) := decode_encProd_bits (encRoundMessageReceived (encMsg n d) i.val)
      (next.encOuterReceived n d i.val) (recvI i)
    have hst : (fun i : I => encProd encBits encBits
        (encState n d i.val (stI i), encRoundMessageReceived (encMsg n d) i.val (recvI i).1)) =
        fun i : I => encProd (encState n d i.val) (encRoundMessageReceived (encMsg n d) i.val)
          (stI i, (recvI i).1) := rfl
    simp only [expandSimWord, expandSimStepsOpt, OuterStepsPPT.encOuterReceived, hdec, hst,
      pmf_norm]
    rw [ih hSub (fun i => (stI i, (recvI i).1)) (fun i => (recvI i).2)]
    simp only [pmf_norm]; rfl
  | @oracle op parties rest State encState query _ hquery next ih =>
    have hdec (i : I) := decode_encProd_bits
      (encSlotTuple parties (fun s => ((E.answer op).rep n d s).trans ((E.answer op).enc s)) i.val)
      (next.encOuterReceived n d i.val) (recvI i)
    have hqJ (s : subCoalition parties I) :
        detWordExt (hquery s.val) (encProd encUnary (encProd E.desc encBits)
          (n, d, encState n d (parties s.val)
            (stI ⟨parties s.val, mem_subCoalition.1 s.property⟩))) =
        (E.query op).enc s.val ((E.query op).rep n d s.val
          (query n d s.val (stI ⟨parties s.val, mem_subCoalition.1 s.property⟩))) :=
      detWordExt_apply (hquery s.val) ⟨n, d, _⟩
    have haJ (s : subCoalition parties I) :
        ((Decoder.pair Decoder.bits Decoder.bits).decode
          (encProd (encSlotTuple parties
            (fun t => ((E.answer op).rep n d t).trans ((E.answer op).enc t)) (parties s.val))
            (next.encOuterReceived n d (parties s.val))
            (recvI ⟨parties s.val, mem_subCoalition.1 s.property⟩))).1 =
        (E.answer op).enc s.val ((E.answer op).rep n d s.val
          ((recvI ⟨parties s.val, mem_subCoalition.1 s.property⟩).1 s.val rfl)) := by
      rw [hdec ⟨parties s.val, mem_subCoalition.1 s.property⟩, encSlotTuple_apply,
        slotOf_eq_some parties rfl]
      rfl
    have hst : (fun i : I => encProd encBits encBits (encState n d i.val (stI i),
        encSlotTuple parties (fun s => ((E.answer op).rep n d s).trans ((E.answer op).enc s))
          i.val (recvI i).1)) =
        fun i : I => encProd (encState n d i.val)
          (encSlotTuple parties (fun s => ((E.answer op).rep n d s).trans ((E.answer op).enc s))
            i.val) (stI i, (recvI i).1) := rfl
    simp only [expandSimWord, expandSimStepsOpt, OuterStepsPPT.encOuterReceived, hdec, hqJ, haJ,
      hst, S.eval_subSimWord_of_isPPT E S₂ op (subCoalition parties I)
        (hSub.isSome 0 (Nat.zero_lt_succ _)) (hSub.get_isPPT 0 (Nat.zero_lt_succ _)), pmf_norm]
    refine congrArg (PMF.bind _) (funext fun v_sub => ?_)
    rw [ih (fun j hj => hSub (j + 1) (Nat.succ_lt_succ hj))
      (fun i => (stI i, (recvI i).1)) (fun i => (recvI i).2)]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun tail =>
      congrArg PMF.pure (S.prependSubViewWord_oracle_eq E op parties I next n d v_sub tail))

/-! #### Word-level ideal kernel suffix (`kernelSuffixWord`) -/

private structure KernelSuffixInput (Desc : Type) (m : ℕ) where
  secParam : ℕ
  desc : Desc
  st : Fin m → List Bool

private structure KernelSuffixResult {m : ℕ} (I : Finset (Fin m)) where
  subViews : (i : I) → List Bool
  outputs : Fin m → List Bool

private enc_structure encKernelSuffixInput (Desc : Type) (encDesc : Desc ↪ List Bool) :
    KernelSuffixInput Desc m where
  secParam : encUnary, desc : encDesc, st : (encPi (Index := Fin m) encBits)

private enc_structure encKernelSuffixResult (I : Finset (Fin m)) : KernelSuffixResult I where
  subViews : (encPi (Index := I) encBits), outputs : (encPi (Index := Fin m) encBits)

/-- Word-level ideal execution along `OuterStepsPPT`, corresponding to `kernelProg` on ideal
functionalities `f₂` and simulators `S₂`. -/
private def kernelSuffixWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (funcW : (op : Op) → List Bool → ProbComp (List Bool))
    (simW : (op : Op) → (J : Finset (Fin (arity op))) → List Bool → ProbComp (List Bool)) :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    KernelSuffixInput Desc m → ProbComp (KernelSuffixResult I)
  | .nil, _, _, _, .done _ houtput, inp =>
    pure ⟨fun _ => encProd encUnit encUnit ((), ()),
      fun i => detWordExt (houtput i)
        (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st i))⟩
  | .message s₀ r₀ _ _, _, _, _, .message _ _ hsend next, inp => do
    let msgWord := detWordExt hsend
      (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st s₀))
    let res ← kernelSuffixWord I funcW simW next
      ⟨inp.secParam, inp.desc, deliverMsgStateWord r₀ inp.st msgWord⟩
    return ⟨prependMsgSubViewWord r₀ I msgWord res.subViews, res.outputs⟩
  | .oracle op parties _, _, _, _, .oracle _ hquery next, inp => do
    let qWords : Fin (arity op) → List Bool := fun s =>
      detWordExt (hquery s)
        (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st (parties s)))
    let ansAll ← funcW op
      (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, encPi encBits qWords))
    let J := subCoalition parties I
    let vWord ← simW op J (encProd encUnary (encProd encDesc (encProd encBits encBits))
      (inp.secParam, inp.desc, encPi encBits (fun s : J => qWords s.val),
        encPi encBits (fun s : J => decodePiBits (Fin (arity op)) ansAll s.val)))
    let res ← kernelSuffixWord I funcW simW next
      ⟨inp.secParam, inp.desc, deliverOracleStateWord parties inp.st ansAll⟩
    return ⟨prependSubViewWord parties I vWord res.subViews, res.outputs⟩

private theorem kernelQueryWords_polyTime {Desc : Type} {encDesc : Desc ↪ List Bool}
    {m : ℕ} {Index : Type} [Fintype Index] (parties : Index → Fin m)
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {f : (s : Index) → ParamValue Desc (fun n d => State n d (parties s)) → List Bool}
    (hf : ∀ s, ComputableInPolyTime (f s)
      (encParamValue encDesc fun n d => encState n d (parties s)) encBits) :
    ComputableInPolyTime (fun inp : KernelSuffixInput Desc m => fun s : Index =>
        detWordExt (hf s) (encProd encUnary (encProd encDesc encBits)
          (inp.secParam, inp.desc, inp.st (parties s))))
      (encKernelSuffixInput Desc encDesc) (encPi encBits) :=
  ComputableInPolyTime.pi fun s => by
    have _ := detWordExt_polyTime (hf s)
    have _ := (ComputableInPolyTime.pi_apply encBits (parties s)).comp
      (encKernelSuffixInput_st_polyTime Desc encDesc ComputableInPolyTime.id')
    polytime

private theorem isPPTOn_kernelSuffixWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (funcW : (op : Op) → List Bool → ProbComp (List Bool))
    (simW : (op : Op) → (J : Finset (Fin (arity op))) → List Bool → ProbComp (List Bool))
    (hfuncW : ∀ op, IsPPTOn encBits encBits (funcW op))
    (hsimW : ∀ op J, IsPPTOn encBits encBits (simW op J))
    {sc : ScheduleFamily m Desc Op arity Query Answer}
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps) :
    IsPPTOn (encKernelSuffixInput Desc encDesc) (encKernelSuffixResult I)
      (kernelSuffixWord I funcW simW w) := by
  induction w with
  | done _ houtput =>
    have _ := kernelQueryWords_polyTime (fun i : Fin m => i) houtput
    change IsPPTOn (encKernelSuffixInput Desc encDesc) (encKernelSuffixResult I) fun _ =>
      pure ⟨_, _⟩
    realize_ppt
  | @message s₀ r₀ _ _ _ _ _ _ _ hsend next ih =>
    have _ := detWordExt_polyTime hsend
    have _ := (ComputableInPolyTime.pi_apply encBits s₀).comp
      (encKernelSuffixInput_st_polyTime Desc encDesc .id')
    have _ := deliverMsgStateWord_polyTime r₀
    have _ := prependMsgSubViewWord_polyTime r₀ I
    change IsPPTOn (encKernelSuffixInput Desc encDesc) (encKernelSuffixResult I) fun _ => do
      let res ← kernelSuffixWord I funcW simW next _
      return ⟨prependMsgSubViewWord r₀ I _ res.subViews, res.outputs⟩
    realize_ppt
  | @oracle op parties _ _ _ _ _ hquery next ih =>
    have _ := kernelQueryWords_polyTime parties hquery
    have _ : ComputableInPolyTime
        (fun q : KernelSuffixInput Desc m × List Bool => fun s : subCoalition parties I =>
          detWordExt (hquery s.val) (encProd encUnary (encProd encDesc encBits)
            (q.1.secParam, q.1.desc, q.1.st (parties s.val))))
        (encProd (encKernelSuffixInput Desc encDesc) encBits) (encPi encBits) :=
      (kernelQueryWords_polyTime (fun s : subCoalition parties I => parties s.val)
        (fun s => hquery s.val)).comp (.fst (encKernelSuffixInput Desc encDesc) encBits)
    have _ : ComputableInPolyTime
        (fun q : KernelSuffixInput Desc m × List Bool => fun s : subCoalition parties I =>
          decodePiBits (Fin (arity op)) q.2 s.val)
        (encProd (encKernelSuffixInput Desc encDesc) encBits) (encPi encBits) :=
      ComputableInPolyTime.pi fun s => (ComputableInPolyTime.pi_apply encBits s.val).comp
        ((decodePiBits_polyTime (Fin (arity op))).comp (.snd _ encBits))
    have _ := hfuncW op
    have _ := hsimW op (subCoalition parties I)
    have _ := deliverOracleStateWord_polyTime parties
    have _ := prependSubViewWord_polyTime parties I
    change IsPPTOn (encKernelSuffixInput Desc encDesc) (encKernelSuffixResult I) fun _ => do
      let _ ← funcW op _
      let vWord ← simW op (subCoalition parties I) _
      let res ← kernelSuffixWord I funcW simW next _
      return ⟨prependSubViewWord parties I vWord res.subViews, res.outputs⟩
    realize_ppt

private theorem eval_kernelSuffixWord_eq (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : ℕ → S.Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : S.Desc) → Steps (State n d) (S.Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT E.desc E.query E.answer E.output sc State encState steps)
    (hSub : S.PartialSubSimIsPPT E I sc S₂) (n : ℕ) (d : S.Desc)
    (μ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      ((s : Fin (S.arity op)) → S.Query n d op s) →
      PMF (((s : J) → PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s) ×
        ((s : Fin (S.arity op)) → S.Answer n d op s)))
    (hμ : ∀ (j : ℕ) (hj : j < sc.oracleRounds)
        (q : (s : Fin (S.arity (sc.nthOp j hj))) → S.Query n d (sc.nthOp j hj) s),
      μ (sc.nthOp j hj) (sc.nthSubCoalition I j hj) q =
        ProbComp.eval (idealJoint (f₂ (sc.nthOp j hj) n d) (sc.nthSubCoalition I j hj)
          ((S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).get (hSub.isSome j hj) n d) q))
    (st : (i : Fin m) → State n d i) :
    ProbComp.eval (kernelSuffixWord I (S.idealFuncWord E W₂ f₂ hComp)
        (S.subSimWord E S₂) w ⟨n, d, fun i => encState n d i (st i)⟩) =
      (kernelRun μ I (steps n d) st).map (fun res =>
        ⟨fun i => w.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d i.val (res.1 i),
         fun i => E.output.enc i (E.output.rep n d i (res.2 i))⟩) := by
  induction w with
  | done _ houtput =>
    simp only [kernelSuffixWord, kernelRun, OuterStepsPPT.encComposedSubView, pmf_norm]
    exact congrArg PMF.pure (congrArg (KernelSuffixResult.mk _)
      (funext fun i => detWordExt_apply (houtput i) ⟨n, d, st i⟩))
  | @message s₀ r₀ Msg rest State encState encMsg send _ hsend next ih =>
    have hst := deliverMsgStateWord_eq
      (spec := indexedOracleSpec S.Op S.arity S.Query S.Answer n d) (s₀ := s₀) (r₀ := r₀)
      (encState n d) (encMsg n d) st (send n d (st s₀))
    simp only [kernelSuffixWord, kernelRun, detWordExt_param_apply hsend, hst, pmf_norm,
      ih hSub hμ]
    refine congrArg (PMF.bind _) (funext fun res => congrArg PMF.pure
      (congrArg (KernelSuffixResult.mk · _) (funext fun i => ?_)))
    rw [OuterStepsPPT.encComposedSubView_message]
    exact prependMsgSubViewWord_eq (encMsg n d) I (send n d (st s₀)) _ i
  | @oracle op parties rest State encState query _ hquery next ih =>
    let q (s : Fin (S.arity op)) := query n d s (st (parties s))
    have hq (s : Fin (S.arity op)) := detWordExt_param_apply (hquery s) n d (st (parties s))
    simp only [kernelSuffixWord, kernelRun, hμ 0 (Nat.zero_lt_succ _), idealJoint, hq, pmf_norm]
    rw [S.eval_idealFuncWord E W₂ f₂ hComp op n d q]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ans => ?_)
    simp only [decodePiBits_encAll]
    rw [S.eval_subSimWord_of_isPPT E S₂ op (subCoalition parties I)
      (hSub.isSome 0 (Nat.zero_lt_succ _)) (hSub.get_isPPT 0 (Nat.zero_lt_succ _))
      n d (fun s => q s.val) (fun s => ans s.val)]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun v_sub => ?_)
    rw [S.deliverOracleStateWord_eq' E op parties (encState n d) n d st ans,
      ih (fun j hj => hSub (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj => hμ (j + 1) (Nat.succ_lt_succ hj))]
    simp only [pmf_norm]
    exact congrArg (PMF.bind _) (funext fun res => congrArg PMF.pure
      (congrArg (KernelSuffixResult.mk · _)
        (S.prependSubViewWord_oracle_eq E op parties I next n d v_sub res.1)))

/-- Restrict a full `Finset.univ`-indexed word table to a sub-coalition `J`. -/
private def restrictWordTable {k : ℕ} (J : Finset (Fin k)) (w : List Bool) : List Bool :=
  encPi encBits fun s : J =>
    decodePiBits (Finset.univ : Finset (Fin k)) w ⟨s.val, Finset.mem_univ _⟩

private theorem restrictWordTable_polyTime {k : ℕ} (J : Finset (Fin k)) :
    ComputableInPolyTime (restrictWordTable J) encBits encBits := by
  have hpi : ComputableInPolyTime (fun w : List Bool => fun s : J =>
      decodePiBits (Finset.univ : Finset (Fin k)) w ⟨s.val, Finset.mem_univ _⟩)
      encBits (encPi encBits) :=
    ComputableInPolyTime.pi fun s =>
      (ComputableInPolyTime.pi_apply encBits
        (⟨s.val, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin k)))).comp
        (decodePiBits_polyTime (Finset.univ : Finset (Fin k)))
  exact hpi.encoding_comp

/-- Assemble a framed coalition view word `encPi encSubViewWords` from encoded coalition inputs,
encoded coalition outer coins, and composed sub-view words. -/
private def buildViewsWord (I : Finset (Fin m)) (inIWords c₁IWords : List Bool)
    (subViews : (i : I) → List Bool) : List Bool :=
  encPi encSubViewWords fun i : I =>
    ⟨decodePiBits I inIWords i, decodePiBits I c₁IWords i, subViews i⟩

@[local fun_prop]
private theorem buildViewsWord_polyTime {α : Type} {enc : α ↪ List Bool} (I : Finset (Fin m))
    {inW c₁W : α → List Bool} {subW : α → (i : I) → List Bool}
    (hin : ComputableInPolyTime inW enc encBits)
    (hc₁ : ComputableInPolyTime c₁W enc encBits)
    (hsub : ComputableInPolyTime subW enc (encPi (Index := I) encBits)) :
    ComputableInPolyTime (fun a => buildViewsWord I (inW a) (c₁W a) (subW a)) enc encBits :=
  (ComputableInPolyTime.pi fun i => by
    have _ := (ComputableInPolyTime.pi_apply encBits i).comp ((decodePiBits_polyTime I).comp hin)
    have _ := (ComputableInPolyTime.pi_apply encBits i).comp ((decodePiBits_polyTime I).comp hc₁)
    have _ := (ComputableInPolyTime.pi_apply encBits i).comp hsub
    polytime).encoding_comp

/-! ### Part 6: Certified composed simulator and outer-protocol reduction -/

/-- The composed simulator family `composeSim (S.outer n d) (S₁ n d) (fun op J => S₂ op J n d)`
for `S.composedFamily`. -/
@[expose] def composeSimFamily (I : Finset (Fin m))
    (S₁ : SimulatorFamily S.outerFamily I) (S₂ : S.SubSimulators) :
    SimulatorFamily S.composedFamily I :=
  fun n d => composeSim (S.outer n d) (S₁ n d) (fun op J => S₂ op J n d)

private theorem mkExpandSimInput_polyTime {α Desc : Type} {encIn : α ↪ List Bool}
    {encDesc : Desc ↪ List Bool} (I : Finset (Fin m))
    {sec : α → ℕ} {desc : α → Desc} {inI : α → List Bool} {v : α → I → SubViewWords}
    (hsec : ComputableInPolyTime sec encIn encUnary)
    (hdesc : ComputableInPolyTime desc encIn encDesc)
    (hinI : ComputableInPolyTime inI encIn encBits)
    (hv : ComputableInPolyTime v encIn (encPi (Index := I) encSubViewWords)) :
    ComputableInPolyTime
      (fun a => ExpandSimInput.mk (sec a) (desc a)
        (fun i : I => encProd encBits encBits (decodePiBits I (inI a) i, (v a i).coins))
        (fun i : I => (v a i).received))
      encIn (encExpandSimInput Desc encDesc I) := by
  have hst : ComputableInPolyTime
      (fun a => fun i : I => encProd encBits encBits (decodePiBits I (inI a) i, (v a i).coins))
      encIn (encPi (Index := I) encBits) :=
    ComputableInPolyTime.pi fun i => by
      have _ : ComputableInPolyTime (fun a => decodePiBits I (inI a) i) encIn encBits :=
        (ComputableInPolyTime.pi_apply encBits i).comp ((decodePiBits_polyTime I).comp hinI)
      have _ : ComputableInPolyTime (fun a => v a i) encIn encSubViewWords :=
        (ComputableInPolyTime.pi_apply (Index := I) encSubViewWords i).comp hv
      polytime
  have hrv : ComputableInPolyTime (fun a => fun i : I => (v a i).received)
      encIn (encPi (Index := I) encBits) :=
    ComputableInPolyTime.pi fun i => by
      have _ : ComputableInPolyTime (fun a => v a i) encIn encSubViewWords :=
        (ComputableInPolyTime.pi_apply (Index := I) encSubViewWords i).comp hv
      polytime
  exact encExpandSimInput_mk_polyTime Desc encDesc I hsec hdesc hst hrv

private theorem subViewCoins_polyTime (I : Finset (Fin m)) :
    ComputableInPolyTime (fun v : I → SubViewWords => fun i : I => (v i).coins)
      (encPi (Index := I) encSubViewWords) (encPi (Index := I) encBits) :=
  ComputableInPolyTime.pi fun i => by
    have _ := ComputableInPolyTime.pi_apply (Index := I) encSubViewWords i
    polytime

/-- Composed simulator family using optional subprotocol simulators `S₂` defined on occurring
`(op, J)` pairs along `S.sc₁`. -/
private def composeSimFamilyOpt (I : Finset (Fin m))
    (S₁ : SimulatorFamily S.outerFamily I)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (hSome : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      (S₂ (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj)).isSome) :
    SimulatorFamily S.composedFamily I :=
  fun n d xI yI => do
    let v₁ ← S₁ n d xI yI
    let sub ← S.expandSimStepsOpt I S₂ n d hSome (S.outer n d).steps
      (fun i => (xI i, (v₁ i).coins)) (fun i => (v₁ i).received)
    return fun i => ⟨xI i, ((v₁ i).coins, (sub i).1), (sub i).2⟩

private theorem composeSimFamilyOpt_some (I : Finset (Fin m))
    (S₁ : SimulatorFamily S.outerFamily I) (S₂ : S.SubSimulators) :
    S.composeSimFamilyOpt I S₁ (fun op J => some (S₂ op J)) (fun _ _ => rfl) =
      S.composeSimFamily I S₁ S₂ := by
  funext n d xI yI
  simp only [composeSimFamilyOpt, composeSimFamily, composeSim, expandSimStepsOpt_some]

private theorem isPPT_composeSimFamilyOpt (E : S.Encoding) (I : Finset (Fin m))
    {S₁ : SimulatorFamily S.outerFamily I}
    {S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J)}
    (hS₁ : S₁.IsPPT E.outerEncoding) (hS₂ : S.PartialSubSimIsPPT E I S.sc₁ S₂) :
    (S.composeSimFamilyOpt I S₁ S₂ hS₂.isSome).IsPPT E.composedEncoding := by
  have hS₁C : IsPPTOn (encSimInput E.composedEncoding) (encPi (Index := I) encSubViewWords)
      (fun y => (fun v i => E.outerEncoding.view.rep y.secParam y.desc i.val (v i)) <$>
        S₁ y.secParam y.desc y.inputs y.outputs) :=
    (isPPTOn_of_enc_eq (encOut₂ := encPi (Index := I) encSubViewWords) hS₁ fun v =>
      encDPi_const_eq_encPi encSubViewWords v).preprocess
      (input := encSimInput E.composedEncoding)
      (prepare := fun y : SimInput S.composedFamily I =>
        (⟨y.secParam, y.desc, y.inputs, y.outputs⟩ : SimInput S.outerFamily I))
      (ComputableInPolyTime.of_eq (encIn := encSimInput E.composedEncoding)
        (encOut := encSimInput E.outerEncoding) fun _ => rfl)
  have hSimIn : ComputableInPolyTime
      (fun y : SimInput S.composedFamily I => E.input.encCoalition y.secParam y.desc I y.inputs)
      (encSimInput E.composedEncoding) encBits :=
    encSimInput_inputs_polyTime (I := I) E.composedEncoding ComputableInPolyTime.id'
  have hfst := ComputableInPolyTime.fst (encSimInput (I := I) E.composedEncoding)
    (encPi (Index := I) encSubViewWords)
  have _ := (isPPTOn_expandSimWord I (S.subSimWord E S₂)
    (S.isPPTOn_subSimWord E S₂) E.stepsPPT).preprocess
    (mkExpandSimInput_polyTime I
      (encSimInput_secParam_polyTime (I := I) E.composedEncoding hfst)
      (encSimInput_desc_polyTime (I := I) E.composedEncoding hfst) (hSimIn.comp hfst)
      (ComputableInPolyTime.snd (encSimInput (I := I) E.composedEncoding)
        (encPi (Index := I) encSubViewWords)))
  have _ := (subViewCoins_polyTime I).encoding_comp
  have hmain : IsPPTOn (encSimInput E.composedEncoding) encBits (fun y => do
      let v ← (fun v i => E.outerEncoding.view.rep y.secParam y.desc i.val (v i)) <$>
        S₁ y.secParam y.desc y.inputs y.outputs
      let sub ← expandSimWord I (S.subSimWord E S₂) E.stepsPPT
        ⟨y.secParam, y.desc,
          fun i => encProd encBits encBits
            (decodePiBits I (E.input.encCoalition y.secParam y.desc I y.inputs) i, (v i).coins),
          fun i => (v i).received⟩
      return buildViewsWord I (E.input.encCoalition y.secParam y.desc I y.inputs)
        (encPi (Index := I) encBits fun i : I => (v i).coins) sub) := by
    realize_ppt
  refine isPPTOn_iff_encoded.mpr (hmain.congr fun y => ?_)
  simp only [composeSimFamilyOpt, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun v₁ => ?_)
  have hin : (fun i : I => decodePiBits I (E.input.encCoalition y.secParam y.desc I y.inputs) i) =
      fun i : I => E.input.enc i.val (E.input.rep y.secParam y.desc i.val (y.inputs i)) := by
    simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_apply,
      decodePiBits_encPi]
  have hst : (fun i : I => encProd encBits encBits
      (decodePiBits I (E.input.encCoalition y.secParam y.desc I y.inputs) i,
       (E.outerEncoding.view.rep y.secParam y.desc i.val (v₁ i)).coins)) =
      fun i : I => encProd ((E.input.rep y.secParam y.desc i.val).trans (E.input.enc i.val))
        ((E.coins₁.rep y.secParam y.desc i.val).trans (E.coins₁.enc i.val))
        (y.inputs i, (v₁ i).coins) := by simp only [hin]; rfl
  have hrv : (fun i : I => (E.outerEncoding.view.rep y.secParam y.desc i.val (v₁ i)).received) =
      fun i : I => E.stepsPPT.encOuterReceived y.secParam y.desc i.val (v₁ i).received := rfl
  rw [hst, hrv, S.eval_expandSimWord_eq E I S₂ E.stepsPPT hS₂ y.secParam y.desc
    (fun i => (y.inputs i, (v₁ i).coins)) (fun i => (v₁ i).received)]
  simp only [pmf_norm, buildViewsWord, hin, decodePiBits_encPi]
  refine congrArg (PMF.bind _) (funext fun sub => congrArg PMF.pure ?_)
  simp only [encDPi_const_eq_encPi]
  rfl

/-- **`composeSimFamily` is uniform strict PPT** whenever `S₁` is uniform strict PPT for
`E.outerEncoding` and `S₂` is uniform strict PPT along `S.sc₁`. -/
theorem isPPT_composeSimFamily (E : S.Encoding) (I : Finset (Fin m))
    {S₁ : SimulatorFamily S.outerFamily I} {S₂ : S.SubSimulators}
    (hS₁ : S₁.IsPPT E.outerEncoding) (hS₂ : S.SubSimulatorsIsPPT E I S₂) :
    (S.composeSimFamily I S₁ S₂).IsPPT E.composedEncoding := by
  rw [← S.composeSimFamilyOpt_some I S₁ S₂]
  exact S.isPPT_composeSimFamilyOpt E I hS₁ (S.partialSubSimIsPPT_some E I hS₂)

/-- Saved state carried from `composeEnvToOuterEnv.choose` to `composeEnvToOuterEnv.guess`. -/
private structure OuterSavedState where
  zState : List Bool
  inIWords : List Bool

private dec_structure encOuterSavedState decOuterSavedState : OuterSavedState where
  zState : Decoder.bits, inIWords : Decoder.bits

/-- Build an environment against `S.outerFamily` from a PPT environment `Z` against
`S.composedFamily` and an optional subprotocol simulator collection `S₂`. When every `(op, J)`
occurring along `S.sc₁` is supplied by `S₂` with a uniform strict-PPT simulator, this matches
`composeDistinguisher` in both the real and ideal outer games (`eval_composeEnvToOuterEnv_eq`);
missing or non-PPT entries default to `fun _ => pure []`, so efficiency
(`isPPT_composeEnvToOuterEnv`) holds unconditionally for every `S₂`. -/
def composeEnvToOuterEnv (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding) :
    Environment S.outerFamily I where
  choose n d := do
    let ch ← Z.choose n d
    return ⟨ch.inputs, encOuterSavedState
      ⟨ch.state, E.input.encCoalition n d I (I.restrict ch.inputs)⟩⟩
  guess n d state r := do
    let saved := decOuterSavedState.decode state
    let inI := decodePiBits I saved.inIWords
    let coinsI := fun i : I => E.coins₁.enc i.val (E.coins₁.rep n d i.val (r.1 i).coins)
    let stI := fun i : I => encProd encBits encBits (inI i, coinsI i)
    let recvI := fun i : I => E.stepsPPT.encOuterReceived n d i.val (r.1 i).received
    let subWords ← expandSimWord I (S.subSimWord E S₂) E.stepsPPT ⟨n, d, stI, recvI⟩
    let viewsWord := buildViewsWord I saved.inIWords (encPi encBits coinsI) subWords
    pptBoolExt hZ.guess
      (encProd encUnary (encProd E.desc (encProd encBits (encProd encBits encBits)))
        (n, d, saved.zState, viewsWord, E.output.encAll n d r.2))

/-- **`composeEnvToOuterEnv` is uniform strict PPT** for `E.outerEncoding`. -/
theorem isPPT_composeEnvToOuterEnv (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding) :
    (S.composeEnvToOuterEnv E I S₂ Z hZ).IsPPT E.outerEncoding where
  choose := by
    have hch := hZ.choose
    have hrestrict : ComputableInPolyTime
        (fun p : ((i : Fin m) → E.input.Rep i) × List Bool =>
          (p.1, encOuterSavedState
            ⟨p.2, encDPi (fun i : I => E.input.enc i.val) fun i => p.1 i.val⟩))
        (encProd (encDPi E.input.enc) encBits) (encProd (encDPi E.input.enc) encBits) := by
      have _ : ComputableInPolyTime
          (fun p : ((i : Fin m) → E.input.Rep i) × List Bool => fun i : I => p.1 i.val)
          (encProd (encDPi E.input.enc) encBits) (encDPi fun i : I => E.input.enc i.val) :=
        ComputableInPolyTime.dpi fun i =>
          (ComputableInPolyTime.dpi_apply E.input.enc i.val).comp
            (ComputableInPolyTime.fst (encDPi E.input.enc) encBits)
      polytime
    exact (hch.map hrestrict).congr fun (n, d) => by
      simp only [composeEnvToOuterEnv, ProbComp.eval_map, pmf_norm, PartyEncoding.encCoalition,
        Finset.restrict_def]
      rfl
  guess := by
    let Eout := E.outerEncoding
    let vw (y : GuessInput S.outerFamily I) (i : I) :=
      decodeSubViewWords I i (Eout.view.encCoalition y.secParam y.desc I y.views)
    have hsec := encGuessInput_secParam_polyTime (I := I) Eout .id'
    have hdesc := encGuessInput_desc_polyTime (I := I) Eout .id'
    have hst := encGuessInput_state_polyTime (I := I) Eout .id'
    have _ := encGuessInput_outputs_polyTime (I := I) Eout .id'
    have hdecSt := decOuterSavedState.computableInPolyTime
    have hvw : ComputableInPolyTime vw (encGuessInput Eout) (encPi (Index := I) encSubViewWords) :=
      ComputableInPolyTime.pi fun i =>
        (decodeSubViewWords_polyTime I i).comp (encGuessInput_views_polyTime Eout .id')
    have _ := (isPPTOn_expandSimWord I (S.subSimWord E S₂)
      (S.isPPTOn_subSimWord E S₂) E.stepsPPT).preprocess
      (mkExpandSimInput_polyTime I hsec hdesc
        (encOuterSavedState_inIWords_polyTime (hdecSt.comp hst)) hvw)
    have _ := ((subViewCoins_polyTime I).comp hvw).encoding_comp
    have _ := isPPTOn_pptBoolExt hZ.guess
    have hmain : IsPPTOn (encGuessInput Eout) encBool (fun y => do
        let sub ← expandSimWord I (S.subSimWord E S₂) E.stepsPPT
          ⟨y.secParam, y.desc,
            fun i => encProd encBits encBits
              (decodePiBits I (decOuterSavedState.decode y.state).inIWords i, (vw y i).coins),
            fun i => (vw y i).received⟩
        pptBoolExt hZ.guess
          (encProd encUnary (encProd E.desc (encProd encBits (encProd encBits encBits)))
            (y.secParam, y.desc, (decOuterSavedState.decode y.state).zState,
              buildViewsWord I (decOuterSavedState.decode y.state).inIWords
                (encPi (Index := I) encBits fun i : I => (vw y i).coins) sub,
              E.output.encAll y.secParam y.desc y.outputs))) := by realize_ppt
    refine hmain.congr fun y => ?_
    have hdec (i : I) : vw y i =
        ⟨E.input.enc i.val (E.input.rep y.secParam y.desc i.val (y.views i).input),
         E.coins₁.enc i.val (E.coins₁.rep y.secParam y.desc i.val (y.views i).coins),
         E.stepsPPT.encOuterReceived y.secParam y.desc i.val (y.views i).received⟩ := by
      simp only [vw, decodeSubViewWords, PartyEncoding.encCoalition, Function.Embedding.coeFn_mk,
        encDPi_apply, decodePiBits_encPi]
      exact decSubViewWords.decode_enc _
    simp only [composeEnvToOuterEnv, hdec]

private theorem encGuessInput_composed_eq (E : S.Encoding) (I : Finset (Fin m)) (n : ℕ)
    (d : S.Desc) (state : List Bool) (x : (i : Fin m) → S.In n d i)
    (c₁ : (i : I) → S.Coins₁ n d i.val)
    (sub : (i : I) → Schedule.SubCoins (fun op => S.Coins₂ op n d) (S.sc₁.atParam n d) i.val ×
      (Schedule.compose (fun op => S.sc₂ op n d) (S.sc₁.atParam n d)).Received i.val)
    (out : (i : Fin m) → S.Out n d i) :
    encGuessInput E.composedEncoding
        ⟨n, d, state, fun i => ⟨x i.val, (c₁ i, (sub i).1), (sub i).2⟩, out⟩ =
      encProd encUnary (encProd E.desc (encProd encBits (encProd encBits encBits)))
        (n, d, state, buildViewsWord I (E.input.encCoalition n d I (I.restrict x))
          (E.coins₁.encCoalition n d I c₁)
          (fun i => E.stepsPPT.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d i.val
            (sub i)),
          E.output.encAll n d out) := by
  simp only [encGuessInput_apply, encGuessInputFields, Encoding.composedEncoding, buildViewsWord,
    decodePiBits_encCoalition, Finset.restrict_def]
  simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_const_eq_encPi]
  rfl

private theorem eval_composeEnvToOuterEnv_eq_opt (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (hS₂ : S.PartialSubSimIsPPT E I S.sc₁ S₂)
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding)
    (setup : ℕ → PMF S.Desc) (n : ℕ)
    (μ : (d : S.Desc) → ((i : Fin m) → S.In n d i) →
      PMF (((i : I) → PartyView (S.In n d) (S.Coins₁ n d) (S.sc₁.atParam n d) i) ×
        ((i : Fin m) → S.Out n d i))) :
    ((setup n).bind fun d =>
        (ProbComp.eval ((S.composeEnvToOuterEnv E I S₂ Z hZ).choose n d)).bind fun ch =>
          (μ d ch.inputs).bind fun r =>
            ProbComp.eval ((S.composeEnvToOuterEnv E I S₂ Z hZ).guess n d ch.state r)) =
      (setup n).bind fun d =>
        (ProbComp.eval (Z.choose n d)).bind fun ch =>
          (μ d ch.inputs).bind fun r =>
            (ProbComp.eval (S.expandSimStepsOpt I S₂ n d hS₂.isSome (S.outer n d).steps
              (fun i => (ch.inputs i.val, (r.1 i).coins)) (fun i => (r.1 i).received))).bind
              fun sub => ProbComp.eval (Z.guess n d ch.state
                (fun i => ⟨ch.inputs i.val, ((r.1 i).coins, (sub i).1), (sub i).2⟩, r.2)) := by
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  simp only [composeEnvToOuterEnv, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ch => congrArg (PMF.bind _) (funext fun r => ?_))
  rw [decOuterSavedState.decode_enc]
  have hin : decodePiBits I (E.input.encCoalition n d I (I.restrict ch.inputs)) =
      fun i : I => E.input.enc i.val (E.input.rep n d i.val (ch.inputs i.val)) := by
    simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_apply,
      decodePiBits_encPi, Finset.restrict_def]
  have hst : (fun i : I => encProd encBits encBits
      (E.input.enc i.val (E.input.rep n d i.val (ch.inputs i.val)),
       E.coins₁.enc i.val (E.coins₁.rep n d i.val (r.1 i).coins))) =
      fun i : I => encProd ((E.input.rep n d i.val).trans (E.input.enc i.val))
        ((E.coins₁.rep n d i.val).trans (E.coins₁.enc i.val))
        (ch.inputs i.val, (r.1 i).coins) := rfl
  simp only [hin, hst, pmf_norm,
    S.eval_expandSimWord_eq E I S₂ E.stepsPPT hS₂ n d
      (fun i => (ch.inputs i.val, (r.1 i).coins)) (fun i => (r.1 i).received)]
  refine congrArg (PMF.bind _) (funext fun sub => ?_)
  have hc₁ : E.coins₁.encCoalition n d I (fun i => (r.1 i).coins) =
      encPi encBits fun i : I => E.coins₁.enc i.val (E.coins₁.rep n d i.val (r.1 i).coins) := by
    simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_apply]
  rw [← hc₁, ← S.encGuessInput_composed_eq E I n d ch.state ch.inputs (fun i => (r.1 i).coins)
    sub r.2, eval_pptBoolExt hZ.guess]

/-- **Exact game equality for `composeEnvToOuterEnv`.** Against any outer joint distribution `μ`
(in particular both `(S.outer n d).realJoint` and `idealJoint`), `composeEnvToOuterEnv` on
`fun op J => some (S₂ op J)` plays the exact distribution of `composeDistinguisher` on `Z`. -/
theorem eval_composeEnvToOuterEnv_eq (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : S.SubSimulators) (hS₂ : S.SubSimulatorsIsPPT E I S₂)
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding)
    (setup : ℕ → PMF S.Desc) (n : ℕ)
    (μ : (d : S.Desc) → ((i : Fin m) → S.In n d i) →
      PMF (((i : I) → PartyView (S.In n d) (S.Coins₁ n d) (S.sc₁.atParam n d) i) ×
        ((i : Fin m) → S.Out n d i))) :
    ((setup n).bind fun d =>
        (ProbComp.eval ((S.composeEnvToOuterEnv E I (fun op J => some (S₂ op J)) Z hZ).choose
          n d)).bind fun ch => (μ d ch.inputs).bind fun r =>
            ProbComp.eval ((S.composeEnvToOuterEnv E I (fun op J => some (S₂ op J)) Z hZ).guess
              n d ch.state r)) =
      (setup n).bind fun d =>
        (ProbComp.eval (Z.choose n d)).bind fun ch =>
          (μ d ch.inputs).bind fun r =>
            ProbComp.eval (composeDistinguisher (S.outer n d) (fun op J => S₂ op J n d) I
              ch.inputs (Z.guess n d ch.state) r) := by
  rw [S.eval_composeEnvToOuterEnv_eq_opt E I (fun op J => some (S₂ op J))
    (S.partialSubSimIsPPT_some E I hS₂) Z hZ setup n μ]
  simp only [composeDistinguisher, expandSimStepsOpt_some, ProbComp.eval_bind]

/-! ### Part 7: Certified `j`-th round hybrid environment (`composeRoundEnvToSubEnv`) -/

/-- Wrap saved prefix round words (messages and real earlier subprotocol views) onto the composed
sub-view words produced from round `j` onward. -/
private def wrapPrefixWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    (I : Finset (Fin m)) :
    (sc : ScheduleFamily m Desc Op arity Query Answer) → (j : ℕ) → j < sc.oracleRounds →
    List Bool → ((i : I) → List Bool) → (i : I) → List Bool
  | .nil, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | .message _ r₀ _ rest, j, hj, pref, tail =>
    let dec := (Decoder.pair Decoder.bits Decoder.bits).decode pref
    prependMsgSubViewWord r₀ I dec.1 (wrapPrefixWord I rest j hj dec.2 tail)
  | .oracle _ _ _, 0, _, _, tail => tail
  | .oracle _ parties rest, j + 1, hj, pref, tail =>
    let dec := (Decoder.pair Decoder.bits Decoder.bits).decode pref
    prependSubViewWord parties I dec.1
      (wrapPrefixWord I rest j (Nat.lt_of_succ_lt_succ hj) dec.2 tail)

private theorem wrapPrefixWord_polyTime {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    (I : Finset (Fin m))
    (sc : ScheduleFamily m Desc Op arity Query Answer) (j : ℕ) (hj : j < sc.oracleRounds) :
    ComputableInPolyTime
      (fun p : List Bool × ((i : I) → List Bool) => wrapPrefixWord I sc j hj p.1 p.2)
      (encProd encBits (encPi encBits)) (encPi encBits) := by
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  induction sc generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | message _ r₀ _ rest ih =>
    have _ := prependMsgSubViewWord_polyTime r₀ I
    have _ := ih j hj
    dsimp only [wrapPrefixWord]
    polytime
  | oracle _ parties rest ih =>
    cases j with
    | zero => exact ComputableInPolyTime.snd encBits (encPi encBits)
    | succ j =>
      have _ := prependSubViewWord_polyTime parties I
      have _ := ih j (Nat.lt_of_succ_lt_succ hj)
      dsimp only [wrapPrefixWord]
      polytime

/-- Result of running the first `j` oracle rounds of `S.outer` on real subprotocol executions. -/
private structure PrefixResult (S : CompositionSystem m) (op : S.Op) (n : ℕ) (d : S.Desc) where
  query : (s : Fin (S.arity op)) → S.Query n d op s
  stWords : Fin m → List Bool
  prefWord : List Bool

/-- Run the first `j` oracle rounds of `S.outer` using real subprotocol executions `realJointProg`,
returning the `j`-th oracle round's typed query tuple alongside encoded states and prefix word. -/
private def choosePrefix (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d)) (I : Finset (Fin m)) :
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer} →
    {State : ℕ → S.Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : S.Desc) → Steps (State n d) (S.Out n d) (sc.atParam n d)} →
    OuterStepsPPT E.desc E.query E.answer E.output sc State encState steps →
    (j : ℕ) → (hj : j < sc.oracleRounds) → (n : ℕ) → (d : S.Desc) →
    ((i : Fin m) → State n d i) → ProbComp (PrefixResult S (sc.nthOp j hj) n d)
  | .nil, _, _, _, .done _ _, _, hj, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | .message s₀ _ _ _, _, _, _, .message encMsg send _ next, j, hj, n, d, st => do
    let msg := send n d (st s₀)
    let res ← choosePrefix E W₂ I next j hj n d (fun i => (st i, Round.deliverMessage msg i))
    return ⟨res.query, res.stWords, encProd encBits encBits (encMsg n d msg, res.prefWord)⟩
  | .oracle _ parties _, _, encState, _, .oracle query _ _, 0, _, n, d, st =>
    pure ⟨fun s => query n d s (st (parties s)), fun i => encState n d i (st i), []⟩
  | .oracle op parties _, _, _, _, .oracle query _ next, j + 1, hj, n, d, st => do
    let q : (s : Fin (S.arity op)) → S.Query n d op s := fun s => query n d s (st (parties s))
    let r ← (S.sub op n d).realJointProg (W₂ n d) Finset.univ q
    let vJWord := (E.subEncoding op).view.encCoalition n d (subCoalition parties I)
      (fun s => r.1 ⟨s.val, Finset.mem_univ _⟩)
    let res ← choosePrefix E W₂ I next j (Nat.lt_of_succ_lt_succ hj) n d
      (fun i => (st i, Round.deliverOracle
        (spec := indexedOracleSpec S.Op S.arity S.Query S.Answer n d) (op := op) parties r.2 i))
    return ⟨res.query, res.stWords, encProd encBits encBits (vJWord, res.prefWord)⟩

private structure PrefixWordResult (m : ℕ) where
  queryWord : List Bool
  stWords : Fin m → List Bool
  prefWord : List Bool

private enc_structure encPrefixWordResult : PrefixWordResult m where
  queryWord : encBits, stWords : (encPi (Index := Fin m) encBits), prefWord : encBits

/-- Word-level mirror of `choosePrefix`, certifying `choose` in `composeRoundEnvToSubEnv`. -/
private def choosePrefixWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (subW : (op : Op) → List Bool → ProbComp (List Bool × List Bool)) :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    (j : ℕ) → j < sc.oracleRounds → KernelSuffixInput Desc m → ProbComp (PrefixWordResult m)
  | .nil, _, _, _, .done _ _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | .message s₀ r₀ _ _, _, _, _, .message _ _ hsend next, j, hj, inp => do
    let msgWord := detWordExt hsend
      (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st s₀))
    let res ← choosePrefixWord I subW next j hj
      ⟨inp.secParam, inp.desc, deliverMsgStateWord r₀ inp.st msgWord⟩
    return ⟨res.queryWord, res.stWords, encProd encBits encBits (msgWord, res.prefWord)⟩
  | .oracle op parties _, _, _, _, .oracle _ hquery _, 0, _, inp =>
    pure ⟨encPi encBits fun s : Fin (arity op) => detWordExt (hquery s)
        (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st (parties s))),
      inp.st, []⟩
  | .oracle op parties _, _, _, _, .oracle _ hquery next, j + 1, hj, inp => do
    let qWords : Fin (arity op) → List Bool := fun s => detWordExt (hquery s)
      (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st (parties s)))
    let r ← subW op
      (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, encPi encBits qWords))
    let vJWord := restrictWordTable (subCoalition parties I) r.1
    let res ← choosePrefixWord I subW next j (Nat.lt_of_succ_lt_succ hj)
      ⟨inp.secParam, inp.desc, deliverOracleStateWord parties inp.st r.2⟩
    return ⟨res.queryWord, res.stWords, encProd encBits encBits (vJWord, res.prefWord)⟩

private theorem isPPTOn_choosePrefixWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (subW : (op : Op) → List Bool → ProbComp (List Bool × List Bool))
    (hsubW : ∀ op, IsPPTOn encBits (encProd encBits encBits) (subW op))
    {sc : ScheduleFamily m Desc Op arity Query Answer}
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps)
    (j : ℕ) (hj : j < sc.oracleRounds) :
    IsPPTOn (encKernelSuffixInput Desc encDesc) encPrefixWordResult
      (choosePrefixWord I subW w j hj) := by
  induction w generalizing j with
  | done _ _ => exact absurd hj (Nat.not_lt_zero _)
  | @message s₀ r₀ _ _ _ _ _ _ _ hsend next ih =>
    have _ := detWordExt_polyTime hsend
    have _ := (ComputableInPolyTime.pi_apply encBits s₀).comp
      (encKernelSuffixInput_st_polyTime Desc encDesc .id')
    have _ := deliverMsgStateWord_polyTime r₀
    have _ := ih j hj
    change IsPPTOn (encKernelSuffixInput Desc encDesc) encPrefixWordResult fun _ => do
      let res ← choosePrefixWord I subW next j hj _
      return ⟨res.queryWord, res.stWords, encProd encBits encBits (_, res.prefWord)⟩
    realize_ppt
  | @oracle op parties _ _ _ _ _ hquery next ih =>
    have _ := kernelQueryWords_polyTime parties hquery
    cases j with
    | zero =>
      change IsPPTOn (encKernelSuffixInput Desc encDesc) encPrefixWordResult fun inp =>
        pure ⟨encPi encBits _, inp.st, []⟩
      realize_ppt
    | succ j =>
      have _ := hsubW op
      have _ := deliverOracleStateWord_polyTime parties
      have _ := restrictWordTable_polyTime (subCoalition parties I)
      have _ := ih j (Nat.lt_of_succ_lt_succ hj)
      change IsPPTOn (encKernelSuffixInput Desc encDesc) encPrefixWordResult fun _ => do
        let r ← subW op _
        let res ← choosePrefixWord I subW next j (Nat.lt_of_succ_lt_succ hj) _
        return ⟨res.queryWord, res.stWords,
          encProd encBits encBits (restrictWordTable (subCoalition parties I) r.1, res.prefWord)⟩
      realize_ppt

private theorem eval_choosePrefixWord_eq (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (I : Finset (Fin m))
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : ℕ → S.Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : S.Desc) → Steps (State n d) (S.Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT E.desc E.query E.answer E.output sc State encState steps)
    (j : ℕ) (hj : j < sc.oracleRounds) (n : ℕ) (d : S.Desc)
    (st : (i : Fin m) → State n d i) :
    ProbComp.eval (choosePrefixWord I (S.subRealWord E W₂ f₂ hComp) w j hj
        ⟨n, d, fun i => encState n d i (st i)⟩) =
      (ProbComp.eval (S.choosePrefix E W₂ I w j hj n d st)).map
        (fun r => ⟨(E.query (sc.nthOp j hj)).encAll n d r.query, r.stWords, r.prefWord⟩) := by
  induction w generalizing j with
  | done _ _ => exact absurd hj (Nat.not_lt_zero _)
  | @message s₀ r₀ Msg rest State encState encMsg send _ hsend next ih =>
    have hst := deliverMsgStateWord_eq
      (spec := indexedOracleSpec S.Op S.arity S.Query S.Answer n d) (s₀ := s₀) (r₀ := r₀)
      (encState n d) (encMsg n d) st (send n d (st s₀))
    simp only [choosePrefixWord, choosePrefix, detWordExt_param_apply hsend, hst, pmf_norm, ih j hj]
  | @oracle op parties rest State encState query _ hquery next ih =>
    let q (s : Fin (S.arity op)) := query n d s (st (parties s))
    have hq (s : Fin (S.arity op)) := detWordExt_param_apply (hquery s) n d (st (parties s))
    cases j with
    | zero =>
      simp only [choosePrefixWord, choosePrefix, hq, pmf_norm, ScheduleFamily.nthOp,
        PartyEncoding.encAll]
      rfl
    | succ j =>
      simp only [choosePrefixWord, choosePrefix, hq, pmf_norm]
      rw [S.eval_subRealWord E W₂ f₂ hComp op n d q]
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      have hvJ : restrictWordTable (subCoalition parties I)
            ((E.subEncoding op).view.encCoalition n d Finset.univ r.1) =
          (E.subEncoding op).view.encCoalition n d (subCoalition parties I)
            (fun s => r.1 ⟨s.val, Finset.mem_univ _⟩) := by
        simp only [restrictWordTable, PartyEncoding.encCoalition, Function.Embedding.coeFn_mk,
          encDPi_apply, decodePiBits_encPi]
      rw [hvJ, S.deliverOracleStateWord_eq' E op parties (encState n d) n d st r.2,
        ih j (Nat.lt_of_succ_lt_succ hj)]
      simp only [pmf_norm]

private theorem realJoint_univ_map_restrict {k : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule k spec} {In Coins Out : Fin k → Type}
    (P : Protocol k spec sc In Coins Out) (W : MultiOracleWorld spec) (J : Finset (Fin k))
    (x : (s : Fin k) → In s) :
    (P.realJoint W Finset.univ x).map
        (fun r => (fun s : J => r.1 ⟨s.val, Finset.mem_univ _⟩, r.2)) =
      P.realJoint W J x := by
  simp only [Protocol.realJoint, PMF.map_comp]
  rfl

/-- Execute `steps` from `st` drawing oracle rounds `< j` from `ν`, oracle round `j` from `κ`,
and oracle rounds `> j` from `μ`. -/
private noncomputable def hybridKernelRunAt {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (μ ν κ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i) :
    PMF (((i : I) → Schedule.SubCoins Coins₂ sc₁ i.val ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.val) × ((i : Fin m) → Out i)) :=
  match steps, j with
  | .done output, _ => PMF.pure (fun _ => ((), ()), fun i => output i (st i))
  | .message (sender := s₀) (receiver := r₀) send next, j =>
    (hybridKernelRunAt μ ν κ I next j (fun i => (st i, Round.deliverMessage (send (st s₀)) i))).map
      fun res => (fun i : I => ((res.1 i).1,
        (Round.deliverMessage (spec := spec₂) (sender := s₀) (receiver := r₀)
          (send (st s₀)) i.val, (res.1 i).2)), res.2)
  | .oracle (op := op) (parties := parties) query next, 0 =>
    (κ op (subCoalition parties I) fun s => query s (st (parties s))).bind fun ⟨v_sub, ans⟩ =>
      (kernelRun μ I next (fun i => (st i, Round.deliverOracle parties ans i))).map
        fun ⟨sub_tail, y⟩ =>
          (fun i : I =>
            ((pushTupleRestrict parties I (fun s => (v_sub s).coins) i, (sub_tail i).1),
              Schedule.Received.append
                (pushScheduleReceivedRestrict parties I (sc₂ op)
                  (fun s => (v_sub s).received) i)
                (sub_tail i).2), y)
  | .oracle (op := op) (parties := parties) query next, j + 1 =>
    (ν op (subCoalition parties I) fun s => query s (st (parties s))).bind fun ⟨v_sub, ans⟩ =>
      (hybridKernelRunAt μ ν κ I next j (fun i => (st i, Round.deliverOracle parties ans i))).map
        fun ⟨sub_tail, y⟩ =>
          (fun i : I =>
            ((pushTupleRestrict parties I (fun s => (v_sub s).coins) i, (sub_tail i).1),
              Schedule.Received.append
                (pushScheduleReceivedRestrict parties I (sc₂ op)
                  (fun s => (v_sub s).received) i)
                (sub_tail i).2), y)

private theorem hybridKernelRunAt_zero {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (μ ν : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (st : (i : Fin m) → State i) :
    hybridKernelRunAt μ ν μ I steps 0 st = kernelRun μ I steps st := by
  induction steps with
  | done => rfl
  | message _ _ ih => simp only [hybridKernelRunAt, kernelRun, ih]
  | oracle => rfl

private theorem hybridKernelRunAt_succ {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (μ ν : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i) :
    hybridKernelRunAt μ ν μ I steps (j + 1) st = hybridKernelRunAt μ ν ν I steps j st := by
  induction steps generalizing j with
  | done => rfl
  | message _ _ ih => simp only [hybridKernelRunAt, ih]
  | oracle _ _ ih =>
    cases j with
    | zero => simp only [hybridKernelRunAt, hybridKernelRunAt_zero]
    | succ j => simp only [hybridKernelRunAt, ih]

private theorem hybridKernelRunAt_of_oracleRounds_le {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (μ ν κ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) {j : ℕ} (hj : sc₁.oracleRounds ≤ j)
    (st : (i : Fin m) → State i) :
    hybridKernelRunAt μ ν κ I steps j st = kernelRun ν I steps st := by
  induction steps generalizing j with
  | done => rfl
  | message _ _ ih => simp only [hybridKernelRunAt, kernelRun, ih hj]
  | oracle _ _ ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by rw [Schedule.oracleRounds] at hj; omega⟩
    simp only [hybridKernelRunAt, kernelRun, ih (Nat.le_of_succ_le_succ hj)]

private theorem roundEnv_bind_roundGame_eq_hybridKernelRunAt {m : ℕ}
    {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (W₁ : MultiOracleWorld spec₁)
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (ν κ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins Coins₂ sc₁ i.val ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.val) × ((i : Fin m) → Out i) → ProbComp Bool) :
    (roundEnv W₁ S₂ ν I steps j st D).bind (roundGame κ) =
      (hybridKernelRunAt (fun op J q => ProbComp.eval (idealJoint (W₁ op) J (S₂ op J) q)) ν κ I
        steps j st).bind fun res => ProbComp.eval (D res) := by
  induction steps generalizing j with
  | done => simp only [roundEnv, roundGame, hybridKernelRunAt, Sum.elim_inl, pmf_norm]
  | message _ _ ih => rw [roundEnv, ih, hybridKernelRunAt, PMF.bind_map]; rfl
  | oracle _ _ ih =>
    cases j with
    | zero =>
      simp only [roundEnv, roundGame, Sum.elim_inr, roundDistinguisher, hybridKernelRunAt,
        eval_kernelProg, pmf_norm]
    | succ j =>
      rw [roundEnv, hybridKernelRunAt, PMF.bind_bind, PMF.bind_bind]
      exact congrArg _ (funext fun _ => by rw [ih, PMF.bind_map]; rfl)

private theorem eval_choosePrefix_eq (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : ℕ → S.Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : S.Desc) → Steps (State n d) (S.Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT E.desc E.query E.answer E.output sc State encState steps)
    (hSub : S.PartialSubSimIsPPT E I sc S₂)
    (j : ℕ) (hj : j < sc.oracleRounds) (n : ℕ) (d : S.Desc)
    (μ κ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      ((s : Fin (S.arity op)) → S.Query n d op s) →
      PMF (((s : J) → PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s) ×
        ((s : Fin (S.arity op)) → S.Answer n d op s)))
    (hμ : ∀ (k : ℕ) (hk : k < sc.oracleRounds)
        (q : (s : Fin (S.arity (sc.nthOp k hk))) → S.Query n d (sc.nthOp k hk) s),
      μ (sc.nthOp k hk) (sc.nthSubCoalition I k hk) q =
        ProbComp.eval (idealJoint (f₂ (sc.nthOp k hk) n d) (sc.nthSubCoalition I k hk)
          ((S₂ (sc.nthOp k hk) (sc.nthSubCoalition I k hk)).get (hSub.isSome k hk) n d) q))
    (st : (i : Fin m) → State n d i)
    (DW : ((i : I) → List Bool) × (Fin m → List Bool) → ProbComp Bool) :
    ((ProbComp.eval (S.choosePrefix E W₂ I w j hj n d st)).bind fun pref =>
      (κ (sc.nthOp j hj) (sc.nthSubCoalition I j hj) pref.query).bind fun r =>
        (ProbComp.eval (kernelSuffixWord I (S.idealFuncWord E W₂ f₂ hComp)
            (S.subSimWord E S₂) (w.nthSuffix j hj).witness
            ⟨n, d, deliverOracleStateWord (sc.nthParties j hj) pref.stWords
              ((E.answer (sc.nthOp j hj)).encAll n d r.2)⟩)).bind fun res =>
          ProbComp.eval (DW (wrapPrefixWord I sc j hj pref.prefWord
            (prependSubViewWord (sc.nthParties j hj) I
              ((E.subEncoding (sc.nthOp j hj)).view.encCoalition n d
                (sc.nthSubCoalition I j hj) r.1)
              res.subViews), res.outputs))) =
    (hybridKernelRunAt μ (fun op J q => (S.sub op n d).realJoint (W₂ n d) J q) κ I (steps n d) j
      st).bind fun res => ProbComp.eval (DW (fun i =>
        w.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d i.val (res.1 i),
        fun i => E.output.enc i (E.output.rep n d i (res.2 i)))) := by
  induction w generalizing j DW with
  | done _ _ => exact absurd hj (Nat.not_lt_zero _)
  | @message s₀ r₀ Msg rest State encState encMsg send _ hsend next ih =>
    simp only [choosePrefix, wrapPrefixWord, ScheduleFamily.nthOp, ScheduleFamily.nthParties,
      ScheduleFamily.nthSubCoalition, hybridKernelRunAt, pmf_norm,
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    refine (ih hSub j hj hμ _ fun p =>
      DW (prependMsgSubViewWord r₀ I (encMsg n d (send n d (st s₀))) p.1, p.2)).trans ?_
    exact congrArg (PMF.bind _) (funext fun res => congrArg (ProbComp.eval ∘ DW)
      (Prod.ext (funext fun i => (prependMsgSubViewWord_eq (encMsg n d) I (send n d (st s₀)) _
        i).trans (OuterStepsPPT.encComposedSubView_message ..).symm) rfl))
  | @oracle op parties rest State encState query _ hquery next ih =>
    cases j with
    | zero =>
      simp only [choosePrefix, wrapPrefixWord, ScheduleFamily.nthOp, ScheduleFamily.nthParties,
        ScheduleFamily.nthSubCoalition, hybridKernelRunAt, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      have hker := (congrArg (fun x => ProbComp.eval (kernelSuffixWord I
          (S.idealFuncWord E W₂ f₂ hComp) (S.subSimWord E S₂) next ⟨n, d, x⟩))
          (S.deliverOracleStateWord_eq' E op parties (encState n d) n d st r.2)).trans
        (S.eval_kernelSuffixWord_eq E W₂ f₂ S₂ I hComp next
          (fun k hk => hSub (k + 1) (Nat.succ_lt_succ hk)) n d μ
          (fun k hk => hμ (k + 1) (Nat.succ_lt_succ hk)) _)
      refine (congrArg (PMF.bind · _) hker).trans ?_
      rw [PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun res => congrArg (ProbComp.eval ∘ DW)
        (Prod.ext (S.prependSubViewWord_oracle_eq E op parties I next n d r.1 res.1) rfl))
    | succ j =>
      simp only [choosePrefix, wrapPrefixWord, ScheduleFamily.nthOp,
        ScheduleFamily.nthParties, ScheduleFamily.nthSubCoalition, hybridKernelRunAt, pmf_norm,
        Protocol.eval_realJointProg]
      rw [← realJoint_univ_map_restrict (S.sub op n d) (W₂ n d) (subCoalition parties I)]
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      have hdec (w : List Bool) := (Decoder.pair Decoder.bits Decoder.bits).decode_enc
        ((E.subEncoding op).view.encCoalition n d (subCoalition parties I)
          (fun s => r.1 ⟨s.val, Finset.mem_univ _⟩), w)
      simp only [pmf_norm, hdec]
      refine (ih (fun k hk => hSub (k + 1) (Nat.succ_lt_succ hk)) j (Nat.lt_of_succ_lt_succ hj)
        (fun k hk => hμ (k + 1) (Nat.succ_lt_succ hk)) _
        fun p => DW (prependSubViewWord parties I ((E.subEncoding op).view.encCoalition n d
          (subCoalition parties I) (fun s => r.1 ⟨s.val, Finset.mem_univ _⟩)) p.1, p.2)).trans ?_
      exact congrArg (PMF.bind _) (funext fun res => congrArg (ProbComp.eval ∘ DW)
        (Prod.ext (S.prependSubViewWord_oracle_eq E op parties I next n d
          (fun s => r.1 ⟨s.val, Finset.mem_univ _⟩) res.1) rfl))

/-- Saved state carried from `composeRoundEnvToSubEnv.choose` to `composeRoundEnvToSubEnv.guess`. -/
private structure RoundSavedState where
  zState : List Bool
  inIWords : List Bool
  c₁IWords : List Bool
  stWords : List Bool
  prefWord : List Bool

private dec_structure encRoundSavedState decRoundSavedState : RoundSavedState where
  zState : Decoder.bits, inIWords : Decoder.bits, c₁IWords : Decoder.bits,
  stWords : Decoder.bits, prefWord : Decoder.bits

/-- **Certified `j`-th round hybrid environment** for `S.subFamily (S.sc₁.nthOp j hj)` with
coalition `S.sc₁.nthSubCoalition I j hj`, derived from a PPT environment `Z` against
`S.composedFamily` and an optional subprotocol simulator collection `S₂`. Missing or non-PPT
entries in `S₂` default to `fun _ => pure []`, so efficiency (`isPPT_composeRoundEnvToSubEnv`)
holds unconditionally for every `S₂`; when `S₂` supplies PPT simulators on occurring `(op, J)`
pairs, exact distribution equality with `composeRoundEnv` across any subprotocol kernel (both real
and ideal worlds) is given by `eval_composeRoundEnvToSubEnv_eq`. -/
def composeRoundEnvToSubEnv (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    Environment (S.subFamily (S.sc₁.nthOp j hj)) (S.sc₁.nthSubCoalition I j hj) where
  choose n d := do
    let ch ← Z.choose n d
    let c₁ ← OracleComp.pi (S.outer n d).sampleCoins
    let pref ← S.choosePrefix E W₂ I E.stepsPPT j hj n d (fun i => (ch.inputs i, c₁ i))
    return ⟨pref.query, encRoundSavedState
      ⟨ch.state, E.input.encCoalition n d I (I.restrict ch.inputs),
       E.coins₁.encCoalition n d I (I.restrict c₁), encPi encBits pref.stWords, pref.prefWord⟩⟩
  guess n d state r := do
    let saved := decRoundSavedState.decode state
    let stWords := deliverOracleStateWord (S.sc₁.nthParties j hj)
      (decodePiBits (Fin m) saved.stWords) ((E.answer (S.sc₁.nthOp j hj)).encAll n d r.2)
    let res ← kernelSuffixWord I (S.idealFuncWord E W₂ f₂ hComp) (S.subSimWord E S₂)
      (E.stepsPPT.nthSuffix j hj).witness ⟨n, d, stWords⟩
    let subViews := wrapPrefixWord I S.sc₁ j hj saved.prefWord
      (prependSubViewWord (S.sc₁.nthParties j hj) I
        ((E.subEncoding (S.sc₁.nthOp j hj)).view.encCoalition n d
          (S.sc₁.nthSubCoalition I j hj) r.1) res.subViews)
    let viewsWord := buildViewsWord I saved.inIWords saved.c₁IWords subViews
    pptBoolExt hZ.guess
      (encProd encUnary (encProd E.desc (encProd encBits (encProd encBits encBits)))
        (n, d, saved.zState, viewsWord, encPi encBits res.outputs))

private theorem isPPT_composeRoundEnvToSubEnv_choose (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    IsPPTOn (encProd encUnary E.desc)
      (encProd (encDPi (E.query (S.sc₁.nthOp j hj)).enc) encBits)
      (fun (n, d) => (fun c =>
        ((fun s => (E.query (S.sc₁.nthOp j hj)).rep n d s (c.inputs s)), c.state)) <$>
        (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j hj).choose n d) := by
  have _ := hZ.choose
  have _ := isPPTOn_of_enc_eq (IsPPTOn.dpi hComp.outerCoins) (encDPi_const_eq_encPi encBits)
  have _ := isPPTOn_choosePrefixWord I (S.subRealWord E W₂ f₂ hComp)
    (S.isPPTOn_subRealWord E W₂ f₂ hComp) E.stepsPPT j hj
  let pairSt (p : ((i : Fin m) → E.input.Rep i) × (Fin m → List Bool)) (i : Fin m) :=
    encProd encBits encBits (E.input.enc i (p.1 i), p.2 i)
  have _ : ComputableInPolyTime pairSt
      (encProd (encDPi E.input.enc) (encPi (Index := Fin m) encBits))
      (encPi (Index := Fin m) encBits) :=
    ComputableInPolyTime.pi fun i => by
      have _ := (ComputableInPolyTime.dpi_apply E.input.enc i).encoding_comp.comp
        (.fst (encDPi E.input.enc) (encPi (Index := Fin m) encBits))
      have _ := (ComputableInPolyTime.pi_apply encBits i).comp
        (.snd (encDPi E.input.enc) (encPi (Index := Fin m) encBits))
      polytime
  have _ : ComputableInPolyTime (fun (x : (i : Fin m) → E.input.Rep i) (i : I) =>
      E.input.enc i.val (x i.val)) (encDPi E.input.enc) (encPi (Index := I) encBits) :=
    ComputableInPolyTime.pi fun i =>
      (ComputableInPolyTime.dpi_apply E.input.enc i.val).encoding_comp
  have _ : ComputableInPolyTime (fun (c : Fin m → List Bool) (i : I) => c i.val)
      (encPi (Index := Fin m) encBits) (encPi (Index := I) encBits) :=
    ComputableInPolyTime.pi fun i => ComputableInPolyTime.pi_apply encBits i.val
  have hrun : IsPPTOn (encProd encUnary E.desc) encBits (fun p => do
      let ch ← (fun c => ((fun i => E.input.rep p.1 p.2 i (c.inputs i)), c.state)) <$>
        Z.choose p.1 p.2
      let c₁ ← OracleComp.pi fun i =>
        (fun c => E.coins₁.enc i (E.coins₁.rep p.1 p.2 i c)) <$> (S.outer p.1 p.2).sampleCoins i
      let pr ← choosePrefixWord I (S.subRealWord E W₂ f₂ hComp) E.stepsPPT j hj
        ⟨p.1, p.2, pairSt (ch.1, c₁)⟩
      return encProd encBits encBits (pr.queryWord, encRoundSavedState
        ⟨ch.2, encPi (Index := I) encBits (fun i => E.input.enc i.val (ch.1 i.val)),
         encPi (Index := I) encBits (fun i => c₁ i.val),
         encPi (Index := Fin m) encBits pr.stWords, pr.prefWord⟩)) := by realize_ppt
  refine isPPTOn_iff_encoded.mpr (hrun.congr fun (n, d) => ?_)
  simp only [composeRoundEnvToSubEnv, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ch => ?_)
  rw [ProbComp.eval_pi_map]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun c₁ => ?_)
  have hst : pairSt (fun i => E.input.rep n d i (ch.inputs i),
      fun i => E.coins₁.enc i (E.coins₁.rep n d i (c₁ i))) =
      fun i : Fin m => encProd ((E.input.rep n d i).trans (E.input.enc i))
        ((E.coins₁.rep n d i).trans (E.coins₁.enc i)) (ch.inputs i, c₁ i) := rfl
  rw [hst, S.eval_choosePrefixWord_eq E W₂ f₂ hComp I E.stepsPPT j hj n d]
  simp only [pmf_norm, PartyEncoding.encAll, PartyEncoding.encCoalition,
    Function.Embedding.coeFn_mk, encDPi_apply, Finset.restrict_def]
  rfl

private theorem isPPT_composeRoundEnvToSubEnv_guess (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    IsPPTOn (encGuessInput (E.subEncoding (S.sc₁.nthOp j hj))) encBool
      (fun y => (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j hj).guess
        y.secParam y.desc y.state (y.views, y.outputs)) := by
  let J := S.sc₁.nthSubCoalition I j hj
  let Es := E.subEncoding (S.sc₁.nthOp j hj)
  have _ := encGuessInput_secParam_polyTime (I := J) Es .id'
  have _ := encGuessInput_desc_polyTime (I := J) Es .id'
  have _ := encGuessInput_state_polyTime (I := J) Es .id'
  have _ := encGuessInput_views_polyTime (I := J) Es .id'
  have _ := encGuessInput_outputs_polyTime (I := J) Es .id'
  have _ := decRoundSavedState.computableInPolyTime
  have _ := decodePiBits_polyTime (Fin m)
  have _ := deliverOracleStateWord_polyTime (S.sc₁.nthParties j hj)
  have _ := wrapPrefixWord_polyTime I S.sc₁ j hj
  have _ := prependSubViewWord_polyTime (S.sc₁.nthParties j hj) I
  have _ := isPPTOn_kernelSuffixWord I (S.idealFuncWord E W₂ f₂ hComp)
    (S.subSimWord E S₂) (S.isPPTOn_idealFuncWord E W₂ f₂ hComp)
    (S.isPPTOn_subSimWord E S₂) (E.stepsPPT.nthSuffix j hj).witness
  have _ := isPPTOn_pptBoolExt hZ.guess
  change IsPPTOn (encGuessInput Es) encBool fun _ => do
    let _ ← kernelSuffixWord I (S.idealFuncWord E W₂ f₂ hComp) (S.subSimWord E S₂)
      (E.stepsPPT.nthSuffix j hj).witness _
    pptBoolExt hZ.guess _
  realize_ppt

/-- **`composeRoundEnvToSubEnv` is uniform strict PPT** for `E.subEncoding (S.sc₁.nthOp j hj)`. -/
theorem isPPT_composeRoundEnvToSubEnv (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j hj).IsPPT
      (E.subEncoding (S.sc₁.nthOp j hj)) where
  choose := S.isPPT_composeRoundEnvToSubEnv_choose E W₂ f₂ S₂ I hComp Z hZ j hj
  guess := S.isPPT_composeRoundEnvToSubEnv_guess E W₂ f₂ S₂ I hComp Z hZ j hj

private theorem eval_composeRoundEnvToSubEnv_eq_hybrid (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hS₂ : S.PartialSubSimIsPPT E I S.sc₁ S₂)
    (hComp : S.ComponentsPPT E W₂ f₂)
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) (setup : ℕ → PMF S.Desc) (n : ℕ)
    (μ κ : (d : S.Desc) → (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      ((s : Fin (S.arity op)) → S.Query n d op s) →
      PMF (((s : J) → PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s) ×
        ((s : Fin (S.arity op)) → S.Answer n d op s)))
    (hμ : ∀ (d : S.Desc) (k : ℕ) (hk : k < S.sc₁.oracleRounds)
        (q : (s : Fin (S.arity (S.sc₁.nthOp k hk))) → S.Query n d (S.sc₁.nthOp k hk) s),
      μ d (S.sc₁.nthOp k hk) (S.sc₁.nthSubCoalition I k hk) q =
        ProbComp.eval (idealJoint (f₂ (S.sc₁.nthOp k hk) n d) (S.sc₁.nthSubCoalition I k hk)
          ((S₂ (S.sc₁.nthOp k hk) (S.sc₁.nthSubCoalition I k hk)).get (hS₂.isSome k hk) n d) q)) :
    ((setup n).bind fun d =>
        (ProbComp.eval
          ((S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j hj).choose n d)).bind
          fun ch => (κ d (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj) ch.inputs).bind fun r =>
            ProbComp.eval ((S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j hj).guess
              n d ch.state r)) =
      (setup n).bind fun d =>
        (ProbComp.eval (Z.choose n d)).bind fun ch =>
          (ProbComp.eval (OracleComp.pi (S.outer n d).sampleCoins)).bind fun c₁ =>
            (hybridKernelRunAt (μ d) (fun op J q => (S.sub op n d).realJoint (W₂ n d) J q) (κ d)
              I (S.outer n d).steps j (fun i => (ch.inputs i, c₁ i))).bind fun res =>
              ProbComp.eval (Z.guess n d ch.state
                (fun i : I => ⟨ch.inputs i.val, (c₁ i.val, (res.1 i).1), (res.1 i).2⟩, res.2)) := by
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  simp only [composeRoundEnvToSubEnv, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ch => congrArg (PMF.bind _) (funext fun c₁ => ?_))
  have hdec (stW : Fin m → List Bool) (prefW : List Bool) := decRoundSavedState.decode_enc
    ⟨ch.state, E.input.encCoalition n d I (I.restrict ch.inputs),
     E.coins₁.encCoalition n d I (I.restrict c₁), encPi encBits stW, prefW⟩
  simp only [hdec, decodePiBits_encPi]
  let DW : ((i : I) → List Bool) × (Fin m → List Bool) → ProbComp Bool := fun p =>
    pptBoolExt hZ.guess
      (encProd encUnary (encProd E.desc (encProd encBits (encProd encBits encBits)))
        (n, d, ch.state, buildViewsWord I (E.input.encCoalition n d I (I.restrict ch.inputs))
          (E.coins₁.encCoalition n d I (I.restrict c₁)) p.1, encPi encBits p.2))
  refine (S.eval_choosePrefix_eq E W₂ f₂ S₂ I hComp E.stepsPPT hS₂ j hj n d (μ d) (κ d) (hμ d)
    (fun i => (ch.inputs i, c₁ i)) DW).trans ?_
  refine congrArg (PMF.bind _) (funext fun res => ?_)
  dsimp only [DW]
  rw [← encAll_eq_encPi E.output,
    ← S.encGuessInput_composed_eq E I n d ch.state ch.inputs (I.restrict c₁) res.1 res.2,
    eval_pptBoolExt hZ.guess]
  rfl

/-- **Exact game equality linking `composeRoundEnvToSubEnv` to `composeRoundEnv`.**
For every security parameter `n`, setup law `setup`, and subprotocol kernel family `κ` (covering
both the real execution `(S.sub op n d).realJoint (W₂ n d)` and the ideal joint distribution
`ProbComp.eval (idealJoint (f₂ op n d) J (S₂ op J n d) q)`), the game of
`composeRoundEnvToSubEnv … (fun op J => some (S₂ op J)) … j hj` on `κ` equals
`composeRoundEnv … j` followed by `roundGame (κ d)`. -/
theorem eval_composeRoundEnvToSubEnv_eq (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : S.SubSimulators) (I : Finset (Fin m))
    (hS₂ : S.SubSimulatorsIsPPT E I S₂) (hComp : S.ComponentsPPT E W₂ f₂)
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) (setup : ℕ → PMF S.Desc) (n : ℕ)
    (κ : (d : S.Desc) → (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      ((s : Fin (S.arity op)) → S.Query n d op s) →
      PMF (((s : J) → PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s) ×
        ((s : Fin (S.arity op)) → S.Answer n d op s))) :
    ((setup n).bind fun d =>
        (ProbComp.eval
          ((S.composeRoundEnvToSubEnv E W₂ f₂ (fun op J => some (S₂ op J)) I hComp Z hZ j
            hj).choose n d)).bind
          fun ch => (κ d (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj) ch.inputs).bind fun r =>
            ProbComp.eval ((S.composeRoundEnvToSubEnv E W₂ f₂ (fun op J => some (S₂ op J)) I
              hComp Z hZ j hj).guess n d ch.state r)) =
      (setup n).bind fun d =>
        (ProbComp.eval (Z.choose n d)).bind fun ch =>
          (composeRoundEnv (S.outer n d) (S.idealWorld f₂ n d) (W₂ n d) (fun op => S.sub op n d)
            (fun op J => S₂ op J n d) I ch.inputs (Z.guess n d ch.state) j).bind
            (roundGame (κ d)) := by
  refine (S.eval_composeRoundEnvToSubEnv_eq_hybrid E W₂ f₂ (fun op J => some (S₂ op J)) I
    (S.partialSubSimIsPPT_some E I hS₂) hComp Z hZ j hj setup n
    (fun d op J q => ProbComp.eval (idealJoint (f₂ op n d) J (S₂ op J n d) q)) κ
    (fun _ _ _ _ => rfl)).trans ?_
  refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun ch => ?_))
  simp only [composeRoundEnv, PMF.bind_bind]
  exact congrArg (PMF.bind _) (funext fun c₁ =>
    (roundEnv_bind_roundGame_eq_hybridKernelRunAt (S.idealWorld f₂ n d) (fun op J => S₂ op J n d)
      (fun op J q => (S.sub op n d).realJoint (W₂ n d) J q) (κ d) I (S.outer n d).steps j
      (fun i => (ch.inputs i, c₁ i)) _).symm)

end WordMachinery

/-! ### Part 8: Asymptotic semi-honest composition theorem -/

private theorem advantage_compose_opt (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f : FunctionalityFamily S.outerFamily)
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (setup : ℕ → PMF S.Desc) (I : Finset (Fin m))
    (hComp : S.ComponentsPPT E W₂ f₂)
    (S₁ : SimulatorFamily S.outerFamily I)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (hS₂ : S.PartialSubSimIsPPT E I S.sc₁ S₂)
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding) (n : ℕ) :
    Game.advantage (S.composedFamily.realGame W₂ setup I Z n)
      (S.composedFamily.idealGame f setup I (S.composeSimFamilyOpt I S₁ S₂ hS₂.isSome) Z n) ≤
    Game.advantage (S.outerFamily.realGame (S.idealWorld f₂) setup I
        (S.composeEnvToOuterEnv E I S₂ Z hZ) n)
      (S.outerFamily.idealGame f setup I S₁ (S.composeEnvToOuterEnv E I S₂ Z hZ) n) +
    ∑ j : Fin S.sc₁.oracleRounds,
      Game.advantage
        ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).realGame W₂ setup
          (S.sc₁.nthSubCoalition I j.val j.isLt)
          (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt) n)
        ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).idealGame (f₂ (S.sc₁.nthOp j.val j.isLt)) setup
          (S.sc₁.nthSubCoalition I j.val j.isLt)
          ((S₂ (S.sc₁.nthOp j.val j.isLt) (S.sc₁.nthSubCoalition I j.val j.isLt)).get
            (hS₂.isSome j.val j.isLt))
          (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt) n) := by
  let μ_ideal (d : S.Desc) (op : S.Op) (J : Finset (Fin (S.arity op))) q :=
    match S₂ op J with
    | some sim => ProbComp.eval (idealJoint (f₂ op n d) J (sim n d) q)
    | none => (S.sub op n d).realJoint (W₂ n d) J q
  have hμ (d : S.Desc) (k : ℕ) (hk : k < S.sc₁.oracleRounds) q :
      μ_ideal d (S.sc₁.nthOp k hk) (S.sc₁.nthSubCoalition I k hk) q =
        ProbComp.eval (idealJoint (f₂ (S.sc₁.nthOp k hk) n d) (S.sc₁.nthSubCoalition I k hk)
          ((S₂ (S.sc₁.nthOp k hk) (S.sc₁.nthSubCoalition I k hk)).get (hS₂.isSome k hk) n d)
          q) := by
    rcases hS₂ k hk with ⟨sim, hsim, _⟩
    rw [option_get_eq hsim]
    simp only [μ_ideal, hsim]
  let hyb (j : ℕ) : Game := (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
    (ProbComp.eval (OracleComp.pi (S.outer n d).sampleCoins)).bind fun c₁ =>
      (hybridKernelRunAt (μ_ideal d) (fun op J q => (S.sub op n d).realJoint (W₂ n d) J q)
        (μ_ideal d) I (S.outer n d).steps j (fun i => (ch.inputs i, c₁ i))).bind fun res =>
        ProbComp.eval (Z.guess n d ch.state
          (fun i : I => ⟨ch.inputs i.val, (c₁ i.val, (res.1 i).1), (res.1 i).2⟩, res.2))
  have h0 : hyb 0 = S.outerFamily.realGame (S.idealWorld f₂) setup I
      (S.composeEnvToOuterEnv E I S₂ Z hZ) n := by
    simp only [ProtocolFamily.realGame, PMF.monad_bind_eq_bind]
    rw [S.eval_composeEnvToOuterEnv_eq_opt E I S₂ hS₂ Z hZ setup n]
    refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun ch => ?_))
    simp only [hybridKernelRunAt_zero, Protocol.realJoint, Protocol.evalWith_eq,
      Protocol.outputOfView, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun c₁ => by
      rw [← S.evalWith_bind_expandSimStepsOpt_eq_kernelRun (S.idealWorld f₂ n d) S₂ I hS₂.isSome
        (μ_ideal d) (hμ d) (S.outer n d).steps (fun i => (ch.inputs i, c₁ i))]
      simp only [pmf_norm, Finset.restrict_def, Prod.map_apply, id_eq])
  have hN : hyb S.sc₁.oracleRounds = S.composedFamily.realGame W₂ setup I Z n :=
    congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun ch => by
      simp only [PMF.monad_bind_eq_bind, composedFamily,
        Protocol.realJoint_compose_eq_kernelRun, pmf_norm]
      exact congrArg (PMF.bind _) (funext fun c₁ => by
        rw [hybridKernelRunAt_of_oracleRounds_le _ _ _ _ _ (S.sc₁.oracleRounds_atParam n d).le])))
  have hideal : S.composedFamily.idealGame f setup I
        (S.composeSimFamilyOpt I S₁ S₂ hS₂.isSome) Z n =
      S.outerFamily.idealGame f setup I S₁ (S.composeEnvToOuterEnv E I S₂ Z hZ) n := by
    simp only [ProtocolFamily.idealGame, PMF.monad_bind_eq_bind]
    rw [S.eval_composeEnvToOuterEnv_eq_opt E I S₂ hS₂ Z hZ setup n
      (fun d x => ProbComp.eval (idealJoint (f n d) I (S₁ n d) x))]
    exact congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun ch => by
      simp only [composeSimFamilyOpt, idealJoint, pmf_norm, Finset.restrict_def]))
  rw [hideal, ← hN, add_comm]
  game_trans [hyb 0]
  · exact (Game.advantage_comm _ _).trans_le (Game.advantage_hybrid_le_sum hyb S.sc₁.oracleRounds)
  · exact le_of_eq (congrArg (Game.advantage · _) h0)
  · refine add_le_add (le_of_eq ((Fin.sum_univ_eq_sum_range _ _).symm.trans
      (Finset.sum_congr rfl fun j _ => ?_))) le_rfl
    rw [Game.advantage_comm]
    simp only [ProtocolFamily.idealGame, ProtocolFamily.realGame, PMF.monad_bind_eq_bind]
    congr 1
    · exact (congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun ch =>
        congrArg (PMF.bind _) (funext fun c₁ => by rw [hybridKernelRunAt_succ])))).trans
        (S.eval_composeRoundEnvToSubEnv_eq_hybrid E W₂ f₂ S₂ I hS₂ hComp Z hZ j.val j.isLt
          setup n μ_ideal (fun d op J q => (S.sub op n d).realJoint (W₂ n d) J q) hμ).symm
    · exact (S.eval_composeRoundEnvToSubEnv_eq_hybrid E W₂ f₂ S₂ I hS₂ hComp Z hZ j.val j.isLt
        setup n μ_ideal μ_ideal hμ).symm.trans
        (congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun ch => by
          rw [hμ d j.val j.isLt ch.inputs])))

/-- **Concrete per-security-parameter hybrid bound** for `S.composedFamily`: the advantage of `Z`
between the real and ideal composed games at security parameter `n` is bounded by the advantage of
`composeEnvToOuterEnv` on `S.outerFamily` plus the sum over oracle rounds `j` of the advantage of
`composeRoundEnvToSubEnv … j` on `S.subFamily (S.sc₁.nthOp j hj)`. -/
theorem advantage_compose_le_add_sum_subEnv (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f : FunctionalityFamily S.outerFamily)
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (setup : ℕ → PMF S.Desc) (I : Finset (Fin m))
    (hComp : S.ComponentsPPT E W₂ f₂)
    (S₁ : SimulatorFamily S.outerFamily I) (S₂ : S.SubSimulators)
    (hS₂ : S.SubSimulatorsIsPPT E I S₂)
    (Z : Environment S.composedFamily I) (hZ : Z.IsPPT E.composedEncoding) (n : ℕ) :
    Game.advantage (S.composedFamily.realGame W₂ setup I Z n)
      (S.composedFamily.idealGame f setup I (S.composeSimFamily I S₁ S₂) Z n) ≤
    Game.advantage (S.outerFamily.realGame (S.idealWorld f₂) setup I
        (S.composeEnvToOuterEnv E I (fun op J => some (S₂ op J)) Z hZ) n)
      (S.outerFamily.idealGame f setup I S₁
        (S.composeEnvToOuterEnv E I (fun op J => some (S₂ op J)) Z hZ) n) +
    ∑ j : Fin S.sc₁.oracleRounds,
      Game.advantage
        ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).realGame W₂ setup
          (S.sc₁.nthSubCoalition I j.val j.isLt)
          (S.composeRoundEnvToSubEnv E W₂ f₂ (fun op J => some (S₂ op J)) I hComp Z hZ j.val
            j.isLt) n)
        ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).idealGame (f₂ (S.sc₁.nthOp j.val j.isLt)) setup
          (S.sc₁.nthSubCoalition I j.val j.isLt)
          (S₂ (S.sc₁.nthOp j.val j.isLt) (S.sc₁.nthSubCoalition I j.val j.isLt))
          (S.composeRoundEnvToSubEnv E W₂ f₂ (fun op J => some (S₂ op J)) I hComp Z hZ j.val
            j.isLt) n) := by
  simpa only [composeSimFamilyOpt_some, Option.get_some] using
    S.advantage_compose_opt E W₂ f f₂ setup I hComp S₁ (fun op J => some (S₂ op J))
      (S.partialSubSimIsPPT_some E I hS₂) Z hZ n

end CompositionSystem

/-- Step toward [Goldreich2004], Section 7.5.2.1, Theorem 7.5.7 (pp. 702–703; locator inherited from
`Composition.lean`, not re-verified against the print copy here), not the full theorem (#6045):
fixes the outer round skeleton (`ScheduleFamily`), uses uniform strict-PPT two-stage environments
(`ProtocolFamily.SemiHonestSecure`), and takes explicit honest-component PPT witnesses
(`CompositionSystem.ComponentsPPT`).

**Asymptotic semi-honest composition theorem for fixed-shape outer schedules.** If `S.outerFamily`
is semi-honest secure in the ideal world of `f₂` realizing `f`, every subprotocol invoked at an
oracle round `j` of `S.sc₁` is semi-honest secure in `W₂` realizing `f₂ (S.sc₁.nthOp j hj)` for its
induced corrupted sub-coalition `S.sc₁.nthSubCoalition I j hj`, and the honest components are
uniform strict PPT, then `S.composedFamily` is semi-honest secure in `W₂` realizing `f` for
`E.composedEncoding`. -/
theorem ProtocolFamily.SemiHonestSecure.compose {m : ℕ} (S : CompositionSystem m)
    (E : S.Encoding) (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f : FunctionalityFamily S.outerFamily)
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (setup : ℕ → PMF S.Desc) (I : Finset (Fin m))
    (hComp : S.ComponentsPPT E W₂ f₂)
    (hOuter : S.outerFamily.SemiHonestSecure (S.idealWorld f₂) f setup I E.outerEncoding)
    (hSub : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      (S.subFamily (S.sc₁.nthOp j hj)).SemiHonestSecure W₂ (f₂ (S.sc₁.nthOp j hj)) setup
        (S.sc₁.nthSubCoalition I j hj) (E.subEncoding (S.sc₁.nthOp j hj))) :
    S.composedFamily.SemiHonestSecure W₂ f setup I E.composedEncoding := by
  obtain ⟨S₁, hS₁, hOuterInd⟩ := hOuter
  let Occ (op : S.Op) (J : Finset (Fin (S.arity op))) : Prop :=
    ∃ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      S.sc₁.nthOp j hj = op ∧ HEq (S.sc₁.nthSubCoalition I j hj) J
  have hOccSec : ∀ (op : S.Op) (J : Finset (Fin (S.arity op))), Occ op J →
      (S.subFamily op).SemiHonestSecure W₂ (f₂ op) setup J (E.subEncoding op) := by
    rintro op J ⟨j, hj, rfl, hJ⟩
    cases eq_of_heq hJ
    exact hSub j hj
  let S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J) :=
    open Classical in
    fun op J => if h : Occ op J then some (Classical.choose (hOccSec op J h)) else none
  have hS₂At (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
      S₂ (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj) =
        some (Classical.choose (hOccSec _ _ ⟨j, hj, rfl, HEq.rfl⟩)) := by
    classical exact dite_eq_left ⟨j, hj, rfl, HEq.rfl⟩
  have hS₂PPT : S.PartialSubSimIsPPT E I S.sc₁ S₂ := fun j hj =>
    ⟨Classical.choose (hOccSec _ _ ⟨j, hj, rfl, HEq.rfl⟩), hS₂At j hj,
      (Classical.choose_spec (hOccSec _ _ ⟨j, hj, rfl, HEq.rfl⟩)).1⟩
  refine ⟨S.composeSimFamilyOpt I S₁ S₂ hS₂PPT.isSome,
    S.isPPT_composeSimFamilyOpt E I hS₁ hS₂PPT, ?_⟩
  intro Z hZ
  have _ := hOuterInd (S.composeEnvToOuterEnv E I S₂ Z hZ)
    (S.isPPT_composeEnvToOuterEnv E I S₂ Z hZ)
  have _ : Negligible fun n => ∑ j : Fin S.sc₁.oracleRounds,
      Game.advantage
        ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).realGame W₂ setup
          (S.sc₁.nthSubCoalition I j.val j.isLt)
          (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt) n)
        ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).idealGame (f₂ (S.sc₁.nthOp j.val j.isLt)) setup
          (S.sc₁.nthSubCoalition I j.val j.isLt)
          ((S₂ (S.sc₁.nthOp j.val j.isLt) (S.sc₁.nthSubCoalition I j.val j.isLt)).get
            (hS₂PPT.isSome j.val j.isLt))
          (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt) n) := by
    have h := Negligible.sum (Finset.univ : Finset (Fin S.sc₁.oracleRounds))
      (ε := fun (j : Fin S.sc₁.oracleRounds) (n : ℕ) =>
        Game.advantage
          ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).realGame W₂ setup
            (S.sc₁.nthSubCoalition I j.val j.isLt)
            (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt) n)
          ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).idealGame (f₂ (S.sc₁.nthOp j.val j.isLt))
            setup (S.sc₁.nthSubCoalition I j.val j.isLt)
            ((S₂ (S.sc₁.nthOp j.val j.isLt) (S.sc₁.nthSubCoalition I j.val j.isLt)).get
              (hS₂PPT.isSome j.val j.isLt))
            (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt) n))
      fun j _ => by
        rw [CompositionSystem.option_get_eq (hS₂At j.val j.isLt)]
        exact (Classical.choose_spec (hOccSec _ _ ⟨j.val, j.isLt, rfl, HEq.rfl⟩)).2
          (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt)
          (S.isPPT_composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt)
    exact h.congr' (Filter.Eventually.of_forall fun n => Finset.sum_apply n _ _)
  negligible using
    S.advantage_compose_opt E W₂ f f₂ setup I hComp S₁ S₂ hS₂PPT Z hZ

end Cslib.Crypto.Protocols.MPC
