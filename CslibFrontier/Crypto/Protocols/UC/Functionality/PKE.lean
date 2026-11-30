/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.WordInterface

/-!
# Ideal UC Public-Key Encryption Functionality

This module defines `fpke`, a `cslib-frontier` single-session, pull-port variant of the plain
(unauthenticated) ideal two-party public-key encryption functionality $\mathcal{F}_{\mathrm{pke}}$,
together with its total binary word-port codecs for `Cslib.Crypto.Protocols.UC.Computational`. The
UC framework and delayed-output conventions follow [Canetti2020] (Section 7.2, p. 28:74), which
points elsewhere for encryption; for the closest plain-$\mathcal{F}_{\mathrm{pke}}$ source
comparison, see Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security
Analysis* (J. Cryptol. 24(1), 2011; full manuscript Appendix B.2, Figure 14). No equivalence or
negligible-gap theorem between `fpke` and Canetti–Herzog Figure 14 is proved here.

Party `0 : Fin 2` is the decryptor (key owner) and party `1 : Fin 2` is the encryptor. Party `1`
supplies its own target public key on every request (there is no authenticated public-key
directory). Because `Cslib.Crypto.Protocols.UC.Execution` is pull-based
(`IdealFunctionality.onInput` returns synchronously without activating the simulator), both `fpke`
and `pkeProtocol` use pull-based delayed output delivery: party `0` submits `PKEInput.keyGen` or
`PKEInput.decrypt c` and reads delivered outputs via `PKEInput.poll`, while party `1` submits
`PKEInput.encrypt pk m` and reads ciphertexts via `PKEInput.poll`. Each role has one pending slot
(new inputs while pending are ignored), `poll` is nonconsuming, and later deliveries replace the
previous ready output. Invalid messages (`validMsg κ m = false`) are ignored rather than returning
an error (unlike Figure 14). This keeps `fpke` scheme-independent, parameterized only by message
validity `validMsg` and leakage function `dummy`. Static corruptions (`0 ∈ C`) are captured in
`PKEState.decryptorCorrupt` at `init κ C`.

## Observable differences from Canetti–Herzog (Appendix B.2, Figure 14)

* **First-write-wins collision rule**: if the backdoor delivers the same ciphertext `c` for two
  distinct honest-key encryptions, `fpke` retains and returns the first plaintext via
  `insertTableIfAbsent` (unlike Canetti–Herzog Figure 14, which outputs an ambiguity error when
  multiple distinct messages correspond to `c`).
* **Recording conditions and current-key predicates**: `fpke` records `(c, m)` in `table` only for
  encryptions under an honest owner (`0 ∉ C`) matching the currently registered public key
  (`s.pk == some pk'`), whereas Figure 14 records `(m, c)` for every valid encryption. Before key
  registration, on a wrong key, or for a corrupt owner (`0 ∈ C`), `readPending1` reveals `(pk', m)`
  and nothing is recorded in `table`. Under an honest owner and matching registered key,
  `readPending1` reveals `(pk', dummy s.secParam m)`. These predicates inspect the *current* `s.pk`
  at read and delivery time rather than freezing a classification on submission (an arbitrary
  backdoor may read a pending message before registration and deliver its ciphertext after
  registering a matching key). Generic `fpke validMsg dummy` makes no length-only leakage promise;
  `fpkeWord` specializes `validMsg` to accept all bit strings and `dummy` to leak only `m.length`.
* **Per-request backdoor powers**: the backdoor answers individual pending requests
  (`deliverKeyGen`, `deliverEncrypt`, `deliverDecrypt`) rather than registering fixed formal
  encryption and decryption algorithms once. For an honest owner's recorded ciphertext,
  `readPending0` returns `decryptRecorded` (hiding both ciphertext and plaintext), `deliverDecrypt`
  ignores its supplied answer, and `poll` defers table lookup via `PKEReady0.decryptTable c` (so
  `onBackdoor .deliverDecrypt` has `O(1)` state growth beyond the pending ciphertext). On
  unrecorded decryption misses (or when `0 ∈ C`), the backdoor sees `c` and may supply an arbitrary
  answer (`none` or `some m`, not forced to match across repeated calls), whereas the canonical
  simulator `pkeSim` decrypts misses with its saved secret key. The zero call budget below counts
  deterministic oracle calls, not constant running time for `table` lookup.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PKEInput`, `Cslib.Crypto.Protocols.UC.PKEOutput`,
  `Cslib.Crypto.Protocols.UC.PKENetQ`, `Cslib.Crypto.Protocols.UC.PKEPending0`,
  `Cslib.Crypto.Protocols.UC.PKEReady0`, `Cslib.Crypto.Protocols.UC.PKEBackPending0`,
  `Cslib.Crypto.Protocols.UC.PKEBackQ`, `Cslib.Crypto.Protocols.UC.PKEBackR`,
  `Cslib.Crypto.Protocols.UC.PKEState`: typed interface and state of `fpke`.
* `Cslib.Crypto.Protocols.UC.insertTableIfAbsent`: first-write-wins ciphertext-table insertion.
* `Cslib.Crypto.Protocols.UC.fpke`, `Cslib.Crypto.Protocols.UC.fpkeWord`: scheme-independent ideal
  public-key encryption functionality and its bit-string specialization.
* `Cslib.Crypto.Protocols.UC.pkeInputPort`, `Cslib.Crypto.Protocols.UC.pkePartyPort`,
  `Cslib.Crypto.Protocols.UC.pkeNetPort`, `Cslib.Crypto.Protocols.UC.pkeRealNetPort`,
  `Cslib.Crypto.Protocols.UC.pkeBackPort`, `Cslib.Crypto.Protocols.UC.pkeIdealNetPort`,
  `Cslib.Crypto.Protocols.UC.pkeExecWire`: total binary word ports and execution wire.

## Main results

* `Cslib.Crypto.Protocols.UC.lookup_insertTableIfAbsent_of_some`,
  `Cslib.Crypto.Protocols.UC.isSome_lookup_insertTableIfAbsent_self`: immutability and presence
  properties of `insertTableIfAbsent`.
* `Cslib.Crypto.Protocols.UC.fpke_isBounded`, `Cslib.Crypto.Protocols.UC.fpke_polyBounded`: zero
  oracle call budget for `fpke`.
* `Cslib.Crypto.Protocols.UC.computable_pkePartyIndex`: polynomial-time party index extraction.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74), for the UC
  framework and delayed-output conventions.
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*,
  J. Cryptol. 24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14), for the plain
  $\mathcal{F}_{\mathrm{pke}}$ comparison.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Turing.MultiTapeTM

/-! ### Interface and state types -/

/-- Party inputs to `fpke` and `pkeProtocol`: party `0` (decryptor) submits `keyGen`, `decrypt c`,
and `poll`; party `1` (encryptor) submits `encrypt pk m` and `poll`. -/
inductive PKEInput : Type
  | keyGen | encrypt (pk m : List Bool) | decrypt (c : List Bool) | poll
  deriving DecidableEq, Repr

/-- Party outputs of `fpke` and `pkeProtocol`. `plaintext none` distinguishes decryption rejection
from `plaintext (some [])` (valid decryption of the empty bit string). -/
inductive PKEOutput : Type
  | publicKey (pk : List Bool) | ciphertext (c : List Bool) | plaintext (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Network delivery-scheduling queries for `pkeProtocol` (zero leakage: reply type is `Unit`). -/
inductive PKENetQ : Type
  | deliver0 | deliver1
  deriving DecidableEq, Repr

/-- Pending request slot for decryptor `0` in `fpke`. -/
inductive PKEPending0 : Type
  | keyGen | decrypt (c : List Bool)
  deriving DecidableEq, Repr

/-- Ready output slot for decryptor `0` in `fpke`. Deferring recorded-ciphertext lookup via
`decryptTable c` keeps `onBackdoor .deliverDecrypt` state growth independent of `table`. -/
inductive PKEReady0 : Type
  | publicKey (pk : List Bool) | decryptTable (c : List Bool) | plaintext (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Backdoor view of decryptor `0`'s pending slot: `decryptRecorded` hides recorded ciphertexts
from the simulator when decryptor `0` is honest. -/
inductive PKEBackPending0 : Type
  | keyGen | decrypt (c : List Bool) | decryptRecorded
  deriving DecidableEq, Repr

/-- Backdoor queries to `fpke`. -/
inductive PKEBackQ : Type
  | readPending0 | readPending1 | deliverKeyGen (pk : List Bool)
  | deliverEncrypt (c : List Bool) | deliverDecrypt (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Backdoor replies from `fpke`. -/
inductive PKEBackR : Type
  | pending0 (p : Option PKEBackPending0) | pending1 (p : Option (List Bool × List Bool)) | ack
  deriving DecidableEq, Repr

/-- Insert `(c, m)` into `table` only if `c` has no prior recorded entry, making `table.lookup c`
immutable once present. -/
def insertTableIfAbsent (table : List (List Bool × List Bool)) (c m : List Bool) :
    List (List Bool × List Bool) :=
  if (table.lookup c).isSome then table else (c, m) :: table

/-- Existing entries in `table` are preserved by `insertTableIfAbsent`. -/
theorem lookup_insertTableIfAbsent_of_some {table : List (List Bool × List Bool)}
    {c m : List Bool} (h : table.lookup c = some m) (c' m' : List Bool) :
    (insertTableIfAbsent table c' m').lookup c = some m := by
  unfold insertTableIfAbsent
  split_ifs with hsome
  · exact h
  · have hne : (c == c') = false := by
      cases hEq : (c == c') with
      | false => rfl
      | true =>
        obtain rfl : c = c' := eq_of_beq hEq
        simp [h] at hsome
    simp [List.lookup, hne, h]

/-- After `insertTableIfAbsent table c m`, looking up `c` always returns `some _`. -/
theorem isSome_lookup_insertTableIfAbsent_self (table : List (List Bool × List Bool))
    (c m : List Bool) : ((insertTableIfAbsent table c m).lookup c).isSome = true := by
  unfold insertTableIfAbsent
  split_ifs with hsome <;> simp_all [List.lookup]

/-- Private state of `fpke`. Captures `secParam` and `decryptorCorrupt := decide ((0 : Fin 2) ∈ C)`
at `init κ C`. -/
structure PKEState : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Whether decryptor `0 : Fin 2` belongs to the static corruption set `C`. -/
  decryptorCorrupt : Bool
  /-- Delivered public key of party `0`, once key generation completes. -/
  pk : Option (List Bool) := none
  /-- Pending request submitted by decryptor `0` awaiting delivery. -/
  pending0 : Option PKEPending0 := none
  /-- Last delivered output ready for decryptor `0` to retrieve via `poll`. -/
  ready0 : Option PKEReady0 := none
  /-- Pending encryption request `(pk', m)` submitted by encryptor `1` awaiting delivery. -/
  pending1 : Option (List Bool × List Bool) := none
  /-- Last delivered output ready for encryptor `1` to retrieve via `poll`. -/
  ready1 : Option PKEOutput := none
  /-- Table mapping honest-key ciphertexts to their plaintexts (first-write-wins). -/
  table : List (List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-! ### Ideal public-key encryption functionality `fpke` -/

/-- `cslib-frontier` single-session, pull-port variant of the plain ideal two-party public-key
encryption functionality $\mathcal{F}_{\mathrm{pke}}$ (UC delayed-output conventions:
[Canetti2020], Section 7.2, p. 28:74; observable differences from Canetti–Herzog, Appendix B.2,
Figure 14 are documented in the module docstring), parameterized by `validMsg` and leakage
function `dummy`. -/
def fpke (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool) :
    IdealFunctionality 2 PKEInput PKEOutput PKEBackQ PKEBackR where
  State := PKEState
  init κ C := pure { secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C) }
  onInput i x s :=
    if i = 0 then
      match x with
      | .keyGen =>
        if s.pk.isNone && s.pending0.isNone then pure (none, { s with pending0 := some .keyGen })
        else pure (none, s)
      | .decrypt c =>
        if s.pk.isSome && s.pending0.isNone then
          pure (none, { s with pending0 := some (.decrypt c) })
        else pure (none, s)
      | .poll =>
        match s.ready0 with
        | none => pure (none, s)
        | some (.publicKey pk) => pure (some (.publicKey pk), s)
        | some (.decryptTable c) => pure (some (.plaintext (s.table.lookup c)), s)
        | some (.plaintext m?) => pure (some (.plaintext m?), s)
      | .encrypt _ _ => pure (none, s)
    else
      match x with
      | .encrypt pk' m =>
        if s.pending1.isNone && validMsg s.secParam m then
          pure (none, { s with pending1 := some (pk', m) })
        else pure (none, s)
      | .poll => pure (s.ready1, s)
      | _ => pure (none, s)
  onBackdoor q s :=
    match q with
    | .readPending0 =>
      match s.pending0 with
      | none => pure (.pending0 none, s)
      | some .keyGen => pure (.pending0 (some .keyGen), s)
      | some (.decrypt c) =>
        if !s.decryptorCorrupt && (s.table.lookup c).isSome then
          pure (.pending0 (some .decryptRecorded), s)
        else pure (.pending0 (some (.decrypt c)), s)
    | .readPending1 =>
      match s.pending1 with
      | none => pure (.pending1 none, s)
      | some (pk', m) =>
        if !s.decryptorCorrupt && s.pk == some pk' then
          pure (.pending1 (some (pk', dummy s.secParam m)), s)
        else pure (.pending1 (some (pk', m)), s)
    | .deliverKeyGen pk =>
      if s.pk.isNone && s.pending0 == some .keyGen then
        pure (.ack, { s with pk := some pk, pending0 := none, ready0 := some (.publicKey pk) })
      else pure (.ack, s)
    | .deliverEncrypt c =>
      match s.pending1 with
      | none => pure (.ack, s)
      | some (pk', m) =>
        let tbl' := if !s.decryptorCorrupt && s.pk == some pk'
                    then insertTableIfAbsent s.table c m else s.table
        pure (.ack, { s with pending1 := none, ready1 := some (.ciphertext c), table := tbl' })
    | .deliverDecrypt m? =>
      match s.pending0 with
      | some (.decrypt c) =>
        let r0' := if !s.decryptorCorrupt && (s.table.lookup c).isSome
                   then PKEReady0.decryptTable c else PKEReady0.plaintext m?
        pure (.ack, { s with pending0 := none, ready0 := some r0' })
      | _ => pure (.ack, s)

/-- Canonical bit-string `F_pke` accepting all bit strings and leaking only message length via
`List.replicate m.length false`. -/
abbrev fpkeWord : IdealFunctionality 2 PKEInput PKEOutput PKEBackQ PKEBackR :=
  fpke (fun _ _ => true) (fun _ m => List.replicate m.length false)

/-! ### Call budgets -/

/-- `fpke` is purely deterministic and makes zero oracle calls per activation. -/
theorem fpke_isBounded (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (κ : ℕ) (C : Finset (Fin 2)) : ((fpke validMsg dummy).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  change PKEState at s
  have hpure : ∀ {ι : Type} {spec : OracleSpec ι} {α : Type} (a : α),
      OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := spec) (pure a)) 0 :=
    fun a => Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure a 0)
  rcases q with ⟨i, x⟩ | q
  · fin_cases i <;> cases x <;> dsimp only [IdealFunctionality.toProtocol, fpke, StateT.run]
    · split_ifs <;> exact hpure _
    · exact hpure _
    · split_ifs <;> exact hpure _
    · rcases s.ready0 with _ | (_ | _ | _) <;> exact hpure _
    · exact hpure _
    · split_ifs <;> exact hpure _
    · exact hpure _
    · exact hpure _
  · cases q <;> dsimp only [IdealFunctionality.toProtocol, fpke, StateT.run]
    · rcases s.pending0 with _ | (_ | _) <;> dsimp only <;> (try split_ifs) <;> exact hpure _
    · rcases s.pending1 with _ | ⟨_, _⟩ <;> dsimp only <;> (try split_ifs) <;> exact hpure _
    · split_ifs <;> exact hpure _
    · rcases s.pending1 with _ | ⟨_, _⟩ <;> exact hpure _
    · rcases s.pending0 with _ | (_ | _) <;> exact hpure _

/-- `fpke` has polynomial call budget `0`. -/
theorem fpke_polyBounded (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool) :
    (fpke validMsg dummy).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fpke_isBounded validMsg dummy κ C

/-! ### Total `WordPort` codecs -/

/-- Internal total decoder for `encUnit` (exposed solely because the `@[expose]` port definitions
below reference it; local wrapper isolated for swap to `Decoder.unit`). -/
def pkeUnitDecoder : Decoder encUnit where
  decode _ := ()
  decode_enc _ := rfl
  computable := ⟨1, 0, ComputableInDegree.const ()⟩

/-- Internal transport of a `Decoder` across `e : α ≃ β` to `e.toEmbedding.trans enc` (exposed
solely because the `@[expose]` port definitions below reference it; local wrapper isolated for swap
to `Decoder.mapEquiv`). -/
def pkeDecoderOfEquiv {α β : Type} {enc : β ↪ List Bool} (e : α ≃ β) (D : Decoder enc) :
    Decoder (e.toEmbedding.trans enc) :=
  D.map e.symm e e.left_inv (fun b => congrArg enc (e.apply_symm_apply b))

/-- Equivalence presenting `PKEInput` as a sum of standard encoded types. -/
def pkeInputEquiv : PKEInput ≃ Unit ⊕ (List Bool × List Bool) ⊕ List Bool ⊕ Unit where
  toFun
    | .keyGen => .inl () | .encrypt pk m => .inr (.inl (pk, m))
    | .decrypt c => .inr (.inr (.inl c)) | .poll => .inr (.inr (.inr ()))
  invFun
    | .inl () => .keyGen | .inr (.inl (pk, m)) => .encrypt pk m
    | .inr (.inr (.inl c)) => .decrypt c | .inr (.inr (.inr ())) => .poll
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨_, _⟩ | _ | ⟨⟩ <;> rfl

/-- Equivalence presenting `PKEOutput` as a sum of standard encoded types. -/
def pkeOutputEquiv : PKEOutput ≃ List Bool ⊕ List Bool ⊕ Option (List Bool) where
  toFun
    | .publicKey pk => .inl pk | .ciphertext c => .inr (.inl c)
    | .plaintext m? => .inr (.inr m?)
  invFun
    | .inl pk => .publicKey pk | .inr (.inl c) => .ciphertext c
    | .inr (.inr m?) => .plaintext m?
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

/-- Equivalence presenting `PKENetQ` as `Bool`. -/
def pkeNetQEquiv : PKENetQ ≃ Bool where
  toFun | .deliver0 => false | .deliver1 => true
  invFun | false => .deliver0 | true => .deliver1
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Equivalence presenting `PKEBackPending0` as a sum of standard encoded types. -/
def pkeBackPending0Equiv : PKEBackPending0 ≃ Unit ⊕ List Bool ⊕ Unit where
  toFun | .keyGen => .inl () | .decrypt c => .inr (.inl c) | .decryptRecorded => .inr (.inr ())
  invFun | .inl () => .keyGen | .inr (.inl c) => .decrypt c | .inr (.inr ()) => .decryptRecorded
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | _ | ⟨⟩ <;> rfl

/-- Equivalence presenting `PKEBackQ` as a sum of standard encoded types. -/
def pkeBackQEquiv : PKEBackQ ≃ Unit ⊕ Unit ⊕ List Bool ⊕ List Bool ⊕ Option (List Bool) where
  toFun
    | .readPending0 => .inl () | .readPending1 => .inr (.inl ())
    | .deliverKeyGen pk => .inr (.inr (.inl pk))
    | .deliverEncrypt c => .inr (.inr (.inr (.inl c)))
    | .deliverDecrypt m? => .inr (.inr (.inr (.inr m?)))
  invFun
    | .inl () => .readPending0 | .inr (.inl ()) => .readPending1
    | .inr (.inr (.inl pk)) => .deliverKeyGen pk
    | .inr (.inr (.inr (.inl c))) => .deliverEncrypt c
    | .inr (.inr (.inr (.inr m?))) => .deliverDecrypt m?
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | _ | _ | _ <;> rfl

/-- Equivalence presenting `PKEBackR` as a sum of standard encoded types. -/
def pkeBackREquiv : PKEBackR ≃ Option PKEBackPending0 ⊕ Option (List Bool × List Bool) ⊕ Unit where
  toFun | .pending0 p => .inl p | .pending1 p => .inr (.inl p) | .ack => .inr (.inr ())
  invFun | .inl p => .pending0 p | .inr (.inl p) => .pending1 p | .inr (.inr ()) => .ack
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | ⟨⟩ <;> rfl

/-- Total binary word port for individual `PKEInput` / `PKEOutput` messages. -/
def pkeInputPort : WordPort PKEInput PKEOutput :=
  let encIn := encSum encUnit (encSum (encPair encBits encBits) (encSum encBits encUnit))
  let decIn := Decoder.sum pkeUnitDecoder
    (Decoder.sum (Decoder.pair Decoder.bits Decoder.bits)
      (Decoder.sum Decoder.bits pkeUnitDecoder))
  let encOut := encSum encBits (encSum encBits (encOption encBits))
  let decOut := Decoder.sum Decoder.bits (Decoder.sum Decoder.bits (Decoder.option Decoder.bits))
  { query := pkeInputEquiv.toEmbedding.trans encIn
    queryDecoder := pkeDecoderOfEquiv pkeInputEquiv decIn
    reply := pkeOutputEquiv.toEmbedding.trans encOut
    replyDecoder := pkeDecoderOfEquiv pkeOutputEquiv decOut }

/-- Total binary word port for two-party `PKEInput` / `Option PKEOutput` party ports. -/
def pkePartyPort : WordPort (Fin 2 × PKEInput) (Option PKEOutput) :=
  WordPort.party pkeInputPort

/-- Total binary word port for `pkeProtocol`'s delivery-scheduling network queries. -/
def pkeNetPort : WordPort PKENetQ Unit where
  query := pkeNetQEquiv.toEmbedding.trans encBool
  queryDecoder := pkeDecoderOfEquiv pkeNetQEquiv Decoder.bool
  reply := encUnit
  replyDecoder := pkeUnitDecoder

/-- Routed real network word port combining corrupted party inputs and delivery queries. -/
def pkeRealNetPort : WordPort (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) :=
  WordPort.sum pkePartyPort pkeNetPort

/-- Total binary word port for `fpke`'s backdoor interface. -/
def pkeBackPort : WordPort PKEBackQ PKEBackR :=
  let encP0 := pkeBackPending0Equiv.toEmbedding.trans (encSum encUnit (encSum encBits encUnit))
  let decP0 := pkeDecoderOfEquiv pkeBackPending0Equiv
    (Decoder.sum pkeUnitDecoder (Decoder.sum Decoder.bits pkeUnitDecoder))
  let encQ := encSum encUnit (encSum encUnit
    (encSum encBits (encSum encBits (encOption encBits))))
  let decQ := Decoder.sum pkeUnitDecoder (Decoder.sum pkeUnitDecoder
    (Decoder.sum Decoder.bits (Decoder.sum Decoder.bits (Decoder.option Decoder.bits))))
  let encR := encSum (encOption encP0) (encSum (encOption (encPair encBits encBits)) encUnit)
  let decR := Decoder.sum (Decoder.option decP0)
    (Decoder.sum (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)) pkeUnitDecoder)
  { query := pkeBackQEquiv.toEmbedding.trans encQ
    queryDecoder := pkeDecoderOfEquiv pkeBackQEquiv decQ
    reply := pkeBackREquiv.toEmbedding.trans encR
    replyDecoder := pkeDecoderOfEquiv pkeBackREquiv decR }

/-- Routed ideal network word port combining corrupted party inputs and `fpke` backdoor queries. -/
def pkeIdealNetPort : WordPort (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR) :=
  WordPort.sum pkePartyPort pkeBackPort

/-- Word execution interface for environments interacting with `pkeProtocol` and its dummy
adversary. -/
def pkeExecWire : WordInterface (execSpec 2 PKEInput PKEOutput
    (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) :=
  WordInterface.exec pkePartyPort pkeRealNetPort

/-- `pkePartyPort` exposes the decoded party index in polynomial time (for
`Computational.innerTester_ppt_of_cuts`). -/
theorem computable_pkePartyIndex :
    ComputableInPolyTime (fun w => (pkePartyPort.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)) :=
  WordPort.computable_partyIndex (n := 2) pkeInputPort

end Cslib.Crypto.Protocols.UC
