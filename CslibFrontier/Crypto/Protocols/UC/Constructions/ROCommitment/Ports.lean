/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Tactic.EncLen

/-!
# Certified Binary Word Ports for UC Random-Oracle Commitment

Definitions and word-length interface bounds for total, polynomial-time-decodable `WordPort`
presentations of `froDyadic` and `roCommitProtocol` (`roCommitHybrid` over `froDyadic`) in the
static-corruption, two-party, single-session, pull-based word model (#8377, #5293; not ITM UC
[Canetti2020]).

The `fcom` party, backdoor, and routed ideal-network ports (`fcomPartyPort`, `fcomBackPort`,
`fcomIdealNetPort`, and `length_fcomPartyPort_reply_le`) come from
`CslibFrontier/Crypto/Protocols/UC/Functionality/Commitment.lean`, matching `coinTossRealNetPort`.
Digests and salts use binary `encNat` / `Decoder.nat`. The module also provides word-length
interface lemmas for `encROCommitQuery` and incoming `roCommitRealNetPort` requests used to charge
cache and state growth in `ROCommitment.SimStep`, `ROCommitment.Certificates`, and
`ROCommitment.Realize`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encROCommitQuery`: binary encoding of `(b, r) : ROCommitQuery` as a
  framed bit followed by `encNat r`.
* `Cslib.Crypto.Protocols.UC.ROCommitNetQ.equivSum`: bijective payload representation for the
  unrouted commitment channel queries.
* `Cslib.Crypto.Protocols.UC.roQueryPort`, `Cslib.Crypto.Protocols.UC.roPartyPort`,
  `Cslib.Crypto.Protocols.UC.roIdealNetPort`: certified word ports for `froDyadic`.
* `Cslib.Crypto.Protocols.UC.roCommitRawNetPort`, `Cslib.Crypto.Protocols.UC.roCommitFullNetPort`,
  `Cslib.Crypto.Protocols.UC.roCommitRealNetPort`: certified network word ports for
  `roCommitProtocol`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-- Corruption-routed ideal network query type for `fcom`. -/
abbrev ComIdealNetQ : Type := RoutedNetQ 2 CommitmentInput CommitmentBackdoor

/-- Corruption-routed ideal network reply type for `fcom`. -/
abbrev ComIdealNetR : Type := RoutedNetR CommitmentOutput (Option CommitmentOutput)

/-- Corruption-routed real network query type for `roCommitProtocol`. -/
abbrev ROCommitRoutedQ : Type := RoutedNetQ 2 CommitmentInput ROCommitFullNetQ

/-- Corruption-routed real network reply type for `roCommitProtocol`. -/
abbrev ROCommitRoutedR : Type := RoutedNetR CommitmentOutput ROCommitFullNetR

/-- Binary encoding of a random-oracle commitment query `(b, r) : Bool × ℕ`.

Wire layout: the framed bit `delimit [b] = [true, b, false]` followed immediately by the binary
natural number `encNat r`, i.e. `(b, r) ↦ true :: b :: false :: encNat r`. -/
abbrev encROCommitQuery : ROCommitQuery ↪ List Bool := encProd encBool encNat

/-- Bijective payload representation of `ROCommitNetQ` as `Bool ⊕ (ℕ ⊕ ROCommitQuery)`. -/
@[expose] def ROCommitNetQ.equivSum : ROCommitNetQ ≃ Bool ⊕ (ℕ ⊕ ROCommitQuery) :=
  ⟨fun
    | .readCommit => .inl false
    | .readOpen => .inl true
    | .deliverCommit c => .inr (.inl c)
    | .deliverOpen o => .inr (.inr o),
   fun
    | .inl false => .readCommit
    | .inl true => .readOpen
    | .inr (.inl c) => .deliverCommit c
    | .inr (.inr o) => .deliverOpen o,
   by rintro (_ | _ | _ | _) <;> rfl,
   by rintro ((_ | _) | (_ | _)) <;> rfl⟩

/-- Primitive random-oracle word port for `ROCommitQuery → ℕ` using binary natural numbers.

Wire layout:
* queries: `(b, r) ↦ encROCommitQuery (b, r) = true :: b :: false :: encNat r`;
* replies: `v ↦ encNat v`. -/
@[expose] def roQueryPort : WordPort ROCommitQuery ℕ :=
  ⟨encROCommitQuery, Decoder.pair Decoder.bool Decoder.nat, encNat, Decoder.nat⟩

/-- Two-party word port for `froDyadic 2 ROCommitQuery outBits`. -/
abbrev roPartyPort : WordPort (Fin 2 × ROCommitQuery) (Option ℕ) := WordPort.party roQueryPort

/-- Statically routed ideal network word port for `froDyadic 2 ROCommitQuery outBits`. -/
abbrev roIdealNetPort : WordPort (RoutedNetQ 2 ROCommitQuery ROCommitQuery) (RoutedNetR ℕ ℕ) :=
  WordPort.sum roPartyPort roQueryPort

/-- Unrouted raw network word port for `roCommitHybrid` (`ROCommitNetQ → ROCommitNetR`).

Wire layout:
* queries: `.readCommit ↦ [false, false]`, `.readOpen ↦ [false, true]`,
  `.deliverCommit c ↦ true :: false :: encNat c`,
  `.deliverOpen o ↦ true :: true :: encROCommitQuery o`;
* replies: `.ack ↦ []`, `.commitMsg none ↦ [true, false]`,
  `.commitMsg (some h) ↦ true :: false :: true :: encNat h`,
  `.openMsg none ↦ [true, true]`,
  `.openMsg (some o) ↦ true :: true :: true :: encROCommitQuery o`. -/
@[expose] def roCommitRawNetPort : WordPort ROCommitNetQ ROCommitNetR :=
  let eqR : ROCommitNetR ≃ Option (Option ℕ ⊕ Option ROCommitQuery) :=
    ⟨fun
      | .ack => none
      | .commitMsg c => some (.inl c)
      | .openMsg o => some (.inr o),
     fun
      | none => .ack
      | some (.inl c) => .commitMsg c
      | some (.inr o) => .openMsg o,
     by rintro (_ | _ | _) <;> rfl,
     by rintro (_ | (_ | _)) <;> rfl⟩
  { query := ROCommitNetQ.equivSum.toEmbedding.trans
      (encSum encBool (encSum encNat encROCommitQuery))
    queryDecoder := (Decoder.sum Decoder.bool
      (Decoder.sum Decoder.nat (Decoder.pair Decoder.bool Decoder.nat))).mapEquiv
      ROCommitNetQ.equivSum
    reply := eqR.toEmbedding.trans
      (encOption (encSum (encOption encNat) (encOption encROCommitQuery)))
    replyDecoder := (Decoder.option (Decoder.sum (Decoder.option Decoder.nat)
      (Decoder.option (Decoder.pair Decoder.bool Decoder.nat)))).mapEquiv eqR }

/-- Unrouted full network word port for `roCommitProtocol`. -/
abbrev roCommitFullNetPort : WordPort ROCommitFullNetQ ROCommitFullNetR :=
  WordPort.sum roCommitRawNetPort roIdealNetPort

/-- Statically routed real network word port for `roCommitProtocol`. -/
abbrev roCommitRealNetPort : WordPort ROCommitRoutedQ ROCommitRoutedR :=
  WordPort.sum fcomPartyPort roCommitFullNetPort

/-- An encoded random-oracle query `(b, r)` has length `(encNat r).length + 3`. -/
theorem length_encROCommitQuery (q : ROCommitQuery) :
    (encROCommitQuery q).length = (encNat q.2).length + 3 := by
  enc_len [encROCommitQuery]

/-- A `deliverCommit c` payload fits inside its encoded `roCommitRealNetPort` request. -/
theorem length_encNat_le_roCommitRealNetPort_deliverCommit (c : ℕ) :
    (encNat c).length ≤ (roCommitRealNetPort.query (.inr (.inl (.deliverCommit c)))).length := by
  change (encNat c).length ≤ (true :: false :: true :: false :: encNat c).length
  simp only [List.length_cons]
  omega

/-- A `deliverOpen (b, r)` salt fits inside its encoded `roCommitRealNetPort` request. -/
theorem length_encNat_le_roCommitRealNetPort_deliverOpen (o : ROCommitQuery) :
    (encNat o.2).length ≤ (roCommitRealNetPort.query (.inr (.inl (.deliverOpen o)))).length := by
  change (encNat o.2).length ≤ (true :: false :: true :: true :: encROCommitQuery o).length
  enc_len [encROCommitQuery]

/-- A routed random-oracle party query salt fits inside its encoded `roCommitRealNetPort` query. -/
theorem length_encNat_le_roCommitRealNetPort_roParty (i : Fin 2) (q : ROCommitQuery) :
    (encNat q.2).length ≤ (roCommitRealNetPort.query (.inr (.inr (.inl (i, q))))).length := by
  enc_len [WordPort.sum, WordPort.party, roQueryPort, encROCommitQuery]

/-- A random-oracle backdoor query salt fits inside its encoded `roCommitRealNetPort` request. -/
theorem length_encNat_le_roCommitRealNetPort_roBack (q : ROCommitQuery) :
    (encNat q.2).length ≤ (roCommitRealNetPort.query (.inr (.inr (.inr q)))).length := by
  enc_len [WordPort.sum, roQueryPort, encROCommitQuery]

end Cslib.Crypto.Protocols.UC

end
