/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.Sponge
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Defs
import Mathlib.Tactic.FinCases

/-!
# Multi-Round Public-Coin Protocols, `SigmaProtocol` Embedding, and Duplex-Sponge Framing

Core protocol and transcript framing layer for the unified multi-round Fiat–Shamir framework
(Refs #18076), consumed by `CslibFrontier.Crypto.Protocols.FiatShamir.MultiRound`:

* **Section 1**: canonical `k`-round (`(2k + 1)`-move) public-coin interactive protocols
  (`MultiRoundProtocol`), `SigmaProtocol` embedded as the `k = 1` instance (`ofSigmaProtocol`),
  and multi-round `(k₀, …, k_{r-1})`-tree special soundness via `TreeSpecialSound.TranscriptTree`.
* **Section 2**: self-delimiting prefix-free length-delimited byte framing over `List Byte`,
  IETF/CFRG duplex-sponge transcript state machine (`DuplexSponge` with `init`, `absorb`,
  `squeeze`, `ratchet`) over `Cslib.Crypto.Sponge`, framing injectivity, and sponge collision
  reduction (`badEvent_of_bitDuplexHash_eq`).

## Main definitions

* `MultiRoundTranscript`, `MultiRoundProof`, `language`, `MultiRoundProtocol`,
  `SigmaEmbedState`, `ofSigmaProtocol`, `roundSpec`, `allMsgsToFin`, `allChalsToFin`,
  `MultiRoundProtocol.TreeSpecialSoundness`, `ofSigmaTreeExtract`.
* `encodeVarNat`, `frameBytes`, `frameBytesList`, `SpongeOpTag`, `TranscriptOp`, `encodeOp`,
  `encodeInitHeader`, `TranscriptFrame`, `encodeTranscriptFrame`, `DuplexSponge`, `SqueezeResult`,
  `bitDuplexHash`.

## Main results

* `ofSigmaProtocol_transcript`, `ofSigmaProtocol_complete_iff`,
  `ofSigmaProtocol_treeSpecialSoundness_iff`.
* `encodeVarNat_prefix_free`, `frameBytes_prefix_free`, `frameBytesList_prefix_free`,
  `encodeOp_prefix_free`, `encodeInitHeader_prefix_free`, `encodeTranscriptFrame_prefix_free`,
  `encodeTranscriptFrame_injective`, `DuplexSponge.ratchet_eq_of_capacity_eq`,
  `DuplexSponge.init_absorb_toPair`, `badEvent_of_bitDuplexHash_eq`.

## References

* [FiatShamir1986]; [AFK2022] (locator not verified);
  [BertoniDaemenPeetersVanAssche2008] (locator not verified); [BonehShoup2023], Section 19.4.
-/

public section

namespace Cslib.Crypto.Protocols.FiatShamir

open Cslib Cslib.Crypto Cslib.Crypto.Protocols

universe u

/-! ## Section 1: Multi-Round Public-Coin Protocols & `SigmaProtocol` Embedding -/

section MultiRoundProtocolDef

/-- Complete transcript of a `k`-round public-coin interactive protocol. -/
@[ext]
structure MultiRoundTranscript (k : ℕ) (Msg Chal Resp : Type u) where
  /-- Prover messages sent before each verifier challenge. -/
  msgs : Fin k → Msg
  /-- Verifier public-coin challenges across the `k` rounds. -/
  chals : Fin k → Chal
  /-- Final prover response sent after all `k` challenges. -/
  resp : Resp

/-- Prover-side non-interactive proof for a `k`-round public-coin protocol. -/
@[ext]
structure MultiRoundProof (k : ℕ) (Msg Resp : Type u) where
  /-- Prover messages across all `k` rounds. -/
  msgs : Fin k → Msg
  /-- Final prover response. -/
  resp : Resp

/-- Pair list `[(msgs 0, chals 0), …, (msgs (k - 1), chals (k - 1))]` of a full transcript. -/
@[expose] def MultiRoundTranscript.roundPairs {k : ℕ} {Msg Chal Resp : Type u}
    (tr : MultiRoundTranscript k Msg Chal Resp) : List (Msg × Chal) :=
  List.ofFn fun j : Fin k => (tr.msgs j, tr.chals j)

/-- The pair list of a `k`-round transcript has exact length `k`. -/
@[simp, scoped grind =] theorem MultiRoundTranscript.length_roundPairs
    {k : ℕ} {Msg Chal Resp : Type u} (tr : MultiRoundTranscript k Msg Chal Resp) :
    tr.roundPairs.length = k := by
  simp only [roundPairs, List.length_ofFn]

/-- Language of statements admitting at least one witness under relation `R`. -/
@[expose] def language {Witness Statement : Type u} (R : Witness → Statement → Prop) :
    Set Statement :=
  {y | ∃ x, R x y}

/-- Membership in `language R` is existence of a witness. -/
@[simp, scoped grind =] theorem mem_language_iff {Witness Statement : Type u}
    {R : Witness → Statement → Prop} {y : Statement} : y ∈ language R ↔ ∃ x, R x y := Iff.rfl

/-- Canonical `k`-round (`(2k + 1)`-move) public-coin interactive protocol. -/
structure MultiRoundProtocol (k : ℕ) (Witness Statement Msg Chal Resp : Type u) where
  /-- Prover's private state carried across rounds. -/
  State : Type u
  /-- Initialize the prover's private state before round `0`. -/
  init : Witness → Statement → PMF State
  /-- Round-`j` prover step sampling message `m_j` and updated state given prior challenges. -/
  proverMsg : (j : Fin k) → Witness → Statement → State → (Fin j.val → Chal) → PMF (Msg × State)
  /-- Deterministic final response produced after all `k` challenges. -/
  finalResponse : Witness → Statement → State → (Fin k → Chal) → Resp
  /-- Deterministic verifier decision on `(statement, msgs, chals, resp)`. -/
  verify : Statement → (Fin k → Msg) → (Fin k → Chal) → Resp → Bool

namespace MultiRoundProtocol

variable {k : ℕ} {Witness Statement Msg Chal Resp : Type u}
variable (P : MultiRoundProtocol k Witness Statement Msg Chal Resp)

/-- The verifier accepts transcript `tr` for statement `y`. -/
@[expose] def Accepts (y : Statement) (tr : MultiRoundTranscript k Msg Chal Resp) : Prop :=
  P.verify y tr.msgs tr.chals tr.resp = true

instance (y : Statement) (tr : MultiRoundTranscript k Msg Chal Resp) : Decidable (P.Accepts y tr) :=
  inferInstanceAs (Decidable (P.verify y tr.msgs tr.chals tr.resp = true))

/-- Execute the first `m ≤ k` prover message rounds against fixed challenges `chals`. -/
@[expose] noncomputable def runRounds (x : Witness) (y : Statement) (chals : Fin k → Chal) :
    (m : ℕ) → (hm : m ≤ k) → PMF ((Fin m → Msg) × P.State)
  | 0, _ => (P.init x y).map fun st => (Fin.elim0, st)
  | m + 1, hm =>
    (runRounds x y chals m (Nat.le_of_succ_le hm)).bind fun (prevMsgs, st) =>
      let prevChals : Fin m → Chal :=
        fun i => chals ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩
      (P.proverMsg ⟨m, hm⟩ x y st prevChals).map fun (msg, st') => (Fin.snoc prevMsgs msg, st')

/-- Honest prover transcript distribution for fixed verifier challenges `chals`. -/
@[expose] noncomputable def transcript (x : Witness) (y : Statement) (chals : Fin k → Chal) :
    PMF (MultiRoundProof k Msg Resp) :=
  (P.runRounds x y chals k le_rfl).map fun (msgs, st) => ⟨msgs, P.finalResponse x y st chals⟩

/-- Perfect completeness for relation `R`. -/
@[expose] def Complete (R : Witness → Statement → Prop) : Prop :=
  ∀ x y, R x y → ∀ chals, ∀ prf ∈ (P.transcript x y chals).support,
    P.Accepts y ⟨prf.msgs, chals, prf.resp⟩

end MultiRoundProtocol

/-- Prover state used when embedding a `SigmaProtocol` into a `1`-round `MultiRoundProtocol`. -/
structure SigmaEmbedState (Commitment State : Type u) where
  /-- Commitment sampled in `SigmaProtocol.commit`. -/
  commitment : Commitment
  /-- Inner Sigma-protocol private state sampled alongside `commitment`. -/
  inner : State

/-- Canonical `k = 1` embedding of a `SigmaProtocol` into `MultiRoundProtocol`. -/
@[expose] noncomputable def ofSigmaProtocol {X Y T C Z : Type u}
    (P : SigmaProtocol X Y T C Z) : MultiRoundProtocol 1 X Y T C Z where
  State := SigmaEmbedState T P.State
  init x y := (P.commit x y).map fun ts => ⟨ts.1, ts.2⟩
  proverMsg _ _ _ st _ := PMF.pure (st.commitment, st)
  finalResponse x y st chals := P.respond x y st.inner (chals 0)
  verify y msgs chals resp := P.verify y (msgs 0) (chals 0) resp

/-- Verification of `ofSigmaProtocol P` reduces directly to `P.verify`. -/
@[simp, scoped grind =] theorem ofSigmaProtocol_verify {X Y T C Z : Type u}
    (P : SigmaProtocol X Y T C Z) (y : Y) (msgs : Fin 1 → T) (chals : Fin 1 → C) (resp : Z) :
    (ofSigmaProtocol P).verify y msgs chals resp = P.verify y (msgs 0) (chals 0) resp := rfl

/-- Acceptance of `ofSigmaProtocol P` is equivalent to `P.Accepts`. -/
@[simp, scoped grind =] theorem ofSigmaProtocol_accepts_iff {X Y T C Z : Type u}
    (P : SigmaProtocol X Y T C Z) (y : Y) (tr : MultiRoundTranscript 1 T C Z) :
    (ofSigmaProtocol P).Accepts y tr ↔ P.Accepts y (tr.msgs 0) (tr.chals 0) tr.resp := Iff.rfl

/-- Honest transcript law of `ofSigmaProtocol P` equals the mapped `P.transcript`. -/
theorem ofSigmaProtocol_transcript {X Y T C Z : Type u}
    (P : SigmaProtocol X Y T C Z) (x : X) (y : Y) (chals : Fin 1 → C) :
    (ofSigmaProtocol P).transcript x y chals =
      (P.transcript x y (chals 0)).map fun tz => ⟨fun _ => tz.1, tz.2⟩ := by
  simp only [MultiRoundProtocol.transcript, MultiRoundProtocol.runRounds, ofSigmaProtocol,
    SigmaProtocol.transcript, PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.map_comp,
    Function.comp_def]
  refine congrArg (fun f => (P.commit x y).map f) (funext fun ts => ?_)
  refine MultiRoundProof.ext (funext fun i => ?_) rfl
  fin_cases i
  rfl

/-- `ofSigmaProtocol` preserves completeness exactly (`↔`). -/
theorem ofSigmaProtocol_complete_iff {X Y T C Z : Type u}
    (P : SigmaProtocol X Y T C Z) (R : X → Y → Prop) :
    (ofSigmaProtocol P).Complete R ↔ P.Complete R := by
  constructor
  · intro h x y hxy c tz htz
    exact h x y hxy (fun _ => c) ⟨fun _ => tz.1, tz.2⟩
      (by rw [ofSigmaProtocol_transcript]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨tz, htz, rfl⟩)
  · intro h x y hxy chals prf hprf
    rw [ofSigmaProtocol_transcript] at hprf
    obtain ⟨tz, htz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hprf
    exact h x y hxy (chals 0) tz htz

/-! ### Multi-Round Tree Special Soundness via `TreeSpecialSound.TranscriptTree` -/

/-- Homogeneous `TreeSpecialSound.RoundSpec` for a single round of `MultiRoundProtocol`. -/
@[expose] def roundSpec (Msg Chal : Type) [Fintype Chal] [Nonempty Chal] [DecidableEq Chal] :
    TreeSpecialSound.RoundSpec := ⟨Msg, Chal⟩

/-- Convert nested `TreeSpecialSound.AllMsgs` over `k` homogeneous rounds into `Fin k → Msg`. -/
@[expose] def allMsgsToFin {Msg Chal : Type} [Fintype Chal] [Nonempty Chal] [DecidableEq Chal] :
    {k : ℕ} → TreeSpecialSound.AllMsgs (List.replicate k (roundSpec Msg Chal)) → Fin k → Msg
  | 0, _, i => Fin.elim0 i
  | _ + 1, (m, ms), i => Fin.cases m (allMsgsToFin ms) i

/-- Convert nested `TreeSpecialSound.AllChals` over `k` homogeneous rounds into `Fin k → Chal`. -/
@[expose] def allChalsToFin {Msg Chal : Type} [Fintype Chal] [Nonempty Chal] [DecidableEq Chal] :
    {k : ℕ} → TreeSpecialSound.AllChals (List.replicate k (roundSpec Msg Chal)) → Fin k → Chal
  | 0, _, i => Fin.elim0 i
  | _ + 1, (c, cs), i => Fin.cases c (allChalsToFin cs) i

/-- `(k₀, …, k_{r-1})`-tree special soundness for a `MultiRoundProtocol` with explicit extractor
consuming a `TreeSpecialSound.TranscriptTree`. -/
@[expose] def MultiRoundProtocol.TreeSpecialSoundness {k : ℕ}
    {Witness Statement Msg Chal Resp W : Type} [Fintype Chal] [Nonempty Chal] [DecidableEq Chal]
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp) (R : W → Statement → Prop)
    (ks : Fin k → ℕ)
    (extract : Statement →
      TreeSpecialSound.TranscriptTree Resp (List.replicate k (roundSpec Msg Chal)) (List.ofFn ks) →
      W) : Prop :=
  ∀ y t, t.AllAccept (fun ms cs r => P.verify y (allMsgsToFin ms) (allChalsToFin cs) r) →
    R (extract y t) y

/-- Lift a `SigmaProtocol` `2`-special-soundness extractor to a `1`-round `2`-tree extractor. -/
@[expose] def ofSigmaTreeExtract {Y T C Z W : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (extract : Y → T → C → Z → C → Z → W) (y : Y) :
    TreeSpecialSound.TranscriptTree Z (List.replicate 1 (roundSpec T C))
      (List.ofFn (fun _ : Fin 1 => 2)) → W
  | .node t chal _ children =>
    match children 0, children 1 with
    | .leaf z₀, .leaf z₁ => extract y t (chal 0) z₀ (chal 1) z₁

/-- `ofSigmaProtocol P` satisfies `(2)`-tree special soundness with `ofSigmaTreeExtract extract`
if and only if `P` satisfies `SigmaProtocol.SpecialSoundness R extract`. -/
theorem ofSigmaProtocol_treeSpecialSoundness_iff {X Y T C Z W : Type}
    [Fintype C] [Nonempty C] [DecidableEq C] (P : SigmaProtocol X Y T C Z)
    (R : W → Y → Prop) (extract : Y → T → C → Z → C → Z → W) :
    (ofSigmaProtocol P).TreeSpecialSoundness R (fun _ => 2) (ofSigmaTreeExtract extract) ↔
      P.SpecialSoundness R extract := by
  constructor
  · intro h y t c z c' z' hne hz hz'
    let chal : Fin 2 → C := fun i => if i = 0 then c else c'
    have hinj : Function.Injective chal := fun i j hij => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hne
      · exact absurd hij.symm hne
      · rfl
    let ch : Fin 2 → TreeSpecialSound.TranscriptTree Z [] [] :=
      fun i => if i = 0 then .leaf z else .leaf z'
    have hall : (TreeSpecialSound.TranscriptTree.node (hd := roundSpec T C) (tl := [])
        (k := 2) (rest := []) t chal hinj ch).AllAccept (fun ms cs r =>
        (ofSigmaProtocol P).verify y (allMsgsToFin ms) (allChalsToFin cs) r) := fun i => by
      fin_cases i
      · exact hz
      · exact hz'
    exact h y _ hall
  · intro h y tree hall
    cases tree with
    | node t chal inj ch =>
      have h0 := hall 0
      have h1 := hall 1
      cases hc0 : ch 0 with
      | leaf z₀ =>
        cases hc1 : ch 1 with
        | leaf z₁ =>
          rw [hc0] at h0
          rw [hc1] at h1
          change R (match ch 0, ch 1 with
            | .leaf z₀, .leaf z₁ => extract y t (chal 0) z₀ (chal 1) z₁) y
          rw [hc0, hc1]
          exact h y t (chal 0) z₀ (chal 1) z₁ (inj.ne (by decide)) h0 h1

end MultiRoundProtocolDef

/-! ## Section 2: Prefix-Free Byte Framing & IETF/CFRG Duplex-Sponge Transcript Machine -/

section FramingAndSponge

/-- Self-delimiting base-128 continuation-bit varint encoding of a natural number into bytes. -/
@[expose] def encodeVarNat (n : ℕ) : List Byte :=
  if _ : n < 128 then [⟨n, by omega⟩]
  else ⟨128 + n % 128, by omega⟩ :: encodeVarNat (n / 128)
termination_by n
decreasing_by omega

/-- Single-byte encoding for values strictly below `128`. -/
@[simp, scoped grind =] theorem encodeVarNat_of_lt {n : ℕ} (h : n < 128) :
    encodeVarNat n = [⟨n, by omega⟩] := by
  rw [encodeVarNat]
  simp only [h, ↓reduceDIte]

/-- `encodeVarNat` is prefix-free on arbitrary natural numbers and trailing byte suffixes. -/
theorem encodeVarNat_prefix_free :
    ∀ {n₁ n₂ : ℕ} {rest₁ rest₂ : List Byte},
      encodeVarNat n₁ ++ rest₁ = encodeVarNat n₂ ++ rest₂ → n₁ = n₂ ∧ rest₁ = rest₂ := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | ind n₁ ih =>
    intro n₂ rest₁ rest₂ h
    rw [encodeVarNat.eq_def n₁, encodeVarNat.eq_def n₂] at h
    by_cases h₁ : n₁ < 128 <;> by_cases h₂ : n₂ < 128
    · simp only [h₁, h₂, ↓reduceDIte, List.singleton_append, List.cons.injEq, Fin.mk.injEq] at h
      exact h
    · simp only [h₁, h₂, ↓reduceDIte, List.cons_append, List.cons.injEq, Fin.mk.injEq] at h
      omega
    · simp only [h₁, h₂, ↓reduceDIte, List.cons_append, List.cons.injEq, Fin.mk.injEq] at h
      omega
    · simp only [h₁, h₂, ↓reduceDIte, List.cons_append, List.cons.injEq, Fin.mk.injEq] at h
      obtain ⟨hdiv, hrest⟩ := ih (n₁ / 128) (by omega) h.2
      exact ⟨by omega, hrest⟩

/-- Prefix-free length-delimited framing of a byte list: `encodeVarNat bs.length ++ bs`. -/
@[expose] def frameBytes (bs : List Byte) : List Byte := encodeVarNat bs.length ++ bs

/-- `frameBytes` is prefix-free on arbitrary byte lists. -/
theorem frameBytes_prefix_free {a b rest₁ rest₂ : List Byte}
    (h : frameBytes a ++ rest₁ = frameBytes b ++ rest₂) : a = b ∧ rest₁ = rest₂ := by
  simp only [frameBytes, List.append_assoc] at h
  obtain ⟨hlen, htail⟩ := encodeVarNat_prefix_free h
  exact List.append_inj htail hlen

/-- Prefix-free length-delimited framing of a list of byte lists. -/
@[expose] def frameBytesList (xs : List (List Byte)) : List Byte :=
  encodeVarNat xs.length ++ xs.flatMap frameBytes

private theorem flatMap_frameBytes_prefix_free :
    ∀ {xs ys : List (List Byte)} {rest₁ rest₂ : List Byte}, xs.length = ys.length →
      xs.flatMap frameBytes ++ rest₁ = ys.flatMap frameBytes ++ rest₂ → xs = ys ∧ rest₁ = rest₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, _ :: _, _, _, hlen, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, htail⟩ := frameBytes_prefix_free h
    obtain ⟨rfl, hrest⟩ := flatMap_frameBytes_prefix_free (Nat.succ.inj hlen) htail
    exact ⟨rfl, hrest⟩

/-- `frameBytesList` is prefix-free on arbitrary lists of byte strings. -/
theorem frameBytesList_prefix_free {xs ys : List (List Byte)} {rest₁ rest₂ : List Byte}
    (h : frameBytesList xs ++ rest₁ = frameBytesList ys ++ rest₂) : xs = ys ∧ rest₁ = rest₂ := by
  simp only [frameBytesList, List.append_assoc] at h
  obtain ⟨hlen, htail⟩ := encodeVarNat_prefix_free h
  exact flatMap_frameBytes_prefix_free hlen htail

/-- Domain-separation operation tags for an IETF/CFRG duplex-sponge transcript state machine. -/
inductive SpongeOpTag where
  /-- Domain tag for initialization (`IV`, protocol ID, and public statement). -/
  | init
  /-- Domain tag for absorbing a labeled prover message into the sponge rate. -/
  | absorb
  /-- Domain tag for squeezing a labeled challenge of specified length. -/
  | squeeze
  /-- Domain tag for ratcheting (zeroing the rate and permuting for forward secrecy). -/
  | ratchet
  deriving DecidableEq, Repr

/-- Canonical single-byte tag for each `SpongeOpTag`. -/
@[expose] def SpongeOpTag.toByte : SpongeOpTag → Byte
  | .init => ⟨0, by decide⟩
  | .absorb => ⟨1, by decide⟩
  | .squeeze => ⟨2, by decide⟩
  | .ratchet => ⟨3, by decide⟩

/-- Duplex-sponge transcript operations recorded after initialization. -/
inductive TranscriptOp where
  /-- Absorb labeled payload bytes into the transcript sponge. -/
  | absorb (label : List Byte) (payload : List Byte)
  /-- Squeeze `outLen` challenge blocks under `label`. -/
  | squeeze (label : List Byte) (outLen : ℕ)
  /-- Ratchet the sponge state (zeroing the rate and permuting). -/
  | ratchet
  deriving DecidableEq, Repr

/-- Prefix-free, domain-separated byte encoding of a single transcript operation. -/
@[expose] def encodeOp : TranscriptOp → List Byte
  | .absorb label payload => SpongeOpTag.absorb.toByte :: (frameBytes label ++ frameBytes payload)
  | .squeeze label outLen => SpongeOpTag.squeeze.toByte :: (frameBytes label ++ encodeVarNat outLen)
  | .ratchet => [SpongeOpTag.ratchet.toByte]

/-- `encodeOp` is prefix-free across `absorb`, `squeeze`, and `ratchet`. -/
theorem encodeOp_prefix_free {op₁ op₂ : TranscriptOp} {rest₁ rest₂ : List Byte}
    (h : encodeOp op₁ ++ rest₁ = encodeOp op₂ ++ rest₂) : op₁ = op₂ ∧ rest₁ = rest₂ := by
  cases op₁ <;> cases op₂ <;> simp only [encodeOp, List.cons_append, List.nil_append,
    List.cons.injEq, List.append_assoc] at h <;> try exact absurd h.1 (by decide)
  · obtain ⟨rfl, htail⟩ := frameBytes_prefix_free h.2
    obtain ⟨rfl, hrest⟩ := frameBytes_prefix_free htail
    exact ⟨rfl, hrest⟩
  · obtain ⟨rfl, htail⟩ := frameBytes_prefix_free h.2
    obtain ⟨rfl, hrest⟩ := encodeVarNat_prefix_free htail
    exact ⟨rfl, hrest⟩
  · exact ⟨rfl, h.2⟩

/-- Domain-separated initialization header framing `(iv, protocolId, statement)`. -/
@[expose] def encodeInitHeader (iv protocolId statement : List Byte) : List Byte :=
  SpongeOpTag.init.toByte :: (frameBytes iv ++ frameBytes protocolId ++ frameBytes statement)

/-- Initialization header framing is prefix-free. -/
theorem encodeInitHeader_prefix_free {iv₁ pid₁ stmt₁ iv₂ pid₂ stmt₂ rest₁ rest₂ : List Byte}
    (h : encodeInitHeader iv₁ pid₁ stmt₁ ++ rest₁ = encodeInitHeader iv₂ pid₂ stmt₂ ++ rest₂) :
    iv₁ = iv₂ ∧ pid₁ = pid₂ ∧ stmt₁ = stmt₂ ∧ rest₁ = rest₂ := by
  simp only [encodeInitHeader, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := frameBytes_prefix_free h
  obtain ⟨rfl, h2⟩ := frameBytes_prefix_free h1
  obtain ⟨rfl, h3⟩ := frameBytes_prefix_free h2
  exact ⟨rfl, rfl, rfl, h3⟩

/-- Structured Fiat–Shamir transcript frame binding `(iv, protocolId, statement, roundMessages)`. -/
@[ext]
structure TranscriptFrame where
  /-- Initialization vector / sponge context tag. -/
  iv : List Byte
  /-- Protocol domain-separation identifier. -/
  protocolId : List Byte
  /-- Serialized public statement. -/
  statement : List Byte
  /-- Serialized prover messages across rounds. -/
  roundMessages : List (List Byte)
  deriving DecidableEq, Repr

/-- Prefix-free length-delimited byte framing of a `TranscriptFrame`. -/
@[expose] def encodeTranscriptFrame (tf : TranscriptFrame) : List Byte :=
  encodeInitHeader tf.iv tf.protocolId tf.statement ++ frameBytesList tf.roundMessages

/-- `encodeTranscriptFrame` is prefix-free. -/
theorem encodeTranscriptFrame_prefix_free {tf₁ tf₂ : TranscriptFrame} {rest₁ rest₂ : List Byte}
    (h : encodeTranscriptFrame tf₁ ++ rest₁ = encodeTranscriptFrame tf₂ ++ rest₂) :
    tf₁ = tf₂ ∧ rest₁ = rest₂ := by
  simp only [encodeTranscriptFrame, List.append_assoc] at h
  obtain ⟨hiv, hpid, hstmt, htail⟩ := encodeInitHeader_prefix_free h
  obtain ⟨hmsgs, hrest⟩ := frameBytesList_prefix_free htail
  exact ⟨TranscriptFrame.ext hiv hpid hstmt hmsgs, hrest⟩

/-- **Transcript framing injectivity**: distinct `TranscriptFrame`s never collide. -/
theorem encodeTranscriptFrame_injective : Function.Injective encodeTranscriptFrame := fun _ _ h =>
  (encodeTranscriptFrame_prefix_free (rest₁ := []) (rest₂ := [])
    (by simpa only [List.append_nil] using h)).1

private theorem bytesToBitsBE_inj : Function.Injective bytesToBitsBE := fun X Y h => by
  have hlen : X.length = Y.length := by
    have := congrArg List.length h
    simp only [length_bytesToBitsBE] at this
    omega
  rcases lt_trichotomy X Y with hlt | rfl | hgt
  · exact absurd ((bytesToBitsBE_lt_iff_lt hlen).mpr hlt) (h ▸ lt_irrefl _)
  · rfl
  · exact absurd ((bytesToBitsBE_lt_iff_lt hlen.symm).mpr hgt) (h ▸ lt_irrefl _)

/-! ### Duplex-Sponge Transcript State Machine over `Cslib.Crypto.Sponge` -/

/-- State of an IETF/CFRG duplex-sponge Fiat–Shamir transcript machine `(rate, capacity)`. -/
@[ext]
structure DuplexSponge (R C : Type*) where
  /-- Outer rate register. -/
  rate : R
  /-- Inner capacity register. -/
  capacity : C

/-- Result of a duplex-sponge squeeze step: squeezed `outputs` and updated `state`. -/
@[ext]
structure SqueezeResult (O R C : Type*) where
  /-- Squeezed output blocks in order. -/
  outputs : List O
  /-- Updated duplex-sponge state. -/
  state : DuplexSponge R C

namespace DuplexSponge

/-- View a `DuplexSponge R C` as a raw `R × C` state pair for `Cslib.Crypto.Sponge`. -/
@[expose] def toPair {R C : Type*} (st : DuplexSponge R C) : R × C := (st.rate, st.capacity)

/-- Construct a `DuplexSponge R C` from a raw `R × C` sponge state pair. -/
@[expose] def ofPair {R C : Type*} (p : R × C) : DuplexSponge R C := ⟨p.1, p.2⟩

variable {R C O : Type*} [AddGroup R] (P : R × C → R × C)
variable (toRateBlocks : List Byte → List R)

/-- Initialize the duplex-sponge state by absorbing `(iv, protocolId, statement)`. -/
@[expose] def init [Zero C] (iv protocolId statement : List Byte) : DuplexSponge R C :=
  ofPair (Sponge.absorb P (toRateBlocks (encodeInitHeader iv protocolId statement)))

/-- Absorb a labeled payload via `Sponge.absorbStep` after domain-separated framing. -/
@[expose] def absorb (st : DuplexSponge R C) (label payload : List Byte) : DuplexSponge R C :=
  ofPair ((toRateBlocks (encodeOp (.absorb label payload))).foldl (Sponge.absorbStep P) st.toPair)

/-- Squeeze `n` challenge outputs under `label`, advancing `P^[n]`. -/
@[expose] def squeeze (out : R × C → O) (st : DuplexSponge R C) (label : List Byte) (n : ℕ) :
    SqueezeResult O R C :=
  let pre := (toRateBlocks (encodeOp (.squeeze label n))).foldl (Sponge.absorbStep P) st.toPair
  ⟨Sponge.squeeze P out n pre, ofPair (P^[n] pre)⟩

/-- Ratchet the sponge state: zero the rate register and apply `P (0, st.capacity)`. -/
@[expose] def ratchet (st : DuplexSponge R C) : DuplexSponge R C := ofPair (P (0, st.capacity))

/-- `init` matches `Cslib.Crypto.Sponge.absorb` on the encoded initialization header blocks. -/
@[simp, scoped grind =] theorem init_toPair [Zero C] (iv protocolId statement : List Byte) :
    (init P toRateBlocks iv protocolId statement).toPair =
      Sponge.absorb P (toRateBlocks (encodeInitHeader iv protocolId statement)) := rfl

/-- `absorb` folds `Sponge.absorbStep P` over the domain-separated message blocks. -/
@[simp, scoped grind =] theorem absorb_toPair (st : DuplexSponge R C) (label payload : List Byte) :
    (absorb P toRateBlocks st label payload).toPair =
      (toRateBlocks (encodeOp (.absorb label payload))).foldl (Sponge.absorbStep P) st.toPair := rfl

/-- `ratchet` zeroes the rate register and applies `P`. -/
@[simp, scoped grind =] theorem ratchet_toPair (st : DuplexSponge R C) :
    (ratchet P st).toPair = P (0, st.capacity) := rfl

/-- `ratchet` depends exclusively on the capacity register, erasing the pre-ratchet rate. -/
theorem ratchet_eq_of_capacity_eq {st₁ st₂ : DuplexSponge R C}
    (hcap : st₁.capacity = st₂.capacity) : ratchet P st₁ = ratchet P st₂ := by
  simp only [ratchet, hcap]

/-- Initializing and absorbing a labeled message equals `Sponge.absorb` on concatenated blocks. -/
theorem init_absorb_toPair [Zero C] (iv protocolId statement label payload : List Byte) :
    (absorb P toRateBlocks (init P toRateBlocks iv protocolId statement) label payload).toPair =
      Sponge.absorb P
        (toRateBlocks (encodeInitHeader iv protocolId statement) ++
          toRateBlocks (encodeOp (.absorb label payload))) := by
  rw [absorb_toPair, init_toPair, Sponge.absorb_append]

/-- `squeeze` outputs exactly `n` blocks. -/
@[simp, scoped grind =] theorem length_squeeze_outputs (out : R × C → O)
    (st : DuplexSponge R C) (label : List Byte) (n : ℕ) :
    (squeeze P toRateBlocks out st label n).outputs.length = n :=
  Sponge.length_squeeze P out n _

end DuplexSponge

/-- Concrete bit-level sponge hash of a `TranscriptFrame` via `Cslib.Crypto.Sponge.hash`. -/
@[expose] def bitDuplexHash {r c : ℕ} {O : Type*}
    (P : BitString r × BitString c → BitString r × BitString c)
    (out : BitString r × BitString c → O) (k : ℕ) (tf : TranscriptFrame) : List O :=
  Sponge.hash P out k (bytesToBitsBE (encodeTranscriptFrame tf))

/-- **Sponge collision reduction**: a `bitDuplexHash` collision triggers sponge bad event
E1, E2, or E3. -/
theorem badEvent_of_bitDuplexHash_eq {r c : ℕ} {O : Type*} (hr : 0 < r)
    (P : BitString r × BitString c → BitString r × BitString c)
    (out : BitString r × BitString c → O) (k : ℕ) {tf₁ tf₂ : TranscriptFrame} (hne : tf₁ ≠ tf₂)
    (h : bitDuplexHash P out (k + 1) tf₁ = bitDuplexHash P out (k + 1) tf₂) :
    let b₁ :=
      BitString.toBlocks r (BitString.pad10star r (bytesToBitsBE (encodeTranscriptFrame tf₁)))
    let b₂ :=
      BitString.toBlocks r (BitString.pad10star r (bytesToBitsBE (encodeTranscriptFrame tf₂)))
    Sponge.ImageCollision P out (fun x => Sponge.IsInput P b₁ x ∨ Sponge.IsInput P b₂ x) ∨
      Sponge.ZeroCapacity P (fun x => Sponge.IsInput P b₁ x ∨ Sponge.IsInput P b₂ x) ∨
      Sponge.ImageCollision P Prod.snd (fun x => Sponge.IsInput P b₁ x ∨ Sponge.IsInput P b₂ x) :=
  Sponge.badEvent_of_hash_eq hr P out k
    (bytesToBitsBE_inj.ne (encodeTranscriptFrame_injective.ne hne)) h

end FramingAndSponge

end Cslib.Crypto.Protocols.FiatShamir
