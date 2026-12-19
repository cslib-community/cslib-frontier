/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BDN.Forking
public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level plain-PK BDN game and strict-PPT two-pass forking co-CDH adversary

This module defines the native word-level plain-public-key BDN multi-signature EUF-CMA game
(`plainWordEufCmaGame`, `PlainWordEUFCMA`) and the explicit uniform strict-PPT two-pass Coron +
forking co-CDH reduction (`bdnForkCoCDHAdversary`, `isPPT_bdnForkCoCDHAdversary`) certifying
`Cslib.Crypto.BDN.forkCoCDHReduction`. The exact `PMF` law equality connecting
`bdnForkCoCDHAdversary` to `BDN.forkCoCDHReduction` and the asymptotic `CoCDH` security theorem
live in `CslibFrontier.Crypto.Computational.Pairing.BDN.ForkingSecurity`.

## Main definitions

* `Cslib.Crypto.BDN.WordPlainForgery`, `Cslib.Crypto.BDN.encWordPlainForgery`,
  `Cslib.Crypto.BDN.decWordPlainForgery`: word-level candidate plain-PK BDN forgery.
* `Cslib.Crypto.BDN.plainWordQuery`, `Cslib.Crypto.BDN.plainWordHandler`,
  `Cslib.Crypto.BDN.plainWordEufCmaGame`, `Cslib.Crypto.BDN.PlainWordEUFCMA`: word-level
  plain-public-key BDN EUF-CMA game and asymptotic security notion.
* `Cslib.Crypto.BDN.bdnForkPass`, `Cslib.Crypto.BDN.forkExtractWord`,
  `Cslib.Crypto.BDN.bdnForkCoCDHAdversary`: word-level lazy-weight forking pass, Fermat-inversion
  extractor, and two-pass strict-PPT co-CDH adversary.

## Main results

* `Cslib.Crypto.BDN.isPPT_bdnForkCoCDHAdversary`: uniform strict-PPT certificate for
  `bdnForkCoCDHAdversary`.

## References

* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BonehDrijversNeven2018], Section 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 13.4.1 and 15.5.1.
-/

public section

namespace Cslib.Crypto.BDN

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.DecodablePairingGroupFamily
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Word-level plain public-key BDN game -/

/-- Word-level candidate plain-public-key BDN multi-signature forgery `(pks, msg, sig)`. -/
structure WordPlainForgery where
  /-- Encoded co-signer public-key list (`G₁` words). -/
  pks : List (List Bool)
  /-- Forged message word. -/
  msg : List Bool
  /-- Candidate multi-signature word (`G₀` word). -/
  sig : List Bool
  deriving DecidableEq

/-- Canonical framed encoding of `WordPlainForgery` and its total decoder. -/
dec_structure encWordPlainForgery decWordPlainForgery : WordPlainForgery where
  pks : Decoder.bits.list,
  msg : Decoder.bits,
  sig : Decoder.bits

/-- Route a native two-channel word query `(op, word)` into the typed plain-PK BDN oracle
`BDN.Spec`: channel `false` calls `Sign(word)`, `(true, false :: m)` calls `H₀(m)`,
`(true, true :: req)` decodes `(pkW, L_ws)` and returns `encNat (H₁(L)(pk')).val`, and
`(true, [])` returns `[]` without querying. -/
@[expose] def plainWordQuery (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) :
    Bool → List Bool → OracleComp (Spec P.toPairingGroupFamily d) (List Bool)
  | false, m =>
      P.G₀.encode d <$> OracleComp.query (spec := Spec P.toPairingGroupFamily d) (.inl m)
  | true, [] => pure []
  | true, false :: m =>
      P.G₀.encode d <$> OracleComp.query (spec := Spec P.toPairingGroupFamily d) (.inr (.inl m))
  | true, true :: req =>
      let p := (Decoder.bits.pair Decoder.bits.list).decode req
      let pk' := (P.decode₁ d p.1).getD 0
      let L := p.2.map fun w => (P.decode₁ d w).getD 0
      (fun w => encNat (w pk').val) <$>
        OracleComp.query (spec := Spec P.toPairingGroupFamily d) (.inr (.inr L))

/-- Stateful word-level oracle handler for the plain-public-key BDN EUF-CMA game using native
signing key word `sk` and shared lazy uniform random oracles `H₀` and `H₁`. -/
@[expose] noncomputable def plainWordHandler (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] (sk : List Bool) :
    Bool × List Bool → StateT (GameState P.toPairingGroupFamily d) PMF (List Bool)
  | (false, m), st => do
      let h ← (ROMSignature.oracle (P.G₀.Carrier d) m).run st.tab₀
      return (P.G₀.smul (d, ofBits sk, P.G₀.encode d h.1), ⟨h.2, st.tab₁, m :: st.signed⟩)
  | (true, []), st => return ([], st)
  | (true, false :: m), st => do
      let h ← (ROMSignature.oracle (P.G₀.Carrier d) m).run st.tab₀
      return (P.G₀.encode d h.1, ⟨h.2, st.tab₁, st.signed⟩)
  | (true, true :: req), st => do
      let p := (Decoder.bits.pair Decoder.bits.list).decode req
      let pk' := (P.decode₁ d p.1).getD 0
      let L := p.2.map fun w => (P.decode₁ d w).getD 0
      let w ← (ROMSignature.oracle (P.G₁.Carrier d → ZMod (P.G₀.order d)) L).run st.tab₁
      return (encNat (w.1 pk').val, ⟨st.tab₀, w.2, st.signed⟩)

/-- Word-level plain-public-key BDN multi-signature EUF-CMA game in the random-oracle model:
samples `(pk, sk)` via `P.G₁.toFamily.schnorrSigKeyGen n d`, runs `forger pk` against
`plainWordHandler`, evaluates `H₀(forged.msg)` and `H₁(forged.pks)` on the same caches, and
accepts iff `forged.pks` is duplicate-free, contains `pk`, consists of canonical `G₁` encodings,
`forged.msg` was never signed, `forged.sig` is a canonical `G₀` encoding, and `multiVerify` holds.
-/
@[expose] noncomputable def plainWordEufCmaGame (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)]
    (forger : List Bool → FunctionOracleComp Bool WordPlainForgery) : Game := do
  let (pk, sk) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let (forged, st) ← ProbOracleComp.runWith (plainWordHandler P d sk) (forger pk) ⟨[], [], []⟩
  let (hStar, _) ← (ROMSignature.oracle (P.G₀.Carrier d) forged.msg).run st.tab₀
  let typedPks := forged.pks.map fun w => (P.decode₁ d w).getD 0
  let (wStar, _) ←
    (ROMSignature.oracle (P.G₁.Carrier d → ZMod (P.G₀.order d)) typedPks).run st.tab₁
  return decide forged.pks.Nodup && decide (pk ∈ forged.pks) &&
    decide (forged.msg ∉ st.signed) &&
    forged.pks.all (fun w => P.isElem₁ (d, w)) &&
    P.isElem₀ (d, forged.sig) &&
    decide (multiVerify (P.pair d) (P.G₁.generator d) (fun pk' _ => wStar pk')
      typedPks hStar ((P.decode₀ d forged.sig).getD 0))

/-- **Asymptotic plain-public-key unforgeability of word-level BDN multi-signatures** in the
random-oracle model against uniform strict oracle-PPT forgers (`IsOraclePPT encWordPlainForgery`),
over a deterministic per-parameter group schedule `description`. -/
@[expose] def PlainWordEUFCMA (P : BiDecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))] [∀ n, Fintype (P.G₁.Carrier (description n))] :
    Prop :=
  Game.Indistinguishable
    (fun (forger : ℕ → List Bool → FunctionOracleComp Bool WordPlainForgery) n =>
      plainWordEufCmaGame P n (description n) (forger n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encWordPlainForgery)

/-! ### Bridging word-level plain-PK BDN to typed `BDN.eufCmaGame` -/

/-- Decode a `WordPlainForgery` into a typed `BDN.Forgery` via `P.decode₁` and `P.decode₀`. -/
@[expose] def decodePlainForgery (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (forged : WordPlainForgery) : Forgery P.toPairingGroupFamily d where
  pks := forged.pks.map fun w => (P.decode₁ d w).getD 0
  msg := forged.msg
  sig := (P.decode₀ d forged.sig).getD 0

/-- Typed explicit-coin plain-PK BDN forger wrapping a compiled saved-coin native machine. -/
@[expose] noncomputable def savedCoinPlainForger (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ) :
    Forger P.toPairingGroupFamily d where
  Coins := List Bool
  coins := BitString.uniformList (savedCoinBudget c e keyC keyD n)
  forge u s :=
    (decodePlainForgery P d ∘ decWordPlainForgery.decode) <$>
      OracleComp.interpret (fun req => plainWordQuery P d req.1 req.2)
        (savedRawWordReplay machine
          (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          c e keyC keyD (n, P.G₁.encode d u, s))

private theorem isQueryBounded_plainWordQuery (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (op : Bool) (word : List Bool) :
    IsQueryBounded (plainWordQuery P d op word) 1 := by
  cases op with
  | false =>
      exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
  | true =>
      cases word with
      | nil => exact (IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      | cons b rest =>
          cases b <;> exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)

/-- Every saved-coin plain-PK BDN forger makes at most `savedCoinBudget` queries on each oracle
channel (`Sign`, `H₀`, `H₁`). -/
theorem callBounded_savedCoinPlainForger (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ) :
    (savedCoinPlainForger P d machine c e keyC keyD n).CallBounded
      (savedCoinBudget c e keyC keyD n)
      (savedCoinBudget c e keyC keyD n)
      (savedCoinBudget c e keyC keyD n) := by
  intro u s
  have hraw := isQueryBounded_savedRawWordReplay machine (plainWordQuery P d)
    (isQueryBounded_plainWordQuery P d) c e keyC keyD n (P.G₁.encode d u) s
  rw [savedRawWordReplay_eq_interpret] at hraw
  refine ⟨(isCostBounded_map_iff _ _ _).mpr (hraw.of_le fun q => by
      rcases q with _ | _ | _ <;> simp [signCost]),
    (isCostBounded_map_iff _ _ _).mpr (hraw.of_le fun q => by
      rcases q with _ | _ | _ <;> simp [hash₀Cost]),
    (isCostBounded_map_iff _ _ _).mpr (hraw.of_le fun q => by
      rcases q with _ | _ | _ <;> simp [hash₁Cost])⟩

private theorem plainWordHandler_encScalar_eq (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] (α : ZMod (P.G₀.order d))
    (req : Bool × List Bool) :
    plainWordHandler P d (P.G₁.toFamily.encScalar d α) req =
      OracleComp.interpret (gameHandler (P := P.toPairingGroupFamily) (d := d) α)
        (plainWordQuery P d req.1 req.2) := by
  have hsmul : ∀ h : P.G₀.Carrier d,
      P.G₀.smul (d, ofBits (P.G₁.toFamily.encScalar d α), P.G₀.encode d h) =
        P.G₀.encode d (α • h) := fun h => by
    have hof : (ofBits (P.G₁.toFamily.encScalar d α) : ZMod (P.G₀.order d)) = α :=
      (congrArg (Nat.cast : ℕ → ZMod _) (Decoder.nat.decode_enc α.val)).trans
        (ZMod.natCast_zmod_val α)
    rw [P.G₀.smul_encode, hof]
  funext st
  rcases req with ⟨op, word⟩
  cases op with
  | false =>
      change _ = (OracleComp.interpret (gameHandler α)
        (P.G₀.encode d <$> OracleComp.query (spec := Spec P.toPairingGroupFamily d) (.inl word))) st
      rw [OracleComp.interpret_map, OracleComp.interpret_query]
      simp only [plainWordHandler, gameHandler, Functor.map, StateT.map, Pure.pure,
        PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, hsmul]
  | true =>
      cases word with
      | nil =>
          change _ = (OracleComp.interpret (gameHandler α) (pure ([] : List Bool))) st
          rw [OracleComp.interpret_pure]
          rfl
      | cons b rest =>
          cases b with
          | false =>
              change _ = (OracleComp.interpret (gameHandler α)
                (P.G₀.encode d <$> OracleComp.query (spec := Spec P.toPairingGroupFamily d)
                  (.inr (.inl rest)))) st
              rw [OracleComp.interpret_map, OracleComp.interpret_query]
              simp only [plainWordHandler, gameHandler, Functor.map, StateT.map, Pure.pure,
                PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind]
          | true =>
              let p := (Decoder.bits.pair Decoder.bits.list).decode rest
              let pk' := (P.decode₁ d p.1).getD 0
              let L := p.2.map fun w => (P.decode₁ d w).getD 0
              change _ = (OracleComp.interpret (gameHandler α)
                ((fun w => encNat (w pk').val) <$>
                  OracleComp.query (spec := Spec P.toPairingGroupFamily d) (.inr (.inr L)))) st
              rw [OracleComp.interpret_map, OracleComp.interpret_query]
              simp only [plainWordHandler, gameHandler, Functor.map, StateT.map, Pure.pure,
                PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, p, pk', L]

/-- Winning `plainWordEufCmaGame` is bounded by winning typed `BDN.eufCmaGame` on
`savedCoinPlainForger` plus `1 / 2 ^ n` key-generation slack. -/
theorem succProbability_plainWordEufCmaGame_le_eufCmaGame
    (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)]
    (A : ℕ → List Bool → FunctionOracleComp Bool WordPlainForgery)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ)
    (hkey : ∀ u : P.G₁.Carrier d, (P.G₁.encode d u).length ≤ keyC * (n + 1) ^ keyD)
    (hrun : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (handler : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith handler (encWordPlainForgery <$> A n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith handler
              (savedRawWordReplay machine (fun op word => ProbOracleComp.query (op, word))
                c e keyC keyD (n, pk, coins)) s) :
    (Game.succProbability (plainWordEufCmaGame P n d (A n)) : ℝ) ≤
      (Game.succProbability (eufCmaGame P.toPairingGroupFamily d
        (savedCoinPlainForger P d machine c e keyC keyD n)) : ℝ) + 1 / 2 ^ n := by
  let idealGame : Game := do
    let (pk, sk) ← P.G₁.toFamily.schnorrIdealKeyGen d
    let (forged, st) ← ProbOracleComp.runWith (plainWordHandler P d sk) (A n pk) ⟨[], [], []⟩
    let (hStar, _) ← (ROMSignature.oracle (P.G₀.Carrier d) forged.msg).run st.tab₀
    let typedPks := forged.pks.map fun w => (P.decode₁ d w).getD 0
    let (wStar, _) ←
      (ROMSignature.oracle (P.G₁.Carrier d → ZMod (P.G₀.order d)) typedPks).run st.tab₁
    return decide forged.pks.Nodup && decide (pk ∈ forged.pks) &&
      decide (forged.msg ∉ st.signed) &&
      forged.pks.all (fun w => P.isElem₁ (d, w)) &&
      P.isElem₀ (d, forged.sig) &&
      decide (multiVerify (P.pair d) (P.G₁.generator d) (fun pk' _ => wStar pk')
        typedPks hStar ((P.decode₀ d forged.sig).getD 0))
  have hclose : CloseTo (plainWordEufCmaGame P n d (A n)) idealGame ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) :=
    (P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).symm.bind_left _
  have hadv := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hideal : Game.succProbability idealGame ≤
      Game.succProbability (eufCmaGame P.toPairingGroupFamily d
        (savedCoinPlainForger P d machine c e keyC keyD n)) := by
    apply Game.succProbability_mono
    rw [eufCmaGame_eq]
    dsimp only [idealGame, PrimeOrderGroupFamily.schnorrIdealKeyGen,
      PrimeOrderGroupFamily.Companion.toFamily, savedCoinPlainForger]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
    refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
    set pk := α • P.G₁.generator d
    have hdecRun :
        ProbOracleComp.runWith (plainWordHandler P d (P.G₁.toFamily.encScalar d α))
            (A n (P.G₁.encode d pk)) ⟨[], [], []⟩ =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ((OracleComp.interpret (gameHandler (P := P.toPairingGroupFamily) (d := d) α)
              (decWordPlainForgery.decode <$>
                OracleComp.interpret (fun req => plainWordQuery P d req.1 req.2)
                  (savedRawWordReplay machine
                    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                    c e keyC keyD (n, P.G₁.encode d pk, coins)))).run ⟨[], [], []⟩) := by
      have h0 := congrArg (PMF.map (Prod.map decWordPlainForgery.decode id))
        (hrun (P.G₁.encode d pk) (hkey pk) (GameState P.toPairingGroupFamily d)
          (plainWordHandler P d (P.G₁.toFamily.encScalar d α)) ⟨[], [], []⟩)
      simp only [← ProbOracleComp.runWith_map, Functor.map_map, decWordPlainForgery.decode_enc,
        id_map', PMF.map_bind] at h0
      rw [h0]
      refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
      rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_map,
        interpret_sumHandler_savedRawWordReplay, OracleComp.interpret_map,
        OracleComp.interpret_interpret]
      congr 3
      funext req
      exact plainWordHandler_encScalar_eq P d α req
    rw [hdecRun, PMF.bind_bind]
    refine PMF.bind_apply_mono_on_support _ true fun coins _ => ?_
    have hmapSplit :
        (fun x => decodePlainForgery P d (decWordPlainForgery.decode x)) <$>
          OracleComp.interpret (fun req => plainWordQuery P d req.1 req.2)
            (savedRawWordReplay machine
              (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
              c e keyC keyD (n, P.G₁.encode d pk, coins)) =
        decodePlainForgery P d <$> (decWordPlainForgery.decode <$>
          OracleComp.interpret (fun req => plainWordQuery P d req.1 req.2)
            (savedRawWordReplay machine
              (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
              c e keyC keyD (n, P.G₁.encode d pk, coins))) := by
      rw [Functor.map_map]
    conv_rhs =>
      dsimp only [bdnRun]
      rw [hmapSplit, OracleComp.interpret_bind, OracleComp.interpret_map,
        StateT.run_bind, StateT.run_map, PMF.monad_map_eq_map, PMF.monad_bind_eq_bind,
        PMF.bind_map, PMF.bind_bind]
    refine PMF.bind_apply_mono_on_support _ true fun ⟨forged, st⟩ _ => ?_
    conv_rhs =>
      simp only [Function.comp_def, Prod.map, decodePlainForgery, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
        gameHandler, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      dsimp only [StateT.run]
      simp only [PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_apply_mono_on_support _ true fun ⟨hStar, tab₀'⟩ _ => ?_
    refine PMF.bind_apply_mono_on_support _ true fun ⟨wStar, tab₁'⟩ _ => ?_
    simp only [PMF.pure_apply]
    split_ifs with h1 h2 h2'
    · exact le_rfl
    · exfalso
      apply h2
      have hwin : (decide forged.pks.Nodup && decide (P.G₁.encode d pk ∈ forged.pks) &&
          decide (forged.msg ∉ st.signed) &&
          forged.pks.all (fun w => P.isElem₁ (d, w)) &&
          P.isElem₀ (d, forged.sig) &&
          decide (multiVerify (P.pair d) (P.G₁.generator d) (fun pk' _ => wStar pk')
            (forged.pks.map fun w => (P.decode₁ d w).getD 0) hStar
            ((P.decode₀ d forged.sig).getD 0))) = true := h1.symm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨⟨⟨⟨⟨hnd, hmem⟩, hfresh⟩, hall⟩, _⟩, hver⟩ := hwin
      have hmapEnc :
          (forged.pks.map fun w => (P.decode₁ d w).getD 0).map (P.G₁.encode d) = forged.pks := by
        rw [List.map_map]
        exact (List.map_congr_left fun w hw => by
          have hdec := P.G₁Dec.encode_decode_getD d w (0 : P.G₁.Carrier d)
          change P.G₁.encode d ((P.decode₁ d w).getD 0) =
            if P.isElem₁ (d, w) = true then w else P.G₁.encode d 0 at hdec
          simpa only [Function.comp_def, id_eq, List.all_eq_true.mp hall w hw,
            ↓reduceIte] using hdec).trans (List.map_id forged.pks)
      have hndT : (forged.pks.map fun w => (P.decode₁ d w).getD 0).Nodup :=
        List.Nodup.of_map (P.G₁.encode d) (hmapEnc.symm ▸ hnd)
      have hmemT : pk ∈ forged.pks.map fun w => (P.decode₁ d w).getD 0 := by
        rw [← hmapEnc, List.mem_map] at hmem
        obtain ⟨u, hu, heq⟩ := hmem
        exact P.G₁.encode_injective d heq ▸ hu
      exact (decide_eq_true (⟨hndT, hmemT, hfresh, hver⟩ :
        Wins (P := P.toPairingGroupFamily) (d := d) pk
          ⟨decodePlainForgery P d forged, hStar, wStar⟩ st.signed)).symm
    · exact zero_le
    · exact zero_le
  refine hadv.trans ?_
  push_cast
  exact add_le_add (mod_cast hideal) le_rfl

/-! ### Word-level structures and lazy-weight Coron + forking adversary -/

/-- Cached word-level `H₀` / `Sign` entry in a BDN forking pass. -/
structure BDNTab₀Entry where
  /-- Queried message word. -/
  msg : List Bool
  /-- Encoded `H₀` digest in `G₀`. -/
  hashWord : List Bool
  /-- Encoded programmed signature in `G₀` (`encode 0` when `marked = true`). -/
  sigWord : List Bool
  /-- Coron coin bit. -/
  marked : Bool
  /-- Coron masking exponent. -/
  exp : ℕ
  deriving DecidableEq

/-- Canonical framed encoding of `BDNTab₀Entry`. -/
enc_structure encBDNTab₀Entry : BDNTab₀Entry where
  msg : encBits,
  hashWord : encBits,
  sigWord : encBits,
  marked : encBool,
  exp : encNat

/-- Cached word-level `H₁` list entry recording the step index and optional fork slot. -/
structure BDNTab₁Entry where
  /-- Canonicalized list of encoded `G₁` public keys. -/
  pks : List (List Bool)
  /-- Clamped step index `min count bankLen` identifying this list's lazy weight table. -/
  stepIdx : ℕ
  /-- Assigned fork-oracle position `some j` when `u₁ ∈ pks` and `j < ansLen`, else `none`. -/
  forkIdx : Option ℕ
  /-- Reduced fork-oracle answer `ans[j] % q` when `forkIdx = some j`, else `0`. -/
  forkVal : ℕ
  deriving DecidableEq

/-- Canonical framed encoding of `BDNTab₁Entry`. -/
enc_structure encBDNTab₁Entry : BDNTab₁Entry where
  pks : (encList encBits),
  stepIdx : encNat,
  forkIdx : (encSilentOption encNat),
  forkVal : encNat

/-- One cached lazy weight entry mapping `(stepIdx, pkWord)` to a sampled scalar `< q`. -/
structure BDNWtEntry where
  /-- Step index of the `H₁` weight function. -/
  stepIdx : ℕ
  /-- Canonical encoded `G₁` public key. -/
  pkWord : List Bool
  /-- Sampled weight value modulo `q`. -/
  val : ℕ
  deriving DecidableEq

/-- Canonical framed encoding of `BDNWtEntry`. -/
enc_structure encBDNWtEntry : BDNWtEntry where
  stepIdx : encNat,
  pkWord : encBits,
  val : encNat

/-- Mutable state threaded through one word-level BDN forking pass. -/
structure BDNForkPassState where
  /-- Cached `H₀` / `Sign` entries. -/
  tab₀ : List BDNTab₀Entry
  /-- Cached `H₁` list entries. -/
  tab₁ : List BDNTab₁Entry
  /-- Messages queried to `Sign`. -/
  signed : List (List Bool)
  /-- Whether a `Sign` query hit a `marked = true` entry. -/
  aborted : Bool
  /-- Number of `Spec` queries processed so far. -/
  count : ℕ
  /-- Number of forking `H₁` queries processed so far. -/
  nq : ℕ
  /-- Unconsumed tail of the presampled Coron `(coin, exp)` bank. -/
  remBank : List BLSBankSample
  /-- Unconsumed tail of the forking answer list. -/
  remAns : List ℕ
  /-- Shared lazy weight cache across Pass 1 and Pass 2. -/
  wtCache : List BDNWtEntry
  deriving DecidableEq

/-- Canonical framed encoding of `BDNForkPassState`. -/
enc_structure encBDNForkPassState : BDNForkPassState where
  tab₀ : (encList encBDNTab₀Entry),
  tab₁ : (encList encBDNTab₁Entry),
  signed : (encList encBits),
  aborted : encBool,
  count : encNat,
  nq : encNat,
  remBank : (encList encBLSBankSample),
  remAns : (encList encNat),
  wtCache : (encList encBDNWtEntry)

/-- Caller bundle passed into `bdnForkPass`. -/
structure BDNForkCaller (P : PairingGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Pairing group description. -/
  groupParameters : P.G₀.Desc
  /-- Encoded `u₀ = α • g₀`. -/
  leftZeroWord : List Bool
  /-- Encoded `u₁ = α • g₁`. -/
  leftOneWord : List Bool
  /-- Encoded `v₀ = β • g₀`. -/
  rightZeroWord : List Bool
  /-- Forger's presampled coin tape. -/
  forgerCoins : List Bool
  /-- Presampled Coron `(coin, exp)` bank. -/
  bank : List BLSBankSample
  /-- Forking answer list for this pass. -/
  ans : List ℕ
  /-- Initial lazy weight cache (empty on Pass 1, Pass 1's final cache on Pass 2). -/
  initWtCache : List BDNWtEntry

/-- Canonical framed encoding of `BDNForkCaller`. -/
enc_structure encBDNForkCaller (P : PairingGroupFamily) : BDNForkCaller P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  leftZeroWord : encBits,
  leftOneWord : encBits,
  rightZeroWord : encBits,
  forgerCoins : encBits,
  bank : (encList encBLSBankSample),
  ans : (encList encNat),
  initWtCache : (encList encBDNWtEntry)

/-- Word-level output of one BDN forking pass, carrying the updated lazy weight cache. -/
structure BDNForkOutWord where
  /-- Validly named fork index, or `none` if the pass did not produce a usable forgery. -/
  forkIdx : Option ℕ
  /-- Challenge public-key weight `w(pk*) % q`. -/
  pkWeight : ℕ
  /-- Coron exponent `r` for `H₀(m*) = r • v₀`. -/
  exp : ℕ
  /-- Canonicalized forged signature word in `G₀`. -/
  sigWord : List Bool
  /-- Final lazy weight cache after the pass. -/
  wtCache : List BDNWtEntry
  deriving DecidableEq

/-- Canonical framed encoding of `BDNForkOutWord`. -/
enc_structure encBDNForkOutWord : BDNForkOutWord where
  forkIdx : (encSilentOption encNat),
  pkWeight : encNat,
  exp : encNat,
  sigWord : encBits,
  wtCache : (encList encBDNWtEntry)

/-- Input to the word-level aggregate-key loop `bdnAggLoop`. -/
structure BDNAggLoopInput (P : PairingGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Pairing group description. -/
  groupParameters : P.G₀.Desc
  /-- Encoded challenge key `u₁`. -/
  leftOneWord : List Bool
  /-- Length of the presampled Coron bank. -/
  bankLen : ℕ
  /-- `H₁` entry for `pksCanon`. -/
  pksEntry : BDNTab₁Entry
  /-- Canonicalized list of public keys to aggregate. -/
  pksCanon : List (List Bool)
  /-- Initial lazy weight cache. -/
  initWtCache : List BDNWtEntry

/-- Canonical framed encoding of `BDNAggLoopInput`. -/
enc_structure encBDNAggLoopInput (P : PairingGroupFamily) : BDNAggLoopInput P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  leftOneWord : encBits,
  bankLen : encNat,
  pksEntry : encBDNTab₁Entry,
  pksCanon : (encList encBits),
  initWtCache : (encList encBDNWtEntry)

/-- Mutable state of the aggregate-key loop `bdnAggLoop`. -/
structure BDNAggState where
  /-- Remaining public keys to fold. -/
  remPks : List (List Bool)
  /-- Running encoded aggregate key in `G₁`. -/
  aggKeyWord : List Bool
  /-- Updated lazy weight cache. -/
  wtCache : List BDNWtEntry
  deriving DecidableEq

/-- Canonical framed encoding of `BDNAggState`. -/
enc_structure encBDNAggState : BDNAggState where
  remPks : (encList encBits),
  aggKeyWord : encBits,
  wtCache : (encList encBDNWtEntry)

private structure BDNExtractInput (P : PairingGroupFamily) where
  groupParameters : P.G₀.Desc
  first : BDNForkOutWord
  second : BDNForkOutWord

private enc_structure encBDNExtractInput (P : PairingGroupFamily) : BDNExtractInput P where
  groupParameters : (P.G₀.encDesc),
  first : encBDNForkOutWord,
  second : encBDNForkOutWord

/-- Canonicalize a `G₀` word, mapping non-canonical words to `P.G₀.encode d 0`. -/
@[expose] def cleanG₀ (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) :
    List Bool :=
  if P.isElem₀ (d, w) then w else P.G₀.encode d 0

/-- Canonicalize a `G₁` word, mapping non-canonical words to `P.G₁.encode d 0`. -/
@[expose] def cleanG₁ (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) :
    List Bool :=
  if P.isElem₁ (d, w) then w else P.G₁.encode d 0

/-- `cleanG₀` equals `P.G₀.encode d ((P.decode₀ d w).getD 0)`. -/
theorem cleanG₀_eq_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) :
    cleanG₀ P d w = P.G₀.encode d ((P.decode₀ d w).getD 0) :=
  (P.toDecodableG₀.encode_decode_getD d w (0 : P.G₀.Carrier d)).symm

/-- `cleanG₁` equals `P.G₁.encode d ((P.decode₁ d w).getD 0)`. -/
theorem cleanG₁_eq_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) :
    cleanG₁ P d w = P.G₁.encode d ((P.decode₁ d w).getD 0) :=
  (P.G₁Dec.encode_decode_getD d w (0 : P.G₁.Carrier d)).symm

/-- Look up message `m` in `tab₀`. -/
@[expose] def lookupTab₀ (tab : List BDNTab₀Entry) (m : List Bool) : Option BDNTab₀Entry :=
  tab.find? fun e => m == e.msg

/-- Look up canonical public-key list `pks` in `tab₁`. -/
@[expose] def lookupTab₁ (tab : List BDNTab₁Entry) (pks : List (List Bool)) :
    Option BDNTab₁Entry :=
  tab.find? fun e => pks == e.pks

/-- Look up `(stepIdx, pkWord)` in the lazy weight cache `wtCache`. -/
@[expose] def lookupWt (cache : List BDNWtEntry) (stepIdx : ℕ) (pkWord : List Bool) :
    Option BDNWtEntry :=
  cache.find? fun e => stepIdx == e.stepIdx && pkWord == e.pkWord

/-- Build a programmed `BDNTab₀Entry` from a Coron sample `s`. -/
@[expose] def makeTab₀Entry (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₀Word v₀Word : List Bool) (m : List Bool) (s : BLSBankSample) : BDNTab₀Entry :=
  let hashWord :=
    if s.coin then P.G₀.smul (d, s.exponent, v₀Word)
    else P.G₀.smul (d, s.exponent, P.G₀.encode d (P.G₀.generator d))
  let sigWord :=
    if s.coin then P.G₀.encode d 0
    else P.G₀.smul (d, s.exponent, u₀Word)
  ⟨m, hashWord, sigWord, s.coin, s.exponent⟩

/-- Look up or lazily sample the key-aggregation weight for `pkCanon` under `entry`. -/
@[expose] noncomputable def lookupOrSampleWt (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (u₁Word : List Bool) (bankLen : ℕ) (entry : BDNTab₁Entry) (pkCanon : List Bool)
    (wtCache : List BDNWtEntry) : ProbComp (ℕ × List BDNWtEntry) :=
  if entry.forkIdx.isSome && (pkCanon == u₁Word) then
    pure (entry.forkVal, wtCache)
  else if entry.stepIdx < bankLen then
    match lookupWt wtCache entry.stepIdx pkCanon with
    | some e => pure (e.val, wtCache)
    | none => do
        let r ← P.G₀.sampleExp n d
        let v := r % P.G₀.order d
        return (v, ⟨entry.stepIdx, pkCanon, v⟩ :: wtCache)
  else
    pure (0, wtCache)

/-- Update `tab₁`, `nq`, and `remAns` for a canonicalized `H₁` list query `LCanon`. -/
@[expose] def bdnStepTab₁ (u₁Word : List Bool) (q bankLen ansLen : ℕ) (LCanon : List (List Bool))
    (st : BDNForkPassState) : BDNTab₁Entry × List BDNTab₁Entry × ℕ × List ℕ :=
  match lookupTab₁ st.tab₁ LCanon with
  | some entry => (entry, st.tab₁, st.nq, st.remAns)
  | none =>
      let idx := min st.count bankLen
      if LCanon.contains u₁Word then
        let val := st.remAns.headD 0 % q
        let fIdx := if st.nq < ansLen then some st.nq else none
        let entry : BDNTab₁Entry := ⟨LCanon, idx, fIdx, val⟩
        (entry, entry :: st.tab₁, st.nq + 1, st.remAns.tail)
      else
        let entry : BDNTab₁Entry := ⟨LCanon, idx, none, 0⟩
        (entry, entry :: st.tab₁, st.nq, st.remAns)

/-- One word-level oracle step of the Coron + forking plain-PK BDN simulator. -/
@[expose] noncomputable def bdnForkWordStep (P : BiDecodablePairingGroupFamily)
    (caller : BDNForkCaller P.toPairingGroupFamily)
    (request : Bool × List Bool) (st : BDNForkPassState) :
    ProbComp (List Bool × BDNForkPassState) :=
  let d := caller.groupParameters
  let q := P.G₀.order d
  let bankSample := st.remBank.headD ⟨false, 0⟩
  match request.1, request.2 with
  | false, m =>
      let found := lookupTab₀ st.tab₀ m
      let entry := found.getD
        (makeTab₀Entry P.toPairingGroupFamily d caller.leftZeroWord caller.rightZeroWord m
          bankSample)
      let tab₀' := if found.isSome then st.tab₀ else entry :: st.tab₀
      pure (entry.sigWord,
        ⟨tab₀', st.tab₁, m :: st.signed, st.aborted || entry.marked,
          st.count + 1, st.nq, st.remBank.tail, st.remAns, st.wtCache⟩)
  | true, [] => pure ([], st)
  | true, false :: m =>
      let found := lookupTab₀ st.tab₀ m
      let entry := found.getD
        (makeTab₀Entry P.toPairingGroupFamily d caller.leftZeroWord caller.rightZeroWord m
          bankSample)
      let tab₀' := if found.isSome then st.tab₀ else entry :: st.tab₀
      pure (entry.hashWord,
        ⟨tab₀', st.tab₁, st.signed, st.aborted,
          st.count + 1, st.nq, st.remBank.tail, st.remAns, st.wtCache⟩)
  | true, true :: req => do
      let dec := (Decoder.bits.pair Decoder.bits.list).decode req
      let pkCanon := cleanG₁ P d dec.1
      let LCanon := dec.2.map (cleanG₁ P d)
      let (entry, tab₁', nq', remAns') :=
        bdnStepTab₁ caller.leftOneWord q caller.bank.length caller.ans.length LCanon st
      let (w, wtCache') ← lookupOrSampleWt P.toPairingGroupFamily caller.secParam d
        caller.leftOneWord caller.bank.length entry pkCanon st.wtCache
      return (encNat w,
        ⟨st.tab₀, tab₁', st.signed, st.aborted,
          st.count + 1, nq', st.remBank.tail, remAns', wtCache'⟩)

/-- Run the guarded saved-coin native forger against `bdnForkWordStep`. -/
@[expose] noncomputable def bdnForkReplayPass (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (caller : BDNForkCaller P.toPairingGroupFamily) :
    ProbComp (List Bool × BDNForkPassState) :=
  let replayProg : FunctionOracleComp Bool (List Bool) :=
    savedRawWordReplay machine (fun op word => ProbOracleComp.query (op, word))
      c e keyC keyD (caller.secParam, caller.leftOneWord, caller.forgerCoins)
  (replayProg.runState (bdnForkWordStep P caller)).run
    ⟨[], [], [], false, 0, 0, caller.bank, caller.ans, caller.initWtCache⟩

/-- One step of the word-level weighted aggregate-key computation. -/
@[expose] noncomputable def bdnAggStep (P : BiDecodablePairingGroupFamily)
    (inp : BDNAggLoopInput P.toPairingGroupFamily) (st : BDNAggState) : ProbComp BDNAggState :=
  match st.remPks with
  | [] => pure st
  | pkW :: rest => do
      let pkClean := cleanG₁ P inp.groupParameters pkW
      let (w, wtCache') ← lookupOrSampleWt P.toPairingGroupFamily inp.secParam inp.groupParameters
        inp.leftOneWord inp.bankLen inp.pksEntry pkClean st.wtCache
      let term := P.G₁.smul (inp.groupParameters, w, pkClean)
      return ⟨rest, P.G₁.add (inp.groupParameters, st.aggKeyWord, term), wtCache'⟩

/-- Compute the weighted aggregate public key of `inp.pksCanon` using the lazy weight cache. -/
@[expose] noncomputable def bdnAggLoop (P : BiDecodablePairingGroupFamily)
    (inp : BDNAggLoopInput P.toPairingGroupFamily) : ProbComp BDNAggState :=
  OracleComp.iterate inp.pksCanon.length (bdnAggStep P inp)
    ⟨inp.pksCanon, P.G₁.encode inp.groupParameters 0, inp.initWtCache⟩

/-- Decidable duplicate-free check on lists of bit-strings. -/
@[expose] def hasNoDupBits : List (List Bool) → Bool
  | [] => true
  | x :: xs => !xs.contains x && hasNoDupBits xs

/-- `hasNoDupBits l = true` iff `l.Nodup`. -/
theorem hasNoDupBits_eq_true_iff : ∀ l : List (List Bool), hasNoDupBits l = true ↔ l.Nodup
  | [] => by simp [hasNoDupBits]
  | x :: xs => by
      simp only [hasNoDupBits, Bool.and_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, List.contains_iff_mem, hasNoDupBits_eq_true_iff xs,
        List.nodup_cons]

/-- Complete single word-level Coron + forking pass: replays `machine`, executes the verifier's
final `H₀` and `H₁` lookups, checks the BDN winning and Coron non-abort predicates (with lazy
weight sampling in `bdnAggLoop`), and returns the fork index, extraction tuple, and updated weight
cache. -/
@[expose] noncomputable def bdnForkPass (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (caller : BDNForkCaller P.toPairingGroupFamily) :
    ProbComp BDNForkOutWord := do
  let d := caller.groupParameters
  let q := P.G₀.order d
  let (rawOut, st₁) ← bdnForkReplayPass P machine c e keyC keyD caller
  let forged := decWordPlainForgery.decode rawOut
  let found₀ := lookupTab₀ st₁.tab₀ forged.msg
  let msgEntry := found₀.getD
    (makeTab₀Entry P.toPairingGroupFamily d caller.leftZeroWord caller.rightZeroWord
      forged.msg (st₁.remBank.headD ⟨false, 0⟩))
  let tab₀₂ := if found₀.isSome then st₁.tab₀ else msgEntry :: st₁.tab₀
  let st₂ : BDNForkPassState :=
    ⟨tab₀₂, st₁.tab₁, st₁.signed, st₁.aborted, st₁.count + 1, st₁.nq,
      st₁.remBank.tail, st₁.remAns, st₁.wtCache⟩
  let pksCanon := forged.pks.map (cleanG₁ P d)
  let (pksEntry, _, nqFinal, _) :=
    bdnStepTab₁ caller.leftOneWord q caller.bank.length caller.ans.length pksCanon st₂
  let budget := savedCoinBudget c e keyC keyD caller.secParam
  let Q := budget + 1
  match pksEntry.forkIdx with
  | none => return ⟨none, 0, 0, P.G₀.encode d 0, st₂.wtCache⟩
  | some j =>
      if decide (j < nqFinal) && decide (j < Q) && decide (pksCanon.length ≤ budget) &&
          hasNoDupBits pksCanon && pksCanon.contains caller.leftOneWord &&
          !st₂.signed.contains forged.msg && !st₂.aborted &&
          (msgEntry.hashWord == P.G₀.smul (d, msgEntry.exp, caller.rightZeroWord)) &&
          decide (msgEntry.exp % q ≠ 0) then
        let aggSt ← bdnAggLoop P
          ⟨caller.secParam, d, caller.leftOneWord, caller.bank.length,
            pksEntry, pksCanon, st₂.wtCache⟩
        let sigWord := cleanG₀ P d forged.sig
        let verOk :=
          P.pairEncoded (d, sigWord, P.G₁.encode d (P.G₁.generator d)) ==
            P.pairEncoded (d, msgEntry.hashWord, aggSt.aggKeyWord)
        if verOk then
          return ⟨some j, pksEntry.forkVal, msgEntry.exp, sigWord, aggSt.wtCache⟩
        else
          return ⟨none, 0, 0, P.G₀.encode d 0, aggSt.wtCache⟩
      else
        return ⟨none, 0, 0, P.G₀.encode d 0, st₂.wtCache⟩

/-- Word-level Fermat-inversion extractor computing
`(w₁ - w₂)⁻¹ • (r₁⁻¹ • σ₁ - r₂⁻¹ • σ₂)` on encoded `G₀` elements. -/
@[expose] def forkExtractWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (o₁ o₂ : BDNForkOutWord) : List Bool :=
  let q := P.G₀.order d
  let invMod (a : ℕ) : ℕ := if a % q = 0 then 0 else powMod q (a % q) (q - 2)
  let sig₁ := cleanG₀ P d o₁.sigWord
  let sig₂ := cleanG₀ P d o₂.sigWord
  let term₁ := P.G₀.smul (d, invMod o₁.exp, sig₁)
  let term₂ := P.G₀.smul (d, q - 1, P.G₀.smul (d, invMod o₂.exp, sig₂))
  let diffSig := P.G₀.add (d, term₁, term₂)
  let diffW := (o₁.pkWeight % q + (q - o₂.pkWeight % q)) % q
  P.G₀.smul (d, invMod diffW, diffSig)

/-- Explicit uniform strict-PPT two-pass Coron + forking co-CDH adversary certifying
`BDN.forkCoCDHReduction`: on `(u₀, u₁, v₀)`, outputs `0` if `v₀ = 0`; otherwise samples the
forger's coin tape `s`, `K = 3 * budget + 2` dyadic Coron coins (`sampleDyadicCoin budget 1`) and
approximate exponents (`P.G₀.sampleExp n d`), and two `Q = budget + 1`-length answer vectors from
`P.G₀.sampleExp n d`, runs Pass 1 via `bdnForkPass`, reruns Pass 2 sharing the lazy weight cache
`wtCache` on the spliced answer list when Pass 1 validly names an index `j`, and extracts
`(α * β) • g₀` via `forkExtractWord`. -/
@[expose] noncomputable def bdnForkCoCDHAdversary (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) : P.G₀.CoCDHAdversary P.G₁ :=
  fun n d u₀ u₁ v₀ => do
    let u₀Word := P.G₀.encode d u₀
    let u₁Word := P.G₁.encode d u₁
    let v₀Word := P.G₀.encode d v₀
    if v₀Word == P.G₀.encode d 0 then
      return 0
    else
      let budget := savedCoinBudget c e keyC keyD n
      let K := budget + budget + budget + 2
      let Q := budget + 1
      let s ← BitString.sampleList budget
      let cs ← OracleComp.replicate K (ProbComp.sampleDyadicCoin budget 1)
      let rhos ← OracleComp.replicate K (P.G₀.sampleExp n d)
      let ans₁ ← OracleComp.replicate Q (P.G₀.sampleExp n d)
      let ans₂ ← OracleComp.replicate Q (P.G₀.sampleExp n d)
      let bank := (cs.zip rhos).map fun p => BLSBankSample.mk p.1 p.2
      let first ← bdnForkPass P machine c e keyC keyD
        ⟨n, d, u₀Word, u₁Word, v₀Word, s, bank, ans₁, []⟩
      match first.forkIdx with
      | none => return 0
      | some j =>
          let spliced := ans₁.take j ++ ans₂.drop j
          let second ← bdnForkPass P machine c e keyC keyD
            ⟨n, d, u₀Word, u₁Word, v₀Word, s, bank, spliced, first.wtCache⟩
          let q := P.G₀.order d
          if second.forkIdx == some j && decide (ans₁.getD j 0 % q ≠ ans₂.getD j 0 % q) then
            let outWord := forkExtractWord P d first second
            return (P.decode₀ d outWord).getD 0
          else
            return 0

/-! ### Uniform strict-PPT certificate (`isPPT_bdnForkCoCDHAdversary`) -/

private theorem length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length :=
  length_encNat_mono h

private theorem length_encNat_mod_le (a q : ℕ) (hq : 0 < q) :
    (encNat (a % q)).length ≤ (encNat q).length :=
  length_encNat_mono (Nat.le_of_lt (Nat.mod_lt a hq))

private theorem length_encNat_succ_le (a : ℕ) :
    (encNat (a + 1)).length ≤ (encNat a).length + 1 :=
  length_encNat_add_le a 1

private theorem frames_length_le_bdn (w : List Bool) : (frames w).length ≤ w.length := by
  by_cases h : w = []
  · simp [h]
  · rw [frames_of_ne_nil h, List.length_cons]
    have hlt := length_dropDelimited_lt h
    have ih := frames_length_le_bdn (dropDelimited w)
    omega
termination_by w.length

/-- The decoded public-key list of `decWordPlainForgery` has length at most the input word length.
-/
theorem decWordPlainForgery_pks_length_le (w : List Bool) :
    (decWordPlainForgery.decode w).pks.length ≤ w.length := by
  change ((frames (undelimit w)).map Decoder.bits.decode).length ≤ w.length
  rw [List.length_map]
  exact (frames_length_le_bdn _).trans (length_undelimit_le w)

private theorem computableInPolyTime_hasNoDupBits :
    ComputableInPolyTime hasNoDupBits (encList encBits) encBool := by
  have hfn : hasNoDupBits = fun l : List (List Bool) =>
      (l.foldl (fun (acc : Bool × List (List Bool)) x =>
        (acc.1 && !acc.2.contains x, x :: acc.2)) (true, [])).1 := by
    funext l
    suffices ∀ (b : Bool) (seen : List (List Bool)),
        (l.foldl (fun (acc : Bool × List (List Bool)) x =>
          (acc.1 && !acc.2.contains x, x :: acc.2)) (b, seen)).1 =
        (b && l.all (fun x => !seen.contains x) && hasNoDupBits l) by
      have h := this true []
      have hall : (l.all fun _ => true) = true := by induction l <;> simp [*]
      simp only [List.contains_nil, Bool.not_false, Bool.true_and, hall] at h
      exact h.symm
    induction l with
    | nil => intro b seen; simp [hasNoDupBits]
    | cons x xs ih =>
        intro b seen
        simp only [List.foldl_cons, ih, List.all_cons, hasNoDupBits]
        have hcons : xs.all (fun y => !(x :: seen).contains y) =
            (!xs.contains x && xs.all (fun y => !seen.contains y)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_cons, not_or]
          constructor
          · intro h
            exact ⟨fun hx => (h x hx).1 rfl, fun y hy => (h y hy).2⟩
          · rintro ⟨hx, hs⟩ y hy
            exact ⟨fun h => hx (h ▸ hy), hs y hy⟩
        rw [hcons]
        cases b <;> cases seen.contains x <;> cases xs.contains x <;>
          cases xs.all (fun y => !seen.contains y) <;> cases hasNoDupBits xs <;> rfl
  rw [hfn]
  have hfold : ComputableInPolyTime
      (fun l : List (List Bool) =>
        l.foldl (fun (acc : Bool × List (List Bool)) x =>
          (acc.1 && !acc.2.contains x, x :: acc.2)) (true, []))
      (encList encBits) (encProd encBool (encList encBits)) := by
    refine (ComputableInPolyTime.foldlWith_spec
      (encA := encBits)
      (encP := encUnit)
      (par := fun _ : List (List Bool) => ())
      (list := id)
      (init := fun _ => (true, []))
      (step := fun (_ : Unit) (acc : Bool × List (List Bool)) x =>
        (acc.1 && !acc.2.contains x, x :: acc.2))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt)
      (fun _ pre acc => (encList encBits acc.2).length ≤ (encList encBits pre).length)
      (fun _ => le_rfl)
      (fun _ pre acc x _ hinv => by
        simp only [encList_append, List.length_append, encList_cons, encList_nil] at hinv ⊢
        omega)
      (size := fun inp => 2 * (encList encBits inp).length + 16)
      (by simpa only [encUnary_apply, List.length_replicate] using
        (show ComputableInPolyTime
          (fun inp : List (List Bool) => 2 * (encList encBits inp).length + 16)
          (encList encBits) encUnary by realize_ppt).polyBounded_length)
      (fun inp pre acc hpre hinv => by
        have hpreLen : (encList encBits pre).length ≤ (encList encBits inp).length :=
          length_encList_sublist encBits hpre.sublist
        have hbool : (encBool acc.1).length = 1 := by cases acc.1 <;> rfl
        enc_len)).1
  exact (ComputableInPolyTime.fst encBool (encList encBits)).comp hfold

attribute [local fun_prop] computableInPolyTime_hasNoDupBits computableInPolyTime_powMod

private structure WtLookupInput (P : PairingGroupFamily) where
  secParam : ℕ
  groupParameters : P.G₀.Desc
  leftOneWord : List Bool
  bankLen : ℕ
  entry : BDNTab₁Entry
  pkCanon : List Bool
  wtCache : List BDNWtEntry

private enc_structure encWtLookupInput (P : PairingGroupFamily) : WtLookupInput P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  leftOneWord : encBits,
  bankLen : encNat,
  entry : encBDNTab₁Entry,
  pkCanon : encBits,
  wtCache : (encList encBDNWtEntry)

private theorem isPPTOn_lookupOrSampleWt (P : PairingGroupFamily) :
    IsPPTOn (encWtLookupInput P) (encProd encNat (encList encBDNWtEntry))
      (fun x => lookupOrSampleWt P x.secParam x.groupParameters x.leftOneWord
        x.bankLen x.entry x.pkCanon x.wtCache) := by
  realize_ppt [lookupOrSampleWt, lookupWt]

@[local fun_prop]
private theorem lookupOrSampleWt_ppt (P : PairingGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → P.G₀.Desc} {u₁ : γ → List Bool} {bankLen : γ → ℕ}
    {entry : γ → BDNTab₁Entry} {pkCanon : γ → List Bool} {wtCache : γ → List BDNWtEntry}
    (hn : ComputableInPolyTime n encIn encUnary) (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hu₁ : ComputableInPolyTime u₁ encIn encBits) (hb : ComputableInPolyTime bankLen encIn encNat)
    (he : ComputableInPolyTime entry encIn encBDNTab₁Entry)
    (hpk : ComputableInPolyTime pkCanon encIn encBits)
    (hwt : ComputableInPolyTime wtCache encIn (encList encBDNWtEntry)) :
    IsPPTOn encIn (encProd encNat (encList encBDNWtEntry))
      (fun x => lookupOrSampleWt P (n x) (d x) (u₁ x) (bankLen x) (entry x) (pkCanon x)
        (wtCache x)) :=
  (isPPTOn_lookupOrSampleWt P).preprocess
    (prepare := fun x => ⟨n x, d x, u₁ x, bankLen x, entry x, pkCanon x, wtCache x⟩)
    (by realize_ppt)

private theorem computableInPolyTime_mapCleanG₁ (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List (List Bool) => p.2.map (cleanG₁ P p.1))
      (encProd P.G₀.encDesc (encList encBits)) (encList encBits) :=
  ComputableInPolyTime.mapWith
    (f := fun q : P.G₀.Desc × List Bool => cleanG₁ P q.1 q.2)
    (par := Prod.fst) (list := Prod.snd)
    (by realize_ppt [cleanG₁]) (by realize_ppt) (by realize_ppt)

@[local fun_prop]
private theorem mapCleanG₁_polyTime (P : BiDecodablePairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → P.G₀.Desc} {l : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hl : ComputableInPolyTime l encIn (encList encBits)) :
    ComputableInPolyTime (fun x => (l x).map (cleanG₁ P (d x))) encIn (encList encBits) :=
  (computableInPolyTime_mapCleanG₁ P).comp (hd.prod hl)

@[local fun_prop]
private theorem cleanG₀_polyTime (P : BiDecodablePairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → P.G₀.Desc} {w : γ → List Bool}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => cleanG₀ P (d x) (w x)) encIn encBits :=
  (show ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => cleanG₀ P p.1 p.2)
    (encProd P.G₀.encDesc encBits) encBits by realize_ppt [cleanG₀]).comp (hd.prod hw)

@[local fun_prop]
private theorem cleanG₁_polyTime (P : BiDecodablePairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → P.G₀.Desc} {w : γ → List Bool}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => cleanG₁ P (d x) (w x)) encIn encBits :=
  (show ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => cleanG₁ P p.1 p.2)
    (encProd P.G₀.encDesc encBits) encBits by realize_ppt [cleanG₁]).comp (hd.prod hw)

@[local fun_prop]
private theorem lookupTab₀_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {tab : γ → List BDNTab₀Entry} {m : γ → List Bool}
    (ht : ComputableInPolyTime tab encIn (encList encBDNTab₀Entry))
    (hm : ComputableInPolyTime m encIn encBits) :
    ComputableInPolyTime (fun x => lookupTab₀ (tab x) (m x)) encIn
      (encSilentOption encBDNTab₀Entry) :=
  (show ComputableInPolyTime (fun p : List BDNTab₀Entry × List Bool => lookupTab₀ p.1 p.2)
    (encProd (encList encBDNTab₀Entry) encBits) (encSilentOption encBDNTab₀Entry) by
    realize_ppt [lookupTab₀]).comp (ht.prod hm)

@[local fun_prop]
private theorem makeTab₀Entry_polyTime (P : PairingGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → P.G₀.Desc} {u₀ v₀ m : γ → List Bool} {s : γ → BLSBankSample}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) (hu₀ : ComputableInPolyTime u₀ encIn encBits)
    (hv₀ : ComputableInPolyTime v₀ encIn encBits) (hm : ComputableInPolyTime m encIn encBits)
    (hs : ComputableInPolyTime s encIn encBLSBankSample) :
    ComputableInPolyTime (fun x => makeTab₀Entry P (d x) (u₀ x) (v₀ x) (m x) (s x))
      encIn encBDNTab₀Entry :=
  (show ComputableInPolyTime
    (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × BLSBankSample =>
      makeTab₀Entry P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (encProd P.G₀.encDesc (encProd encBits (encProd encBits (encProd encBits encBLSBankSample))))
    encBDNTab₀Entry by realize_ppt [makeTab₀Entry]).comp
      (hd.prod (hu₀.prod (hv₀.prod (hm.prod hs))))

private structure BDNStepTab₁Input where
  leftOneWord : List Bool
  order : ℕ
  bankLen : ℕ
  ansLen : ℕ
  pksCanon : List (List Bool)
  state : BDNForkPassState

private enc_structure encBDNStepTab₁Input : BDNStepTab₁Input where
  leftOneWord : encBits,
  order : encNat,
  bankLen : encNat,
  ansLen : encNat,
  pksCanon : (encList encBits),
  state : encBDNForkPassState

private theorem computableInPolyTime_bdnStepTab₁ :
    ComputableInPolyTime
      (fun x : BDNStepTab₁Input =>
        bdnStepTab₁ x.leftOneWord x.order x.bankLen x.ansLen x.pksCanon x.state)
      encBDNStepTab₁Input
      (encProd encBDNTab₁Entry
        (encProd (encList encBDNTab₁Entry) (encProd encNat (encList encNat)))) := by
  have _ : ComputableInPolyTime (fun x : BDNStepTab₁Input => min x.state.count x.bankLen)
      encBDNStepTab₁Input encNat :=
    ComputableInPolyTime.binary_min' (by realize_ppt) (by realize_ppt)
  realize_ppt [bdnStepTab₁, lookupTab₁]

@[local fun_prop]
private theorem bdnStepTab₁_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {u₁ : γ → List Bool} {q bankLen ansLen : γ → ℕ}
    {LCanon : γ → List (List Bool)} {st : γ → BDNForkPassState}
    (hu₁ : ComputableInPolyTime u₁ encIn encBits)
    (hq : ComputableInPolyTime q encIn encNat)
    (hb : ComputableInPolyTime bankLen encIn encNat)
    (ha : ComputableInPolyTime ansLen encIn encNat)
    (hL : ComputableInPolyTime LCanon encIn (encList encBits))
    (hst : ComputableInPolyTime st encIn encBDNForkPassState) :
    ComputableInPolyTime
      (fun x => bdnStepTab₁ (u₁ x) (q x) (bankLen x) (ansLen x) (LCanon x) (st x)) encIn
      (encProd encBDNTab₁Entry
        (encProd (encList encBDNTab₁Entry) (encProd encNat (encList encNat)))) :=
  computableInPolyTime_bdnStepTab₁.comp
    (show ComputableInPolyTime
      (fun x => (⟨u₁ x, q x, bankLen x, ansLen x, LCanon x, st x⟩ : BDNStepTab₁Input))
      encIn encBDNStepTab₁Input by realize_ppt)

private theorem isPPTOn_bdnForkWordStep (P : BiDecodablePairingGroupFamily) :
    IsPPTOn
      (encHandlerCall (encBDNForkCaller P.toPairingGroupFamily) (encFinEnum Bool)
        encBDNForkPassState)
      (encProd encBits encBDNForkPassState)
      (fun p => bdnForkWordStep P p.1 p.2.1 p.2.2) := by
  have _ : ComputableInPolyTime
      (fun p : BDNForkCaller P.toPairingGroupFamily × (Bool × List Bool) × BDNForkPassState =>
        p.2.1.1)
      (encHandlerCall (encBDNForkCaller P.toPairingGroupFamily) (encFinEnum Bool)
        encBDNForkPassState) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum Bool) (encOut := encBool) id).comp
      (by realize_ppt [encHandlerCall])
  have _ := (Decoder.bits.pair Decoder.bits.list).computableInPolyTime
  have hstepEq :
      (fun p : BDNForkCaller P.toPairingGroupFamily × (Bool × List Bool) × BDNForkPassState =>
        bdnForkWordStep P p.1 p.2.1 p.2.2) =
      fun p =>
        if !p.2.1.1 then
          let caller := p.1
          let m := p.2.1.2
          let st := p.2.2
          let found := lookupTab₀ st.tab₀ m
          let entry := found.getD
            (makeTab₀Entry P.toPairingGroupFamily caller.groupParameters caller.leftZeroWord
              caller.rightZeroWord m (st.remBank.headD ⟨false, 0⟩))
          let tab₀' := if found.isSome then st.tab₀ else entry :: st.tab₀
          pure (entry.sigWord,
            ⟨tab₀', st.tab₁, m :: st.signed, st.aborted || entry.marked,
              st.count + 1, st.nq, st.remBank.tail, st.remAns, st.wtCache⟩)
        else if p.2.1.2.isEmpty then
          pure ([], p.2.2)
        else if !p.2.1.2.headD false then
          let caller := p.1
          let m := p.2.1.2.tail
          let st := p.2.2
          let found := lookupTab₀ st.tab₀ m
          let entry := found.getD
            (makeTab₀Entry P.toPairingGroupFamily caller.groupParameters caller.leftZeroWord
              caller.rightZeroWord m (st.remBank.headD ⟨false, 0⟩))
          let tab₀' := if found.isSome then st.tab₀ else entry :: st.tab₀
          pure (entry.hashWord,
            ⟨tab₀', st.tab₁, st.signed, st.aborted,
              st.count + 1, st.nq, st.remBank.tail, st.remAns, st.wtCache⟩)
        else do
          let caller := p.1
          let request := p.2.1
          let st := p.2.2
          let d := caller.groupParameters
          let q := P.G₀.order d
          let dec := (Decoder.bits.pair Decoder.bits.list).decode request.2.tail
          let pkCanon := cleanG₁ P d dec.1
          let LCanon := dec.2.map (cleanG₁ P d)
          let (entry, tab₁', nq', remAns') :=
            bdnStepTab₁ caller.leftOneWord q caller.bank.length caller.ans.length LCanon st
          let (w, wtCache') ← lookupOrSampleWt P.toPairingGroupFamily caller.secParam d
            caller.leftOneWord caller.bank.length entry pkCanon st.wtCache
          return (encNat w,
            ⟨st.tab₀, tab₁', st.signed, st.aborted,
              st.count + 1, nq', st.remBank.tail, remAns', wtCache'⟩) := by
    funext ⟨caller, ⟨op, word⟩, st⟩
    cases op with
    | false => rfl
    | true =>
        cases word with
        | nil => rfl
        | cons b rest => cases b <;> rfl
  rw [hstepEq]
  realize_ppt [encHandlerCall]

private theorem mem_support_lookupOrSampleWt_bounds (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (u₁Word : List Bool) (bankLen : ℕ) (entry : BDNTab₁Entry)
    (pkCanon : List Bool) (wtCache : List BDNWtEntry) {w : ℕ} {wtCache' : List BDNWtEntry}
    (hwt : (w, wtCache') ∈ (ProbComp.eval
      (lookupOrSampleWt P.toPairingGroupFamily n d u₁Word bankLen entry pkCanon wtCache)).support)
    {wtMax : ℕ} (hqLe : (encNat (P.G₀.order d)).length + 1 ≤ wtMax)
    (hfork : (encNat entry.forkVal).length ≤ wtMax)
    (hinv : ∀ e ∈ wtCache, (encNat e.val).length ≤ wtMax)
    (hpkLen : pkCanon.length ≤ P.G₁.toFamily.elemLenBound d) :
    (encNat w).length ≤ wtMax ∧
    (∀ e ∈ wtCache', (encNat e.val).length ≤ wtMax) ∧
    (encList encBDNWtEntry wtCache').length ≤
      (encList encBDNWtEntry wtCache).length +
        4 * (encNat bankLen).length + 4 * P.G₁.toFamily.elemLenBound d +
        2 * (encNat (P.G₀.order d)).length + 16 := by
  unfold lookupOrSampleWt at hwt
  split_ifs at hwt with h1 h2
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hwt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwt
    exact ⟨hfork, hinv, by omega⟩
  · cases hlw : lookupWt wtCache entry.stepIdx pkCanon with
    | some e =>
        simp only [hlw, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hwt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwt
        exact ⟨hinv e (List.mem_of_find?_eq_some hlw), hinv, by omega⟩
    | none =>
        simp only [hlw, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hwt
        obtain ⟨r, _, hpair⟩ := hwt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hv0 : (encNat (r % P.G₀.order d)).length ≤ (encNat (P.G₀.order d)).length :=
          length_encNat_mod_le r (P.G₀.order d) (P.G₀.prime_order d).pos
        have hv : (encNat (r % P.G₀.order d)).length ≤ (encNat (P.G₀.order d)).length + 1 :=
          hv0.trans (Nat.le_succ _)
        have hstLen : (encNat entry.stepIdx).length ≤ (encNat bankLen).length :=
          length_encNat_le_of_le (Nat.le_of_lt h2)
        refine ⟨hv.trans hqLe, fun e he =>
          (List.mem_cons.mp he).elim (fun h => h ▸ hv.trans hqLe) (hinv e), ?_⟩
        rw [encList_cons, List.length_append, length_delimit]
        enc_len [encBDNWtEntry_apply]
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hwt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwt
    have h0 : (encNat 0).length ≤ (encNat (P.G₀.order d)).length + 1 := by simp [encNat]
    exact ⟨h0.trans hqLe, hinv, by omega⟩

private theorem isPPTOn_bdnForkReplayPass (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encBDNForkCaller P.toPairingGroupFamily) (encProd encBits encBDNForkPassState)
      (bdnForkReplayPass P machine c e keyC keyD) := by
  unfold bdnForkReplayPass
  let Caller := BDNForkCaller P.toPairingGroupFamily
  let bankMax (c : Caller) : ℕ :=
    (encList encBLSBankSample c.bank).length + (encBLSBankSample ⟨false, 0⟩).length
  let qLen (c : Caller) : ℕ := (encNat (P.G₀.order c.groupParameters)).length + 1
  let e₀Len (c : Caller) : ℕ := P.G₀.elemLenBound c.groupParameters
  let e₁Len (c : Caller) : ℕ := P.G₁.toFamily.elemLenBound c.groupParameters
  obtain ⟨cS, dS, hlenS⟩ := (show ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × BLSBankSample =>
        let e := makeTab₀Entry P.toPairingGroupFamily p.1 p.2.1 p.2.2.1 [] p.2.2.2
        (e.hashWord, e.sigWord))
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBLSBankSample)))
      (encProd encBits encBits) by realize_ppt [makeTab₀Entry]).polyBounded_length.exists_le
  let argLen (c : Caller) : ℕ :=
    2 * (P.G₀.encDesc c.groupParameters).length + 2 * c.leftZeroWord.length +
      2 * c.rightZeroWord.length + bankMax c + 64
  let entry₀Bound (c : Caller) : ℕ := cS * (argLen c + 1) ^ dS + e₀Len c + 16
  let wtValMax (c : Caller) : ℕ := qLen c + (encList encBDNWtEntry c.initWtCache).length
  let resFinal (c : Caller) (req : List Bool) : ℕ :=
    64 * (req.length * (2 * e₁Len c + 4)) + 64 * req.length + 64 * entry₀Bound c +
      64 * e₁Len c + 64 * wtValMax c + 64 * bankMax c +
      64 * (encNat c.bank.length).length + 64 * (encNat c.ans.length).length + 512
  let ok₀ (c : Caller) (e : BDNTab₀Entry) : Prop :=
    e.hashWord.length ≤ entry₀Bound c ∧ e.sigWord.length ≤ entry₀Bound c ∧
      (encNat e.exp).length ≤ bankMax c
  let invFinal (c : Caller) (st : BDNForkPassState) : Prop :=
    (∀ entry ∈ st.tab₀, ok₀ c entry) ∧ (∀ entry ∈ st.tab₁, (encNat entry.forkVal).length ≤ qLen c) ∧
    (encList encBLSBankSample st.remBank).length ≤ (encList encBLSBankSample c.bank).length ∧
    (encList encNat st.remAns).length ≤ (encList encNat c.ans).length ∧
    (∀ entry ∈ st.wtCache, (encNat entry.val).length ≤ wtValMax c)
  have hdecPair (w : List Bool) :
      ((Decoder.bits.pair Decoder.bits.list).decode w).2.length ≤ w.length := by
    change ((frames (dropDelimited w)).map Decoder.bits.decode).length ≤ w.length
    rw [List.length_map]; exact (frames_length_le_bdn _).trans (length_dropDelimited_le w)
  have hclean₁Len (d : P.G₀.Desc) (w : List Bool) :
      (cleanG₁ P d w).length ≤ P.G₁.toFamily.elemLenBound d := by
    rw [cleanG₁_eq_encode]; exact P.G₁.toFamily.length_encode_le_elemLenBound d _
  have hgp : ComputableInPolyTime (fun p : Caller × List Bool => p.1.groupParameters)
      (encProd (encBDNForkCaller P.toPairingGroupFamily) encBits) P.G₀.encDesc := by realize_ppt
  refine IsOraclePPTOn.isPPTOn_runState (isOraclePPTOn_savedRawWordReplay machine c e keyC keyD)
    (prepare := fun c : Caller => (c.secParam, c.leftOneWord, c.forgerCoins))
    (by realize_ppt [encReplayInput]) (isPPTOn_bdnForkWordStep P)
    (initial := fun c : Caller => ⟨[], [], [], false, 0, 0, c.bank, c.ans, c.initWtCache⟩)
    (by realize_ppt) invFinal
    (fun caller => ⟨(by simp), (by simp), le_rfl, le_rfl, fun _ he => by
      have hmem := length_le_encList_of_mem encBDNWtEntry he
      enc_len [wtValMax, encBDNWtEntry_apply] at hmem ⊢⟩)
    (resources := resFinal)
    (by
      have _ := P.G₀.computableInPolyTime_elemLenBound hgp
      have _ := P.G₁.toFamily.computableInPolyTime_elemLenBound hgp
      realize_ppt [resFinal, entry₀Bound, argLen, bankMax, wtValMax, qLen, e₀Len, e₁Len]) ?_
  intro caller request state hinv result hres
  have hbool (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
  have htailBank := length_encList_sublist encBLSBankSample state.remBank.tail_sublist
  have hcountStep := length_encNat_succ_le state.count
  have hsampleLen : (encBLSBankSample (state.remBank.headD ⟨false, 0⟩)).length ≤ bankMax caller :=
    (length_encBLSBankSample_headD_le state.remBank).trans (Nat.add_le_add_right hinv.2.2.1 _)
  have hexpLen : (encNat (state.remBank.headD ⟨false, 0⟩).exponent).length ≤ bankMax caller := by
    have _ := hbool (state.remBank.headD ⟨false, 0⟩).coin
    enc_len [encBLSBankSample_apply] at hsampleLen ⊢
  have htab₀Step (msg : List Bool) :
      let found := lookupTab₀ state.tab₀ msg
      let mk := makeTab₀Entry P.toPairingGroupFamily caller.groupParameters
        caller.leftZeroWord caller.rightZeroWord msg (state.remBank.headD ⟨false, 0⟩)
      let entry := found.getD mk
      ok₀ caller entry ∧
      (∀ e ∈ (if found.isSome then state.tab₀ else entry :: state.tab₀), ok₀ caller e) ∧
      (encList encBDNTab₀Entry (if found.isSome then state.tab₀ else entry :: state.tab₀)).length ≤
        (encList encBDNTab₀Entry state.tab₀).length +
          4 * msg.length + 8 * entry₀Bound caller + 4 * bankMax caller + 64 := by
    intro found mk entry
    have hmake : ok₀ caller mk := by
      have harg : (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBLSBankSample))
          (caller.groupParameters, caller.leftZeroWord, caller.rightZeroWord,
            state.remBank.headD ⟨false, 0⟩)).length ≤ argLen caller := by enc_len [argLen]
      have hpow := (hlenS (caller.groupParameters, caller.leftZeroWord, caller.rightZeroWord,
        state.remBank.headD ⟨false, 0⟩)).trans
        (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (Nat.add_le_add_right harg 1) dS))
      refine ⟨?_, ?_, hexpLen⟩ <;> enc_len [entry₀Bound, mk, makeTab₀Entry] at hpow ⊢
    have hentry : ok₀ caller entry := by
      cases hf : found with
      | some e => simpa [entry, hf] using hinv.1 e (List.mem_of_find?_eq_some hf)
      | none => simpa [entry, hf] using hmake
    refine ⟨hentry, fun e he => by
      split_ifs at he
      · exact hinv.1 e he
      · exact (List.mem_cons.mp he).elim (fun h => h ▸ hentry) (hinv.1 e), ?_⟩
    split_ifs
    · omega
    · have _ := hbool entry.marked
      have hmsgEq : entry.msg = msg := by
        cases hf : found with
        | some e =>
            have hEq := beq_iff_eq.mp (List.find?_some (p := fun x => msg == BDNTab₀Entry.msg x) hf)
            simpa [entry, hf] using hEq.symm
        | none => simp [entry, hf, mk, makeTab₀Entry]
      rw [encList_cons, List.length_append, length_delimit]
      enc_len [encBDNTab₀Entry_apply, hmsgEq, ok₀]
  rcases request with ⟨false | true, word⟩
  · simp only [bdnForkWordStep, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
    obtain ⟨hentry, htab₀Inv, htab₀Len⟩ := htab₀Step word
    have hsigLen : (encList encBits (word :: state.signed)).length ≤
        (encList encBits state.signed).length + 2 * word.length + 1 := by
      rw [encList_cons, List.length_append, length_delimit]; enc_len
    have _ := hbool state.aborted
    have _ := hbool (state.aborted || ((lookupTab₀ state.tab₀ word).getD
      (makeTab₀Entry P.toPairingGroupFamily caller.groupParameters caller.leftZeroWord
        caller.rightZeroWord word (state.remBank.headD ⟨false, 0⟩))).marked)
    refine ⟨⟨htab₀Inv, hinv.2.1, htailBank.trans hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩,
      by have := hentry.2.1; dsimp only [resFinal]; omega, ?_⟩
    enc_len [encBDNForkPassState_apply, resFinal]
  · rcases word with _ | ⟨false | true, rest⟩
    · simp only [bdnForkWordStep, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
      exact ⟨hinv, Nat.zero_le _, Nat.le_add_right _ _⟩
    · simp only [bdnForkWordStep, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres; subst hres
      obtain ⟨hentry, htab₀Inv, htab₀Len⟩ := htab₀Step rest
      have hrestL : rest.length ≤ (false :: rest).length := Nat.le_succ _
      refine ⟨⟨htab₀Inv, hinv.2.1, htailBank.trans hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩,
        by have := hentry.1; dsimp only [resFinal]; omega, ?_⟩
      enc_len [encBDNForkPassState_apply, resFinal]
    · simp only [bdnForkWordStep, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
      obtain ⟨⟨w, wtCache'⟩, hwt, rfl⟩ := hres
      set dec := (Decoder.bits.pair Decoder.bits.list).decode rest
      set d := caller.groupParameters
      set q := P.G₀.order d
      set pkCanon := cleanG₁ P d dec.1
      set LCanon := dec.2.map (cleanG₁ P d)
      have hpkLen : pkCanon.length ≤ e₁Len caller := hclean₁Len d dec.1
      have hLLen : (encList encBits LCanon).length ≤ rest.length * (2 * e₁Len caller + 4) :=
        (length_encList_le_mul encBits (b := e₁Len caller) (by simpa [LCanon] using hdecPair rest)
          fun x hx => by obtain ⟨w', _, rfl⟩ := List.mem_map.mp hx; exact hclean₁Len d w').trans
          (Nat.mul_le_mul_left _ (by omega))
      rcases hstep : bdnStepTab₁ caller.leftOneWord q caller.bank.length caller.ans.length
          LCanon state with ⟨entry, tab₁', nq', remAns'⟩
      have htab₁Props :
          (∀ e ∈ tab₁', (encNat e.forkVal).length ≤ qLen caller) ∧
          (encNat entry.forkVal).length ≤ qLen caller ∧
          (encList encBDNTab₁Entry tab₁').length ≤ (encList encBDNTab₁Entry state.tab₁).length +
            4 * (encList encBits LCanon).length + 4 * (encNat caller.bank.length).length +
            4 * (encNat caller.ans.length).length + 4 * qLen caller + 64 ∧
          (encNat nq').length ≤ (encNat state.nq).length + 1 ∧
          (encList encNat remAns').length ≤ (encList encNat state.remAns).length := by
        unfold bdnStepTab₁ at hstep
        cases hl : lookupTab₁ state.tab₁ LCanon with
        | some e =>
            simp only [hl, Prod.mk.injEq] at hstep; obtain ⟨rfl, rfl, rfl, rfl⟩ := hstep
            exact ⟨hinv.2.1, hinv.2.1 e (List.mem_of_find?_eq_some hl), by omega,
              Nat.le_succ _, le_rfl⟩
        | none =>
            have hminLen := length_encNat_le_of_le (Nat.min_le_right state.count caller.bank.length)
            by_cases hcont : LCanon.contains caller.leftOneWord = true <;>
              (simp only [hl, hcont, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hstep
               obtain ⟨rfl, rfl, rfl, rfl⟩ := hstep)
            · have hv : (encNat (state.remAns.headD 0 % q)).length ≤ qLen caller :=
                (length_encNat_mod_le _ q (P.G₀.prime_order d).pos).trans (Nat.le_succ _)
              have hfLen : (encSilentOption encNat
                  (if state.nq < caller.ans.length then some state.nq else none)).length ≤
                  (encNat caller.ans.length).length + 2 := by
                split_ifs with hlt
                · have := length_encNat_le_of_le (Nat.le_of_lt hlt)
                  simp only [encSilentOption_some, List.length_cons]; omega
                · simp [encSilentOption]
              refine ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hv) (hinv.2.1 e),
                hv, ?_, length_encNat_succ_le state.nq,
                length_encList_sublist encNat state.remAns.tail_sublist⟩
              rw [encList_cons, List.length_append, length_delimit]
              enc_len [encBDNTab₁Entry_apply]
            · have hv : (encNat 0).length ≤ qLen caller := by simp [encNat, qLen]
              refine ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hv) (hinv.2.1 e),
                hv, ?_, Nat.le_succ _, le_rfl⟩
              rw [encList_cons, List.length_append, length_delimit]
              enc_len [encBDNTab₁Entry_apply, encSilentOption_none]
      obtain ⟨htab₁Inv, hforkLen, htab₁L, hnqL, hremAnsL⟩ := htab₁Props
      have hwtProps := mem_support_lookupOrSampleWt_bounds P caller.secParam d
        caller.leftOneWord caller.bank.length entry pkCanon state.wtCache (hstep ▸ hwt)
        (Nat.le_add_right (qLen caller) _) (hforkLen.trans (Nat.le_add_right _ _))
        hinv.2.2.2.2 hpkLen
      have hqLeWt : qLen caller ≤ wtValMax caller := Nat.le_add_right _ _
      have hwtL := hwtProps.2.2
      have hmulL : rest.length * (2 * e₁Len caller + 4) ≤
          (rest.length + 1) * (2 * e₁Len caller + 4) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      refine ⟨⟨hinv.1, htab₁Inv, htailBank.trans hinv.2.2.1, hremAnsL.trans hinv.2.2.2.1,
        hwtProps.2.1⟩,
        by have := hwtProps.1; dsimp only [resFinal, wtValMax, qLen] at this ⊢; omega, ?_⟩
      dsimp only [d, qLen, e₁Len, Prod.fst, Prod.snd] at hLLen htab₁L hmulL hqLeWt hwtL ⊢
      enc_len [encBDNForkPassState_apply, resFinal, qLen, e₁Len]

private theorem isPPTOn_bdnAggLoop (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encBDNAggLoopInput P.toPairingGroupFamily) encBDNAggState (bdnAggLoop P) := by
  unfold bdnAggLoop
  have hstep : IsPPTOn (encProd (encBDNAggLoopInput P.toPairingGroupFamily) encBDNAggState)
      encBDNAggState (fun p => bdnAggStep P p.1 p.2) := by
    have _ : IsPPTOn (encProd (encBDNAggLoopInput P.toPairingGroupFamily) encBDNAggState)
        (encProd encNat (encList encBDNWtEntry))
        (fun p => lookupOrSampleWt P.toPairingGroupFamily p.1.secParam p.1.groupParameters
          p.1.leftOneWord p.1.bankLen p.1.pksEntry
          (cleanG₁ P p.1.groupParameters (p.2.remPks.headD [])) p.2.wtCache) :=
      (isPPTOn_lookupOrSampleWt P.toPairingGroupFamily).preprocess
        (prepare := fun p : BDNAggLoopInput P.toPairingGroupFamily × BDNAggState =>
          ⟨p.1.secParam, p.1.groupParameters, p.1.leftOneWord, p.1.bankLen,
            p.1.pksEntry, cleanG₁ P p.1.groupParameters (p.2.remPks.headD []), p.2.wtCache⟩)
        (by realize_ppt [cleanG₁])
    have hstepEq :
        (fun p : BDNAggLoopInput P.toPairingGroupFamily × BDNAggState => bdnAggStep P p.1 p.2) =
        fun p =>
          if p.2.remPks.isEmpty then pure p.2
          else do
            let pkClean := cleanG₁ P p.1.groupParameters (p.2.remPks.headD [])
            let (w, wtCache') ← lookupOrSampleWt P.toPairingGroupFamily p.1.secParam
              p.1.groupParameters p.1.leftOneWord p.1.bankLen p.1.pksEntry pkClean p.2.wtCache
            let term := P.G₁.smul (p.1.groupParameters, w, pkClean)
            return ⟨p.2.remPks.tail, P.G₁.add (p.1.groupParameters, p.2.aggKeyWord, term),
              wtCache'⟩ := by
      funext ⟨inp, ⟨rem, agg, cache⟩⟩
      cases rem <;> rfl
    rw [hstepEq]
    realize_ppt [cleanG₁]
  let entryMax (inp : BDNAggLoopInput P.toPairingGroupFamily) : ℕ :=
    4 * (encNat inp.bankLen).length + 4 * P.G₁.toFamily.elemLenBound inp.groupParameters +
      4 * (encNat (P.G₀.order inp.groupParameters)).length + 36
  let sBound (inp : BDNAggLoopInput P.toPairingGroupFamily) : ℕ :=
    2 * (encList encBits inp.pksCanon).length + 2 * P.G₁.toFamily.elemLenBound inp.groupParameters +
      2 * ((encList encBDNWtEntry inp.initWtCache).length +
        inp.pksCanon.length * entryMax inp) + 32
  let inv (inp : BDNAggLoopInput P.toPairingGroupFamily) (i : ℕ) (st : BDNAggState) : Prop :=
    (∃ u : P.G₁.Carrier inp.groupParameters, st.aggKeyWord = P.G₁.encode inp.groupParameters u) ∧
    (encList encBits st.remPks).length ≤ (encList encBits inp.pksCanon).length ∧
    (encList encBDNWtEntry st.wtCache).length ≤
      (encList encBDNWtEntry inp.initWtCache).length + i * entryMax inp
  refine (IsPPTOn.iterateWith_spec
    (count := fun inp : BDNAggLoopInput P.toPairingGroupFamily => inp.pksCanon.length)
    (initial := fun inp => ⟨inp.pksCanon, P.G₁.encode inp.groupParameters 0, inp.initWtCache⟩)
    (by realize_ppt) (by realize_ppt) hstep inv
    (fun _ => ⟨⟨0, rfl⟩, le_rfl, by simp⟩) ?_
    (size := sBound)
    (by
      have _ := P.G₁.toFamily.computableInPolyTime_elemLenBound (by realize_ppt :
        ComputableInPolyTime (fun inp : BDNAggLoopInput P.toPairingGroupFamily =>
          inp.groupParameters) (encBDNAggLoopInput P.toPairingGroupFamily) P.G₀.encDesc)
      simpa only [encUnary_apply, List.length_replicate] using
        (show ComputableInPolyTime sBound (encBDNAggLoopInput P.toPairingGroupFamily) encUnary by
          realize_ppt [sBound, entryMax]).polyBounded_length)
    fun inp i st hi ⟨⟨u, hu⟩, hremL, hwtL⟩ => by
      have _ : st.aggKeyWord.length ≤ P.G₁.toFamily.elemLenBound inp.groupParameters :=
        hu ▸ P.G₁.toFamily.length_encode_le_elemLenBound inp.groupParameters u
      have _ : i * entryMax inp ≤ inp.pksCanon.length * entryMax inp :=
        Nat.mul_le_mul_right _ hi
      enc_len [sBound, encBDNAggState_apply]).1
  intro inp i st _ ⟨⟨u, hu⟩, hremL, hwtL⟩ next hnext
  cases hrem : st.remPks with
  | nil =>
      simp only [bdnAggStep, hrem, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
      subst hnext
      exact ⟨⟨u, hu⟩, hremL,
        hwtL.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) _)⟩
  | cons pkW rest =>
      simp only [bdnAggStep, hrem, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hnext
      obtain ⟨⟨w, wtCache'⟩, hwt, rfl⟩ := hnext
      have htail : (encList encBits rest).length ≤ (encList encBits inp.pksCanon).length := by
        have hs : rest.Sublist st.remPks := by rw [hrem]; exact List.sublist_cons_self _ _
        exact (length_encList_sublist encBits hs).trans hremL
      have hpkClean : cleanG₁ P inp.groupParameters pkW =
          P.G₁.encode inp.groupParameters ((P.decode₁ inp.groupParameters pkW).getD 0) :=
        cleanG₁_eq_encode P inp.groupParameters pkW
      have hagg : ∃ u' : P.G₁.Carrier inp.groupParameters,
          P.G₁.add (inp.groupParameters, st.aggKeyWord,
            P.G₁.smul (inp.groupParameters, w, cleanG₁ P inp.groupParameters pkW)) =
          P.G₁.encode inp.groupParameters u' :=
        ⟨u + (w : ZMod (P.G₀.order inp.groupParameters)) •
            (P.decode₁ inp.groupParameters pkW).getD 0, by
          rw [hu, hpkClean, P.G₁.smul_encode, P.G₁.add_encode]⟩
      have hwtGrow : (encList encBDNWtEntry wtCache').length ≤
          (encList encBDNWtEntry st.wtCache).length + entryMax inp := by
        have hpkL : (cleanG₁ P inp.groupParameters pkW).length ≤
            P.G₁.toFamily.elemLenBound inp.groupParameters := by
          rw [hpkClean]
          exact P.G₁.toFamily.length_encode_le_elemLenBound inp.groupParameters _
        let M : ℕ := ((encNat (P.G₀.order inp.groupParameters)).length + 1) +
          (encNat inp.pksEntry.forkVal).length + (encList encBDNWtEntry st.wtCache).length
        have hb := (mem_support_lookupOrSampleWt_bounds P inp.secParam inp.groupParameters
          inp.leftOneWord inp.bankLen inp.pksEntry (cleanG₁ P inp.groupParameters pkW)
          st.wtCache hwt
          (wtMax := M) (by dsimp [M]; omega) (by dsimp [M]; omega)
          (fun e he => by
            have hm := length_le_encList_of_mem encBDNWtEntry he
            enc_len [M, encBDNWtEntry_apply] at hm ⊢)
          hpkL).2.2
        dsimp only [entryMax]; omega
      refine ⟨hagg, htail, ?_⟩
      dsimp only
      rw [Nat.succ_mul]
      omega

private structure BDNForkAggPlan (P : PairingGroupFamily) where
  aggInput : BDNAggLoopInput P
  forkIdx : ℕ
  pkWeight : ℕ
  exp : ℕ
  hashWord : List Bool
  sigWord : List Bool

private enc_structure encBDNForkAggPlan (P : PairingGroupFamily) : BDNForkAggPlan P where
  aggInput : (encBDNAggLoopInput P),
  forkIdx : encNat,
  pkWeight : encNat,
  exp : encNat,
  hashWord : encBits,
  sigWord : encBits

private def bdnForkPrepareAgg (P : BiDecodablePairingGroupFamily) (c e keyC keyD : ℕ)
    (p : BDNForkCaller P.toPairingGroupFamily × List Bool × BDNForkPassState) :
    Option (BDNForkAggPlan P.toPairingGroupFamily) :=
  let caller := p.1
  let rawOut := p.2.1
  let st₁ := p.2.2
  let d := caller.groupParameters
  let q := P.G₀.order d
  let forged := decWordPlainForgery.decode rawOut
  let found₀ := lookupTab₀ st₁.tab₀ forged.msg
  let msgEntry := found₀.getD
    (makeTab₀Entry P.toPairingGroupFamily d caller.leftZeroWord caller.rightZeroWord
      forged.msg (st₁.remBank.headD ⟨false, 0⟩))
  let tab₀₂ := if found₀.isSome then st₁.tab₀ else msgEntry :: st₁.tab₀
  let st₂ : BDNForkPassState :=
    ⟨tab₀₂, st₁.tab₁, st₁.signed, st₁.aborted, st₁.count + 1, st₁.nq,
      st₁.remBank.tail, st₁.remAns, st₁.wtCache⟩
  let pksCanon := forged.pks.map (cleanG₁ P d)
  let (pksEntry, _, nqFinal, _) :=
    bdnStepTab₁ caller.leftOneWord q caller.bank.length caller.ans.length pksCanon st₂
  let budget := savedCoinBudget c e keyC keyD caller.secParam
  let Q := budget + 1
  match pksEntry.forkIdx with
  | none => none
  | some j =>
      if decide (j < nqFinal) && decide (j < Q) && decide (pksCanon.length ≤ budget) &&
          hasNoDupBits pksCanon && pksCanon.contains caller.leftOneWord &&
          !st₂.signed.contains forged.msg && !st₂.aborted &&
          (msgEntry.hashWord == P.G₀.smul (d, msgEntry.exp, caller.rightZeroWord)) &&
          decide (msgEntry.exp % q ≠ 0) then
        some ⟨⟨caller.secParam, d, caller.leftOneWord, caller.bank.length,
          pksEntry, pksCanon, st₂.wtCache⟩,
          j, pksEntry.forkVal, msgEntry.exp, msgEntry.hashWord, cleanG₀ P d forged.sig⟩
      else
        none

private def bdnForkFinalize (P : BiDecodablePairingGroupFamily)
    (plan : BDNForkAggPlan P.toPairingGroupFamily) (aggSt : BDNAggState) : BDNForkOutWord :=
  let d := plan.aggInput.groupParameters
  let verOk :=
    P.pairEncoded (d, plan.sigWord, P.G₁.encode d (P.G₁.generator d)) ==
      P.pairEncoded (d, plan.hashWord, aggSt.aggKeyWord)
  if verOk then
    ⟨some plan.forkIdx, plan.pkWeight, plan.exp, plan.sigWord, aggSt.wtCache⟩
  else
    ⟨none, 0, 0, P.G₀.encode d 0, aggSt.wtCache⟩

private theorem computableInPolyTime_bdnForkPrepareAgg (P : BiDecodablePairingGroupFamily)
    (c e keyC keyD : ℕ) :
    ComputableInPolyTime (bdnForkPrepareAgg P c e keyC keyD)
      (encProd (encBDNForkCaller P.toPairingGroupFamily) (encProd encBits encBDNForkPassState))
      (encSilentOption (encBDNForkAggPlan P.toPairingGroupFamily)) := by
  have _ := decWordPlainForgery.computableInPolyTime
  realize_ppt [bdnForkPrepareAgg]

private theorem computableInPolyTime_bdnForkFinalize (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : BDNForkAggPlan P.toPairingGroupFamily × BDNAggState =>
        bdnForkFinalize P p.1 p.2)
      (encProd (encBDNForkAggPlan P.toPairingGroupFamily) encBDNAggState)
      encBDNForkOutWord := by
  have _ : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool => P.pairEncoded p)
      (encProd P.G₀.encDesc (encProd encBits encBits)) encBits :=
    P.toPairingGroupFamily.computableInPolyTime_pairEncoded
  realize_ppt [bdnForkFinalize]

private theorem isPPTOn_bdnForkPass (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encBDNForkCaller P.toPairingGroupFamily) encBDNForkOutWord
      (bdnForkPass P machine c e keyC keyD) := by
  have _ := isPPTOn_bdnForkReplayPass P machine c e keyC keyD
  have _ := isPPTOn_bdnAggLoop P
  have _ := computableInPolyTime_bdnForkPrepareAgg P c e keyC keyD
  have _ := computableInPolyTime_bdnForkFinalize P
  have hpassEq :
      bdnForkPass P machine c e keyC keyD = fun caller => do
        let out ← bdnForkReplayPass P machine c e keyC keyD caller
        match bdnForkPrepareAgg P c e keyC keyD (caller, out) with
        | none => return ⟨none, 0, 0, P.G₀.encode caller.groupParameters 0, out.2.wtCache⟩
        | some plan =>
            let aggSt ← bdnAggLoop P plan.aggInput
            return bdnForkFinalize P plan aggSt := by
    funext caller
    dsimp only [bdnForkPass]
    congr 1; funext ⟨rawOut, st₁⟩
    dsimp only [bdnForkPrepareAgg, bdnForkFinalize]
    generalize
      (bdnStepTab₁ caller.leftOneWord (P.G₀.order caller.groupParameters) caller.bank.length
        caller.ans.length ((decWordPlainForgery.decode rawOut).pks.map (cleanG₁ P
          caller.groupParameters))
        ⟨if (lookupTab₀ st₁.tab₀ (decWordPlainForgery.decode rawOut).msg).isSome then st₁.tab₀
          else (lookupTab₀ st₁.tab₀ (decWordPlainForgery.decode rawOut).msg).getD
            (makeTab₀Entry P.toPairingGroupFamily caller.groupParameters caller.leftZeroWord
              caller.rightZeroWord (decWordPlainForgery.decode rawOut).msg
              (st₁.remBank.headD ⟨false, 0⟩)) :: st₁.tab₀,
          st₁.tab₁, st₁.signed, st₁.aborted, st₁.count + 1, st₁.nq,
          st₁.remBank.tail, st₁.remAns, st₁.wtCache⟩) = res
    rcases res with ⟨pksEntry, tab₁', nqFinal, remAns'⟩
    cases pksEntry.forkIdx with
    | none => rfl
    | some j =>
        dsimp only
        split_ifs
        · congr 1; funext aggSt; split_ifs <;> rfl
        · rfl
  rw [hpassEq]
  realize_ppt

private theorem computableInPolyTime_forkExtractWord (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun inp : BDNExtractInput P.toPairingGroupFamily =>
        forkExtractWord P inp.groupParameters inp.first inp.second)
      (encBDNExtractInput P.toPairingGroupFamily) encBits := by
  realize_ppt [forkExtractWord, cleanG₀]

attribute [local fun_prop] PrimeOrderGroupFamily.encCoCDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftZero_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftOne_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_rightZero_polyTime

private structure BDNForkSampleBundle where
  forgerCoins : List Bool
  bank : List BLSBankSample
  ans₁ : List ℕ
  ans₂ : List ℕ

private enc_structure encBDNForkSampleBundle : BDNForkSampleBundle where
  forgerCoins : encBits,
  bank : (encList encBLSBankSample),
  ans₁ : (encList encNat),
  ans₂ : (encList encNat)

private noncomputable def bdnForkSampleBundle (P : PairingGroupFamily) (c e keyC keyD : ℕ)
    (x : P.G₀.CoCDHInput P.G₁) : ProbComp BDNForkSampleBundle := do
  let budget := savedCoinBudget c e keyC keyD x.secParam
  let K := budget + budget + budget + 2
  let Q := budget + 1
  let s ← BitString.sampleList budget
  let cs ← OracleComp.replicate K (ProbComp.sampleDyadicCoin budget 1)
  let rhos ← OracleComp.replicate K (P.G₀.sampleExp x.secParam x.groupParameters)
  let ans₁ ← OracleComp.replicate Q (P.G₀.sampleExp x.secParam x.groupParameters)
  let ans₂ ← OracleComp.replicate Q (P.G₀.sampleExp x.secParam x.groupParameters)
  let bank := (cs.zip rhos).map fun p => BLSBankSample.mk p.1 p.2
  return ⟨s, bank, ans₁, ans₂⟩

private theorem isPPTOn_bdnForkSampleBundle (P : PairingGroupFamily) (c e keyC keyD : ℕ) :
    IsPPTOn (P.G₀.encCoCDHInput P.G₁) encBDNForkSampleBundle
      (bdnForkSampleBundle P c e keyC keyD) := by
  realize_ppt [bdnForkSampleBundle]

private noncomputable def bdnForkTwoPassesWord (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ)
    (p : P.G₀.CoCDHInput P.G₁ × BDNForkSampleBundle) : ProbComp (List Bool) := do
  let x := p.1
  let smp := p.2
  let u₀Word := P.G₀.encode x.groupParameters x.leftZero
  let u₁Word := P.G₁.encode x.groupParameters x.leftOne
  let v₀Word := P.G₀.encode x.groupParameters x.rightZero
  let first ← bdnForkPass P machine c e keyC keyD
    ⟨x.secParam, x.groupParameters, u₀Word, u₁Word, v₀Word, smp.forgerCoins, smp.bank, smp.ans₁, []⟩
  match first.forkIdx with
  | none => return P.G₀.encode x.groupParameters 0
  | some j =>
      let spliced := smp.ans₁.take j ++ smp.ans₂.drop j
      let second ← bdnForkPass P machine c e keyC keyD
        ⟨x.secParam, x.groupParameters, u₀Word, u₁Word, v₀Word, smp.forgerCoins, smp.bank,
          spliced, first.wtCache⟩
      let q := P.G₀.order x.groupParameters
      if second.forkIdx == some j && decide (smp.ans₁.getD j 0 % q ≠ smp.ans₂.getD j 0 % q) then
        let outWord := forkExtractWord P x.groupParameters first second
        return cleanG₀ P x.groupParameters outWord
      else
        return P.G₀.encode x.groupParameters 0

private theorem list_take_min_len {α : Type} (l : List α) (j : ℕ) :
    l.take (min l.length j) = l.take j := by
  by_cases h : l.length ≤ j
  · rw [Nat.min_eq_left h, List.take_length, List.take_of_length_le h]
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]

private theorem list_drop_min_len {α : Type} (l : List α) (j : ℕ) :
    l.drop (min l.length j) = l.drop j := by
  by_cases h : l.length ≤ j
  · rw [Nat.min_eq_left h, List.drop_length, List.drop_of_length_le h]
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]

private theorem list_getD_min_len (l : List ℕ) (j : ℕ) :
    l.getD (min l.length j) 0 = l.getD j 0 := by
  by_cases h : l.length ≤ j
  · rw [Nat.min_eq_left h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none le_rfl, List.getElem?_eq_none h]
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]

private theorem isPPTOn_bdnForkTwoPassesWord (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd (P.G₀.encCoCDHInput P.G₁) encBDNForkSampleBundle) encBits
      (bdnForkTwoPassesWord P machine c e keyC keyD) := by
  have _ := isPPTOn_bdnForkPass P machine c e keyC keyD
  have _ : ComputableInPolyTime
      (fun p : P.G₀.Desc × BDNForkOutWord × BDNForkOutWord =>
        forkExtractWord P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encBDNForkOutWord encBDNForkOutWord)) encBits :=
    (computableInPolyTime_forkExtractWord P).comp
      (by realize_ppt : ComputableInPolyTime
        (fun p : P.G₀.Desc × BDNForkOutWord × BDNForkOutWord =>
          (⟨p.1, p.2.1, p.2.2⟩ : BDNExtractInput P.toPairingGroupFamily))
        (encProd P.G₀.encDesc (encProd encBDNForkOutWord encBDNForkOutWord))
        (encBDNExtractInput P.toPairingGroupFamily))
  have hmin : ComputableInPolyTime (fun p : List ℕ × ℕ => min p.1.length p.2)
      (encProd (encList encNat) encNat) encUnary :=
    ComputableInPolyTime.binary_min_unary' (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.take (min p.1.length p.2))
      (encProd (encList encNat) encNat) (encList encNat) := by
    have _ := hmin; realize_ppt
  have _ : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.drop (min p.1.length p.2))
      (encProd (encList encNat) encNat) (encList encNat) := by
    have _ := hmin; realize_ppt
  have _ : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD (min p.1.length p.2) 0)
      (encProd (encList encNat) encNat) encNat := by
    have _ := hmin; realize_ppt
  have hEq :
      bdnForkTwoPassesWord P machine c e keyC keyD = fun p => do
        let x := p.1
        let smp := p.2
        let u₀Word := P.G₀.encode x.groupParameters x.leftZero
        let u₁Word := P.G₁.encode x.groupParameters x.leftOne
        let v₀Word := P.G₀.encode x.groupParameters x.rightZero
        let first ← bdnForkPass P machine c e keyC keyD
          ⟨x.secParam, x.groupParameters, u₀Word, u₁Word, v₀Word, smp.forgerCoins, smp.bank,
            smp.ans₁, []⟩
        match first.forkIdx with
        | none => return P.G₀.encode x.groupParameters 0
        | some j =>
            let spliced :=
              smp.ans₁.take (min smp.ans₁.length j) ++ smp.ans₂.drop (min smp.ans₂.length j)
            let second ← bdnForkPass P machine c e keyC keyD
              ⟨x.secParam, x.groupParameters, u₀Word, u₁Word, v₀Word, smp.forgerCoins, smp.bank,
                spliced, first.wtCache⟩
            let q := P.G₀.order x.groupParameters
            if second.forkIdx == some j &&
                decide (smp.ans₁.getD (min smp.ans₁.length j) 0 % q ≠
                  smp.ans₂.getD (min smp.ans₂.length j) 0 % q) then
              let outWord := forkExtractWord P x.groupParameters first second
              return cleanG₀ P x.groupParameters outWord
            else
              return P.G₀.encode x.groupParameters 0 := by
    funext ⟨x, smp⟩
    dsimp only [bdnForkTwoPassesWord]
    congr 1; funext first
    cases first.forkIdx with
    | none => rfl
    | some j =>
        simp only [list_take_min_len, list_drop_min_len, list_getD_min_len]
  rw [hEq]
  realize_ppt

/-- **`bdnForkCoCDHAdversary` is uniform strict PPT** for every finite-control native machine
`machine` and polynomial parameters `(c, e, keyC, keyD)`. -/
theorem isPPT_bdnForkCoCDHAdversary (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    (bdnForkCoCDHAdversary P machine c e keyC keyD).IsPPT := by
  have _ := isPPTOn_bdnForkSampleBundle P.toPairingGroupFamily c e keyC keyD
  have _ := isPPTOn_bdnForkTwoPassesWord P machine c e keyC keyD
  have hword : IsPPTOn (P.G₀.encCoCDHInput P.G₁) encBits (fun x =>
      if P.G₀.encode x.groupParameters x.rightZero == P.G₀.encode x.groupParameters 0 then
        pure (P.G₀.encode x.groupParameters 0)
      else
        (bdnForkSampleBundle P.toPairingGroupFamily c e keyC keyD x) >>= fun smp =>
          bdnForkTwoPassesWord P machine c e keyC keyD (x, smp)) := by
    realize_ppt
  refine hword.congr fun x => ?_
  dsimp only [bdnForkCoCDHAdversary, bdnForkSampleBundle, bdnForkTwoPassesWord]
  by_cases hv : (P.G₀.encode x.groupParameters x.rightZero ==
      P.G₀.encode x.groupParameters 0) = true
  · simp [hv]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun s _ =>
      PMF.bind_congr_on_support _ _ _ fun cs _ =>
        PMF.bind_congr_on_support _ _ _ fun rhos _ =>
          PMF.bind_congr_on_support _ _ _ fun ans₁ _ =>
            PMF.bind_congr_on_support _ _ _ fun ans₂ _ =>
              PMF.bind_congr_on_support _ _ _ fun first _ => ?_
    cases first.forkIdx with
    | none => simp
    | some j =>
        simp only [pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun second _ => ?_
        split_ifs
        · simp only [pmf_norm, cleanG₀_eq_encode]
        · simp

end Cslib.Crypto.BDN
