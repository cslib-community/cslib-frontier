/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBCBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMARealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.ProtocolPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordCertificates
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.ReserveCodec
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# Uniform Circuit-Family `n`-Party Malicious GMW from EUF-CMA Signatures and Bit OT

Intermediate step toward `#1212` and `#5285`, both of which remain open. The protocol
`maliciousGMWCircuitFamilyProtocolOfEUFCMA` realizes `fsfeCircuitFamily` from local ideal bit OT
`fot Bool` over a synchronous network with per-session round-`0` key registration. It replaces both
ideal broadcasts `fMultiBCWord` of `maliciousGMWCircuitFamilyProtocolOfBCBitOT` by Dolev–Strong
broadcast [DolevStrong1983] over real signatures, `DolevStrong.multiDSWordProtocolOfEUFCMA`, so
neither ideal broadcast nor the ideal signature functionality `fMultiSyncSigWord` remains.

The straight-line simulator is fixed before the adversary. For static corruption sets `D` with
`D.card ≤ t` or `D = Finset.univ`, its error is at most the scaled advantages of two explicit
EUF-CMA forgers plus the error left over ideal broadcast. Emulation holds for the target
`maliciousGMWCircuitFamilyTarget` and for the execution-capped `Computational.Profile.execCut` one.

## Main definitions and results

* `maliciousGMWCircuitFamilyProtocolOfEUFCMA`, `maliciousGMWCircuitFamilySimOfEUFCMA`: the protocol
  and its simulator, with strict-PPT certificates for fixed `n ≥ 1` and `t`.
* `authGMWEufCmaErr`, `advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma`: concrete
  bound for unbounded adversaries and environments making at most `q` external calls.
* `maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma`,
  `maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma`: emulation under
  `S.EUFCMA`.
* `DolevStrong.multiDSWordProtocolOfEUFCMA_isPPT`: strict PPT of the signature-based broadcast for
  constant-bounded payload caps.
* `close_composeHetFamily_of_cost`: composition for environments of polynomial request cost.

## Model boundary

* The broadcasts of the authenticated layer and of the commitment layer use independent honest keys.
* The synchronous barriers `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort` and `MultiHComNetQ.abort`
  remain, as the suffix `_of_syncBarrier` records.
* Adversaries are `SteadyAdversaryAdmissible` (`#5293`) and environments `HasPolyRequestCost`
  (`#10521`). Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
  equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [D. Dolev and H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime DolevStrong
open Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc)
open scoped NNReal

/-! ### Steady broadcast simulator -/

private abbrev ReplyStable {ι α : Type} {I : ι → Type} (iI : WordInterface I) (b₀ : ℕ)
    (prog : ProbOracleComp I α) : Prop :=
  ∀ b, OracleComp.support (ProbOracleComp.lowerWith iI b prog) ⊆
    OracleComp.support (ProbOracleComp.lowerWith iI b₀ prog)

section Steady

variable {ιI ιJ α β : Type} {I : ιI → Type} {J : ιJ → Type} {iI : WordInterface I} {b₀ : ℕ}

private theorem ReplyStable.bind {p : ProbOracleComp I α} {f : α → ProbOracleComp I β}
    (hp : ReplyStable iI b₀ p) (hf : ∀ a, ReplyStable iI b₀ (f a)) :
    ReplyStable iI b₀ (p >>= f) := fun b x hx => by
  rw [ProbOracleComp.lowerWith_bind] at hx ⊢
  obtain ⟨a, ha, hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
  exact OracleComp.mem_supportWith_bind_iff.mpr ⟨a, hp b ha, hf a b hx⟩

private theorem ReplyStable.map {p : ProbOracleComp I α} (f : α → β) (hp : ReplyStable iI b₀ p) :
    ReplyStable iI b₀ (f <$> p) := by
  rw [← bind_pure_comp]
  exact hp.bind fun _ _ => subset_rfl

private theorem ReplyStable.runFrom {M : Machine I J}
    (hM : ∀ q s, ReplyStable iI b₀ ((M.handle q).run s)) (prog : ProbOracleComp J α)
    (s : M.State) : ReplyStable iI b₀ (M.runFrom prog s) := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a => exact fun _ => subset_rfl
  | sample_bind j cont ih =>
    rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
    exact ReplyStable.bind (fun _ => by simp) fun u => ih u s
  | query_bind q cont ih =>
    rw [Machine.runFrom_bind, Machine.runFrom_query]
    exact (hM q s).bind fun y => ih y.1 y.2

private theorem ReplyStable.simulate {f : (q : ιJ) → ProbOracleComp I (J q)}
    (hf : ∀ q, ReplyStable iI b₀ (f q)) (prog : ProbOracleComp J α) :
    ReplyStable iI b₀ (ProbOracleComp.simulate f prog) := by
  induction prog using ProbOracleComp.induction with
  | pure a => exact fun _ => subset_rfl
  | sample_bind j cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    exact ReplyStable.bind (fun _ => by simp) ih
  | query_bind q cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    exact (hf q).bind ih

end Steady

/-- A strict-PPT adversary of polynomial request cost is steady when truncating every network reply
to a constant number `b₀` of bits loses no outcome of an activation. -/
theorem SteadyAdversaryAdmissible.of_support_lowerWith_subset {n : ℕ} {NetQ NetR AdvQ AdvR : Type}
    {net : WordPort NetQ NetR} {control : WordPort AdvQ AdvR}
    {A : Adversary n AdvQ AdvR NetQ NetR} (hA : A.IsPPT net control) (b₀ : ℕ)
    (hst : ∀ κ C q s b,
      OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net) b
        (((A κ C).handle q).run s)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net) b₀
        (((A κ C).handle q).run s)))
    {budget : PPTParam n → List Bool → ℕ}
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ (p : PPTParam n) req s, OracleComp.IsCostBounded (WordInterface.net net).requestCost
      (((A p.secParam p.corrupted).handle (control.queryDecoder.decode req)).run s)
        (budget p req)) :
    SteadyAdversaryAdmissible net control A := by
  obtain ⟨a⟩ := hA
  let cut (p : PPTParam n) : PPTParam n := ⟨p.secParam, b₀, p.corrupted⟩
  have hcut : ComputableInPolyTime (fun x : PPTParam n × List Bool => (cut x.1, x.2))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by realize_ppt [cut]
  refine ⟨⟨{ a with
    growth := fun p w => a.growth (cut p) w
    growth_poly := a.growth_poly.comp hcut.polyBounded_length
    preserve := fun p req s res hres => a.preserve (cut p) req s res ?_ }, fun _ _ _ => le_rfl⟩,
    budget, hbudget, sends⟩
  dsimp only [wordHandle] at hres ⊢
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hst _ _ _ _ _ hy, rfl⟩

/-- Strict PPT of a composition whose callee has no oracle, when the caller `A` may pass on replies
that are not bounded in terms of its request. It suffices that along every activation of `A` the
callee's replies stay within a cap covering one activation, and that each reachable state of `A` is
also reached when replies are truncated to the constant length `b₀`. -/
private theorem isPPT_comp_of_repliesFitPost {n : ℕ} {ιJ ιE : Type} {J : ιJ → Type} {E : ιE → Type}
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine OracleSpec.empty J}
    {iJ : WordInterface J} {iE : WordInterface E} (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D WordInterface.empty iJ) (b₀ : ℕ) {u : List Bool → ℕ}
    (hu : ComputableInPolyTime u encBits encUnary)
    (hfit : ∀ (p : PPTParam n) (req : iE.Channel × List Bool) sA sD L G
      (size : (D p.secParam p.corrupted).State → ℕ), b₀ ≤ L →
      (∀ q s, (iJ.request q).length ≤ u req.2 → size s ≤ size sD + G →
        ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((D p.secParam p.corrupted).handle q).run s)),
        (iJ.reply q y.1).length ≤ L ∧ size y.2 ≤ size s + G) →
      RepliesFitPost (D p.secParam p.corrupted) WordInterface.empty iJ p.replyBound L
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run sA) sD
        fun y s => (∃ r, (r, y.2) ∈ OracleComp.support (ProbOracleComp.lowerWith iJ b₀
          (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run sA))) ∧
            size s ≤ size sD + 2 * G) :
    Nonempty (PPTCertificate (fun κ C => (A κ C).comp (D κ C)) WordInterface.empty iE) := by
  obtain ⟨cR, dR, cG, dG, -, -, -, -, hd⟩ := d.exists_empty_handle_bounds
  let K := 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iJ.Channel + 8
  let rep (κ x : ℕ) := gluePoly cR dR (4 * κ + K + 2 * x) + gluePoly cG dG (4 * κ + K + 2 * x)
  have hmono κ : Monotone (rep κ) := fun x y h => Nat.add_le_add
    (gluePoly_mono_right _ _ (by omega)) (gluePoly_mono_right _ _ (by omega))
  let cap (x : PPTParam n × (iE.Channel × List Bool) × List Bool) :=
    rep x.1.secParam (u x.2.1.2 + (((a.codec.comp d.codec x.1.secParam x.1.corrupted).enc
      ((a.codec.comp d.codec x.1.secParam x.1.corrupted).decode x.2.2)).length +
        rep x.1.secParam (u x.2.1.2))) + b₀
  have hfit (p : PPTParam n) (req : iE.Channel × List Bool) sA sD L
      (hL : rep p.secParam (u req.2 + (((d.codec p.secParam p.corrupted).enc sD).length +
        rep p.secParam (u req.2))) + b₀ ≤ L) :=
    hfit p req sA sD L (rep p.secParam (u req.2)) (fun s => ((d.codec _ _).enc s).length)
      ((Nat.le_add_left _ _).trans hL) fun q s hq hs y hy => by
      have h := hd p q s y hy
      refine ⟨((h.1.trans (gluePoly_mono_right _ _ ?_)).trans (Nat.le_add_right _ _)).trans
        (((hmono p.secParam (Nat.add_le_add hq hs)).trans (Nat.le_add_right _ _)).trans hL),
        h.2.trans (Nat.add_le_add_left (((gluePoly_mono_right _ _ ?_).trans
          (Nat.le_add_left _ _)).trans (hmono p.secParam hq)) _)⟩ <;> dsimp only [K] <;> omega
  have hrep : ComputableInPolyTime (fun x : PPTParam n × List Bool => rep x.1.secParam (u x.2))
      (encProd (encPPTParam n) encBits) encUnary := by realize_ppt [rep, gluePoly]
  refine ⟨.compOfReachable a d cap ?_ (fun x σ o τ => ?_)
    (fun p w => 2 * a.growth ⟨p.secParam, b₀, p.corrupted⟩ w + 2 * rep p.secParam (u w)) ?_
    fun p req st r hr => ?_⟩
  · have hn := WordCodec.normalize_prod (fun p : PPTParam n => a.codec p.secParam p.corrupted)
      (fun p : PPTParam n => d.codec p.secParam p.corrupted) a.normalize d.normalize
    let E := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
    have h1 : ComputableInPolyTime (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
        (x.1, x.2.2)) E (encProd (encPPTParam n) encBits) := by realize_ppt [E, encHandlerCall]
    have h2 := ComputableInPolyTime.length_bits.comp (hn.comp h1)
    have h3 : ComputableInPolyTime (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
        (x.1.secParam, u x.2.1.2)) E (encProd encUnary encUnary) := by
      realize_ppt [E, encHandlerCall]
    realize_ppt [cap, rep, gluePoly]
  · refine (hfit x.1 x.2.1 _ _ (cap x) (Nat.add_le_add_right (hmono _ (Nat.add_le_add_left
      (Nat.add_le_add_right ?_ _) _)) _)).1 σ o τ
    change ((d.codec x.1.secParam x.1.corrupted).enc ((d.codec x.1.secParam x.1.corrupted).decode
      (dropDelimited x.2.2))).length ≤ (encProd _ _ (_, _)).length
    enc_len
  · have := a.growth_poly.comp (show ComputableInPolyTime
      (fun x : PPTParam n × List Bool => ((⟨x.1.secParam, b₀, x.1.corrupted⟩ : PPTParam n), x.2))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) by
        realize_ppt).polyBounded_length
    exact ((PolyBounded.const 2).mul this).add ((PolyBounded.const 2).mul hrep.polyBounded)
  · obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    replace hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      ((((A _ _).comp (D _ _)).handle (iE.decodeQuery req.1 req.2)).run st)) :=
      (a.codec.comp d.codec p.secParam p.corrupted).decode_enc st ▸ hy
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp
      ((congrArg (y ∈ OracleComp.support ·) (ProbOracleComp.lowerWith_map _ _ _ _)).mp hy)
    obtain ⟨⟨r, hr⟩, hs⟩ := (hfit p req st.1 st.2 _ le_rfl).2 v hv
    have ha := a.preserve ⟨p.secParam, b₀, p.corrupted⟩ req st.1 _ (by
      dsimp only [wordHandle]
      rw [WordCodec.decode_enc]
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨_, hr, rfl⟩)
    dsimp only at ha
    change (encProd (a.codec p.secParam p.corrupted).enc (d.codec p.secParam p.corrupted).enc
      (v.1.2, v.2)).length ≤ (encProd (a.codec p.secParam p.corrupted).enc
        (d.codec p.secParam p.corrupted).enc (st.1, st.2)).length + _
    enc_len

namespace DolevStrong

section Broadcast

variable (S : WordSignatureScheme) (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ} {M : ℕ}

private theorem replyStable_multiDSWordSim (hM : ∀ κ, msgCap κ ≤ M) (κ C q s) :
    ReplyStable (WordInterface.net (multiBCNetPort n)) (4 * M + 3 * n + 20)
      (((multiDSWordSim n t cap msgCap κ C).handle q).run s) := by
  rcases q with _ | nq
  · exact fun _ => subset_rfl
  dsimp only [multiDSWordSim, StateT.run]
  split_ifs
  case neg => exact fun _ => subset_rfl
  refine .map _ (.simulate (fun sq => ?_) _)
  rcases sq with _ | bq
  · exact fun _ => subset_rfl
  dsimp only [multiDSLiftSimQuery]
  split_ifs
  case neg => exact fun _ => subset_rfl
  intro b x hx
  rw [ProbOracleComp.lowerWith_map] at hx ⊢
  obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
  have hack : ((multiBCNetPort n).reply (.inr .ack)).length ≤ 4 * M + 3 * n + 20 := by
    change 1 ≤ _
    omega
  refine OracleComp.mem_supportWith_map_iff.mpr ⟨multiDSClampReply (msgCap κ) r,
    WordInterface.mem_support_lowerWith_query (WordInterface.net (multiBCNetPort n))
      (.inr (_, bq)) _ _ ?_, ?_⟩ <;>
    rcases r with _ | ⟨_ | m, _, _⟩ | _ <;> dsimp only [multiDSClampReply] <;> try split_ifs with h
  any_goals first | exact hack | simp only [h, ↓reduceIte]
  have hset := length_broadcastPartySetDecoder (∅ : Finset (Fin n))
  have := hM κ
  change (encSum (multiBCPartyPort n).reply (encSilentOption (encProd (encSilentOption encBits)
    (encProd (encSilentOption (encSilentOption encBits)) (encBroadcastPartySet n))))
      (.inr (some (some m, none, ∅)))).length ≤ _
  enc_len [hset]

/-- For bounded broadcast payloads the composed simulator is steady, although the signature-layer
simulator alone is not: broadcast replies are clamped to `msgCap` bits, and only `stepParty`
activations reach the ideal broadcast. -/
theorem steadyAdversaryAdmissible_multiDSWordSimOfEUFCMA
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) (hM : ∀ κ, msgCap κ ≤ M) :
    SteadyAdversaryAdmissible (multiBCNetPort n) (multiDSSigRoutedNetPort n)
      (multiDSWordSimOfEUFCMA S n t cap msgCap) := by
  let port := multiDSSigRoutedNetPort n
  have hq := port.queryDecoder.computableInPolyTime.encoding_comp
  refine .of_support_lowerWith_subset (multiDSWordSimOfEUFCMA_isPPT S n t hcap hmsgCap) _
    (fun κ C q s => ReplyStable.map _ (.runFrom (replyStable_multiDSWordSim n t hM κ C) _ _))
    (budget := fun _ w => 2 * ((port.query (port.queryDecoder.decode w)).length + M + n + 6))
    (by realize_ppt) fun p req s => ?_
  let f : RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n) → ℕ
    | .inr (.inl u) => 2 * (((multiDSRoutedNetPort n).query (.inr (.inl u))).length + M + n + 6)
    | _ => 0
  have hfwd q := OracleComp.IsCostBounded.query (spec := probOracleSpec (netSpec
    (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
    (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)))))
    (cost := Sum.elim (fun _ => 0) f) (.inr q)
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsCostBounded.run_interpret (cost := f) (fun q s => ?_) ?_ s.2)
  · rcases q with _ | (u | ⟨_, _, _⟩ | ⟨_, _⟩)
    · exact .pure _ _
    · refine (isCostBounded_multiDSWordSim n t cap msgCap _ _ (.inr (.inl u)) s).mono ?_
      have := hM p.secParam
      dsimp only [f]
      omega
    all_goals
      dsimp only [multiDSWordSim, StateT.run]
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
      · exact .pure _ _
  · rcases port.queryDecoder.decode req with u | (u | u)
    · exact ((OracleComp.isCostBounded_run_lift _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hfwd (.inl u)))).mono (Nat.zero_le _)
    · exact (OracleComp.isCostBounded_run_lift _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hfwd (.inr (.inl u))))
    · have hz {α} (prog : ProbOracleComp (netSpec (RoutedNetQ n (MultiSyncSigIn n)
          (MultiSyncSigBackQ n)) (RoutedNetR (SyncSigOut n (List Bool))
          (SyncSigBackR n (List Bool)))) α) (B : ℕ) : OracleComp.IsCostBounded
            (Sum.elim (fun _ => 0) f) (liftSubNet (In := MultiBCInput n) (NetQ := MultiDSNetQ n)
              (Out := BroadcastOutput (List Bool)) (NetR := DSNetR) prog) B := by
        induction prog with
        | pure a => exact .pure _ _
        | liftBind q cont ih =>
          rcases q with j | q
          · exact .liftBind (cost := Sum.elim (fun _ => 0) f) (.inl j) _ B ih
          · exact .liftBind (cost := Sum.elim (fun _ => 0) f) (.inr (.inr (.inr q))) _ B
              fun _ => ih _
      exact hz _ _

/-! ### Strict PPT of the signature-based broadcast protocol -/

private abbrev ChainsWithin {n : ℕ} (M : ℕ) (chains : Finset (SyncSigChain n (List Bool))) :
    Prop := ∀ ch ∈ chains, ch.msg.length ≤ M ∧ ch.signers.length ≤ n + 1

private abbrev sigIface (n : ℕ) [NeZero n] :=
  WordInterface.protocol (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)

private abbrev sigHybrid (n t : ℕ) (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  hybridWrap (NQ := MultiSyncSigRealQ n) (multiDSHybrid n t cap msgCap κ C)
    (NR := RoutedNetR (SyncSigOut n (List Bool)) (SyncSigFullNetR n))

private theorem exists_chainsWithin_length_le (M : ℕ) :
    ∃ B, ∀ r ≤ t + 2, ∀ chains : Finset (SyncSigChain n (List Bool)), ChainsWithin M chains →
      ((multiSyncSigPartyPort n).reply (some (.inbox r chains))).length ≤ B ∧
        ((syncSigInPort n).query (.sendRound r chains)).length ≤ B := by
  have hfin : {ch : SyncSigChain n (List Bool) |
      ch.msg.length ≤ M ∧ ch.signers.length ≤ n + 1}.Finite :=
    ((List.finite_length_le Bool M).prod (List.finite_length_le (Fin n) (n + 1))).preimage
      (f := fun ch : SyncSigChain n (List Bool) => (ch.msg, ch.signers))
      fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by simpa using h
  let f (x : ℕ × Finset (SyncSigChain n (List Bool))) :=
    ((multiSyncSigPartyPort n).reply (some (.inbox x.1 x.2))).length +
      ((syncSigInPort n).query (.sendRound x.1 x.2)).length
  refine ⟨(Finset.range (t + 3) ×ˢ hfin.toFinset.powerset).sup f, fun r hr chains h => ?_⟩
  have hle := Finset.le_sup (f := f) (b := (r, chains))
    (s := Finset.range (t + 3) ×ˢ hfin.toFinset.powerset) (by
      simpa [Finset.subset_iff, Nat.lt_succ_iff] using ⟨hr, h⟩)
  exact ⟨(Nat.le_add_right _ _).trans hle, (Nat.le_add_left _ _).trans hle⟩

omit [NeZero n] in
private theorem multiSyncSig_party_step {S n} (rounds : ℕ) {κ b : ℕ} {C : Finset (Fin n)}
    {i : Fin n} {k : MultiBCSid n} {x : SyncSigIn n (List Bool)} {s : MultiSyncSigProtoState S n κ}
    {y} (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C (multiSyncSigProtocol S n rounds cap msgCap κ C)).handle
        (.inl (i, (k, x)))).run s))) :
    (y.1 = none ∨ y.1 = some .ack ∨ ∃ r chains, y.1 = some (.inbox r chains) ∧
      ∀ ch ∈ chains, ch.msg.length ≤ msgCap κ ∧ ch.signers.length ≤ n) ∧
    ∀ r chains, x = .sendRound r chains → (y.1 = none ∨ y.1 = some .ack) ∧
      (syncSigInFits (msgCap κ) x = false → y.2 = s) := by
  have hmap {α β : Type} {f : α → β} {p : ProbComp α} {y} (h : y ∈ (f <$> p).eval.support) :
      ∃ a ∈ p.eval.support, f a = y := by simpa using h
  have hpure {α : Type} {a y : α} (h : y ∈ (pure a : ProbComp α).eval.support) : y = a := by
    simpa using h
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem C _ hi] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact ⟨.inl rfl, fun _ _ _ => ⟨.inl rfl, fun _ => rfl⟩⟩
  rw [corruptRouter_handle_inl_of_notMem C _ hi] at hy
  replace hy := mem_support_of_lowerWith_sample ((congrArg (fun prog => y ∈ OracleComp.support
    (ProbOracleComp.lowerWith WordInterface.empty b prog))
    (multiSyncSigProtocol_handle_eq S rounds cap msgCap C (.inl (i, (k, x))) s)).mp hy)
  dsimp only [multiSyncSigProtocolStep] at hy
  split_ifs at hy with hg
  · obtain ⟨⟨rep, st'⟩, hrep, rfl⟩ := hmap hy
    dsimp only [syncSigProtocolStep] at hrep
    rw [ite_eq_right hi] at hrep
    cases x with
    | readInbox =>
      obtain ⟨rfl, -⟩ := Prod.mk.inj (hpure hrep)
      refine ⟨.inr (.inr ⟨_, _, rfl, fun ch hch => ?_⟩), nofun⟩
      obtain ⟨hch, hlen⟩ := Finset.mem_filter.mp hch
      obtain ⟨sc, hsc, rfl⟩ := Finset.mem_image.mp hch
      dsimp only [verifiedInbox] at hsc
      split_ifs at hsc
      · exact absurd hsc (Finset.notMem_empty _)
      have hv := (Finset.mem_filter.mp hsc).2
      simp only [SyncSignedChain.verify, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨hlen, hv.1.1.2.length_le_card.trans_eq (Fintype.card_fin n)⟩
    | sendRound r chains =>
      obtain rfl : rep = some .ack := by
        dsimp only at hrep
        split_ifs at hrep
        iterate 2
          obtain ⟨_, -, h⟩ := hmap hrep
          exact (Prod.mk.inj h).1.symm
        exact (Prod.mk.inj (hpure hrep)).1
      exact ⟨.inr (.inl rfl), fun _ _ _ => ⟨.inr rfl, fun h => by simp [hg.2.2] at h⟩⟩
  · obtain rfl := hpure hy
    exact ⟨.inl rfl, fun _ _ _ => ⟨.inl rfl, fun _ => rfl⟩⟩

omit [NeZero n] in
private theorem signers_length_dsRoundCompute_le {n t : ℕ} (sender i : Fin n) (r : ℕ)
    {inbox chains : Finset (SyncSigChain n (List Bool))} {st : DSHybridState n (List Bool)}
    (hin : ∀ ch ∈ inbox, ch.signers.length ≤ n)
    (h : (dsRoundCompute sender t i r inbox st).2 = some chains) :
    ∀ ch ∈ chains, ch.signers.length ≤ n + 1 := by
  intro ch hch
  dsimp only [dsRoundCompute] at h
  split_ifs at h
  · split at h <;> cases h
    obtain rfl := Finset.mem_singleton.mp hch
    exact Nat.le_add_left 1 n
  · cases h
    exact absurd hch (Finset.notMem_empty _)
  · cases h
    obtain ⟨ch', hch', rfl⟩ := Finset.mem_image.mp hch
    simpa using hin ch' (Finset.mem_filter.mp hch').1

private theorem mem_lowerWith_map {ι α β : Type} {I : ι → Type} {iI : WordInterface I} {b : ℕ}
    {p : ProbOracleComp I α} (f : α → β) {x : α}
    (h : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b p)) :
    f x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (f <$> p)) := by
  rw [ProbOracleComp.lowerWith_map]
  exact OracleComp.mem_supportWith_map_iff.mpr ⟨x, h, rfl⟩

private theorem stepParty_fitPost {κ b : ℕ} {C : Finset (Fin n)} {B b₀ L u : ℕ}
    (hM : msgCap κ ≤ M)
    (hB : ∀ r ≤ t + 2, ∀ chains : Finset (SyncSigChain n (List Bool)), ChainsWithin M chains →
      ((multiSyncSigPartyPort n).reply (some (.inbox r chains))).length ≤ b₀ ∧
        ((syncSigInPort n).query (.sendRound r chains)).length ≤ B)
    (hreply : ∀ r : Option (SyncSigOut n (List Bool)), r = none ∨ r = some .ack →
      ((multiSyncSigPartyPort n).reply r).length ≤ b₀) (hbL : b₀ ≤ L) {k : MultiBCSid n} {i : Fin n}
    {size : MultiSyncSigProtoState S n κ → ℕ} {sD : MultiSyncSigProtoState S n κ} {G : ℕ}
    (hstep : ∀ q s y, ((sigIface n).request q).length ≤ u → size s ≤ size sD + G →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (((corruptRouter C (multiSyncSigProtocol S n (t + 1) cap msgCap κ C)).handle q).run s)) →
      ((sigIface n).reply q y.1).length ≤ L ∧ size y.2 ≤ size s + G)
    (hlen : ∀ x : SyncSigIn n (List Bool), ((syncSigInPort n).query x).length ≤ B →
      ((sigIface n).request (.inl (i, (k, x)))).length ≤ u)
    (tbl : (multiDSHybrid n t cap msgCap κ C).State) :
    let prog := ((multiDSHybrid n t cap msgCap κ C).handle (.inr (k, .stepParty i))).run tbl
    RepliesFitPost (corruptRouter C (multiSyncSigProtocol S n (t + 1) cap msgCap κ C))
      WordInterface.empty (sigIface n) b L (liftParty prog) sD fun y s =>
        y ∈ OracleComp.support (ProbOracleComp.lowerWith
          (WordInterface.net (multiSyncSigPartyPort n)) b₀ prog) ∧ size s ≤ size sD + 2 * G := by
  let iJ := WordInterface.net (multiSyncSigPartyPort n)
  have hq {x : MultiSyncSigIn n} {r} {α} {f : _ → ProbOracleComp _ α} {y}
      (hr : ((multiSyncSigPartyPort n).reply r).length ≤ b₀)
      (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iJ b₀ (f r))) :
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iJ b₀
        (ProbOracleComp.query (i, x) >>= f)) := by
    rw [ProbOracleComp.lowerWith_bind]
    exact OracleComp.mem_supportWith_bind_iff.mpr
      ⟨r, WordInterface.mem_support_lowerWith_query iJ (i, x) r b₀ hr, hy⟩
  have hnone := hreply _ (.inl rfl)
  dsimp only [multiDSHybrid, StateT.run]
  by_cases hk : k.sid < cap κ ∧ i ∉ C
  swap
  · rw [ite_eq_right hk]
    exact .pure ⟨Set.mem_singleton _, Nat.le_add_right _ _⟩
  rw [ite_eq_left hk, liftParty_bind, liftParty_query]
  refine (RepliesFitPost.query (post := fun r s => (r = none ∨ r = some .ack ∨
    ∃ rd chains, r = some (.inbox rd chains) ∧
      ∀ ch ∈ chains, ch.msg.length ≤ msgCap κ ∧ ch.signers.length ≤ n) ∧
      size s ≤ size sD + G) fun y hy => ?_).bind fun r s ⟨hr, hs⟩ => ?_
  · have h := hstep (.inl (i, (k, .readInbox))) sD y (hlen _ (Nat.zero_le _))
      (Nat.le_add_right _ _) hy
    exact ⟨h.1, (multiSyncSig_party_step (t + 1) hy).1, h.2⟩
  have hs2 : size s ≤ size sD + 2 * G := by omega
  rcases hr with rfl | rfl | ⟨rd, inbox, rfl, hin⟩
  iterate 2 exact .pure ⟨hq hnone (Set.mem_singleton _), hs2⟩
  dsimp only
  set st := (tbl.lookup k).getD {}
  by_cases hc : st.nextRound i ≠ rd ∨ t + 1 < rd
  · have h1 {r inbox} (h : st.nextRound i ≠ r ∨ t + 1 < r) :
        dsRoundCompute k.sender t i r inbox st = (st, none) := ite_eq_left h
    rw [h1 hc]
    exact .pure ⟨hq (r := some (.inbox (t + 2) ∅))
      (hB _ le_rfl ∅ fun _ h => absurd h (Finset.notMem_empty _)).1
      (by simp [h1 (.inr (Nat.lt_succ_self _))]), hs2⟩
  have hrd : rd ≤ t + 2 := by omega
  have hrep := (hB rd hrd inbox fun ch h =>
    ⟨(hin ch h).1.trans hM, (hin ch h).2.trans (Nat.le_succ _)⟩).1
  cases hres : (dsRoundCompute k.sender t i rd inbox st).2 with
  | none => exact .pure ⟨hq hrep (by simp [hres]), hs2⟩
  | some chains =>
    dsimp only
    rw [liftParty_bind, liftParty_query]
    refine (RepliesFitPost.query (post := fun _ s' => size s' ≤ size s + G)
      fun y hy => ?_).bind fun _ s' h => .pure ⟨hq hrep ?_, by omega⟩
    · have hp := (multiSyncSig_party_step (t + 1) hy).2 rd chains rfl
      cases hfit : syncSigInFits (msgCap κ) (.sendRound rd chains)
      · exact ⟨(hreply _ hp.1).trans hbL, hp.2 hfit ▸ Nat.le_add_right _ _⟩
      · have hch : ChainsWithin M chains := fun ch h => ⟨(of_decide_eq_true hfit ch h).trans hM,
          signers_length_dsRoundCompute_le k.sender i rd (fun ch h => (hin ch h).2) hres ch h⟩
        exact hstep _ s y (hlen _ (hB rd hrd chains hch).2) hs hy
    · dsimp only
      rw [hres]
      exact hq hnone (Set.mem_singleton _)

/-- The signature-based broadcast protocol is strict PPT for payload caps bounded by a constant. Its
hybrid layer forwards chain sets whose length no request bounds, so the proof uses that honest
parties only exchange chains of at most `n + 1` signers and `M` payload bits. -/
theorem multiDSWordProtocolOfEUFCMA_isPPT (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) (hM : ∀ κ, msgCap κ ≤ M) :
    (multiDSWordProtocolOfEUFCMA S n t cap msgCap).IsPPT
      (multiBCPartyPort n) (multiDSSigFullNetPort n) := by
  obtain ⟨B, hB⟩ := exists_chainsWithin_length_le n t M
  let b₀ := B + ((multiSyncSigPartyPort n).reply none).length +
    ((multiSyncSigPartyPort n).reply (some .ack)).length + 1
  let u (w : List Bool) := ((multiBCPartyPort n).query
      ((multiBCPartyPort n).queryDecoder.decode w)).length +
    ((multiDSSigFullNetPort n).query ((multiDSSigFullNetPort n).queryDecoder.decode w)).length +
    (2 * n + B + 20)
  obtain ⟨a⟩ := multiDSHybrid_isPPT n t hcap hmsgCap
  obtain ⟨d⟩ := (multiSyncSigProtocol_isPPT S n (t + 1) hcap hmsgCap).corruptRouter
    (WordPort.computable_partyIndex (multiSyncSigInPort n))
  refine isPPT_comp_of_repliesFitPost (A := sigHybrid n t cap msgCap) a.hybridWrap d b₀ (u := u) ?_
    fun p req sA sD L G size hbL hstep => ?_
  · have h1 := (multiBCPartyPort n).queryDecoder.computableInPolyTime.encoding_comp
    have h2 := (multiDSSigFullNetPort n).queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt [u]
  let iE := WordInterface.protocol (multiBCPartyPort n) (multiDSSigFullNetPort n)
  have hreq : (iE.request (iE.decodeQuery req.1 req.2)).length + (2 * n + B + 20) ≤ u req.2 := by
    rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
    · exact Nat.add_le_add_right (Nat.le_add_right _ _) _
    · exact Nat.add_le_add_right (Nat.le_add_left _ _) _
  have hnone : ((multiSyncSigPartyPort n).reply none).length + 1 ≤ b₀ := by omega
  generalize iE.decodeQuery req.1 req.2 = q at hreq ⊢
  generalize hprog : ((sigHybrid n t cap msgCap p.secParam p.corrupted).handle q).run sA = prog
  rcases q with ⟨i, k, x⟩ | ⟨k, ⟨i⟩⟩ | sq
  · obtain ⟨y, rfl⟩ : ∃ y, prog = pure y := by
      refine hprog ▸ ?_
      change ∃ y, liftParty (((multiDSHybrid n t cap msgCap _ _).handle (.inl (i, (k, x)))).run sA)
        = _
      dsimp only [multiDSHybrid, StateT.run]
      split_ifs
      · cases x <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    exact .pure ⟨⟨y.1, by simp⟩, Nat.le_add_right _ _⟩
  · obtain rfl := hprog.symm.trans (hybridWrap_handle_inr_inl (NQ := MultiSyncSigRealQ n)
      (NR := RoutedNetR (SyncSigOut n (List Bool)) (SyncSigFullNetR n))
      (multiDSHybrid n t cap msgCap p.secParam p.corrupted) (k, .stepParty i) sA)
    refine .map ((stepParty_fitPost (S := S) n t (hM p.secParam) (B := B) (b₀ := b₀) (u := u req.2)
      (fun r hr chains h => ⟨(hB r hr chains h).1.trans (by omega), (hB r hr chains h).2⟩)
      (by rintro _ (rfl | rfl) <;> omega) hbL (fun q s y hq hs hy => hstep q s hq hs y hy)
      (fun x hx => le_trans ?_ hreq) sA).mono fun y s h => ⟨⟨_, mem_lowerWith_map _
        ((support_lowerWith_liftParty _ (multiSyncSigRealNetPort n) b₀ _).symm ▸ h.1)⟩, h.2⟩)
    change (encProd (encFinEnum (Fin n)) (encProd (encMultiBCSid n) (syncSigInPort n).query)
      (i, (k, x))).length ≤ (encSum (encProd (encMultiBCSid n) (dsNetPort n).query)
        (multiSyncSigRealNetPort n).query (.inl (k, .stepParty i))).length + _
    have := i.isLt
    enc_len [encFinEnum_fin_apply]
  · obtain rfl := hprog.symm.trans (hybridWrap_handle_inr_inr
      (NR := RoutedNetR (SyncSigOut n (List Bool)) (SyncSigFullNetR n))
      (multiDSHybrid n t cap msgCap p.secParam p.corrupted) sq sA)
    refine .map (.query fun y hy => ?_)
    have h := hstep (.inr sq) sD (le_trans (Nat.le_succ _) ((Nat.le_add_right _ _).trans hreq))
      (Nat.le_add_right _ _) y hy
    exact ⟨h.1, ⟨.inr (.inl none), mem_lowerWith_map _ (WordInterface.mem_support_lowerWith_query
      (sigIface n) (.inr sq) (.inl none) _ hnone)⟩, h.2.trans (by omega)⟩

end Broadcast

end DolevStrong

/-! ### Request cost of absorbed machines -/

section Cost

variable {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} {iI : WordInterface I}
  {iE : WordInterface E} {M : ℕ → Machine I E}

/-- Total request cost bounded by a polynomial-time function of `(1^κ, z)`. -/
private abbrev HasCost (iE : WordInterface E) (Z : ℕ → List Bool → ProbOracleComp E Bool) : Prop :=
  ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
    ∀ κ z, OracleComp.IsCostBounded iE.requestCost (Z κ z) (B (κ, z))

/-- Every activation costs at most a fixed polynomial in `κ` and the request length. -/
private abbrev StepCost (M : ℕ → Machine I E) (iI : WordInterface I) (iE : WordInterface E) :
    Prop :=
  ∃ c d K : ℕ, ∀ κ q s, OracleComp.IsCostBounded iI.requestCost
    (((M κ).handle q).run s) (c * (4 * κ + K + (iE.request q).length) ^ d)

private theorem StepCost.of_budget {budget : PPTParam n → List Bool → ℕ}
    (hbudget : PolyBounded (fun x : PPTParam n × List Bool =>
      (encProd (encPPTParam n) encBits x).length) (fun x => budget x.1 x.2))
    (C : Finset (Fin n)) (hM : ∀ κ q s, OracleComp.IsCostBounded iI.requestCost
      (((M κ).handle q).run s) (budget ⟨κ, 0, C⟩ (iE.request q))) : StepCost M iI iE := by
  obtain ⟨c, d, hcd⟩ := hbudget.exists_le
  refine ⟨c, d, 2 * Nat.card (Finset (Fin n)) + 6, fun κ q s => (hM κ q s).mono
    ((hcd (⟨κ, 0, C⟩, iE.request q)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)))⟩
  have hcor := length_encFinite_lt C
  enc_len [encPPTParam_apply, encPPTParamFields]

private theorem HasCost.link (hM : StepCost M iI iE) {Z : ℕ → List Bool → ProbOracleComp E Bool}
    (hZ : HasCost iE Z) : HasCost iI (fun κ z => (M κ).link (Z κ z)) := by
  obtain ⟨c, d, K, hstep⟩ := hM
  obtain ⟨B, hB, hZ⟩ := hZ
  refine ⟨fun x => B x * (c * (4 * x.1 + K + B x) ^ d), by realize_ppt, fun κ z => ?_⟩
  let G := c * (4 * κ + K + B (κ, z)) ^ d
  have hrun {α} (prog : ProbOracleComp E α) (s : (M κ).State) (k : ℕ) (hk : k ≤ B (κ, z))
      (hprog : OracleComp.IsCostBounded iE.requestCost prog k) :
      OracleComp.IsCostBounded iI.requestCost ((M κ).runFrom prog s) (k * G) := by
    induction prog using ProbOracleComp.induction generalizing s k with
    | pure a => exact .pure _ _
    | sample_bind j cont ih =>
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
      exact ((ProbOracleComp.isCostBounded_sample _ _).bind fun u => ih u s k hk
        (by simpa using (OracleComp.IsCostBounded.liftBind_iff.mp hprog).2 u)).mono
        (Nat.zero_add _).le
    | query_bind q cont ih =>
      obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
      have hle : (iE.request q).length + 1 ≤ k := hle
      rw [Machine.runFrom_bind, Machine.runFrom_query]
      refine ((hstep κ q s).bind fun y => ih y.1 y.2 _ ((Nat.sub_le _ _).trans hk)
        (hcont y.1)).mono ?_
      have hG : c * (4 * κ + K + (iE.request q).length) ^ d ≤ G :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
      exact (Nat.add_le_add hG (Nat.mul_le_mul_right G (Nat.sub_le_sub_left (Nat.le_add_left 1 _)
        k))).trans_eq (by rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega)])
  exact ((ProbOracleComp.isCostBounded_sample _ _).bind fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hrun _ s _ le_rfl (hZ κ z))).mono
      (Nat.zero_add _).le

private theorem StepCost.routeCorrupt {In Out NetQ NetR : Type}
    {M : ℕ → Machine I (protocolSpec n In Out NetQ NetR)}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    (hM : StepCost M iI (WordInterface.protocol party net)) (C : Finset (Fin n)) :
    StepCost (fun κ => UC.routeCorrupt C (M κ)) iI
      (WordInterface.exec party (WordPort.sum party net)) := by
  obtain ⟨c, d, K, hM⟩ := hM
  have hle {a b : ℕ} (κ : ℕ) (h : a ≤ b) : c * (4 * κ + K + a) ^ d ≤ c * (4 * κ + K + b) ^ d :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_left h _) d)
  refine ⟨c, d, K, fun κ q s => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | u <;> dsimp only [UC.routeCorrupt, routeNet]
  · split_ifs
    · exact .pure _ _
    · exact hM κ (.inl (i, x)) s
  · split_ifs
    · exact (StateT.run_map _ ((M κ).handle (.inl (i, x))) s).symm ▸
        (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((hM κ (.inl (i, x)) s).mono (hle κ (Nat.le_succ _)))
    · exact .pure _ _
  · exact (StateT.run_map _ ((M κ).handle (.inr u)) s).symm ▸
      (OracleComp.isCostBounded_map_iff _ _ _).mpr ((hM κ (.inr u) s).mono (hle κ (Nat.le_succ _)))

private theorem stepCost_hybridReductionDep {m : ℕ} {ι : Fin m → Type}
    {E : (j : Fin m) → ι j → Type} (iE : (j : Fin m) → WordInterface (E j)) (j : Fin m)
    (F : (i : {i : Fin m // i ≠ j}) → SSP.Package OracleSpec.empty (E i.val)) :
    StepCost (fun κ => SSP.hybridReductionDep j fun i => F i κ) (iE j)
      (SSP.depSessionInterface iE) := by
  refine ⟨1, 1, 1, fun κ ⟨i, e⟩ s => ?_⟩
  by_cases h : i = j
  · subst h
    have he : ((SSP.hybridReductionDep i fun k => F k κ).handle ⟨i, e⟩).run s =
      (fun a => (a, s)) <$> ProbOracleComp.query (spec := E i) e := dite_eq_left rfl
    exact he ▸ ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := (iE i).requestCost) (.inr e))).mono (by
        change ((iE i).request e).length + 1 ≤ 1 * (4 * κ + 1 + ((iE i).request e).length) ^ 1
        rw [pow_one]
        omega)
  · have he : ((SSP.hybridReductionDep j fun k => F k κ).handle ⟨i, e⟩).run s =
      (fun x => (x.1, Function.update s i fun _ => x.2)) <$> ProbOracleComp.sample
        (Machine.closeProgram (((F ⟨i, h⟩ κ).handle e).run (s i h))) := dite_eq_right h
    exact he ▸ ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_sample _ _)).mono (Nat.zero_le _)

end Cost

/-! ### Computational composition for request-cost-bounded environments -/

/-- A steady simulator against a strict-PPT protocol gives a strict-PPT closed ideal session. -/
theorem SteadyAdversaryAdmissible.isPPT_execMachine {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {φ : Protocol n In Out NetQ NetR} {S : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hS : SteadyAdversaryAdmissible (WordPort.sum party net) adv S) (hφ : φ.IsPPT party net) :
    Machine.IsPPTFamily (execMachine φ S) WordInterface.empty (WordInterface.exec party adv) := by
  obtain ⟨⟨a, ha⟩, budget, hbudget, sends⟩ := hS
  have hq := party.queryDecoder.computableInPolyTime.encoding_comp
  refine (a.liftAdversary party).isPPT_comp_of_steady_cost (hφ.corruptRouter hparty) ha
    (fun p w => budget p w + ((party.query (party.queryDecoder.decode w)).length + 1))
    (by realize_ppt) fun p req s => ?_
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · exact ((OracleComp.isCostBounded_run_lift _).mpr
      (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)))
      (cost := (WordInterface.protocol party (party.sum net)).requestCost)
        (.inr (.inl (party.queryDecoder.decode w))))).mono (Nat.le_add_left _ _)
  · exact (isCostBounded_liftRightProgram (WordInterface.net party) _ (sends p w s)).mono
      (Nat.le_add_right _ _)

section Het

variable {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}

/-- Heterogeneous composition for environments of polynomial request cost. -/
theorem close_composeHetFamily_of_cost (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) → ExecAdversary n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)
      (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    {nq₁ : (j : Fin m) → WordPort (NQ₁ j) (NR₁ j)} {nq₂ : (j : Fin m) → WordPort (NQ₂ j) (NR₂ j)}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ∀ j, ComputableInPolyTime (fun w => ((subParty j).queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party net subParty) {budget : PPTParam n → List Bool → ℕ}
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ p (req : (WordInterface.protocol party net).Channel × List Bool) s,
      OracleComp.IsCostBounded (hetMultiPartyInterface subParty).requestCost
        (((ρ p.secParam p.corrupted).handle
          ((WordInterface.protocol party net).decodeQuery req.1 req.2)).run s) (budget p req.2))
    (hπ : ∀ j, (π j).IsPPT (subParty j) (nq₁ j)) (hφ : ∀ j, (φ j).IsPPT (subParty j) (nq₂ j))
    (hS : ∀ j, SteadyAdversaryAdmissible (WordPort.sum (subParty j) (nq₂ j))
      (WordPort.sum (subParty j) (nq₁ j)) (S j))
    (hZ : Z.IsPPT party (WordPort.sum party
      (WordPort.hetMultiNet net fun j => WordPort.sum (subParty j) (nq₁ j))))
    (hcost : HasPolyRequestCost party (WordPort.sum party
      (WordPort.hetMultiNet net fun j => WordPort.sum (subParty j) (nq₁ j))) Z)
    (hslot : ∀ j (D : Environment n (SubIn j) (SubOut j) (RoutedNetQ n (SubIn j) (NQ₁ j))
        (RoutedNetR (SubOut j) (NR₁ j))),
      D.IsPPT (subParty j) (WordPort.sum (subParty j) (nq₁ j)) →
      HasPolyRequestCost (subParty j) (WordPort.sum (subParty j) (nq₁ j)) D →
      Computational.Close (exec (π j) (dummyAdversary n _ _) C D) (exec (φ j) (S j) C D)) :
    Computational.Close (exec (composeHetFamily ρ π) (dummyAdversary n _ _) C Z)
      (exec (composeHetFamily ρ φ) (hetMultiHybridSim S) C Z) := by
  let subNet j := WordPort.sum (subParty j) (nq₁ j)
  let iE j := WordInterface.exec (subParty j) (subNet j)
  let real j κ := corruptRouter C (π j κ C)
  let ideal j κ := execMachine (φ j) (S j) κ C
  let W κ (C : Finset (Fin n)) :=
    pkgMultiHybridWrap (NQ := fun i => RoutedNetQ n (SubIn i) (NQ₁ i))
      (fun (j : Fin m) r => (⟨j, r⟩ : (i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))) (ρ κ C)
  have hreal j : SSP.Package.IsPPT (real j) WordInterface.empty (iE j) :=
    ((hπ j).corruptRouter (hsubParty j)).toPackage C
  have hideal j : SSP.Package.IsPPT (ideal j) WordInterface.empty (iE j) :=
    ((hS j).isPPT_execMachine (hsubParty j) (hφ j)).toPackage C
  have hW : Machine.IsPPTFamily (fun κ C => routeCorrupt C (W κ C)) (SSP.depSessionInterface iE)
      (WordInterface.exec party (WordPort.sum party (net.hetMultiNet subNet))) :=
    let ⟨a⟩ := hρ
    Machine.IsPPTFamily.routeCorrupt hparty ⟨a.hetMultiHybridWrap subNet⟩
  have hWcost : StepCost (fun κ => routeCorrupt C (W κ C)) (SSP.depSessionInterface iE)
      (WordInterface.exec party (WordPort.sum party (net.hetMultiNet subNet))) := by
    have hq := (net.hetMultiNet subNet).queryDecoder.computableInPolyTime.encoding_comp
    refine .routeCorrupt (.of_budget (budget := fun p w => budget p w + budget p w.tail +
      budget p [] + (((net.hetMultiNet subNet).query
        ((net.hetMultiNet subNet).queryDecoder.decode w)).length + 1))
      (ComputableInPolyTime.polyBounded (by realize_ppt)) C fun κ q s => ?_) C
    let w := (WordInterface.protocol party (net.hetMultiNet subNet)).request q
    have h := isCostBounded_pkgMultiHybridWrap_hetMultiNet party net subParty subNet (ρ κ C) _
      ((WordInterface.protocol party (net.hetMultiNet subNet)).channel q,
        (WordInterface.protocol party (net.hetMultiNet subNet)).request q) s
      (fun _ => (sends ⟨κ, 0, C⟩ (.inl (), _) s).mono (((Nat.le_add_right _ _).trans
        (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)))
      (fun nq _ hnq => by
        obtain rfl | ⟨_, rfl⟩ := hnq
        · exact (sends ⟨κ, 0, C⟩ (.inr (), _) s).mono (((Nat.le_add_left _ _).trans
            (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
        · exact (sends ⟨κ, 0, C⟩ (.inr (), []) s).mono
            ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
      (Nat.le_add_left _ (budget ⟨κ, 0, C⟩ w + budget ⟨κ, 0, C⟩ w.tail + budget ⟨κ, 0, C⟩ []))
    rwa [WordInterface.decodeQuery_request] at h
  let A := absorbHetMultiHybrid C ρ Z
  have hA : SSP.Distinguisher.IsPPT A (SSP.depSessionInterface iE) :=
    let ⟨cap, hcap, hreach⟩ := hW.replyCapOn_of_cost C Z hcost
    Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ hW C cap hcap hreach
  have hAcost : HasCost (SSP.depSessionInterface iE) A := HasCost.link hWcost hcost
  refine (Computational.Close.of_eval_eq fun κ z =>
    congrArg ProbComp.eval (exec_composeHetFamily_dummy ρ π C Z κ z)).trans
      ((Computational.Close.parFinDep (real := real) (ideal := ideal) (A := A) fun j => ?_).trans
        (Computational.Close.of_eval_eq fun κ z =>
          (eval_exec_composeHetFamily_hetMultiHybridSim ρ φ S C Z κ z).symm))
  let F (i : {i : Fin m // i ≠ j}) κ := Game.hybridFamily (real · κ) (ideal · κ) j i.val
  have hF : SSP.Package.IsPPT (fun κ => SSP.hybridReductionDep j fun i => F i κ)
      (iE j) (SSP.depSessionInterface iE) := SSP.isPPT_hybridReductionDep j fun i => by
    by_cases h : i.val < j
    · exact (funext fun _ => ite_eq_left h : F i = ideal i.val) ▸ hideal i.val
    · exact (funext fun _ => ite_eq_right h : F i = real i.val) ▸ hreal i.val
  let D : SSP.Distinguisher _ := fun κ z =>
    (SSP.hybridReductionDep j fun i => F i κ).link (A κ z)
  have hD : SSP.Distinguisher.IsPPT D (iE j) :=
    let ⟨cap, hcap, hreach⟩ := Machine.IsPPTFamily.replyCapOn_of_cost hF ∅ A hAcost
    Machine.isOraclePPTOn_lowerWith_link_of_reachable hA hF ∅ cap hcap hreach
  exact (Computational.Close.of_eval_eq fun κ z =>
    congrArg ProbComp.eval (exec_dummyAdversary (π j) C D κ z)).symm.trans
      (hslot j D hD (HasCost.link (stepCost_hybridReductionDep iE j F) hAcost))

end Het

/-! ### Protocols, slot simulators and word ports over `fot Bool` -/

/-- Backdoor queries of the slots of `multiHComWordProtocolOfEUFCMA`: the signature-based broadcast
at slot `0` and `HCom2BitOTCompNetQ` at each slot `e.succ`. -/
abbrev MultiHComOfEUFCMASubBackQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiDSSigFullNetQ n) fun _ => HCom2BitOTCompNetQ

/-- Backdoor replies of the slots of `multiHComWordProtocolOfEUFCMA`. -/
abbrev MultiHComOfEUFCMASubBackR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (DSSigFullNetR n) fun _ => HCom2BitOTCompNetR

/-- Unrouted network queries of `multiHComWordProtocolOfEUFCMA`. -/
abbrev MultiHComOfEUFCMACompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 1) (MultiHComBCNetQ n) fun j =>
    RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComOfEUFCMASubBackQ n j)

/-- Unrouted network replies of `multiHComWordProtocolOfEUFCMA`. -/
abbrev MultiHComOfEUFCMACompNetR (n : ℕ) : Type :=
  MultiHComNetR ⊕ ((j : Fin (pairCount n + 1)) ×
    RoutedNetR (MultiHComBCSubOut n j) (MultiHComOfEUFCMASubBackR n j))

/-- Backdoor queries of the slots of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMASubBackQ (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (MultiDSSigFullNetQ n)
    (Fin.cases (MultiHComOfEUFCMACompNetQ n) fun _ => HComMulOfBitOTCompNetQ)

/-- Backdoor replies of the slots of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMASubBackR (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (DSSigFullNetR n)
    (Fin.cases (MultiHComOfEUFCMACompNetR n) fun _ => HComMulOfBitOTCompNetR)

/-- Unrouted network queries of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMACompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) fun j =>
    RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfEUFCMASubBackQ n j)

/-- Unrouted network replies of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMACompNetR (n : ℕ) : Type :=
  AuthGMWNetR ⊕ ((j : Fin (pairCount n + 2)) ×
    RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfEUFCMASubBackR n j))

/-- Statically routed network queries of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMARealQ (n : ℕ) : Type :=
  RoutedNetQ n (AuthGMWInput n) (AuthGMWOfEUFCMACompNetQ n)

/-- Statically routed network replies of `authGMWWordProtocolOfEUFCMA`. -/
abbrev AuthGMWOfEUFCMARealR (n : ℕ) : Type := RoutedNetR AuthGMWOutput (AuthGMWOfEUFCMACompNetR n)

/-- Backdoor ports of the slots of `multiHComWordProtocolOfEUFCMA` (`n ≥ 1`). -/
@[expose] noncomputable def multiHComOfEUFCMASubBackPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 1)) →
      WordPort (MultiHComOfEUFCMASubBackQ n j) (MultiHComOfEUFCMASubBackR n j) :=
  singleSlotPort (multiDSSigFullNetPort n) fun _ => hCom2CompNetPortOf hComBitOTRealNetPort

/-- Network port of `multiHComWordProtocolOfEUFCMA` (`n ≥ 1`). -/
@[expose] noncomputable def multiHComOfEUFCMACompNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComOfEUFCMACompNetQ n) (MultiHComOfEUFCMACompNetR n) :=
  (multiHComBCNetPort n).hetMultiNet fun j =>
    (multiHComBCSubPartyPort n j).sum (multiHComOfEUFCMASubBackPort n j)

/-- Backdoor ports of the slots of `authGMWWordProtocolOfEUFCMA` (`n ≥ 1`). -/
@[expose] noncomputable def authGMWOfEUFCMASubBackPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 2)) →
      WordPort (AuthGMWOfEUFCMASubBackQ n j) (AuthGMWOfEUFCMASubBackR n j) :=
  singleSlotPort (multiDSSigFullNetPort n)
    (singleSlotPort (multiHComOfEUFCMACompNetPort n) fun _ => hComMulOfBitOTCompNetPort)

/-- Statically routed network port of `authGMWWordProtocolOfEUFCMA` (`n ≥ 1`). -/
noncomputable abbrev authGMWOfEUFCMARealNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfEUFCMARealQ n) (AuthGMWOfEUFCMARealR n) :=
  (authGMWPartyPort n).sum ((authGMWBCNetPort n).hetMultiNet fun j =>
    (authGMWBCSubPartyPort n j).sum (authGMWOfEUFCMASubBackPort n j))

/-- Statically routed network port of `maliciousGMWCircuitFamilyProtocolOfEUFCMA` (`n ≥ 1`). -/
noncomputable abbrev maliciousGMWCircuitFamilyOfEUFCMARealNetPort (n : ℕ) [NeZero n] :=
  maliciousGMWCircuitFamilyComposeRealNetPort n (authGMWOfEUFCMARealNetPort n)

section Defs

variable (S : WordSignatureScheme) (n t : ℕ) (cap : ℕ → ℕ)

/-- Slot protocols of `multiHComWordProtocolOfEUFCMA`: signature-based broadcast at slot `0`, then
pairwise commitments over `fot Bool`. -/
@[expose] def multiHComWordSlotsOfEUFCMA : (j : Fin (pairCount n + 1)) →
    Protocol n (MultiHComBCSubIn n j) (MultiHComBCSubOut n j)
      (MultiHComOfEUFCMASubBackQ n j) (MultiHComOfEUFCMASubBackR n j) :=
  singleSlotProto (multiDSWordProtocolOfEUFCMA S n t (multiHComBCCap n cap) multiHComBCMsgCap)
    (multiHComPairSubsOfBitOT n cap)

/-- The `n`-party commitment protocol of `multiHComWordProtocolOfBCBitOT` with its ideal broadcast
replaced by `DolevStrong.multiDSWordProtocolOfEUFCMA`. -/
@[expose] def multiHComWordProtocolOfEUFCMA :
    Protocol n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfEUFCMACompNetQ n) (MultiHComOfEUFCMACompNetR n) :=
  composeHetFamily (multiHComHybridWordOfBC n cap) (multiHComWordSlotsOfEUFCMA S n t cap)

/-- Slot simulators translating `multiHComWordProtocolOfEUFCMA` to
`multiHComWordProtocolOfBCBitOT`: the broadcast simulator at slot `0`, forwarding elsewhere. -/
@[expose] def multiHComWordSlotSimsOfEUFCMA : (j : Fin (pairCount n + 1)) →
    ExecAdversary n (MultiHComBCSubIn n j) (MultiHComBCSubOut n j)
      (MultiHComOfBCBitOTSubBackQ n j) (MultiHComOfBCBitOTSubBackR n j)
      (RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComOfEUFCMASubBackQ n j))
      (RoutedNetR (MultiHComBCSubOut n j) (MultiHComOfEUFCMASubBackR n j)) :=
  Fin.cases (multiDSWordSimOfEUFCMA S n t (multiHComBCCap n cap) multiHComBCMsgCap)
    fun _ => dummyAdversary n _ _

/-- Slot protocols of `authGMWWordProtocolOfEUFCMA`: signature-based broadcast at slot `0`, the
commitment protocol at slot `1`, then pairwise multiplications over `fot Bool`. -/
@[expose] def authGMWWordSlotsOfEUFCMA : (j : Fin (pairCount n + 2)) →
    Protocol n (AuthGMWBCSubIn n j) (AuthGMWBCSubOut n j)
      (AuthGMWOfEUFCMASubBackQ n j) (AuthGMWOfEUFCMASubBackR n j) :=
  singleSlotProto (multiDSWordProtocolOfEUFCMA S n t (authGMWBCCap n cap) multiBCBitMsgCap)
    (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
      (multiHComWordProtocolOfEUFCMA S n t (authGMWMultiCap n cap)) fun e =>
      (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e))

/-- The authenticated GMW protocol of `authGMWWordProtocolOfBCBitOT` with both ideal broadcasts
replaced by separate instances of `DolevStrong.multiDSWordProtocolOfEUFCMA`. -/
@[expose] def authGMWWordProtocolOfEUFCMA :
    Protocol n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfEUFCMACompNetQ n) (AuthGMWOfEUFCMACompNetR n) :=
  composeHetFamily (authGMWHybridWordOfBC n cap) (authGMWWordSlotsOfEUFCMA S n t cap)

/-- Slot simulators translating `authGMWWordProtocolOfEUFCMA` to `authGMWWordProtocolOfBCBitOT`. -/
@[expose] def authGMWWordSlotSimsOfEUFCMA : (j : Fin (pairCount n + 2)) →
    ExecAdversary n (AuthGMWBCSubIn n j) (AuthGMWBCSubOut n j)
      (AuthGMWOfBCBitOTSubBackQ n j) (AuthGMWOfBCBitOTSubBackR n j)
      (RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfEUFCMASubBackQ n j))
      (RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfEUFCMASubBackR n j)) :=
  Fin.cases (multiDSWordSimOfEUFCMA S n t (authGMWBCCap n cap) multiBCBitMsgCap)
    (Fin.cases (hetMultiHybridSim (multiHComWordSlotSimsOfEUFCMA S n t (authGMWMultiCap n cap)))
      fun _ => dummyAdversary n _ _)

variable (wIn wOut : ℕ → ℕ) (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))

/-- Uniform circuit-family malicious GMW whose only ideal functionality besides the synchronous
network with per-session round-`0` key registration is the local bit OT `fot Bool`. -/
@[expose] def maliciousGMWCircuitFamilyProtocolOfEUFCMA :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) :=
  maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C (authGMWWordProtocolOfEUFCMA S n t)

/-- Adversary against `maliciousGMWCircuitFamilyProtocolOfBCBitOT` simulating both signature-based
broadcasts and forwarding all other network traffic. -/
@[expose] def maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA :
    ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n)
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n)) :=
  hybridSim (hetMultiHybridSim
    (authGMWWordSlotSimsOfEUFCMA S n t (gmwCircuitFamilyCap n wIn wOut C)))

/-- Straight-line simulator of `maliciousGMWCircuitFamilyProtocolOfEUFCMA` against
`fsfeCircuitFamily`, fixed before the adversary, corruption set, environment and sampler. -/
@[expose] def maliciousGMWCircuitFamilySimOfEUFCMA :
    ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
      (SFEBackdoorReply n) (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n)) :=
  compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C)
    (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C)

end Defs

/-! ### Concrete EUF-CMA and statistical bound -/

section Concrete

variable (S : WordSignatureScheme) {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) (D : Finset (Fin n))

/-- `n - |D|` times the success probability of the explicit forger `multiSyncSigForger` running
`Z` wrapped with `multiDSHybrid` via `absorbHybrid` on the auxiliary word `z`. -/
@[expose] noncomputable def broadcastEufCmaErr (msgCap : ℕ → ℕ)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)))
    (κ : ℕ) (z : List Bool) : ℝ≥0 :=
  ((n - D.card : ℕ) : ℝ≥0) * Game.succProbability (S.eufCmaGame
    (multiSyncSigForger S n (t + 1) cap msgCap D
      (absorbHybrid D (multiDSHybrid n t cap msgCap) Z) fun _ => pure z) κ).eval

/-- Environment of the broadcast slot inside `multiHComWordProtocolOfEUFCMA`. -/
@[expose] def multiHComBroadcastEnvOfEUFCMA (Z : Environment n (MultiHComInput n)
      (MultiHComOutput n) (RoutedNetQ n (MultiHComInput n) (MultiHComOfEUFCMACompNetQ n))
      (RoutedNetR (MultiHComOutput n) (MultiHComOfEUFCMACompNetR n))) :=
  hetSessionHopEnv D (multiHComHybridWordOfBC n cap) (multiHComWordSlotsOfEUFCMA S n t cap)
    (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
      (fMultiBCWord n (multiHComBCCap n cap) multiHComBCMsgCap).toProtocol
      (multiHComPairSubsOfBitOT n cap)) (multiHComWordSlotSimsOfEUFCMA S n t cap) Z 0

/-- Environment of each slot inside `authGMWWordProtocolOfEUFCMA`. -/
@[expose] def authGMWSlotEnvOfEUFCMA (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfEUFCMARealQ n) (AuthGMWOfEUFCMARealR n)) :=
  hetSessionHopEnv D (authGMWHybridWordOfBC n cap) (authGMWWordSlotsOfEUFCMA S n t cap)
    (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
      (fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol
      (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
        (multiHComWordProtocolOfBCBitOT n (authGMWMultiCap n cap))
        fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
          (pair0 e) (pair1 e) (pair0_ne_pair1 e))) (authGMWWordSlotSimsOfEUFCMA S n t cap) Z

/-- Sum of the EUF-CMA errors of the two broadcasts run by `authGMWWordProtocolOfEUFCMA`. -/
@[expose] noncomputable def authGMWEufCmaErr (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfEUFCMARealQ n) (AuthGMWOfEUFCMARealR n)) (κ : ℕ) (z : List Bool) : ℝ≥0 :=
  broadcastEufCmaErr S t (authGMWBCCap n cap) D multiBCBitMsgCap
      (authGMWSlotEnvOfEUFCMA S t cap D Z 0) κ z +
    broadcastEufCmaErr S t (multiHComBCCap n (authGMWMultiCap n cap)) D multiHComBCMsgCap
      (multiHComBroadcastEnvOfEUFCMA S t (authGMWMultiCap n cap) D
        (authGMWSlotEnvOfEUFCMA S t cap D Z (0 : Fin (pairCount n + 1)).succ)) κ z

variable {D} (hD : D.card ≤ t ∨ D = Finset.univ)
include hD

private theorem advantage_broadcast_le_eufCma (msgCap : ℕ → ℕ) (Z) (κ : ℕ) (z : List Bool) :
    advantage (multiDSWordProtocolOfEUFCMA S n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (dummyAdversary n _ _) (multiDSWordSimOfEUFCMA S n t cap msgCap) D Z κ z ≤
      broadcastEufCmaErr S t cap D msgCap Z κ z := by
  simpa only [broadcastEufCmaErr, advantage_compSim_dummy, absorbAdversary_dummy] using
    ucAdvantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le S t cap msgCap
      (dummyAdversary n _ _) D hD Z κ z

private theorem advantage_multiHCom_le_eufCma (Z) (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfEUFCMA S n t cap) (multiHComWordProtocolOfBCBitOT n cap)
      (dummyAdversary n _ _) (hetMultiHybridSim (multiHComWordSlotSimsOfEUFCMA S n t cap)) D Z κ z ≤
      broadcastEufCmaErr S t (multiHComBCCap n cap) D multiHComBCMsgCap
        (multiHComBroadcastEnvOfEUFCMA S t cap D Z) κ z := by
  refine (advantage_composeHetFamily_le_sum _ _ _ _ D Z κ z).trans ?_
  rw [Fin.sum_univ_succ]
  exact (add_le_add (advantage_broadcast_le_eufCma S t _ hD _ _ κ z) (Finset.sum_le_sum fun _ _ =>
    (Game.advantage_self _).le)).trans_eq ((congrArg _ Finset.sum_const_zero).trans (add_zero _))

/-- Replacing both ideal broadcasts is bounded by `authGMWEufCmaErr`, the sum of the success
probabilities of two explicit EUF-CMA forgers, each scaled by `n - |D|`, for every `n`, unbounded
environment, and corruption set with `|D| ≤ t` or full corruption `D = Finset.univ`. -/
theorem advantage_authGMWWordProtocolOfEUFCMA_le_eufCma (Z) (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfEUFCMA S n t cap) (authGMWWordProtocolOfBCBitOT n cap)
      (dummyAdversary n _ _) (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)) D Z κ z ≤
      authGMWEufCmaErr S t cap D Z κ z := by
  refine (advantage_composeHetFamily_le_sum _ _ _ _ D Z κ z).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  exact (add_le_add (advantage_broadcast_le_eufCma S t _ hD _ _ κ z)
    (add_le_add (advantage_multiHCom_le_eufCma S t _ hD _ κ z) (Finset.sum_le_sum fun _ _ =>
      (Game.advantage_self _).le))).trans_eq (congrArg _ ((congrArg _ Finset.sum_const_zero).trans
        (add_zero _)))

variable {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  {Q R : Type} (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) Q R)
  (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (κ : ℕ) (z : List Bool)

omit hD in
private theorem exec_simOfEUFCMA_eq :
    exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C)
          (compSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) A)) D Z κ z =
      exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z := by
  rw [exec_compSim, absorbAdversary_compSim, exec_compSim, maliciousGMWCircuitFamilySimOfEUFCMA,
    exec_compSim]

/-- Pointwise bound for every `n`, circuit family, unbounded adversary, environment, and
corruption set with `|D| ≤ t` or full corruption `D = Finset.univ`: `authGMWEufCmaErr` (sum of
the success probabilities of two explicit EUF-CMA forgers, each scaled by `n - |D|`) plus the
simulator gap left over ideal broadcast and `fot Bool`. -/
theorem advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add :
    let B := compSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) A
    advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z ≤
      authGMWEufCmaErr S t (gmwCircuitFamilyCap n wIn wOut C) D (absorbHybrid D
          (maliciousGMWCircuitFamilyHybrid n wIn wOut C) (absorbAdversary D A Z)) κ z +
        advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
          (fsfeCircuitFamily n wIn wOut C).toProtocol B
          (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) B) D Z κ z := by
  intro B
  refine (advantage_triangle _ (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C) _ _ B _ D
    Z κ z).trans (add_le_add (le_of_eq_of_le ?_ (advantage_authGMWWordProtocolOfEUFCMA_le_eufCma S t
      (gmwCircuitFamilyCap n wIn wOut C) hD _ κ z)) (le_of_eq ?_))
  · rw [advantage, exec_eq_exec_dummy, exec_compSim]
    exact congrArg₂ Game.advantage (congrArg ProbComp.eval (exec_compose_dummy _ _ D _ κ z))
      (eval_exec_compose_hybridSim _ _ _ D _ κ z)
  · rw [advantage, advantage, exec_simOfEUFCMA_eq]

/-- Concrete bound with the statistical error of `maliciousGMWCircuitFamilyProtocolOfBCBitOT` when
the simulated broadcast adversary and the environment make at most `q` external calls. -/
theorem advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma {q : ℕ}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary D
      (compSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) A) Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z ≤
      authGMWEufCmaErr S t (gmwCircuitFamilyCap n wIn wOut C) D (absorbHybrid D
          (maliciousGMWCircuitFamilyHybrid n wIn wOut C) (absorbAdversary D A Z)) κ z +
        authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
          (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q) :=
  (advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add S t hD C A Z κ z).trans
    (add_le_add_right (advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le n wIn wOut C _ D Z κ
      q z hq) _)

end Concrete

/-! ### Uniform strict-PPT and steadiness certificates -/

section Certificates

variable (S : WordSignatureScheme) (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
  (hcap : ComputableInPolyTime cap encUnary encUnary)
include hcap

/-- `multiHComWordProtocolOfEUFCMA` is uniform strict PPT for fixed `n ≥ 1` and `t`. -/
theorem multiHComWordProtocolOfEUFCMA_isPPT :
    (multiHComWordProtocolOfEUFCMA S n t cap).IsPPT (multiHComPartyPort n)
      (multiHComOfEUFCMACompNetPort n) :=
  isPPT_composeHetFamily_multiHComPairSubsOfBitOT n hcap
    (multiDSWordProtocolOfEUFCMA_isPPT S n t
      (computable_multiHComBCCap n (ComputableInPolyTime.unary_to_binary.comp hcap))
      (msgCap := multiHComBCMsgCap) (.const 1) fun _ => le_rfl)

private theorem steady_multiHComSlotSims : ∀ j : Fin (pairCount n + 1), SteadyAdversaryAdmissible
    ((multiHComBCSubPartyPort n j).sum (multiHComOfBCBitOTSubBackPort n j))
    ((multiHComBCSubPartyPort n j).sum (multiHComOfEUFCMASubBackPort n j))
    (multiHComWordSlotSimsOfEUFCMA S n t cap j) :=
  Fin.cases (steadyAdversaryAdmissible_multiDSWordSimOfEUFCMA S n t (msgCap := multiHComBCMsgCap)
    (computable_multiHComBCCap n (ComputableInPolyTime.unary_to_binary.comp hcap)) (.const 1)
      fun _ => le_rfl) fun _ => steadyAdversaryAdmissible_dummy n _

private theorem steady_authGMWSlotSims : ∀ j : Fin (pairCount n + 2), SteadyAdversaryAdmissible
    ((authGMWBCSubPartyPort n j).sum (authGMWOfBCBitOTSubBackPort n j))
    ((authGMWBCSubPartyPort n j).sum (authGMWOfEUFCMASubBackPort n j))
    (authGMWWordSlotSimsOfEUFCMA S n t cap j) :=
  Fin.cases (steadyAdversaryAdmissible_multiDSWordSimOfEUFCMA S n t (msgCap := multiBCBitMsgCap)
    (computable_authGMWBCCap n (ComputableInPolyTime.unary_to_binary.comp hcap)) (.const 1)
      fun _ => le_rfl)
    (Fin.cases (.hetMultiHybridSim (multiHComPartyPort n) (multiHComBCNetPort n)
      (multiHComBCSubPartyPort n) (multiHComOfEUFCMASubBackPort n) (multiHComOfBCBitOTSubBackPort n)
      (steady_multiHComSlotSims S n t (computable_authGMWCaps_unary n hcap).1))
      fun _ => steadyAdversaryAdmissible_dummy n _)

private theorem authGMWSlots_isPPT : ∀ j : Fin (pairCount n + 2),
    (authGMWWordSlotsOfEUFCMA S n t cap j).IsPPT (authGMWBCSubPartyPort n j)
      (authGMWOfEUFCMASubBackPort n j) :=
  have ⟨hmulti, hpair, _⟩ := computable_authGMWCaps_unary n hcap
  have ⟨certMul⟩ := hComMulWordProtocolOfBitOT_isPPT hpair
  Fin.cases (multiDSWordProtocolOfEUFCMA_isPPT S n t (msgCap := multiBCBitMsgCap)
    (computable_authGMWBCCap n (ComputableInPolyTime.unary_to_binary.comp hcap)) (.const 1)
      fun _ => le_rfl)
    (Fin.cases (multiHComWordProtocolOfEUFCMA_isPPT S n t hmulti) fun e =>
      ⟨certMul.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)⟩)

/-- `authGMWWordProtocolOfEUFCMA` is uniform strict PPT for fixed `n ≥ 1` and `t`. -/
theorem authGMWWordProtocolOfEUFCMA_isPPT :
    (authGMWWordProtocolOfEUFCMA S n t cap).IsPPT (authGMWPartyPort n)
      ((authGMWBCNetPort n).hetMultiNet fun j =>
        (authGMWBCSubPartyPort n j).sum (authGMWOfEUFCMASubBackPort n j)) :=
  have hbin := ComputableInPolyTime.unary_to_binary.comp hcap
  composeHetFamily_isPPT_of_steady (Fin.cases (WordPort.computable_partyIndex (multiBCInputPort n))
      (Fin.cases (WordPort.computable_partyIndex (multiHComIn n)) fun _ =>
        WordPort.computable_partyIndex hcomMulIn))
    (authGMWHybridWordOfBCCert n hbin) (authGMWHybridWordOfBCCert_growth_replyBound n hbin)
    (authGMWHybridWordOfBCBudget n cap) (computable_authGMWHybridWordOfBCBudget n hbin)
    (isCostBounded_authGMWHybridWordOfBC cap) (authGMWSlots_isPPT S n t hcap)

/-! ### Closeness to the ideal-broadcast protocols under EUF-CMA -/

variable {S t} (eufCma : S.EUFCMA) {D : Finset (Fin n)} (hD : D.card ≤ t ∨ D = Finset.univ)
include eufCma hD

omit hcap in
private theorem close_broadcast_of_eufCma {bcCap msgCap : ℕ → ℕ}
    (hbc : ComputableInPolyTime bcCap encUnary encNat)
    (hmsg : ComputableInPolyTime msgCap encUnary encNat) (Z)
    (hZ : Environment.IsPPT Z (multiBCPartyPort n) (multiDSSigRoutedNetPort n))
    (hcost : HasPolyRequestCost (multiBCPartyPort n) (multiDSSigRoutedNetPort n) Z) :
    Computational.Close
      (exec (multiDSWordProtocolOfEUFCMA S n t bcCap msgCap) (dummyAdversary n _ _) D Z)
      (exec (fMultiBCWord n bcCap msgCap).toProtocol
        (multiDSWordSimOfEUFCMA S n t bcCap msgCap) D Z) :=
  (multiDSWordOfEUFCMA_close_of_card_le S eufCma t hbc hmsg
    (Adversary.isPPT_dummyAdversary n _)
    (steadyAdversaryAdmissible_dummy n _).requestCostBounded D hD hZ hcost).trans
      (Computational.Close.of_eval_eq fun _ _ => by rw [exec_compSim, absorbAdversary_dummy])

private theorem close_multiHCom_of_eufCma {Z}
    (hZ : Environment.IsPPT Z (multiHComPartyPort n)
      ((multiHComPartyPort n).sum (multiHComOfEUFCMACompNetPort n)))
    (hcost : HasPolyRequestCost (multiHComPartyPort n)
      ((multiHComPartyPort n).sum (multiHComOfEUFCMACompNetPort n)) Z) :
    Computational.Close (exec (multiHComWordProtocolOfEUFCMA S n t cap) (dummyAdversary n _ _) D Z)
      (exec (multiHComWordProtocolOfBCBitOT n cap)
        (hetMultiHybridSim (multiHComWordSlotSimsOfEUFCMA S n t cap)) D Z) := by
  have hbin := ComputableInPolyTime.unary_to_binary.comp hcap
  have hbc := computable_multiHComBCCap n hbin
  obtain ⟨pairCert⟩ := hCom2BitOTWordProtocol_isPPT
    (show ComputableInPolyTime (multiHComPairCap n cap) encUnary encUnary by
      realize_ppt [multiHComPairCap])
  have hpair (e : Fin (pairCount n)) := pairCert.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)
  exact close_composeHetFamily_of_cost D (nq₁ := multiHComOfEUFCMASubBackPort n)
    (nq₂ := multiHComOfBCBitOTSubBackPort n) (WordPort.computable_partyIndex (multiHComIn n))
    (Fin.cases (WordPort.computable_partyIndex (multiBCInputPort n)) fun _ =>
      WordPort.computable_partyIndex hcomIn)
    (multiHComHybridWordOfBC_isPPT n hbin) (computable_multiHComHybridWordOfBCBudget n)
    (isCostBounded_multiHComHybridWordOfBC cap)
    (Fin.cases (multiDSWordProtocolOfEUFCMA_isPPT S n t hbc (msgCap := multiHComBCMsgCap)
      (.const 1) fun _ => le_rfl) fun e => ⟨hpair e⟩)
    (Fin.cases (multiHComBCSubFamily_isPPT n hbin 0) fun e => ⟨hpair e⟩)
    (steady_multiHComSlotSims S n t hcap) hZ hcost
    (Fin.cases (close_broadcast_of_eufCma n eufCma hD hbc (.const 1)) fun _ _ _ _ =>
      Computational.Close.of_eval_eq fun _ _ => rfl)

private theorem close_authGMW_of_eufCma {Z}
    (hZ : Environment.IsPPT Z (authGMWPartyPort n) (authGMWOfEUFCMARealNetPort n))
    (hcost : HasPolyRequestCost (authGMWPartyPort n) (authGMWOfEUFCMARealNetPort n) Z) :
    Computational.Close (exec (authGMWWordProtocolOfEUFCMA S n t cap) (dummyAdversary n _ _) D Z)
      (exec (authGMWWordProtocolOfBCBitOT n cap)
        (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)) D Z) := by
  have hbin := ComputableInPolyTime.unary_to_binary.comp hcap
  obtain ⟨hmulti, hpair, -⟩ := computable_authGMWCaps_unary n hcap
  obtain ⟨certMul⟩ := hComMulWordProtocolOfBitOT_isPPT hpair
  exact close_composeHetFamily_of_cost D (nq₁ := authGMWOfEUFCMASubBackPort n)
    (nq₂ := authGMWOfBCBitOTSubBackPort n) (WordPort.computable_partyIndex (authGMWInputPort n))
    (Fin.cases (WordPort.computable_partyIndex (multiBCInputPort n))
      (Fin.cases (WordPort.computable_partyIndex (multiHComIn n)) fun _ =>
        WordPort.computable_partyIndex hcomMulIn))
    ⟨authGMWHybridWordOfBCCert n hbin⟩ (computable_authGMWHybridWordOfBCBudget n hbin)
    (isCostBounded_authGMWHybridWordOfBC cap) (authGMWSlots_isPPT S n t hcap)
    (Fin.cases (authGMWBCSubFamily_isPPT n hbin 0)
      (Fin.cases (multiHComWordProtocolOfBCBitOT_isPPT n hmulti) fun e =>
        ⟨certMul.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)⟩))
    (steady_authGMWSlotSims S n t hcap) hZ hcost
    (Fin.cases (close_broadcast_of_eufCma n eufCma hD (computable_authGMWBCCap n hbin) (.const 1))
      (Fin.cases (fun _ => close_multiHCom_of_eufCma n hmulti eufCma hD) fun _ _ _ _ =>
        Computational.Close.of_eval_eq fun _ _ => rfl))

end Certificates

/-! ### Threshold source profile and uniform emulation -/

/-- Steady adversaries, environments of polynomial request cost over every reply sequence, and
static corruption sets with at most `t` parties or full corruption. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfEUFCMAThresholdSource (n t : ℕ) [NeZero n]
    {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) Q R :=
  (maliciousGMWCircuitFamilySteadyExecCutSource n (authGMWOfEUFCMARealNetPort n) ctl).andTester
    fun _ D _ => D.card ≤ t ∨ D = Finset.univ

section Uniform

variable (S : WordSignatureScheme) (n t : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {Q R : Type} {ctl : WordPort Q R}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) Q R}
include hwIn hC

/-- Uniform strict PPT of the protocol, for every signature scheme and fixed `n ≥ 1` and `t`. -/
theorem maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT :
    (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfEUFCMARealNetPort n)) :=
  maliciousGMWCircuitFamilyComposeProtocol_isPPT n C hwIn hC (authGMWWordProtocolOfEUFCMA_isPPT S n
    t (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC))

/-- The broadcast simulator is steady, so it may be composed with further strict-PPT simulators. -/
theorem steadyAdversaryAdmissible_maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA :
    SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n)
      (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) :=
  .hybridSim (sfeFamilyPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (.hetMultiHybridSim (authGMWPartyPort n) (authGMWBCNetPort n) (authGMWBCSubPartyPort n)
      (authGMWOfEUFCMASubBackPort n) (authGMWOfBCBitOTSubBackPort n) (steady_authGMWSlotSims S n t
        (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC)))

/-- Uniform strict PPT of the simulator, for every signature scheme and fixed `n ≥ 1` and `t`. -/
theorem maliciousGMWCircuitFamilySimOfEUFCMA_isPPT :
    (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) :=
  (steadyAdversaryAdmissible_maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t C hwIn
    hC).isPPT_compSim (maliciousGMWCircuitFamilySimOfBCBitOT_isPPT n C hwIn hC)

private theorem absorb_outerHybrid {D : Finset (Fin n)} {Z}
    (hZ : Environment.IsPPT Z (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n))
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) Z) :
    (absorbHybrid D (maliciousGMWCircuitFamilyHybrid n wIn wOut C) Z).IsPPT (authGMWPartyPort n)
        (authGMWOfEUFCMARealNetPort n) ∧
      HasPolyRequestCost (authGMWPartyPort n) (authGMWOfEUFCMARealNetPort n)
        (absorbHybrid D (maliciousGMWCircuitFamilyHybrid n wIn wOut C) Z) := by
  let party := WordPort.computable_partyIndex (n := n) sfeFamilyInputPort
  let unitPort := WordPort.ofDecoder Decoder.unit Decoder.unit
  have hρ := maliciousGMWCircuitFamilyHybrid_isPPT n C hwIn hC
  let ⟨cap, hcap, hreach⟩ := ((hρ.hybridWrap (nq := authGMWOfEUFCMARealNetPort n)).routeCorrupt
    party).replyCapOn_of_cost D Z hcost
  refine ⟨hZ.absorbHybrid_of_reachable party hρ D cap hcap hreach, HasCost.link (M := fun κ =>
    routeCorrupt D (hybridWrap (maliciousGMWCircuitFamilyHybrid n wIn wOut C κ D))) (.routeCorrupt
    (.of_budget (budget := fun p w => (2 * gmwCircuitFamilyCap n wIn wOut C p.secParam + n) *
      (5 * gmwCircuitFamilyCap n wIn wOut C p.secParam + 4 * n + 10) + w.length) ?_ D
      fun κ q s => ?_) D) hcost⟩
  · have h := (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC).comp
      (encPPTParam_secParam_polyTime n (.fst (encPPTParam n) encBits))
    exact ComputableInPolyTime.polyBounded (by realize_ppt)
  · refine (isCostBounded_hybridWrap unitPort (authGMWPartyPort n) (authGMWOfEUFCMARealNetPort n) _
      (maliciousGMWCircuitFamilyHybrid_isCostBounded n wIn wOut C κ) q s).mono
        (Nat.add_le_add_left ?_ _)
    rcases q with _ | _
    · exact Nat.zero_le _
    · exact le_rfl

variable (ctl) {S t} (eufCma : S.EUFCMA)
include eufCma

/-- Uniform witness under EUF-CMA into the uncapped target, with a simulator fixed before the
corruption set, environment and sampler. -/
theorem maliciousGMWCircuitFamilyOfEUFCMA_witness_of_syncBarrier_of_eufCma
    (hA : (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyTarget n Q R)
      (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) where
  eligible := ⟨hA.2.isPPT_compSim (maliciousGMWCircuitFamilySimOfEUFCMA_isPPT S n t C hwIn hC),
    trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close D Z hZ := by
    let port := maliciousGMWCircuitFamilyOfEUFCMARealNetPort n
    let B := maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C
    have hZ₁ := hZ.1.absorbAdversary_of_reachable hA.1 D
      ((hA.1.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost D Z hZ.2.1)
    have hcost₁ := hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n) port ctl
      hA.2.requestCostBounded D Z hZ.2.1
    obtain ⟨hE, hEcost⟩ := absorb_outerHybrid n C hwIn hC (D := D) hZ₁ hcost₁
    have hbc := close_authGMW_of_eufCma n
      (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC) eufCma hZ.2.2 hE hEcost
    have hB : (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl).Eligible ctl (compSim B A) :=
      have h := hA.2.compSim
        (steadyAdversaryAdmissible_maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t C hwIn hC)
      ⟨⟨h.steady.choose⟩, h⟩
    have hot := (maliciousGMWCircuitFamilyOfBCBitOT_execCut_admissible_witness_of_syncBarrier
      n C hwIn hC ctl hB).close D Z ⟨hZ.1, hZ.2.1⟩
    refine (Computational.Close.of_eval_eq fun κ z => ?_).trans (hbc.trans
      ((Computational.Close.of_eval_eq fun κ z => ?_).trans (hot.trans
        (Computational.Close.of_eval_eq fun κ z => ?_))))
    · rw [exec_eq_exec_dummy]
      exact congrArg ProbComp.eval (exec_compose_dummy _ _ D _ κ z)
    · rw [exec_compSim]
      exact (eval_exec_compose_hybridSim _ _ _ D _ κ z).symm
    · rw [exec_simOfEUFCMA_eq]

/-- Uniform witness under EUF-CMA into `maliciousGMWCircuitFamilyExecCutTarget`, built via
`Computational.Profile.execCut`. -/
theorem maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma
    (hA : (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) :=
  maliciousGMWCircuitFamily_execCut_of_witness n (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
    (maliciousGMWCircuitFamilyOfEUFCMA_witness_of_syncBarrier_of_eufCma n C hwIn hC ctl eufCma hA)
    fun _ _ h => ⟨h, h.1⟩

/-- Uniform strict-PPT emulation of `fsfeCircuitFamily` under EUF-CMA. -/
theorem maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyTarget n Q R)
      (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol := fun _ hA =>
  ⟨_, maliciousGMWCircuitFamilyOfEUFCMA_witness_of_syncBarrier_of_eufCma n C hwIn hC ctl eufCma hA⟩

/-- Uniform strict-PPT emulation under EUF-CMA whose ideal target only admits tests keeping the
untruncated ideal execution within `Computational.ExecCap`. -/
theorem maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol := fun _ hA =>
  ⟨_, maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma n C hwIn hC ctl
    eufCma hA⟩

omit eufCma
variable {ctl} (S t) (hA : A.IsPPT (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) ctl)
  (hcost : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n) ctl A)
  (D : Finset (Fin n)) {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
include hA hcost

/-- Real execution cap for every signature scheme and corruption set, without `S.EUFCMA`,
`Z.IsPPT`, or steadiness. -/
theorem execCap_maliciousGMWCircuitFamilyProtocolOfEUFCMA_of_cost
    (hZcost : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfEUFCMARealNetPort n))
      ctl (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C) A D Z :=
  execCap_sfeFamily_of_cost n (maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT S n t C hwIn hC)
    hA hcost D hZcost

variable (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
  (hZcost : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
include hZ hZcost

/-- Strict-PPT output law of the untruncated real execution, without EUF-CMA or steadiness. -/
theorem isPPT_real_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C) A D Z κ z) :=
  isPPT_real_exec_sfeFamily_of_cost n
    (maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT S n t C hwIn hC) hA hcost D hZ hZcost

/-- Strict-PPT output law of the untruncated ideal execution, without EUF-CMA or steadiness. -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily n wIn wOut C).toProtocol
      (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A) D Z κ z) :=
  isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost n C
    (ComputableInPolyTime.unary_to_binary.comp hwIn) hC
    (maliciousGMWCircuitFamilySimOfEUFCMA_isPPT S n t C hwIn hC) hA hcost D hZ hZcost

end Uniform

/-! ### Checked witnesses -/

/-- Three parties, threshold one, and circuits of input width `κ`: the dummy adversary is eligible,
the execution-capped emulation holds, and only corruption sets of two parties are excluded. -/
private example (S : WordSignatureScheme) (eufCma : S.EUFCMA) (wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (3 * κ) (3 * wOut κ))
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    let ctl := maliciousGMWCircuitFamilyOfEUFCMARealNetPort 3
    let src := maliciousGMWCircuitFamilyOfEUFCMAThresholdSource 3 1 ctl
    src.Eligible ctl (dummyAdversary 3 _ _) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl src
        (maliciousGMWCircuitFamilyExecCutTarget 3 (fun κ => κ) wOut C ctl)
        (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 3 1 (fun κ => κ) wOut C)
        (fsfeCircuitFamily 3 (fun κ => κ) wOut C).toProtocol ∧
      ∀ (D : Finset (Fin 3)) Z, HasPolyRequestCost (sfeFamilyPartyPort 3) ctl Z →
        (src.tester (dummyAdversary 3 _ _) D Z ↔ D ≠ {0, 1} ∧ D ≠ {0, 2} ∧ D ≠ {1, 2}) :=
  ⟨maliciousGMWCircuitFamilySteadySource_eligible_dummy 3 (authGMWOfEUFCMARealNetPort 3),
    maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma 3 C .id' hC _
      eufCma, fun D Z hZ => (and_iff_right hZ).trans (by
      change D.card ≤ 1 ∨ D = Finset.univ ↔ _
      revert D
      decide)⟩

/-- One fully corrupted party: there is no honest key to forge and no pair needs OT, so simulation
is exact for every signature scheme, circuit family, adversary and environment. -/
private example (S : WordSignatureScheme) (t : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ) (1 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ 1) (Unit ⊕ AuthGMWOfEUFCMARealR 1) Q R)
    (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 1 t wIn wOut C)
      (fsfeCircuitFamily 1 wIn wOut C).toProtocol A
      (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S 1 t wIn wOut C) A)
      Finset.univ Z κ z = 0 := by
  refine nonpos_iff_eq_zero.mp ((advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add
    S t (.inr rfl) C A Z κ z).trans (le_of_eq ?_))
  rw [advantage, eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_eq_of_le_one le_rfl]
  simp [authGMWEufCmaErr, broadcastEufCmaErr]

/-- Echoing one unbounded reply separates call counts from request cost: this two-call environment
violates `HasPolyRequestCost`, so the source rejects it for every corruption set. Independently, two
corruptions out of three exceed the threshold `t = 1`. -/
private example (A) :
    let ctl := WordPort.ofDecoder Decoder.bits Decoder.bits
    let echo : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool)
        (List Bool) := fun _ _ => queryAdv [] >>= fun r => queryAdv (r ++ r) >>= fun _ => pure true
    let src := maliciousGMWCircuitFamilyOfEUFCMAThresholdSource 3 1 ctl
    (∀ κ z, ProbOracleComp.IsQueryBounded (echo κ z) 2) ∧ (∀ D, ¬ src.tester A D echo) ∧
      ∀ Z, ¬ src.tester A {0, 1} Z := by
  refine ⟨fun κ z => OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.le_succ 1, fun _ =>
    OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.le_refl 1, fun _ => .pure _ _⟩⟩,
    fun D ⟨⟨B, _, hB⟩, _⟩ => ?_, fun Z h => absurd h.2 (by
    change ¬(({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ)
    decide)⟩
  have h := OracleComp.IsCostBounded.liftBind_iff.mp (hB 0 [])
  have h := (OracleComp.IsCostBounded.liftBind_iff.mp (h.2 (List.replicate (B (0, [])) true))).1
  change (List.replicate (B (0, [])) true ++ List.replicate (B (0, [])) true).length + 1 ≤ _ at h
  rw [List.length_append, List.length_replicate] at h
  omega

end Cslib.Crypto.Protocols.UC

end
