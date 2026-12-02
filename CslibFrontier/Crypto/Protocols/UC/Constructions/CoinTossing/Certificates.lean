/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling

/-!
# Strict-PPT Simulator and Exact Computational UC Emulation for Coin Tossing

Upgrades the commitment-hybrid Blum coin-tossing protocol ([Blum1983])
`coinTossProtocol := compose coinTossHybrid fcom.toProtocol` from the call-bounded model to full
uniform strict-PPT `Computational.EmulatesOn` against `fcoin` with zero hardness assumption and
completely unrestricted adversary and tester profiles (`adversary := fun _ => True`,
`tester := fun _ _ _ => True`).

The protocol and simulator's built-in message types and `CoinTossSimState` are finite (the external
control port `ctl : WordPort Q R` need not be finite), so `coinTossSim` has constant-bounded
exported real-network replies (`1` to `6` bits; imported ideal-port replies reach `10` bits) and
constant-bounded encoded state (`≤ 25` bits). The strict-PPT certificate `coinTossSimCertificate`
composes with every strict-PPT adversary via
`PPTCertificate.isPPT_comp_of_replyBounded_boundedState`. Pointwise output-law equality for every
adversary (`eval_exec_coinToss_compSim_eq`) reuses `eval_exec_coinToss_eq`, `exec_eq_exec_dummy`,
and `exec_compSim` with no repeated probability proof; `coinToss_witness` and `coinToss_emulatesOn`
derive the weaker `Computational.Close` component (sampled indistinguishability for strict-PPT
auxiliary-input samplers) via `Computational.Close.of_eval_eq`.

Scoped to this library's static-corruption, two-party, single-session, pull-based word model with
uniform strict-PPT certificates covering the simulator, composed adversary, and admitted testers
(not strict-PPT certificates for the honest protocol or a commitment realization; ideal `fcom` and
selective delivery/abort are model assumptions, with zero computational hardness assumption; #8377,
#5293). No equivalence with polynomial-time ITM UC ([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.coinTossSimCertificate`: uniform strict-PPT `PPTCertificate` for
  `coinTossSim` across `coinTossIdealNetPort` and `coinTossRealNetPort`.
* `Cslib.Crypto.Protocols.UC.coinTossSource`: unrestricted real-world `Computational.Profile` at
  `coinTossRealNetPort`.
* `Cslib.Crypto.Protocols.UC.coinTossTarget`: unrestricted ideal-world `Computational.Profile` at
  `coinTossIdealNetPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.coinTossSim_isReplyBounded`: global constant-bounded exported
  real-network reply bound (witnessed at `6` bits) for `coinTossSim`.
* `Cslib.Crypto.Protocols.UC.coinTossSim_boundedState`: global constant-bounded encoded-state bound
  (`≤ 25` bits) for `coinTossSimCertificate.codec`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_coinTossSim`: composing `coinTossSim` with any
  strict-PPT adversary yields a strict-PPT ideal adversary with no extra admission restriction.
* `Cslib.Crypto.Protocols.UC.eval_exec_coinToss_compSim_eq`: exact pointwise `PMF` equality between
  real and black-box simulated executions for arbitrary `A`, `C`, `Z`, `κ`, and `z`.
* `Cslib.Crypto.Protocols.UC.coinToss_witness`: `Computational.Witness` for `compSim coinTossSim`
  (deriving `Computational.Close` from `eval_exec_coinToss_compSim_eq`).
* `Cslib.Crypto.Protocols.UC.coinToss_emulatesOn`: headline uniform strict-PPT
  `Computational.EmulatesOn` theorem for arbitrary control port `ctl : WordPort Q R`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

private abbrev IdealNetQ := RoutedNetQ 2 CoinTossInput CoinTossBackdoor
private abbrev IdealNetR := RoutedNetR CoinTossOutput (Option CoinTossStatus)
private abbrev RealNetQ := RoutedNetQ 2 CoinTossInput CoinTossFullNetQ
private abbrev RealNetR := RoutedNetR CoinTossOutput CoinTossFullNetR

private abbrev ComStateRep := Option (Bool × Bool × Bool × Bool)
private abbrev SimStateRep := Bool × Bool × Bool × Option Bool × ComStateRep

private port_equiv simStateEquiv : CoinTossSimState ≃ SimStateRep where
  | ⟨.idle, simBit, commDone, aborted0, aborted1⟩ <=>
      (commDone, aborted0, aborted1, simBit, none)
  | ⟨.active b ⟨op, rd, od⟩, simBit, commDone, aborted0, aborted1⟩ <=>
      (commDone, aborted0, aborted1, simBit, some (b, op, rd, od))

private def simStateDecoder :=
  (Decoder.bool.pair (Decoder.bool.pair (Decoder.bool.pair
    ((Decoder.option .bool).pair (.option (Decoder.bool.pair
      (Decoder.bool.pair (Decoder.bool.pair .bool)))))))).mapEquiv simStateEquiv

private abbrev simStateEnc : CoinTossSimState ↪ List Bool := dec_enc% simStateDecoder

private def simStateCodec : StateCodec coinTossSim :=
  fun _ _ => WordCodec.ofDecoder simStateDecoder

private theorem length_simStateEnc_le (s : CoinTossSimState) : (simStateEnc s).length ≤ 25 := by
  rcases s with ⟨_ | ⟨_, ⟨_, _, _⟩⟩, _ | _, _, _, _⟩ <;>
    simp only [simStateEnc, simStateEquiv, Equiv.coe_toEmbedding, Function.Embedding.trans_apply,
      Equiv.coe_fn_mk, length_encProd, encOption_none, encOption_some, encBool_apply,
      List.length_cons, List.length_nil] <;>
    omega

private theorem length_realNetReply_le (r : RealNetR) :
    (coinTossRealNetPort.reply r).length ≤ 6 := by
  rcases r with (_ | (_ | _) | _) | ((_ | (_ | _)) | _) | (_ | _ | (_ | _)) | (_ | _ | (_ | _)) <;>
    decide

private theorem finite_simState : Finite CoinTossSimState :=
  Finite.of_equiv _ simStateEquiv.symm

private abbrev FairCoinOnly : ℕ ⊕ IdealNetQ → Prop := Sum.elim (· = 1) (fun _ => True)

private theorem isOraclePPTOn_lowerWith_of_fairCoins {α : Type} {out : α ↪ List Bool}
    (p : ProbOracleComp FcoinRoutedSpec α) (hp : OracleComp.QueriesSatisfy FairCoinOnly p) :
    IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit p) := by
  have : Finite CoinTossOutput := finite_coinTossOutput
  have : Finite CoinTossStatus := finite_coinTossStatus
  have hbindFin : ∀ {β : Type} [Finite β] {mid : β ↪ List Bool}
      {first : ℕ → WordOracleComp Unit β} {cont : β → ProbOracleComp FcoinRoutedSpec α},
      IsOraclePPTOn (Operation := Unit) encUnary mid first →
      (∀ b, IsOraclePPTOn (Operation := Unit) encUnary out
        (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit
          (cont b))) →
      IsOraclePPTOn (Operation := Unit) encUnary out (fun limit => first limit >>= fun b =>
        ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit (cont b)) :=
    fun h1 h2 => h1.bind_with (IsOraclePPTOn.finite_cases (tag := Prod.snd)
      (ComputableInPolyTime.snd encUnary _)
      (fun b => (h2 b).preprocess (ComputableInPolyTime.fst encUnary _)))
  have hunif : IsOraclePPTOn (Operation := Unit) encUnary (encFinite (Fin 2))
      (fun _ => ProbOracleComp.sample (ProbComp.unifFin 1)) := by
    have hClosed : IsPPTOn encUnary (encFinite (Fin 2)) (fun _ => ProbComp.unifFin 1) :=
      ((isPPTOn_uniform_bool encUnary).map (ComputableInPolyTime.of_finite
        (fun b : Bool => if b then (1 : Fin 2) else 0))).congr fun _ => by
        ext i; fin_cases i <;>
          simp [ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype]
    exact hClosed.isOraclePPTOn
  induction p with
  | pure a =>
    exact ((ComputableInPolyTime.const (encIn := encUnary) (encOut := out) a).isPPTOn.isOraclePPTOn
      (Operation := Unit)).congr fun _ _ _ _ => rfl
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    cases q with
    | inl n =>
      obtain rfl : n = 1 := hq
      exact (hbindFin hunif fun i => ih i (hcont i)).congr fun _ _ _ _ => rfl
    | inr req =>
      have hqPPT := coinTossIdealNetPort.isOraclePPTOn_netCall
        (ComputableInPolyTime.const (encIn := encUnary) req) ComputableInPolyTime.id'
      exact (hbindFin hqPPT fun r => ih r (hcont r)).congr fun _ _ o s =>
        congrArg (fun prog => ProbOracleComp.runWith o prog s) rfl

private theorem fairCoins_ite {α : Type} {c : Prop} [Decidable c]
    {a b : ProbOracleComp FcoinRoutedSpec α}
    (ha : OracleComp.QueriesSatisfy FairCoinOnly a)
    (hb : OracleComp.QueriesSatisfy FairCoinOnly b) :
    OracleComp.QueriesSatisfy FairCoinOnly (if c then a else b) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

private theorem fairCoins_pollFcoin : OracleComp.QueriesSatisfy FairCoinOnly pollFcoin :=
  (OracleComp.QueriesSatisfy.query trivial).bind fun r => by cases r <;> exact .pure _

private theorem fairCoins_simFinishOpen (b : Bool) (ph : CommitmentPhase) (s : CoinTossSimState) :
    OracleComp.QueriesSatisfy FairCoinOnly (simFinishOpen b ph s) :=
  (OracleComp.QueriesSatisfy.query trivial).bind fun _ => fairCoins_pollFcoin.bind fun _ => .pure _

local macro "fair_coins" : tactic => `(tactic|
  repeat first
    | exact OracleComp.QueriesSatisfy.pure _
    | exact OracleComp.QueriesSatisfy.query (p := FairCoinOnly) trivial
    | exact OracleComp.QueriesSatisfy.query (p := FairCoinOnly) (q := Sum.inl 1) rfl
    | exact fairCoins_pollFcoin
    | exact fairCoins_simFinishOpen _ _ _
    | refine OracleComp.QueriesSatisfy.bind ?_ (fun _ => ?_)
    | refine fairCoins_ite ?_ ?_)

private theorem fairCoins_simEnsureReceiverBit (C : Finset (Fin 2)) (s : CoinTossSimState) :
    OracleComp.QueriesSatisfy FairCoinOnly (simEnsureReceiverBit C s) := by
  dsimp only [simEnsureReceiverBit]
  rcases s.simBit with _ | _ <;> [skip; exact .pure _]
  refine fairCoins_ite (.pure _) ?_
  rcases s.fcom with _ | ⟨_, _⟩ <;> [exact .pure _; skip]
  refine fairCoins_ite (.pure _) (fairCoins_pollFcoin.bind fun st => ?_)
  rcases st with _ | info <;> [exact .pure _; skip]
  refine fairCoins_ite (fairCoins_ite ?_ (by fair_coins)) (.pure _)
  cases info.coin <;> exact .pure _

private theorem fairCoins_simStep (C : Finset (Fin 2)) (q : RealNetQ) (s : CoinTossSimState) :
    OracleComp.QueriesSatisfy FairCoinOnly (((coinTossSim 0 C).handle q).run s) := by
  have hrec := fairCoins_simEnsureReceiverBit C s
  rcases q with _ | (_ | b | _ | _) | ⟨_, x⟩ | (_ | _ | _) <;>
    dsimp only [coinTossSim, StateT.run]
  · exact .pure _
  · exact fairCoins_ite (.pure _) (hrec.bind fun _ => .pure _)
  · refine fairCoins_ite (.pure _) (fairCoins_ite
      (fairCoins_pollFcoin.bind fun st => ?_) (hrec.bind fun ⟨mb, s₁⟩ => ?_))
    · cases (syncHonestCommitter st s).fcom <;> fair_coins
    · rcases mb with _ | _ <;> rcases s₁.fcom with _ | ⟨_, _⟩ <;> fair_coins
  · fair_coins
  · fair_coins
  · refine fairCoins_ite (.pure _) (fairCoins_ite ?_ (by cases x <;> exact .pure _))
    cases x <;> cases s.fcom <;> fair_coins
  · fair_coins
  · fair_coins
  · cases s.fcom.applyDeliverOpen <;> fair_coins

/-- Uniform strict-PPT `PPTCertificate` for the straight-line commitment-hybrid coin-tossing
simulator `coinTossSim` over `coinTossIdealNetPort` and `coinTossRealNetPort` in the
static-corruption, two-party, pull-based word model (#8377, #5293; not ITM UC [Canetti2020]).
Uses a constant-bounded finite-state codec (`≤ 25` bits) and finite branch dispatch over
`(C, q, s)`. -/
def coinTossSimCertificate :
    PPTCertificate coinTossSim
      (WordInterface.net coinTossIdealNetPort) (WordInterface.net coinTossRealNetPort) where
  codec := simStateCodec
  init :=
    (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (simStateEnc {})).isPPTOn
  normalize := WordCodec.computable_normalize_ofDecoder simStateDecoder
  handle := by
    have : Finite CoinTossInput := finite_coinTossInput
    have : Finite CoinTossNetQ := finite_coinTossNetQ
    have : Finite CommitmentInput := finite_commitmentInput
    have : Finite CommitmentBackdoor := finite_commitmentBackdoor
    have : Finite CoinTossSimState := finite_simState
    let CallT := PPTParam 2 × (Unit × List Bool) × List Bool
    let encCall := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    let tag : CallT → Finset (Fin 2) × RealNetQ × CoinTossSimState := fun x =>
      (x.1.corrupted, coinTossRealNetPort.queryDecoder.decode x.2.1.2,
        simStateDecoder.decode x.2.2)
    have htag : ComputableInPolyTime tag encCall
        (encProd (encFinite (Finset (Fin 2))) (encProd coinTossRealNetPort.query simStateEnc)) := by
      unfold CallT encCall encHandlerCall tag; fun_prop
    have hlimit : ComputableInPolyTime (fun x : CallT => x.1.replyBound) encCall encUnary := by
      unfold CallT encCall encHandlerCall; fun_prop
    have hpost : ComputableInPolyTime
        (fun r : RealNetR × CoinTossSimState => (coinTossRealNetPort.reply r.1, simStateEnc r.2))
        (encProd coinTossRealNetPort.reply simStateEnc) (encProd encBits encBits) :=
      (ComputableInPolyTime.fst coinTossRealNetPort.reply simStateEnc).encoding_comp.prod
        (ComputableInPolyTime.snd coinTossRealNetPort.reply simStateEnc).encoding_comp
    exact (IsOraclePPTOn.finite_cases (tag := tag)
      (branch := fun ⟨C, q, s⟩ (x : CallT) =>
        (fun r : RealNetR × CoinTossSimState =>
          (coinTossRealNetPort.reply r.1, simStateEnc r.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) x.1.replyBound
            (((coinTossSim 0 C).handle q).run s))
      htag (fun ⟨C, q, s⟩ =>
        ((isOraclePPTOn_lowerWith_of_fairCoins _ (fairCoins_simStep C q s)).map
          hpost).preprocess hlimit)).congr fun _ _ _ _ => rfl
  growth _ _ := 25
  growth_poly := PolyBounded.const 25
  preserve p req s r hr := by
    obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact (length_simStateEnc_le v.2).trans (Nat.le_add_left _ _)

/-- Every encoded reply exported by `coinTossSim` on `coinTossRealNetPort` has length at most `6`
bits, yielding a global constant `Machine.IsReplyBounded` witness in the static-corruption,
two-party, pull-based word model (#8377, #5293; not ITM UC [Canetti2020]). -/
theorem coinTossSim_isReplyBounded :
    Machine.IsReplyBounded coinTossSim
      (WordInterface.net coinTossIdealNetPort) (WordInterface.net coinTossRealNetPort) :=
  ⟨fun _ => 6, PolyBounded.const 6, fun _ _ _ x _ => length_realNetReply_le x.1⟩

/-- Every encoded internal state under `coinTossSimCertificate.codec` fits in at most `25` bits,
independent of `κ`, `C`, and prior activations (#8377, #5293; static-corruption, two-party,
pull-based word model, not ITM UC [Canetti2020]). -/
theorem coinTossSim_boundedState (κ : ℕ) (C : Finset (Fin 2)) (s : CoinTossSimState) :
    ((coinTossSimCertificate.codec κ C).enc s).length ≤ 25 :=
  length_simStateEnc_le s

/-- Composing `coinTossSim` with any uniform strict-PPT real adversary `A` yields a uniform
strict-PPT ideal adversary `compSim coinTossSim A` with zero extra admissibility restriction, via
`PPTCertificate.isPPT_comp_of_replyBounded_boundedState` (#8377, #5293; static-corruption,
two-party, pull-based word model, not ITM UC [Canetti2020]). -/
theorem isPPT_compSim_coinTossSim {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R}
    (hA : A.IsPPT coinTossRealNetPort ctl) :
    (compSim coinTossSim A).IsPPT coinTossIdealNetPort ctl := by
  obtain ⟨certA⟩ := hA
  exact certA.isPPT_comp_of_replyBounded_boundedState coinTossSimCertificate
    coinTossSim_isReplyBounded (fun _ => 25) (PolyBounded.const 25)
    (fun p _ _ y _ => (coinTossSim_boundedState p.secParam p.corrupted y.2).trans (le_max_left _ _))

/-- Unrestricted real-world `Computational.Profile` for `coinTossProtocol` at
`coinTossRealNetPort`: every uniform strict-PPT adversary and tester is admitted (#8377, #5293;
static-corruption, two-party, pull-based word model, not ITM UC [Canetti2020]). -/
@[expose] def coinTossSource (Q R : Type) :
    Computational.Profile 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R where
  network := coinTossRealNetPort
  adversary _ := True
  tester _ _ _ := True

/-- Unrestricted ideal-world `Computational.Profile` for `fcoin` at `coinTossIdealNetPort`: every
uniform strict-PPT simulator and tester is admitted (#8377, #5293; static-corruption, two-party,
pull-based word model, not ITM UC [Canetti2020]). -/
@[expose] def coinTossTarget (Q R : Type) :
    Computational.Profile 2 CoinTossInput CoinTossOutput
      CoinTossBackdoor (Option CoinTossStatus) Q R where
  network := coinTossIdealNetPort
  adversary _ := True
  tester _ _ _ := True

/-- Exact pointwise output-law equality between `coinTossProtocol` with any adversary `A` and
`fcoin.toProtocol` with `compSim coinTossSim A`, for every static corruption set `C ⊆ Fin 2`,
environment `Z`, security parameter `κ`, and auxiliary input word `z` (#8377, #5293; pull-based
word model, not ITM UC [Canetti2020]). Strictly stronger than `Computational.Close`, which follows
via `Computational.Close.of_eval_eq`; proved directly from `eval_exec_coinToss_eq`,
`exec_eq_exec_dummy`, and `exec_compSim` with no repeated probability proof. -/
theorem eval_exec_coinToss_compSim_eq {Q R : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec coinTossProtocol A C Z κ z).eval =
      (exec fcoin.toProtocol (compSim coinTossSim A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy coinTossProtocol A, exec_compSim]
  exact eval_exec_coinToss_eq C (absorbAdversary C A Z) κ z

/-- Explicit uniform strict-PPT `Computational.Witness` certifying `compSim coinTossSim A` for any
eligible adversary `A` over arbitrary control port `ctl : WordPort Q R`, with zero hardness
assumption and unrestricted admission profiles (#8377, #5293; static-corruption, two-party,
pull-based word model, not ITM UC [Canetti2020]). Its `Computational.Close` field is discharged via
`Computational.Close.of_eval_eq` from the stronger pointwise equality
`eval_exec_coinToss_compSim_eq`. -/
theorem coinToss_witness {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R}
    (hA : (coinTossSource Q R).Eligible ctl A) :
    Computational.Witness coinTossPartyPort ctl (coinTossSource Q R) (coinTossTarget Q R)
      coinTossProtocol fcoin.toProtocol A (compSim coinTossSim A) :=
  ⟨⟨isPPT_compSim_coinTossSim ctl hA.1, trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C Z _ => Computational.Close.of_eval_eq (eval_exec_coinToss_compSim_eq A C Z)⟩

/-- Uniform strict-PPT computational UC emulation (`Computational.EmulatesOn`, proved via exact
pointwise equality `eval_exec_coinToss_compSim_eq`) of `fcoin.toProtocol` by the commitment-hybrid
Blum coin-tossing protocol `coinTossProtocol` over an arbitrary control port `ctl : WordPort Q R`
(including `coinTossRealNetPort`), with zero computational hardness assumption and unrestricted
profiles `coinTossSource` / `coinTossTarget` (#8377, #5293). Holds in this library's
static-corruption, two-party, single-session, pull-based word model (certifying the simulator,
composed adversary, and testers; ideal `fcom` and selective delivery/abort are model assumptions);
no equivalence with polynomial-time ITM UC ([Canetti2020]) is claimed. -/
theorem coinToss_emulatesOn {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn coinTossPartyPort ctl (coinTossSource Q R) (coinTossTarget Q R)
      coinTossProtocol fcoin.toProtocol :=
  fun A hA => ⟨compSim coinTossSim A, coinToss_witness ctl hA⟩

end Cslib.Crypto.Protocols.UC

end
