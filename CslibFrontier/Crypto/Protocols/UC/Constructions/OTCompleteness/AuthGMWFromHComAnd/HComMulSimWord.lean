/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Cost
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Word-State Simulator for `hComMul`

Assembles exact UC execution equivalence and uniform strict-PPT certificates for the word-state
straight-line simulator `hComMulSimWord cap` (defined in `HComMulSimWord.Core`, #1212), the
association-list counterpart of `hComMulSim cap` (`HComMulSim.lean`) over
`fHComAnd` and multi-session `fotFixedLen`.

The binary word ports live in `HComMulSimWord.Ports` under
`Cslib.Crypto.Protocols.UC.HComMulSimWord` (reusing `hcomMulPartyPort` and `hcomMulBackPort` from
`HComMulPorts`). Single-step simulation equivalence is proved in `HComMulSimWord.Equiv`, steady
(reply-bound-independent) state-growth bounds in `HComMulSimWord.Bounds`, outgoing request-cost
bounds in `HComMulSimWord.Cost`, pure-helper polynomial-time certificates in
`HComMulSimWord.PurePolyTime`, and the lowered single-activation oracle-PPT certificate in
`HComMulSimWord.PolyTime`.

Because `hComMulSimWord cap` filters `queryMul` requests through `MulSpec.inBounds`, stores
multi-session OT fields in split width-normalized prepend-only lists, and places `hcom` last and
unframed, its additive encoded-state growth bound does not depend on `PPTParam.replyBound`. This
supports both outer composition with any `SteadyAdversaryAdmissible` adversary and inner
composition with `fHComMulWord cap` via `fHComMulWord_exists_linear_cert` and
`PPTCertificate.isPPT_comp_of_steady`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_hComMulSimWord_eq`: exact UC execution equivalence between
  `hComMulSimWord cap` and `hComMulSim cap` against `(fHComMul cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.eval_exec_fHComMulWord_hComMulSimWord_eq`: exact UC execution
  equivalence between `hComMulSimWord cap` against `(fHComMulWord cap).toProtocol` and
  `hComMulSim cap` against `(fHComMul cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.hComMulSimWord_isPPT`: uniform strict-PPT certificate for
  `hComMulSimWord cap` over `HComMulSimWord.hcomMulIdealNetPort` and
  `HComMulSimWord.hcomMulRealNetPort`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_hComMulSimWord`: uniform strict-PPT closure of
  `compSim (hComMulSimWord cap) A` for every `SteadyAdversaryAdmissible` adversary `A`.
* `Cslib.Crypto.Protocols.UC.isPPT_execMachine_fHComMulWord_hComMulSimWord`: uniform strict-PPT
  certificate for the composed ideal-world execution machine
  `execMachine (fHComMulWord cap).toProtocol (hComMulSimWord cap)`.

## Scope and guarantees

Execution equivalence holds for every capacity `cap : ℕ → ℕ`, static corruption set
`C : Finset (Fin 2)`, unbounded environment `Z`, security parameter `κ`, and auxiliary input `z`.
The strict-PPT theorems require `ComputableInPolyTime cap encUnary encNat` (unary `κ` to binary
`encNat`). All statements live in this library's two-party, static-corruption, pull-based word-port
UC model (`WordInterface.lean` and `PPT.lean`); no equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM HComMulSimWord HComMulSimWord.Internal

/-! ### Exact UC execution equivalence -/

/-- Exact UC execution equivalence between `hComMulSimWord cap` and `hComMulSim cap` against
`(fHComMul cap).toProtocol`, for every static corruption set `C`, environment `Z`, security
parameter `κ`, and auxiliary input `z`. -/
theorem eval_exec_hComMulSimWord_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z κ z).eval =
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval := by
  let repM : (execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).State →
      (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).State :=
    Prod.map (HComMulSimWordState.toSimState (cap κ) κ) id
  let init₁ : (execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).State :=
    (HComMulSimWordState.init (cap κ) κ, HComMulState.init (cap κ) C)
  let init₂ : (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).State :=
    (HComMulSimState.init (cap κ) κ, HComMulState.init (cap κ) C)
  have hinit₁ : (execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).init.eval =
      PMF.pure init₁ := by
    simp only [init₁, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      hComMulSimWord, fHComMul, IdealFunctionality.toProtocol, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  have hinit₂ : (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).init.eval =
      PMF.pure init₂ := by
    simp only [init₂, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      hComMulSim, fHComMul, IdealFunctionality.toProtocol, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    hinit₁, hinit₂, PMF.pure_bind, PMF.pure_bind, Machine.closeEval_runFrom,
    Machine.closeEval_runFrom]
  refine (ProbOracleComp.runWith_map_fst_of_invariant
    (fun q st => Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).handle q).run st))
    (fun q st => Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run st))
    repM (fun st => IdealWF (cap κ) st.2)
    (fun q st h => (execMachine_hComMulSimWord_step cap κ C q st h).1)
    (fun q st h => (execMachine_hComMulSimWord_step cap κ C q st h).2)
    (Z κ z) init₁ (idealWF_init (cap κ) C)).trans ?_
  rw [show repM init₁ = init₂ from Prod.ext (toSimState_init (cap κ) κ) rfl]

/-- Exact UC execution equivalence between the fully word-state ideal network
`(fHComMulWord cap).toProtocol` with `hComMulSimWord cap` and the abstract ideal network
`(fHComMul cap).toProtocol` with `hComMulSim cap`. -/
theorem eval_exec_fHComMulWord_hComMulSimWord_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fHComMulWord cap).toProtocol (hComMulSimWord cap) C Z κ z).eval =
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval :=
  (eval_exec_fHComMulWord_eq cap (hComMulSimWord cap) C Z κ z).trans
    (eval_exec_hComMulSimWord_eq cap C Z κ z)

/-! ### Steady `PPTCertificate` and composition theorems -/

private noncomputable abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2

private theorem computable_mulExtCap {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (fun κ => cap κ + cap κ * mulSlotStride κ) encUnary encNat := by
  have hκb : ComputableInPolyTime (fun κ : ℕ => κ) encUnary encNat := .unary_to_binary
  realize_ppt [mulSlotStride, mulOTLen, mulCheckReps]

private theorem exists_slotBitsBound {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ cE dE : ℕ, ∀ κ : ℕ, slotBits (cap κ) κ ≤ cE * (κ + 1) ^ dE := by
  obtain ⟨gE, hgE_poly, hgE⟩ := (computable_mulExtCap hcap).polyBounded_length
  obtain ⟨cE, dE, hcE⟩ := polynomiallyBounded_iff_le.mp hgE_poly
  refine ⟨cE, dE, fun κ => ?_⟩
  simpa only [slotBits, encUnary_apply, List.length_replicate] using
    (hgE κ).trans (hcE (encUnary κ).length)

private theorem exists_idealReplyBound :
    ∃ cR dR : ℕ, ∀ (lim : ℕ) (u : List Bool), u.length ≤ lim →
      (hcomMulIdealNetPort.reply (hcomMulIdealNetPort.replyDecoder.decode u)).length ≤
        cR * (lim + 1) ^ dR := by
  obtain ⟨gR, hgR_poly, hgR⟩ :=
    hcomMulIdealNetPort.replyDecoder.computableInPolyTime.polyBounded_length
  obtain ⟨cR, dR, hcR⟩ := polynomiallyBounded_iff_le.mp hgR_poly
  exact ⟨cR, dR, fun lim u hu => (hgR u).trans ((hcR u.length).trans
    (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR)))⟩

private noncomputable def hComMulSimWordCertificate {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (hComMulSimWord cap)
      (WordInterface.net hcomMulIdealNetPort) (WordInterface.net hcomMulRealNetPort) :=
  have hExt := computable_mulExtCap hcap
  have hinit : ComputableInPolyTime
      (fun p : PPTParam 2 => HComMulSimWordState.init (cap p.secParam) p.secParam)
      encP encHComMulSimWordState := by
    have hSec : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) encP encUnary := by
      realize_ppt [encP]
    have hExtP : ComputableInPolyTime
        (fun p : PPTParam 2 => cap p.secParam + cap p.secParam * mulSlotStride p.secParam)
        encP encNat := hExt.comp hSec
    unfold encP
    realize_ppt [HComMulSimWordState.init, HComAndWordState.init, HCom2WordState.init,
      HComWordState.init]
  let g (p : PPTParam 2) (w : List Bool) : ℕ :=
    64 * (hcomMulRealNetPort.query (hcomMulRealNetPort.queryDecoder.decode w)).length +
      netGrowth (cap p.secParam) p.secParam
  have hg_poly : PolyBounded (fun pair : PPTParam 2 × List Bool =>
      (encProd encP encBits pair).length) (fun pair => g pair.1 pair.2) := by
    have hq := hcomMulRealNetPort.queryDecoder.computableInPolyTime
    have hE := (hExt.comp (by realize_ppt [encP] : ComputableInPolyTime
      (fun pair : PPTParam 2 × List Bool => pair.1.secParam)
      (encProd encP encBits) encUnary)).polyBounded_length
    dsimp only [g, netGrowth, slotBits, mulCheckReps]
    growth_poly [encP, hq, hE]
  { codec _ _ := WordCodec.ofDecoder hcomMulSimWordStateDecoder
    init := hinit.encoding_comp.isPPTOn.congr fun _ => by
      dsimp only [hComMulSimWord]
      simp only [map_pure]
      rfl
    handle := isOraclePPTOn_hComMulSimWord_wordHandle hcap
    normalize := WordCodec.computable_normalize_ofDecoder hcomMulSimWordStateDecoder
    growth := g
    growth_poly := hg_poly
    preserve p req s _ hr := by
      simp only [wordHandle] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      change HComMulSimWordState at s
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net hcomMulIdealNetPort) p.replyBound
        (simHandleWord cap p.secParam p.corrupted
          (hcomMulRealNetPort.queryDecoder.decode req.2)
          (hcomMulSimWordStateDecoder.decode (encHComMulSimWordState s)))) at hy
      rw [hcomMulSimWordStateDecoder.decode_enc] at hy
      have hR := Classical.choose_spec (Classical.choose_spec exists_idealReplyBound) p.replyBound
      have hg := (growth_simHandleWord cap p
        (hcomMulRealNetPort.queryDecoder.decode req.2) s hR hy).2
      dsimp only [g, slen] at hg ⊢
      omega }

/-- Uniform strict-PPT certificate for `hComMulSimWord cap` over `hcomMulIdealNetPort` and
`hcomMulRealNetPort`, for any capacity function `cap` computable in polynomial time from unary `κ`
to binary `encNat`. -/
theorem hComMulSimWord_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hComMulSimWord cap).IsPPT hcomMulIdealNetPort hcomMulRealNetPort :=
  ⟨hComMulSimWordCertificate hcap⟩

/-- Composing `hComMulSimWord cap` with any `SteadyAdversaryAdmissible` real-world adversary `A`
yields a uniform strict-PPT ideal-world adversary `compSim (hComMulSimWord cap) A` over
`hcomMulIdealNetPort` and `control` via `PPTCertificate.isPPT_comp_of_steady`. -/
theorem isPPT_compSim_hComMulSimWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : SteadyAdversaryAdmissible hcomMulRealNetPort control A) :
    (compSim (hComMulSimWord cap) A).IsPPT hcomMulIdealNetPort control := by
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  obtain ⟨cR, dR, hR⟩ := exists_idealReplyBound
  obtain ⟨cE, dE, hE⟩ := exists_slotBitsBound hcap
  let K (p : PPTParam 2) : ℕ :=
    8192 * (p.secParam + 1) * (p.secParam + 1) * (cE * (p.secParam + 1) ^ dE + 1) +
      cR * (p.replyBound + 1) ^ dR + 64
  have hK : ComputableInPolyTime K (encPPTParam 2) encUnary := by
    unfold K
    realize_ppt
  refine a.isPPT_comp_of_steady (hComMulSimWordCertificate hcap) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) K hK fun p q s y hy => ?_
  obtain ⟨hr, hg⟩ := growth_simHandleWord cap p q s (hR p.replyBound) hy
  have hG : netGrowth (cap p.secParam) p.secParam ≤
      8192 * (p.secParam + 1) * (p.secParam + 1) * (cE * (p.secParam + 1) ^ dE + 1) := by
    dsimp only [netGrowth, mulCheckReps]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hE p.secParam) 1)
  have hmul : 64 * (hcomMulRealNetPort.query q).length ≤
      K p * (hcomMulRealNetPort.query q).length :=
    Nat.mul_le_mul_right _ (Nat.le_add_left 64 _)
  change (hcomMulRealNetPort.reply y.1).length ≤
      slen s + K p * ((hcomMulRealNetPort.query q).length + 1) ∧
    slen y.2 ≤ slen s + K p * ((hcomMulRealNetPort.query q).length + 1)
  rw [Nat.mul_add, Nat.mul_one]
  dsimp only [K] at hmul ⊢
  omega

private theorem isCostBounded_liftRightProgram {α : Type}
    {prog : ProbOracleComp HComMulIdealNetSpec α} {B : ℕ}
    (hp : prog.IsCostBounded (WordInterface.net hcomMulIdealNetPort).requestCost B) :
    (Machine.liftRightProgram (netSpec (Fin 2 × HComMulInput) (Option HComMulOutput))
      prog).IsCostBounded
      (WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).requestCost B := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) hp
  cases q <;> exact OracleComp.IsCostBounded.query _

/-- The composed word-state ideal execution machine
`execMachine (fHComMulWord cap).toProtocol (hComMulSimWord cap)` is a uniform strict-PPT machine
family over `WordInterface.empty` and `WordInterface.exec hcomMulPartyPort hcomMulRealNetPort`. -/
theorem isPPT_execMachine_fHComMulWord_hComMulSimWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    Machine.IsPPTFamily
      (fun κ C => execMachine (fHComMulWord cap).toProtocol (hComMulSimWord cap) κ C)
      WordInterface.empty (WordInterface.exec hcomMulPartyPort hcomMulRealNetPort) := by
  obtain ⟨d, hd⟩ := fHComMulWord_exists_linear_cert hcap
  obtain ⟨cE, dE, hE⟩ := exists_slotBitsBound hcap
  let a := (hComMulSimWordCertificate hcap).liftAdversary hcomMulPartyPort
  let budget (p : PPTParam 2) (w : List Bool) : ℕ :=
    (hcomMulPartyPort.query (hcomMulPartyPort.queryDecoder.decode w)).length +
      (hcomMulRealNetPort.query (hcomMulRealNetPort.queryDecoder.decode w)).length +
      64 * (cE * (p.secParam + 1) ^ dE + 1) + 1
  have hbudget : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have hP := ComputableInPolyTime.length_bits_comp
      (hcomMulPartyPort.queryDecoder.computableInPolyTime.encoding_comp.comp
        (ComputableInPolyTime.snd (encPPTParam 2) encBits))
    have hR := ComputableInPolyTime.length_bits_comp
      (hcomMulRealNetPort.queryDecoder.computableInPolyTime.encoding_comp.comp
        (ComputableInPolyTime.snd (encPPTParam 2) encBits))
    unfold budget
    realize_ppt
  refine a.isPPT_comp_of_steady d (fun _ _ _ => le_rfl) budget hbudget ?_
    (fun _ => 256) (.const 256) fun p q s y hy => ?_
  · rintro p ⟨ch | ch, w⟩ s
    · let pq := hcomMulPartyPort.queryDecoder.decode w
      refine ((OracleComp.IsCostBounded.query
        (spec := probOracleSpec
          (protocolSpec 2 HComMulInput HComMulOutput
            (RoutedNetQ 2 HComMulInput HComMulBackdoor)
            (RoutedNetR HComMulOutput HComMulBackR)))
        (Sum.inr (Sum.inl pq))).bind (m := 0) fun _ => .pure _ 0).mono ?_
      change (hcomMulPartyPort.query pq).length + 1 + 0 ≤ budget p w
      dsimp only [budget, pq]
      omega
    · have hB := hE p.secParam
      refine (isCostBounded_liftRightProgram (isCostBounded_simHandleWord cap p.secParam
        p.corrupted (hcomMulRealNetPort.queryDecoder.decode w) s)).mono ?_
      dsimp only [budget]
      omega
  · obtain ⟨hr, hs⟩ := hd p q s y hy
    dsimp only [hcomMulIdealNetPort]
    omega

/-! ### Checked non-vacuity and boundary witnesses -/

/- Identity and zero capacities satisfy all strict-PPT and composition theorems (with
`dummyAdversary` witnessing `SteadyAdversaryAdmissible`), and real-network queries and simulator
word states round-trip through their total decoders. -/
private example (q : RoutedNetQ 2 HComMulInput HComMulCompNetQ) (s : HComMulSimWordState)
    (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR)) :
    (hComMulSimWord fun κ => κ).IsPPT hcomMulIdealNetPort hcomMulRealNetPort ∧
      (hComMulSimWord fun _ => 0).IsPPT hcomMulIdealNetPort hcomMulRealNetPort ∧
      (compSim (hComMulSimWord fun κ => κ)
        (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
          (RoutedNetR HComMulOutput HComMulCompNetR))).IsPPT
        hcomMulIdealNetPort hcomMulRealNetPort ∧
      Machine.IsPPTFamily
        (fun κ C' => execMachine (fHComMulWord fun κ => κ).toProtocol
          (hComMulSimWord fun κ => κ) κ C')
        WordInterface.empty (WordInterface.exec hcomMulPartyPort hcomMulRealNetPort) ∧
      (exec (fHComMulWord fun _ => 0).toProtocol (hComMulSimWord fun _ => 0) C Z 0 []).eval =
        (exec (fHComMul fun _ => 0).toProtocol (hComMulSim fun _ => 0) C Z 0 []).eval ∧
      hcomMulRealNetPort.queryDecoder.decode (hcomMulRealNetPort.query q) = q ∧
      hcomMulSimWordStateDecoder.decode (encHComMulSimWordState s) = s :=
  ⟨hComMulSimWord_isPPT .unary_to_binary,
    hComMulSimWord_isPPT (.const 0),
    isPPT_compSim_hComMulSimWord .unary_to_binary
      (steadyAdversaryAdmissible_dummy 2 hcomMulRealNetPort),
    isPPT_execMachine_fHComMulWord_hComMulSimWord .unary_to_binary,
    eval_exec_fHComMulWord_hComMulSimWord_eq (fun _ => 0) C Z 0 [],
    hcomMulRealNetPort.queryDecoder.decode_enc q,
    hcomMulSimWordStateDecoder.decode_enc s⟩

end Cslib.Crypto.Protocols.UC

end
