/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Asymptotic
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
# Tests for the asymptotic security and simulators of Yao's protocol in the plain model

A client of `CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Asymptotic` and
`CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators` under module encapsulation.
Case 2 (corrupted evaluator `{1}`) still has no `ProtocolFamily.SemiHonestSecure` theorem yet
(#6045, criterion 2).

* The convention "the family of function descriptions is uniform" is satisfiable: a constant family
  is computed in polynomial time.
* From the convention, the number of transfers is polynomially bounded, and the transfer index of
  `Yao.kdfDDHDrawnTransferEnv` is drawn by a uniform strict PPT program.
* The width `Nat.log 2 k + 1` covers `k` transfers and costs a factor of at most `2 * k + 2`,
  checked on small `k`, including the boundary `k = 0` and powers of two.
* Over `PointPermute.scheme` on the two-input AND gate (with one evaluator transfer and growing
  token length `n + 2`), all hypotheses of `Yao.kdfDDHProbFamily_semiHonestSecure_empty` (`∅`),
  `Yao.kdfDDHProbFamily_semiHonestSecure_garbler` (Case 1, corrupted garbler `{0}`), and
  `Yao.isPPT_kdfDDHProbSim_evaluator` (with `PointPermute.simWord` and `phiTopo`) hold together.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.YaoPlainAsymptotic

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Garbling Cslib.Crypto.Protocols.MPC
  Turing.MultiTapeTM

variable {Fn : Type} {Gs : Scheme Fn}

/-- The convention is satisfiable: a constant family of function descriptions is uniform. -/
example (encFn : Fn ↪ List Bool) (c₀ : Yao.Params Gs) :
    ComputableInPolyTime (fun _ : ℕ => c₀) encUnary (Yao.encParams encFn) :=
  .const _

/-- From the convention to the polynomial bound on the number of transfers. -/
example {encFn : Fn ↪ List Bool} {c : ℕ → Yao.Params Gs}
    (hc : ComputableInPolyTime c encUnary (Yao.encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary) :
    PolynomiallyBounded fun n => (c n).evaluatorLen :=
  (Yao.encParams_evaluatorLen_polyTime hc hinLen).polynomiallyBounded

/-- From the convention, the transfer index is drawn by a uniform strict PPT program. -/
example {encFn : Fn ↪ List Bool} {c : ℕ → Yao.Params Gs}
    (hc : ComputableInPolyTime c encUnary (Yao.encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary) :
    IsPPTOn encUnary encNat
      fun n => ProbComp.sampleBinaryNat (Nat.log 2 (c n).evaluatorLen + 1) :=
  isPPTOn_sampleBinaryNat.preprocess (ComputableInPolyTime.unary_succ.comp
    ((ComputableInPolyTime.binary_log_two.comp ComputableInPolyTime.unary_to_binary).comp
      (Yao.encParams_evaluatorLen_polyTime hc hinLen)))

/-- The width `Nat.log 2 k + 1` covers `k` transfers at a factor of at most `2 * k + 2`. -/
example : ∀ k < 20, k ≤ 2 ^ (Nat.log 2 k + 1) ∧ 2 ^ (Nat.log 2 k + 1) ≤ 2 * k + 2 := by
  decide

/-! ### Non-vacuity checks over `PointPermute.scheme` -/

/-- One AND gate on two inputs: `n = 2`, `m = 1`, `q = 1`, reading wires `1` and `2`. -/
private def andGate : ValidCircuit :=
  ⟨⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ => (· && ·)⟩, by decide⟩

/-- The public parameters: the AND gate, with the garbler holding input `0` and the evaluator
holding input `1` (`evaluatorLen = 1`). -/
private def andParams (family : List Bool → List Bool → List Bool) :
    Yao.Params (PointPermute.scheme family) := ⟨andGate, 1, (by decide : 1 ≤ 2)⟩

/-- Point-and-permute garbling has tokens of `k + 2` bits at every parameter `k` and circuit. -/
private theorem hasTokenLength_pointPermute (family : List Bool → List Bool → List Bool) (k : ℕ)
    (f : ValidCircuit) : (PointPermute.scheme family).HasTokenLength k f (k + 2) := by
  intro g hg
  obtain ⟨coins, -, rfl⟩ := (PointPermute.scheme family).mem_support_eval_garble_iff.mp hg
  exact PointPermute.length_encInfoWord k f.val coins

/-- **Non-vacuity of `Yao.kdfDDHProbFamily_semiHonestSecure_empty`** (`∅`) over
`PointPermute.scheme` with growing key and token length `n + 2` and a non-trivial transfer
(`andParams`, `evaluatorLen = 1`), without dummy caller simulator parameters. -/
example (family : List Bool → List Bool → List Bool) (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (hd : Function.Injective d) :
    let H : F.Desc × List Bool → List Bool := fun (d', _) =>
      List.replicate (Function.invFun d d' + 2) false
    (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H (fun _ => andParams family))
      |>.SemiHonestSecure (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.functionality (PointPermute.scheme family) (andParams family))
        (fun n => PMF.pure (d n)) ∅
        (Yao.kdfDDHProbEncoding (PointPermute.scheme family) F H (fun _ => andParams family)) := by
  refine Yao.kdfDDHProbFamily_semiHonestSecure_empty rfl
    (PointPermute.scheme_isValid family).correct F (fun n => PMF.pure (d n))
    (fun (d', _) => List.replicate (Function.invFun d d' + 2) false) (fun n => n + 2)
    (fun _ => andParams family) ?_ (fun n => hasTokenLength_pointPermute family n andGate) _
  intro n d' hd' _
  obtain rfl : d' = d n := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hd'
  simp only [List.length_replicate, Function.leftInverse_invFun hd n]

/-- **Non-vacuity of `Yao.kdfDDHProbFamily_semiHonestSecure_garbler`** over `PointPermute.scheme`
with growing key and token length `n + 2` and a non-trivial transfer (`andParams`,
`evaluatorLen = 1`): every hypothesis is discharged for any `PrimeOrderGroupFamily` and any
injective sequence of group descriptions `d : ℕ → F.Desc`, with `setup n = PMF.pure (d n)` and
`H (d', _) = List.replicate (Function.invFun d d' + 2) false`. -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (hd : Function.Injective d) :
    let H : F.Desc × List Bool → List Bool := fun (d', _) =>
      List.replicate (Function.invFun d d' + 2) false
    (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H (fun _ => andParams family))
      |>.SemiHonestSecure (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.functionality (PointPermute.scheme family) (andParams family))
        (fun n => PMF.pure (d n)) {0}
        (Yao.kdfDDHProbEncoding (PointPermute.scheme family) F H (fun _ => andParams family)) := by
  have heff := PointPermute.scheme_isEfficient hf
  refine Yao.kdfDDHProbFamily_semiHonestSecure_garbler (encFn := encValidCircuit) rfl
    (PointPermute.scheme_isValid family).correct F (fun n => PMF.pure (d n))
    (fun (d', _) => List.replicate (Function.invFun d d' + 2) false) (fun n => n + 2)
    (fun _ => andParams family) (.const _) heff.inLen heff.coins ?_
    (fun n => hasTokenLength_pointPermute family n andGate)
  intro n d' hd' _
  obtain rfl : d' = d n := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hd'
  simp only [List.length_replicate, Function.leftInverse_invFun hd n]

/-- **Non-vacuity of `Yao.isPPT_kdfDDHProbSim_evaluator`** over `PointPermute.scheme` with
`PointPermute.simWord`, `phiTopo`, `andParams`, `msgLen n = n + 2`, and the polynomial-time key
derivation `H p = F.encDesc p.1`. -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (Yao.schedule (andParams family))
        (Yao.Input (andParams family)) Yao.Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J) :
    let H : F.Desc × List Bool → List Bool := fun p => F.encDesc p.1
    let c := fun _ : ℕ => andParams family
    let T₁' := fun n => Function.update (T₁ n) {1}
      (Yao.evaluatorSim (PointPermute.scheme family) phiTopo (PointPermute.simWord family) n (c n))
    let Sm' := fun n d => Function.update (Sm n d) {1}
      (maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d) (BitString.sampleList (n + 2)))
    let S₂' := fun n d => Function.update (S₂ n d) {1} (F.ddhOTReceiverSimProb n d)
    (Yao.kdfDDHProbSim F H c T₁' Sm' S₂' {1}).IsPPT
      (Yao.kdfDDHProbEncoding (PointPermute.scheme family) F H c) :=
  Yao.isPPT_kdfDDHProbSim_evaluator (encFn := encValidCircuit) (encΛ := encValidTopo) F
    (fun p => F.encDesc p.1) (fun n => n + 2) (fun _ => andParams family)
    phiTopo (PointPermute.simWord family) _ _ _ (.const _)
    (PointPermute.scheme_isEfficient hf).inLen phiTopo_polyTime (PointPermute.isPPTOn_simWord hf)
    (ComputableInPolyTime.fst F.encDesc encBits).encoding_comp
    (ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod (.const 2)))
    (fun _ => Function.update_self ..) (fun _ _ => Function.update_self ..)
    (fun _ _ => Function.update_self ..)

end CslibFrontierTests.Crypto.YaoPlainAsymptotic
