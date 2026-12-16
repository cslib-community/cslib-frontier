/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Asymptotic
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Concrete
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
# Tests for the asymptotic and concrete security of Yao's protocol in the plain model

A client of `CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Asymptotic`,
`CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Concrete`,
`CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer`, and
`CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators` under module encapsulation.

* The convention "the family of function descriptions is uniform" is satisfiable: a constant family
  is computed in polynomial time.
* From the convention, the number of transfers is polynomially bounded, and the transfer index of
  `Yao.kdfDDHDrawnTransferEnv` is drawn by a uniform strict PPT program.
* The width `Nat.log 2 k + 1` covers `k` transfers and costs a factor of at most `2 * k + 2`,
  checked on small `k`, including the boundary `k = 0` and powers of two.
* Over `PointPermute.scheme` on the two-input AND gate (with one evaluator transfer and growing
  token length `n + 2`), all hypotheses of `Yao.kdfDDHProbFamily_semiHonestSecure_empty` (`∅`),
  `Yao.kdfDDHProbFamily_semiHonestSecure_garbler` (Case 1, corrupted garbler `{0}`),
  `Yao.isPPT_kdfDDHProbSim_evaluator`, `Yao.isPPT_kdfDDHProbEnvToPrvSim`,
  `Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`,
  `Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`,
  `Scheme.PrvSimSecureUniversal.kdfDDHProbFamily_semiHonestSecure_evaluator` (Case 2, `{1}`),
  the concrete `SemiHonestWithin` bounds and `< 1` operating regimes in
  `Yao.PlainDDHOT.Concrete`, and the concrete `Yao.zeroKDF` weak-primitive separations hold.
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

/-- **Non-vacuity of `Scheme.PrvSimSecureUniversal.kdfDDHProbFamily_semiHonestSecure_evaluator`**
and the reduction PPT certificates (`Yao.isPPT_kdfDDHProbEnvToPrvSim`,
`Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`,
`Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`) over `PointPermute.scheme` on
`andParams` with growing token length `n + 2` and a concrete input-reading PPT evaluator
environment. -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (hsetup : IsPPTOn encUnary F.encDesc setup)
    (H : F.Desc × List Bool → List Bool)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hPrv : (PointPermute.scheme family).PrvSimSecureUniversal phiTopo
      encValidCircuit encValidTopo)
    (hKDF : F.SecureKDF (fun n => ProbComp.eval (setup n)) H (fun n => n + 2))
    (hDDH : F.DDH (fun n => ProbComp.eval (setup n)))
    (hH_len : ∀ n, ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = n + 2)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J) :
    let Gs := PointPermute.scheme family
    let c := fun _ : ℕ => andParams family
    let Sm' := fun n d => Function.update (Sm n d) {1}
      (maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d) (BitString.sampleList (n + 2)))
    let S₂' := fun n d => Function.update (S₂ n d) {1} (F.ddhOTReceiverSimProb n d)
    let Z : Environment (Yao.kdfDDHProbFamily Gs F H c) {1} :=
      { choose := fun _ _ =>
          pure ⟨Fin.cases (motive := fun i => Yao.Input (andParams family) i)
            (fun _ => true) (fun _ _ => false), [true]⟩
        guess := fun n d st r =>
          pure (st == r.2 1 &&
            !((Yao.kdfDDHProbEncoding Gs F H c).view.encCoalition n d {1} r.1 == [])) }
    TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encSilentOption encPrvView)
      encBool (Yao.encKDFDDHProbPrvSimState F) (Yao.kdfDDHProbEnvToPrvSim F setup H c Sm' S₂' Z) ∧
    (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂'
      (Yao.kdfDDHDrawnTransferEnv F H c Sm' S₂' Z fun _ => 1))).IsPPT ∧
    (F.roundEnvToDDHDistinguisher (F.padTransferEnv H F.kdfPadsProb S₂'
      (Yao.kdfDDHDrawnTransferEnv F H c Sm' S₂' Z fun _ => 1))).IsPPT ∧
    (Yao.kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => Yao.functionality Gs (c n)) (fun n => ProbComp.eval (setup n)) {1}
      (Yao.kdfDDHProbEncoding Gs F H c) := by
  intro Gs c Sm' S₂' Z
  have heff := PointPermute.scheme_isEfficient hf
  have hmsg : ComputableInPolyTime (fun n => n + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod (.const 2))
  have hZ : Z.IsPPT (Yao.kdfDDHProbEncoding Gs F H c) := by
    refine ⟨(ComputableInPolyTime.const
      ((fun i : Fin 2 => Fin.cases [true] (fun _ => [false]) i), [true])).isPPTOn.congr
      fun ⟨_, _⟩ => by
        simp only [Z, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
        refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
        fin_cases i <;> rfl, ?_⟩
    have hout := (encGuessInput_outputs_polyTime (Yao.kdfDDHProbEncoding Gs F H c) .id').of_enc_eq
      (encD := encDPi (Yao.kdfDDHProbEncoding Gs F H c).output.enc)
      (g := fun y : GuessInput (Yao.kdfDDHProbFamily Gs F H c) {1} => y.outputs) fun _ => rfl
    have hout1 := (ComputableInPolyTime.dpi_apply (Yao.kdfDDHProbEncoding Gs F H c).output.enc
      1).comp hout
    have hview := encGuessInput_views_polyTime (I := {1}) (Yao.kdfDDHProbEncoding Gs F H c) .id'
    have hnonempty : ComputableInPolyTime (fun bs : List Bool => !(bs == [])) encBits encBool :=
      ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq .id' (.const []))
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.beq
        (encGuessInput_state_polyTime (Yao.kdfDDHProbEncoding Gs F H c) .id') hout1)
      (hnonempty.comp hview)).isPPTOn
  exact ⟨Yao.isPPT_kdfDDHProbEnvToPrvSim (.const _) heff.inLen heff.ev hH_pt hmsg hsetup
      (fun _ _ => Function.update_self ..) (fun _ _ => Function.update_self ..) hZ,
    Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv (.const _) heff.inLen heff.coins
      heff.gb heff.evalGarbled heff.decode hH_pt hmsg (.const 1)
      (fun _ _ => Function.update_self ..) (fun _ _ => Function.update_self ..) hZ,
    Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv (.const _) heff.inLen heff.coins
      heff.gb heff.evalGarbled heff.decode hH_pt hmsg (.const 1)
      (fun _ _ => Function.update_self ..) (fun _ _ => Function.update_self ..) hZ,
    hPrv.kdfDDHProbFamily_semiHonestSecure_evaluator rfl
      (PointPermute.scheme_isValid family).correct
      F setup H (fun n => n + 2) c (.const _) heff.inLen heff.coins heff.gb heff.evalGarbled
      heff.decode heff.ev phiTopo_polyTime hH_pt hmsg hsetup hKDF hDDH hH_len
      (fun n => hasTokenLength_pointPermute family n andGate)⟩

/-- Goldreich Vol. 2 functionality & transparency check on `Yao.kdfDDHProbFamily` over `andGate`:
under ordinary `module` imports, the functionality computes `x₀ && x₁`, so party `0`'s secret bit
`x₀` changes the output when `x₁ = true` (`false` vs `true`) and is completely hidden from the
output when `x₁ = false` (`false` in both cases). -/
example (family : List Bool → List Bool → List Bool) (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc) :
    let P := Yao.kdfDDHProbFamily (PointPermute.scheme family) F H (fun _ => andParams family)
    let f := Yao.functionality (PointPermute.scheme family) (andParams family)
    let inp (b₀ b₁ : Bool) : (i : Fin 2) → P.In n d i :=
      Fin.cases (motive := fun i => Yao.Input (andParams family) i)
        (fun _ => b₀) (fun _ _ => b₁)
    f (inp false false) = pure (fun _ => [false]) ∧
    f (inp true false) = pure (fun _ => [false]) ∧
    f (inp false true) = pure (fun _ => [false]) ∧
    f (inp true true) = pure (fun _ => [true]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact congrArg pure (funext fun _ => rfl)

/-! ### Concrete bounds, operating regimes, and KDF-necessity separations -/

/-- Non-vacuity of concrete `{0}` and `∅` bounds (`Yao.kdfDDHProbFamily_semiHonestWithin_garbler`,
`Yao.kdfDDHProbFamily_semiHonestWithin_empty`), asymptotic recovery
(`Yao.kdfDDHProbFamily_semiHonestSecure_garbler_of_within`), and a nontrivial `< 1` operating
regime (`Yao.garbler_bound_lt_one`) at `n = 2`. -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (hd : Function.Injective d) :
    let H : F.Desc × List Bool → List Bool := fun (d', _) =>
      List.replicate (Function.invFun d d' + 2) false
    let c := fun _ : ℕ => andParams family
    let P := Yao.kdfDDHProbFamily (PointPermute.scheme family) F H c
    let f := fun (_ : ℕ) (_ : F.Desc) => Yao.functionality (PointPermute.scheme family)
      (andParams family)
    let E := Yao.kdfDDHProbEncoding (PointPermute.scheme family) F H c
    (((c 2).evaluatorLen : NNReal) * (2 / (2 : NNReal) ^ 2) < 1) ∧
    P.SemiHonestWithin (fun _ _ => noOracleWorld) f (fun n => PMF.pure (d n)) {0} E
      (fun n r Z => 0 < n ∧ Yao.WithinPlainYaoEnvControl F H c n r Z)
      (fun n _ => (c n).evaluatorLen * (2 / 2 ^ n)) ∧
    P.SemiHonestWithin (fun _ _ => noOracleWorld) f (fun n => PMF.pure (d n)) ∅ E
      (fun n (_ : Unit) _ => 0 < n ∧ True)
      (fun n _ => (c n).evaluatorLen * (2 / 2 ^ n)) ∧
    P.SemiHonestSecure (fun _ _ => noOracleWorld) f (fun n => PMF.pure (d n)) {0} E := by
  have heff := PointPermute.scheme_isEfficient hf
  let H : F.Desc × List Bool → List Bool := fun (d', _) =>
    List.replicate (Function.invFun d d' + 2) false
  let c := fun _ : ℕ => andParams family
  have hH : ∀ n, ∀ d' ∈ (PMF.pure (d n)).support, ∀ r : F.Carrier d',
      (H (d', F.encode d' r)).length = n + 2 := by
    intro n d' hd' _
    obtain rfl : d' = d n := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hd'
    simp only [H, List.length_replicate, Function.leftInverse_invFun hd n]
  exact ⟨Yao.garbler_bound_lt_one c (by
      simp [c, andParams, andGate, PointPermute.scheme, Yao.Params.evaluatorLen] :
      2 * (c 2).evaluatorLen < 2 ^ 2),
    Yao.kdfDDHProbFamily_semiHonestWithin_garbler (encFn := encValidCircuit) F
      (fun n => PMF.pure (d n)) H (fun n => n + 2) c (Yao.WithinPlainYaoEnvControl F H c)
      rfl (PointPermute.scheme_isValid family).correct (.const _) heff.inLen heff.coins
      (fun n d' hd' r => hH n d' hd' r)
      (fun n => hasTokenLength_pointPermute family n andGate),
    Yao.kdfDDHProbFamily_semiHonestWithin_empty F (fun n => PMF.pure (d n)) H
      (fun n => n + 2) c (fun _ (_ : Unit) _ => True) rfl
      (PointPermute.scheme_isValid family).correct (fun n d' hd' r => hH n d' hd' r)
      (fun n => hasTokenLength_pointPermute family n andGate),
    Yao.kdfDDHProbFamily_semiHonestSecure_garbler_of_within (encFn := encValidCircuit) F
      (fun n => PMF.pure (d n)) H (fun n => n + 2) c rfl
      (PointPermute.scheme_isValid family).correct (.const _) heff.inLen heff.coins
      (fun n d' hd' r => hH n d' hd' r)
      (fun n => hasTokenLength_pointPermute family n andGate)⟩

/-- Non-vacuity of the concrete `{1}` operating regime (`Yao.evaluator_bound_lt_one` with `L = 1`,
`n = 8`), concrete bound (`Yao.kdfDDHProbFamily_semiHonestWithin_evaluator`), and asymptotic
recovery (`Yao.kdfDDHProbFamily_semiHonestSecure_evaluator_of_controlWithin`). -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (hsetup : IsPPTOn encUnary F.encDesc setup)
    (H : F.Desc × List Bool → List Bool)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hH_len : ∀ n, ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = n + 2)
    (S : ℕ → PrvSimulator ValidTopo)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encValidTopo)) encPrvView
      fun p : ℕ × List Bool × ValidTopo => S p.1 p.2.1 p.2.2)
    (εPrv : ℕ → TwoStageControlBudget → NNReal)
    (εKDF : ℕ → ControlTime.ControlProfile → NNReal)
    (εDDH : ℕ → ControlTime.ControlProfile → NNReal)
    (hPrv : ∀ n b (A : ℕ → PrvSimAdversary ValidCircuit (Yao.KDFDDHProbPrvSimState F)),
      TwoStageControlWithin encUnit (encQuery ValidCircuit encValidCircuit)
        (encSilentOption encPrvView) encBool (Yao.encKDFDDHProbPrvSimState F) n b A →
      prvSimAdvantage (PointPermute.scheme family) phiTopo n (S n) (A n) ≤ εPrv n b)
    (hPrv_neg : ∀ b, TwoStageControlBudget.IsPolynomial b → Negligible fun n => εPrv n (b n))
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun n => (setup n).eval) H)
      (F.kdfIdealGame (fun n => (setup n).eval) (fun n => n + 2)) F.WithinKDFControl εKDF)
    (hKDF_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εKDF n b)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame (fun n => (setup n).eval))
      (F.ddhRandomGame (fun n => (setup n).eval)) F.WithinDDHControl εDDH)
    (hDDH_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b) :
    let Gs := PointPermute.scheme family
    let c := fun _ : ℕ => andParams family
    let E := Yao.kdfDDHProbEncoding Gs F H c
    ((1 / 4 : NNReal) + (2 : NNReal) ^ 1 *
      ((1 / 16 : NNReal) + ((1 / 16 : NNReal) + 18 / (2 : NNReal) ^ 8)) < 1) ∧
    (∃ (mapPrv : ℕ → Yao.PlainYaoEnvControlProfile → TwoStageControlBudget)
        (mapKDF : Yao.PlainYaoEnvControlProfile → ControlTime.ControlProfile)
        (mapDDH : Yao.PlainYaoEnvControlProfile → ControlTime.ControlProfile),
      (∀ B : ℕ → Yao.PlainYaoEnvControlProfile,
        (∀ n, B n = B 0) → PolynomiallyBounded (B 0).choose.profile →
        TwoStageControlBudget.IsPolynomial fun n => mapPrv n (B n)) ∧
      (∀ B : Yao.PlainYaoEnvControlProfile,
        PolynomiallyBounded B.choose.profile → PolynomiallyBounded (mapKDF B).profile) ∧
      (∀ B : Yao.PlainYaoEnvControlProfile,
        PolynomiallyBounded B.choose.profile → PolynomiallyBounded (mapDDH B).profile) ∧
      ∀ {Λ : Type} {encΛ : Λ ↪ List Bool} {Φ : SideInfo ValidCircuit Λ}
        {S : ℕ → PrvSimulator Λ} {εPrv : ℕ → TwoStageControlBudget → NNReal}
        {εKDF : ℕ → ControlTime.ControlProfile → NNReal}
        {εDDH : ℕ → ControlTime.ControlProfile → NNReal},
        ComputableInPolyTime Φ.phi encValidCircuit encΛ →
        IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
          (fun p : ℕ × List Bool × Λ => S p.1 p.2.1 p.2.2) →
        (∀ n b (A : ℕ → PrvSimAdversary ValidCircuit (Yao.KDFDDHProbPrvSimState F)),
          TwoStageControlWithin encUnit (encQuery ValidCircuit encValidCircuit)
            (encSilentOption encPrvView) encBool (Yao.encKDFDDHProbPrvSimState F) n b A →
          prvSimAdvantage Gs Φ n (S n) (A n) ≤ εPrv n b) →
        Game.IndistinguishableWithin (F.kdfRealGame (fun n => (setup n).eval) H)
          (F.kdfIdealGame (fun n => (setup n).eval) (fun n => n + 2)) F.WithinKDFControl εKDF →
        Game.IndistinguishableWithin (F.ddhRealGame (fun n => (setup n).eval))
          (F.ddhRandomGame (fun n => (setup n).eval)) F.WithinDDHControl εDDH →
        (Yao.kdfDDHProbFamily Gs F H c).SemiHonestWithin (fun _ _ => noOracleWorld)
          (fun n _ => Yao.functionality Gs (c n)) (fun n => (setup n).eval) {1} E
          (fun n B Z => 0 < n ∧ (c n).evaluatorLen ≤ 2 ^ 0 ∧
            Yao.WithinPlainYaoEnvControl F H c n B Z)
          (fun n B => εPrv n (mapPrv n B) +
            2 ^ 0 * (εKDF n (mapKDF B) + (εDDH n (mapDDH B) + 18 / 2 ^ n)))) ∧
    (Yao.kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => Yao.functionality Gs (c n)) (fun n => (setup n).eval) {1} E := by
  have heff := PointPermute.scheme_isEfficient hf
  have hmsg : ComputableInPolyTime (fun n => n + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod (.const 2))
  refine ⟨Yao.evaluator_bound_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Yao.kdfDDHProbFamily_semiHonestWithin_evaluator F setup H (fun n => n + 2)
      (fun _ => andParams family) (fun _ => 0) rfl
      (PointPermute.scheme_isValid family).correct hsetup (.const _) heff.inLen heff.coins
      heff.gb heff.ev heff.evalGarbled heff.decode hH_pt hmsg (.const 0)
      hH_len (fun n => hasTokenLength_pointPermute family n andGate),
    Yao.kdfDDHProbFamily_semiHonestSecure_evaluator_of_controlWithin F setup H
      (fun n => n + 2) (fun _ => andParams family) (fun _ => 0) phiTopo S εPrv εKDF εDDH rfl
      (PointPermute.scheme_isValid family).correct hsetup (.const _) heff.inLen heff.coins
      heff.gb heff.ev heff.evalGarbled heff.decode hH_pt hmsg (.const 0)
      (fun _ => by simp [andParams, andGate, PointPermute.scheme, Yao.Params.evaluatorLen])
      (PolynomiallyBounded.const 1) hS phiTopo_polyTime hH_len
      (fun n => hasTokenLength_pointPermute family n andGate) hPrv hPrv_neg hKDF hKDF_neg hDDH
      hDDH_neg⟩

/-- Concrete witness exercising every Section 5 weak-primitive separation export
(`Yao.andGateCircuit`, `Yao.andGateParams`, `Yao.zeroKDF`, `Yao.zeroKDFEnv`,
`Yao.isPPT_zeroKDFEnv`, `Yao.realGame_zeroKDFEnv_eq_pure_true`,
`Yao.idealGame_zeroKDFEnv_eq_uniformBool`, `Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF`,
`Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF_control`) at a concrete constant `family` and
non-vacuous bound `1 / 4 < 2⁻¹`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (d : F.Desc) {n : ℕ} (hn : 0 < n)
    (S : SimulatorFamily (Yao.kdfDDHProbFamily (PointPermute.scheme (fun _ _ => [])) F
      (Yao.zeroKDF n F) (fun _ => Yao.andGateParams (fun _ _ => []))) {1}) :
    let family : List Bool → List Bool → List Bool := fun _ _ => []
    let P := Yao.kdfDDHProbFamily (PointPermute.scheme family) F (Yao.zeroKDF n F)
      (fun _ => Yao.andGateParams family)
    let f := fun (_ : ℕ) (_ : F.Desc) =>
      Yao.functionality (PointPermute.scheme family) (Yao.andGateParams family)
    let E := Yao.kdfDDHProbEncoding (PointPermute.scheme family) F (Yao.zeroKDF n F)
      (fun _ => Yao.andGateParams family)
    ((Yao.andGateParams family).fn = Yao.andGateCircuit ∧
      (Yao.andGateParams family).evaluatorLen = 1 ∧
      (Yao.zeroKDF n F (d, [])).length = n + 2) ∧
    ((Yao.zeroKDFEnv F family n).IsPPT E ∧
      P.realGame (fun _ _ => noOracleWorld) setup {1} (Yao.zeroKDFEnv F family n) n =
        PMF.pure true ∧
      P.idealGame f setup {1} S (Yao.zeroKDFEnv F family n) n =
        Probability.PMF.uniformOfFintype Bool) ∧
    (¬ P.SemiHonestWithin (fun _ _ => noOracleWorld) f setup {1} E
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : NNReal))) ∧
    (¬ P.SemiHonestWithin (fun _ _ => noOracleWorld) f setup {1} E
        (Yao.WithinPlainYaoEnvControl F (Yao.zeroKDF n F) (fun _ => Yao.andGateParams family))
        (fun _ _ => (1 / 4 : NNReal))) := by
  have hf : ComputableInPolyTime (fun p : List Bool × List Bool => ([] : List Bool))
      (encProd encBits encBits) encBits :=
    ComputableInPolyTime.const []
  exact ⟨⟨rfl, rfl, List.length_replicate⟩,
    ⟨Yao.isPPT_zeroKDFEnv F hf n,
      Yao.realGame_zeroKDFEnv_eq_pure_true F (fun _ _ => []) setup hn,
      Yao.idealGame_zeroKDFEnv_eq_uniformBool F (fun _ _ => []) setup n S⟩,
    Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF F (fun _ _ => []) setup hn
      (Within := fun _ (_ : Unit) _ => True) (r := ()) (ε := fun _ _ => (1 / 4 : NNReal))
      trivial (by norm_num),
    Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF_control F hf setup hn
      fun _ _ => (by norm_num : (1 / 4 : NNReal) < 2⁻¹)⟩

/-- Additional checks covering the finite-control resource helpers, zero-state impossibilities,
exposed garbler/evaluator simulators, and per-primitive control reductions. -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (hsetup : IsPPTOn encUnary F.encDesc setup)
    (H : F.Desc × List Bool → List Bool)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hH_len : ∀ n, ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = n + 2)
    (S : ℕ → PrvSimulator ValidTopo)
    (Z₀ : Environment (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
      (fun _ => andParams family)) {0})
    (Z₁ : Environment (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
      (fun _ => andParams family)) {1})
    (hZ₁ : Z₁.IsPPT (Yao.kdfDDHProbEncoding (PointPermute.scheme family) F H
      (fun _ => andParams family)))
    (n tapes coeff degree : ℕ)
    (choose : ControlTime.ControlProfile) (profile : ℕ → ℕ)
    (guess : PolyControlBudget) :
    let Gs := PointPermute.scheme family
    let c := fun _ : ℕ => andParams family
    let P := Yao.kdfDDHProbFamily Gs F H c
    let E := Yao.kdfDDHProbEncoding Gs F H c
    let f := fun (_ : ℕ) (_ : F.Desc) => Yao.functionality Gs (andParams family)
    Nonempty (F.Desc → ProbComp (((i : Fin 2) → E.input.Rep i) × List Bool)) ∧
    (¬ Yao.WithinPlainYaoEnvControl F H c n ⟨⟨tapes, 0, profile⟩, guess⟩ Z₀) ∧
    (¬ Yao.WithinPlainYaoEnvControl F H c n ⟨choose, ⟨tapes, 0, coeff, degree⟩⟩ Z₁) ∧
    (∃ B' : Yao.PlainYaoEnvControlProfile, PolynomiallyBounded B'.choose.profile ∧
      ∀ k, Yao.WithinPlainYaoEnvControl F H c k B' Z₁) ∧
    ((Yao.kdfDDHProbGarblerSim Gs F H c).IsPPT E ∧
      Game.IndistinguishableWithin
        (P.realGame (fun _ _ => noOracleWorld) (fun m => (setup m).eval) {0})
        (P.idealGame f (fun m => (setup m).eval) {0} (Yao.kdfDDHProbGarblerSim Gs F H c))
        (fun m (_ : Unit) _ => 0 < m ∧ True)
        (fun m _ => (c m).evaluatorLen * (2 / 2 ^ m))) ∧
    ((∀ (Sm : (m : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
          (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
          (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
        (S₂ : (m : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
          (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
          (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J),
      (∀ m d, Sm m d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb m d)
        (BitString.sampleList (m + 2))) →
      (∀ m d, S₂ m d {1} = F.ddhOTReceiverSimProb m d) →
      Nonempty (SimulatorFamily P {1}) ∧
      (∃ mapPrv : ℕ → Yao.PlainYaoEnvControlProfile → TwoStageControlBudget,
        (∀ Bs : ℕ → Yao.PlainYaoEnvControlProfile,
          (∀ m, Bs m = Bs 0) → PolynomiallyBounded (Bs 0).choose.profile →
          TwoStageControlBudget.IsPolynomial fun m => mapPrv m (Bs m)) ∧
        ∀ m Bs (Z' : Environment P {1}),
          Yao.WithinPlainYaoEnvControl F H c m Bs Z' →
          TwoStageControlWithin encUnit (encQuery ValidCircuit encValidCircuit)
            (encSilentOption encPrvView) encBool (Yao.encKDFDDHProbPrvSimState F) m
            (mapPrv m Bs) (Yao.kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z')) ∧
      (∃ mapKDF : Yao.PlainYaoEnvControlProfile → ControlTime.ControlProfile,
        (∀ Bs : Yao.PlainYaoEnvControlProfile,
          PolynomiallyBounded Bs.choose.profile → PolynomiallyBounded (mapKDF Bs).profile) ∧
        ∀ m Bs (Z' : Environment P {1}),
          Yao.WithinPlainYaoEnvControl F H c m Bs Z' →
          F.WithinKDFControl m (mapKDF Bs)
            (F.roundEnvToKDFDistinguisher H
              (F.padHidingEnv H F.kdfPadsProb S₂ (Yao.kdfDDHDrawnTransferEnv F H c Sm S₂ Z'
                fun _ => 0)))) ∧
      (∃ mapDDH : Yao.PlainYaoEnvControlProfile → ControlTime.ControlProfile,
        (∀ Bs : Yao.PlainYaoEnvControlProfile,
          PolynomiallyBounded Bs.choose.profile → PolynomiallyBounded (mapDDH Bs).profile) ∧
        ∀ m Bs (Z' : Environment P {1}),
          Yao.WithinPlainYaoEnvControl F H c m Bs Z' →
          F.WithinDDHControl m (mapDDH Bs)
            (F.roundEnvToDDHDistinguisher
              (F.padTransferEnv H F.kdfPadsProb S₂ (Yao.kdfDDHDrawnTransferEnv F H c Sm S₂ Z'
                fun _ => 0)))))) := by
  have heff := PointPermute.scheme_isEfficient hf
  have hmsg : ComputableInPolyTime (fun m => m + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod (.const 2))
  refine ⟨⟨fun d => Yao.plainYaoChooseProg F H (fun _ => andParams family) Z₀ (n, d)⟩,
    Yao.not_withinPlainYaoEnvControl_choose_zero_states n tapes profile guess Z₀,
    Yao.not_withinPlainYaoEnvControl_guess_zero_states n choose tapes coeff degree Z₁,
    Yao.exists_withinPlainYaoEnvControl_of_isPPT hZ₁,
    ⟨Yao.isPPT_kdfDDHProbGarblerSim (encFn := encValidCircuit) F H (fun _ => andParams family)
        (.const _) heff.inLen heff.coins,
      Yao.indistinguishableWithin_kdfDDHProbFamily_garbler F (fun m => (setup m).eval) H
        (fun m => m + 2) (fun _ => andParams family) rfl
        (PointPermute.scheme_isValid family).correct hH_len
        (fun m => hasTokenLength_pointPermute family m andGate)⟩,
    fun Sm S₂ hSm hS₂ =>
      ⟨⟨Yao.kdfDDHProbEvaluatorSim (PointPermute.scheme family) F H (fun m => m + 2)
          (fun _ => andParams family) phiTopo S⟩,
        Yao.exists_kdfDDHProbEnvToPrvSim_twoStageControl (encFn := encValidCircuit) F setup H
          (fun m => m + 2) (fun _ => andParams family) Sm S₂ hsetup (.const _) heff.inLen heff.ev
          hH_pt hmsg hSm hS₂,
        Yao.exists_roundEnvToKDF_withinKDFControl (encFn := encValidCircuit) F H
          (fun m => m + 2) (fun _ => andParams family) (fun _ => 0) Sm S₂ (.const _) heff.inLen
          heff.coins heff.gb heff.evalGarbled heff.decode hH_pt hmsg (.const 0) hSm hS₂,
        Yao.exists_roundEnvToDDH_withinDDHControl (encFn := encValidCircuit) F H
          (fun m => m + 2) (fun _ => andParams family) (fun _ => 0) Sm S₂ (.const _) heff.inLen
          heff.coins heff.gb heff.evalGarbled heff.decode hH_pt hmsg (.const 0) hSm hS₂⟩⟩

end CslibFrontierTests.Crypto.YaoPlainAsymptotic
