/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.OneWayToSignature
import CslibFrontier.Crypto.Computational.OneWayToSignature.Concrete
import CslibFrontier.Crypto.Computational.Signature
import CslibFrontier.Crypto.Computational.WordSignature.OneTime

/-!
# Tests for digital signature schemes, Lamport's one-time signature scheme, and OWF reductions

Provides concrete instantiations of `SignatureScheme` (both a trivial scheme and `lamportScheme`
applied to the identity function), exercises `lamportVerify` acceptance and rejection of
wrong-length preimage blocks, instantiates `OneWayOn.oneTimeEUFCMA_lamport` on the `{0,1}ⁿ`
domain `fun n w => decide (w.length = n)`, and verifies that `OneTimeEUFCMA` and `EUFCMA` reject the
trivial scheme via an explicit zero-query PPT forger.
-/

namespace CslibFrontierTests.Crypto.Signature

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete trivial signature scheme where every signature is accepted. Used to witness that the
`SignatureScheme` fields are jointly satisfiable and to verify that `OneTimeEUFCMA` and `EUFCMA`
reject insecure schemes. -/
noncomputable def trivialSignatureScheme : SignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify _ _ _ := true
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ _ _ _ _
    rfl

/-- Concrete instantiation of `lamportScheme` on the identity function. -/
noncomputable def idLamportScheme : SignatureScheme :=
  lamportScheme (fun x => x) .id'

-- Ordinary certificates construct the actual scheme and reduction, with no public raw premise.
example : idLamportScheme.verify = lamportVerify id := rfl

example :
    IsPPT encBits
      (lamportInverter id .id'
        (fun n _ => ProbOracleComp.sample (pure (List.replicate n false, [])))) := by
  refine isPPT_lamportInverter .id' ?_
  have hpair : ComputableInPolyTime
      (fun p : ℕ × List Bool => (List.replicate p.1 false, ([] : List Bool)))
      (encProd encUnary encBits) (encProd encBits encBits) := by polytime
  exact hpair.isPPTOn.isOraclePPTOn.isOraclePPT

-- Each message bit selects the corresponding secret from its pair.
example : lamportSign (encList encBits
      [[false, false], [false, true], [true, false], [true, true]]) [false, true] =
    pure (encList encBits [[false, false], [true, true]]) := by
  simp only [lamportSign, frames_encList]
  rfl

-- A valid signature is accepted, but reusing it for a different message is rejected.
example : lamportVerify id (encList encBits
      [[false, false], [false, true], [true, false], [true, true]]) [false, true]
      (encList encBits [[false, false], [true, true]]) = true := by
  simp only [lamportVerify, frames_encList]
  decide

example : lamportVerify id (encList encBits
      [[false, false], [false, true], [true, false], [true, true]]) [true, false]
      (encList encBits [[false, false], [true, true]]) = false := by
  simp only [lamportVerify, frames_encList]
  decide

-- Regression for the domain-length check (#5686): `lamportVerify` rejects signature blocks whose
-- length differs from `msg.length`, even when their `f`-image matches the public-key slot.
example :
    let f : List Bool → List Bool := fun w => [w.headD false]
    let pk := encList encBits ([[false], [true]].map f)
    f [false, true] = f [false] ∧
    f [] = f [false] ∧
    lamportVerify f pk [false] (encList encBits [[false]]) = true ∧
    lamportVerify f pk [false] (encList encBits [[false, true]]) = false ∧
    lamportVerify f pk [false] (encList encBits [[]]) = false := by
  simp only [lamportVerify, frames_encList]
  decide

-- Same check with `take 1` (`w` longer than `msg.length = 1` matches `f [false] = [false]`).
example :
    let f : List Bool → List Bool := fun w => w.take 1
    let pk := encList encBits ([[false], [true]].map f)
    f [false, true] = f [false] ∧
    lamportVerify f pk [false] (encList encBits [[false]]) = true ∧
    lamportVerify f pk [false] (encList encBits [[false, true]]) = false := by
  simp only [lamportVerify, frames_encList]
  decide

-- `OneWayOn.oneTimeEUFCMA_lamport` works strictly under Boneh–Shoup Definition 8.6 on `{0,1}ⁿ`
-- (`valid n w := decide (w.length = n)`), not only unrestricted `OneWay`.
example {f : List Bool → List Bool} (hf : OneWayOn f fun n w => decide (w.length = n)) :
    (lamportScheme f hf.polyTime).OneTimeEUFCMA :=
  hf.oneTimeEUFCMA_lamport fun _ _ => decide_eq_true

example {f : List Bool → List Bool} (hf : OneWayOn f fun n w => w.length == n) :
    ∃ S : SignatureScheme, S.OneTimeEUFCMA :=
  hf.exists_oneTimeSignature fun _ _ h => beq_iff_eq.mpr h

example {f : List Bool → List Bool} (hf : OneWay f) :
    (lamportScheme f hf.polyTime).OneTimeEUFCMA :=
  hf.oneWayOn.oneTimeEUFCMA_lamport fun _ _ _ => rfl

example {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    (n : ℕ) (adversary : Forger) :
    Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame adversary n)) ≤
      (dyadicSize (2 * n) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (inversionGameOn f (fun k w => decide (w.length = k))
            (lamportInverter f hf adversary) n)) :=
  succProbability_eufOneTimeGame_lamport_le hf (fun _ => decide_eq_true) adversary

-- A wrong-length query is refused: it returns no Lamport secret and does not use up the one query.
example : idLamportScheme.oneTimeSigningOracle 1
      (encList encBits [[false], [true]]) ((), []) [] = pure ([], []) := by
  rfl

-- A second query is refused.
example : idLamportScheme.oneTimeSigningOracle 1
      (encList encBits [[false], [true]]) ((), [true]) [[false]] = pure ([], [[false]]) := by
  rfl

-- Even an always-accepting verifier cannot bypass the game's n-bit message check.
example (n : ℕ) : trivialSignatureScheme.eufOneTimeGame
      (fun _ _ => ProbOracleComp.sample (pure ([], []))) (n + 1) = pure false := by
  simp [SignatureScheme.eufOneTimeGame, trivialSignatureScheme]

/-- The trivial signature scheme is not one-time EUF-CMA secure: a zero-query PPT forger that
outputs `(0^n, [])` succeeds with probability `1`. -/
theorem not_oneTimeEUFCMA_trivialSignatureScheme :
    ¬ trivialSignatureScheme.OneTimeEUFCMA := by
  intro hsec
  let forger : Forger := fun n _ =>
    ProbOracleComp.sample (pure (List.replicate n false, []))
  have hforgerBody : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool => (pure (List.replicate p.1 false, []) :
        ProbComp (List Bool × List Bool))) := by
    have hpair : ComputableInPolyTime
        (fun p : ℕ × List Bool => (List.replicate p.1 false, ([] : List Bool)))
        (encProd encUnary encBits) (encProd encBits encBits) := by polytime
    exact hpair.isPPTOn
  have hforger : IsOraclePPT (encProd encBits encBits) forger :=
    hforgerBody.isOraclePPTOn.isOraclePPT
  have hneg := hsec.negligible forger hforger
  have heval (n : ℕ) :
      Game.succProbability
        (ProbComp.eval (trivialSignatureScheme.eufOneTimeGame forger n)) = 1 := by
    simp [SignatureScheme.eufOneTimeGame, trivialSignatureScheme, forger, Game.succProbability]
  simp only [heval] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- The trivial signature scheme is not EUF-CMA secure. -/
theorem not_eufCMA_trivialSignatureScheme :
    ¬ trivialSignatureScheme.EUFCMA :=
  fun h => not_oneTimeEUFCMA_trivialSignatureScheme h.oneTimeEUFCMA

/-- Trivial always-accepting `WordSignatureScheme` used to witness non-vacuity of
`WordSignatureScheme.OneTimeSUFCMA`. -/
def trivialOTS : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := fun _ _ _ _ _ _ _ => rfl

/-- Non-vacuity witness for `WordSignatureScheme.OneTimeSUFCMA`: the always-accepting word
signature scheme `trivialOTS` fails `OneTimeSUFCMA` against a zero-query PPT forger outputting
`([], [])` (forgery probability `1` at every security parameter). -/
theorem not_oneTimeSUFCMA_trivialOTS : ¬ trivialOTS.OneTimeSUFCMA := by
  intro h
  let zeroQueryForger : Forger := fun _ _ => pure ([], [])
  have hforger : IsOraclePPT (encProd encBits encBits) zeroQueryForger := by
    have hpair : ComputableInPolyTime
        (fun _ : ℕ × List Bool => (([] : List Bool), ([] : List Bool)))
        (encProd encUnary encBits) (encProd encBits encBits) := by polytime
    exact hpair.isPPTOn.isOraclePPTOn.isOraclePPT
  have hneg := h.negligible zeroQueryForger hforger
  have hval : (fun n => Game.succProbability (ProbComp.eval (trivialOTS.sufOneTimeGame
      zeroQueryForger n))) = fun _ => 1 := funext fun n => by
    have heval : ProbComp.eval (trivialOTS.sufOneTimeGame zeroQueryForger n) = PMF.pure true := by
      simp [WordSignatureScheme.sufOneTimeGame, trivialOTS, zeroQueryForger,
        OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]
    simp [heval, Game.succProbability]
  rw [hval] at hneg
  exact not_negligible_const one_ne_zero hneg

/-! ### Concrete reductions, finite-control transfers, and sharp Lamport boundaries -/

example (S : SignatureScheme) (c d : ℕ) (evaluate : ℕ → List Bool → List Bool × List Bool)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hsupp : ∀ k seed, evaluate k seed ∈ (ProbComp.eval (S.keyGen k)).support)
    (hlaw : ∀ k size, c * ((encUnary k).length + 1) ^ d ≤ size →
      ProbComp.eval (S.keyGen k) = (BitString.uniformList size).map (evaluate k))
    {SigResource : Type} {SigWithin : ℕ → SigResource → Forger → Prop}
    {εS : ℕ → SigResource → ℝ≥0}
    (hS : Game.SuccWithin (fun F m => ProbComp.eval (S.eufOneTimeGame F m)) SigWithin εS)
    (mapRes : ℕ → ControlTime.ControlProfile → SigResource)
    (hctrl : ∀ (n : ℕ) (B : ControlTime.ControlProfile)
      (body : ℕ × List Bool → ProbComp (List Bool × List Bool)),
      ControlTime.WithinControlProfile (encProd encUnary encBits)
        (encProd encBits encBits) n B body →
      SigWithin n (mapRes n B) fun m pk => ProbOracleComp.sample (body (m, pk)))
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εS n (mapRes n B))
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool} {εF : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hconcF : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGameOn f valid adv n))
      WithinInversionControl εF)
    (hconcPlain : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
      WithinInversionControl εF)
    (hnegF : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εF n B) :
    OneWay (sigKeyFunction evaluate (fun n => c * (n + 1) ^ d + n + 1)) ∧
      OneWayOn f valid ∧ OneWay f := by
  let evalConst : ℕ → List Bool → List Bool × List Bool := fun _ _ => ([], [])
  let sched : ℕ → ℕ := fun n => n + 1
  have hevalConst : ComputableInPolyTime (fun p : ℕ × List Bool => evalConst p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits) := by polytime
  have hsched : ComputableInPolyTime sched encUnary encUnary := by polytime
  have _ : ComputableInPolyTime (sigKeyFunction evalConst sched) encBits encBits :=
    computableInPolyTime_sigKeyFunction hevalConst hsched
  have hge : ∀ k, k + 1 ≤ sched k := fun _ => le_rfl
  let invId : Inverter := fun _ y => pure y
  have hinvId : IsPPT encBits invId := by ppt
  obtain ⟨B₀, hB₀, hwB₀⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hinvId.on
  have _ : WithinInversionControl 0 B₀ invId := hwB₀ 0
  let forger := sigToOwfForger trivialSignatureScheme evalConst sched invId
  have hq0 : Game.WithinAllQueries 0 0 forger :=
    withinAllQueries_sigToOwfForger trivialSignatureScheme evalConst sched invId 0
  have _ : IsOraclePPT (encProd encBits encBits) forger :=
    isOraclePPT_sigToOwfForger trivialSignatureScheme hevalConst hsched hinvId
  have heq0 := eval_eufCmaGame_eq_eufOneTimeGame_of_zeroQueries trivialSignatureScheme hq0
  have _ : sigToOwfForger trivialSignatureScheme evalConst sched invId = forger := rfl
  have _ : Game.succProbability
      (ProbComp.eval (inversionGame (sigKeyFunction evalConst sched) invId 1)) ≤
      (dyadicSize (sched (GeneratorReindex.parameter sched 1 + 1)) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (trivialSignatureScheme.eufOneTimeGame forger (GeneratorReindex.parameter sched 1))) :=
    succProbability_inversionGame_sigKeyFunction_le trivialSignatureScheme evalConst sched hge
      (fun _ _ => by simp [evalConst, trivialSignatureScheme])
      (by
        simp only [evalConst, trivialSignatureScheme, ProbComp.eval_pure]
        exact (PMF.map_const (BitString.uniformList 1)
          (([] : List Bool), ([] : List Bool))).symm) invId
  obtain ⟨kG, sG, tP, sP, cPr, dPr, cPo, dPo, _, _, _, _, hsucc⟩ :=
    succWithin_inversionGame_sigKeyFunction_of_control S evaluate (fun n => c * (n + 1) ^ d + n + 1)
      (fun k => c * ((encUnary k).length + 1) ^ d) (fun _ => by omega) hsupp hlaw heval
      (by polytime) hS mapRes hctrl
  have hpolyB := polynomiallyBounded_sigToOwfControlProfile kG sG tP sP cPr dPr cPo dPo hB₀
  have hctrlLift :=
    exists_controlProfile_sigToOwfForgerBody trivialSignatureScheme hevalConst hsched
  have hbodyMem :=
    ProbComp.eval (sigToOwfForgerBody trivialSignatureScheme evalConst sched invId 0 [])
  have _ :
      (sigToOwfControlProfile kG sG tP sP cPr dPr cPo dPo B₀).tapes = tP + (B₀.tapes + kG) + 2 :=
    rfl
  have _ : (dyadicSize (1 + 1) : ℝ≥0) * (1 / 16 : ℝ≥0) < 1 := by
    have hle : dyadicSize 2 ≤ 4 := dyadicSize_two_mul_le (n := 1) (by decide)
    have hcast : (dyadicSize 2 : ℝ≥0) ≤ 4 := by exact_mod_cast hle
    calc (dyadicSize (1 + 1) : ℝ≥0) * (1 / 16 : ℝ≥0)
        ≤ 4 * (1 / 16 : ℝ≥0) := mul_le_mul_of_nonneg_right hcast zero_le
      _ < 1 := by norm_num
  have _ := heq0
  have _ := hpolyB
  have _ := hctrlLift
  have _ := hsucc
  have _ := hbodyMem
  exact ⟨oneWay_sigKeyFunction_of_controlWithin S c d evaluate heval hsupp hlaw hS mapRes hctrl
    hneg, oneWayOn_of_controlWithin hf hconcF hnegF,
    oneWay_of_controlWithin hf hconcPlain hnegF⟩

example {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {T : ℕ → ℕ → ℕ} {clock : ℕ → List Bool → ℕ} {A : Forger}
    (hA : ComputesOracleInTime (encProd encBits encBits) T A)
    (hclock : ComputableInPolyTime (fun p : ℕ × List Bool => clock p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hle : ∀ n y j pk sk, j < 2 * n →
      (pk, sk) ∈ (ProbComp.eval (lamportSimKeys f n j y)).support →
      T n pk.length ≤ clock n y)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun adv n => ProbComp.eval (inversionGameOn f (fun m w => decide (w.length = m)) adv n))
      WithinInversionControl ε)
    (hregime : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile → ε 3 B ≤ 1 / 16) :
    Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame A 3)) < 1 := by
  obtain ⟨_, _, _, k, Control, hfin, machine, _⟩ :=
    (isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp isOraclePPT_lamportZeroForger)
  let _ := hfin
  have _ := lamportClockedInverter f hf machine 3 10 []
  have _ : IsPPTOn (encProd (encProd encUnary encUnary) encBits) encBits
      (fun p : (ℕ × ℕ) × List Bool => lamportClockedInverter f hf machine p.1.1 p.1.2 p.2) :=
    isPPTOn_lamportClockedInverter hf machine
  have _ := exists_computesInTimeOn_lamportClockedInverter hf machine
  have _ := exists_lamportUniformInverter_of_computesOracleInTime hf
    (valid := fun m w => decide (w.length = m)) (fun _ _ h => by simp only [h, decide_true])
    hA hclock hle
  obtain ⟨prof, hprof, hbound⟩ := succProbability_eufOneTimeGame_lamport_le_of_controlWithin hf
    (fun _ _ h => by simp only [h, decide_true]) hconc hA hclock hle
  have hmul : (4 * 3 : ℝ≥0) * ε 3 prof < 1 := by
    calc (4 * 3 : ℝ≥0) * ε 3 prof ≤ 12 * (1 / 16 : ℝ≥0) :=
          mul_le_mul' (by norm_num) (hregime prof hprof)
      _ < 1 := by norm_num
  exact (hbound 3).trans_lt (dyadicSize_two_mul_mul_lt_one (by decide : 1 ≤ 3) hmul)

example :
    ¬ (lamportScheme id .id').EUFCMA ∧
    ¬ (lamportScheme (List.map Bool.not) (by polytime)).EUFCMA ∧
    (lamportSigLen 2 = 10) := by
  have hnot_ppt : ComputableInPolyTime (List.map Bool.not) encBits encBits := by polytime
  have hzero0 : ProbComp.eval ((lamportScheme id .id').eufOneTimeGame lamportZeroForger 0) =
      PMF.pure true := eval_eufOneTimeGame_lamportZeroForger_zero (f := id) .id'
  have hzeroRef : ¬ Game.SuccWithin
      (fun A n => ProbComp.eval ((lamportScheme id .id').eufOneTimeGame A n))
      Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
    not_succWithin_eufOneTimeGame_lamport_at_zero .id' (withinAllQueries_lamportZeroForger 0)
      (by norm_num)
  let invNot : ℕ → List Bool → List Bool := fun _ y => y.map Bool.not
  have hinvNot_ppt : ComputableInPolyTime (fun p : ℕ × List Bool => invNot p.1 p.2)
      (encProd encUnary encBits) encBits := by
    dsimp only [invNot]; polytime
  have _ := withinAllQueries_lamportRightInverseForger invNot 2
  have _ : IsOraclePPT (encProd encBits encBits) (lamportRightInverseForger invNot) :=
    isOraclePPT_lamportRightInverseForger hinvNot_ppt
  have hrinv_eq := eval_eufOneTimeGame_lamportRightInverseForger_eq_one hnot_ppt invNot 2
    (fun x hx => by
      simp [invNot, hx, List.map_map, Function.comp_def, Bool.not_not])
  have hrinvRef : ¬ Game.SuccWithin
      (fun A m => ProbComp.eval ((lamportScheme (List.map Bool.not) hnot_ppt).eufOneTimeGame A m))
      Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
    not_succWithin_eufOneTimeGame_lamport_of_rightInverse hnot_ppt invNot
      (withinAllQueries_lamportRightInverseForger invNot 2)
      (fun x hx => by simp [invNot, hx, List.map_map, Function.comp_def, Bool.not_not])
      (by norm_num)
  have _ : IsOraclePPT (encProd encBits encBits) lamportTwoQueryForger :=
    isOraclePPT_lamportTwoQueryForger
  have htwo_eq := eval_eufCmaGame_lamportTwoQueryForger_eq_one (f := id) .id' (n := 2) (by decide)
  have htwoRef : ¬ Game.SuccWithin
      (fun A m => ProbComp.eval ((lamportScheme id .id').eufCmaGame A m))
      Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
    not_succWithin_eufCmaGame_lamport .id' (by decide) (withinAllQueries_lamportTwoQueryForger 2)
      (by norm_num)
  have hmal := frames_dropLast_append_true_of_ne_nil (l := [[false], [true, false]]) (by simp)
  have _ : IsOraclePPT (encProd encBits encBits) lamportMalleableForger :=
    isOraclePPT_lamportMalleableForger
  have hsuf_eq := eval_oneTimeSufCmaExperiment_lamportMalleableForger_eq_one
    (f := List.map Bool.not) hnot_ppt (n := 1) (by decide)
  have hsufRef : ¬ Game.SuccWithin (fun (A : Forger) m => ProbComp.eval
      (((lamportScheme (List.map Bool.not) hnot_ppt).toScheme m).oneTimeSufCmaExperiment
        (A.toTyped m))) Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
    not_succWithin_oneTimeSufCmaExperiment_lamport hnot_ppt (by decide)
      (withinAllQueries_lamportMalleableForger 1) (by norm_num)
  have _ := hzero0
  have _ := hzeroRef
  have _ := hrinv_eq
  have _ := hrinvRef
  have _ := htwo_eq
  have _ := htwoRef
  have _ := hmal
  have _ := hsuf_eq
  have _ := hsufRef
  exact ⟨not_eufCMA_lamport .id', not_eufCMA_lamport hnot_ppt, rfl⟩

end CslibFrontierTests.Crypto.Signature
