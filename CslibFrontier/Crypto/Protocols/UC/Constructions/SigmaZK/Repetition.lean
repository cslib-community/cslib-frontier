/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Strict-PPT Parallel-Repetition Lift for UC Sigma Zero-Knowledge

Lifts single-round polynomial-time / strict-PPT certificates for a fixed Sigma protocol `P`
(`SigmaProtocol.EfficientVerifier`, uniform challenge sampling, and
`SigmaProtocol.Simulator.IsPPT`) to `(κ + 1)`-fold parallel repetition
`listRepetitionParams R P sampleCommit` over unbounded `List` carriers, yielding uniform strict-PPT
`Computational.EmulatesOn` restricted to `SigmaZKAdversaryAdmissible` real adversaries (quantifier
order `∀ A ∃ S ∀ C ∀ Z ∀ draw`, with `S` independent of `C`; #8377 / #5293).

## Main results

* `Cslib.Crypto.Protocols.UC.listRepetitionParams_isPPT`: lifts base-round verifier,
  `sampleChallenge`, and simulator strict-PPT certificates to
  `(listRepetitionParams R P sampleCommit).IsPPT (listRepetitionSim e₀ simComp)`.
* `Cslib.Crypto.Protocols.UC.sigmaZK_listRepetition_emulatesOn_admissible`: uniform strict-PPT
  `Computational.EmulatesOn` for `(κ + 1)`-fold parallel repetition restricted to
  `SigmaZKAdversaryAdmissible` real adversaries.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private theorem all_zip_map_verify {W X T E Z : Type} (P : SigmaProtocol W X T E Z)
    {encX : X ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    {f : ℕ × List Bool × List Bool × List Bool × List Bool → Bool}
    (hreal : ∀ κ x t e z, f (κ, encX x, encT t, encE e, encZ z) = P.verify x t e z)
    (κ : ℕ) (x : X) :
    ∀ (ts : List T) (es : List E) (zs : List Z),
      ((ts.map encT).zip ((es.map encE).zip (zs.map encZ))).all
        (fun p => f (κ, encX x, p.1, p.2.1, p.2.2)) =
      (ts.zip (es.zip zs)).all fun (t, e, z) => P.verify x t e z
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | t :: ts, e :: es, z :: zs => by
    simp [all_zip_map_verify P hreal κ x ts es zs, hreal]

private theorem eval_mapM_map_eq {α β γ : Type} (f : α → ProbComp β) (g : β → γ)
    (f' : α → ProbComp γ) (hfg : ∀ a, (ProbComp.eval (f a)).map g = ProbComp.eval (f' a)) :
    ∀ xs : List α,
      (ProbComp.eval (xs.mapM f)).map (List.map g) = ProbComp.eval (xs.mapM f')
  | [] => by simp [pmf_norm]
  | a :: xs => by
    have ih := eval_mapM_map_eq f g f' hfg xs
    simp only [List.mapM_cons, pmf_norm, List.map_cons]
    rw [← hfg a, ← ih]
    simp only [pmf_norm]

private def listRepSimWord (e₀Word : List Bool)
    (prog : ℕ × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (input : ℕ × List Bool × List Bool) : ProbComp (List Bool × List Bool) :=
  let es := frames input.2.2
  (fun tzs =>
    (encList encBits (tzs.map Prod.fst), encList encBits ((tzs.take es.length).map Prod.snd))) <$>
    ((es ++ List.replicate (input.1 + 1 - es.length) e₀Word).take
      (input.1 + 1)).mapM fun eWord => prog (input.1, input.2.1, eWord)

private theorem listRepetition_efficientVerifier {W X T E Z : Type} (P : SigmaProtocol W X T E Z)
    {encX : X ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (hver : SigmaProtocol.EfficientVerifier (fun _ : ℕ => P)
      (sigmaZKEncoding encX encT encE encZ)) :
    SigmaProtocol.EfficientVerifier (fun κ => listRepetition P (κ + 1))
      (sigmaZKEncoding encX (encList encT) (encList encE) (encList encZ)) := by
  obtain ⟨f, hf, hreal⟩ := hver
  let eV := encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))
  let fList : ℕ × List Bool × List Bool × List Bool × List Bool → Bool := fun p =>
    let ts := frames p.2.2.1
    let es := frames p.2.2.2.1
    let zs := frames p.2.2.2.2
    decide (ts.length = p.1 + 1 ∧ es.length = p.1 + 1 ∧ zs.length = p.1 + 1) &&
      ((ts.zip (es.zip zs)).all fun (t, e, z) => f (p.1, p.2.1, t, e, z))
  have hlens : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
        decide ((frames p.2.2.1).length = p.1 + 1 ∧
          (frames p.2.2.2.1).length = p.1 + 1 ∧ (frames p.2.2.2.2).length = p.1 + 1))
      eV encBool := by unfold eV; fun_prop
  have hzip : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
        (frames p.2.2.1).zip ((frames p.2.2.2.1).zip (frames p.2.2.2.2)))
      eV (encList (encProd encBits (encProd encBits encBits))) := by unfold eV; fun_prop
  have hprep : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool × List Bool × List Bool) ×
          (List Bool × List Bool × List Bool) =>
        (q.1.1, q.1.2.1, q.2.1, q.2.2.1, q.2.2.2))
      (encProd eV (encProd encBits (encProd encBits encBits))) eV := by unfold eV; fun_prop
  have hall := ComputableInPolyTime.allWith (hf.comp hprep) .id' hzip
  refine ⟨fList, (ComputableInPolyTime.of_finite (encOut := encBool)
    fun b : Bool × Bool => b.1 && b.2).comp (hlens.prod hall), fun κ x ts es zs => ?_⟩
  simp only [fList, listRepetition, frames_encList, List.length_map,
    all_zip_map_verify P hreal κ x ts es zs]

private theorem listRepetition_simulator_isPPT {X T E Z : Type} (e₀ : E)
    (simComp : X → E → ProbComp (T × Z))
    {encX : X ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (hsim : SigmaProtocol.Simulator.IsPPT
      (sigmaZKEncoding encX encT encE encZ) (fun _ => simComp)) :
    SigmaProtocol.Simulator.IsPPT
      (sigmaZKEncoding encX (encList encT) (encList encE) (encList encZ))
      (listRepetitionSim e₀ simComp) := by
  obtain ⟨prog, hprog, hword⟩ := hsim.exists_word
  have hprog' :
      IsPPTOn (SigmaProtocol.encSimulatorWordInput encUnary) (encProd encBits encBits) prog :=
    hprog
  refine SigmaProtocol.Simulator.IsPPT.of_word
    (program := listRepSimWord (encE e₀) prog) ?_ fun κ x es => ?_
  · unfold listRepSimWord
    let eS := SigmaProtocol.encSimulatorWordInput encUnary
    have hpad : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          (frames p.2.2 ++ List.replicate (p.1 + 1 - (frames p.2.2).length) (encE e₀)).take
            (p.1 + 1))
        eS (encList encBits) := by
      unfold eS SigmaProtocol.encSimulatorWordInput; fun_prop
    have hprep : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × List Bool => (q.1.1, q.1.2.1, q.2))
        (encProd eS encBits) eS := by
      unfold eS SigmaProtocol.encSimulatorWordInput; fun_prop
    have hm := IsPPTOn.mapMWith (program := fun p eWord => prog (p.1, p.2.1, eWord))
      (hprog'.preprocess hprep) hpad
    have hpost : ComputableInPolyTime
        (fun r : (ℕ × List Bool × List Bool) × List (List Bool × List Bool) =>
          (encList encBits (r.2.map Prod.fst),
            encList encBits ((r.2.take (frames r.1.2.2).length).map Prod.snd)))
        (encProd eS (encList (encProd encBits encBits))) (encProd encBits encBits) := by
      unfold eS SigmaProtocol.encSimulatorWordInput; fun_prop
    exact hm.map_with hpost
  · unfold listRepetitionSim listRepSimWord
    simp only [frames_encList, List.length_map, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_map, PMF.map_bind, PMF.pure_map]
    rw [← List.map_replicate, ← List.map_append, ← List.map_take, List.mapM_map]
    have hlist := eval_mapM_map_eq (simComp x) (Prod.map encT encZ)
      (fun e => prog (κ, encX x, encE e)) (fun e => hword κ x e)
      ((es ++ List.replicate (κ + 1 - es.length) e₀).take (κ + 1))
    have hmap := congrArg (PMF.map fun pairs : List (List Bool × List Bool) =>
      (encList encBits (pairs.map Prod.fst),
        encList encBits ((pairs.take es.length).map Prod.snd))) hlist
    simp only [PMF.map_comp, Function.comp_def] at hmap
    refine (congrArg (PMF.map · _) (funext fun tzs => ?_)).trans hmap
    dsimp only [Prod.map_apply]
    rw [encList_eq_encList_bits_map encT, encList_eq_encList_bits_map encZ]
    simp [List.map_take, List.map_map, Function.comp_def]

/-- Lift single-round polynomial-time / strict-PPT certificates for a fixed Sigma protocol `P`
(`SigmaProtocol.EfficientVerifier`, uniform challenge sampling, and
`SigmaProtocol.Simulator.IsPPT`) to `(listRepetitionParams R P sampleCommit).IsPPT` over `encList`
carriers (#8377, #5293). -/
theorem listRepetitionParams_isPPT {W X T E Z : Type} [Fintype E] [Nonempty E]
    {R : W → X → Prop} (P : SigmaProtocol W X T E Z)
    (e₀ : E) (sampleCommit : W → X → ProbComp (T × P.State))
    (simComp : X → E → ProbComp (T × Z))
    {encX : X ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (hver : SigmaProtocol.EfficientVerifier (fun _ : ℕ => P)
      (sigmaZKEncoding encX encT encE encZ))
    (hch : IsPPTOn encUnary encE fun _ => ProbComp.uniform E)
    (hsim : SigmaProtocol.Simulator.IsPPT
      (sigmaZKEncoding encX encT encE encZ) (fun _ => simComp)) :
    (listRepetitionParams R P sampleCommit).IsPPT (listRepetitionSim e₀ simComp)
      encX (encList encT) (encList encE) (encList encZ) where
  verify := listRepetition_efficientVerifier P hver
  sampleChallenge := hch.replicate (by fun_prop : ComputableInPolyTime (· + 1) encUnary encUnary)
  sim := listRepetition_simulator_isPPT e₀ simComp hsim

/-- Uniform strict-PPT `Computational.EmulatesOn` of `(fzkMembership R).toProtocol` by
`(κ + 1)`-fold parallel repetition `listRepetitionParams R P sampleCommit`, restricted to
`SigmaZKAdversaryAdmissible` real adversaries (quantifier order `∀ A ∃ S ∀ C ∀ Z ∀ draw`, with
`S = compSim (sigmaZKSim _ (listRepetitionSim (Classical.arbitrary E) simComp)) A` independent
of `C`).

Library construction (not the cited theorem, which is stated in another model): applies to any fixed
2-special-sound, perfect-special-HVZK Sigma protocol `P` with `2 ≤ Fintype.card E` and
fair-coin-PPT uniform challenges over `E`. Same scope caveats as `sigmaZK_emulatesOn_admissible`
(pull-based local ports, uniform strict PPT, language-membership `fzkMembership` without witness
extraction, built-in authenticated `0 → 1` channel, ideal `fcomVal 1 (List E)`, weak emulation with
honest-run completeness proved separately in `eval_exec_sigmaZKHonestEnv_listRepetition`, and
`SigmaZKAdversaryAdmissible`; #5293, #8377). -/
theorem sigmaZK_listRepetition_emulatesOn_admissible {W X T E Z AdvQ AdvR : Type}
    [Nonempty W] [Fintype E] [Nonempty E] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (hcard : 2 ≤ Fintype.card E)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (simComp : X → E → ProbComp (T × Z))
    {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    (hver : SigmaProtocol.EfficientVerifier (fun _ : ℕ => P)
      (sigmaZKEncoding encX encT encE encZ))
    (hch : IsPPTOn encUnary encE fun _ => ProbComp.uniform E)
    (hsimPPT : SigmaProtocol.Simulator.IsPPT
      (sigmaZKEncoding encX encT encE encZ) (fun _ => simComp))
    (hcom : P.CommitRealizedBy sampleCommit)
    {extract : X → T → E → Z → E → Z → W} (hsound : P.SpecialSoundness R extract)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = simulate x e) :
    Computational.EmulatesOn (zkPartyPort decX decW) control
      (sigmaZKSourceProfile decX decW (Decoder.list decT) (Decoder.list decE) (Decoder.list decZ)
        control)
      (sigmaZKTargetProfile decX decW AdvQ AdvR)
      (sigmaZKProtocol (listRepetitionParams R P sampleCommit))
      (fzkMembership R).toProtocol := by
  let e₀ : E := Classical.arbitrary E
  have hsec := sigmaZKSecurity_listRepetition P e₀ sampleCommit simComp hcom hsound hhvzk hsim
  exact sigmaZK_emulatesOn_admissible (listRepetitionParams R P sampleCommit)
    decX decW (Decoder.list decT) (Decoder.list decE) (Decoder.list decZ) control
    (listRepetitionParams_isPPT P e₀ sampleCommit simComp hver hch hsimPPT)
    hsec negligible_zero (negligible_inv_card_pow_succ E hcard)

end Cslib.Crypto.Protocols.UC

end
