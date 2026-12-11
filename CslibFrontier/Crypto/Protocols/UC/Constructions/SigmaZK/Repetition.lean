/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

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

/-- Private structured view of the parallel-repetition simulator word input
`(secParam, stmt, chals)`. -/
private structure RepSimIn where
  /-- Security parameter `κ` (unary `encUnary`). -/
  secParam : ℕ
  /-- Encoded statement word (`encBits`). -/
  stmt : List Bool
  /-- Encoded challenge list word (`encBits`). -/
  chals : List Bool

/-- Bit-for-bit encoding of `RepSimIn` matching `SigmaProtocol.encSimulatorWordInput encUnary`:
framed unary `secParam`, framed `encBits` `stmt`, then `encBits` `chals`. -/
private enc_structure encRepSimIn : RepSimIn where
  secParam : encUnary,
  stmt : encBits,
  chals : encBits

/-- Private structured view of the parallel-repetition verifier word input
`(secParam, stmt, commits, chals, resps)`. -/
private structure RepVerIn where
  /-- Security parameter `κ` (unary `encUnary`). -/
  secParam : ℕ
  /-- Encoded statement word (`encBits`). -/
  stmt : List Bool
  /-- Encoded commitment list word (`encBits`). -/
  commits : List Bool
  /-- Encoded challenge list word (`encBits`). -/
  chals : List Bool
  /-- Encoded response list word (`encBits`). -/
  resps : List Bool

/-- Bit-for-bit encoding of `RepVerIn` matching the 5-slot nested `encProd` verifier word input:
framed unary `secParam`, then framed `encBits` `stmt`, `commits`, `chals`, and unframed `resps`. -/
private enc_structure encRepVerIn : RepVerIn where
  secParam : encUnary,
  stmt : encBits,
  commits : encBits,
  chals : encBits,
  resps : encBits

private def listRepSimWord (e₀Word : List Bool)
    (prog : ℕ × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (input : RepSimIn) : ProbComp (List Bool × List Bool) :=
  let es := frames input.chals
  (fun tzs =>
    (encList encBits (tzs.map Prod.fst), encList encBits ((tzs.take es.length).map Prod.snd))) <$>
    ((es ++ List.replicate (input.secParam + 1 - es.length) e₀Word).take
      (input.secParam + 1)).mapM fun eWord => prog (input.secParam, input.stmt, eWord)

private theorem listRepetition_efficientVerifier {W X T E Z : Type} (P : SigmaProtocol W X T E Z)
    {encX : X ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (hver : SigmaProtocol.EfficientVerifier (fun _ : ℕ => P)
      (sigmaZKEncoding encX encT encE encZ)) :
    SigmaProtocol.EfficientVerifier (fun κ => listRepetition P (κ + 1))
      (sigmaZKEncoding encX (encList encT) (encList encE) (encList encZ)) := by
  obtain ⟨f, hf, hreal⟩ := hver
  simp only [SigmaProtocol.VerifierRealizedBy] at hreal
  let fStruct : RepVerIn → Bool := fun p =>
    let ts := frames p.commits
    let es := frames p.chals
    let zs := frames p.resps
    decide (ts.length = p.secParam + 1 ∧ es.length = p.secParam + 1 ∧ zs.length = p.secParam + 1) &&
      ((ts.zip (es.zip zs)).all fun (t, e, z) => f (p.secParam, p.stmt, t, e, z))
  have hcheck : ComputableInPolyTime
      (fun q : RepVerIn × (List Bool × List Bool × List Bool) =>
        let (p, t, e, z) := q
        f (p.secParam, p.stmt, t, e, z))
      (encProd encRepVerIn (encProd encBits (encProd encBits encBits))) encBool :=
    (hf.comp (encIn := encProd encRepVerIn (encProd encBits (encProd encBits encBits)))
      (g := fun (p, t, e, z) => (p.secParam, p.stmt, t, e, z))
      (by realize_ppt)).of_enc_eq fun ⟨_, _, _, _⟩ => rfl
  have hall : ComputableInPolyTime
      (fun p : RepVerIn =>
        ((frames p.commits).zip ((frames p.chals).zip (frames p.resps))).all
          fun (t, e, z) => f (p.secParam, p.stmt, t, e, z))
      encRepVerIn encBool :=
    ComputableInPolyTime.allWith hcheck .id' (by realize_ppt)
  have hfStruct : ComputableInPolyTime fStruct encRepVerIn encBool := by realize_ppt [fStruct]
  refine ⟨fun (κ, x, ts, es, zs) => fStruct ⟨κ, x, ts, es, zs⟩,
    hfStruct.comp (.of_eq (encOut := encRepVerIn) fun (_, _, _, _, _) => rfl),
    fun κ x ts es zs => ?_⟩
  simp only [fStruct, listRepetition, frames_encList, List.length_map, List.zip_map,
    List.all_map, Function.comp_def, Prod.map_fst, Prod.map_snd, hreal]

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
  refine SigmaProtocol.Simulator.IsPPT.of_word
    (program := fun (κ, x, es) => listRepSimWord (encE e₀) prog ⟨κ, x, es⟩) ?_ fun κ x es => ?_
  · have hstruct : IsPPTOn encRepSimIn (encProd encBits encBits)
        (listRepSimWord (encE e₀) prog) := by
      have _ := IsPPTOn.mapMWith
        (input := encRepSimIn) (element := encBits) (output := encProd encBits encBits)
        (program := fun p eWord => prog (p.secParam, p.stmt, eWord)) (by realize_ppt)
        (list := fun p : RepSimIn =>
          (frames p.chals ++ List.replicate (p.secParam + 1 - (frames p.chals).length) (encE e₀))
            |>.take (p.secParam + 1)) (by realize_ppt)
      realize_ppt [listRepSimWord]
    exact hstruct.preprocess (.of_eq (encOut := encRepSimIn) fun (_, _, _) => rfl)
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
  sampleChallenge := by realize_ppt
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
    hsec negligible_zero
    ((negligible_geometric
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < Fintype.card E)))).shift 1)

end Cslib.Crypto.Protocols.UC

end
