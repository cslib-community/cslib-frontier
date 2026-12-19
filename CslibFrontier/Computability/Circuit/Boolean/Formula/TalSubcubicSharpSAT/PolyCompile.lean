/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO

import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.PolyCompile.Internal.PolyTimeCerts
import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.PolyCompile.Internal.StreamingStages
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Tactic.PolyTime

/-!
# Native `MultiTapeTM` polynomial-time and streaming complexity certificates for Tal `#FormulaSAT`

`ComputableInPolyTime` certificates for the canonical `FormulaToken → NnfTok` translator,
small-subformula canonicalizer, macro-tree decomposition, and integer conditional-expectation
chooser, together with native `ComputableInOWithOutput` bounds for `dedupSorted`,
`bruteForceWeighted`, `shrinkRound`, and `talFinalStage`.

Internal implementation helpers are organized into privately imported submodules under
`CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.PolyCompile.Internal`
(`PolyTimeCerts` and `StreamingStages`), while this module exposes the public front-end and
streaming certificates directly.

## Main results

* `pt_encDeMorgan_toks`, `pt_formulaTokensToNnf`, `pt_simplifyNnfToks`,
  `pt_talGuardBool`, `pt_buildMinNnfTable_talK`, `pt_leafCountToks`, `pt_talM`: native
  polynomial-time certificates for the front-end token and canonicalizer stages.
* `computableInO_bruteForceWeighted`, `computableInO_shrinkRound`,
  `computableInO_talFinalStage`: native `MultiTapeTM` streaming `ComputableInOWithOutput` bounds
  for the shrinking rounds and final stage.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.Circuits Cslib.Circuits.Formula Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Projecting `Formula.tokens` from `encDeMorganFormula` runs in polynomial time. -/
@[fun_prop]
theorem pt_encDeMorgan_toks :
    ComputableInPolyTime (fun x : Σ n, Formula signature n => x.2.tokens)
      encDeMorganFormula (encList encFormulaToken) :=
  (snd encUnary (encList encFormulaToken)).comp
    (sigmaView encUnary (encList encFormulaToken)
      (fun _ (F : Formula signature _) => F.tokens) fun _ _ => rfl)

/-- Polynomial-time certificate for `talM q` (`1 ≤ q`). -/
@[fun_prop]
theorem pt_talM (q : ℕ) (hq : 1 ≤ q) :
    ComputableInPolyTime (talM q) encUnary encUnary :=
  PolyCompile.Internal.pt_talM q hq

/-- Polynomial-time certificate for `formulaTokensToNnf`. -/
@[fun_prop]
theorem pt_formulaTokensToNnf :
    ComputableInPolyTime formulaTokensToNnf (encList encFormulaToken) encNnfToks :=
  PolyCompile.Internal.pt_formulaTokensToNnf

/-- Polynomial-time certificate for `leafCountToks`. -/
@[fun_prop]
theorem pt_leafCountToks : ComputableInPolyTime leafCountToks encNnfToks encUnary :=
  PolyCompile.Internal.pt_leafCountToks

/-- Polynomial-time certificate for `talGuardBool q`. -/
@[fun_prop]
theorem pt_talGuardBool (q : ℕ) :
    ComputableInPolyTime (talGuardBool q) encDeMorganFormula encBool := by
  have _ : ComputableInPolyTime (fun x : Σ n, Formula signature n => x.1)
      encDeMorganFormula encNat :=
    unary_to_binary.comp (sigmaFst encUnary fun n => encFormula (n := n))
  have _ : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => leafCountToks (formulaTokensToNnf x.2.tokens))
      encDeMorganFormula encNat :=
    unary_to_binary.comp (pt_leafCountToks.comp (pt_formulaTokensToNnf.comp pt_encDeMorgan_toks))
  polytime [talGuardBool]

/-- Polynomial-time certificate for `simplifyNnfToks`. -/
@[fun_prop]
theorem pt_simplifyNnfToks :
    ComputableInPolyTime simplifyNnfToks encNnfToks encNnfToks :=
  PolyCompile.Internal.pt_simplifyNnfToks

/-- Polynomial-time certificate for `buildMinNnfTable (2 * talK n) (n + 64)`. -/
@[fun_prop]
theorem pt_buildMinNnfTable_talK :
    ComputableInPolyTime (fun n : ℕ => buildMinNnfTable (2 * talK n) (n + 64))
      encUnary (encList encMinNnfEntry) :=
  PolyCompile.Internal.pt_buildMinNnfTable_talK

/-- Native `MultiTapeTM` streaming `ComputableInOWithOutput` bound for `bruteForceWeighted`. -/
theorem computableInO_bruteForceWeighted :
    ∃ d, ComputableInOWithOutput (fun p : ℕ × List WeightedNode => bruteForceWeighted p.1 p.2)
      (encProd encNat (encList encWeightedNode)) encNat
      (fun p => (encProd encNat (encList encWeightedNode) p).length +
        (p.1 + 1) * (p.2.length * 2 ^ p.1 + 1) *
          (p.1 + p.2.length.size +
            listMax (fun q => (encWeightedNode q).length) p.2 + 1) ^ d)
      (fun p => (encProd encNat (encList encWeightedNode) p).length +
        (p.2.length * 2 ^ p.1 + 1) *
          (p.1 + p.2.length.size +
            listMax (fun q => (encWeightedNode q).length) p.2 + 1) ^ d) := by
  obtain ⟨d, hbox⟩ := PolyCompile.Internal.computableInO_bruteForceWeighted_box
  refine ⟨d, hbox.weaken (BigOLe.of_le fun p => ?_) (BigOLe.refl _)⟩
  dsimp only [linearPolyBox]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.1))) _

/-- Native `MultiTapeTM` streaming `ComputableInOWithOutput` bound for `shrinkRound`. -/
theorem computableInO_shrinkRound (q C_nat : ℕ) (hq : 1 ≤ q) :
    ∃ D, ComputableInOWithOutput (shrinkRound q C_nat) encRoundState encRoundState
      (fun st => (encRoundState st).length +
        (roundWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D)
      (fun st => (encRoundState st).length +
        (roundWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D) :=
  PolyCompile.Internal.computableInO_shrinkRound_box q C_nat hq

/-- Native `MultiTapeTM` streaming `ComputableInOWithOutput` bound for `talFinalStage`. -/
theorem computableInO_talFinalStage :
    ∃ D,
      ComputableInOWithOutput
      (fun p : FinalIn => talFinalStage p.m p.bKey p.state) encFinalIn encNat
      (fun p =>
        let L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
        let U_len := (talFinalUniq p.m p.bKey p.state).length
        let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
        (encFinalIn p).length + (L_len + U_len * 2 ^ p.m + 1) * (S + 1) ^ D)
      (fun p =>
        let L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
        let U_len := (talFinalUniq p.m p.bKey p.state).length
        let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
        (encFinalIn p).length + (L_len + U_len * 2 ^ p.m + 1) * (S + 1) ^ D) :=
  PolyCompile.Internal.computableInO_talFinalStage_box

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
