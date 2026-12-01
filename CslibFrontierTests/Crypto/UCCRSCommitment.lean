/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security
import CslibFrontier.Probability.PMF.Bind
import CslibFrontierTests.Crypto.UCCRS

/-!
# Concrete Behavioral Tests for CRS-Hybrid Dual-Mode DDH Commitment

Concrete behavioral regression tests over the Schnorr group `UCCRS.d23` of order `11` in
`(ZMod 23)ˣ` (`UCCRS.constD23`) exercising the corrupt-receiver (`C = {1}`) honest-committer
execution path accompanying
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security` (#8377):

* `corruptReceiverCommitOpenEnv b` instructs honest committer `0` to commit to `b`, reads the
  commitment, reads the CRS via corrupted receiver `1`, opens `0`, checks `dualModeVerify`
  against `1`'s CRS, and returns `o.bit` on verified success or `!b` on any missing reply or
  verification failure. Thus `PMF.pure true` (`b = true`) and `PMF.pure false` (`b = false`)
  both genuinely distinguish verified openings from aborts or verification failures.
* `auxBitCommitOpenEnv` reads the target bit `z.headD false` from the auxiliary input `z`,
  verifying live auxiliary-input forwarding on both `[true]` and `[false]` and confirming that
  sampling `z` from `bitAuxDraw` yields `true` and `false` each with probability `2⁻¹`.
-/

namespace CslibFrontierTests.Crypto.UCCRSCommitment

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open CslibFrontierTests.Crypto.UCCRS (d23 constD23)
open scoped ENNReal

/-! ### Auxiliary-input sampler and committing-and-opening environments -/

/-- Non-trivial 1-bit auxiliary-input sampler drawing `[false]` or `[true]` uniformly. -/
private noncomputable def bitAuxDraw : ℕ → ProbComp (List Bool) :=
  fun _ => (fun b => [b]) <$> ProbComp.uniform Bool

/-- Corrupt-receiver (`C = {1}`) environment that has honest committer `0` commit to `b`, reads the
commitment from the channel and the CRS via corrupted party `1`, instructs `0` to open, checks
`dualModeVerify` under `1`'s CRS, and returns `o.bit` on verified success or `!b` on any missing
reply or failed verification. -/
private def corruptReceiverCommitOpenEnv (b : Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR) := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) (.commit b)
  let rCom ← queryAdv (.inr (.inl .readCommit))
  let rCRS ← queryAdv (.inr (.inr (.inl (1, ()))))
  let _ ← queryParty (0 : Fin 2) .openCom
  let rOpen ← queryAdv (.inr (.inl .readOpen))
  match rCom, rCRS, rOpen with
  | .inr (.inl (.commitMsg (some c))), .inr (.inr (.inl (some crs))),
      .inr (.inl (.openMsg (some o))) =>
    if dualModeVerify schnorrGroups d23 crs c o then return o.bit else return !b
  | _, _, _ => return !b

/-- Auxiliary-input-dependent `C = {1}` environment committing to `z.headD false`. -/
private def auxBitCommitOpenEnv :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR) := fun κ z =>
  corruptReceiverCommitOpenEnv (z.headD false) κ z

/-- Real execution of `corruptReceiverCommitOpenEnv b` (`C = {1}`) outputs `b` with probability `1`
for every `κ` and `z`. Because both failure branches return `!b`, neither `b = true` nor
`b = false` can pass via an abort or failed verification. -/
private theorem eval_exec_corruptReceiverCommitOpenEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (crsCommitProtocol schnorrGroups constD23) (dummyAdversary 2 _ _) {1}
      (corruptReceiverCommitOpenEnv b) κ z).eval = PMF.pure b := by
  rw [exec_dummyAdversary, eval_exec_crsCommitProtocol_eq_fixedCRS]
  suffices h : ∀ crs ∈ (crsSample schnorrGroups constD23 κ).eval.support,
      ((fixedCRSMachine schnorrGroups (constD23 κ) crs κ {1}).run
        (corruptReceiverCommitOpenEnv b κ z)).eval = PMF.pure b by
    rw [PMF.bind_congr_on_support _ _ _ h, PMF.bind_const]
  intro crs hcrs
  simp only [crsSample, constD23, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, schnorrGroups.smul_encode] at hcrs
  rcases hcrs with ⟨x, _, s, _, t, _, rfl⟩
  let crs₀ := crsOfExponents schnorrGroups d23 x s t
  have hclamp : clampCRS (elemLenBound schnorrGroups d23) crs₀ = crs₀ :=
    clampCRS_crsOfExponents schnorrGroups d23 x s t
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (.idle, .waiting) (ProbComp.eval_pure _)]
  dsimp only [corruptReceiverCommitOpenEnv]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  dsimp only [fixedCRSMachine, fixedCRSMachineWith, constD23, StateT.run]
  simp only [h0, ↓reduceIte, Machine.closeEval_bind, Machine.closeEval_sample,
    Machine.closeEval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.bind_const (schnorrGroups.sampleExp κ d23).eval (PMF.pure b)]
  refine congrArg _ (funext fun r => ?_)
  have hr' : r % schnorrGroups.order d23 < schnorrGroups.order d23 := Nat.mod_lt r (NeZero.pos _)
  have hlen := length_dualModeCommit_le schnorrGroups d23 x s t b (r % schnorrGroups.order d23)
  have hc1 := clampWord_of_le hlen.1
  have hc2 := clampWord_of_le hlen.2
  have hrmod : (r % schnorrGroups.order d23) % schnorrGroups.order d23 =
      r % schnorrGroups.order d23 := Nat.mod_eq_of_lt hr'
  have hver := dualModeVerify_dualModeCommit schnorrGroups d23 crs₀ b hr'
  simp only [crs₀, crsOfExponents] at hclamp hc1 hc2 hver
  simp only [queryAdv, queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, h0, h1, hclamp, hc1, hc2, hrmod, hver, ↓reduceIte,
    Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]

/-- Behavioral witnesses: `corruptReceiverCommitOpenEnv` returns `PMF.pure true` on `true` and
`PMF.pure false` on `false` (distinct from `!b` failure branches), and `auxBitCommitOpenEnv`
forwards `z.headD false` on `[true]`, `[false]`, and the uniform `bitAuxDraw` mixture. -/
example (κ : ℕ) (z : List Bool) :
    (exec (crsCommitProtocol schnorrGroups constD23) (dummyAdversary 2 _ _) {1}
        (corruptReceiverCommitOpenEnv true) κ z).eval = PMF.pure true ∧
      (exec (crsCommitProtocol schnorrGroups constD23) (dummyAdversary 2 _ _) {1}
        (corruptReceiverCommitOpenEnv false) κ z).eval = PMF.pure false ∧
      (exec (crsCommitProtocol schnorrGroups constD23) (dummyAdversary 2 _ _) {1}
        auxBitCommitOpenEnv κ [true]).eval = PMF.pure true ∧
      (exec (crsCommitProtocol schnorrGroups constD23) (dummyAdversary 2 _ _) {1}
        auxBitCommitOpenEnv κ [false]).eval = PMF.pure false ∧
      ((bitAuxDraw κ).eval.bind fun z' =>
        (exec (crsCommitProtocol schnorrGroups constD23) (dummyAdversary 2 _ _) {1}
          auxBitCommitOpenEnv κ z').eval) true = (2 : ENNReal)⁻¹ ∧
      ((bitAuxDraw κ).eval.bind fun z' =>
        (exec (crsCommitProtocol schnorrGroups constD23) (dummyAdversary 2 _ _) {1}
          auxBitCommitOpenEnv κ z').eval) false = (2 : ENNReal)⁻¹ := by
  have haux : ∀ z', (exec (crsCommitProtocol schnorrGroups constD23) (dummyAdversary 2 _ _) {1}
      auxBitCommitOpenEnv κ z').eval = PMF.pure (z'.headD false) := fun z' =>
    eval_exec_corruptReceiverCommitOpenEnv (z'.headD false) κ z'
  refine ⟨eval_exec_corruptReceiverCommitOpenEnv true κ z,
    eval_exec_corruptReceiverCommitOpenEnv false κ z,
    haux [true], haux [false], ?_, ?_⟩ <;>
  · simp only [haux, bitAuxDraw, ProbComp.eval_map, ProbComp.eval_uniform, PMF.bind_map,
      Function.comp_def, List.headD_cons, PMF.bind_pure, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat]

end CslibFrontierTests.Crypto.UCCRSCommitment
