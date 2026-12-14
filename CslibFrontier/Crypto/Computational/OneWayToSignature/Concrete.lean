/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.OneWayToSignature
public import CslibFrontier.Crypto.Computational.Signature.Bridge
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Realization.OpenOracleSimulation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security, finite-control reductions, and query boundaries for OWF–signature reductions

Complements `CslibFrontier.Crypto.Computational.OneWayToSignature` ([BonehShoup2023], Section 14.1,
pp. 584–585) with concrete resource-indexed security results in both directions and sharp
boundary refutations for Lamport's one-time signature scheme `lamportScheme`:

1. **Finite-control OWF inversion (`WithinInversionControl`) and asymptotic recovery
   (`oneWayOn_of_controlWithin`, `oneWay_of_controlWithin`)**: concrete finite-control
   `ControlTime.WithinControlProfile` admissibility over `ControlProfile` (`#5285`) recovering
   `OneWayOn` and `OneWay` from error surfaces negligible along every polynomially bounded profile.
2. **Concrete `SignatureScheme → OneWay` reduction (`sigKeyFunction`, `sigToOwfForgerBody`,
   `sigToOwfForger`)**: exposes the reindexed key-generation function and zero-query forger
   construction from `SignatureScheme.OneTimeEUFCMA.exists_oneWay`, establishes zero signing queries
   (`WithinAllQueries n 0`), equality between `S.eufCmaGame` and `S.eufOneTimeGame` on zero-query
   forgers (`eval_eufCmaGame_eq_eufOneTimeGame_of_zeroQueries`), the pointwise concrete loss bound
   `succProbability_inversionGame_sigKeyFunction_le`, adversary-independent finite-control overhead
   `exists_controlProfile_sigToOwfForgerBody`, and concrete/asymptotic `Game.SuccWithin` transfers
   (`succWithin_inversionGame_sigKeyFunction_of_control`, `oneWay_sigKeyFunction_of_controlWithin`).
3. **Concrete machine-backed Lamport reduction (`lamportClockedInverter`)**: for any
   `ComputableInPolyTime f` and any finite-control halting oracle machine (`ComputesOracleInTime`),
   derives explicit machine-only runtime bounds (`exists_computesInTimeOn_lamportClockedInverter`),
   concrete finite-control `WithinInversionControl` realizations
   (`exists_lamportUniformInverter_of_computesOracleInTime`,
   `succProbability_eufOneTimeGame_lamport_le_of_controlWithin`), and `< 1` regime bounds for
   `dyadicSize (2 * n)` (`dyadicSize_two_mul_le`, `dyadicSize_two_mul_mul_lt_one`).
4. **Sharp concrete separations and attacks on `lamportScheme`**:
   * `lamportZeroForger` (`0` queries): wins `eufOneTimeGame` at `n = 0` with probability `1`.
   * `lamportRightInverseForger` (`0` queries): breaks `lamportScheme f` with probability `1`
     whenever `f` has an efficient length-preserving right inverse on `{0,1}ⁿ`.
   * `lamportTwoQueryForger` (`2` queries): breaks `eufCmaGame` for **every** `f` at every
     `n ≥ 2` with probability `1`, giving concrete `Game.SuccWithin` refutations even at `q = 2`
     queries and asymptotic `¬ EUFCMA` (`not_eufCMA_lamport`).
   * `lamportMalleableForger` (`1` query): exploits non-canonical framing tails of `frames` to win
     `(lamportScheme f hf).toScheme n |>.oneTimeSufCmaExperiment` for **every** `f` and `n ≥ 1`
     with probability `1`, refuting concrete one-time strong unforgeability while `OneTimeEUFCMA`
     holds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 8.11.1 (Definition 8.6, p. 336), Section 13.1 (Attack Game 13.1, pp. 529–530),
  Section 14.1 (pp. 584–585).
-/

public section

namespace Cslib.Crypto

open Filter Probability _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped NNReal ENNReal

/-! ### 1. Finite-control OWF inversion and asymptotic recovery -/

/-- Finite-control admissibility for uniform OWF `Inverter`s (`#5285`): runs within
`ControlProfile B` on the encoded `(n, y)` input pair. -/
abbrev WithinInversionControl (n : ℕ) (B : ControlTime.ControlProfile) (adversary : Inverter) :
    Prop :=
  ControlTime.WithinControlProfile (encProd encUnary encBits) encBits n B fun p =>
    adversary p.1 p.2

/-- Recover asymptotic `OneWayOn f valid` from concrete finite-control `WithinInversionControl`
bounds whose error surface is negligible along every polynomially bounded step profile. -/
theorem oneWayOn_of_controlWithin {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGameOn f valid adv n))
      WithinInversionControl ε)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => ε n B) :
    OneWayOn f valid := by
  refine OneWayOn.of_negligible hf fun adversary hadv => ?_
  obtain ⟨B, hB, hw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hadv.on
  exact negligible_of_le (hneg B hB) fun n => hconc n B adversary (hw n)

/-- Recover asymptotic `OneWay f` from concrete finite-control `WithinInversionControl` bounds on
`inversionGame` whose error surface is negligible along every polynomially bounded profile. -/
theorem oneWay_of_controlWithin {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
      WithinInversionControl ε)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => ε n B) :
    OneWay f := by
  refine OneWay.of_inversion_negligible hf fun adversary hadv => ?_
  obtain ⟨B, hB, hw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hadv.on
  exact negligible_of_le (hneg B hB) fun n => hconc n B adversary (hw n)

/-! ### 2. Concrete `SignatureScheme → OneWay` reduction and finite-control transfer -/

/-- Reindexed public-key function induced by a seeded key-generation evaluator `evaluate` along
parameter schedule `schedule`, pairing `n := GeneratorReindex.parameter schedule seed.length`
in unary with `(evaluate n seed).1`. -/
@[expose] def sigKeyFunction (evaluate : ℕ → List Bool → List Bool × List Bool)
    (schedule : ℕ → ℕ) (seed : List Bool) : List Bool :=
  let n := GeneratorReindex.parameter schedule seed.length
  encProd encUnary encBits (n, (evaluate n seed).1)

/-- `sigKeyFunction` is deterministic polynomial time whenever `evaluate` and `schedule` are. -/
@[program_certificate]
theorem computableInPolyTime_sigKeyFunction
    {evaluate : ℕ → List Bool → List Bool × List Bool} {schedule : ℕ → ℕ}
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hsched : ComputableInPolyTime schedule encUnary encUnary) :
    ComputableInPolyTime (sigKeyFunction evaluate schedule) encBits encBits := by
  have _ := GeneratorReindex.isPolyTime_parameter hsched ComputableInPolyTime.length_bits
  realize_ppt [sigKeyFunction]

/-- Closed zero-query forger body mapping an OWF `Inverter` against `sigKeyFunction` to a
signature candidate for `S`: samples `size ← sampleDyadicIndex (schedule (n + 1))`, invokes
`adversary size (encProd encUnary encBits (n, pk))` to obtain a candidate seed `cand`, and signs
`0^(param cand.length)` using `(evaluate (param cand.length) cand).2`. -/
@[expose] noncomputable def sigToOwfForgerBody (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (adversary : Inverter) (n : ℕ) (pk : List Bool) : ProbComp (List Bool × List Bool) := do
  let size ← ProbComp.sampleDyadicIndex (schedule (n + 1))
  let cand ← adversary size (encProd encUnary encBits (n, pk))
  let m := GeneratorReindex.parameter schedule cand.length
  let msg := List.replicate m false
  let sig ← S.sign (evaluate m cand).2 msg
  return (msg, sig)

/-- Oracle-level zero-query `Forger` obtained from `sigToOwfForgerBody`. -/
@[expose] noncomputable def sigToOwfForger (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (adversary : Inverter) : Forger :=
  fun n pk => ProbOracleComp.sample (sigToOwfForgerBody S evaluate schedule adversary n pk)

/-- `sigToOwfForger` issues `0` external signing queries at every `(n, pk)`. -/
theorem withinAllQueries_sigToOwfForger (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (adversary : Inverter) (n : ℕ) :
    Game.WithinAllQueries n 0 (sigToOwfForger S evaluate schedule adversary) :=
  fun _ => ProbOracleComp.IsQueryBounded.sample _

private theorem eval_run_interpret_signing_eq_of_zeroQueries (S : SignatureScheme) {α : Type}
    (n : ℕ) (sk : List Bool) (prog : FunctionOracleComp Unit α) (s : List (List Bool))
    (h0 : prog.IsQueryBounded 0) :
    ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (S.signingOracle n sk)) prog).run s) =
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (S.oneTimeSigningOracle n sk)) prog).run s) := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure _ => rfl
  | lift_bind q cont ih =>
    cases q with
    | inl k =>
      exact congrArg (PMF.bind _)
        (funext fun r => ih r s ((OracleComp.IsCostBounded.liftBind_iff.mp h0).2 r))
    | inr req =>
      have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h0).1
      simp at hle

/-- On any `0`-query forger (`Game.WithinAllQueries n 0 F`), `S.eufCmaGame` and
`S.eufOneTimeGame` have identical output distributions. -/
theorem eval_eufCmaGame_eq_eufOneTimeGame_of_zeroQueries (S : SignatureScheme) {F : Forger}
    {n : ℕ} (h0 : Game.WithinAllQueries n 0 F) :
    ProbComp.eval (S.eufCmaGame F n) = ProbComp.eval (S.eufOneTimeGame F n) := by
  simp only [SignatureScheme.eufCmaGame, SignatureScheme.eufOneTimeGame,
    ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  rw [eval_run_interpret_signing_eq_of_zeroQueries S n keys.2 (F n keys.1) [] (h0 keys.1)]

/-- **Pointwise concrete loss bound for `sigKeyFunction`**: whenever `schedule` grows by at least
`1` per step and `evaluate (param size)` produces supported key pairs with exact keyGen
distribution at seed length `size`, `adversary`'s `size`-bit inversion probability is at most
`dyadicSize (schedule (param size + 1))` times `sigToOwfForger`'s forgery probability in
`S.eufOneTimeGame` (equivalently `S.eufCmaGame` via zero queries) at parameter `param size`. -/
theorem succProbability_inversionGame_sigKeyFunction_le (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (hge : ∀ k, k + 1 ≤ schedule k)
    (hsupp : ∀ k seed, evaluate k seed ∈ (ProbComp.eval (S.keyGen k)).support)
    {size : ℕ}
    (hlaw : ProbComp.eval (S.keyGen (GeneratorReindex.parameter schedule size)) =
      (BitString.uniformList size).map
        (evaluate (GeneratorReindex.parameter schedule size)))
    (adversary : Inverter) :
    Game.succProbability
        (ProbComp.eval (inversionGame (sigKeyFunction evaluate schedule) adversary size)) ≤
      (dyadicSize (schedule (GeneratorReindex.parameter schedule size + 1)) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (S.eufOneTimeGame (sigToOwfForger S evaluate schedule adversary)
            (GeneratorReindex.parameter schedule size))) := by
  set n := GeneratorReindex.parameter schedule size
  have hlt_dyadic : size < dyadicSize (schedule (n + 1)) :=
    (GeneratorReindex.lt_length_succ_parameter hge size).trans (lt_dyadicSize (schedule (n + 1)))
  let trial (idx : ℕ) : PMF Bool := do
    let keys ← ProbComp.eval (S.keyGen n)
    let cand ← ProbComp.eval (adversary idx (encProd encUnary encBits (n, keys.1)))
    let m := GeneratorReindex.parameter schedule cand.length
    (ProbComp.eval (S.sign (evaluate m cand).2 (List.replicate m false))).bind fun sig =>
      PMF.pure ((m == n) && S.verify keys.1 (List.replicate m false) sig)
  have hgame_eq :
      ProbComp.eval (S.eufOneTimeGame (sigToOwfForger S evaluate schedule adversary) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (schedule (n + 1))))).bind
        (fun idx => trial idx.val) := by
    simp only [pmf_norm, SignatureScheme.eufOneTimeGame, sigToOwfForger, sigToOwfForgerBody,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample,
      ProbComp.eval_sampleDyadicIndex, List.length_replicate, List.contains_nil, Bool.not_false,
      Bool.and_true]
    rw [PMF.bind_comm]
    dsimp only [trial]
    rfl
  have hstep1 :
      Game.succProbability
        (ProbComp.eval (inversionGame (sigKeyFunction evaluate schedule) adversary size)) ≤
      Game.succProbability (trial size) := by
    apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
    dsimp only [trial, inversionGame, inversionExperiment]
    rw [hlaw, PMF.monad_bind_eq_bind, PMF.bind_map]
    simp only [pmf_norm, BitString.eval_sampleList]
    refine PMF.bind_apply_mono_on_support _ true fun seed hseed => ?_
    have hseed_len : seed.length = size := BitString.length_of_mem_support_uniformList hseed
    have hf_seed : sigKeyFunction evaluate schedule seed =
        encProd encUnary encBits (n, (evaluate n seed).1) := by
      simp [sigKeyFunction, hseed_len, n]
    rw [hf_seed]
    refine PMF.bind_apply_mono_on_support _ true fun cand _ => ?_
    by_cases hwin :
        (sigKeyFunction evaluate schedule cand ==
          encProd encUnary encBits (n, (evaluate n seed).1)) = true
    · rw [hwin]
      have hinj := (encProd encUnary encBits).injective (beq_iff_eq.mp hwin)
      have hparam_cand : GeneratorReindex.parameter schedule cand.length = n :=
        congrArg Prod.fst hinj
      have hpk_cand : (evaluate n cand).1 = (evaluate n seed).1 :=
        hparam_cand ▸ congrArg Prod.snd hinj
      refine PMF.le_bind_apply_on_support _ fun sig hsig => ?_
      have hsig' : sig ∈ (ProbComp.eval (S.sign (evaluate n cand).2
          (List.replicate n false))).support := hparam_cand ▸ hsig
      have hver := S.verify_sign n (evaluate n cand) (hsupp n cand)
        (List.replicate n false) (by simp) sig hsig'
      simp [hparam_cand, hpk_cand ▸ hver]
    · rw [Bool.eq_false_iff.mpr hwin]
      simp
  clear_value trial
  refine hstep1.trans ?_
  rw [hgame_eq, Game.succProbability_uniform, Fintype.card_fin, mul_div_cancel₀ _
    (by exact_mod_cast (dyadicSize_pos (schedule (n + 1))).ne')]
  exact Finset.single_le_sum
    (f := fun i : Fin (dyadicSize (schedule (n + 1))) => Game.succProbability (trial i.val))
    (fun _ _ => zero_le) (Finset.mem_univ ⟨size, hlt_dyadic⟩)

/-- Lifted finite-control profile achieved by `sigToOwfForgerBody` from an inverter profile `B`
and fixed scheme-only reduction overheads. -/
@[expose] noncomputable def sigToOwfControlProfile
    (kGlue sGlue tPost sPost cPrep dPrep cPost dPost : ℕ)
    (B : ControlTime.ControlProfile) : ControlTime.ControlProfile where
  tapes := tPost + (B.tapes + kGlue) + 2
  states := B.states + sGlue + sPost + ControlTime.compOverheadStates
  profile := ControlTime.seqTime
    (ControlTime.samplePrepareSteps cPrep dPrep B.profile)
    (ControlTime.gluePoly cPost dPost)

/-- Polynomial preservation of `sigToOwfControlProfile`. -/
theorem polynomiallyBounded_sigToOwfControlProfile
    (kGlue sGlue tPost sPost cPrep dPrep cPost dPost : ℕ)
    {B : ControlTime.ControlProfile} (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded
      (sigToOwfControlProfile kGlue sGlue tPost sPost cPrep dPrep cPost dPost B).profile :=
  ControlTime.polynomiallyBounded_seqTime
    (ControlTime.polynomiallyBounded_samplePrepareSteps hB)
    (ControlTime.polynomiallyBounded_gluePoly cPost dPost)

private noncomputable def sigToOwfPost (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (cand : List Bool) : ProbComp (List Bool × List Bool) := do
  let m := GeneratorReindex.parameter schedule cand.length
  let msg := List.replicate m false
  let sig ← S.sign (evaluate m cand).2 msg
  return (msg, sig)

/-- **Adversary-independent finite-control transfer for `sigToOwfForgerBody`**: fixed machine
overheads depending only on `(S, evaluate, schedule)` lift any `WithinInversionControl` profile `B`
on `adversary` to `ControlTime.WithinControlProfile` on `sigToOwfForgerBody`. -/
theorem exists_controlProfile_sigToOwfForgerBody (S : SignatureScheme)
    {evaluate : ℕ → List Bool → List Bool × List Bool} {schedule : ℕ → ℕ}
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hsched : ComputableInPolyTime schedule encUnary encUnary) :
    ∃ kGlue sGlue tPost sPost cPrep dPrep cPost dPost : ℕ,
      1 ≤ cPrep ∧ 1 ≤ dPrep ∧ 1 ≤ cPost ∧ 1 ≤ dPost ∧
      ∀ (adversary : Inverter) (n : ℕ) (B : ControlTime.ControlProfile),
        WithinInversionControl 0 B adversary →
        ControlTime.WithinControlProfile (encProd encUnary encBits) (encProd encBits encBits) n
          (sigToOwfControlProfile kGlue sGlue tPost sPost cPrep dPrep cPost dPost B)
          (fun p => sigToOwfForgerBody S evaluate schedule adversary p.1 p.2) := by
  let samp : ℕ × List Bool → ProbComp ℕ :=
    fun p => ProbComp.sampleDyadicIndex (schedule (p.1 + 1))
  let prep : (ℕ × List Bool) × ℕ → ℕ × List Bool :=
    fun q => (q.2, encProd encUnary encBits q.1)
  have hsamp : IsPPTOn (encProd encUnary encBits) encUnary samp := by
    have _ := hsched
    realize_ppt [samp]
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) encUnary) (encProd encUnary encBits) := by
    realize_ppt [prep]
  obtain ⟨kGlue, sGlue, cPrep, dPrep, hcPrep, hdPrep, hSP⟩ :=
    ControlTime.exists_withinControlProfile_samplePrepare hsamp hprep
  have hparam : ComputableInPolyTime (fun cand : List Bool =>
      GeneratorReindex.parameter schedule cand.length) encBits encUnary :=
    GeneratorReindex.isPolyTime_parameter hsched ComputableInPolyTime.length_bits
  have hpostPPT :
      IsPPTOn encBits (encProd encBits encBits) (sigToOwfPost S evaluate schedule) := by
    have _ := heval
    have _ := hparam
    realize_ppt [sigToOwfPost]
  obtain ⟨tPost, sPost, cPost, dPost, hcPost, hdPost, hPost⟩ :=
    ControlTime.exists_computesInControlTimeOn_of_isPPTOn hpostPPT
  refine ⟨kGlue, sGlue, tPost, sPost, cPrep, dPrep, cPost, dPost,
    hcPrep, hdPrep, hcPost, hdPost, fun adversary n B hadv => ?_⟩
  have h1 := hSP n B (fun p => adversary p.1 p.2) hadv
  have hcomb := ComputesInControlTimeOn.bind_seqTime
    (ControlTime.gluePoly_mono_right cPost dPost) h1 hPost
  have hbody : (fun p : ℕ × List Bool =>
        sigToOwfForgerBody S evaluate schedule adversary p.1 p.2) =
      fun p => (samp p >>= fun b => adversary (prep (p, b)).1 (prep (p, b)).2) >>=
        sigToOwfPost S evaluate schedule := by
    funext p
    rcases p with ⟨n, pk⟩
    dsimp only [sigToOwfForgerBody, samp, prep]
    rw [bind_assoc]
    rfl
  rw [hbody]
  dsimp only [ControlTime.samplePrepareControlProfile] at hcomb
  exact hcomb

/-- Concrete `Game.SuccWithin` transfer for `sigKeyFunction`: given a signature scheme `S`
satisfying concrete `Game.SuccWithin` one-time security under a predicate `SigWithin` admitting
closed `WithinControlProfile` zero-query forgers, `sigKeyFunction` satisfies concrete
`WithinInversionControl` security across all `size : ℕ`. -/
theorem succWithin_inversionGame_sigKeyFunction_of_control
    {SigResource : Type*} (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (budget : ℕ → ℕ)
    (hge : ∀ k, k + 1 ≤ schedule k)
    (hsupp : ∀ k seed, evaluate k seed ∈ (ProbComp.eval (S.keyGen k)).support)
    (hlaw : ∀ k size, budget k ≤ size →
      ProbComp.eval (S.keyGen k) = (BitString.uniformList size).map (evaluate k))
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hsched : ComputableInPolyTime schedule encUnary encUnary)
    {SigWithin : ℕ → SigResource → Forger → Prop} {εS : ℕ → SigResource → ℝ≥0}
    (hS : Game.SuccWithin (fun F m => ProbComp.eval (S.eufOneTimeGame F m)) SigWithin εS)
    (mapRes : ℕ → ControlTime.ControlProfile → SigResource)
    (hctrl : ∀ (n : ℕ) (B : ControlTime.ControlProfile)
      (body : ℕ × List Bool → ProbComp (List Bool × List Bool)),
      ControlTime.WithinControlProfile (encProd encUnary encBits)
        (encProd encBits encBits) n B body →
      SigWithin n (mapRes n B) fun m pk => ProbOracleComp.sample (body (m, pk))) :
    ∃ kGlue sGlue tPost sPost cPrep dPrep cPost dPost : ℕ,
      1 ≤ cPrep ∧ 1 ≤ dPrep ∧ 1 ≤ cPost ∧ 1 ≤ dPost ∧
      Game.SuccWithin (fun adv size =>
          ProbComp.eval (inversionGame (sigKeyFunction evaluate schedule) adv size))
        WithinInversionControl
        (fun size B =>
          let m := GeneratorReindex.parameter schedule size
          let B' := sigToOwfControlProfile kGlue sGlue tPost sPost cPrep dPrep cPost dPost B
          if schedule 0 ≤ size ∧ budget m ≤ size then
            (dyadicSize (schedule (m + 1)) : ℝ≥0) * εS m (mapRes m B')
          else 1) := by
  obtain ⟨kGlue, sGlue, tPost, sPost, cPrep, dPrep, cPost, dPost, hcP, hdP, hcPo, hdPo, hW⟩ :=
    exists_controlProfile_sigToOwfForgerBody S heval hsched
  refine ⟨kGlue, sGlue, tPost, sPost, cPrep, dPrep, cPost, dPost, hcP, hdP, hcPo, hdPo, ?_⟩
  intro size B adv hadv
  dsimp only
  split_ifs with hcond
  · set m := GeneratorReindex.parameter schedule size
    set B' := sigToOwfControlProfile kGlue sGlue tPost sPost cPrep dPrep cPost dPost B
    have hred := succProbability_inversionGame_sigKeyFunction_le S evaluate schedule hge hsupp
      (hlaw m size hcond.2) adv
    have hsig := hS m (mapRes m B') (sigToOwfForger S evaluate schedule adv)
      (hctrl m B' _ (hW adv m B hadv))
    exact hred.trans (mul_le_mul_of_nonneg_left hsig zero_le)
  · exact Game.succProbability_le_one _

/-- Asymptotic recovery of `OneWay (sigKeyFunction evaluate schedule)` from concrete one-time
security under any finite-control-admitting `SigWithin` whose scaled error surface decays
negligibly along every polynomially bounded `ControlProfile`. -/
theorem oneWay_sigKeyFunction_of_controlWithin
    {SigResource : Type*} (S : SignatureScheme)
    (c d : ℕ) (evaluate : ℕ → List Bool → List Bool × List Bool)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hsupp : ∀ k seed, evaluate k seed ∈ (ProbComp.eval (S.keyGen k)).support)
    (hlaw : ∀ k size, c * ((encUnary k).length + 1) ^ d ≤ size →
      ProbComp.eval (S.keyGen k) = (BitString.uniformList size).map (evaluate k))
    {SigWithin : ℕ → SigResource → Forger → Prop} {εS : ℕ → SigResource → ℝ≥0}
    (hS : Game.SuccWithin (fun F m => ProbComp.eval (S.eufOneTimeGame F m)) SigWithin εS)
    (mapRes : ℕ → ControlTime.ControlProfile → SigResource)
    (hctrl : ∀ (n : ℕ) (B : ControlTime.ControlProfile)
      (body : ℕ × List Bool → ProbComp (List Bool × List Bool)),
      ControlTime.WithinControlProfile (encProd encUnary encBits)
        (encProd encBits encBits) n B body →
      SigWithin n (mapRes n B) fun m pk => ProbOracleComp.sample (body (m, pk)))
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n =>
        (dyadicSize (c * (n + 2) ^ d + (n + 2)) : ℝ≥0) * εS n (mapRes n B)) :
    OneWay (sigKeyFunction evaluate (fun n => c * (n + 1) ^ d + n + 1)) := by
  let schedule : ℕ → ℕ := fun n => c * (n + 1) ^ d + n + 1
  have hsched : ComputableInPolyTime schedule encUnary encUnary := by
    dsimp only [schedule]; realize_ppt
  have hge : ∀ k, k + 1 ≤ schedule k := fun k => by dsimp [schedule]; omega
  obtain ⟨kGlue, sGlue, tPost, sPost, cPrep, dPrep, cPost, dPost, -, -, -, -, hsucc⟩ :=
    succWithin_inversionGame_sigKeyFunction_of_control S evaluate schedule
      (fun k => c * ((encUnary k).length + 1) ^ d) hge hsupp hlaw heval hsched hS mapRes hctrl
  refine oneWay_of_controlWithin (computableInPolyTime_sigKeyFunction heval hsched) hsucc
    fun B hB => ?_
  set B' := sigToOwfControlProfile kGlue sGlue tPost sPost cPrep dPrep cPost dPost B
  have hB' : PolynomiallyBounded B'.profile :=
    polynomiallyBounded_sigToOwfControlProfile kGlue sGlue tPost sPost cPrep dPrep cPost dPost hB
  have hscaled : Negligible fun n =>
      (dyadicSize (schedule (n + 1)) : ℝ≥0) * εS n (mapRes n B') := by
    simpa only [schedule, show ∀ n, n + 1 + 1 = n + 2 from fun _ => rfl, Nat.add_assoc] using
      hneg B' hB'
  have hdecay := Negligible.comp_of_polynomial_bound hscaled
    (GeneratorReindex.parameter_tendsto schedule)
    (hsched.polynomiallyBounded.comp (PolynomiallyBounded.id.add (.const 1)))
    (Eventually.of_forall fun size => (GeneratorReindex.lt_length_succ_parameter hge size).le)
  refine negligible_of_eventually_le hdecay ?_
  filter_upwards [eventually_ge_atTop (schedule 0)] with size hsize
  have hfits := GeneratorReindex.parameter_fits hsize
  have hbud :
      c * ((encUnary (GeneratorReindex.parameter schedule size)).length + 1) ^ d ≤ size := by
    simp only [encUnary_apply, List.length_replicate]
    have hle : c * (GeneratorReindex.parameter schedule size + 1) ^ d ≤
        schedule (GeneratorReindex.parameter schedule size) := by
      dsimp only [schedule]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    exact hle.trans hfits
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd ⟨hsize, hbud⟩ h

/-! ### 3. Machine-backed concrete Lamport reduction and `< 1` regime bounds -/

/-- Upper bound `dyadicSize (2 * n) ≤ 4 * n` for `1 ≤ n` (sharpening `dyadicSize_le`). -/
theorem dyadicSize_two_mul_le {n : ℕ} (hn : 1 ≤ n) : dyadicSize (2 * n) ≤ 4 * n := by
  have hpow := Nat.pow_log_le_self 2 (by omega : 2 * n ≠ 0)
  unfold dyadicSize
  rw [pow_succ]
  omega

/-- Concrete `< 1` regime criterion for Lamport's `dyadicSize (2 * n)` security loss when
`1 ≤ n`: `(4 * n : ℝ≥0) * p < 1` implies `(dyadicSize (2 * n) : ℝ≥0) * p < 1`. -/
theorem dyadicSize_two_mul_mul_lt_one {n : ℕ} {p : ℝ≥0} (hn : 1 ≤ n)
    (hp : (4 * n : ℝ≥0) * p < 1) : (dyadicSize (2 * n) : ℝ≥0) * p < 1 := by
  have hle : (dyadicSize (2 * n) : ℝ≥0) ≤ 4 * n := by exact_mod_cast dyadicSize_two_mul_le hn
  exact (mul_le_mul_of_nonneg_right hle zero_le).trans_lt hp

/-- Clocked inverter running an explicit finite-control oracle machine `machine` for `clock`
steps against Lamport's simulated signing oracle on planted keys `lamportSimKeys f n j y`. -/
@[expose] noncomputable def lamportClockedInverter (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (n clock : ℕ) (y : List Bool) :
    ProbComp (List Bool) := do
  let j ← ProbComp.sampleDyadicIndex (2 * n)
  if j < 2 * n then do
    let (pk, sk) ← lamportSimKeys f n j y
    let (raw, _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
        ((lamportScheme f hf).oneTimeSigningOracle n sk))
      (machine.runOracle clock (encProd encUnary encBits (n, pk)))).run []
    let (_, sig) := (Decoder.bits.pair Decoder.bits).decode raw
    return (frames sig).getD (j / 2) []
  else
    return []

private abbrev LamportClockedCaller := ((ℕ × ℕ) × List Bool) × (List Bool × List Bool)

private abbrev lamportClockedCallerEnc : LamportClockedCaller ↪ List Bool :=
  encProd (encProd (encProd encUnary encUnary) encBits) (encProd encBits encBits)

private theorem isPPTOn_lamportOneTimeHandler (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) :
    IsPPTOn
      (encProd lamportClockedCallerEnc
        (encProd (encProd (encFinEnum Unit) encBits) (encList encBits)))
      (encProd encBits (encList encBits))
      (fun q : LamportClockedCaller × (Unit × List Bool) × List (List Bool) =>
        (lamportScheme f hf).oneTimeSigningOracle q.1.1.1.1 q.1.2.2 q.2.1 q.2.2) := by
  have _ := (lamportScheme f hf).sign_ppt
  dsimp only [SignatureScheme.oneTimeSigningOracle, SignatureScheme.oneTimeSigningOracleOn]
  realize_ppt

private theorem lamportHandler_preserve (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) :
    ∃ ch dh : ℕ, ∀ (caller : LamportClockedCaller) (req : Unit × List Bool)
      (st : List (List Bool)) (res : List Bool × List (List Bool)),
      st.length ≤ 1 →
      res ∈ (ProbComp.eval ((lamportScheme f hf).oneTimeSigningOracle
        caller.1.1.1 caller.2.2 req st)).support →
      res.2.length ≤ 1 ∧
        res.1.length ≤
          ch * ((lamportClockedCallerEnc caller).length + req.2.length + 1) ^ dh ∧
        (encList encBits res.2).length ≤ (encList encBits st).length +
          ch * ((lamportClockedCallerEnc caller).length + req.2.length + 1) ^ dh := by
  obtain ⟨cs, ds, hsLen⟩ := (lamportScheme f hf).sign_ppt.length_le
  refine ⟨cs * 2 ^ ds + 3, max 1 ds, fun caller req st res hst hres => ?_⟩
  rw [SignatureScheme.oneTimeSigningOracle, SignatureScheme.oneTimeSigningOracleOn] at hres
  split_ifs at hres with hadm
  · supp_cases hres with ⟨sig, hsig, rfl⟩
    set L := (lamportClockedCallerEnc caller).length + req.2.length + 1
    have hpowL : L ≤ L ^ max 1 ds := Nat.le_self_pow (by omega) L
    have hds : ((encProd encBits encBits (caller.2.2, req.2)).length + 1) ^ ds ≤
        2 ^ ds * L ^ max 1 ds :=
      ((Nat.pow_le_pow_left (by dsimp only [L]; enc_len) ds).trans_eq (mul_pow 2 L ds)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right 1 ds)))
    refine ⟨by simp, (hsLen (caller.2.2, req.2) sig hsig).trans
      ((Nat.mul_le_mul_left cs hds).trans ((mul_assoc cs (2 ^ ds) (L ^ max 1 ds)).symm ▸
        Nat.mul_le_mul_right _ (Nat.le_add_right _ 3))),
      (((by dsimp only [L]; enc_len : (encList encBits [req.2]).length ≤ 3 * L).trans
        (Nat.mul_le_mul_left 3 hpowL)).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_left 3 _))).trans (Nat.le_add_left _ _)⟩
  · supp_cases hres
    refine ⟨hst, Nat.zero_le _, Nat.le_add_right _ _⟩

/-- `lamportClockedInverter` is uniformly strict PPT in `((n, clock), y)`, with machine
architecture depending only on `(f, machine)`. -/
theorem isPPTOn_lamportClockedInverter {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) :
    IsPPTOn (encProd (encProd encUnary encUnary) encBits) encBits
      (fun ((n, clock), y) => lamportClockedInverter f hf machine n clock y) := by
  obtain ⟨ch, dh, hpres⟩ := lamportHandler_preserve f hf
  have hword : ComputableInPolyTime (fun a : LamportClockedCaller =>
      encProd encUnary encBits (a.1.1.1, a.2.1)) lamportClockedCallerEnc encBits :=
    .of_enc_eq (by fun_prop) fun _ => rfl
  have hrun := OpenOracleSimulation.isOraclePPTOn_run (External := Empty)
    (handler := fun a req st => ProbOracleComp.sample
      ((lamportScheme f hf).oneTimeSigningOracle a.1.1.1 a.2.2 req st))
    machine hword (by fun_prop : ComputableInPolyTime (fun a : LamportClockedCaller => a.1.1.2)
      lamportClockedCallerEnc encUnary)
    (isPPTOn_lamportOneTimeHandler f hf).isOraclePPTOn
    (ComputableInPolyTime.const ([] : List (List Bool)))
    (fun _ st => st.length ≤ 1) (fun _ => by simp)
    (by fun_prop : PolynomiallyBounded fun L => ch * (L + 1) ^ dh)
    fun a req st hst res hres' => by
      have h := hpres a req st res hst ((ProbOracleComp.support_sample _).subset hres')
      exact ⟨h.1, h.2.1.trans (by gcongr), h.2.2.trans (Nat.add_le_add_left (by gcongr) _)⟩
  have hrun' :=
    (hrun.congr fun _ _ _ _ => by rw [ProbOracleComp.sample_run_interpret]).isPPTOn.preprocess
      (prepare := fun r : (((ℕ × ℕ) × List Bool) × ℕ) × (List Bool × List Bool) => (r.1.1, r.2))
      (.of_enc_eq (by fun_prop : ComputableInPolyTime _
        (encProd (encProd (encProd (encProd encUnary encUnary) encBits) encUnary)
          (encProd encBits encBits)) lamportClockedCallerEnc) fun _ => rfl)
  have _ := computableInPolyTime_frames
  have _ := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hpost : ComputableInPolyTime (fun x :
        ((((ℕ × ℕ) × List Bool) × ℕ) × (List Bool × List Bool)) ×
          (List Bool × List (List Bool)) =>
      (frames ((Decoder.bits.pair Decoder.bits).decode x.2.1).2).getD (x.1.1.2 / 2) [])
      (encProd (encProd (encProd (encProd (encProd encUnary encUnary) encBits) encUnary)
        (encProd encBits encBits)) (encProd encBits (encList encBits))) encBits := by fun_prop
  have hsim := (isPPTOn_lamportSimKeys hf).preprocess
    (prepare := fun q : ((ℕ × ℕ) × List Bool) × ℕ => ((q.1.1.1, q.1.2), q.2))
    (by fun_prop : ComputableInPolyTime _
      (encProd (encProd (encProd encUnary encUnary) encBits) encUnary) _)
  have hmain : IsPPTOn (encProd (encProd encUnary encUnary) encBits) encBits
      (fun p : (ℕ × ℕ) × List Bool => lamportClockedInverter f hf machine p.1.1 p.1.2 p.2) :=
    (Probability.isPPTOn_sampleDyadicIndex (by fun_prop)).bind_with
      (IsPPTOn.ite (by realize_ppt) (hsim.bind_with (hrun'.bind_with hpost.isPPTOn))
        (ComputableInPolyTime.const ([] : List Bool)).isPPTOn)
  exact hmain.congr fun ⟨⟨_, _⟩, _⟩ => congrArg ProbComp.eval rfl

private theorem length_triple_le {α β γ : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool)
    (e3 : γ ↪ List Bool) (a : α) (b : β) (c : γ) :
    (encProd (encProd e1 e2) e3 ((a, b), c)).length + 1 ≤
      4 * ((e1 a).length + (e2 b).length + (e3 c).length + 1) := by
  enc_len

/-- Parameter- and clock-independent explicit polynomial halting constants `(C, D)` for
`lamportClockedInverter` depending only on `(f, machine)`. -/
theorem exists_computesInTimeOn_lamportClockedInverter {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) :
    ∃ C D : ℕ, ComputesInTimeOn (encProd (encProd encUnary encUnary) encBits) encBits
      (fun ((n, clock), y) => C * (n + clock + y.length + 1) ^ D)
      (fun ((n, clock), y) => lamportClockedInverter f hf machine n clock y) := by
  obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    (isPPTOn_lamportClockedInverter hf machine)
  obtain ⟨c, d, hcd⟩ := ht.exists_le
  refine ⟨c * 4 ^ d, d, (hcomp.mono hcd).mono ?_⟩
  rintro ⟨⟨n, clock⟩, y⟩
  have hlen := length_triple_le encUnary encUnary encBits n clock y
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hlen
  calc c * ((encProd (encProd encUnary encUnary) encBits ((n, clock), y)).length + 1) ^ d
      ≤ c * (4 * (n + clock + y.length + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
    _ = c * 4 ^ d * (n + clock + y.length + 1) ^ d := by rw [mul_pow]; ring

/-- Concrete machine-backed uniform Lamport reduction: whenever a `Forger` `A` has an explicit
halting oracle realization `ComputesOracleInTime (encProd encBits encBits) T A` bounded by a
polynomial-time clock envelope `clock : ℕ → List Bool → ℕ` on all planted keys from
`lamportSimKeys f`, there exist a uniform `inverter`, a polynomially bounded `ControlProfile prof`
admitting `inverter` in `WithinInversionControl`, and machine-only halting constants `(C, D)`,
satisfying `succProbability_eufOneTimeGame_lamport_le` via `inverter`. -/
theorem exists_lamportUniformInverter_of_computesOracleInTime {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    {T : ℕ → ℕ → ℕ} {clock : ℕ → List Bool → ℕ} {A : Forger}
    (hA : ComputesOracleInTime (encProd encBits encBits) T A)
    (hclock : ComputableInPolyTime (fun p : ℕ × List Bool => clock p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hle : ∀ n y j pk sk, j < 2 * n →
      (pk, sk) ∈ (ProbComp.eval (lamportSimKeys f n j y)).support →
      T n pk.length ≤ clock n y) :
    ∃ (inverter : Inverter) (prof : ControlTime.ControlProfile) (C D : ℕ),
      IsPPT encBits inverter ∧ PolynomiallyBounded prof.profile ∧
      (∀ n, WithinInversionControl n prof inverter) ∧
      ComputesInTimeOn (encProd encUnary encBits) encBits
        (fun p => C * (p.1 + p.2.length + 1) ^ D) (fun p => inverter p.1 p.2) ∧
      ∀ n, Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame A n)) ≤
        (dyadicSize (2 * n) : ℝ≥0) *
          Game.succProbability (ProbComp.eval (inversionGameOn f valid inverter n)) := by
  obtain ⟨_, k, Control, hfin, machine, hrun⟩ := hA
  have : Finite Control := hfin
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => ((p.1, clock p.1 p.2), p.2))
      (encProd encUnary encBits) (encProd (encProd encUnary encUnary) encBits) := by fun_prop
  have hppt : IsPPT encBits (fun n y => lamportClockedInverter f hf machine n (clock n y) y) :=
    (isPPTOn_lamportClockedInverter hf machine).preprocess
      (prepare := fun p : ℕ × List Bool => ((p.1, clock p.1 p.2), p.2)) hprep
  obtain ⟨prof, hprof, hwithin⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hppt
  obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt
  obtain ⟨C, D, hCD⟩ := ht.exists_le
  refine ⟨fun n y => lamportClockedInverter f hf machine n (clock n y) y, prof, C * 2 ^ D, D,
    hppt, hprof, hwithin, (hcomp.mono hCD).mono fun p => ?_, fun n => ?_⟩
  · have hlen : (encProd encUnary encBits p).length + 1 ≤ 2 * (p.1 + p.2.length + 1) := by enc_len
    calc C * ((encProd encUnary encBits p).length + 1) ^ D
        ≤ C * (2 * (p.1 + p.2.length + 1)) ^ D :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlen D)
      _ = C * 2 ^ D * (p.1 + p.2.length + 1) ^ D := by rw [mul_pow]; ring
  · have heq : ProbComp.eval
          (inversionGameOn f valid
            (fun n y => lamportClockedInverter f hf machine n (clock n y) y) n) =
        ProbComp.eval (inversionGameOn f valid (lamportInverter f hf A) n) := by
      simp only [inversionGameOn, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun xStar => ?_)
      refine congrArg (fun p : PMF (List Bool) => PMF.bind p _) ?_
      simp only [lamportClockedInverter, lamportInverter, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun j => ?_)
      split_ifs with hj
      · rw [ProbComp.eval_bind, ProbComp.eval_bind]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
        have hT := hle n (f xStar) j pk sk hj hkeys
        let oracle : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
          fun q s => ProbComp.eval ((lamportScheme f hf).oneTimeSigningOracle n sk q s)
        obtain ⟨hlaw, hhalt⟩ := hrun (n, pk) (List (List Bool)) oracle []
        have hpad : ProbOracleComp.runWith oracle
            (machine.runOracle (clock n (f xStar)) (encProd encUnary encBits (n, pk))) [] =
            ProbOracleComp.runWith oracle
              (machine.runOracle (T n pk.length) (encProd encUnary encBits (n, pk))) [] := by
          rw [MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
            ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
            MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _ hT []
              hhalt]
        simp only [ProbComp.eval_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
        have heval1 : ProbOracleComp.runWith oracle
            (machine.runOracle (clock n (f xStar)) (encProd encUnary encBits (n, pk))) [] =
            (ProbOracleComp.runWith oracle (A n pk) []).map
              (Prod.map (encProd encBits encBits) id) := by
          rw [hpad, ← hlaw, ProbOracleComp.runWith_map]
        dsimp only [oracle] at heval1
        rw [heval1, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun x => ?_)
        rcases x with ⟨⟨msg, sig⟩, st⟩
        exact congrArg
          (fun p : List Bool × List Bool => ProbComp.eval (pure ((frames p.2).getD (j / 2) [])))
          ((Decoder.bits.pair Decoder.bits).decode_enc (msg, sig))
      · rfl
    rw [heq]
    exact succProbability_eufOneTimeGame_lamport_le hf (hvalid n) A

/-- Concrete `Game.SuccWithin` consequence for `lamportScheme`: if `f` satisfies finite-control
concrete `WithinInversionControl` security `(WithinInversionControl, ε)`, every oracle forger `A`
admitting a polynomial-time clock realization `(T, clock)` satisfies the concrete
`dyadicSize (2 * n)` forgery bound against `ε n prof`. -/
theorem succProbability_eufOneTimeGame_lamport_le_of_controlWithin {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGameOn f valid adv n))
      WithinInversionControl ε)
    {T : ℕ → ℕ → ℕ} {clock : ℕ → List Bool → ℕ} {A : Forger}
    (hA : ComputesOracleInTime (encProd encBits encBits) T A)
    (hclock : ComputableInPolyTime (fun p : ℕ × List Bool => clock p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hle : ∀ n y j pk sk, j < 2 * n →
      (pk, sk) ∈ (ProbComp.eval (lamportSimKeys f n j y)).support →
      T n pk.length ≤ clock n y) :
    ∃ prof : ControlTime.ControlProfile, PolynomiallyBounded prof.profile ∧
      ∀ n, Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame A n)) ≤
        (dyadicSize (2 * n) : ℝ≥0) * ε n prof := by
  obtain ⟨inv, prof, -, -, -, hprof, hwithin, -, hbound⟩ :=
    exists_lamportUniformInverter_of_computesOracleInTime hf hvalid hA hclock hle
  exact ⟨prof, hprof, fun n =>
    (hbound n).trans (mul_le_mul_of_nonneg_left (hconc n prof inv (hwithin n)) zero_le)⟩

/-! ### 4. Sharp concrete separations and attacks on `lamportScheme` -/

/-- Exact canonical signature length `n * (2 * n + 1)` emitted by `lamportSign` on `n`-bit
messages under keys generated at security parameter `n`. -/
@[expose] def lamportSigLen (n : ℕ) : ℕ :=
  n * (2 * n + 1)

private theorem length_encList_bits_eq {l : List (List Bool)} {m : ℕ}
    (h : ∀ w ∈ l, w.length = m) : (encList encBits l).length = l.length * (2 * m + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a.length = m := h a (by simp)
    have hl := ih fun w hw => h w (by simp [hw])
    rw [encList_cons, List.length_append, encBits_apply, length_delimit, ha, hl, List.length_cons]
    ring

/-- Trivial `0`-query forger outputting `([], [])`, breaking `lamportScheme` at `n = 0`. -/
@[expose] def lamportZeroForger : Forger :=
  fun _ _ => pure ([], [])

/-- `lamportZeroForger` issues `0` external queries at every `(n, pk)`. -/
theorem withinAllQueries_lamportZeroForger (n : ℕ) :
    Game.WithinAllQueries n 0 lamportZeroForger :=
  fun _ => .pure _ 0

/-- `lamportZeroForger` is uniformly strict oracle PPT. -/
theorem isOraclePPT_lamportZeroForger :
    IsOraclePPT (encProd encBits encBits) lamportZeroForger := by
  realize_ppt [lamportZeroForger]

/-- Exact probability-`1` break at `n = 0` for every `f`: `(lamportScheme f hf).eufOneTimeGame`
wins cleanly on `([], [])` at `n = 0`. -/
theorem eval_eufOneTimeGame_lamportZeroForger_zero {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ProbComp.eval ((lamportScheme f hf).eufOneTimeGame lamportZeroForger 0) = PMF.pure true := by
  simp only [SignatureScheme.eufOneTimeGame, lamportScheme, lamportKeyGen, lamportZeroForger,
    Nat.mul_zero, OracleComp.replicate_zero, lamportVerify, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, OracleComp.interpret_pure, StateT.run_pure, List.map_nil, encList_nil,
    frames_nil, List.length_nil, beq_self_eq_true, List.contains_nil, Bool.not_false,
    Bool.and_self, List.range_zero, List.all_nil]

/-- Concrete `Game.SuccWithin` refutation at `n = 0`: any resource predicate admitting
`lamportZeroForger` at `n = 0` cannot achieve `ε 0 r < 1` on
`(lamportScheme f hf).eufOneTimeGame`. -/
theorem not_succWithin_eufOneTimeGame_lamport_at_zero {Resource : Type*}
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0} {r : Resource}
    (hw : Within 0 r lamportZeroForger) (hlt : ε 0 r < 1) :
    ¬ Game.SuccWithin (fun A n => ProbComp.eval ((lamportScheme f hf).eufOneTimeGame A n))
      Within ε := by
  refine Game.SuccWithin.not_of_lt 0 r lamportZeroForger hw ?_
  rwa [Game.succProbability_eq_one_iff.mpr (eval_eufOneTimeGame_lamportZeroForger_zero hf)]

/-- Zero-query forger attacking `lamportScheme f` from a deterministic inverter `inv n`: applies
`inv n` to each even public-key slot `pkWords[2 * i]` to forge a signature on `0^n`. -/
@[expose] def lamportRightInverseForger (inv : ℕ → List Bool → List Bool) : Forger :=
  fun n pk =>
    let pkWords := frames pk
    pure (List.replicate n false,
      encList encBits ((List.range n).map fun i => inv n (pkWords.getD (2 * i) [])))

/-- `lamportRightInverseForger inv` issues `0` external queries at every `(n, pk)`. -/
theorem withinAllQueries_lamportRightInverseForger (inv : ℕ → List Bool → List Bool) (n : ℕ) :
    Game.WithinAllQueries n 0 (lamportRightInverseForger inv) :=
  fun _ => .pure _ 0

/-- `lamportRightInverseForger inv` is uniformly strict oracle PPT whenever `inv` is polynomial
time. -/
theorem isOraclePPT_lamportRightInverseForger {inv : ℕ → List Bool → List Bool}
    (hinv : ComputableInPolyTime (fun p : ℕ × List Bool => inv p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsOraclePPT (encProd encBits encBits) (lamportRightInverseForger inv) := by
  have _ := hinv
  have _ := computableInPolyTime_frames
  realize_ppt [lamportRightInverseForger]

/-- Whenever `inv n` outputs an `n`-bit `f`-preimage on every `n`-bit word's `f`-image,
`lamportRightInverseForger inv` wins `(lamportScheme f hf).eufOneTimeGame` at `n` with exact
probability `1`. -/
theorem eval_eufOneTimeGame_lamportRightInverseForger_eq_one {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) (inv : ℕ → List Bool → List Bool) (n : ℕ)
    (hinv : ∀ x : List Bool, x.length = n →
      (inv n (f x)).length = n ∧ f (inv n (f x)) = f x) :
    ProbComp.eval ((lamportScheme f hf).eufOneTimeGame (lamportRightInverseForger inv) n) =
      PMF.pure true := by
  simp only [SignatureScheme.eufOneTimeGame, lamportScheme, lamportKeyGen, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun skWords hsk => ?_
  obtain ⟨hskLen, hskElem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hsk
  simp only [lamportRightInverseForger, OracleComp.interpret_pure, StateT.run_pure,
    ProbComp.eval_pure, PMF.pure_bind, List.length_replicate, beq_self_eq_true, List.contains_nil,
    Bool.not_false, Bool.true_and, lamportVerify, frames_encList,
    show (⇑encBits : List Bool → List Bool) = id from funext encBits_apply, List.map_id,
    List.length_map, List.length_range, hskLen]
  refine congrArg PMF.pure ?_
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro i hi
  have h2i : 2 * i < skWords.length := by omega
  have h2i' : 2 * i < (skWords.map f).length := by simpa using h2i
  have hx : (skWords.getD (2 * i) []).length = n := by
    rw [List.getD_eq_getElem _ _ h2i]
    have hmem := hskElem _ (List.getElem_mem h2i)
    rw [BitString.eval_sampleList] at hmem
    exact BitString.length_of_mem_support_uniformList hmem
  have hi_range : i < (List.range n).length := by simpa using hi
  have hrep : (List.replicate n false).getD i false = false := by
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
  simp only [hrep, Bool.toNat_false, Nat.add_zero]
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ h2i', List.getElem_map, ← List.getD_eq_getElem _ _ h2i]
  exact hinv _ hx

/-- Concrete `0`-query `Game.SuccWithin` refutation when `f` has a length-`n` preimage oracle
`inv n` at parameter `n`. -/
theorem not_succWithin_eufOneTimeGame_lamport_of_rightInverse {Resource : Type*}
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    (inv : ℕ → List Bool → List Bool)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (lamportRightInverseForger inv))
    (hinv : ∀ x : List Bool, x.length = n →
      (inv n (f x)).length = n ∧ f (inv n (f x)) = f x)
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval ((lamportScheme f hf).eufOneTimeGame A m))
      Within ε := by
  refine Game.SuccWithin.not_of_lt n r (lamportRightInverseForger inv) hw ?_
  rwa [Game.succProbability_eq_one_iff.mpr
    (eval_eufOneTimeGame_lamportRightInverseForger_eq_one hf inv n hinv)]

/-- Unconditional 2-query forger breaking Lamport's full `eufCmaGame` at every `n ≥ 2`: queries
`0^n` and `1^n` (taking up to `lamportSigLen n` reply bits), mixes word `0` from `sig1` with words
`1..n-1` from `sig0`, and outputs a valid signature on `true :: 0^(n-1)`. -/
@[expose] def lamportTwoQueryForger : Forger :=
  fun n _ => do
    let sig0 ← List.take (lamportSigLen n) <$> ProbOracleComp.query ((), List.replicate n false)
    let sig1 ← List.take (lamportSigLen n) <$> ProbOracleComp.query ((), List.replicate n true)
    return (true :: List.replicate (n - 1) false,
      encList encBits ((frames sig1).getD 0 [] :: (frames sig0).tail))

/-- `lamportTwoQueryForger` issues at most `2` signing queries at every `(n, pk)`. -/
theorem withinAllQueries_lamportTwoQueryForger (n : ℕ) :
    Game.WithinAllQueries n 2 lamportTwoQueryForger :=
  fun _ =>
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query ((), List.replicate n false))).bind fun _ =>
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query ((), List.replicate n true))).bind fun _ => .pure _ 0

private theorem computable_lamportSigLen :
    ComputableInPolyTime (fun p : ℕ × List Bool => lamportSigLen p.1)
      (encProd encUnary encBits) encUnary := by
  dsimp only [lamportSigLen]; realize_ppt

/-- `lamportTwoQueryForger` is uniformly strict oracle PPT. -/
theorem isOraclePPT_lamportTwoQueryForger :
    IsOraclePPT (encProd encBits encBits) lamportTwoQueryForger := by
  have _ := computableInPolyTime_frames
  have _ := IsOraclePPTOn.query_take () (limit := fun p : ℕ × List Bool => lamportSigLen p.1)
    (request := fun p : ℕ × List Bool => List.replicate p.1 false)
    (by fun_prop) computable_lamportSigLen
  have _ := IsOraclePPTOn.query_take ()
    (limit := fun q : (ℕ × List Bool) × List Bool => lamportSigLen q.1.1)
    (request := fun q : (ℕ × List Bool) × List Bool => List.replicate q.1.1 true)
    (by fun_prop)
    (computable_lamportSigLen.comp (ComputableInPolyTime.fst (encProd encUnary encBits) encBits))
  realize_ppt [lamportTwoQueryForger]

private theorem lamportSign_sigWords_length_le {n : ℕ} {skWords : List (List Bool)}
    {msg : List Bool} (hskLen : skWords.length = 2 * n)
    (hskElem : ∀ x ∈ skWords, x ∈ (ProbComp.eval (BitString.sampleList n)).support)
    (hmsg : msg.length = n) :
    (encList encBits ((List.range n).map fun i =>
      skWords.getD (2 * i + (msg.getD i false).toNat) [])).length ≤ lamportSigLen n := by
  rw [length_encList_bits_eq (m := n) (fun w hw => ?_), List.length_map, List.length_range]
  · exact le_rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    rw [List.mem_range] at hi
    have hidx : 2 * i + (msg.getD i false).toNat < skWords.length := by
      have := Bool.toNat_le (msg.getD i false); omega
    rw [List.getD_eq_getElem _ _ hidx]
    have hmem := hskElem _ (List.getElem_mem hidx)
    rw [BitString.eval_sampleList] at hmem
    exact BitString.length_of_mem_support_uniformList hmem

/-- **Unconditional probability-`1` break of `lamportScheme` under 2 signing queries (`n ≥ 2`)**:
for every `f` (`hf`), `lamportTwoQueryForger` wins `(lamportScheme f hf).eufCmaGame` with exact
probability `1` at every `n ≥ 2`. -/
theorem eval_eufCmaGame_lamportTwoQueryForger_eq_one {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {n : ℕ} (hn : 2 ≤ n) :
    ProbComp.eval ((lamportScheme f hf).eufCmaGame lamportTwoQueryForger n) = PMF.pure true := by
  simp only [SignatureScheme.eufCmaGame, lamportScheme, lamportKeyGen, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun skWords hsk => ?_
  obtain ⟨hskLen, hskElem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hsk
  have hlen0 : (List.replicate n false).length = n := List.length_replicate
  have hlen1 : (List.replicate n true).length = n := List.length_replicate
  have htake0 := List.take_of_length_le (lamportSign_sigWords_length_le hskLen hskElem hlen0)
  have htake1 := List.take_of_length_le (lamportSign_sigWords_length_le hskLen hskElem hlen1)
  have hframes_bits : ∀ l : List (List Bool), frames (encList encBits l) = l := fun l => by
    rw [frames_encList, show (⇑encBits : List Bool → List Bool) = id from funext encBits_apply,
      List.map_id]
  simp only [lamportTwoQueryForger, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.sumHandler,
    StateT.run_bind, StateT.run_map, StateT.run_pure, OracleComp.interpret_pure]
  simp only [StateT.run, SignatureScheme.signingOracle, SignatureScheme.signingOracleOn, hlen0,
    hlen1, beq_self_eq_true, ↓reduceIte, lamportSign, hframes_bits, hskLen, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, pmf_norm, htake0, htake1]
  have hlen_msg : (true :: List.replicate (n - 1) false).length = n := by simp; omega
  have hdrop : ((List.range n).map fun i =>
      skWords.getD (2 * i + ((List.replicate n false).getD i false).toNat) []).tail =
      (List.range (n - 1)).map fun j => skWords.getD (2 * (j + 1)) [] := by
    rw [← List.drop_one, show n = 1 + (n - 1) by omega, List.range_add, List.map_append,
      List.drop_append]
    simp [List.range_one, Nat.mul_add, Nat.add_comm]
  simp only [lamportVerify, hframes_bits, hlen_msg, beq_self_eq_true, List.length_map, hskLen,
    List.length_cons, List.length_tail, List.length_range, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  refine congrArg PMF.pure ?_
  simp only [Bool.and_eq_true, true_and, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨?_, fun i hi => ?_⟩
  · rcases n with _ | _ | k <;> [omega; omega; simp [List.replicate_succ]]
  rcases i with _ | j
  · have h1 : 1 < skWords.length := by omega
    have hmem := hskElem _ (List.getElem_mem h1)
    rw [BitString.eval_sampleList] at hmem
    have htrue : (List.replicate n true).getD 0 false = true := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    rw [show 2 * 0 + ((true :: List.replicate (n - 1) false).getD 0 false).toNat = 1 by simp,
      List.getD_cons_zero, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
      List.getElem_range]
    simp only [htrue, Nat.mul_zero, Nat.zero_add, Bool.toNat_true]
    rw [List.getD_eq_getElem skWords [] h1,
      List.getD_eq_getElem (skWords.map f) [] (by simpa using h1), List.getElem_map]
    simp [BitString.length_of_mem_support_uniformList hmem]
  · have hjn : j + 1 < n := by omega
    have hget_b : (true :: List.replicate (n - 1) false).getD (j + 1) false = false := by
      rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    have h2j : 2 * (j + 1) < skWords.length := by omega
    have hmem := hskElem _ (List.getElem_mem h2j)
    rw [BitString.eval_sampleList] at hmem
    rw [show 2 * (j + 1) + ((true :: List.replicate (n - 1) false).getD (j + 1) false).toNat =
        2 * (j + 1) by simp only [hget_b, Bool.toNat_false, Nat.add_zero],
      List.getD_cons_succ, hdrop, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
      List.getElem_range, List.getD_eq_getElem skWords [] h2j,
      List.getD_eq_getElem (skWords.map f) [] (by simpa using h2j), List.getElem_map]
    simp [BitString.length_of_mem_support_uniformList hmem]

/-- Concrete 2-query `Game.SuccWithin` refutation against `(lamportScheme f hf).eufCmaGame` for
every `f` (`hf`) and any resource predicate admitting `lamportTwoQueryForger` at some `n ≥ 2`
with `ε n r < 1` (in particular, `Game.WithinQueries n q` and `Game.WithinAllQueries n q` for all
`q ≥ 2`). -/
theorem not_succWithin_eufCmaGame_lamport {Resource : Type*} {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hn : 2 ≤ n) (hw : Within n r lamportTwoQueryForger) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval ((lamportScheme f hf).eufCmaGame A m)) Within ε := by
  refine Game.SuccWithin.not_of_lt n r lamportTwoQueryForger hw ?_
  rwa [Game.succProbability_eq_one_iff.mpr (eval_eufCmaGame_lamportTwoQueryForger_eq_one hf hn)]

/-- Unconditional asymptotic separation between `OneTimeEUFCMA` and `EUFCMA`: for **every**
polynomial-time function `f` (even when `f` is one-way), `lamportScheme f hf` is never `EUFCMA`. -/
theorem not_eufCMA_lamport {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) : ¬ (lamportScheme f hf).EUFCMA := by
  intro heuf
  refine not_negligible_const one_ne_zero ?_
  refine negligible_of_eventually_le
    (heuf.negligible lamportTwoQueryForger isOraclePPT_lamportTwoQueryForger) ?_
  exact Filter.eventually_atTop.mpr ⟨2, fun n hn =>
    (Game.succProbability_eq_one_iff.mpr
      (eval_eufCmaGame_lamportTwoQueryForger_eq_one hf hn)).ge⟩

private def tailTrue : List Bool → List Bool
  | [] => [true]
  | b :: xs => true :: b :: tailTrue xs

private theorem undelimit_dropDelimited_tailTrue (x : List Bool) :
    undelimit (tailTrue x) = x ∧ dropDelimited (tailTrue x) = [] := by
  induction x with
  | nil => simp [tailTrue]
  | cons b xs ih =>
    simp [tailTrue, undelimit_true_cons_cons, dropDelimited_true_cons_cons, ih]

private theorem frames_tailTrue (x : List Bool) : frames (tailTrue x) = [x] := by
  have hne : tailTrue x ≠ [] := by cases x <;> simp [tailTrue]
  rw [frames_of_ne_nil hne, (undelimit_dropDelimited_tailTrue x).1,
    (undelimit_dropDelimited_tailTrue x).2, frames_nil]

private theorem tailTrue_eq_dropLast_append (x : List Bool) :
    tailTrue x = (delimit x).dropLast ++ [true] ∧ tailTrue x ≠ delimit x := by
  induction x with
  | nil => simp [tailTrue, delimit]
  | cons b xs ih =>
    have hne : delimit xs ≠ [] := by rw [← List.length_pos_iff_ne_nil]; enc_len
    rw [tailTrue, delimit_cons, List.dropLast_cons_of_ne_nil (by simp),
      List.dropLast_cons_of_ne_nil hne, List.cons_append, List.cons_append]
    exact ⟨by simp [ih.1], fun h => ih.2 (by simpa [List.cons.injEq] using h)⟩

private theorem encList_bits_append (u v : List (List Bool)) :
    encList encBits (u ++ v) = encList encBits u ++ encList encBits v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [encList_cons, ih, List.append_assoc]

private theorem frames_encList_append_tailTrue (w : List (List Bool)) (x : List Bool) :
    frames (encList encBits w ++ tailTrue x) = w ++ [x] := by
  induction w with
  | nil => simp [frames_tailTrue]
  | cons a u ih =>
    rw [encList_cons, encBits_apply, List.append_assoc, frames_delimit_append, ih, List.cons_append]

/-- Non-canonical tail malleability of `frames`: for any nonempty list `l`, flipping the final
delimiter bit of `encList encBits l` produces a distinct word with identical `frames`. -/
theorem frames_dropLast_append_true_of_ne_nil {l : List (List Bool)} (hl : l ≠ []) :
    frames ((encList encBits l).dropLast ++ [true]) = l ∧
      (encList encBits l).dropLast ++ [true] ≠ encList encBits l := by
  obtain ⟨w, x, rfl⟩ : ∃ w x, l = w ++ [x] :=
    ⟨l.dropLast, l.getLast hl, (List.dropLast_append_getLast hl).symm⟩
  have henc : encList encBits (w ++ [x]) = encList encBits w ++ delimit x := by
    rw [encList_bits_append, encList_cons, encList_nil, encBits_apply, List.append_nil]
  have hne : delimit x ≠ [] := by rw [← List.length_pos_iff_ne_nil]; enc_len
  rw [henc, List.dropLast_append_of_ne_nil hne, List.append_assoc,
    ← (tailTrue_eq_dropLast_append x).1]
  exact ⟨frames_encList_append_tailTrue w x,
    fun h => (tailTrue_eq_dropLast_append x).2 (List.append_cancel_left h)⟩

/-- 1-query signature-malleability forger against `lamportScheme` in `oneTimeSufCmaExperiment`:
queries `0^n` (taking up to `lamportSigLen n` bits) and outputs
`(0^n, sig.take (sig.length - 1) ++ [true])`. -/
@[expose] def lamportMalleableForger : Forger :=
  fun n _ => do
    let msg := List.replicate n false
    let sig ← List.take (lamportSigLen n) <$> ProbOracleComp.query ((), msg)
    return (msg, sig.take (sig.length - 1) ++ [true])

/-- `lamportMalleableForger` issues `1` external signing query at every `(n, pk)`. -/
theorem withinAllQueries_lamportMalleableForger (n : ℕ) :
    Game.WithinAllQueries n 1 lamportMalleableForger :=
  fun _ =>
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query ((), List.replicate n false))).bind fun _ => .pure _ 0

/-- `lamportMalleableForger` is uniformly strict oracle PPT. -/
theorem isOraclePPT_lamportMalleableForger :
    IsOraclePPT (encProd encBits encBits) lamportMalleableForger := by
  have _ := IsOraclePPTOn.query_take () (limit := fun p : ℕ × List Bool => lamportSigLen p.1)
    (request := fun p : ℕ × List Bool => List.replicate p.1 false)
    (by fun_prop) computable_lamportSigLen
  realize_ppt [lamportMalleableForger]

/-- **Concrete `1`-query SUF-CMA failure of `lamportScheme` (`1 ≤ n`)**: for every `f` (`hf`) and
every `1 ≤ n`, `lamportMalleableForger` wins
`((lamportScheme f hf).toScheme n).oneTimeSufCmaExperiment` with exact probability `1`. -/
theorem eval_oneTimeSufCmaExperiment_lamportMalleableForger_eq_one {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {n : ℕ} (hn : 1 ≤ n) :
    ProbComp.eval (((lamportScheme f hf).toScheme n).oneTimeSufCmaExperiment
      (lamportMalleableForger.toTyped n)) = PMF.pure true := by
  rw [Signature.Scheme.oneTimeSufCmaExperiment, eval_forgeExperiment_eq,
    show ((lamportScheme f hf).toScheme n).keyGen = lamportKeyGen f n from rfl, lamportKeyGen]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun skWords hsk => ?_
  obtain ⟨hskLen, hskElem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hsk
  have hlen : (List.replicate n false).length = n := List.length_replicate
  set sigWords := (List.range n).map fun i =>
    skWords.getD (2 * i + ((List.replicate n false).getD i false).toNat) []
  have htake : List.take (lamportSigLen n) (encList encBits sigWords) = encList encBits sigWords :=
    List.take_of_length_le (lamportSign_sigWords_length_le hskLen hskElem hlen)
  have hsign : ((lamportScheme f hf).toScheme n).sign (encList encBits skWords)
      (List.replicate n false) = pure (encList encBits sigWords) := by
    simp [SignatureScheme.toScheme, lamportScheme, lamportSign, frames_encList,
      List.map_id, hskLen, hlen, sigWords]
  have hne : sigWords ≠ [] := by rw [← List.length_pos_iff_ne_nil]; simp [sigWords]; omega
  obtain ⟨hframes, hsigNe⟩ := frames_dropLast_append_true_of_ne_nil hne
  have hver : lamportVerify f (encList encBits (skWords.map f)) (List.replicate n false)
      ((encList encBits sigWords).dropLast ++ [true]) = true := by
    have hkey : (encList encBits (skWords.map f), encList encBits skWords) ∈
        (ProbComp.eval (lamportKeyGen f n)).support := by
      simp only [lamportKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff]
      exact ⟨skWords, hsk, rfl⟩
    have hsigMem : encList encBits sigWords ∈
        (ProbComp.eval
          (lamportSign (encList encBits skWords) (List.replicate n false))).support := by
      simp [lamportSign, frames_encList, List.map_id, hskLen, hlen, sigWords]
    have horig := lamportVerify_lamportSign f n _ hkey (List.replicate n false) hlen
      (encList encBits sigWords) hsigMem
    simpa [lamportVerify, hframes, frames_encList] using horig
  simp only [lamportMalleableForger, Forger.toTyped, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.sumHandler,
    ProbOracleComp.query, OracleComp.interpret_pure]
  rw [show (OracleComp.query (Sum.inr (List.replicate n false)) :
      ProbOracleComp (fun _ : List Bool => List Bool) (List Bool)) =
      ProbOracleComp.query (List.replicate n false) from rfl]
  simp only [ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    ProbOracleComp.logOracle_run, Signer.oneTime_nil, Signer.ofSign_apply, hsign,
    StateT.run_bind, StateT.run_map, StateT.run_pure, SignatureScheme.toScheme_verify,
    show (lamportScheme f hf).verify = lamportVerify f from rfl, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, pmf_norm, htake, ← List.dropLast_eq_take, freshPair,
    hver, hsigNe, List.nil_append, List.mem_singleton, Prod.mk.injEq, and_false,
    not_false_eq_true, decide_true, hlen, beq_self_eq_true, Bool.true_and]

/-- Concrete `1`-query `Game.SuccWithin` refutation against
`((lamportScheme f hf).toScheme n).oneTimeSufCmaExperiment` at every `1 ≤ n`. -/
theorem not_succWithin_oneTimeSufCmaExperiment_lamport {Resource : Type*}
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hn : 1 ≤ n) (hw : Within n r lamportMalleableForger) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval
        (((lamportScheme f hf).toScheme m).oneTimeSufCmaExperiment (A.toTyped m))) Within ε := by
  refine Game.SuccWithin.not_of_lt n r lamportMalleableForger hw ?_
  rwa [Game.succProbability_eq_one_iff.mpr
    (eval_oneTimeSufCmaExperiment_lamportMalleableForger_eq_one hf hn)]

end Cslib.Crypto
