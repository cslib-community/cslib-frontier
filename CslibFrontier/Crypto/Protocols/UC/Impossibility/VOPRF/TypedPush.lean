/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.VOPRF
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete

/-!
# Statically Typed `UC.TypedPush` Lift of Plain-Model UC VOPRF Impossibility

This module lifts the plain-model UC impossibility and concrete trade-offs of
`CslibFrontier.Crypto.Protocols.UC.Impossibility.VOPRF` into the statically typed three-role
pull-to-push bridge `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, `PullBridgeConcrete.lean`,
`Concrete.lean`).

This is an original library formalization (no external theorem claimed).

## Model boundaries

* Embedded pull components only (`ucEnvComp`, `ucAdvComp`, `ucProtoComp`), not arbitrary native
  push components or interactive Turing-machine UC.
* Inherits the `PlainVOPRFProtocol` and `fvoprf` call-bounded static-corruption (`C = {0}`) model
  boundaries documented in `CslibFrontier/Crypto/Protocols/UC/Impossibility/VOPRF.lean`.
* Fuel sharpness is witnessed at `bZ = 1`, `tA = 1` on `pushProbeEnv (.inr (.inl .status))`
  (`4` vs `5 = ucPullBridgeFuel 1 1`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.voprfEnvExtQueries`: external-query bound
  `1 + 2 * inputs.length * (P.extraRounds + 2)` of `corruptServerEnv P inputs`.
* `Cslib.Crypto.Protocols.UC.TypedPush.voprfAttackFuel`: sufficient scheduler step budget
  `ucPullBridgeFuel (voprfEnvExtQueries P inputs) tA`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_plainVOPRF_corruptServer_typedPush`:
  reachable-run sampling budget for `PlainVOPRFProtocol` in `ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plainVOPRF_corruptServer_typedPush_none_eq_zero`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_fvoprf_corruptServer_typedPush_none_eq_zero`:
  zero timeout probability at sufficient fuel on both real and ideal sides.
* `Cslib.Crypto.Protocols.UC.TypedPush.multiAcceptProb_le_ideal_add_typedPush_advantage`,
  `Cslib.Crypto.Protocols.UC.TypedPush.multiAcceptProb_le_of_typedPush_indistinguishableWithin`:
  concrete `ucTypedPushGame` quantitative trade-offs.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_indistinguishableWithin_fvoprf`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_realizes_fvoprf`: concrete and asymptotic
  `UC.TypedPush` impossibilities against `fvoprf`.
* `Cslib.Crypto.Protocols.UC.TypedPush.plainVOPRF_typedPush_lowFuel_sharpness`: exact `4` vs `5`
  real-side scheduler fuel sharpness.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Polynomial
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.VOPRF
open scoped NNReal

/-- External-query budget `1 + 2 * inputs.length * (P.extraRounds + 2)` of
`corruptServerEnv P inputs`. -/
@[expose] def voprfEnvExtQueries {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (inputs : List (List Bool)) : ℕ :=
  1 + 2 * inputs.length * (P.extraRounds + 2)

/-- Sufficient scheduler step budget for running `corruptServerEnv P inputs` in
`ucTypedPushSystem` against a `tA`-external-query-bounded adversary or simulator. -/
@[expose] def voprfAttackFuel {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (inputs : List (List Bool)) (tA : ℕ) : ℕ :=
  ucPullBridgeFuel (voprfEnvExtQueries P inputs) tA

private theorem dummyAdversary_extQueryBounded {n : ℕ} {NetQ NetR : Type}
    (κ : ℕ) (C : Finset (Fin n)) (q : _) (s : (dummyAdversary n NetQ NetR κ C).State) :
    ProbOracleComp.IsQueryBounded (((dummyAdversary n NetQ NetR κ C).handle q).run s) 1 := by
  change ProbOracleComp.IsQueryBounded
    ((fun a => (a, s)) <$> ProbOracleComp.query (spec := netSpec NetQ NetR) q) 1
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query q)

/-- Reachable-run sampling budget for `ucTypedPushSystem` running `corruptServerEnv P inputs`
against `P.toProtocol` and `dummyAdversary` at `C = {0}`. -/
theorem isQueryBounded_run_plainVOPRF_corruptServer_typedPush {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) {inputs : List (List Bool)}
    {κ tP bK bE bIS bSM : ℕ} (z : List Bool) (fuel : ℕ)
      (hP : (P.toProtocol κ {0}).IsBounded tP)
    (hK : (P.keygen κ).IsQueryBounded bK)
    (hE : ∀ sk inp, (P.serverDirect κ sk inp).IsQueryBounded bE)
    (hIS : ∀ sk, (P.initServer κ sk).IsQueryBounded bIS)
    (hSM : ∀ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM) :
    let tZ := bK + inputs.length * (bE + bIS + (P.extraRounds + 1) * (bSM + 2) + 2) + 1
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) {0}
      (corruptServerEnv P inputs) κ) z fuel).IsQueryBounded
      (1 + tP + fuel * max tZ (max 1 tP)) := by
  intro tZ
  have hD : (dummyAdversary 2
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS))
      κ {0}).IsBounded 1 := by
    simpa using dummyAdversary_polyBounded 2 _ _ κ {0}
  exact isQueryBounded_run_ucTypedPushSystem hP hD
    (corruptServerEnv_isQueryBounded P inputs κ z hK hE hIS hSM) fuel

/-- Zero timeout probability on the real side at fuel `voprfAttackFuel P inputs 1 <= fuel`. -/
theorem eval_run_plainVOPRF_corruptServer_typedPush_none_eq_zero
    {Param Key Sk MsgC MsgS : Type} (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (inputs : List (List Bool)) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : voprfAttackFuel P inputs 1 ≤ fuel) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) {0}
      (corruptServerEnv P inputs) κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero P.toProtocol (dummyAdversary 2 _ _) {0}
    (corruptServerEnv P inputs) κ z (corruptServerEnv_extQueryBounded P inputs κ z)
    (dummyAdversary_extQueryBounded κ {0}) hfuel

/-- Zero timeout probability on the ideal side against `fvoprf` at fuel
`voprfAttackFuel P inputs tS <= fuel`. -/
theorem eval_run_fvoprf_corruptServer_typedPush_none_eq_zero
    {Param Key Sk MsgC MsgS : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (S0 : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
    (inputs : List (List Bool)) (κ : ℕ) (z : List Bool) {tS fuel : ℕ}
    (hS_ext : ∀ q s, ProbOracleComp.IsQueryBounded (((S0 κ {0}).handle q).run s) tS)
    (hfuel : voprfAttackFuel P inputs tS ≤ fuel) :
    (run (ucTypedPushSystem (fvoprf gen outBits).toProtocol S0 {0}
      (corruptServerEnv P inputs) κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero (fvoprf gen outBits).toProtocol S0 {0}
    (corruptServerEnv P inputs) κ z (corruptServerEnv_extQueryBounded P inputs κ z) hS_ext hfuel

/-- Quantitative `ucTypedPushGame` trade-off at `C = {0}` when real and ideal fuel budgets meet
`voprfAttackFuel`. -/
theorem multiAcceptProb_le_ideal_add_typedPush_advantage
    {Param Key Sk MsgC MsgS : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (S0 : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
    {inputs : List (List Bool)} (hnodup : inputs.Nodup) (hne : inputs ≠ [])
    {tS fuelR fuelI : ℕ} (κ : ℕ) (z : List Bool)
    (hS : (S0 κ {0}).IsBounded tS)
    (hS_ext : ∀ q s, ProbOracleComp.IsQueryBounded (((S0 κ {0}).handle q).run s) tS)
    (hfR : voprfAttackFuel P inputs 1 ≤ fuelR)
    (hfI : voprfAttackFuel P inputs tS ≤ fuelI) :
    P.multiAcceptProb κ inputs ≤
      (((1 + 2 * inputs.length * (P.extraRounds + 1)) * tS : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ inputs.length +
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) (fun _ _ => fuelR)
          ⟨{0}, corruptServerEnv P inputs, z⟩ κ)
        (ucTypedPushGame (fvoprf gen outBits).toProtocol S0 (fun _ _ => fuelI)
          ⟨{0}, corruptServerEnv P inputs, z⟩ κ) := by
  have hR := ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) (fun _ _ => fuelR)
    (test := ⟨{0}, corruptServerEnv P inputs, z⟩)
    (corruptServerEnv_extQueryBounded P inputs κ z) (dummyAdversary_extQueryBounded κ {0}) hfR
  have hI := ucTypedPushGame_eq_ucGame (fvoprf gen outBits).toProtocol S0 (fun _ _ => fuelI)
    (test := ⟨{0}, corruptServerEnv P inputs, z⟩)
    (corruptServerEnv_extQueryBounded P inputs κ z) hS_ext hfI
  rw [hR, hI]
  exact multiAcceptProb_le_ideal_add_advantage gen outBits P S0 hnodup hne κ z hS

/-- Concrete `Game.IndistinguishableWithin` trade-off in `ucTypedPushGame` at `C = {0}`. -/
theorem multiAcceptProb_le_of_typedPush_indistinguishableWithin
    {Param Key Sk MsgC MsgS : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (S0 : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
    {inputs : List (List Bool)} (hnodup : inputs.Nodup) (hne : inputs ≠ [])
    {κ bK bE bIS bSM tS fuelR fuelI : ℕ} (z : List Bool)
    (hK : (P.keygen κ).IsQueryBounded bK)
    (hE : ∀ sk inp, (P.serverDirect κ sk inp).IsQueryBounded bE)
    (hIS : ∀ sk, (P.initServer κ sk).IsQueryBounded bIS)
    (hSM : ∀ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM)
    (hS : (S0 κ {0}).IsBounded tS)
    (hS_ext : ∀ q s, ProbOracleComp.IsQueryBounded (((S0 κ {0}).handle q).run s) tS)
    (hfR : voprfAttackFuel P inputs 1 ≤ fuelR)
    (hfI : voprfAttackFuel P inputs tS ≤ fuelI) {ε : ℕ → ℕ → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) (fun _ _ => fuelR))
      (ucTypedPushGame (fvoprf gen outBits).toProtocol S0 (fun _ _ => fuelI))
      (fun κ' q test => test.corrupted = {0} ∧
        OracleComp.IsQueryBounded (test.env κ' test.aux) q) ε) :
    P.multiAcceptProb κ inputs ≤
      (((1 + 2 * inputs.length * (P.extraRounds + 1)) * tS : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ inputs.length +
      ε κ (bK + inputs.length * (bE + bIS + (P.extraRounds + 1) * (bSM + 2) + 2) + 1) :=
  (multiAcceptProb_le_ideal_add_typedPush_advantage gen outBits P S0 hnodup hne κ z
    hS hS_ext hfR hfI).trans
    (add_le_add le_rfl (hind κ _ ⟨{0}, corruptServerEnv P inputs, z⟩
      ⟨rfl, corruptServerEnv_isQueryBounded P inputs κ z hK hE hIS hSM⟩))

/-- Concrete refutation of `ucTypedPushGame` `IndistinguishableWithin` at `C = {0}`. -/
theorem not_typedPush_indistinguishableWithin_fvoprf
    {Param Key Sk MsgC MsgS : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (S0 : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
    {inputs : List (List Bool)} (hnodup : inputs.Nodup) (hne : inputs ≠ [])
    {κ bK bE bIS bSM tS fuelR fuelI : ℕ} (z : List Bool)
    (hK : (P.keygen κ).IsQueryBounded bK)
    (hE : ∀ sk inp, (P.serverDirect κ sk inp).IsQueryBounded bE)
    (hIS : ∀ sk, (P.initServer κ sk).IsQueryBounded bIS)
    (hSM : ∀ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM)
    (hS : (S0 κ {0}).IsBounded tS)
    (hS_ext : ∀ q s, ProbOracleComp.IsQueryBounded (((S0 κ {0}).handle q).run s) tS)
    (hfR : voprfAttackFuel P inputs 1 ≤ fuelR)
    (hfI : voprfAttackFuel P inputs tS ≤ fuelI) {ε : ℕ → ℕ → ℝ≥0}
    (hgap : (((1 + 2 * inputs.length * (P.extraRounds + 1)) * tS : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ inputs.length +
      ε κ (bK + inputs.length * (bE + bIS + (P.extraRounds + 1) * (bSM + 2) + 2) + 1) <
      P.multiAcceptProb κ inputs) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) (fun _ _ => fuelR))
      (ucTypedPushGame (fvoprf gen outBits).toProtocol S0 (fun _ _ => fuelI))
      (fun κ' q test => test.corrupted = {0} ∧
        OracleComp.IsQueryBounded (test.env κ' test.aux) q) ε :=
  fun hind => not_lt_of_ge
    (multiAcceptProb_le_of_typedPush_indistinguishableWithin gen outBits P S0 hnodup hne z
      hK hE hIS hSM hS hS_ext hfR hfI hind) hgap

/-- Asymptotic impossibility of `ucTypedPushGame` realization against `fvoprf` at `C = {0}` for
every polynomial-call-bounded simulator `S0` when `1 <= outBits kappa` eventually and
`c <= P.multiAcceptProb kappa (seqInputs (kappa + 1))` eventually (`c > 0`). -/
theorem not_typedPush_realizes_fvoprf
    {Param Key Sk MsgC MsgS : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {P : PlainVOPRFProtocol Param Key Sk MsgC MsgS}
    {pK pE pIS pSM : Polynomial ℕ}
    (hK : ∀ κ, (P.keygen κ).IsQueryBounded (pK.eval κ))
    (hE : ∀ κ sk inp, (P.serverDirect κ sk inp).IsQueryBounded (pE.eval κ))
    (hIS : ∀ κ sk, (P.initServer κ sk).IsQueryBounded (pIS.eval κ))
    (hSM : ∀ κ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded (pSM.eval κ))
    (hbits : ∀ᶠ κ in Filter.atTop, 1 ≤ outBits κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop, c ≤ P.multiAcceptProb κ (seqInputs (κ + 1)))
    (S0 : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
    (pS : Polynomial ℕ) (hS_poly : S0.PolyBounded pS)
    (hS_ext : ∀ κ q s,
      ProbOracleComp.IsQueryBounded (((S0 κ {0}).handle q).run s) (pS.eval κ))
    (fuelR fuelI : ℕ → ℕ)
    (hfR : ∀ κ, voprfAttackFuel P (seqInputs (κ + 1)) 1 ≤ fuelR κ)
    (hfI : ∀ κ, voprfAttackFuel P (seqInputs (κ + 1)) (pS.eval κ) ≤ fuelI κ) :
    ¬ (∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
      ∀ Z : Environment 2 VOPRFInput (VOPRFOutput Param Key)
        (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
        (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)),
        Z.PolyBounded pZ → ∀ κ,
        Game.advantage
          (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) (fun _ _ => fuelR κ)
            ⟨{0}, Z, []⟩ κ)
          (ucTypedPushGame (fvoprf gen outBits).toProtocol S0 (fun _ _ => fuelI κ)
            ⟨{0}, Z, []⟩ κ) ≤ ν κ) := by
  intro hsim
  let pZ := pK + (X + 1) * (pE + pIS + C (P.extraRounds + 1) * (pSM + C 2) + C 2) + C 1
  obtain ⟨ν, hν_neg, hν⟩ := hsim pZ
  let q : Polynomial ℕ := (C 1 + C (2 * (P.extraRounds + 1)) * (X + 1)) * pS
  have hzero : Filter.Tendsto (fun κ : ℕ => ((q.eval κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) + ν κ)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_poly_mul_inv_two_pow_succ_zero q).add (by simpa using hν_neg 0)
  obtain ⟨κ, ⟨hκ_b, hκ_c⟩, hκ_lt⟩ :=
    ((hbits.and hcomplete).and (hzero.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ hκ_lt
  have hR := ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) (fun _ _ => fuelR κ)
    (test := ⟨{0}, corruptServerEnvSeq P, []⟩)
    (corruptServerEnv_extQueryBounded P (seqInputs (κ + 1)) κ [])
    (dummyAdversary_extQueryBounded κ {0}) (hfR κ)
  have hI := ucTypedPushGame_eq_ucGame (fvoprf gen outBits).toProtocol S0 (fun _ _ => fuelI κ)
    (test := ⟨{0}, corruptServerEnvSeq P, []⟩)
    (corruptServerEnv_extQueryBounded P (seqInputs (κ + 1)) κ [])
    (hS_ext κ) (hfI κ)
  have htr := multiAcceptProb_le_ideal_add_advantage gen outBits P S0
    (nodup_seqInputs (κ + 1)) (by intro h; have := congrArg List.length h; simp at this)
    κ [] (hS_poly κ {0})
  rw [length_seqInputs] at htr
  have hpow : ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ (κ + 1) ≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
    pow_le_pow_left (inv_anti₀ (by norm_num : (0 : ℝ≥0) < 2)
      (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hκ_b)) _
  have hqeq : ((q.eval κ : ℕ) : ℝ≥0) =
      (((1 + 2 * (κ + 1) * (P.extraRounds + 1)) * pS.eval κ : ℕ) : ℝ≥0) := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    norm_cast
    ring_nf
  have hadv := hν (corruptServerEnvSeq P) (corruptServerEnvSeq_polyBounded P hK hE hIS hSM) κ
  rw [hR, hI] at hadv
  exact hκ_c.trans (htr.trans (add_le_add
    (by rw [hqeq]; exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hadv))

/-- **Exact `4` vs `5 = ucPullBridgeFuel 1 1` real-side fuel sharpness:** on the one-query
environment `pushProbeEnv (.inr .status)`, `P.toProtocol` with `dummyAdversary` times out with
probability `1` at fuel `4` and `0` at fuel `5`. -/
theorem plainVOPRF_typedPush_lowFuel_sharpness {Param Key Sk MsgC MsgS : Type}
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS) (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) {0}
      (pushProbeEnv (n := 2) (In := VOPRFInput) (Out := VOPRFOutput Param Key)
        (.inr (.status : PlainVOPRFNetQ Param Key MsgC MsgS))) κ) z 4).eval none = 1 ∧
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) {0}
      (pushProbeEnv (n := 2) (In := VOPRFInput) (Out := VOPRFOutput Param Key)
        (.inr (.status : PlainVOPRFNetQ Param Key MsgC MsgS))) κ) z 5).eval none = 0 :=
  ⟨by rw [eval_run_typedPush_pushProbeEnv_four P.toProtocol {0} _ κ z]; simp [PMF.pure_apply],
    by rw [eval_run_typedPush_pushProbeEnv_five P.toProtocol {0} _ κ z le_rfl]
       simp [PMF.pure_apply]⟩

/-! ### Closed non-vacuous witnesses -/

private def echoPushVOPRF : PlainVOPRFProtocol Unit Bool Bool (List Bool) ℕ where
  keygen := fun _ => pure ((), false, false)
  serverDirect := fun _ _ x => pure (x.length % 2)
  extraRounds := 0
  ClientState := List Bool
  ServerState := Unit
  initClient := fun _ _ _ x => pure x
  clientMsg := fun _ _ cs => pure (cs, cs)
  clientRecv := fun _ _ ms cs => pure (some ms, cs)
  initServer := fun _ _ => pure ()
  serverMsg := fun _ _ _ mc ss => pure (mc.length % 2, ss)

-- Closed witness: fuel sharpness instantiated on echoPushVOPRF.
private example (κ : ℕ) :
    (run (ucTypedPushSystem echoPushVOPRF.toProtocol (dummyAdversary 2 _ _) {0}
      (pushProbeEnv (.inr .status)) κ) [] 4).eval none = 1 ∧
    (run (ucTypedPushSystem echoPushVOPRF.toProtocol (dummyAdversary 2 _ _) {0}
      (pushProbeEnv (.inr .status)) κ) [] 5).eval none = 0 :=
  plainVOPRF_typedPush_lowFuel_sharpness echoPushVOPRF κ []

-- Closed witness: echoPushVOPRF cannot be simulated in ucTypedPushGame against 1-bit fvoprf.
private example (S0 : ExecAdversary 2 VOPRFInput (VOPRFOutput Unit Bool)
    (VOPRFBackQ Bool) (VOPRFBackR Unit Bool)
    (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Unit Bool (List Bool) ℕ))
    (RoutedNetR (VOPRFOutput Unit Bool) (PlainVOPRFNetR Unit Bool (List Bool) ℕ)))
    (pS : Polynomial ℕ) (hS : S0.PolyBounded pS)
    (hS_ext : ∀ κ q s,
      ProbOracleComp.IsQueryBounded (((S0 κ {0}).handle q).run s) (pS.eval κ)) :
    ¬ (∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
      ∀ Z : Environment 2 VOPRFInput (VOPRFOutput Unit Bool)
        (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Unit Bool (List Bool) ℕ))
        (RoutedNetR (VOPRFOutput Unit Bool) (PlainVOPRFNetR Unit Bool (List Bool) ℕ)),
        Z.PolyBounded pZ → ∀ κ,
        Game.advantage
          (ucTypedPushGame echoPushVOPRF.toProtocol (dummyAdversary 2 _ _)
            (fun k _ => voprfAttackFuel echoPushVOPRF (seqInputs (k + 1)) 1) ⟨{0}, Z, []⟩ κ)
          (ucTypedPushGame (fvoprf (fun _ => pure ()) (fun _ => 1)).toProtocol S0
            (fun k _ => voprfAttackFuel echoPushVOPRF (seqInputs (k + 1)) (pS.eval k))
            ⟨{0}, Z, []⟩ κ) ≤
        ν κ) :=
  not_typedPush_realizes_fvoprf (fun _ => pure ()) (fun _ => 1) (P := echoPushVOPRF)
    (pK := 0) (pE := 0) (pIS := 0) (pSM := 0)
    (fun _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ _ _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    zero_lt_one (Filter.Eventually.of_forall fun κ => by
      have hts : ∀ xs, echoPushVOPRF.sampleTargets κ false xs =
          pure (xs.map fun x => (x, x.length % 2)) := fun xs => by
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [PlainVOPRFProtocol.sampleTargets]
          rw [show echoPushVOPRF.serverDirect κ false x = pure (x.length % 2) from rfl,
            pure_bind, ih, pure_bind]
          rfl
      have hloop : ∀ ts : List (List Bool × ℕ),
          (∀ pair ∈ ts, pair.2 = pair.1.length % 2) →
          echoPushVOPRF.multiEvalLoop κ () false false ts = pure true := fun ts h => by
        induction ts with
        | nil => rfl
        | cons pair rest ih =>
          rcases pair with ⟨x, y⟩
          have hp := h (x, y) List.mem_cons_self
          simp only at hp
          subst hp
          simpa [PlainVOPRFProtocol.multiEvalLoop, PlainVOPRFProtocol.evalRoundLoop,
            echoPushVOPRF] using ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
      have hrun : echoPushVOPRF.multiEvalRun κ (seqInputs (κ + 1)) = pure true := by
        dsimp only [PlainVOPRFProtocol.multiEvalRun]
        rw [show echoPushVOPRF.keygen κ = pure ((), false, false) from rfl, pure_bind,
          hts, pure_bind]
        exact hloop _ fun pair hp => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
          rfl
      rw [PlainVOPRFProtocol.multiAcceptProb, hrun]
      simp [Game.succProbability])
    S0 pS hS hS_ext _ _ (fun _ => le_rfl) (fun _ => le_rfl)

end Cslib.Crypto.Protocols.UC.TypedPush

end
