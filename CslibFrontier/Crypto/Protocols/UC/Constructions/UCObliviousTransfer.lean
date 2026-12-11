/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.CorruptSender
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.HonestSender
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Sampling
import CslibFrontier.Probability.PMF.Bind

/-!
# CRS-Hybrid 1-out-of-2 Oblivious Transfer: Fair-Coin (`sampleExp`) Protocol and Concrete DDH Bounds

This module assembles the honest-run completeness and abort correctness for both the ideal-sampling
protocol `pvwOTProtocolIdeal` and the fair-coin (`PrimeOrderGroupFamily.sampleExp`) sanitized
protocol `pvwOTProtocol`, the statistical switching bridge (`advantage_pvwOTProtocol_ideal_le`),
exact `0`-error simulation for `pvwOTProtocolIdeal` under a corrupted sender, and concrete
DDH-advantage bounds (`DDHAdv + q⁻¹`) for `pvwOTProtocolIdeal` under an honest sender — for a
shifted-key variant of the dual-mode DDH cryptosystem of [PeikertVaikuntanathanWaters2008]
(Sections 3–5; locator not verified) against `fot Bool` with simulator `pvwOTSimIdeal` and the
dummy adversary across all four static corruption sets in the single-session local
$\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model
(`CslibFrontier.Crypto.Protocols.UC.Execution`, #8377 / #5293). These concrete bounds are a step
towards a positive counterpart of the plain-model impossibility result
`not_realizes_fot_of_plainSenderOT` in `CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean`:
no `IsPPT`, `UC.Realizes`, or `UC.Computational.EmulatesOn` statement is proved here.

## Model and scope

* **Not Canetti (2020) ITM UC:** All bounds hold in Frontier's static-corruption, pull-based,
  single-session local `fcrs`-hybrid port model for every environment (no call bound is assumed).
* **Concrete advantage reduction (no `IsPPT` hypothesis; no `IsPPT` certificate is proved here):**
  Because `PrimeOrderGroupFamily.DDH` requires a uniform strict-PPT witness
  `DDHDistinguisher.IsPPT`, whereas `UC.EmulatesWithin` / `UC.RealizesWithin` / `UC.Realizes`
  quantify over computationally unbounded environments, the unified four-corruption theorems state
  concrete advantage inequalities directly against `pvwDDHDistinguisher` (in the same concrete
  reduction style as `CRSCommitment.Security`'s `advantage_crsCommit_dummy_le`). No unproved
  `DDHDistinguisher.IsPPT` hypothesis is assumed, and the efficiency witness of the reduction is
  deferred to follow-up work tracked in #8377 / #5293. Exact `0`-error simulation for
  `pvwOTProtocolIdeal` holds unconditionally even for unbounded environments whenever `0 ∈ C`
  (`C = {0}` or `C = {0, 1}`).
  Alongside `pvwOTProtocolIdeal`, the fair-coin (`PrimeOrderGroupFamily.sampleExp`) sanitized
  protocol `pvwOTProtocol` satisfies exact probability-1 completeness and abort correctness, and
  `advantage_pvwOTProtocol_ideal_le` bounds its distinguishing distance from `pvwOTProtocolIdeal`
  by `(2 + (if 1 ∈ C then 0 else 1) + (if 0 ∈ C then 0 else 4)) / 2 ^ κ` (`7 / 2 ^ κ`, `3 / 2 ^ κ`,
  `6 / 2 ^ κ`, `2 / 2 ^ κ` on `∅`, `{0}`, `{1}`, `{0, 1}`). It is built so that strict-PPT (`IsPPT`)
  certificates can be proved; no `IsPPT` certificate, simulator `sampleExp` upgrade, or
  `UC.Computational.EmulatesOn` theorem is proved in this module (#8377 / #5293).
* **Authenticated channels and validation:** Honest-party messages on `1 → 0` (`deliverPK`) and
  `0 → 1` (`deliverCT`) are delivered authentically. Corrupted-receiver keys are validated with
  `DecodablePrimeOrderGroupFamily.isElem` on both coordinates; honest receiver `1` applies total
  word decryption without validating sender ciphertexts and never aborts on malformed words.
* **Explicit abort:** `PVWNetQ.abort` mirrors `fot`'s explicit `OTBackdoor.abort` / `.aborted`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.honestPVWOTEnv`: canonical 7-step honest-execution environment.
* `Cslib.Crypto.Protocols.UC.abortPVWOTEnv`: canonical abort-execution environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_honest_complete_ideal`,
  `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_honest_complete`: honest-run completeness with
  probability `1` for both `pvwOTProtocolIdeal` and the fair-coin (`sampleExp`) sanitized protocol
  `pvwOTProtocol` for every `msgs : OTMessages Bool`, `b : Bool`, `κ`, and `z`.
* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_abort_complete_ideal`,
  `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_abort_complete`: on the canonical abort schedule
  `abortPVWOTEnv` (`send`, `choose`, `abort`, `query`, `C = ∅`, honest receiver), `PVWNetQ.abort`
  delivers `some .aborted` with probability `1` for both `pvwOTProtocolIdeal` and `pvwOTProtocol`.
* `Cslib.Crypto.Protocols.UC.advantage_pvwOTProtocol_ideal_le`: statistical switching bound
  (re-exported from `Sampling.lean`) between `pvwOTProtocol` and `pvwOTProtocolIdeal`, equal to
  `7 / 2 ^ κ` (`∅`), `3 / 2 ^ κ` (`{0}`), `6 / 2 ^ κ` (`{1}`), or `2 / 2 ^ κ` (`{0, 1}`).
* `Cslib.Crypto.Protocols.UC.advantage_pvwOT_dummy_sampled_le_ideal`: unified 4-corruption concrete
  bound for `pvwOTProtocolIdeal` against `dummyAdversary` under any auxiliary-input sampler `draw`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified; dual-mode
  cryptosystems, generic UC OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open scoped NNReal

/-! ### Honest completeness and abort correctness -/

/-- Canonical 7-step honest-execution environment (`C = ∅`) for `pvwOTProtocolIdeal` and
`pvwOTProtocol`: sender `0` submits `msgs`, receiver `1` submits `b`, the dummy adversary relays
`pk` and `ct`, and receiver `1` checks that its output is `some (.delivered (msgs.select b))`. -/
@[expose] def honestPVWOTEnv (msgs : OTMessages Bool) (b : Bool) : PVWEnvironment := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (0, .send msgs))
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .choose b))
  let rpk ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl .readPK)))
  match rpk with
  | .inr (.inl (.pk (some pk))) =>
    let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl (.deliverPK pk))))
    let rct ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl .readCT)))
    match rct with
    | .inr (.inl (.ct (some ct))) =>
      let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl (.deliverCT ct))))
      let out ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .query))
      return decide (out = some (.delivered (msgs.select b)))
    | _ => return false
  | _ => return false

/-- Canonical abort environment (`C = ∅`) for `pvwOTProtocolIdeal` and `pvwOTProtocol`: sender `0`
submits `msgs`, receiver `1` submits `b`, the adversary aborts, and receiver `1` checks for
`some .aborted`. -/
@[expose] def abortPVWOTEnv (msgs : OTMessages Bool) (b : Bool) : PVWEnvironment := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (0, .send msgs))
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .choose b))
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl .abort)))
  let out ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .query))
  return decide (out = some .aborted)

private theorem runFrom_fixedCRS_honest (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (msgs : OTMessages Bool) (b : Bool) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
    ((pvwFixedCRSMachine F desc crs ∅).run (honestPVWOTEnv msgs b 0 [])).eval = PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
  let M := pvwFixedCRSMachine F desc crs ∅
  change Machine.closeEval (M.link (honestPVWOTEnv msgs b 0 [])) = _
  simp only [Machine.link, honestPVWOTEnv, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, M, pvwFixedCRSMachine, pvwSampleEncPair, Finset.notMem_empty, h10,
    ↓reduceIte, StateT.run, pure_bind, bind_assoc, Machine.closeEval_bind, Machine.closeEval_sample,
    Machine.closeEval_pure, Machine.closeEval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, Option.map_some, beq_self_eq_true, Bool.or_true, PMF.map_bind,
    PMF.pure_map]
  have hconst : ∀ r s₀ t₀ s₁ t₁ : ℕ,
      PMF.pure (decide (some (OTOutput.delivered (pvwDecrypt F.toPrimeOrderGroupFamily desc b r
        (pvwEncryptPair F.toPrimeOrderGroupFamily desc crs
          (pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r) s₀ t₀ s₁ t₁ msgs))) =
        some (.delivered (msgs.select b)))) = PMF.pure true := fun r s₀ t₀ s₁ t₁ => by
    rw [pvw_decrypt_correct F.toPrimeOrderGroupFamily desc α y (α * y) b r s₀ t₀ s₁ t₁ msgs,
      decide_eq_true rfl]
  simp only [hconst, PMF.bind_const]

private theorem runFrom_fixedCRSSampled_honest (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (κ : ℕ) (msgs : OTMessages Bool) (b : Bool) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
    ((pvwFixedCRSMachineSampled F desc crs κ ∅).run (honestPVWOTEnv msgs b 0 [])).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  change Machine.closeEval ((pvwFixedCRSMachineSampled F desc
    (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)) κ ∅).link
    (honestPVWOTEnv msgs b 0 [])) = _
  simp only [Machine.link, honestPVWOTEnv, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, pvwFixedCRSMachineSampled, pvwStep, Finset.notMem_empty, h10,
    ↓reduceIte, StateT.run, pure_bind, bind_assoc, sanitizePVWState, pvwClampCRS_crsOfExponents,
    Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure, Machine.closeEval_map,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    Option.map_none, Option.map_some, pvwClampRecvMsg_idem, pvwClampSendMsg_idem, beq_self_eq_true,
    Bool.or_true, PMF.map_bind, PMF.pure_map, Nat.mod_mod]
  have hconst : ∀ r s₀ t₀ s₁ t₁ : ℕ,
      let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
      let pk := pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (pvwChoosePK F.toPrimeOrderGroupFamily desc crs b (r % F.order desc))
      let ct := pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (pvwEncryptPair F.toPrimeOrderGroupFamily desc crs pk s₀ t₀ s₁ t₁ msgs)
      PMF.pure (decide (some (OTOutput.delivered
        (pvwDecrypt F.toPrimeOrderGroupFamily desc b (r % F.order desc) ct)) =
        some (.delivered (msgs.select b)))) = PMF.pure true := fun r s₀ t₀ s₁ t₁ => by
    have hpk := pvwClampRecvMsg_choosePK F.toPrimeOrderGroupFamily desc α y (α * y) b
      (r % F.order desc)
    have hct : pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (pvwEncryptPair F.toPrimeOrderGroupFamily desc
          (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y))
          (pvwChoosePK F.toPrimeOrderGroupFamily desc
            (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)) b (r % F.order desc))
          s₀ t₀ s₁ t₁ msgs) =
        pvwEncryptPair F.toPrimeOrderGroupFamily desc
          (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y))
          (pvwChoosePK F.toPrimeOrderGroupFamily desc
            (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)) b (r % F.order desc))
          s₀ t₀ s₁ t₁ msgs := by
      have hpk' := pvwChoosePK_crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y) b
        (r % F.order desc)
      rw [hpk']
      cases b <;>
        exact pvwClampSendMsg_encryptPair F.toPrimeOrderGroupFamily desc α y (α * y) _ _
          s₀ t₀ s₁ t₁ msgs
    dsimp only
    rw [hpk, hct, pvw_decrypt_correct F.toPrimeOrderGroupFamily desc α y (α * y) b
      (r % F.order desc) s₀ t₀ s₁ t₁ msgs, decide_eq_true rfl]
  simp only [hconst, PMF.bind_const]

/-- Library construction (no cited result; ideal-sampling concrete step towards
[PeikertVaikuntanathanWaters2008] in this library's static-corruption port model): honest-run
completeness of `pvwOTProtocolIdeal` in the static-corruption, pull-based `fcrs`-hybrid port model
with exact uniform exponent sampling (#8377 / #5293). With `C = ∅` and the dummy adversary relaying
`pk` and `ct`, honest receiver `1` recovers `some (.delivered (msgs.select b))` with probability
`1` for every `msgs`, `b`, `κ`, and `z`. -/
theorem eval_exec_pvwOT_honest_complete_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) ∅ (honestPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS, pvwRealCRS_eval]
  simp only [PMF.bind_bind, PMF.pure_bind]
  have h : ∀ α y : ZMod (F.order (d κ)),
      ((pvwFixedCRSMachine F (d κ)
        (pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) ∅).run
          (honestPVWOTEnv msgs b κ z)).eval = PMF.pure true :=
    fun α y => runFrom_fixedCRS_honest F (d κ) α y msgs b
  simp only [h, PMF.bind_const]

/-- Library construction (no cited result): honest-run completeness of the fair-coin (`sampleExp`)
sanitized protocol `pvwOTProtocol` in the static-corruption, pull-based `fcrs`-hybrid port model
(#8377 / #5293). With `C = ∅` and the dummy adversary relaying `pk` and `ct`, honest receiver `1`
recovers `some (.delivered (msgs.select b))` with exact probability `1` for every `msgs`, `b`, `κ`,
and `z`. -/
theorem eval_exec_pvwOT_honest_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (honestPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS]
  have h : ∀ crs ∈ (pvwCRS F.toPrimeOrderGroupFamily d κ).eval.support,
      ((pvwFixedCRSMachineSampled F (d κ) crs κ ∅).run (honestPVWOTEnv msgs b κ z)).eval =
        PMF.pure true := fun crs hcrs => by
    obtain ⟨α, y, rfl⟩ := exists_exponents_of_mem_support_pvwCRS F.toPrimeOrderGroupFamily d κ hcrs
    exact runFrom_fixedCRSSampled_honest F (d κ) α y κ msgs b
  rw [Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) h, PMF.bind_const]

/-- Library construction (no cited result; ideal-sampling concrete step towards
[PeikertVaikuntanathanWaters2008] in this library's static-corruption port model): explicit abort
correctness of `pvwOTProtocolIdeal` in the static-corruption, pull-based `fcrs`-hybrid port model
with exact uniform exponent sampling (#8377 / #5293). Running `abortPVWOTEnv` (`send`, `choose`,
`abort`, `query`, `C = ∅`, honest receiver) yields `some .aborted` with probability `1`. -/
theorem eval_exec_pvwOT_abort_complete_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS]
  have h : ∀ crs : PVWCRS,
      ((pvwFixedCRSMachine F (d κ) crs ∅).run (abortPVWOTEnv msgs b κ z)).eval = PMF.pure true := by
    intro crs
    change Machine.closeEval ((pvwFixedCRSMachine F (d κ) crs ∅).link
      (abortPVWOTEnv msgs b κ z)) = _
    simp only [Machine.link, abortPVWOTEnv, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, pvwFixedCRSMachine, Finset.notMem_empty, h10, ↓reduceIte, StateT.run,
      pure_bind, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
      Machine.closeEval_map, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map, eq_self, decide_true, PMF.bind_const]
  simp only [h, PMF.bind_const]

/-- Library construction (no cited result): explicit abort correctness of the fair-coin
(`sampleExp`) sanitized protocol `pvwOTProtocol` in the static-corruption, pull-based `fcrs`-hybrid
port model (#8377 / #5293). Running `abortPVWOTEnv` (`send`, `choose`, `abort`, `query`, `C = ∅`,
honest receiver) yields `some .aborted` with exact probability `1`. -/
theorem eval_exec_pvwOT_abort_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS]
  have h : ∀ crs : PVWCRS,
      ((pvwFixedCRSMachineSampled F (d κ) crs κ ∅).run (abortPVWOTEnv msgs b κ z)).eval =
        PMF.pure true := by
    intro crs
    change Machine.closeEval ((pvwFixedCRSMachineSampled F (d κ) crs κ ∅).link
      (abortPVWOTEnv msgs b κ z)) = _
    simp only [Machine.link, abortPVWOTEnv, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, pvwFixedCRSMachineSampled, pvwStep, Finset.notMem_empty, h10,
      ↓reduceIte, StateT.run, sanitizePVWState, Option.map_none, Machine.closeEval_bind,
      Machine.closeEval_sample, Machine.closeEval_pure, Machine.closeEval_map, ProbComp.eval_map,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map, eq_self, decide_true, PMF.bind_const]
  simp only [h, PMF.bind_const]

/-! ### Unified four-corruption concrete advantage bounds -/

/-- Library construction (no cited result; ideal-sampling concrete step towards
[PeikertVaikuntanathanWaters2008] in this library's static-corruption port model): unified
four-corruption concrete distinguishing advantage bound for `pvwOTProtocolIdeal` against `fot Bool`
with the single straight-line simulator `pvwOTSimIdeal` for the dummy adversary under any
auxiliary-input sampler `draw`, in the static-corruption, pull-based single-session local
`fcrs`-hybrid port model for every environment `Z` (no call bound is assumed), with authenticated
honest channels, `DecodablePrimeOrderGroupFamily.isElem` validation on adversarial keys, explicit
abort, and exact uniform exponent sampling (`pvwUnifExp`). The bound is `0` if `0 ∈ C` (`{0}`,
`{0, 1}`), otherwise the DDH advantage of `pvwDDHDistinguisher F C Z draw` plus `(F.order (d κ))⁻¹`
(`∅`, `{1}`). No `DDHDistinguisher.IsPPT` hypothesis is assumed, and the efficiency witness of the
reduction is not proved here; strict-PPT certificates (switching `pvwUnifExp` to
`PrimeOrderGroupFamily.sampleExp`) and asymptotic `UC.Computational.EmulatesOn` composition are
deferred to follow-up work tracked in #8377 / #5293. -/
theorem advantage_pvwOT_dummy_sampled_le_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C : Finset (Fin 2)) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval) ≤
      if (0 : Fin 2) ∈ C then 0
      else
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F C Z draw) κ)
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F C Z draw) κ) +
        (F.order (d κ) : ℝ≥0)⁻¹ := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]
    have heq : ((draw κ).eval.bind fun z =>
          (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval) =
        ((draw κ).eval.bind fun z =>
          (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval) :=
      congrArg _ (funext fun z => eval_exec_pvwOT_corruptSender_ideal F d h0 Z κ z)
    rw [heq, Game.advantage_self]
  · simp only [h0, ↓reduceIte]
    exact advantage_pvwOT_honestSender_ideal F d h0 Z draw κ

end Cslib.Crypto.Protocols.UC
