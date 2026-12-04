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
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete DDH Bounds for CRS-Hybrid 1-out-of-2 Oblivious Transfer

This module assembles honest-run completeness, abort correctness, statistical simulation for a
corrupted sender, and concrete DDH-advantage bounds (`DDHAdv + q⁻¹ + 25 / 2 ^ κ`) for an honest
sender, for `pvwOTProtocol` — a shifted-key variant of the dual-mode DDH cryptosystem of
[PeikertVaikuntanathanWaters2008] (Sections 3–5) using approximate fair-coin exponent sampling
(`PrimeOrderGroupFamily.sampleExp`) — against `fot Bool` with unified simulator `pvwOTSim` and
the dummy adversary across all four static corruption sets in the single-session local
$\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (`CslibFrontier.Crypto.Protocols.UC.Execution`,
#8377 / #5293).

Uniform strict-PPT certificates for `pvwOTSim` and `pvwDDHDistinguisher` and the resulting
asymptotic `UC.Computational.EmulatesOn` composition are proved in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Certificates.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Realize.lean`.

## Model and scope

* **Not Canetti (2020) ITM UC:** All bounds hold in Frontier's static-corruption, pull-based,
  single-session local `fcrs`-hybrid port model for every environment (no call bound is assumed).
* **Approximate fair-coin exponent sampling:** Every exponent draw in `pvwOTProtocol`,
  `pvwOTSim`, and `pvwDDHDistinguisher` uses `PrimeOrderGroupFamily.sampleExp` (statistical error
  `≤ 1 / 2 ^ κ` per draw). When `0 ∈ C`, the distinguishing advantage is `0` (`C = {0, 1}`) or at
  most `2 / 2 ^ κ` (`C = {0}`); when `0 ∉ C`, it is at most
  `DDHAdv + (F.order (d κ))⁻¹ + 25 / 2 ^ κ`.
* **Authenticated channels and validation:** Honest-party messages on `1 → 0` (`deliverPK`) and
  `0 → 1` (`deliverCT`) are delivered authentically. Corrupted-receiver keys are validated with
  `DecodablePrimeOrderGroupFamily.isElem` on both coordinates; honest receiver `1` applies total
  word decryption without validating sender ciphertexts and never aborts on malformed words.
* **Explicit abort:** `PVWNetQ.abort` mirrors `fot`'s explicit `OTBackdoor.abort` / `.aborted`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.honestPVWOTEnv`: canonical 7-step honest-execution environment.
* `Cslib.Crypto.Protocols.UC.abortPVWOTEnv`: canonical abort-execution environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_honest_complete`: honest-run completeness with
  probability `1` for every `msgs : OTMessages Bool`, `b : Bool`, `κ`, and `z`.
* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_abort_complete`: explicit abort delivers
  `some .aborted` with probability `1`.
* `Cslib.Crypto.Protocols.UC.advantage_pvwOT_dummy_sampled_le`: unified 4-corruption concrete
  bound against `dummyAdversary` under any auxiliary-input sampler `draw`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (dual-mode cryptosystems, generic UC
  OT protocol, and DDH instantiation).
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

/-- Canonical 7-step honest-execution environment (`C = ∅`) for `pvwOTProtocol`: sender `0`
submits `msgs`, receiver `1` submits `b`, the dummy adversary relays `pk` and `ct`, and receiver
`1` checks that its output is `some (.delivered (msgs.select b))`. -/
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

/-- Canonical abort environment (`C = ∅`) for `pvwOTProtocol`: sender `0` submits `msgs`,
receiver `1` submits `b`, the adversary aborts, and receiver `1` checks for `some .aborted`. -/
@[expose] def abortPVWOTEnv (msgs : OTMessages Bool) (b : Bool) : PVWEnvironment := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (0, .send msgs))
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .choose b))
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl .abort)))
  let out ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .query))
  return decide (out = some .aborted)

private theorem pvwClampRecvMsg_choosePK (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (b : Bool) (r : ℕ) :
    pvwClampRecvMsg (pvwElemLenBound F desc)
      (pvwChoosePK F desc (pvwCRSOfExponents F desc α y (α * y)) b r) =
      pvwChoosePK F desc (pvwCRSOfExponents F desc α y (α * y)) b r := by
  cases b <;>
    simp only [pvwChoosePK, pvwCRSOfExponents, pvwClampRecvMsg, Bool.false_eq_true, ↓reduceIte,
      F.smul_encode, F.add_encode,
      pvwClampWord_of_le (length_encode_le_pvwElemLenBound F desc _)]

private theorem pvwClampSendMsg_encryptPair_choosePK (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (b : Bool) (r s₀ t₀ s₁ t₁ : ℕ) (msgs : OTMessages Bool) :
    let crs := pvwCRSOfExponents F desc α y (α * y)
    pvwClampSendMsg (pvwElemLenBound F desc)
      (pvwEncryptPair F desc crs (pvwChoosePK F desc crs b r) s₀ t₀ s₁ t₁ msgs) =
      pvwEncryptPair F desc crs (pvwChoosePK F desc crs b r) s₀ t₀ s₁ t₁ msgs := by
  have hbr : ∀ (br m : Bool) (s t : ℕ),
      pvwClampCiphertext (pvwElemLenBound F desc)
        (pvwEncryptBranch F desc (pvwCRSOfExponents F desc α y (α * y)) br
          (pvwChoosePK F desc (pvwCRSOfExponents F desc α y (α * y)) b r) s t m) =
        pvwEncryptBranch F desc (pvwCRSOfExponents F desc α y (α * y)) br
          (pvwChoosePK F desc (pvwCRSOfExponents F desc α y (α * y)) b r) s t m := by
    intro br m s t
    cases b <;> cases br <;> cases m <;>
      simp only [pvwEncryptBranch, pvwBranchPK, pvwWordSub, pvwChoosePK, pvwCRSOfExponents,
        pvwClampCiphertext, Bool.false_eq_true, ↓reduceIte, F.smul_encode, F.add_encode,
        pvwClampWord_of_le (length_encode_le_pvwElemLenBound F desc _)]
  simp only [pvwEncryptPair, pvwClampSendMsg, hbr]

private theorem runFrom_fixedCRS_honest (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (α y : ZMod (F.order desc)) (msgs : OTMessages Bool) (b : Bool) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
    ((pvwFixedCRSMachine F desc crs κ ∅).run (honestPVWOTEnv msgs b 0 [])).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let Fp := F.toPrimeOrderGroupFamily
  let crs := pvwCRSOfExponents Fp desc α y (α * y)
  have hclCrs := pvwClampCRS_ofExponents Fp desc α y (α * y)
  let M := pvwFixedCRSMachine F desc crs κ ∅
  change Machine.closeEval (M.link (honestPVWOTEnv msgs b 0 [])) = _
  simp only [Machine.link, honestPVWOTEnv, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, M, pvwFixedCRSMachine, pvwFixedCRSMachineWith, pvwSampleEncPairWith,
    Finset.notMem_empty, h10, hclCrs, pvwClampRecvMsg_choosePK,
    pvwClampSendMsg_encryptPair_choosePK, ↓reduceIte, StateT.run, ProbOracleComp.sample_pure,
    pure_bind, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
    Machine.closeEval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    Option.map_some, beq_self_eq_true, Bool.or_true, PMF.map_bind, PMF.pure_map,
    pvw_decrypt_correct, decide_true, PMF.bind_const, crs, Fp]

/-- Library construction (no cited result; concrete step towards [PeikertVaikuntanathanWaters2008]
in this library's static-corruption port model): honest-run completeness of `pvwOTProtocol` in the
static-corruption, pull-based `fcrs`-hybrid port model with approximate fair-coin exponent sampling
(#8377 / #5293). With `C = ∅` and the dummy adversary relaying `pk` and `ct`, honest receiver `1`
recovers `some (.delivered (msgs.select b))` with probability `1` for every `msgs`, `b`, `κ`, and
`z`. -/
theorem eval_exec_pvwOT_honest_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (honestPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS, pvwRealCRS_eval]
  simp only [PMF.bind_bind, PMF.pure_bind]
  have h : ∀ α y : ZMod (F.order (d κ)),
      ((pvwFixedCRSMachine F (d κ)
        (pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) κ ∅).run
          (honestPVWOTEnv msgs b κ z)).eval = PMF.pure true :=
    fun α y => runFrom_fixedCRS_honest F (d κ) κ α y msgs b
  simp only [h, PMF.bind_const]

/-- Library construction (no cited result; concrete step towards [PeikertVaikuntanathanWaters2008]
in this library's static-corruption port model): explicit abort correctness of `pvwOTProtocol` in
the static-corruption, pull-based `fcrs`-hybrid port model (#8377 / #5293). Issuing `PVWNetQ.abort`
before delivery yields `some .aborted` with probability `1`. -/
theorem eval_exec_pvwOT_abort_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS]
  have h : ∀ crs : PVWCRS,
      ((pvwFixedCRSMachine F (d κ) crs κ ∅).run (abortPVWOTEnv msgs b κ z)).eval =
        PMF.pure true := by
    intro crs
    change Machine.closeEval ((pvwFixedCRSMachine F (d κ) crs κ ∅).link
      (abortPVWOTEnv msgs b κ z)) = _
    simp only [Machine.link, abortPVWOTEnv, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, pvwFixedCRSMachine, pvwFixedCRSMachineWith, Finset.notMem_empty, h10,
      ↓reduceIte, StateT.run, pure_bind, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_pure, Machine.closeEval_map, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map, eq_self, decide_true, PMF.bind_const]
  simp only [h, PMF.bind_const]

/-! ### Unified four-corruption concrete advantage bounds -/

/-- Library construction (no cited result; concrete step towards [PeikertVaikuntanathanWaters2008]
in this library's static-corruption port model): unified four-corruption concrete distinguishing
advantage bound for `pvwOTProtocol` against `fot Bool` with the single straight-line simulator
`pvwOTSim` for the dummy adversary under any auxiliary-input sampler `draw`, in the
static-corruption, pull-based single-session local `fcrs`-hybrid port model for every environment
`Z` (no call bound is assumed), with authenticated honest channels,
`DecodablePrimeOrderGroupFamily.isElem` validation on adversarial keys, explicit abort, and
approximate fair-coin exponent sampling (`PrimeOrderGroupFamily.sampleExp`). The bound is `0` when
`C = {0, 1}`, at most `2 / 2 ^ κ` when `C = {0}`, and otherwise the DDH advantage of
`pvwDDHDistinguisher F C Z draw` plus `(F.order (d κ))⁻¹ + 25 / 2 ^ κ` (`∅`, `{1}`). Uniform
strict-PPT certification of `pvwOTSim` and `pvwDDHDistinguisher` and asymptotic
`UC.Computational.EmulatesOn` composition are proved in `Certificates.lean` and `Realize.lean`. -/
theorem advantage_pvwOT_dummy_sampled_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C : Finset (Fin 2)) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else 2 / 2 ^ κ
      else
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F C Z draw) κ)
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F C Z draw) κ) +
        (F.order (d κ) : ℝ≥0)⁻¹ + 25 / 2 ^ κ := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]
    exact Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
      advantage_pvwOT_corruptSender_le F d h0 Z κ z
  · simp only [h0, ↓reduceIte]
    exact advantage_pvwOT_honestSender F d h0 Z draw κ

end Cslib.Crypto.Protocols.UC
