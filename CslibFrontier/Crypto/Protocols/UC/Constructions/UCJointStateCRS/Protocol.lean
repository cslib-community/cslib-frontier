/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Defs
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Binding
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Probability.PMF.Bind

/-!
# Joint-State UC Multi-Session Dual-Mode DDH Commitment: Reduction, Invariants, and Completeness

This module proves the core execution and completeness properties of `jucCRSProtocol F d m`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Defs.lean`), multiplexing `m`
commitment sessions of one committer `0` and one receiver `1` over a single shared copy of
`fcrs 2 (crsSample F d)` ([CanettiRabin2003], [CanettiFischlin2001], [Canetti2020]):

1. **Per-activation call budgets** (`jucCRSHybridAt_isBounded`, `jucCRSProtocol_isBounded`):
   explicit oracle-call and coin-flip budgets in terms of `κ` and the binary length of
   `F.order (d κ)`, independent of the session count `m`.
2. **Fixed-CRS reduction** (`eval_exec_jucCRSProtocol_eq_fixedCRS`): evaluating
   `corruptRouter C (jucCRSProtocol F d m κ C)` against any environment program is identically
   distributed to drawing one single `crs ← crsSample F d κ` and running
   `jucFixedCRSMachine F (d κ) m crs κ C` across all `m` sessions.
3. **Auxiliary fixed-machine and slot interface lemmas**:
   - **Other-slot preservation** (`jucFixedCRS_party_other_session_eq`,
     `jucFixedCRS_channel_other_session_eq`, `jucFixedCRS_crsQuery_preserves_state`): a party input
     or channel action for session `j` leaves every other slot `j' ≠ j` unchanged; shared-CRS reads
     leave all `m` slots unchanged.
   - **Receiver monotonicity and receipt irreversibility** (`jucFixedCRS_receiver_monotone`):
     across every activation of `jucFixedCRSMachineWith`, no session receiver returns to
     `.waiting`, overwrites an accepted commitment, or changes an accepted opened bit.
   - **Selected-slot commitment check**
     (`JucCRSSlot.deliverCommitStep_honest_requires_match`): when `0 ∉ C`, `deliverCommitStep`
     moves a waiting slot to `.committed c` only if honest committer `0` already committed to that
     exact `c` in that selected slot.
4. **Two-phase multi-session honest completeness** (`honestJucCRSEnv`,
   `eval_exec_jucCRS_honestEnv`): for arbitrary `m : ℕ` and arbitrary bit vector
   `bits : Fin m → Bool`, committing and delivering all `m` sessions first under the single shared
   CRS and then opening and delivering all `m` sessions outputs `true` with probability `1` for the
   specific honest environment `honestJucCRSEnv`, `dummyAdversary`, and empty corruption set
   `C = ∅`.

## Model boundary

Every result here holds in this library's static-corruption, pull-based UC port model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`,
`CslibFrontier/Crypto/Protocols/UC/JointState.lean`, #8377) with a fixed session count `m`, one
committer `0`, one receiver `1`, one static corruption set `C` shared across all `m` sessions,
selected-slot `0 → 1` channel checks matching honest committer `0`'s recorded commitment/opening,
and approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`). Fixing the committer and
corruption set across sessions establishes the scope of the construction, while
`eval_exec_jucCRS_honestEnv` proves certain acceptance only for the specific honest environment
`honestJucCRSEnv`, `dummyAdversary`, and `C = ∅`. Because the underlying commitment is malleable,
neither gives a shared-CRS security result or proves that CRS reuse is safe. No hiding bound,
computational binding probability bound, or `Computational.EmulatesOn` UC realization of
`fcom.multiSession (Fin m)` is proved here; the shared-CRS realization objective remains open
under #8377 and #5293.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JointStateCRS.JucCRSReceiverLe`: monotone ordering on a session
  receiver's phase (receipt irreversibility and opening stability).
* `Cslib.Crypto.Protocols.UC.JointStateCRS.honestCommitSessions`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.honestOpenSessions`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.honestJucCRSEnv`: two-phase honest multi-session
  environment committing all `m` sessions before opening them.

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSHybridAt_isBounded`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocol_isBounded`: explicit per-activation call
  budgets independent of `m`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.eval_exec_jucCRSProtocol_eq_fixedCRS`: factoring out
  the single shared `crsSample` draw across all `m` sessions.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.eval_exec_jucCRS_honestEnv`: two-phase `m`-session
  honest completeness (`PMF.pure true`).

## References

* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO 2003,
  LNCS 2729: multi-session extensions and universal composition with joint state.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: CRS model
  ($\mathcal{F}_{\mathrm{crs}}$) and Section 2.2, Figure 2 ($\mathcal{F}_{\mathrm{com}}$, p. 10 in
  Cryptology ePrint Archive, Report 2001/055).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC CRSCommitmentInternal

/-! ### Per-activation call-budget bounds -/

/-- `F.sampleExp κ desc` flips exactly `κ + |encNat (F.order desc)|` fair coins. -/
private theorem sampleExp_isQueryBounded (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc) :
    (F.sampleExp κ desc).IsQueryBounded
      (κ + (Turing.MultiTapeTM.encNat (F.order desc)).length) := by
  unfold PrimeOrderGroupFamily.sampleExp ProbComp.sampleModNat ProbComp.sampleBinaryNat
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr ?_)
  have h := Cslib.BitString.isCostBounded_sampleList (fun _ => 1)
    (κ + (Turing.MultiTapeTM.encNat (F.order desc)).length)
  rwa [Nat.mul_one] at h

/-- `crsSample F d κ` makes three independent `F.sampleExp` draws. -/
private theorem crsSample_isQueryBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (crsSample F d κ).IsQueryBounded
      (3 * (κ + (Turing.MultiTapeTM.encNat (F.order (d κ))).length)) := by
  have hs := sampleExp_isQueryBounded F κ (d κ)
  unfold crsSample
  exact (hs.bind fun _ => hs.bind fun _ => hs.bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Every activation of `jucCRSHybridAt F desc m κ C` makes at most
`κ + |encNat (F.order desc)| + 1` calls (one `fcrs` query plus at most one `F.sampleExp` draw),
independent of the session count `m`. -/
theorem jucCRSHybridAt_isBounded (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) :
    (jucCRSHybridAt F desc m κ C).IsBounded
      (κ + (Turing.MultiTapeTM.encNat (F.order desc)).length + 1) := by
  set w := κ + (Turing.MultiTapeTM.encNat (F.order desc)).length
  have hq1 : ∀ {α : Type} (i : Fin 2)
      (k : (partySpec 2 Unit CRSTriple) (i, ()) → ProbOracleComp (partySpec 2 Unit CRSTriple) α),
      (∀ r, OracleComp.IsQueryBounded (k r) w) →
      OracleComp.IsQueryBounded
        (ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (i, ()) >>= k) (w + 1) :=
    fun i k hk =>
      ((OracleComp.IsCostBounded.query (Sum.inr (i, ()))).bind hk).mono (by omega)
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q st => ?_⟩
  rcases q with ⟨i, ⟨j, inp⟩⟩ | ⟨j, nq⟩
  · dsimp only [jucCRSHybridAt, StateT.run]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · cases inp with
      | commit b =>
        cases (st j).committer with
        | idle =>
          dsimp only
          refine hq1 0 _ fun r => ?_
          cases r with
          | none => exact OracleComp.IsCostBounded.pure _ _
          | some _ =>
            exact ((Machine.isQueryBounded_sample (sampleExp_isQueryBounded F κ desc)).bind
              fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | committed _ _ | opened _ _ => exact OracleComp.IsCostBounded.pure _ _
      | openCom => cases (st j).committer <;> exact OracleComp.IsCostBounded.pure _ _
      | query => exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
  · cases nq with
    | readCommit | readOpen | deliverCommit _ => exact OracleComp.IsCostBounded.pure _ _
    | deliverOpen o =>
      dsimp only [jucCRSHybridAt, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
      · simp only [h1, ↓reduceIte]
        cases (st j).receiver with
        | waiting | opened _ => exact OracleComp.IsCostBounded.pure _ _
        | committed _ =>
          dsimp only
          split_ifs
          · refine hq1 1 _ fun r => ?_
            cases r <;> exact OracleComp.IsCostBounded.pure _ _
          · exact OracleComp.IsCostBounded.pure _ _

/-- Composing `jucCRSHybrid F d m` with the single shared `fcrs 2 (crsSample F d)` has explicit
per-activation call budget independent of `m`. -/
theorem jucCRSProtocol_isBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) :
    let w := κ + (Turing.MultiTapeTM.encNat (F.order (d κ))).length
    (jucCRSProtocol F d m κ C).IsBounded ((w + 2) * (3 * w + 1) + 3 * w) :=
  (isBounded_hybridWrap (jucCRSHybridAt_isBounded F (d κ) m κ C)).comp
    (isBounded_routeCorrupt C (fcrs_isBounded (crsSample_isQueryBounded F d κ) C))

/-! ### Fixed-CRS multi-session reduction -/

private def jucFixedCRSInv (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (crs₀ : CRSTriple) (st : JucCRSState m × CRSTriple) : Prop :=
  st.2 = crs₀ ∧ ∀ j : Fin m, match (st.1 j).committer with
    | .idle => True
    | .committed c o | .opened c o =>
      c.c₁.length ≤ elemLenBound F desc ∧ c.c₂.length ≤ elemLenBound F desc ∧
        o.rand < F.order desc

private theorem jucFixedCRSInv_update_committer_eq {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {m : ℕ} {crs₀ : CRSTriple} {st : JucCRSState m} {j : Fin m} {slot' : JucCRSSlot}
    (hinv : jucFixedCRSInv F desc crs₀ (st, crs₀))
    (hcomm : slot'.committer = (st j).committer) :
    jucFixedCRSInv F desc crs₀ (Function.update st j slot', crs₀) := by
  refine ⟨rfl, fun j' => ?_⟩
  by_cases hjj : j' = j
  · subst hjj; simp only [Function.update_self, hcomm]; exact hinv.2 j'
  · simp only [Function.update_of_ne hjj]; exact hinv.2 j'

private theorem closeEval_jucCRSReal_inl_of_mem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (req : SubSessionInput (Fin m) CommitmentInput) (st : JucCRSState m) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (jucCRSProtocol F d m κ C)).handle
        (.inl (i, req))).run (st, crs)) = PMF.pure (none, (st, crs)) := by
  rw [corruptRouter_handle_inl_of_mem _ _ hi]
  exact Machine.closeEval_pure (none, (st, crs))

private theorem closeEval_jucCRSReal_inl_of_notMem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C)
    (req : SubSessionInput (Fin m) CommitmentInput) (st : JucCRSState m) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (jucCRSProtocol F d m κ C)).handle
        (.inl (i, req))).run (st, crs)) =
      (evalFcrsProg F d κ C (((jucCRSHybridAt F (d κ) m κ C).handle (.inl (i, req))).run st)
        crs).map fun ((reply, st'), crs') => (reply, (st', crs')) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ hi]
  exact Machine.closeEval_comp_handle (hybridWrap (jucCRSHybridAt F (d κ) m κ C))
    (corruptRouter C ((fcrs 2 (crsSample F d)).toProtocol κ C)) (.inl (i, req)) st crs

private theorem closeEval_jucCRSReal_inr_inl (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (req : SubSessionInput (Fin m) CommitmentInput) (st : JucCRSState m) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (jucCRSProtocol F d m κ C)).handle
        (.inr (.inl (i, req)))).run (st, crs)) = PMF.pure (.inl none, (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    erw [StateT.run_map, Machine.closeEval_map]
    simp only [jucCRSProtocol, compose, Machine.comp, hybridWrap, jucCRSHybrid,
      jucCRSHybridAt, hi, ↓reduceIte, StateT.run, liftParty_pure]
    erw [Machine.runFrom_pure, map_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    erw [StateT.run_pure, Machine.closeEval_pure]
    rfl

private theorem closeEval_jucCRSReal_inr_inr_inl (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (nq : JucCRSNetQ m) (st : JucCRSState m) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (jucCRSProtocol F d m κ C)).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) =
      (evalFcrsProg F d κ C (((jucCRSHybridAt F (d κ) m κ C).handle (.inr nq)).run st) crs).map
        fun ((reply, st'), crs') => (.inr (.inl reply), (st', crs')) := by
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map]
  change PMF.map (fun p => (Sum.inr p.1, p.2)) (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fcrs 2 (crsSample F d)).toProtocol κ C)).runFrom
      (liftParty ((Sum.inl <$> (jucCRSHybridAt F (d κ) m κ C).handle (.inr nq)).run st)) crs)) = _
  erw [StateT.run_map, liftParty_map, Machine.runFrom_map,
    Machine.closeEval_map, Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

private theorem closeEval_jucCRSReal_inr_inr_inr (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (cq : RoutedNetQ 2 Unit Unit)
    (st : JucCRSState m) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (jucCRSProtocol F d m κ C)).handle
        (.inr (.inr (.inr cq)))).run (st, crs)) =
      PMF.pure (.inr (.inr (match cq with
        | .inl (i, ()) => .inl (if i ∈ C then some crs else none)
        | .inr () => .inr crs)), (st, crs)) := by
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map]
  change PMF.map (fun p => (Sum.inr p.1, p.2)) (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fcrs 2 (crsSample F d)).toProtocol κ C)).runFrom
      ((fun r => (Sum.inr r, st)) <$>
        Machine.liftRightProgram (partySpec 2 Unit CRSTriple) (queryNet cq)) crs)) = _
  erw [Machine.closeEval_map, Machine.runFrom_map, Machine.closeEval_map]
  rcases cq with ⟨i, ⟨⟩⟩ | ⟨⟩
  · rw [closeEval_ideal_queryNet_inl (fcrs 2 (crsSample F d)) κ C i () crs]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, fcrs, StateT.run, ProbComp.eval_pure]
      erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
    · simp only [hi, ↓reduceIte]
      erw [PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
  · rw [closeEval_ideal_queryNet_inr (fcrs 2 (crsSample F d)) κ C () crs]
    simp only [fcrs, StateT.run, ProbComp.eval_pure]
    erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl

private theorem jucCRSProtocol_init_eval (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (jucCRSProtocol F d m κ C)).init.eval =
      (crsSample F d κ).eval.map fun crs => (JucCRSState.empty m, crs) := by
  simp only [corruptRouter, jucCRSProtocol, compose, Machine.comp, hybridWrap,
    jucCRSHybrid, jucCRSHybridAt, fcrs, IdealFunctionality.toProtocol, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.map, Function.comp_def]

private theorem fixedCRS_step_party (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m κ : ℕ)
    (C : Finset (Fin 2)) (x s t : ℕ) (i : Fin 2)
    (req : SubSessionInput (Fin m) CommitmentInput) (st : JucCRSState m)
    (hinv : jucFixedCRSInv F (d κ) (crsOfExponents F (d κ) x s t)
      (st, crsOfExponents F (d κ) x s t)) :
    let crs₀ := crsOfExponents F (d κ) x s t
    let MReal := corruptRouter C (jucCRSProtocol F d m κ C)
    (∀ a st', (a, st') ∈ (Machine.closeEval ((MReal.handle (.inl (i, req))).run (st, crs₀))).support
      → jucFixedCRSInv F (d κ) crs₀ st') ∧
    (Machine.closeEval ((MReal.handle (.inl (i, req))).run (st, crs₀))).map
        (fun (a, st') => (a, st'.1)) =
      Machine.closeEval
        (((jucFixedCRSMachine F (d κ) m crs₀ κ C).handle (.inl (i, req))).run st) := by
  intro crs₀ MReal
  have hclamp : clampCRS (elemLenBound F (d κ)) crs₀ = crs₀ := clampCRS_crsOfExponents _ _ x s t
  by_cases hi : i ∈ C
  · erw [closeEval_jucCRSReal_inl_of_mem F d m κ hi]
    simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, hi, ↓reduceIte, StateT.run]
    exact closeEval_pure_step hinv rfl
  · erw [closeEval_jucCRSReal_inl_of_notMem F d m κ hi]
    dsimp only [jucCRSHybridAt, jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run]
    by_cases hi0 : i = 0
    · subst hi0
      cases req.input with
      | commit b =>
        cases hcomm : (st req.ssid).committer with
        | idle =>
          simp only [hi, ↓reduceIte, hclamp]
          erw [evalFcrsProg_bind, evalFcrsProg_query_of_notMem F d κ hi, PMF.pure_bind,
            evalFcrsProg_bind, evalFcrsProg_sample, PMF.bind_map]
          simp only [evalFcrsProg_pure, Function.comp_def, PMF.map_bind, PMF.pure_map,
            hclamp, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure]
          refine ⟨fun _ _ hp => ?_, trivial⟩
          rw [PMF.mem_support_bind_iff] at hp
          rcases hp with ⟨r, _, hp⟩; rw [PMF.mem_support_pure_iff] at hp; cases hp
          refine ⟨rfl, fun j' => ?_⟩
          by_cases hjj : j' = req.ssid
          · subst hjj; simp only [Function.update_self]
            have hlen := length_dualModeCommit_le F (d κ) x s t b (r % F.order (d κ))
            exact ⟨hlen.1, hlen.2, Nat.mod_lt r (NeZero.pos _)⟩
          · simp only [Function.update_of_ne hjj]; exact hinv.2 j'
        | committed _ _ | opened _ _ =>
          simp only [hi, ↓reduceIte]; exact evalFcrsProg_pure_step id hinv
      | openCom =>
        cases hcomm : (st req.ssid).committer with
        | idle | opened _ _ =>
          simp only [hi, ↓reduceIte]; exact evalFcrsProg_pure_step id hinv
        | committed c o =>
          simp only [hi, ↓reduceIte]
          have hj := hinv.2 req.ssid; rw [hcomm] at hj
          refine evalFcrsProg_pure_step id ⟨rfl, fun j' => ?_⟩
          by_cases hjj : j' = req.ssid
          · subst hjj; simp only [Function.update_self]; exact hj
          · simp only [Function.update_of_ne hjj]; exact hinv.2 j'
      | query =>
        simp only [hi, ↓reduceIte]; exact evalFcrsProg_pure_step id hinv
    · simp only [hi, hi0, ↓reduceIte]; exact evalFcrsProg_pure_step id hinv

private theorem fixedCRS_step_channel (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m κ : ℕ)
    (C : Finset (Fin 2)) (crs₀ : CRSTriple)
    (hclamp : clampCRS (elemLenBound F (d κ)) crs₀ = crs₀)
    (nq : JucCRSNetQ m) (st : JucCRSState m)
    (hinv : jucFixedCRSInv F (d κ) crs₀ (st, crs₀)) :
    let MReal := corruptRouter C (jucCRSProtocol F d m κ C)
    (∀ a st', (a, st') ∈ (Machine.closeEval
        ((MReal.handle (.inr (.inr (.inl nq)))).run (st, crs₀))).support →
      jucFixedCRSInv F (d κ) crs₀ st') ∧
    (Machine.closeEval ((MReal.handle (.inr (.inr (.inl nq)))).run (st, crs₀))).map
        (fun (a, st') => (a, st'.1)) =
      Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ C).handle
        (.inr (.inr (.inl nq)))).run st) := by
  intro MReal
  let wrap : CRSCommitNetR → JucCRSRoutedR := fun r => .inr (.inl r)
  have hNet : ∀ {r : CRSCommitNetR} {st' : JucCRSState m},
      jucFixedCRSInv F (d κ) crs₀ (st', crs₀) →
      (∀ a s, (a, s) ∈ ((evalFcrsProg F d κ C (pure (r, st')) crs₀).map
          fun ((reply, s'), crs') => (wrap reply, (s', crs'))).support →
        jucFixedCRSInv F (d κ) crs₀ s) ∧
      ((evalFcrsProg F d κ C (pure (r, st')) crs₀).map
          fun ((reply, s'), crs') => (wrap reply, (s', crs'))).map (fun (a, s) => (a, s.1)) =
        Machine.closeEval (pure (wrap r, st')) :=
    fun {r st'} h =>
      evalFcrsProg_pure_step (F := F) (d := d) (κ := κ) (C := C) (r := r) wrap h
  erw [closeEval_jucCRSReal_inr_inr_inl]
  rcases nq with ⟨j, cq⟩
  cases cq with
  | readCommit =>
    dsimp only [jucCRSHybridAt, jucFixedCRSMachine, jucFixedCRSMachineWith,
      JucCRSSlot.readCommitMsg, JucCRSSlot.readCommitMsgClamped, StateT.run]
    cases hcomm : (st j).committer with
    | idle => exact hNet hinv
    | committed c o | opened c o =>
      have hj := hinv.2 j; rw [hcomm] at hj
      dsimp only
      rw [clampWord_of_le hj.1, clampWord_of_le hj.2.1]; exact hNet hinv
  | readOpen =>
    dsimp only [jucCRSHybridAt, jucFixedCRSMachine, jucFixedCRSMachineWith,
      JucCRSSlot.readOpenMsg, JucCRSSlot.readOpenMsgClamped, StateT.run]
    cases hcomm : (st j).committer with
    | idle | committed _ _ => exact hNet hinv
    | opened c o =>
      have hj := hinv.2 j; rw [hcomm] at hj
      dsimp only
      rw [Nat.mod_eq_of_lt hj.2.2]; exact hNet hinv
  | deliverCommit c =>
    dsimp only [jucCRSHybridAt, jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run]
    exact hNet (jucFixedCRSInv_update_committer_eq hinv
      (JucCRSSlot.deliverCommitStep_committer C c _))
  | deliverOpen o =>
    dsimp only [jucCRSHybridAt, jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte]; exact hNet hinv
    · simp only [h1, ↓reduceIte]
      cases (st j).receiver with
      | waiting | opened _ => exact hNet hinv
      | committed c =>
        cases (st j).allowDeliverOpen C o with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hNet hinv
        | true =>
          simp only [↓reduceIte]
          erw [evalFcrsProg_bind, evalFcrsProg_query_of_notMem F d κ h1, PMF.pure_bind]
          simp only [hclamp]
          exact hNet (jucFixedCRSInv_update_committer_eq hinv
            (JucCRSSlot.verifyOpenStep_committer F (d κ) crs₀ o _))

/-- Evaluating `corruptRouter C (jucCRSProtocol F d m κ C)` against any environment program is
identically distributed to sampling one single shared CRS via `crsSample F d κ` and running
`jucFixedCRSMachine F (d κ) m crs κ C` across all `m` sessions. -/
theorem eval_exec_jucCRSProtocol_eq_fixedCRS {α : Type} (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (JucCRSExecSpec m) α) :
    ((corruptRouter C (jucCRSProtocol F d m κ C)).run prog).eval =
      (crsSample F d κ).eval.bind fun crs =>
        ((jucFixedCRSMachine F (d κ) m crs κ C).run prog).eval := by
  let MReal := corruptRouter C (jucCRSProtocol F d m κ C)
  rw [SSP.eval_run_eq_runWith MReal prog, jucCRSProtocol_init_eval]
  erw [PMF.bind_map]
  refine PMF.bind_congr_on_support (crsSample F d κ).eval _ _ fun crs hcrs => ?_
  rcases mem_support_crsSample hcrs with ⟨x, s, t, rfl⟩
  let crs₀ := crsOfExponents F (d κ) x s t
  rw [SSP.eval_run_eq_runWith_of_pure_init (jucFixedCRSMachine F (d κ) m crs₀ κ C)
    (JucCRSState.empty m) (ProbComp.eval_pure _)]
  have hclamp : clampCRS (elemLenBound F (d κ)) crs₀ = crs₀ := clampCRS_crsOfExponents _ _ x s t
  let f₁ := fun q st => Machine.closeEval ((MReal.handle q).run st)
  let f₂ := fun q st =>
    Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ C).handle q).run st)
  suffices hstep : ∀ q st, jucFixedCRSInv F (d κ) crs₀ st →
      (∀ a st', (a, st') ∈ (f₁ q st).support → jucFixedCRSInv F (d κ) crs₀ st') ∧
      (f₁ q st).map (fun (a, st') => (a, st'.1)) = f₂ q st.1 from
    ProbOracleComp.runWith_map_fst_of_invariant f₁ f₂ Prod.fst (jucFixedCRSInv F (d κ) crs₀)
      (fun q st hs => (hstep q st hs).1) (fun q st hs => (hstep q st hs).2)
      prog (JucCRSState.empty m, crs₀) ⟨rfl, fun _ => trivial⟩
  intro q ⟨st, crs'⟩ ⟨hcrs', hst⟩
  subst hcrs'; dsimp only [f₁, f₂, MReal]
  rcases q with ⟨i, req⟩ | ⟨⟨i, req⟩ | ⟨nq | cq⟩⟩
  · exact fixedCRS_step_party F d m κ C x s t i req st ⟨rfl, hst⟩
  · erw [closeEval_jucCRSReal_inr_inl]; exact closeEval_pure_step ⟨rfl, hst⟩ rfl
  · exact fixedCRS_step_channel F d m κ C crs₀ hclamp nq st ⟨rfl, hst⟩
  · erw [closeEval_jucCRSReal_inr_inr_inr]
    rcases cq with ⟨i, ⟨⟩⟩ | ⟨⟩
    · by_cases hi : i ∈ C <;>
        (simp only [hi, ↓reduceIte, jucFixedCRSMachine, jucFixedCRSMachineWith, hclamp, StateT.run]
         exact closeEval_pure_step ⟨rfl, hst⟩ rfl)
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, hclamp, StateT.run]
      exact closeEval_pure_step ⟨rfl, hst⟩ rfl

/-! ### Multi-session structural, isolation, monotonicity, and selected-slot guard invariants -/

/-- Monotone progression on a session receiver's phase: `.waiting` may stay `.waiting` or advance;
`.committed c` stays `.committed c` or advances to `.opened b` (never returning to `.waiting` or
replacing `c`); `.opened b` stays `.opened b` forever. -/
@[expose] def JucCRSReceiverLe : CRSReceiverState → CRSReceiverState → Prop
  | .waiting, _ => True
  | .committed c, .committed c' => c' = c
  | .committed _, .opened _ => True
  | .opened b, .opened b' => b' = b
  | _, _ => False

private theorem JucCRSReceiverLe.refl (r : CRSReceiverState) : JucCRSReceiverLe r r := by
  cases r <;> trivial

private theorem deliverCommitStep_receiverLe (C : Finset (Fin 2)) (c : CRSCommitMsg)
    (slot : JucCRSSlot) :
    JucCRSReceiverLe slot.receiver (slot.deliverCommitStep C c).receiver := by
  rcases slot with ⟨sc, sr⟩
  dsimp only [JucCRSSlot.deliverCommitStep]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte]; exact JucCRSReceiverLe.refl sr
  · simp only [h1, ↓reduceIte]
    cases sr with
    | committed c' | opened b => exact JucCRSReceiverLe.refl _
    | waiting => trivial

private theorem verifyOpenStep_receiverLe (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (o : CRSOpenMsg) (slot : JucCRSSlot) :
    JucCRSReceiverLe slot.receiver (slot.verifyOpenStep F desc crs o).receiver := by
  rcases slot with ⟨sc, sr⟩
  dsimp only [JucCRSSlot.verifyOpenStep]
  cases sr with
  | waiting | opened _ => exact JucCRSReceiverLe.refl _
  | committed c =>
    dsimp only
    split_ifs
    · trivial
    · exact rfl

private theorem jucFixedCRS_party_update_shape (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (crs : CRSTriple) (C : Finset (Fin 2)) (sampleR : ProbComp ℕ)
    (i : Fin 2) (j : Fin m) (inp : CommitmentInput) (st : JucCRSState m)
    {a : Option CommitmentOutput} {st' : JucCRSState m}
    (hmem : (a, st') ∈ (Machine.closeEval
      (((jucFixedCRSMachineWith F desc m crs C sampleR).handle
        (.inl (i, ⟨j, inp⟩))).run st)).support) :
    ∃ slot', st' = Function.update st j slot' ∧ slot'.receiver = (st j).receiver := by
  have hkeep : st' = st →
      ∃ slot', st' = Function.update st j slot' ∧ slot'.receiver = (st j).receiver :=
    fun h => ⟨st j, h.trans (Function.update_eq_self j st).symm, rfl⟩
  change (a, st') ∈ (Machine.closeEval
    (((jucFixedCRSMachineWith F desc m crs C sampleR).handle
      (.inl (i, ⟨j, inp⟩))).run st) : PMF (Option CommitmentOutput × JucCRSState m)).support at hmem
  dsimp only [jucFixedCRSMachineWith, StateT.run] at hmem
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, Machine.closeEval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    exact hkeep hmem.2
  · simp only [hi, ↓reduceIte] at hmem
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte] at hmem
      cases inp with
      | commit b =>
        cases hcomm : (st j).committer with
        | idle =>
          simp only [hcomm, Machine.closeEval_bind, Machine.closeEval_sample,
            Machine.closeEval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem
          rcases hmem with ⟨r, _, _, hst'⟩
          exact ⟨_, hst', rfl⟩
        | committed _ _ | opened _ _ =>
          simp only [hcomm, Machine.closeEval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem
          exact hkeep hmem.2
      | openCom =>
        cases hcomm : (st j).committer with
        | idle | opened _ _ =>
          simp only [hcomm, Machine.closeEval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem
          exact hkeep hmem.2
        | committed _ _ =>
          simp only [hcomm, Machine.closeEval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem
          exact ⟨_, hmem.2, rfl⟩
      | query =>
        simp only [Machine.closeEval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        exact hkeep hmem.2
    · simp only [hi0, ↓reduceIte, Machine.closeEval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      exact hkeep hmem.2

private theorem jucFixedCRS_channel_update_shape (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (crs : CRSTriple) (C : Finset (Fin 2)) (sampleR : ProbComp ℕ)
    (j : Fin m) (cq : CRSCommitNetQ) (st : JucCRSState m)
    {a : JucCRSRoutedR} {st' : JucCRSState m}
    (hmem : (a, st') ∈ (Machine.closeEval
      (((jucFixedCRSMachineWith F desc m crs C sampleR).handle
        (.inr (.inr (.inl ⟨j, cq⟩)))).run st)).support) :
    ∃ slot',
      st' = Function.update st j slot' ∧ JucCRSReceiverLe (st j).receiver slot'.receiver := by
  have hkeep : st' = st →
      ∃ slot', st' = Function.update st j slot' ∧
        JucCRSReceiverLe (st j).receiver slot'.receiver :=
    fun h => ⟨st j, h.trans (Function.update_eq_self j st).symm, JucCRSReceiverLe.refl _⟩
  change (a, st') ∈ (Machine.closeEval
    (((jucFixedCRSMachineWith F desc m crs C sampleR).handle
      (.inr (.inr (.inl ⟨j, cq⟩)))).run st) : PMF (JucCRSRoutedR × JucCRSState m)).support at hmem
  cases cq with
  | readCommit | readOpen =>
    simp only [jucFixedCRSMachineWith, StateT.run, Machine.closeEval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hkeep hmem.2
  | deliverCommit c =>
    simp only [jucFixedCRSMachineWith, StateT.run, Machine.closeEval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact ⟨_, hmem.2, deliverCommitStep_receiverLe C c (st j)⟩
  | deliverOpen o =>
    dsimp only [jucFixedCRSMachineWith, StateT.run] at hmem
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, Machine.closeEval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      exact hkeep hmem.2
    · simp only [h1, ↓reduceIte] at hmem
      cases hrec : (st j).receiver with
      | waiting | opened _ =>
        simp only [hrec, Machine.closeEval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rw [← hrec]; exact hkeep hmem.2
      | committed _ =>
        simp only [hrec] at hmem
        by_cases hall : (st j).allowDeliverOpen C o = true
        · simp only [hall, ↓reduceIte, Machine.closeEval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem
          rw [← hrec]; exact ⟨_, hmem.2, verifyOpenStep_receiverLe F desc _ o (st j)⟩
        · simp only [hall, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rw [← hrec]; exact hkeep hmem.2

/-- Cross-session isolation for party inputs: any party activation targeting session `j` leaves
every other session `j' ≠ j` strictly unchanged in every reachable successor state. -/
theorem jucFixedCRS_party_other_session_eq (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (crs : CRSTriple) (C : Finset (Fin 2)) (sampleR : ProbComp ℕ)
    (i : Fin 2) (j : Fin m) (inp : CommitmentInput) (st : JucCRSState m)
    {a : Option CommitmentOutput} {st' : JucCRSState m}
    (hmem : (a, st') ∈ (Machine.closeEval
      (((jucFixedCRSMachineWith F desc m crs C sampleR).handle
        (.inl (i, ⟨j, inp⟩))).run st)).support)
    {j' : Fin m} (hne : j' ≠ j) : st' j' = st j' := by
  rcases jucFixedCRS_party_update_shape F desc crs C sampleR i j inp st hmem with ⟨slot', rfl, _⟩
  exact Function.update_of_ne hne slot' st

/-- Cross-session isolation for channel actions: any commitment-channel query targeting session `j`
leaves every other session `j' ≠ j` strictly unchanged. -/
theorem jucFixedCRS_channel_other_session_eq (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (crs : CRSTriple) (C : Finset (Fin 2)) (sampleR : ProbComp ℕ)
    (j : Fin m) (cq : CRSCommitNetQ) (st : JucCRSState m)
    {a : JucCRSRoutedR} {st' : JucCRSState m}
    (hmem : (a, st') ∈ (Machine.closeEval
      (((jucFixedCRSMachineWith F desc m crs C sampleR).handle
        (.inr (.inr (.inl ⟨j, cq⟩)))).run st)).support)
    {j' : Fin m} (hne : j' ≠ j) : st' j' = st j' := by
  rcases jucFixedCRS_channel_update_shape F desc crs C sampleR j cq st hmem with ⟨slot', rfl, _⟩
  exact Function.update_of_ne hne slot' st

/-- Every shared-CRS query (corrupted party or `fcrs` backdoor) leaves all `m` commitment sessions
unchanged and returns the clamped shared CRS triple when permitted. -/
theorem jucFixedCRS_crsQuery_preserves_state (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (crs : CRSTriple) (C : Finset (Fin 2)) (sampleR : ProbComp ℕ)
    (cq : RoutedNetQ 2 Unit Unit) (st : JucCRSState m) :
    let crs' := clampCRS (elemLenBound F desc) crs
    Machine.closeEval
      (((jucFixedCRSMachineWith F desc m crs C sampleR).handle (.inr (.inr (.inr cq)))).run st) =
      PMF.pure (.inr (.inr (match cq with
        | .inl (i, ()) => .inl (if i ∈ C then some crs' else none)
        | .inr () => .inr crs')), st) := by
  rcases cq with ⟨i, ⟨⟩⟩ | ⟨⟩
  · by_cases hi : i ∈ C <;>
      simp only [jucFixedCRSMachineWith, StateT.run, hi, ↓reduceIte, Machine.closeEval_pure]
  · simp only [jucFixedCRSMachineWith, StateT.run, Machine.closeEval_pure]

/-- Receiver phase monotonicity and receipt irreversibility across every activation of
`jucFixedCRSMachineWith`: for every query `q` and every session `j : Fin m`, the receiver's phase
advances monotonically (`JucCRSReceiverLe`), so `some .receipt` is never retracted even on invalid
openings, commitments are never overwritten, and opened bits are immutable. -/
theorem jucFixedCRS_receiver_monotone (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (crs : CRSTriple) (C : Finset (Fin 2)) (sampleR : ProbComp ℕ)
    (q : (Fin 2 × SubSessionInput (Fin m) CommitmentInput) ⊕ JucCRSRoutedQ m)
    (st : JucCRSState m) {a : JucCRSExecSpec m q} {st' : JucCRSState m}
    (hmem : (a, st') ∈ (Machine.closeEval
      (((jucFixedCRSMachineWith F desc m crs C sampleR).handle q).run st)).support)
    (j : Fin m) :
    JucCRSReceiverLe (st j).receiver (st' j).receiver := by
  rcases q with ⟨i, ⟨j₀, inp⟩⟩ | ⟨⟨i, req⟩ | ⟨⟨j₀, cq⟩ | cq⟩⟩
  · rcases jucFixedCRS_party_update_shape F desc crs C sampleR i j₀ inp st hmem with
      ⟨slot', rfl, hrec⟩
    by_cases hjj : j = j₀
    · subst hjj; rw [Function.update_self, hrec]; exact JucCRSReceiverLe.refl _
    · rw [Function.update_of_ne hjj]; exact JucCRSReceiverLe.refl _
  · change (a, st') ∈ (Machine.closeEval
      (((jucFixedCRSMachineWith F desc m crs C sampleR).handle
        (.inr (.inl (i, req)))).run st) : PMF (JucCRSRoutedR × JucCRSState m)).support at hmem
    simp only [jucFixedCRSMachineWith, StateT.run, Machine.closeEval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rw [← hmem.2]; exact JucCRSReceiverLe.refl _
  · rcases jucFixedCRS_channel_update_shape F desc crs C sampleR j₀ cq st hmem with
      ⟨slot', rfl, hle⟩
    by_cases hjj : j = j₀
    · subst hjj; rw [Function.update_self]; exact hle
    · rw [Function.update_of_ne hjj]; exact JucCRSReceiverLe.refl _
  · rw [jucFixedCRS_crsQuery_preserves_state F desc crs C sampleR cq st] at hmem
    change (a, st') ∈ (PMF.pure (_, st) : PMF (JucCRSRoutedR × JucCRSState m)).support at hmem
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rw [← hmem.2]; exact JucCRSReceiverLe.refl _

/-- Selected-slot commitment guard when `0 ∉ C`: `deliverCommitStep` on a waiting slot can reach
`.committed c'` only if `c' = c` and honest committer `0` already committed to that exact `c` in
that selected slot. -/
theorem JucCRSSlot.deliverCommitStep_honest_requires_match {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (c c' : CRSCommitMsg) (slot : JucCRSSlot)
    (hwait : slot.receiver = .waiting)
    (hacc : (slot.deliverCommitStep C c).receiver = .committed c') :
    c' = c ∧ ∃ o : CRSOpenMsg, slot.committer = .committed c o ∨ slot.committer = .opened c o := by
  rcases slot with ⟨sc, sr⟩
  dsimp only at hwait
  subst hwait
  dsimp only [JucCRSSlot.deliverCommitStep] at hacc
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte] at hacc; cases hacc
  · simp only [h1, h0, ↓reduceIte] at hacc
    cases sc with
    | idle => cases hacc
    | committed c₀ o =>
      by_cases hcc : c = c₀
      · subst hcc
        simp only [↓reduceIte] at hacc
        cases hacc; exact ⟨rfl, o, Or.inl rfl⟩
      · simp only [hcc, ↓reduceIte] at hacc; cases hacc
    | opened c₀ o =>
      by_cases hcc : c = c₀
      · subst hcc
        simp only [↓reduceIte] at hacc
        cases hacc; exact ⟨rfl, o, Or.inr rfl⟩
      · simp only [hcc, ↓reduceIte] at hacc; cases hacc

/-! ### Two-phase multi-session honest completeness -/

/-- Phase 1 of the two-phase honest multi-session environment: for every session `j` in the input
list, instructs honest committer `0` to commit to `bits j`, reads and delivers the commitment to
receiver `1`, and checks that `1` outputs `some .receipt`. -/
@[expose] def honestCommitSessions {m : ℕ} (bits : Fin m → Bool) :
    List (Fin m) → ProbOracleComp (JucCRSExecSpec m) Bool
  | [] => pure true
  | j :: rest => do
    let _ ← queryParty (0 : Fin 2) ⟨j, .commit (bits j)⟩
    let rCom ← queryAdv (.inr (.inl ⟨j, .readCommit⟩))
    match rCom with
    | .inr (.inl (.commitMsg (some c))) =>
      let _ ← queryAdv (.inr (.inl ⟨j, .deliverCommit c⟩))
      let recOut ← queryParty (1 : Fin 2) ⟨j, .query⟩
      let okRest ← honestCommitSessions bits rest
      return decide (recOut = some .receipt) && okRest
    | _ => return false

/-- Phase 2 of the two-phase honest multi-session environment: for every session `j` in the input
list, instructs honest committer `0` to open session `j`, reads and delivers the opening to receiver
`1`, and checks that `1` outputs `some (.opened (bits j))`. -/
@[expose] def honestOpenSessions {m : ℕ} (bits : Fin m → Bool) :
    List (Fin m) → ProbOracleComp (JucCRSExecSpec m) Bool
  | [] => pure true
  | j :: rest => do
    let _ ← queryParty (0 : Fin 2) ⟨j, .openCom⟩
    let rOpen ← queryAdv (.inr (.inl ⟨j, .readOpen⟩))
    match rOpen with
    | .inr (.inl (.openMsg (some o))) =>
      let _ ← queryAdv (.inr (.inl ⟨j, .deliverOpen o⟩))
      let openOut ← queryParty (1 : Fin 2) ⟨j, .query⟩
      let okRest ← honestOpenSessions bits rest
      return decide (openOut = some (.opened (bits j))) && okRest
    | _ => return false

/-- Two-phase honest multi-session environment for `jucCRSProtocol F d m`: commits and delivers
all `m` sessions `List.finRange m` under the single shared CRS first, then opens and delivers all
`m` sessions, returning `true` iff every session produces `some .receipt` followed by
`some (.opened (bits j))`. -/
@[expose] def honestJucCRSEnv (m : ℕ) (bits : Fin m → Bool) :
    Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR := fun _ _ => do
  let okCommit ← honestCommitSessions bits (List.finRange m)
  let okOpen ← honestOpenSessions bits (List.finRange m)
  return okCommit && okOpen

private def committedSlotOK (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs₀ : CRSTriple)
    (b : Bool) (slot : JucCRSSlot) : Prop :=
  ∃ r : ℕ, r < F.order desc ∧
    let c := dualModeCommit F desc crs₀ b r
    slot = { committer := .committed c { bit := b, rand := r }, receiver := .committed c }

private theorem runWith_honestCommit_postSample (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) (x s t : ℕ) (bits : Fin m → Bool) (j : Fin m) (rest : List (Fin m))
    (st : JucCRSState m) (r' : ℕ) :
    let crs₀ := crsOfExponents F (d κ) x s t
    let f : ∀ q, JucCRSState m → PMF (JucCRSExecSpec m q × JucCRSState m) :=
      fun q st => Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ ∅).handle q).run st)
    let c := dualModeCommit F (d κ) crs₀ (bits j) r'
    ProbOracleComp.runWith f (do
        let _ ← queryAdv (.inr (.inl ⟨j, .deliverCommit c⟩))
        let recOut ← queryParty (1 : Fin 2) ⟨j, .query⟩
        let okRest ← honestCommitSessions bits rest
        return decide (recOut = some .receipt) && okRest)
        (Function.update st j
          { committer := .committed c { bit := bits j, rand := r' }, receiver := .waiting }) =
      ProbOracleComp.runWith f (honestCommitSessions bits rest)
        (Function.update st j
          { committer := .committed c { bit := bits j, rand := r' },
            receiver := .committed c }) := by
  intro crs₀ f c
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [queryAdv, queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, f, jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run,
    Function.update_self, Function.update_idem, JucCRSSlot.deliverCommitStep,
    JucCRSSlot.receiverReply, Finset.notMem_empty, h10, ↓reduceIte, Machine.closeEval_pure,
    PMF.pure_bind, decide_true, Bool.true_and]
  exact PMF.bind_pure _

private theorem runWith_honestCommitSessions_cons (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) (x s t : ℕ) (bits : Fin m → Bool) (j : Fin m) (rest : List (Fin m))
    (st : JucCRSState m) (hstj : st j = {}) :
    let crs₀ := crsOfExponents F (d κ) x s t
    let f : ∀ q, JucCRSState m → PMF (JucCRSExecSpec m q × JucCRSState m) :=
      fun q st => Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ ∅).handle q).run st)
    ProbOracleComp.runWith f (honestCommitSessions bits (j :: rest)) st =
      (F.sampleExp κ (d κ)).eval.bind fun r =>
        let r' := r % F.order (d κ)
        let c := dualModeCommit F (d κ) crs₀ (bits j) r'
        ProbOracleComp.runWith f (honestCommitSessions bits rest)
          (Function.update st j
            { committer := .committed c { bit := bits j, rand := r' }
              receiver := .committed c }) := by
  intro crs₀ f
  have hclamp : clampCRS (elemLenBound F (d κ)) crs₀ = crs₀ := clampCRS_crsOfExponents _ _ x s t
  have hstep0 :
      f (.inl (0, ⟨j, .commit (bits j)⟩)) st =
        (F.sampleExp κ (d κ)).eval.bind fun r =>
          let r' := r % F.order (d κ)
          let c := dualModeCommit F (d κ) crs₀ (bits j) r'
          PMF.pure (none, Function.update st j
            { committer := .committed c { bit := bits j, rand := r' }
              receiver := .waiting }) := by
    simp only [f, jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run, hstj,
      Finset.notMem_empty, ↓reduceIte, hclamp, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_pure]
  dsimp only [honestCommitSessions]
  rw [ProbOracleComp.runWith_bind, queryParty, ProbOracleComp.runWith_query, hstep0, PMF.bind_bind]
  refine congrArg _ (funext fun r => ?_)
  simp only [PMF.pure_bind]
  let r' := r % F.order (d κ)
  let c := dualModeCommit F (d κ) crs₀ (bits j) r'
  let st₀ := Function.update st j
    { committer := .committed c { bit := bits j, rand := r' }, receiver := .waiting }
  have hlen : c.c₁.length ≤ elemLenBound F (d κ) ∧ c.c₂.length ≤ elemLenBound F (d κ) :=
    length_dualModeCommit_le F (d κ) x s t (bits j) r'
  have hstep1 :
      f (.inr (.inr (.inl ⟨j, .readCommit⟩))) st₀ =
        PMF.pure (.inr (.inl (.commitMsg (some c))), st₀) := by
    simp only [f, jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run, st₀,
      Function.update_self, JucCRSSlot.readCommitMsgClamped, clampWord_of_le hlen.1,
      clampWord_of_le hlen.2, Machine.closeEval_pure]
  change ProbOracleComp.runWith f _ st₀ = _
  rw [ProbOracleComp.runWith_bind, queryAdv, ProbOracleComp.runWith_query, hstep1, PMF.pure_bind]
  dsimp only
  exact runWith_honestCommit_postSample F d κ x s t bits j rest st r'

private theorem runWith_honestCommitSessions_support (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) (x s t : ℕ) (bits : Fin m → Bool) :
    let crs₀ := crsOfExponents F (d κ) x s t
    let f : ∀ q, JucCRSState m → PMF (JucCRSExecSpec m q × JucCRSState m) :=
      fun q st => Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ ∅).handle q).run st)
    ∀ (js : List (Fin m)), js.Nodup → ∀ (st : JucCRSState m), (∀ j ∈ js, st j = {}) →
      ∀ ok st', (ok, st') ∈ (ProbOracleComp.runWith f (honestCommitSessions bits js) st).support →
        ok = true ∧ (∀ j ∈ js, committedSlotOK F (d κ) crs₀ (bits j) (st' j)) ∧
          (∀ j ∉ js, st' j = st j) := by
  intro crs₀ f js
  induction js with
  | nil =>
    intro _ st _ ok st' hp
    simp only [honestCommitSessions, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨rfl, (fun _ h => by cases h), fun _ _ => rfl⟩
  | cons j rest ih =>
    intro hnod st hempty ok st' hp
    obtain ⟨hjNotMem, hnodRest⟩ := List.nodup_cons.mp hnod
    have hstj : st j = {} := hempty j (List.mem_cons_self ..)
    rw [runWith_honestCommitSessions_cons F d κ x s t bits j rest st hstj,
      PMF.mem_support_bind_iff] at hp
    rcases hp with ⟨r, _, hp⟩
    let r' := r % F.order (d κ)
    let c := dualModeCommit F (d κ) crs₀ (bits j) r'
    let st₁ := Function.update st j
      { committer := .committed c { bit := bits j, rand := r' }, receiver := .committed c }
    have hempty₁ : ∀ k ∈ rest, st₁ k = {} := fun k hk => by
      have hkj : k ≠ j := fun heq => hjNotMem (heq ▸ hk)
      simp only [st₁, Function.update_of_ne hkj]
      exact hempty k (List.mem_cons_of_mem j hk)
    obtain ⟨hokR, hcommRest, hotherRest⟩ := ih hnodRest st₁ hempty₁ ok st' hp
    refine ⟨hokR, fun k hk => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk'
      · rw [hotherRest k hjNotMem]
        exact ⟨r', Nat.mod_lt r (NeZero.pos _), by simp only [st₁, Function.update_self, c]⟩
      · exact hcommRest k hk'
    · have hkj : k ≠ j := fun heq => hk (heq ▸ List.mem_cons_self ..)
      have hkNotRest : k ∉ rest := fun h => hk (List.mem_cons_of_mem j h)
      rw [hotherRest k hkNotRest]; simp only [st₁, Function.update_of_ne hkj]

private theorem runWith_honestOpenSessions_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) (x s t : ℕ) (bits : Fin m → Bool) :
    let crs₀ := crsOfExponents F (d κ) x s t
    let f : ∀ q, JucCRSState m → PMF (JucCRSExecSpec m q × JucCRSState m) :=
      fun q st => Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ ∅).handle q).run st)
    ∀ (js : List (Fin m)), js.Nodup → ∀ (st : JucCRSState m),
      (∀ j ∈ js, committedSlotOK F (d κ) crs₀ (bits j) (st j)) →
      (ProbOracleComp.runWith f (honestOpenSessions bits js) st).map Prod.fst = PMF.pure true := by
  intro crs₀ f js
  have hclamp : clampCRS (elemLenBound F (d κ)) crs₀ = crs₀ := clampCRS_crsOfExponents _ _ x s t
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  induction js with
  | nil =>
    intro _ st _
    simp only [honestOpenSessions, ProbOracleComp.runWith_pure, PMF.pure_map]
  | cons j rest ih =>
    intro hnod st hcomm
    obtain ⟨hjNotMem, hnodRest⟩ := List.nodup_cons.mp hnod
    obtain ⟨r, hr, hstj⟩ := hcomm j (List.mem_cons_self ..)
    let c := dualModeCommit F (d κ) crs₀ (bits j) r
    have hrmod : r % F.order (d κ) = r := Nat.mod_eq_of_lt hr
    have hver : dualModeVerify F (d κ) crs₀ c { bit := bits j, rand := r } = true :=
      dualModeVerify_dualModeCommit F (d κ) crs₀ (bits j) hr
    let st₁ := Function.update st j
      { committer := .opened c { bit := bits j, rand := r }, receiver := .opened (bits j) }
    have hstep : ProbOracleComp.runWith f (honestOpenSessions bits (j :: rest)) st =
        ProbOracleComp.runWith f (honestOpenSessions bits rest) st₁ := by
      simp only [honestOpenSessions, queryParty, queryAdv, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, f, jucFixedCRSMachine,
        jucFixedCRSMachineWith, StateT.run, hstj, Function.update_self, Function.update_idem,
        JucCRSSlot.readOpenMsgClamped, JucCRSSlot.allowDeliverOpen, JucCRSSlot.verifyOpenStep,
        JucCRSSlot.receiverReply, hrmod, hclamp, hver, Finset.notMem_empty, h10, ↓reduceIte,
        Machine.closeEval_pure, PMF.pure_bind, decide_false, decide_true, Bool.false_or,
        Bool.true_and, st₁, c]
      exact PMF.bind_pure _
    have hcomm₁ : ∀ k ∈ rest, committedSlotOK F (d κ) crs₀ (bits k) (st₁ k) := fun k hk => by
      have hkj : k ≠ j := fun heq => hjNotMem (heq ▸ hk)
      simp only [st₁, Function.update_of_ne hkj]
      exact hcomm k (List.mem_cons_of_mem j hk)
    rw [hstep]
    exact ih hnodRest st₁ hcomm₁

/-- Two-phase `m`-session honest completeness: committing and delivering all `m` sessions for
arbitrary `bits : Fin m → Bool` under the single shared `fcrs`, then opening and delivering all `m`
sessions, outputs `true` with probability `1` for `honestJucCRSEnv`, `dummyAdversary`, and
`C = ∅` (certain acceptance for this specific execution, not a shared-CRS security theorem). -/
theorem eval_exec_jucCRS_honestEnv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : ℕ) (bits : Fin m → Bool) (κ : ℕ) (z : List Bool) :
    (exec (jucCRSProtocol F d m) (dummyAdversary 2 _ _) ∅ (honestJucCRSEnv m bits) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, eval_exec_jucCRSProtocol_eq_fixedCRS]
  suffices h : ∀ crs ∈ (crsSample F d κ).eval.support,
      ((jucFixedCRSMachine F (d κ) m crs κ ∅).run (honestJucCRSEnv m bits κ z)).eval =
        PMF.pure true by
    rw [PMF.bind_congr_on_support _ _ _ h, PMF.bind_const]
  intro crs hcrs
  rcases mem_support_crsSample hcrs with ⟨x, s, t, rfl⟩
  let crs₀ := crsOfExponents F (d κ) x s t
  let f : ∀ q, JucCRSState m → PMF (JucCRSExecSpec m q × JucCRSState m) :=
    fun q st => Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ ∅).handle q).run st)
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (JucCRSState.empty m) (ProbComp.eval_pure _)]
  change (ProbOracleComp.runWith f (honestJucCRSEnv m bits κ z) (JucCRSState.empty m)).map
      Prod.fst = PMF.pure true
  dsimp only [honestJucCRSEnv]
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨okC, st₁⟩ hp => ?_).trans (PMF.bind_const _ _)
  obtain ⟨rfl, hcomm, _⟩ := runWith_honestCommitSessions_support F d κ x s t bits
    (List.finRange m) (List.nodup_finRange m) (JucCRSState.empty m) (fun _ _ => rfl) okC st₁ hp
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  have hopen := runWith_honestOpenSessions_eq F d κ x s t bits (List.finRange m)
    (List.nodup_finRange m) st₁ hcomm
  have hmap : ((ProbOracleComp.runWith f (honestOpenSessions bits (List.finRange m)) st₁).bind
      fun p => (ProbOracleComp.runWith f (pure (true && p.1)) p.2).map Prod.fst) =
      (ProbOracleComp.runWith f (honestOpenSessions bits (List.finRange m)) st₁).map Prod.fst := by
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Bool.true_and]
    exact PMF.bind_pure_comp Prod.fst _
  exact hmap.trans hopen

end Cslib.Crypto.Protocols.UC.JointStateCRS
