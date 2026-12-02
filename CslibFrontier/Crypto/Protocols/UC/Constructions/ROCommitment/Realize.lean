/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Certificates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.SimStep
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Strict-PPT Computational UC Emulation for Random-Oracle Bit Commitment

Upgrades `roCommitProtocol` against `fcom` to uniform strict-PPT `UC.Computational.EmulatesOn`
over admissible adversaries (`ROCommitAdversaryAdmissible`), excluding adversaries that retain
replies across activations (`steady`) or whose request lengths depend on untruncated replies
(`sends`); removing this restriction is tracked in #5293.

The emulation holds across all `C : Finset (Fin 2)` whenever `saltBits`, `outBits` are unary
polytime and eventually `≥ κ` (#8377, #5293). It is scoped to this library's static-corruption,
single-session, two-party, pull-based local port word model (not ITM UC [Canetti2020]), local
programmable `froDyadic` (not global setup [CanettiDPW2007]), built-in authenticated `0 → 1`
channel, and `ROCommitAdversaryAdmissible` / `AdversaryCap` restrictions (`dummyAdversary` is
admitted unconditionally alongside every strict-PPT environment via `roCommit_dummy_witness` and
`roCommitSource_tests_dummy`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.roCommitSource`: real-world `Computational.Profile` for
  `roCommitProtocol` over `control` requiring `ROCommitAdversaryAdmissible` and `AdversaryCap`.
* `Cslib.Crypto.Protocols.UC.roCommitTarget`: unrestricted ideal-world `Computational.Profile` for
  `fcom` at `comIdealNetPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.roCommitSource_eligible_dummy`: `dummyAdversary` is unconditionally
  eligible under `roCommitSource roCommitRealNetPort`.
* `Cslib.Crypto.Protocols.UC.roCommitSource_tests_dummy`: every strict-PPT environment is
  unconditionally admitted when paired with `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.roCommit_admissible_witness`: explicit uniform strict-PPT
  `Computational.Witness` certifying `compSim (roCommitSim saltBits outBits) A` for eligible `A`.
* `Cslib.Crypto.Protocols.UC.roCommit_dummy_witness`: unconditional dummy-adversary
  `Computational.Witness` pairing `dummyAdversary` with `roCommitSim`.
* `Cslib.Crypto.Protocols.UC.roCommit_emulatesOn_admissible`: uniform strict-PPT
  `Computational.EmulatesOn` of `fcom.toProtocol` by `roCommitProtocol saltBits outBits` over
  admissible adversaries (`ROCommitAdversaryAdmissible`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020].
* [R. Canetti, Y. Dodis, R. Pass, and S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Polynomial Turing Turing.MultiTapeTM
open ROCommitmentInternal (lt_two_pow_dyadic roCommitSim_step_cases)
open scoped NNReal ENNReal

private abbrev execIface : WordInterface ROExecSpec :=
  WordInterface.exec comPartyPort roCommitRealNetPort

private abbrev ROEnv :=
  Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR

private abbrev RODummy := dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR

private abbrev RealSt :=
  (CommitterState ℕ ROCommitQuery × ROReceiverState) × RandomOracleState ROCommitQuery ℕ

private abbrev rlen (r : ROCommitRoutedR) := (roCommitRealNetPort.reply r).length

private def roReplyCap (sb ob : ℕ → ℕ) (κ : ℕ) : ℕ := max (sb κ) (ob κ) + 10

private theorem memoize_dyadic_inv {ob : ℕ → ℕ} {κ : ℕ} {q : ROCommitQuery}
    {ca ca' : List (ROCommitQuery × ℕ)} {v : ℕ} (hca : ∀ e ∈ ca, e.2 < 2 ^ ob κ)
    (hm : (v, ca') ∈ (memoize (fun _ => (dyadicSample ob κ).eval) q ca).support) :
    v < 2 ^ ob κ ∧ ∀ e ∈ ca', e.2 < 2 ^ ob κ := by
  rcases (RandomOracle.mem_support_memoize_iff _ q ca (v, ca')).mp hm with ⟨hl, he⟩ | ⟨-, hv, he⟩
  · dsimp only at hl he
    rw [he]
    obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.mp hl
    exact ⟨hca (q, v) (by simp), hca⟩
  · dsimp only at hv he
    rw [he]
    have hlt := lt_two_pow_dyadic hv
    exact ⟨hlt, fun e he => (List.mem_cons.mp he).elim (· ▸ hlt) (hca e)⟩

private theorem reply_len_commit {sb ob : ℕ → ℕ} {κ h : ℕ} (hh : h < 2 ^ ob κ) :
    rlen (.inr (.inl (.commitMsg (some h)))) ≤ roReplyCap sb ob κ := by
  have := length_encNat_le_of_lt_two_pow hh
  unfold roReplyCap
  change (true :: false :: true :: false :: true :: encNat h).length ≤ _
  simp only [List.length_cons]
  omega

private theorem reply_len_open {sb ob : ℕ → ℕ} {κ : ℕ} {o : ROCommitQuery} (ho : o.2 < 2 ^ sb κ) :
    rlen (.inr (.inl (.openMsg (some o)))) ≤ roReplyCap sb ob κ := by
  have := length_encNat_le_of_lt_two_pow ho
  have := length_encROCommitQuery o
  unfold roReplyCap
  change (true :: false :: true :: true :: true :: encROCommitQuery o).length ≤ _
  simp only [List.length_cons]
  omega

private theorem reply_len_ro {sb ob : ℕ → ℕ} {κ v : ℕ} (hv : v < 2 ^ ob κ) :
    rlen (.inr (.inr (.inl (some v)))) ≤ roReplyCap sb ob κ ∧
      rlen (.inr (.inr (.inr v))) ≤ roReplyCap sb ob κ := by
  have := length_encNat_le_of_lt_two_pow hv
  unfold roReplyCap
  change (true :: true :: false :: true :: encNat v).length ≤ _ ∧
    (true :: true :: true :: encNat v).length ≤ _
  simp only [List.length_cons]
  omega

private def RealInv (sb ob : ℕ → ℕ) (κ : ℕ) (st : RealSt) : Prop :=
  st.2.secParam = κ ∧ (∀ e ∈ st.2.cache, e.2 < 2 ^ ob κ) ∧ match st.1.1 with
    | .idle => True
    | .committed h (_, r) | .opened h (_, r) => h < 2 ^ ob κ ∧ r < 2 ^ sb κ

private theorem realStep_plain_pure_inv {sb ob : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {nq : ROCommitNetQ} {st st' : CommitterState ℕ ROCommitQuery × ROReceiverState}
    {ro : RandomOracleState ROCommitQuery ℕ} {r : ROCommitNetR} {x : ROCommitRoutedR × RealSt}
    (hp : ((roCommitHybrid sb κ C).handle (.inr nq)).run st = pure (r, st'))
    (hx : x ∈ (Machine.closeEval (((corruptRouter C (roCommitProtocol sb ob κ C)).handle
      (.inr (.inr (.inl nq)))).run (st, ro))).support)
    (hr : rlen (.inr (.inl r)) ≤ roReplyCap sb ob κ) (hi : RealInv sb ob κ (st', ro)) :
    rlen x.1 ≤ roReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
  have hmem := (closeEval_real_plainNet_pure sb ob κ C nq st st' ro r hp) ▸ hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hmem
  exact ⟨hr, hi⟩

private theorem realStep_deliverCommit_inv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (c : ℕ)
    (comm : CommitterState ℕ ROCommitQuery) (recS : ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (hinv : RealInv sb ob κ ((comm, recS), ro))
    {x : ROCommitRoutedR × RealSt}
    (hx : x ∈ (Machine.closeEval (((corruptRouter C (roCommitProtocol sb ob κ C)).handle
      (.inr (.inr (.inl (.deliverCommit c))))).run ((comm, recS), ro))).support) :
    rlen x.1 ≤ roReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
  obtain ⟨hsec, hca, hcomm⟩ := hinv
  have hack : rlen (.inr (.inl .ack)) ≤ roReplyCap sb ob κ := by
    change 2 ≤ _
    unfold roReplyCap
    omega
  have ofAck {st'} (hp : ((roCommitHybrid sb κ C).handle (.inr (.deliverCommit c))).run
      (comm, recS) = pure (.ack, st')) (hi : RealInv sb ob κ (st', ro)) :=
    realStep_plain_pure_inv hp hx hack hi
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact ofAck (by simp [roCommitHybrid, StateT.run, h1]) ⟨hsec, hca, hcomm⟩
  cases recS with
  | committed _ | opened =>
    exact ofAck (by simp [roCommitHybrid, StateT.run, h1]) ⟨hsec, hca, hcomm⟩
  | waiting =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · exact ofAck (st' := (comm, .committed c)) (by simp [roCommitHybrid, StateT.run, h1, h0])
        ⟨hsec, hca, hcomm⟩
    cases comm with
    | idle => exact ofAck (by simp [roCommitHybrid, StateT.run, h1, h0]) ⟨hsec, hca, hcomm⟩
    | committed h o =>
      by_cases hch : c = h <;>
        exact ofAck (st' := (.committed h o, if c = h then .committed c else .waiting))
          (by simp [roCommitHybrid, StateT.run, h1, h0, hch]) ⟨hsec, hca, hcomm⟩
    | opened h o =>
      by_cases hch : c = h <;>
        exact ofAck (st' := (.opened h o, if c = h then .committed c else .waiting))
          (by simp [roCommitHybrid, StateT.run, h1, h0, hch]) ⟨hsec, hca, hcomm⟩

private theorem realStep_plain_inv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (nq : ROCommitNetQ)
    (comm : CommitterState ℕ ROCommitQuery) (recS : ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (hinv : RealInv sb ob κ ((comm, recS), ro))
    {x : ROCommitRoutedR × RealSt}
    (hx : x ∈ (Machine.closeEval (((corruptRouter C (roCommitProtocol sb ob κ C)).handle
      (.inr (.inr (.inl nq)))).run ((comm, recS), ro))).support) :
    rlen x.1 ≤ roReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
  obtain ⟨hsec, hca, hcomm⟩ := hinv
  have hcap (k : ℕ) (hk : k ≤ 4) : k ≤ roReplyCap sb ob κ := by
    unfold roReplyCap
    omega
  cases nq with
  | readCommit =>
    cases comm with
    | idle =>
      exact realStep_plain_pure_inv (r := .commitMsg none) rfl hx (hcap 4 le_rfl)
        ⟨hsec, hca, hcomm⟩
    | committed _ _ | opened _ _ =>
      exact realStep_plain_pure_inv rfl hx (reply_len_commit hcomm.1) ⟨hsec, hca, hcomm⟩
  | readOpen =>
    cases comm with
    | idle | committed _ _ =>
      exact realStep_plain_pure_inv (r := .openMsg none) rfl hx (hcap 4 le_rfl) ⟨hsec, hca, hcomm⟩
    | opened _ _ =>
      exact realStep_plain_pure_inv rfl hx (reply_len_open hcomm.2) ⟨hsec, hca, hcomm⟩
  | deliverCommit c =>
    exact realStep_deliverCommit_inv sb ob κ C c comm recS ro ⟨hsec, hca, hcomm⟩ hx
  | deliverOpen o =>
    by_cases hcond : (1 : Fin 2) ∉ C ∧ (∃ h, recS = .committed h) ∧
        ((0 : Fin 2) ∈ C ∨ ∃ h', comm = .opened h' o)
    · obtain ⟨h1, ⟨h, rfl⟩, hc⟩ := hcond
      have hmem := (closeEval_real_deliverOpen_query sb ob κ C h1 comm h o ro hsec hc) ▸ hx
      obtain ⟨_, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      exact ⟨hcap 2 (by omega), hsec, (memoize_dyadic_inv hca hm).2, hcomm⟩
    · refine realStep_plain_pure_inv (r := .ack) ?_ hx (hcap 2 (by omega)) ⟨hsec, hca, hcomm⟩
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp [roCommitHybrid, StateT.run, h1]
      cases recS with
      | waiting | opened => simp [roCommitHybrid, StateT.run, h1]
      | committed h =>
        have h0 : (0 : Fin 2) ∉ C := fun h0 => hcond ⟨h1, ⟨h, rfl⟩, .inl h0⟩
        cases comm with
        | idle | committed _ _ => simp [roCommitHybrid, StateT.run, h1, h0]
        | opened h' o' =>
          have hne : o ≠ o' := fun e => hcond ⟨h1, ⟨h, rfl⟩, .inr ⟨h', e ▸ rfl⟩⟩
          simp [roCommitHybrid, StateT.run, h1, h0, hne]

private theorem realStep_inl_inv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : CommitmentInput) (comm : CommitterState ℕ ROCommitQuery)
    (recS : ROReceiverState) (ro : RandomOracleState ROCommitQuery ℕ)
    (hinv : RealInv sb ob κ ((comm, recS), ro)) {x : Option CommitmentOutput × RealSt}
    (hx : x ∈ (Machine.closeEval (((corruptRouter C (roCommitProtocol sb ob κ C)).handle
      (.inl (i, inp))).run ((comm, recS), ro))).support) :
    (comPartyPort.reply x.1).length ≤ roReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
  obtain ⟨hsec, hca, hcomm⟩ := hinv
  have hrep : ∀ r, (comPartyPort.reply r).length ≤ roReplyCap sb ob κ := fun r =>
    (length_comPartyPort_reply_le r).trans (by unfold roReplyCap; omega)
  by_cases hi : i ∈ C
  · have h1 : Machine.closeEval (((corruptRouter C (roCommitProtocol sb ob κ C)).handle
        (.inl (i, inp))).run ((comm, recS), ro)) =
        PMF.pure ((none : Option CommitmentOutput), ((comm, recS), ro)) := by
      rw [corruptRouter_handle_inl_of_mem _ _ hi]
      exact Machine.closeEval_pure _
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp (h1 ▸ hx)
    exact ⟨hrep _, hsec, hca, hcomm⟩
  have ofInl {st' r} (hp : ((roCommitHybrid sb κ C).handle (.inl (i, inp))).run (comm, recS) =
      pure (r, st')) (hc : RealInv sb ob κ (st', ro)) :
      (comPartyPort.reply x.1).length ≤ roReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
    have hmem := (closeEval_real_inl_pure sb ob κ C hi inp (comm, recS) st' ro r hp) ▸ hx
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hmem
    exact ⟨hrep _, hc⟩
  fin_cases i
  · have hi0 : (0 : Fin 2) ∉ C := hi
    dsimp only at hi hx ofInl ⊢
    cases inp <;> cases comm
    · have hmem := (closeEval_real_inl_commit sb ob κ C hi0 _ recS ro hsec) ▸ hx
      obtain ⟨r, hr, hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      obtain ⟨⟨h, _⟩, hmem', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      obtain ⟨hh, hca'⟩ := memoize_dyadic_inv hca hmem'
      exact ⟨hrep _, hsec, hca', hh, lt_two_pow_dyadic hr⟩
    case openCom.committed =>
      exact ofInl (r := none) (st' := (.opened _ _, recS))
        (by simp [roCommitHybrid, StateT.run, hi0]) ⟨hsec, hca, hcomm⟩
    all_goals
      exact ofInl (r := none) (by simp [roCommitHybrid, StateT.run, hi0]) ⟨hsec, hca, hcomm⟩
  · have hi1 : (1 : Fin 2) ∉ C := hi
    dsimp only at hi hx ofInl ⊢
    cases inp <;> cases recS <;>
      exact ofInl (st' := (comm, _))
        (by simp only [roCommitHybrid, StateT.run, hi1, ↓reduceIte]; rfl)
        ⟨hsec, hca, hcomm⟩

private theorem realStep_inv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ ROCommitRoutedQ) (st : RealSt) (hinv : RealInv sb ob κ st)
    (x : ROExecSpec q × RealSt) (hx : x ∈ (Machine.closeEval
      (((corruptRouter C (roCommitProtocol sb ob κ C)).handle q).run st)).support) :
    (execIface.reply q x.1).length ≤ roReplyCap sb ob κ ∧ RealInv sb ob κ x.2 := by
  rcases st with ⟨⟨comm, recS⟩, ro⟩
  obtain ⟨hsec, hca, hcomm⟩ := hinv
  rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (nq | (⟨_, _⟩ | _)))
  · exact realStep_inl_inv sb ob κ C i inp comm recS ro ⟨hsec, hca, hcomm⟩ hx
  · have hmem := (closeEval_real_inr_inl sb ob κ C _ _ (comm, recS) ro) ▸ hx
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hmem
    exact ⟨by change 1 ≤ _; unfold roReplyCap; omega, hsec, hca, hcomm⟩
  · exact realStep_plain_inv sb ob κ C nq comm recS ro ⟨hsec, hca, hcomm⟩ hx
  · have hmem := (closeEval_real_roParty sb ob κ C _ _ (comm, recS) ro) ▸ hx
    rw [hsec] at hmem
    split_ifs at hmem
    · obtain ⟨⟨v, _⟩, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      obtain ⟨hv, hca'⟩ := memoize_dyadic_inv hca hm
      exact ⟨(reply_len_ro (sb := sb) hv).1, rfl, hca', hcomm⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hmem
      exact ⟨by change 3 ≤ _; unfold roReplyCap; omega, hsec, hca, hcomm⟩
  · have hmem := (closeEval_real_roBackdoor sb ob κ C _ (comm, recS) ro) ▸ hx
    rw [hsec] at hmem
    obtain ⟨⟨v, _⟩, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    obtain ⟨hv, hca'⟩ := memoize_dyadic_inv hca hm
    exact ⟨(reply_len_ro (sb := sb) hv).2, rfl, hca', hcomm⟩

private def IdealInv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ROCommitSimState × CommitmentState) : Prop :=
  (∀ e ∈ st.1.cache, e.2 < 2 ^ ob κ) ∧ (∀ h, st.1.simCommit = some h → h < 2 ^ ob κ) ∧
    (∀ o, st.1.simOpen = some o → o.2 < 2 ^ sb κ) ∧
    ((0 : Fin 2) ∉ C → ∀ h, st.1.recState = .committed h → h < 2 ^ ob κ)

private theorem mem_support_of_runFrom_lift {ιL ιR α : Type} {L : ιL → Type} {R : ιR → Type}
    (M : Machine OracleSpec.empty (L ⊕ₒ R)) (prog : ProbOracleComp R α) (s : M.State)
    {a : α} {s' : M.State}
    (h : (a, s') ∈ (Machine.closeEval (M.runFrom (Machine.liftRightProgram L prog) s)).support) :
    a ∈ OracleComp.support prog := by
  induction prog generalizing s with
  | pure b =>
    have heq : Machine.closeEval (M.runFrom (Machine.liftRightProgram L (pure b)) s) =
        PMF.pure (b, s) := by
      simp only [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]
    have hmem : (a, s') = (b, s) := (PMF.mem_support_pure_iff _ _).mp (heq ▸ h)
    cases (Prod.mk.inj hmem).1
    exact Set.mem_singleton _
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      have heq : Machine.closeEval (M.runFrom (Machine.liftRightProgram L
            (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) s) =
          (ProbComp.unifFin k).eval.bind fun u =>
            Machine.closeEval (M.runFrom (Machine.liftRightProgram L (cont u)) s) := by
        simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
          Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
          Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map, Function.comp_def]
      obtain ⟨u, hu, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp (heq ▸ h)
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨u, by rwa [← ProbOracleComp.support_sample] at hu, ih u s h2⟩
    | inr q =>
      have heq : Machine.closeEval (M.runFrom (Machine.liftRightProgram L
            (ProbOracleComp.query q >>= cont)) s) =
          (Machine.closeEval ((M.handle (.inr q)).run s)).bind fun rs =>
            Machine.closeEval (M.runFrom (Machine.liftRightProgram L (cont rs.1)) rs.2) := by
        simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
          Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
      obtain ⟨⟨r, s₁⟩, _, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp (heq ▸ h)
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨r, by rw [ProbOracleComp.supportWith_query]; exact Set.mem_univ _, ih r s₁ h2⟩

private theorem idealStep_inv (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ ROCommitRoutedQ) (st : ROCommitSimState × CommitmentState)
    (hinv : IdealInv sb ob κ C st) (x : ROExecSpec q × (ROCommitSimState × CommitmentState))
    (hx : x ∈ (Machine.closeEval
      (((execMachine fcom.toProtocol (roCommitSim sb ob) κ C).handle q).run st)).support) :
    (execIface.reply q x.1).length ≤ roReplyCap sb ob κ ∧ IdealInv sb ob κ C x.2 := by
  rcases st with ⟨s, sF⟩
  obtain ⟨hca, hsc, hso, hrec⟩ := hinv
  rcases q with ⟨i, inp⟩ | nq
  · have hrep : ∀ r, (comPartyPort.reply r).length ≤ roReplyCap sb ob κ := fun r =>
      (length_comPartyPort_reply_le r).trans (by unfold roReplyCap; omega)
    by_cases hi : i ∈ C
    · have h1 : Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim sb ob) κ C).handle
          (.inl (i, inp))).run (s, sF)) =
          PMF.pure ((none : Option CommitmentOutput), (s, sF)) := by
        rw [execMachine_handle_inl_of_mem _ _ _ _ hi]
        exact Machine.closeEval_pure _
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp (h1 ▸ hx)
      exact ⟨hrep _, hca, hsc, hso, hrec⟩
    · have hmem := (closeEval_ideal_inl sb ob κ C hi inp s sF) ▸ hx
      obtain ⟨⟨_, _⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      exact ⟨hrep _, hca, hsc, hso, hrec⟩
  · have hmem := (Machine.closeEval_comp_handle (liftAdversary (roCommitSim sb ob κ C))
      (corruptRouter C (fcom.toProtocol κ C)) (.inr nq) s sF) ▸ hx
    obtain ⟨⟨⟨r, s'⟩, _⟩, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    have hack : 2 ≤ roReplyCap sb ob κ := by
      unfold roReplyCap
      omega
    rcases roCommitSim_step_cases sb ob κ C nq s (mem_support_of_runFrom_lift _ _ _ hm) with
      ⟨hr, rfl⟩ | ⟨h, hc, rfl, rfl⟩ | ⟨h, _, hh, rfl, rfl⟩ | ⟨o, ho, rfl, rfl⟩ |
      ⟨_, rv, h, _, hrv, hh, rfl, rfl⟩ | ⟨c, _, _, sc', rs', _, hsc', hrs', rfl, rfl⟩ |
      ⟨_, rv, hRec, h0, hrc, _, hrv, rs', hrs', rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ |
      ⟨_, v, _, rs', _, hmo, hrs', hr, rfl⟩
    · exact ⟨hr.trans (by unfold roReplyCap; omega), hca, hsc, hso, hrec⟩
    · exact ⟨reply_len_commit (hsc h hc), hca, hsc, hso, hrec⟩
    · exact ⟨reply_len_commit hh, hca, fun _ e => by cases e; exact hh, hso, hrec⟩
    · exact ⟨reply_len_open (hso o ho), hca, hsc, hso, hrec⟩
    · have hhL := hh.elim (hsc h) And.right
      exact ⟨reply_len_open hrv, fun e he => (List.mem_cons.mp he).elim (· ▸ hhL) (hca e),
        fun _ e => by cases e; exact hhL, fun _ e => by cases e; exact hrv, hrec⟩
    · have hscB : ∀ h, sc' = some h → h < 2 ^ ob κ := fun h eh =>
        hsc'.elim (fun e => hsc h (e ▸ eh)) fun ⟨_, _, hlt, e⟩ =>
          Option.some.inj (e.symm.trans eh) ▸ hlt
      exact ⟨hack, hca, hscB, hso, fun h0 _ eh =>
        hrs'.elim (fun e => by cases e.symm.trans eh) fun ⟨e, hc0⟩ => by
          cases e.symm.trans eh
          exact hc0.elim (fun h0' => (h0 h0').elim) (hscB c)⟩
    · exact ⟨hack, fun e he => (List.mem_cons.mp he).elim (· ▸ hrec h0 hRec hrc) (hca e),
        hsc, fun _ e => by cases e; exact hrv, fun h0' _ eh =>
          hrs'.elim (fun e => by cases e.symm.trans eh; exact hrec h0' hRec hrc)
            fun e => by cases e.symm.trans eh⟩
    · exact ⟨hack, hca, hsc, hso, fun _ _ e => by cases e⟩
    · obtain ⟨hv, hca'⟩ := memoize_dyadic_inv hca hmo
      refine ⟨hr.elim (· ▸ hack) (fun e => e.elim (· ▸ (reply_len_ro hv).1)
          (· ▸ (reply_len_ro hv).2)), hca', hsc, hso, fun h0 h eh =>
        hrs'.elim (fun e => hrec h0 h (e ▸ eh)) fun ⟨_, e⟩ => by cases e.symm.trans eh⟩

/-! ### Invariant lowering and `PolyBounded` extraction from `Environment.IsPPT` -/

private theorem runWith_lowerWith_of_inv {ι : Type} {E : ι → Type} {α σ : Type}
    (I : WordInterface E) {limit : ℕ} (oracle : (q : ι) → StateT σ PMF (E q)) (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ (oracle q s).support, (I.reply q x.1).length ≤ limit ∧ inv x.2)
    (program : ProbOracleComp E α) (s : σ) (hs : inv s) :
    ProbOracleComp.runWith (I.encodeOracle oracle) (program.lowerWith I limit) s =
      ProbOracleComp.runWith oracle program s := by
  induction program generalizing s with
  | pure _ => rfl
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change ProbOracleComp.runWith (I.encodeOracle oracle)
          ((ProbOracleComp.sample (ProbComp.unifFin k) >>= cont).lowerWith I limit) s =
        ProbOracleComp.runWith oracle (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        PMF.bind_map, Function.comp_def]
      congr 1
      funext u
      exact ih u s hs
    | inr q =>
      change ProbOracleComp.runWith (I.encodeOracle oracle)
          ((ProbOracleComp.query q >>= cont).lowerWith I limit) s =
        ProbOracleComp.runWith oracle (ProbOracleComp.query q >>= cont) s
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        WordInterface.encodeOracle_eq_wordOracle, WordInterface.toOracleCodec,
        OracleCodec.wordOracle, I.decodeQuery_request, ↓reduceIte, PMF.bind_map, Function.comp_def]
      rw [show (⇑(I.reply q) <$> oracle q) s = (oracle q s).map (Prod.map (I.reply q) id) from rfl,
        PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hm => ?_
      obtain ⟨hfit, hs'⟩ := hstep q s hs (r, s') hm
      simp only [Function.comp_def, Prod.map_apply, id_eq, List.take_of_length_le hfit,
        I.decodeReply_reply]
      exact ih r s' hs'

private theorem isQueryBounded_ptm_runFrom {k : ℕ} {Control Op : Type} [DecidableEq Op]
    (M : MultiTapePTM k Bool Control Op) {inp : List Bool} (fuel : ℕ)
    (cfg : MultiTapeMachine.Config k Bool Control Op inp) :
    OracleComp.IsQueryBounded (M.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun op w => ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, w))
      fuel cfg) (2 * fuel) := by
  have hub : OracleComp.IsQueryBounded (ProbComp.uniform Bool) 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  induction fuel generalizing cfg with
  | zero =>
    rw [MultiTapePTM.runFrom_zero]
    exact OracleComp.IsCostBounded.pure _ 0
  | succ f ih =>
    rw [MultiTapePTM.runFrom_succ]
    cases cfg.tapes.state with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some ctrl =>
      refine ((Machine.isQueryBounded_sample hub).bind (m := 1 + 2 * f) fun coin => ?_).mono
        (by omega)
      cases M.tr ctrl cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols coin with
      | step _ _ _ => exact (ih _).mono (by omega)
      | query _ _ => exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind
          fun _ => ih _).mono (by omega)

private theorem exists_polyBounded_equiv_of_isPPT {Z : ROEnv}
    (hZ : Z.IsPPT comPartyPort roCommitRealNetPort) {L D : ℕ → ℕ} {cL dL cD dD : ℕ}
    (hL : ∀ κ, L κ ≤ cL * (κ + 1) ^ dL) (hD : ∀ κ, D κ ≤ cD * (κ + 1) ^ dD) :
    ∃ (Z' : ROEnv) (pZ : Polynomial ℕ), Z'.PolyBounded pZ ∧ ∀ κ z, z.length ≤ D κ → ∀ {σ : Type}
        (oracle : (q : (Fin 2 × CommitmentInput) ⊕ ROCommitRoutedQ) → StateT σ PMF (ROExecSpec q))
        (inv : σ → Prop), (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
          (execIface.reply q x.1).length ≤ L κ ∧ inv x.2) →
        ∀ s, inv s → (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
          (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst := by
  obtain ⟨_, _, _, _, M, c, d, hM⟩ := hZ
  let lift (cw : execIface.Channel × List Bool) : ProbOracleComp ROExecSpec (List Bool) :=
    execIface.reply (execIface.decodeQuery cw.1 cw.2) <$>
      ProbOracleComp.query (execIface.decodeQuery cw.1 cw.2)
  let ep (κ : ℕ) (z : List Bool) : EnvParam := ⟨κ, L κ, z.take (D κ)⟩
  let fuel (κ : ℕ) (z : List Bool) : ℕ := c * ((encEnvParam (ep κ z)).length + 1) ^ d
  let Z' : ROEnv := fun κ z => Decoder.bool.decode <$>
    ProbOracleComp.simulate lift (M.runOracle (fuel κ z) (encEnvParam (ep κ z)))
  let base : Polynomial ℕ := 2 * X + 2 * (C cL * (X + 1) ^ dL) + C cD * (X + 1) ^ dD + 3
  let pZ : Polynomial ℕ := C (2 * c) * base ^ d
  refine ⟨Z', pZ, fun κ z => ?_, fun κ z hz σ oracle inv hstep s hs => ?_⟩
  · have hlen : (encEnvParam (ep κ z)).length + 1 ≤ base.eval κ := by
      have := List.length_take_le (D κ) z
      have := hL κ
      have := hD κ
      simp only [encEnvParam_apply, encEnvParamFields, ep, base, length_encProd, encUnary_apply,
        List.length_replicate, encBits_apply, eval_add, eval_mul, eval_pow, eval_C, eval_X,
        eval_ofNat, eval_one]
      omega
    have hfb : 2 * fuel κ z ≤ pZ.eval κ := by
      simp only [fuel, pZ, eval_mul, eval_pow, eval_C]
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left (2 * c) (Nat.pow_le_pow_left hlen d)
    have hsimB : OracleComp.IsQueryBounded (ProbOracleComp.simulate lift
        (M.runOracle (fuel κ z) (encEnvParam (ep κ z)))) (2 * fuel κ z) := by
      rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
      exact (isQueryBounded_ptm_runFrom M _ _).interpret fun
        | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
        | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr hsimB).mono hfb
  · have he : ep κ z = ⟨κ, L κ, z⟩ := by simp [ep, List.take_of_length_le hz]
    have hsim : ProbOracleComp.runWith oracle (ProbOracleComp.simulate lift
        (M.runOracle (fuel κ z) (encEnvParam (ep κ z)))) s =
        ProbOracleComp.runWith (execIface.encodeOracle oracle)
          (M.runOracle (fuel κ z) (encEnvParam (ep κ z))) s := by
      rw [ProbOracleComp.runWith_simulate]
      congr 1
      funext ⟨ch, w⟩ t
      simp only [lift, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      exact (execIface.encodeOracle_apply oracle ch w t).symm
    change PMF.map Prod.fst (ProbOracleComp.runWith oracle (Z κ z) s) =
      PMF.map Prod.fst (ProbOracleComp.runWith oracle (Decoder.bool.decode <$>
        ProbOracleComp.simulate lift (M.runOracle (fuel κ z) (encEnvParam (ep κ z)))) s)
    rw [ProbOracleComp.runWith_map, hsim, ← hM (ep κ z) σ (execIface.encodeOracle oracle) s, he,
      ProbOracleComp.runWith_map, runWith_lowerWith_of_inv execIface oracle inv hstep _ s hs,
      PMF.map_comp, PMF.map_comp]
    congr 1

private theorem roCommit_close_dummy {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ sb κ) (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ ob κ)
    (C : Finset (Fin 2)) {Z : ROEnv} (hZ : Z.IsPPT comPartyPort roCommitRealNetPort) :
    Computational.Close (exec (roCommitProtocol sb ob) RODummy C Z)
      (exec fcom.toProtocol (roCommitSim sb ob) C Z) := by
  intro draw hdraw
  obtain ⟨cS, dS, hS⟩ := hp.saltBits_poly.polyBounded_length.exists_le
  obtain ⟨cO, dO, hO⟩ := hp.outBits_poly.polyBounded_length.exists_le
  obtain ⟨cD, dD, hD⟩ := hdraw.length_le
  have hL : ∀ κ, roReplyCap sb ob κ ≤ (cS + cO + 10) * (κ + 1) ^ max dS dO := fun κ => by
    have hp_le {c d} (hd : d ≤ max dS dO) : c * (κ + 1) ^ d ≤ c * (κ + 1) ^ max dS dO :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
    have h1 : sb κ ≤ cS * (κ + 1) ^ dS := by simpa using hS κ
    have h2 : ob κ ≤ cO * (κ + 1) ^ dO := by simpa using hO κ
    have := hp_le (c := cS) (le_max_left dS dO)
    have := hp_le (c := cO) (le_max_right dS dO)
    have : 10 ≤ 10 * (κ + 1) ^ max dS dO :=
      Nat.le_mul_of_pos_right 10 (Nat.pow_pos (Nat.succ_pos _))
    unfold roReplyCap
    simp only [Nat.add_mul]
    omega
  obtain ⟨Z', pZ, hZ'bd, heq⟩ :=
    exists_polyBounded_equiv_of_isPPT hZ hL (D := fun κ => cD * (κ + 1) ^ dD) fun _ => le_rfl
  have hbound : ∀ κ, Game.advantage
      (Computational.sampled (exec (roCommitProtocol sb ob) RODummy C Z) draw κ)
      (Computational.sampled (exec fcom.toProtocol (roCommitSim sb ob) C Z) draw κ) ≤
      roCommitDummyError sb ob pZ κ := fun κ => Game.closeTo_iff_advantage_le.mp <| by
    simpa only [Computational.sampled, zero_add] using (CloseTo.refl (draw κ).eval).bind
      (f := fun z => (exec (roCommitProtocol sb ob) RODummy C Z κ z).eval)
      (g := fun z => (exec fcom.toProtocol (roCommitSim sb ob) C Z κ z).eval)
      (δ := (roCommitDummyError sb ob pZ κ : ℝ≥0∞)) fun z hz => by
        refine Game.closeTo_iff_advantage_le.mpr ?_
        have hzL : z.length ≤ cD * (κ + 1) ^ dD := by simpa using hD κ z hz
        have hR : (exec (roCommitProtocol sb ob) RODummy C Z κ z).eval =
            (exec (roCommitProtocol sb ob) RODummy C Z' κ z).eval := by
          rw [exec_dummyAdversary, exec_dummyAdversary,
            SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_real_init sb ob κ C),
            SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_real_init sb ob κ C)]
          exact heq κ z hzL _ (RealInv sb ob κ) (realStep_inv sb ob κ C)
            ((.idle, .waiting), { secParam := κ, cache := [] }) ⟨rfl, by simp, trivial⟩
        have hI : (exec fcom.toProtocol (roCommitSim sb ob) C Z κ z).eval =
            (exec fcom.toProtocol (roCommitSim sb ob) C Z' κ z).eval := by
          rw [exec, exec, SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_ideal_init sb ob κ C),
            SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_ideal_init sb ob κ C)]
          exact heq κ z hzL _ (IdealInv sb ob κ C) (idealStep_inv sb ob κ C)
            ({}, .idle) ⟨by simp, by simp, by simp, by simp⟩
        simpa only [advantage, Game.advantage, hR, hI] using
          advantage_roCommitSim_le sb ob C hZ'bd κ z
  exact negligible_of_le (negligible_roCommitDummyError hSalt hOut pZ) hbound

/-! ### Source and target profiles and headline `EmulatesOn` theorems -/

/-- Real-world `Computational.Profile` for `roCommitProtocol` over `control` (#8377, #5293). -/
@[expose] def roCommitSource {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR := ⟨roCommitRealNetPort, ROCommitAdversaryAdmissible control,
    Computational.AdversaryCap comPartyPort roCommitRealNetPort control⟩

/-- Ideal-world `Computational.Profile` for `fcom` at `comIdealNetPort` (#8377, #5293). -/
@[expose] def roCommitTarget (AdvQ AdvR : Type) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR := ⟨comIdealNetPort, fun _ => True, fun _ _ _ => True⟩

/-- The dummy adversary is unconditionally eligible under `roCommitSource`. -/
theorem roCommitSource_eligible_dummy :
    (roCommitSource roCommitRealNetPort).Eligible roCommitRealNetPort
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 roCommitRealNetPort, roCommitAdversaryAdmissible_dummy⟩

/-- Every strict-PPT environment is unconditionally admitted when paired with `dummyAdversary`. -/
theorem roCommitSource_tests_dummy (C : Finset (Fin 2))
    {Z : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR}
    (hZ : Z.IsPPT comPartyPort roCommitRealNetPort) :
    (roCommitSource roCommitRealNetPort).Tests comPartyPort roCommitRealNetPort
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) C Z := by
  refine ⟨hZ, ?_⟩
  change Computational.AdversaryCap comPartyPort roCommitRealNetPort roCommitRealNetPort RODummy C Z
  apply Computational.ReplyCap.of_global
  simpa only [RODummy, dummyAdversary, liftAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := 2) execIface

/-- Original library result (no cited source theorem): explicit uniform strict-PPT
`Computational.Witness` certifying `compSim (roCommitSim saltBits outBits) A` for admissible
adversaries `A` (`ROCommitAdversaryAdmissible`, excluding adversaries that retain replies across
activations via `steady` or whose request lengths depend on untruncated replies via `sends`;
removing this restriction is tracked in #5293), when `saltBits`, `outBits` are unary polytime and
eventually `≥ κ` (#8377, #5293; static-corruption pull-based local ports, not ITM UC [Canetti2020];
local programmable `froDyadic`, not global setup [CanettiDPW2007]; authenticated `0 → 1` channel;
`AdversaryCap` on environments). -/
theorem roCommit_admissible_witness {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ) (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR} (hA : (roCommitSource control).Eligible control A) :
    Computational.Witness comPartyPort control (roCommitSource control)
      (roCommitTarget AdvQ AdvR) (roCommitProtocol saltBits outBits) fcom.toProtocol A
      (compSim (roCommitSim saltBits outBits) A) := by
  refine ⟨⟨isPPT_compSim_roCommitSim hp hA.2, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C Z hZ draw hdraw => ?_⟩
  obtain ⟨L, hL, hfit⟩ := hZ.2
  have hAZ := hZ.1.link_of_reachable (hA.1.liftAdversary (party := comPartyPort)) C L hL hfit
  refine (roCommit_close_dummy hp hSalt hOut C hAZ draw hdraw).congr fun κ => ?_
  have hs {f g : ℕ → List Bool → ProbComp Bool} (h : ∀ z, f κ z = g κ z) :
      Computational.sampled f draw κ = Computational.sampled g draw κ := by
    unfold Computational.sampled
    congr 1
    funext z
    rw [h]
  rw [hs (fun z => exec_eq_exec_dummy _ A C Z κ z), hs (fun z => exec_compSim _ _ A C Z κ z)]
  rfl

/-- Original library result (no cited source theorem): unrestricted dummy-adversary
`Computational.Witness` pairing `dummyAdversary` with `roCommitSim` across all `C : Finset (Fin 2)`
and all strict-PPT environments (`roCommitSource_tests_dummy`) (#8377, #5293; pull-based local
ports, local programmable `froDyadic` rather than global setup [CanettiDPW2007], authenticated
`0 → 1` channel; not ITM UC [Canetti2020]). -/
theorem roCommit_dummy_witness {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ) (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ) :
    Computational.Witness comPartyPort roCommitRealNetPort
      (roCommitSource roCommitRealNetPort)
      (roCommitTarget ROCommitRoutedQ ROCommitRoutedR)
      (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) (roCommitSim saltBits outBits) :=
  ⟨⟨isPPT_roCommitSim hp, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C _ hZ => roCommit_close_dummy hp hSalt hOut C hZ.1⟩

/-- Original library result (no cited source theorem): uniform strict-PPT
`Computational.EmulatesOn` of `fcom.toProtocol` by `roCommitProtocol saltBits outBits` over
admissible adversaries (`ROCommitAdversaryAdmissible`), excluding adversaries that retain replies
across activations (`steady`) or whose request lengths depend on untruncated replies (`sends`);
removing this restriction is tracked in #5293.

Holds over arbitrary `control` and across all `C : Finset (Fin 2)` whenever `saltBits`, `outBits`
are unary polytime and eventually `≥ κ` (#8377, #5293; zero hardness assumption in the local
programmable random-oracle hybrid model; pull-based local ports, not ITM UC [Canetti2020]; local
programmable `froDyadic`, not global setup [CanettiDPW2007]; authenticated `0 → 1` channel;
`AdversaryCap` on environments, with `dummyAdversary` and all strict-PPT environments admitted
unconditionally via `roCommit_dummy_witness` and `roCommitSource_tests_dummy`). -/
theorem roCommit_emulatesOn_admissible {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ) (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn comPartyPort control (roCommitSource control)
      (roCommitTarget AdvQ AdvR) (roCommitProtocol saltBits outBits) fcom.toProtocol :=
  fun _ hA =>
    ⟨compSim (roCommitSim saltBits outBits) _, roCommit_admissible_witness hp hSalt hOut control hA⟩

end Cslib.Crypto.Protocols.UC

end
