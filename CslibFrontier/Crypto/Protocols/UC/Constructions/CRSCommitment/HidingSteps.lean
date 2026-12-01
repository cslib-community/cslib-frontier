/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Binding
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# CRS-Hybrid Dual-Mode DDH Commitment: Honest-Committer Step Kernels

Internal closed single-step PMF transition kernels and pre-sampling lemmas used by
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security` for the honest-committer
(`0 ∉ C`) 6-hop DDH reduction (#5293, #8377).

All declarations live under `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal` and are imported
privately by `Security`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.CRSExecQ`: query type alias for the
  $\mathcal{F}_{\mathrm{crs}}$-hybrid commitment execution (sharing `CRSExecSpec`,
  `evalFcomSimProg`, and its pure/bind/backdoor laws with
  `CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Binding`).
* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.simCommitPair`: simulator commitment ciphertext
  `{ c₁ := r₀ • g, c₂ := (r₀ * x) • g }` under trapdoor `x`.
* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.fixedCRSStepWithPMF`: closed single-step PMF
  kernel of `fixedCRSMachine` parameterized by the committer's exponent law.
* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.simInitHonest`,
  `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.idealSimStepWithPMF`: honest-committer initial
  simulator state and closed single-step PMF kernel parameterized by the simulator's randomness law.

## Main results

* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.runWith_map_fst_simulation_of_invariant`:
  output-marginal corollary of `ProbOracleComp.runWith_simulation_of_invariant`.
* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.closeEval_fixedCRSMachine_eq_stepWithPMF`,
  `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.runWith_fixedCRSStepWithPMF_eq_bind`:
  step kernel identification and single-draw pre-sampling for `fixedCRSMachine` (Hop 3).
* `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.execIdeal_init_honest`,
  `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.closeEval_execIdeal_eq_idealSimStepWithPMF`,
  `Cslib.Crypto.Protocols.UC.CRSCommitmentInternal.runWith_idealSimStepWithPMF_eq_bind`:
  initialization, step kernel identification, and single-draw pre-sampling for the honest-committer
  ideal execution (Hop 5).
-/

public section

namespace Cslib.Crypto.Protocols.UC.CRSCommitmentInternal

open Probability
open Cslib.Crypto
open scoped ENNReal NNReal

/-- Environment query type for the $\mathcal{F}_{\mathrm{crs}}$-hybrid commitment execution. -/
abbrev CRSExecQ : Type :=
  Fin 2 × CommitmentInput ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ

/-! ### General `runWith`, pre-sampling, and algebraic helpers -/

/-- Output-marginal corollary of `ProbOracleComp.runWith_simulation_of_invariant`. -/
theorem runWith_map_fst_simulation_of_invariant {Query α State State' : Type}
    {spec : Query → Type}
    (f₁ : (q : Query) → StateT State PMF (spec q))
    (f₂ : (q : Query) → StateT State' PMF (spec q))
    (relate : State → PMF State') (inv : State → Prop)
    (preserve : ∀ q s, inv s → ∀ a s', (a, s') ∈ (f₁ q s).support → inv s')
    (step : ∀ q s, inv s →
      (f₁ q s).bind (fun (a, s') => (relate s').map (a, ·)) = (relate s).bind (f₂ q))
    (prog : ProbOracleComp spec α) (s : State) (hs : inv s) :
    (ProbOracleComp.runWith f₁ prog s).map Prod.fst =
      (relate s).bind fun s' => (ProbOracleComp.runWith f₂ prog s').map Prod.fst := by
  have h := congrArg (·.map Prod.fst)
    (ProbOracleComp.runWith_simulation_of_invariant f₁ f₂ relate inv preserve step prog s hs)
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_const] at h
  exact h

private noncomputable def presampleRelate {State R : Type} (dR : PMF R)
    (read : State → Option R) (s : State) : PMF (State × R) :=
  match read s with
  | none => dR.map (s, ·)
  | some r => PMF.pure (s, r)

/-- Shared lazy-vs-eager single-draw pre-sampling rule for stateful PMF handlers. -/
private theorem runWith_presample {Query α State R : Type} {spec : Query → Type}
    (step : PMF R → (q : Query) → StateT State PMF (spec q))
    (dR : PMF R) (read : State → Option R) (s₀ : State) (h₀ : read s₀ = none)
    (hstep : ∀ q s,
      (step dR q s).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind fun p =>
        (step (PMF.pure p.2) q p.1).map fun (x : spec q × State) => (x.1, (x.2, p.2)))
    (prog : ProbOracleComp spec α) :
    (ProbOracleComp.runWith (step dR) prog s₀).map Prod.fst =
      dR.bind fun r => (ProbOracleComp.runWith (step (PMF.pure r)) prog s₀).map Prod.fst := by
  let f₂ : (q : Query) → StateT (State × R) PMF (spec q) :=
    fun q p => (step (PMF.pure p.2) q p.1).map fun x => (x.1, (x.2, p.2))
  have h := runWith_map_fst_simulation_of_invariant (step dR) f₂ (presampleRelate dR read)
    (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun q s _ => hstep q s) prog s₀ trivial
  rw [h]; dsimp only [presampleRelate]; rw [h₀, PMF.bind_map]
  refine congrArg dR.bind (funext fun r => ?_)
  exact ProbOracleComp.runWith_map_fst_of_invariant f₂ (step (PMF.pure r)) Prod.fst
    (fun p => p.2 = r)
    (fun q p hp _ p' hm => by
      rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hp)
    (fun q p hp => by
      subst hp; simp only [f₂, PMF.map_comp, Function.comp_def]; exact PMF.map_id _)
    prog (s₀, r) rfl

private theorem presample_pure_step {α State R : Type} {dR : PMF R} {read : State → Option R}
    {a : α} {s s' : State} {g : State × R → PMF (α × (State × R))}
    (hread : read s' = read s) (hg : ∀ r, g (s, r) = PMF.pure (a, (s', r))) :
    (PMF.pure (a, s')).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind g := by
  rw [PMF.pure_bind]; dsimp only [presampleRelate]; rw [hread]
  cases read s with
  | none =>
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, hg]
    rw [← PMF.bind_pure_comp]; rfl
  | some r => simp only [PMF.pure_bind, PMF.pure_map, hg]

private theorem presample_draw_step {α State R : Type} {dR : PMF R} {read : State → Option R}
    {s : State} {out : R → α × State} {g : State × R → PMF (α × (State × R))}
    (hnone : read s = none) (hsome : ∀ r, read (out r).2 = some r)
    (hg : ∀ r, g (s, r) = PMF.pure ((out r).1, ((out r).2, r))) :
    (dR.map out).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind g := by
  simp only [presampleRelate, hnone, PMF.bind_map, Function.comp_def, hg]
  refine congrArg dR.bind (funext fun r => ?_)
  simp only [hsome r, PMF.pure_map]

private theorem clampWord_clampWord (B : ℕ) (w : List Bool) :
    clampWord B (clampWord B w) = clampWord B w := by
  by_cases h : w.length ≤ B <;>
    simp only [clampWord, h, ↓reduceIte, List.length_nil, Nat.zero_le]

private theorem sanitizeSimState_simCommit_idem (B q : ℕ) (st : CRSSimState) :
    (sanitizeSimState B q (sanitizeSimState B q st)).simCommit =
      (sanitizeSimState B q st).simCommit := by
  cases h : st.simCommit with
  | none => simp only [sanitizeSimState, h, Option.map_none]
  | some sc =>
    simp only [sanitizeSimState, h, Option.map_some, clampWord_clampWord, Nat.mod_mod]

private theorem sanitizeSimState_simCommit_of_eq {B q : ℕ} {s stRaw : CRSSimState}
    (hs : s.simCommit = (sanitizeSimState B q stRaw).simCommit) :
    (sanitizeSimState B q (sanitizeSimState B q s)).simCommit =
      (sanitizeSimState B q stRaw).simCommit := by
  rw [sanitizeSimState_simCommit_idem]
  have hid := sanitizeSimState_simCommit_idem B q stRaw
  simpa only [sanitizeSimState, hs] using hid

/-- Simulator commitment ciphertext `{ c₁ := r₀ • g, c₂ := (r₀ * x) • g }` encoded for an
equivocable CRS with trapdoor `x`. -/
def simCommitPair (F : PrimeOrderGroupFamily) (desc : F.Desc) (xNat : ℕ)
    (r₀ : ZMod (F.order desc)) : CRSCommitMsg :=
  let wg := F.encode desc (F.generator desc)
  { c₁ := F.smul (desc, r₀.val, wg), c₂ := F.smul (desc, (r₀.val * xNat) % F.order desc, wg) }

/-- `simCommitPair` equals `dualModeCommit` on bit `false` under the equivocable CRS
`crsOfExponents F desc x s (x * s)`. -/
theorem simCommitPair_eq_dualModeCommit_false (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s r₀ : ZMod (F.order desc)) :
    simCommitPair F desc x.val r₀ =
      dualModeCommit F desc (crsOfExponents F desc x s (x * s)) false r₀.val := by
  rw [dualModeCommit_crsOfExponents]
  simp only [simCommitPair, Bool.false_eq_true, ↓reduceIte, F.smul_encode, ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

private theorem smul_nat_eq_val (F : PrimeOrderGroupFamily) (desc : F.Desc) (k : ℕ) :
    F.smul (desc, k, F.encode desc (F.generator desc)) =
      F.smul (desc, (k : ZMod (F.order desc)).val, F.encode desc (F.generator desc)) := by
  simp only [F.smul_encode, ZMod.natCast_zmod_val]

private theorem smul_mul_mod_eq_val (F : PrimeOrderGroupFamily) (desc : F.Desc) (k m : ℕ) :
    F.smul (desc, (k * m) % F.order desc, F.encode desc (F.generator desc)) =
      F.smul (desc, ((k : ZMod (F.order desc)).val * m) % F.order desc,
        F.encode desc (F.generator desc)) := by
  simp only [F.smul_encode, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]

/-! ### Parameterized fixed-CRS handler and pre-sampling (Hop 3) -/

/-- Closed single-step PMF transition kernel of `fixedCRSMachine` parameterized by the
honest committer's exponent distribution `dR`. -/
@[expose] noncomputable def fixedCRSStepWithPMF (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc))) :
    (q : CRSExecQ) →
      StateT (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) PMF (CRSExecSpec q)
  | .inl (i, x) => fun st =>
    if i ∈ C then PMF.pure (none, st)
    else if i = 0 then
      match x, st.1 with
      | .commit b, .idle =>
        let B := elemLenBound F desc
        dR.map fun r =>
          (none, (.committed (dualModeCommit F desc (clampCRS B crs) b r.val)
            { bit := b, rand := r.val }, st.2))
      | .openCom, .committed c o => PMF.pure (none, (.opened c o, st.2))
      | _, _ => PMF.pure (none, st)
    else
      match x, st.2 with
      | .query, .committed _ => PMF.pure (some .receipt, st)
      | .query, .opened b => PMF.pure (some (.opened b), st)
      | _, _ => PMF.pure (none, st)
  | .inr (.inl _) => fun st => PMF.pure (.inl none, st)
  | .inr (.inr (.inl nq)) => fun st =>
    let B := elemLenBound F desc
    let qOrd := F.order desc
    let cCRS := clampCRS B crs
    match nq with
    | .readCommit =>
      let resp := match st.1 with
        | .idle => none
        | .committed c _ | .opened c _ =>
          some { c₁ := clampWord B c.c₁, c₂ := clampWord B c.c₂ }
      PMF.pure (.inr (.inl (.commitMsg resp)), st)
    | .readOpen =>
      let resp := match st.1 with
        | .opened _ o => some { bit := o.bit, rand := o.rand % qOrd }
        | _ => none
      PMF.pure (.inr (.inl (.openMsg resp)), st)
    | .deliverCommit c =>
      if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), st)
      else match st.2 with
        | .waiting =>
          let allow := if (0 : Fin 2) ∈ C then true else match st.1 with
            | .committed c₀ _ | .opened c₀ _ => decide (c = c₀)
            | .idle => false
          if allow then PMF.pure (.inr (.inl .ack), (st.1, .committed c))
          else PMF.pure (.inr (.inl .ack), st)
        | _ => PMF.pure (.inr (.inl .ack), st)
    | .deliverOpen o =>
      if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), st)
      else match st.2 with
        | .committed c =>
          let allow := if (0 : Fin 2) ∈ C then true else match st.1 with
            | .opened _ o₀ => decide (o = o₀)
            | _ => false
          if allow && dualModeVerify F desc cCRS c o then
            PMF.pure (.inr (.inl .ack), (st.1, .opened o.bit))
          else PMF.pure (.inr (.inl .ack), st)
        | _ => PMF.pure (.inr (.inl .ack), st)
  | .inr (.inr (.inr (.inl (i, ())))) => fun st =>
    if i ∈ C then PMF.pure (.inr (.inr (.inl (some (clampCRS (elemLenBound F desc) crs)))), st)
    else PMF.pure (.inr (.inr (.inl none)), st)
  | .inr (.inr (.inr (.inr ()))) => fun st =>
    PMF.pure (.inr (.inr (.inr (clampCRS (elemLenBound F desc) crs))), st)

/-- Closing `fixedCRSMachine.handle` equals `fixedCRSStepWithPMF` driven by `F.sampleExp`. -/
theorem closeEval_fixedCRSMachine_eq_stepWithPMF (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2)) (q : CRSExecQ)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    Machine.closeEval (((fixedCRSMachine F desc crs κ C).handle q).run st) =
      fixedCRSStepWithPMF F desc crs C
        ((F.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc))) q st := by
  rcases st with ⟨stC, stR⟩
  rcases q with ⟨i, x⟩ | ⟨_ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · dsimp only [fixedCRSMachine, fixedCRSMachineWith, fixedCRSStepWithPMF, StateT.run]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, Machine.closeEval_pure]
    · by_cases h0 : i = 0
      · subst h0
        cases x <;> cases stC
        · simp only [hi, ↓reduceIte]
          erw [Machine.closeEval_bind, Machine.closeEval_sample]
          simp only [Machine.closeEval_pure, Function.comp_def, ZMod.val_natCast,
            ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]
        all_goals simp only [hi, ↓reduceIte, Machine.closeEval_pure]
      · cases x <;> cases stR <;> simp only [hi, h0, ↓reduceIte, Machine.closeEval_pure]
  · exact Machine.closeEval_pure _
  · dsimp only [fixedCRSMachine, fixedCRSMachineWith, fixedCRSStepWithPMF, StateT.run]
    cases nq with
    | readCommit | readOpen => cases stC <;> exact Machine.closeEval_pure _
    | deliverCommit c =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte, Machine.closeEval_pure]
      · cases stR <;> simp only [h1, ↓reduceIte]
        · by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [h0, ↓reduceIte, Machine.closeEval_pure]
          · cases stC <;> simp only [h0, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] <;>
              (try split_ifs) <;> exact Machine.closeEval_pure _
        · exact Machine.closeEval_pure _
        · exact Machine.closeEval_pure _
    | deliverOpen o =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte, Machine.closeEval_pure]
      · cases stR <;> simp only [h1, ↓reduceIte]
        · exact Machine.closeEval_pure _
        · by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [h0, ↓reduceIte, decide_true, Bool.true_or, Bool.true_and]
            split_ifs <;> exact Machine.closeEval_pure _
          · cases stC <;> simp only [h0, ↓reduceIte, decide_false, Bool.false_or, Bool.false_and,
                Bool.false_eq_true] <;> (try split_ifs) <;> exact Machine.closeEval_pure _
        · exact Machine.closeEval_pure _
  · dsimp only [fixedCRSMachine, fixedCRSMachineWith, fixedCRSStepWithPMF, StateT.run]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, Machine.closeEval_pure]
  · exact Machine.closeEval_pure _

/-- Pre-sampling lemma for Hop 3: running `fixedCRSStepWithPMF` with exponent distribution `dR`
equals drawing `r ~ dR` upfront and running with `PMF.pure r`. -/
theorem runWith_fixedCRSStepWithPMF_eq_bind (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (prog : ProbOracleComp CRSExecSpec Bool) :
    (ProbOracleComp.runWith (fixedCRSStepWithPMF F desc crs C dR) prog
        ((.idle, .waiting) : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)).map
        Prod.fst =
      dR.bind fun r =>
        (ProbOracleComp.runWith (fixedCRSStepWithPMF F desc crs C (PMF.pure r)) prog
          ((.idle, .waiting) : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)).map
          Prod.fst := by
  let read : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState →
      Option (ZMod (F.order desc)) := fun st => match st.1 with
    | .idle => none | .committed _ o | .opened _ o => some (o.rand : ZMod (F.order desc))
  refine runWith_presample (fixedCRSStepWithPMF F desc crs C) dR read (.idle, .waiting) rfl ?_ prog
  intro q ⟨stC, stR⟩
  have hP := fun {α : Type} {a : α}
      {s' : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState} {g : _ → _}
      (hr : read s' = read (stC, stR)) (hg : ∀ r, g ((stC, stR), r) = PMF.pure (a, (s', r))) =>
    presample_pure_step (dR := dR) (read := read) hr hg
  rcases q with ⟨i, x⟩ | ⟨_ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · dsimp only [fixedCRSStepWithPMF]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]; exact hP rfl fun _ => by simp only [PMF.pure_map]
    · by_cases h0 : i = 0
      · subst h0
        cases x with
        | commit b =>
          cases stC with
          | idle =>
            simp only [hi, ↓reduceIte]
            refine presample_draw_step (read := read) (s := (.idle, stR)) rfl ?_ ?_
            · intro r; simp only [read, ZMod.natCast_zmod_val]
            · intro _; simp only [PMF.pure_map]
          | committed _ _ | opened _ _ =>
            simp only [hi, ↓reduceIte]; exact hP rfl fun _ => by simp only [PMF.pure_map]
        | openCom =>
          cases stC <;> (
            simp only [hi, ↓reduceIte]; exact hP rfl fun _ => by simp only [PMF.pure_map])
        | query => simp only [hi, ↓reduceIte]; exact hP rfl fun _ => by simp only [PMF.pure_map]
      · cases x <;> cases stR <;> (
          simp only [hi, h0, ↓reduceIte]; exact hP rfl fun _ => by simp only [PMF.pure_map])
  · exact hP rfl fun _ => by simp only [fixedCRSStepWithPMF, PMF.pure_map]
  · dsimp only [fixedCRSStepWithPMF]
    cases nq with
    | readCommit | readOpen => exact hP rfl fun _ => by simp only [PMF.pure_map]
    | deliverCommit c =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact hP rfl fun _ => by simp only [PMF.pure_map]
      · cases stR with
        | committed _ | opened _ =>
          simp only [h1, ↓reduceIte]; exact hP rfl fun _ => by simp only [PMF.pure_map]
        | waiting =>
          simp only [h1, ↓reduceIte]
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [h0, ↓reduceIte]; exact hP rfl fun _ => by simp only [PMF.pure_map]
          · cases stC with
            | idle =>
              simp only [h0, Bool.false_eq_true, ↓reduceIte]
              exact hP rfl fun _ => by simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
            | committed c₀ _ | opened c₀ _ =>
              by_cases hcc : c = c₀ <;> (
                simp only [h0, hcc, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact hP rfl fun _ => by
                  simp only [hcc, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                    PMF.pure_map])
    | deliverOpen o =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact hP rfl fun _ => by simp only [PMF.pure_map]
      · cases stR with
        | waiting | opened _ =>
          simp only [h1, ↓reduceIte]; exact hP rfl fun _ => by simp only [PMF.pure_map]
        | committed c =>
          simp only [h1, ↓reduceIte]
          cases hv : dualModeVerify F desc (clampCRS (elemLenBound F desc) crs) c o
          · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact hP rfl fun _ => by
              simp only [hv, Bool.and_false, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
          · by_cases h0 : (0 : Fin 2) ∈ C
            · simp only [h0, Bool.true_and, ↓reduceIte]
              exact hP rfl fun _ => by simp only [hv, ↓reduceIte, PMF.pure_map]
            · cases stC with
              | idle | committed _ _ =>
                simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                exact hP rfl fun _ => by
                  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
              | opened _ o₀ =>
                by_cases hoo : o = o₀
                · subst hoo; simp only [h0, decide_true, Bool.true_and, ↓reduceIte]
                  exact hP rfl fun _ => by
                    simp only [hv, decide_true, Bool.true_and, ↓reduceIte, PMF.pure_map]
                · simp only [h0, hoo, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  exact hP rfl fun _ => by
                    simp only [hoo, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                      PMF.pure_map]
  · dsimp only [fixedCRSStepWithPMF]
    by_cases hi : i ∈ C <;> (
      simp only [hi, ↓reduceIte]; exact hP rfl fun _ => by simp only [PMF.pure_map])
  · exact hP rfl fun _ => by simp only [fixedCRSStepWithPMF, PMF.pure_map]

/-! ### Parameterized honest-committer ideal handler and pre-sampling (Hop 5) -/

/-- Initial simulator state in the honest-committer branch (`0 ∉ C`) for trapdoor exponents
`(x, s)`. -/
@[expose] def simInitHonest (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s : ZMod (F.order desc)) : CRSSimState :=
  let crs := crsOfExponents F desc x s (x * s)
  { x := x.val, s := s.val, wh := crs.h, wu := crs.u, wv := crs.v, wDelta := [] }

/-- Initial state distribution of the ideal execution when `0 ∉ C`. -/
theorem execIdeal_init_honest (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) :
    (execMachine fcom.toProtocol (crsCommitSim F d) κ C).init.eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          PMF.pure (simInitHonest F (d κ) (x : ZMod (F.order (d κ))) (s : ZMod (F.order (d κ))),
            (ValComState.idle : CommitmentState)) := by
  change ProbComp.eval (do
    let _ ← pure (ValComState.idle : CommitmentState)
    let sA ← (crsCommitSim F d κ C).init
    pure (sA, (ValComState.idle : CommitmentState))) = _
  simp only [crsCommitSim, crsCommitSimWith, h0, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind, simInitHonest, crsOfExponents,
    F.smul_encode, ZMod.val_natCast, ZMod.natCast_mod, Nat.cast_mul]

/-- Closed single-step PMF transition kernel of the ideal execution when `0 ∉ C`, parameterized by
the simulator's commitment randomness distribution `dR`. -/
@[expose] noncomputable def idealSimStepWithPMF (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc))) :
    (q : CRSExecQ) → StateT (CRSSimState × CommitmentState) PMF (CRSExecSpec q)
  | .inl (i, x) => fun (stRaw, fSt) =>
    if i ∈ C then PMF.pure (none, (stRaw, fSt))
    else (fcom.onInput i x fSt).eval.map fun p => (p.1, (stRaw, p.2))
  | .inr (.inl _) => fun (stRaw, fSt) =>
    let B := elemLenBound F desc; let qOrd := F.order desc
    let st := sanitizeSimState B qOrd stRaw
    PMF.pure (.inl none, (sanitizeSimState B qOrd st, fSt))
  | .inr (.inr (.inr (.inl (i, ())))) => fun (stRaw, fSt) =>
    let B := elemLenBound F desc; let qOrd := F.order desc
    let st := sanitizeSimState B qOrd stRaw
    let crs : CRSTriple := { h := st.wh, u := st.wu, v := st.wv }
    if i ∈ C then PMF.pure (.inr (.inr (.inl (some crs))), (sanitizeSimState B qOrd st, fSt))
    else PMF.pure (.inr (.inr (.inl none)), (sanitizeSimState B qOrd st, fSt))
  | .inr (.inr (.inr (.inr ()))) => fun (stRaw, fSt) =>
    let B := elemLenBound F desc; let qOrd := F.order desc
    let st := sanitizeSimState B qOrd stRaw
    let crs : CRSTriple := { h := st.wh, u := st.wu, v := st.wv }
    PMF.pure (.inr (.inr (.inr crs)), (sanitizeSimState B qOrd st, fSt))
  | .inr (.inr (.inl nq)) => fun (stRaw, fSt) =>
    let B := elemLenBound F desc; let qOrd := F.order desc
    let st := sanitizeSimState B qOrd stRaw
    match nq with
    | .readCommit =>
      match st.simCommit with
      | some sc =>
        PMF.pure (.inr (.inl (.commitMsg (some sc.msg))), (sanitizeSimState B qOrd st, fSt))
      | none =>
        match fSt with
        | .idle => PMF.pure (.inr (.inl (.commitMsg none)), (sanitizeSimState B qOrd st, fSt))
        | .active _ _ =>
          dR.map fun r₀ =>
            let msg := simCommitPair F desc st.x r₀
            (.inr (.inl (.commitMsg (some msg))),
              (sanitizeSimState B qOrd { st with simCommit := some { msg := msg, rand := r₀.val } },
                fSt))
    | .readOpen =>
      match fSt with
      | .active b ph =>
        if ph.opened then
          match st.simCommit with
          | some sc =>
            let rOpen := if b then (sc.rand + qOrd - st.s) % qOrd else sc.rand
            PMF.pure (.inr (.inl (.openMsg (some { bit := b, rand := rOpen }))),
              (sanitizeSimState B qOrd st, fSt))
          | none =>
            dR.map fun r₀ =>
              let msg := simCommitPair F desc st.x r₀
              let rOpen := if b then (r₀.val + qOrd - st.s) % qOrd else r₀.val
              (.inr (.inl (.openMsg (some { bit := b, rand := rOpen }))),
                (sanitizeSimState B qOrd
                  { st with simCommit := some { msg := msg, rand := r₀.val } }, fSt))
        else PMF.pure (.inr (.inl (.openMsg none)), (sanitizeSimState B qOrd st, fSt))
      | .idle => PMF.pure (.inr (.inl (.openMsg none)), (sanitizeSimState B qOrd st, fSt))
    | .deliverCommit c =>
      if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
      else match st.recState with
        | .waiting =>
          match st.simCommit with
          | some sc =>
            if c = sc.msg then
              PMF.pure (.inr (.inl .ack),
                (sanitizeSimState B qOrd { st with recState := .committed none },
                  fSt.applyDeliverCommit))
            else PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
          | none =>
            match fSt with
            | .active b ph =>
              dR.map fun r₀ =>
                let msg := simCommitPair F desc st.x r₀
                let st₁ := { st with simCommit := some { msg := msg, rand := r₀.val } }
                if c = msg then
                  (.inr (.inl .ack),
                    (sanitizeSimState B qOrd { st₁ with recState := .committed none },
                      .active b { ph with recDelivered := true }))
                else (.inr (.inl .ack), (sanitizeSimState B qOrd st₁, .active b ph))
            | .idle => PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
        | _ => PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
    | .deliverOpen o =>
      if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
      else match st.recState with
        | .committed _ =>
          match st.simCommit with
          | some sc =>
            match fSt with
            | .active b' ph =>
              if ph.opened then
                let rOpen := if b' then (sc.rand + qOrd - st.s) % qOrd else sc.rand
                if o = { bit := b', rand := rOpen } then
                  let fSt' := if ph.recDelivered then .active b' { ph with openDelivered := true }
                    else .active b' ph
                  PMF.pure (.inr (.inl .ack),
                    (sanitizeSimState B qOrd { st with recState := .opened }, fSt'))
                else PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
              else PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
            | .idle => PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
          | none => PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))
        | _ => PMF.pure (.inr (.inl .ack), (sanitizeSimState B qOrd st, fSt))

private theorem evalFcomSimProg_sample {α : Type} (C : Finset (Fin 2)) (sp : ProbComp α)
    (fSt : CommitmentState) :
    evalFcomSimProg C (ProbOracleComp.sample sp) fSt = sp.eval.map (·, fSt) := by
  dsimp only [evalFcomSimProg]
  erw [Machine.liftRightProgram_sample, Machine.runFrom_sample, Machine.closeEval_map,
    Machine.closeEval_sample]
  rfl

private theorem closeEval_execIdeal_deliverCommit (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (c : CRSCommitMsg) (stRaw : CRSSimState) (fSt : CommitmentState) :
    (evalFcomSimProg C
        (((crsCommitSim F d κ C).handle (.inr (.inl (.deliverCommit c)))).run stRaw) fSt).map
        (fun ((reply, simState), idealState) => (reply, (simState, idealState))) =
      idealSimStepWithPMF F (d κ) C
        ((F.sampleExp κ (d κ)).eval.map (Nat.cast : ℕ → ZMod (F.order (d κ))))
        (.inr (.inr (.inl (.deliverCommit c)))) (stRaw, fSt) := by
  let st := sanitizeSimState (elemLenBound F (d κ)) (F.order (d κ)) stRaw
  dsimp only [crsCommitSim, crsCommitSimWith, StateT.run, idealSimStepWithPMF]
  simp only [h1, h0, ↓reduceIte]
  cases st.recState with
  | committed _ | opened => simp only [evalFcomSimProg_pure, PMF.pure_map]
  | waiting =>
    cases st.simCommit with
    | some sc =>
      by_cases hcc : c = sc.msg <;> simp only [hcc, ↓reduceIte, evalFcomSimProg_bind,
        evalFcomSimProg_query_inr, ValComState.stepBackdoor, PMF.pure_bind,
        evalFcomSimProg_pure, PMF.pure_map]
    | none =>
      rw [evalFcomSimProg_bind, evalFcomSimProg_query_inr]
      cases fSt with
      | idle => simp only [ValComState.stepBackdoor, ValComState.backdoorView, PMF.pure_bind,
          evalFcomSimProg_pure, PMF.pure_map]
      | active _ ph =>
        cases hop : ph.opened <;> (
          simp only [ValComState.stepBackdoor, ValComState.backdoorView, hop, Bool.false_eq_true,
            ↓reduceIte, PMF.pure_bind, evalFcomSimProg_bind, evalFcomSimProg_sample,
            Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind]
          refine congrArg _ (funext fun r₀ => ?_)
          simp only [simCommitPair, ZMod.val_natCast]
          split_ifs
          · simp only [evalFcomSimProg_bind, evalFcomSimProg_query_inr, ValComState.stepBackdoor,
              ValComState.applyDeliverCommit, PMF.pure_bind, evalFcomSimProg_pure, hop]
          · simp only [evalFcomSimProg_pure, PMF.pure_bind])

private theorem closeEval_execIdeal_deliverOpen (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (o : CRSOpenMsg) (stRaw : CRSSimState) (fSt : CommitmentState) :
    (evalFcomSimProg C
        (((crsCommitSim F d κ C).handle (.inr (.inl (.deliverOpen o)))).run stRaw) fSt).map
        (fun ((reply, simState), idealState) => (reply, (simState, idealState))) =
      idealSimStepWithPMF F (d κ) C
        ((F.sampleExp κ (d κ)).eval.map (Nat.cast : ℕ → ZMod (F.order (d κ))))
        (.inr (.inr (.inl (.deliverOpen o)))) (stRaw, fSt) := by
  let st := sanitizeSimState (elemLenBound F (d κ)) (F.order (d κ)) stRaw
  dsimp only [crsCommitSim, crsCommitSimWith, StateT.run, idealSimStepWithPMF]
  simp only [h1, h0, ↓reduceIte]
  cases st.recState with
  | waiting | opened => simp only [evalFcomSimProg_pure, PMF.pure_map]
  | committed _ =>
    cases st.simCommit with
    | none => simp only [evalFcomSimProg_pure, PMF.pure_map]
    | some sc =>
      rw [evalFcomSimProg_bind, evalFcomSimProg_query_inr]
      cases fSt with
      | idle => simp only [ValComState.stepBackdoor, ValComState.backdoorView, PMF.pure_bind,
          evalFcomSimProg_pure, PMF.pure_map]
      | active b' ph =>
        cases hop : ph.opened <;>
          simp only [ValComState.stepBackdoor, ValComState.backdoorView, hop, Bool.false_eq_true,
            ↓reduceIte, PMF.pure_bind, evalFcomSimProg_pure, PMF.pure_map]
        by_cases hoo : o = ⟨b',
            if b' then (sc.rand + F.order (d κ) -
              (sanitizeSimState (elemLenBound F (d κ)) (F.order (d κ)) stRaw).s) % F.order (d κ)
            else sc.rand⟩
        · simp only [hoo, ↓reduceIte, evalFcomSimProg_bind, evalFcomSimProg_query_inr,
            ValComState.stepBackdoor, ValComState.applyDeliverOpen, hop, Bool.true_and]
          cases ph.recDelivered <;> simp only [Bool.false_eq_true, ↓reduceIte,
            PMF.pure_bind, evalFcomSimProg_pure, PMF.pure_map]
        · simp only [hoo, ↓reduceIte, evalFcomSimProg_pure, PMF.pure_map]

/-- Closing the ideal execution handler when `0 ∉ C` equals `idealSimStepWithPMF` driven by
`F.sampleExp`. -/
theorem closeEval_execIdeal_eq_idealSimStepWithPMF (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (q : CRSExecQ)
    (stPair : CRSSimState × CommitmentState) :
    Machine.closeEval
        (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run stPair) =
      idealSimStepWithPMF F (d κ) C
        ((F.sampleExp κ (d κ)).eval.map (Nat.cast : ℕ → ZMod (F.order (d κ)))) q stPair := by
  rcases stPair with ⟨stRaw, fSt⟩
  let st := sanitizeSimState (elemLenBound F (d κ)) (F.order (d κ)) stRaw
  rcases q with ⟨i, x⟩ | qAdv
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem fcom.toProtocol (crsCommitSim F d) κ C hi x]
      simp only [idealSimStepWithPMF, hi, ↓reduceIte]; exact Machine.closeEval_pure _
    · erw [execMachine_handle_inl_of_notMem fcom.toProtocol (crsCommitSim F d) κ C hi x
        (stRaw, fSt), Machine.closeEval_map]
      simp only [idealSimStepWithPMF, hi, ↓reduceIte]
      exact congrArg (PMF.map _) (Machine.closeEval_sample ((fcom.onInput i x).run fSt))
  · erw [Machine.closeEval_comp_handle (liftAdversary (crsCommitSim F d κ C))
      (corruptRouter C (fcom.toProtocol κ C)) (.inr qAdv) stRaw fSt]
    change (evalFcomSimProg C (((crsCommitSim F d κ C).handle qAdv).run stRaw) fSt).map
      (fun ((reply, simState), idealState) => (reply, (simState, idealState))) = _
    rcases qAdv with _ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩
    · simp only [crsCommitSim, crsCommitSimWith, StateT.run, idealSimStepWithPMF,
        evalFcomSimProg_pure, PMF.pure_map]
    · cases nq with
      | readCommit =>
        dsimp only [crsCommitSim, crsCommitSimWith, StateT.run, idealSimStepWithPMF]
        simp only [h0, ↓reduceIte]
        cases st.simCommit with
        | some _ => simp only [evalFcomSimProg_pure, PMF.pure_map]
        | none =>
          rw [evalFcomSimProg_bind, evalFcomSimProg_query_inr]
          cases fSt with
          | idle => simp only [ValComState.stepBackdoor, ValComState.backdoorView, PMF.pure_bind,
              evalFcomSimProg_pure, PMF.pure_map]
          | active _ ph =>
            cases hop : ph.opened <;> (
              simp only [ValComState.stepBackdoor, ValComState.backdoorView, hop,
                Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, evalFcomSimProg_bind,
                evalFcomSimProg_sample, evalFcomSimProg_pure, Function.comp_def,
                ← PMF.bind_pure_comp, PMF.bind_bind]
              refine congrArg _ (funext fun r₀ => ?_)
              dsimp only [simCommitPair, st]
              rw [smul_nat_eq_val F (d κ) r₀, smul_mul_mod_eq_val F (d κ) r₀]
              simp only [ZMod.val_natCast])
      | readOpen =>
        dsimp only [crsCommitSim, crsCommitSimWith, StateT.run, idealSimStepWithPMF]
        simp only [h0, ↓reduceIte, evalFcomSimProg_bind, evalFcomSimProg_query_inr]
        cases fSt with
        | idle => simp only [ValComState.stepBackdoor, ValComState.backdoorView, PMF.pure_bind,
            evalFcomSimProg_pure, PMF.pure_map]
        | active _ ph =>
          cases hop : ph.opened <;>
            simp only [ValComState.stepBackdoor, ValComState.backdoorView, hop, Bool.false_eq_true,
              ↓reduceIte, PMF.pure_bind, evalFcomSimProg_pure, PMF.pure_map]
          cases st.simCommit with
          | some _ => simp only [evalFcomSimProg_pure, PMF.pure_map]
          | none =>
            simp only [evalFcomSimProg_bind, evalFcomSimProg_sample, evalFcomSimProg_pure,
              Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]
            exact congrArg _ (funext fun _ => by simp only [simCommitPair, ZMod.val_natCast])
      | deliverCommit c =>
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp only [crsCommitSim, crsCommitSimWith, StateT.run, idealSimStepWithPMF, h1,
            ↓reduceIte, evalFcomSimProg_pure, PMF.pure_map]
        · exact closeEval_execIdeal_deliverCommit F d κ h0 h1 c stRaw fSt
      | deliverOpen o =>
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp only [crsCommitSim, crsCommitSimWith, StateT.run, idealSimStepWithPMF, h1,
            ↓reduceIte, evalFcomSimProg_pure, PMF.pure_map]
        · exact closeEval_execIdeal_deliverOpen F d κ h0 h1 o stRaw fSt
    · dsimp only [crsCommitSim, crsCommitSimWith, StateT.run, idealSimStepWithPMF]
      by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, evalFcomSimProg_pure, PMF.pure_map]
    · simp only [crsCommitSim, crsCommitSimWith, StateT.run, idealSimStepWithPMF,
        evalFcomSimProg_pure, PMF.pure_map]

private noncomputable def idealSimRead (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (p : CRSSimState × CommitmentState) : Option (ZMod (F.order desc)) :=
  (sanitizeSimState (elemLenBound F desc) (F.order desc) p.1).simCommit.map
    fun sc => (sc.rand : ZMod (F.order desc))

private theorem idealSimRead_sanitize_of_eq {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {s stRaw : CRSSimState} {fSt f' : CommitmentState}
    (hs : s.simCommit = (sanitizeSimState (elemLenBound F desc) (F.order desc) stRaw).simCommit) :
    idealSimRead F desc (sanitizeSimState (elemLenBound F desc) (F.order desc) s, f') =
      idealSimRead F desc (stRaw, fSt) := by
  simp only [idealSimRead, sanitizeSimState_simCommit_of_eq hs]

private theorem idealSimRead_draw (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (stRaw : CRSSimState) (r₀ : ZMod (F.order desc)) (msg : CRSCommitMsg) (rS : CRSSimRec)
    (f' : CommitmentState) :
    idealSimRead F desc
      (sanitizeSimState (elemLenBound F desc) (F.order desc)
        { sanitizeSimState (elemLenBound F desc) (F.order desc) stRaw with
            simCommit := some { msg := msg, rand := r₀.val }, recState := rS }, f') = some r₀ := by
  simp only [idealSimRead, sanitizeSimState, Option.map_some, Nat.mod_eq_of_lt r₀.val_lt,
    ZMod.natCast_zmod_val]

private theorem presample_idealSim_deliverOpen (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) (dR : PMF (ZMod (F.order desc)))
    (o : CRSOpenMsg) (stRaw : CRSSimState) (fSt : CommitmentState) :
    (idealSimStepWithPMF F desc C dR (.inr (.inr (.inl (.deliverOpen o)))) (stRaw, fSt)).bind
      (fun p => (presampleRelate dR (idealSimRead F desc) p.2).map (p.1, ·)) =
    (presampleRelate dR (idealSimRead F desc) (stRaw, fSt)).bind fun p =>
      (idealSimStepWithPMF F desc C (PMF.pure p.2) (.inr (.inr (.inl (.deliverOpen o)))) p.1).map
        fun (x : CRSExecSpec (.inr (.inr (.inl (.deliverOpen o)))) ×
          (CRSSimState × CommitmentState)) => (x.1, (x.2, p.2)) := by
  have hSelf := fun {f' : CommitmentState} =>
    idealSimRead_sanitize_of_eq (F := F) (desc := desc) (stRaw := stRaw) (fSt := fSt) (f' := f') rfl
  dsimp only [idealSimStepWithPMF]; simp only [h1, ↓reduceIte]
  cases hrec : (sanitizeSimState (elemLenBound F desc) (F.order desc) stRaw).recState with
  | waiting | opened =>
    exact presample_pure_step hSelf fun _ => by simp only [hrec, PMF.pure_map]
  | committed _ =>
    cases hsc : (sanitizeSimState (elemLenBound F desc) (F.order desc) stRaw).simCommit with
    | none => exact presample_pure_step hSelf fun _ => by simp only [hrec, hsc, PMF.pure_map]
    | some sc =>
      cases fSt with
      | idle => exact presample_pure_step hSelf fun _ => by simp only [hrec, hsc, PMF.pure_map]
      | active b' ph =>
        cases hop : ph.opened with
        | false =>
          simp only [hop, Bool.false_eq_true, ↓reduceIte]
          exact presample_pure_step hSelf fun _ => by
            simp only [hrec, hsc, hop, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
        | true =>
          simp only [hop, ↓reduceIte]
          by_cases hoo : o = ⟨b',
              if b' then (sc.rand + F.order desc -
                (sanitizeSimState (elemLenBound F desc) (F.order desc) stRaw).s) % F.order desc
              else sc.rand⟩ <;> (
            simp only [hoo, ↓reduceIte]
            exact presample_pure_step (read := idealSimRead F desc)
              (idealSimRead_sanitize_of_eq (by first | rfl | exact hsc.symm))
              fun _ => by simp only [hrec, hsc, hop, hoo, ↓reduceIte, PMF.pure_map])

/-- Pre-sampling lemma for Hop 5: running `idealSimStepWithPMF` with randomness distribution `dR`
equals drawing `r₀ ~ dR` upfront and running with `PMF.pure r₀`. -/
theorem runWith_idealSimStepWithPMF_eq_bind (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc))) (st₀ : CRSSimState)
    (fSt₀ : CommitmentState)
    (h₀ : (sanitizeSimState (elemLenBound F desc) (F.order desc) st₀).simCommit = none)
    (prog : ProbOracleComp CRSExecSpec Bool) :
    (ProbOracleComp.runWith (idealSimStepWithPMF F desc C dR) prog (st₀, fSt₀)).map Prod.fst =
      dR.bind fun r₀ =>
        (ProbOracleComp.runWith (idealSimStepWithPMF F desc C (PMF.pure r₀)) prog
          (st₀, fSt₀)).map Prod.fst := by
  have hread0 : idealSimRead F desc (st₀, fSt₀) = none := by
    simp only [idealSimRead, h₀, Option.map_none]
  refine runWith_presample (idealSimStepWithPMF F desc C) dR (idealSimRead F desc)
    (st₀, fSt₀) hread0 ?_ prog
  intro q ⟨stRaw, fSt⟩
  have hSelf := fun {f' : CommitmentState} =>
    idealSimRead_sanitize_of_eq (F := F) (desc := desc) (stRaw := stRaw) (fSt := fSt) (f' := f') rfl
  rcases q with ⟨i, x⟩ | ⟨_ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · dsimp only [idealSimStepWithPMF]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact presample_pure_step (read := idealSimRead F desc) rfl fun _ => by
        simp only [PMF.pure_map]
    · simp only [hi, ↓reduceIte]
      cases hsc : (sanitizeSimState (elemLenBound F desc) (F.order desc) stRaw).simCommit with
      | none =>
        simp only [presampleRelate, idealSimRead, hsc, Option.map_none, Function.comp_def,
          ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]; exact PMF.bind_comm _ _ _
      | some _ =>
        simp only [presampleRelate, idealSimRead, hsc, Option.map_some, PMF.pure_bind,
          Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind]
  · exact presample_pure_step hSelf fun _ => by simp only [idealSimStepWithPMF, PMF.pure_map]
  · cases nq with
    | readCommit =>
      dsimp only [idealSimStepWithPMF]
      cases hsc : (sanitizeSimState (elemLenBound F desc) (F.order desc) stRaw).simCommit with
      | some _ => exact presample_pure_step hSelf fun _ => by simp only [hsc, PMF.pure_map]
      | none =>
        cases fSt with
        | idle => exact presample_pure_step hSelf fun _ => by simp only [hsc, PMF.pure_map]
        | active _ _ =>
          exact presample_draw_step (by simp only [idealSimRead, hsc, Option.map_none])
            (fun r₀ => idealSimRead_draw F desc stRaw r₀ _ _ _)
            fun _ => by simp only [hsc, PMF.pure_map]
    | readOpen =>
      dsimp only [idealSimStepWithPMF]
      cases fSt with
      | idle => exact presample_pure_step hSelf fun _ => by simp only [PMF.pure_map]
      | active _ ph =>
        cases hop : ph.opened with
        | false =>
          simp only [hop, Bool.false_eq_true, ↓reduceIte]
          exact presample_pure_step hSelf fun _ => by
            simp only [hop, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
        | true =>
          simp only [hop, ↓reduceIte]
          cases hsc : (sanitizeSimState (elemLenBound F desc) (F.order desc) stRaw).simCommit with
          | some _ =>
            exact presample_pure_step hSelf fun _ => by
              simp only [hop, hsc, ↓reduceIte, PMF.pure_map]
          | none =>
            exact presample_draw_step (by simp only [idealSimRead, hsc, Option.map_none])
              (fun r₀ => idealSimRead_draw F desc stRaw r₀ _ _ _)
              fun _ => by simp only [hop, hsc, ↓reduceIte, PMF.pure_map]
    | deliverCommit c =>
      dsimp only [idealSimStepWithPMF]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]
        exact presample_pure_step hSelf fun _ => by simp only [PMF.pure_map]
      · simp only [h1, ↓reduceIte]
        cases hrec : (sanitizeSimState (elemLenBound F desc) (F.order desc) stRaw).recState with
        | committed _ | opened =>
          exact presample_pure_step hSelf fun _ => by simp only [hrec, PMF.pure_map]
        | waiting =>
          cases hsc : (sanitizeSimState (elemLenBound F desc) (F.order desc) stRaw).simCommit with
          | some sc =>
            by_cases hcc : c = sc.msg <;> (
              simp only [hcc, ↓reduceIte]
              exact presample_pure_step (read := idealSimRead F desc)
                (idealSimRead_sanitize_of_eq (by first | rfl | exact hsc.symm))
                fun _ => by simp only [hrec, hsc, hcc, ↓reduceIte, PMF.pure_map])
          | none =>
            cases fSt with
            | idle =>
              exact presample_pure_step hSelf fun _ => by simp only [hrec, hsc, PMF.pure_map]
            | active _ _ =>
              refine presample_draw_step (by simp only [idealSimRead, hsc, Option.map_none])
                (fun r₀ => by split_ifs <;> exact idealSimRead_draw F desc stRaw r₀ _ _ _)
                fun _ => by simp only [hrec, hsc, PMF.pure_map]
    | deliverOpen o =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · dsimp only [idealSimStepWithPMF]; simp only [h1, ↓reduceIte]
        exact presample_pure_step hSelf fun _ => by simp only [PMF.pure_map]
      · exact presample_idealSim_deliverOpen F desc h1 dR o stRaw fSt
  · dsimp only [idealSimStepWithPMF]
    by_cases hi : i ∈ C <;> (
      simp only [hi, ↓reduceIte]
      exact presample_pure_step hSelf fun _ => by simp only [PMF.pure_map])
  · exact presample_pure_step hSelf fun _ => by simp only [idealSimStepWithPMF, PMF.pure_map]

end Cslib.Crypto.Protocols.UC.CRSCommitmentInternal
