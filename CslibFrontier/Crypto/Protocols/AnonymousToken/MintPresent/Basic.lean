/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# Shared Commit–Mint–Present Primitives and Secret-Opening ZK for Anonymous Tokens

Standard-model (`ProbComp` / `ProbOracleComp`) abstractions shared by Commit-and-Prove Anonymous
Credit Tokens (`ACT`) and Issuer-Hiding Anonymous Tokens (`IHAT`), reusing
`Cslib.Crypto.Commitment.Scheme` and `Cslib.Crypto.Signature.Scheme`. All definitions specify
finite-query games and abstractions without running-time claims.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.BlindCom`,
  `Cslib.Crypto.AnonymousToken.MintPresent.BlindCom.toCommitmentScheme`: keyless
  deterministic-evaluation blind commitment and adapter to `Commitment.Scheme`.
* `Cslib.Crypto.AnonymousToken.MintPresent.PresentationSystem`,
  `Cslib.Crypto.AnonymousToken.MintPresent.PresentationSystem.Complete`,
  `Cslib.Crypto.AnonymousToken.MintPresent.PresentationSystem.sum`: proof-system interface
  (with extractors supplied explicitly to downstream soundness theorems) and completeness.
* `Cslib.Crypto.AnonymousToken.MintPresent.TagMint`: tag-and-mint layer pairing a blind commitment,
  target binding, signature scheme, and issuance `PresentationSystem` (`IssueProof := Unit` in
  proof-free mode; verifier is `PK`-free).
* `Cslib.Crypto.AnonymousToken.MintPresent.SecretOpeningZKQuery`,
  `Cslib.Crypto.AnonymousToken.MintPresent.secretOpeningZKReply`,
  `Cslib.Crypto.AnonymousToken.MintPresent.secretOpeningZKOracle`,
  `Cslib.Crypto.AnonymousToken.MintPresent.secretOpeningZKExperiment`,
  `Cslib.Crypto.AnonymousToken.MintPresent.secretOpeningZKAdvantage`: multi-instance secret-opening
  zero-knowledge game with reusable opaque opening handles.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.BlindCom.toCommitmentScheme_correct`: every honest
  commitment-opening pair produced by `BlindCom.toCommitmentScheme` verifies.
* `Cslib.Crypto.AnonymousToken.MintPresent.PresentationSystem.sum_complete`: completeness of the
  disjoint sum of two complete presentation systems.
* `Cslib.Crypto.AnonymousToken.MintPresent.secretOpeningZKAdvantage_eq_zero_of_eval_eq`: equal
  prover and simulator distributions on valid `(stmt, wit)` yield zero secret-opening ZK advantage.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Commit–Mint–Present abstractions -/

section Abstractions
variable {PK SK Msg Com Opening PubAttr Target Sig IssueStmt IssueWit IssueProof : Type}
variable {Stmt Wit Proof : Type}

/-- Keyless deterministic-evaluation blind commitment with a fresh opening sampler.

This is the keyless specialization of
`Cslib.Crypto.AnonymousToken.Unlinkability.OpeningCommitment`, omitting `CommitKey` and `keyGen` so
keyless `ACT.Scheme.issueReq` and `IHAT.Scheme.issueReq` constructions do not thread dummy `Unit`
keys. -/
structure BlindCom (Msg Com Opening : Type) where
  /-- Sampler for fresh opening randomness `r`. -/
  openSample : ProbComp Opening
  /-- Deterministic commitment evaluation `Com(m, r)`. -/
  eval : Msg → Opening → Com

/-- View a `BlindCom` as a keyless `Cslib.Crypto.Commitment.Scheme`. -/
@[expose] def BlindCom.toCommitmentScheme [DecidableEq Com] (C : BlindCom Msg Com Opening) :
    Commitment.Scheme Unit Msg Com Opening where
  keyGen := pure ()
  commit _ m := (fun r => (C.eval m r, r)) <$> C.openSample
  verify _ m c r := decide (C.eval m r = c)

/-- Every honest commitment-opening pair produced by `C.toCommitmentScheme` verifies. -/
theorem BlindCom.toCommitmentScheme_correct [DecidableEq Com] (C : BlindCom Msg Com Opening) :
    C.toCommitmentScheme.Correct := by
  intro _ _ m c r hmem
  dsimp only [BlindCom.toCommitmentScheme] at hmem ⊢
  supp_cases hmem
  simp only [decide_true]

/-- Proof-system interface with explicit relation, honest prover, deterministic verifier, and
witness-free simulator. Extractors are passed explicitly to downstream soundness theorems rather
than baked into this structure. -/
structure PresentationSystem (Stmt Wit Proof : Type) where
  /-- Target NP relation checked by the proof system. -/
  rel : Stmt → Wit → Prop
  /-- Honest prover algorithm. -/
  prove : Stmt → Wit → ProbComp Proof
  /-- Deterministic proof verifier. -/
  verify : Stmt → Proof → Bool
  /-- Witness-free zero-knowledge simulator. -/
  simProve : Stmt → ProbComp Proof

/-- Perfect completeness of a `PresentationSystem`. -/
@[expose] def PresentationSystem.Complete (P : PresentationSystem Stmt Wit Proof) : Prop :=
  ∀ stmt wit, P.rel stmt wit →
    ∀ pf ∈ (P.prove stmt wit).eval.support, P.verify stmt pf = true

/-- Tag-and-mint layer pairing a blind commitment, target binding, signature scheme, and issuance
`PresentationSystem`. For proof-free tagged minting, instantiate `IssueProof := Unit` with
`issueProof.verify := fun _ _ => true`; note `issueProof.verify` takes no `PK`. -/
structure TagMint
    (PK SK Msg Com Opening PubAttr Target Sig IssueStmt IssueWit IssueProof : Type) where
  /-- Underlying blind commitment `Com(msg, r)`. -/
  com : BlindCom Msg Com Opening
  /-- Deterministic target binding `Tag(c, pubAttr)`. -/
  tag : Com → PubAttr → Target
  /-- Issuer/Anchor signature scheme on `Target`. -/
  sig : Signature.Scheme PK SK Target Sig
  /-- Issuance proof system (`IssueProof := Unit` in proof-free mode; `PK`-free verifier). -/
  issueProof : PresentationSystem IssueStmt IssueWit IssueProof

end Abstractions

/-- Disjoint sum of two `PresentationSystem`s so issuance and presentation proofs sharing the same
hidden commitment opening handle `cid` are governed by a single `secretOpeningZKExperiment`. -/
@[expose] def PresentationSystem.sum {S₁ W₁ P₁ S₂ W₂ P₂ : Type}
    (A : PresentationSystem S₁ W₁ P₁) (B : PresentationSystem S₂ W₂ P₂) :
    PresentationSystem (S₁ ⊕ S₂) (W₁ ⊕ W₂) (P₁ ⊕ P₂) where
  rel
    | .inl s, .inl w => A.rel s w
    | .inr s, .inr w => B.rel s w
    | _, _ => False
  prove
    | .inl s, .inl w => Sum.inl <$> A.prove s w
    | .inr s, .inr w => Sum.inr <$> B.prove s w
    | .inl s, .inr _ => Sum.inl <$> A.simProve s
    | .inr s, .inl _ => Sum.inr <$> B.simProve s
  verify
    | .inl s, .inl p => A.verify s p
    | .inr s, .inr p => B.verify s p
    | _, _ => false
  simProve
    | .inl s => Sum.inl <$> A.simProve s
    | .inr s => Sum.inr <$> B.simProve s

/-- The disjoint sum of two complete `PresentationSystem`s is complete. -/
theorem PresentationSystem.sum_complete {S₁ W₁ P₁ S₂ W₂ P₂ : Type}
    {A : PresentationSystem S₁ W₁ P₁} {B : PresentationSystem S₂ W₂ P₂}
    (hA : A.Complete) (hB : B.Complete) : (A.sum B).Complete := by
  intro stmt wit hrel pf hpf
  cases stmt <;> cases wit
  · simp only [PresentationSystem.sum, ProbComp.eval_map, PMF.mem_support_map_iff] at hrel hpf
    obtain ⟨p, hp, rfl⟩ := hpf
    exact hA _ _ hrel p hp
  · exact hrel.elim
  · exact hrel.elim
  · simp only [PresentationSystem.sum, ProbComp.eval_map, PMF.mem_support_map_iff] at hrel hpf
    obtain ⟨p, hp, rfl⟩ := hpf
    exact hB _ _ hrel p hp


/-! ### Multi-instance secret-opening zero-knowledge -/

section SecretOpeningZK
variable {Msg Com Opening Stmt Wit AuxWit Proof : Type}

/-- Multi-instance secret-opening ZK queries with reusable opaque opening handles. -/
inductive SecretOpeningZKQuery (Msg Stmt AuxWit : Type) where
  /-- Sample hidden `r ← openSample`, store `(msg, r)`, return `(cid, Com(msg, r))`. -/
  | commit (msg : Msg)
  /-- Request a proof for `stmt` assembling the witness from `handles` and `aux`. -/
  | prove (handles : List ℕ) (stmt : Stmt) (aux : AuxWit)

/-- Oracle reply type for `SecretOpeningZKQuery`. -/
abbrev secretOpeningZKReply (Msg Com Stmt AuxWit Proof : Type) :
    SecretOpeningZKQuery Msg Stmt AuxWit → Type
  | .commit _ => ℕ × Com
  | .prove _ _ _ => Option Proof

variable (C : BlindCom Msg Com Opening) (P : PresentationSystem Stmt Wit Proof)
  (mkWit : List (Msg × Opening) → AuxWit → Option Wit)

/-- Idealized real (`useSim = false`) vs. simulated (`useSim = true`) secret-opening ZK oracle
(uses `Classical.propDecidable` to gate on abstract `P.rel`; game specification, not executable). -/
@[expose] noncomputable def secretOpeningZKOracle (useSim : Bool) :
    (q : SecretOpeningZKQuery Msg Stmt AuxWit) →
      StateT (List (Msg × Opening)) ProbComp (secretOpeningZKReply Msg Com Stmt AuxWit Proof q)
  | .commit msg => fun st =>
    (fun r => ((st.length, C.eval msg r), st ++ [(msg, r)])) <$> C.openSample
  | .prove handles stmt aux => fun st =>
    match (handles.mapM fun cid => st[cid]?).bind (fun entries => mkWit entries aux) with
    | none => pure (none, st)
    | some wit =>
      open Classical in
      if P.rel stmt wit then
        (fun pf => (some pf, st)) <$> (if useSim then P.simProve stmt else P.prove stmt wit)
      else pure (none, st)

/-- Real (`useSim = false`) and simulated (`useSim = true`) secret-opening ZK experiments. -/
@[expose] noncomputable def secretOpeningZKExperiment
    (D : ProbOracleComp (secretOpeningZKReply Msg Com Stmt AuxWit Proof) Bool) (useSim : Bool) :
    Experiment :=
  Prod.fst <$> ((D.runState (secretOpeningZKOracle C P mkWit useSim)).run [])

/-- Secret-opening multi-instance ZK distinguishing advantage of `D`. -/
noncomputable abbrev secretOpeningZKAdvantage
    (D : ProbOracleComp (secretOpeningZKReply Msg Com Stmt AuxWit Proof) Bool) : ℝ≥0 :=
  Experiment.advantage (secretOpeningZKExperiment C P mkWit D false)
    (secretOpeningZKExperiment C P mkWit D true)

/-- Equal prover and simulator distributions on valid `(stmt, wit)` yield zero advantage. -/
theorem secretOpeningZKAdvantage_eq_zero_of_eval_eq
    (hsim : ∀ stmt wit, P.rel stmt wit → (P.prove stmt wit).eval = (P.simProve stmt).eval)
    (D : ProbOracleComp (secretOpeningZKReply Msg Com Stmt AuxWit Proof) Bool) :
    secretOpeningZKAdvantage C P mkWit D = 0 := by
  have horacle : (fun q st => (secretOpeningZKOracle C P mkWit false q st).eval) =
      (fun q st => (secretOpeningZKOracle C P mkWit true q st).eval) := by
    funext q st
    cases q with
    | commit _ => rfl
    | prove handles stmt aux =>
      dsimp only [secretOpeningZKOracle]
      cases (handles.mapM fun cid => st[cid]?).bind (fun entries => mkWit entries aux) with
      | none => rfl
      | some wit =>
        by_cases hrel : P.rel stmt wit
        · simp only [Bool.false_eq_true, ↓reduceIte, hrel, ProbComp.eval_map, hsim stmt wit hrel]
        · simp only [hrel, ↓reduceIte]
  simp only [secretOpeningZKAdvantage, Experiment.advantage, secretOpeningZKExperiment,
    ProbComp.eval_map, ProbOracleComp.eval_runState, horacle, Game.advantage_self]

end SecretOpeningZK

/-! ### Non-vacuity and boundary witnesses -/

private def otpBlindCom : BlindCom (Fin 2) (Fin 2) (Fin 2) := ⟨ProbComp.unifFin 1, (· + ·)⟩

private example :
    let proofFreeMint :
        TagMint Unit Unit (Fin 2) (Fin 2) (Fin 2) Unit (Fin 2) Unit Unit Unit Unit :=
      ⟨otpBlindCom, fun c _ => c, ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩,
        ⟨fun _ _ => True, fun _ _ => pure (), fun _ _ => true, fun _ => pure ()⟩⟩
    let badPres : PresentationSystem Bool Bool Bool :=
      ⟨fun s w => s = w, fun _ _ => pure false, fun s pf => decide (s = pf), fun _ => pure false⟩
    otpBlindCom.toCommitmentScheme.Correct ∧
    otpBlindCom.toCommitmentScheme.verify () 0 1 1 = true ∧
    otpBlindCom.toCommitmentScheme.verify () 1 1 1 = false ∧
    proofFreeMint.issueProof.Complete ∧
    ¬ badPres.Complete := by
  intro proofFreeMint badPres
  refine ⟨otpBlindCom.toCommitmentScheme_correct, rfl, rfl, fun _ _ _ _ _ => rfl, fun h => ?_⟩
  have hbad := h true true rfl false (by simp only [badPres, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff])
  simp only [badPres, Bool.true_eq_false, decide_false, Bool.false_eq_true] at hbad

private example :
    let pres (leak : Bool) : PresentationSystem (Fin 2) (Fin 2 × Fin 2) (Fin 2) :=
      ⟨fun c p => p.1 + p.2 = c, fun _ p => pure (if leak then p.2 else 0),
        fun _ _ => true, fun _ => pure 0⟩
    let mkWit : List (Fin 2 × Fin 2) → Unit → Option (Fin 2 × Fin 2) := fun l _ => l.head?
    let D : ProbOracleComp (secretOpeningZKReply (Fin 2) (Fin 2) (Fin 2) Unit (Fin 2)) Bool :=
      ProbOracleComp.query (SecretOpeningZKQuery.commit (Stmt := Fin 2) (AuxWit := Unit) 0) >>=
        fun (cid, c) => ProbOracleComp.query (SecretOpeningZKQuery.prove (Msg := Fin 2) [cid] c ())
          >>= fun pf? => pure (decide (pf? = some c))
    (pres true).rel 0 (0, 0) ∧ ¬ (pres true).rel 1 (0, 0) ∧
    secretOpeningZKAdvantage otpBlindCom (pres false) mkWit D = 0 ∧
    secretOpeningZKAdvantage otpBlindCom (pres true) mkWit D = 1 / 2 ∧
    (∀ useSim, secretOpeningZKOracle otpBlindCom (pres true) mkWit useSim
      (.prove [0] 0 ()) [] = pure (none, [])) ∧
    (∀ useSim, secretOpeningZKOracle otpBlindCom (pres true) mkWit useSim
      (.prove [0] 1 ()) [(0, 0)] = pure (none, [(0, 0)])) := by
  intro pres mkWit D
  refine ⟨show (0 : Fin 2) + 0 = 0 by decide, show ¬ (0 : Fin 2) + 0 = 1 by decide,
    secretOpeningZKAdvantage_eq_zero_of_eval_eq _ _ _ (fun _ _ _ => rfl) _, NNReal.eq ?_,
    fun _ => rfl, fun useSim => ?_⟩
  · have hrun (u : Bool) :
        (secretOpeningZKExperiment otpBlindCom (pres true) mkWit D u).eval =
          if u then (PMF.uniformOfFintype (Fin 2)).map (fun x => decide (x = 0))
          else PMF.pure true := by
      simp only [secretOpeningZKExperiment, D, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure, secretOpeningZKOracle, otpBlindCom, pres, mkWit]
      cases u <;> simp only [StateT.run, List.mapM_cons, List.mapM_nil, List.length_nil,
        List.nil_append, List.getElem?_cons_zero, Option.bind_some, Option.pure_def,
        Option.bind_eq_bind, List.head?_cons, zero_add, Bool.false_eq_true, ↓reduceIte, decide_true,
        pmf_norm, ProbComp.eval_unifFin, PMF.bind_const]
      exact congrArg _ (funext fun x => by fin_cases x <;> rfl)
    rw [secretOpeningZKAdvantage, Experiment.coe_advantage, hrun false, hrun true]
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply_self,
      Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, Fintype.card_fin]
    norm_num
  · simp only [secretOpeningZKOracle, List.mapM_cons, List.mapM_nil, List.getElem?_cons_zero,
      Option.bind_some, Option.pure_def, Option.bind_eq_bind, mkWit, List.head?_cons, pres,
      zero_add, show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte]

end Cslib.Crypto.AnonymousToken.MintPresent
