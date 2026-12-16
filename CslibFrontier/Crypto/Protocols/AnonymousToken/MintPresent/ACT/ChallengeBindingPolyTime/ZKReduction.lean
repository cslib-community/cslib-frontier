/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingPolyTime.ZKHideHandlers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Zero-Knowledge Reduction Witness for ACT Challenge Binding

Defines the word-level `SecretOpeningZK` distinguisher (`actChalBindZKDistWord`), proves its
uniform strict oracle-PPT certificate (`isOraclePPT_actChalBindZKDistWord`), establishes the exact
`PMF` law equality against `actChalBindZKDist` (`eval_actZKWordGame_actChalBindZKDistWord_eq`),
and constructs a unary polynomial-time oracle reply-length cap (`exists_actChalBindZKBound`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindZKDistWord`: word-level `SecretOpeningZK`
  distinguisher realizing `actChalBindZKDist`.
* `Cslib.Crypto.AnonymousToken.MintPresent.ActZKListOk`: support invariant on the
  `secretOpeningZKOracle` state list.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_actChalBindZKDistWord`: uniform strict
  oracle-PPT certificate.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_actZKWordGame_actChalBindZKDistWord_eq`: exact
  `PMF` law equality against `actChalBindZKDist`.
* `Cslib.Crypto.AnonymousToken.MintPresent.exists_actChalBindZKBound`: existence of a unary
  polynomial-time `zkBound`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing Turing.MultiTapeTM
open Cslib.ProbOracleComp (simulateState)
open scoped BigOperators NNReal ENNReal

section OracleHelpers

private lemma actZKSim_query (q : SecretOpeningZKQuery (ActComMsg (List Bool) (List Bool))
    (ActZKStmt wordActCarriers) (ActZKAux wordActCarriers)) :
    ProbOracleComp.simulate
      (fun r : Unit × List Bool =>
        let q' := actZKQueryDecoder.decode r.2
        encodeActZKReply q' <$> ProbOracleComp.query q')
      (ProbOracleComp.query ((), encActZKQuery q)) =
    encodeActZKReply q <$> ProbOracleComp.query q := by
  rw [ProbOracleComp.simulate_query]
  dsimp only
  generalize hq : actZKQueryDecoder.decode (encActZKQuery q) = q'
  have heq : q' = q := hq.symm.trans (actZKQueryDecoder.decode_enc q)
  subst heq
  rfl

private lemma secretOpeningZKOracle_prove_snd_eq {Msg Com Opening Stmt Wit AuxWit Proof : Type}
    (com : BlindCom Msg Com Opening) (sys : PresentationSystem Stmt Wit Proof)
    (mkWit : List (Msg × Opening) → AuxWit → Option Wit) (useSim : Bool)
    (handles : List ℕ) (stmt : Stmt) (aux : AuxWit) (zk : List (Msg × Opening))
    (res : Option Proof × List (Msg × Opening))
    (hres : res ∈ (ProbComp.eval (secretOpeningZKOracle com sys mkWit useSim
      (.prove handles stmt aux) zk)).support) : res.2 = zk := by
  dsimp only [secretOpeningZKOracle] at hres
  rcases hmk : (handles.mapM fun cid => zk[cid]?).bind (fun entries => mkWit entries aux) with
    _ | wit <;> simp only [hmk] at hres
  · simp only [pmf_norm, PMF.mem_support_pure_iff] at hres
    subst hres; rfl
  · by_cases hrel : sys.rel stmt wit
    · rw [ite_eq_left hrel] at hres
      simp only [pmf_norm, PMF.mem_support_map_iff] at hres
      rcases hres with ⟨_, _, rfl⟩; rfl
    · rw [ite_eq_right hrel] at hres
      simp only [pmf_norm, PMF.mem_support_pure_iff] at hres
      subst hres; rfl

end OracleHelpers

/-! ### 1. Reduction 1: Secret-opening ZK distinguisher (`actChalBindZKDistWord`) -/

section ZKDistinguisher

/-- Word-level `SecretOpeningZK` distinguisher realizing `actChalBindZKDist`: samples
`(pk, sk) ← cfg.sig.keyGen n`, runs `A` under `actChalBindZKHandlerWord`, and evaluates the
`ACT-ChalBind` winning predicate. -/
@[expose] def actChalBindZKDistWord (cfg : WordActConfig) (zkBound : ℕ → ℕ → ℕ)
    (mode : ACT.VerifiabilityMode) (A : WordActChalBindAdversary) : WordActZKDistinguisher :=
  fun n ck => do
    let kp ← ProbOracleComp.sample (cfg.sig.keyGen n)
    let vk? : Option (List Bool) := match mode with | .pub => some kp.1 | .priv => none
    let (out, st) ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (actChalBindZKHandlerWord cfg zkBound n ck kp.1 kp.2))
        (A n (encActKeyInput (ck, kp.1, vk?)))).run ⟨[], [], [], [], []⟩
    return decide (out.req.debit ≤ cfg.maxCredit n) &&
      cfg.spendSys.verify n ck
        (encActSpendStmt ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩)
        out.req.proof &&
      decide (out.req.nf ∈ st.honestNullifiers ∧
        (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry wordActTypes) ∉
          st.logged)

/-- `actChalBindZKDistWord` is uniform strict oracle PPT whenever `zkBound` is unary
polynomial-time and `A` is uniform strict oracle PPT. -/
theorem isOraclePPT_actChalBindZKDistWord (cfg : WordActConfig)
    {zkBound : ℕ → ℕ → ℕ}
    (hzkBound : ComputableInPolyTime (fun p : ℕ × ℕ => zkBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (mode : ACT.VerifiabilityMode)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsOraclePPT encBool (actChalBindZKDistWord cfg zkBound mode A) := by
  have hrun := isOraclePPTOn_runActChalBindZKWord cfg hzkBound mode hA
  have hkey : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool =>
        (ProbOracleComp.sample (cfg.sig.keyGen p.1) :
          FunctionOracleComp Unit (List Bool × List Bool))) := by
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (ACT.ChalBindOutput wordActTypes × ActChalBindSimState wordActCarriers) =>
        decide (q.2.1.req.debit ≤ cfg.maxCredit q.1.1.1) &&
          cfg.spendSys.verify q.1.1.1 q.1.1.2
            (encActSpendStmt
              ⟨q.1.2.1, q.2.1.ctxIss, q.2.1.chal, q.2.1.req.nf, q.2.1.req.debit,
                q.2.1.req.cNext⟩)
            q.2.1.req.proof &&
          decide (q.2.1.req.nf ∈ q.2.2.honestNullifiers ∧
            (⟨q.2.1.req.nf, q.2.1.ctxIss, q.2.1.chal, q.2.1.req.debit⟩ :
              ACT.ChalBindEntry wordActTypes) ∉ q.2.2.logged))
      (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
        (encProd encActChalBindOutput encActChalBindSimState)) encBool := by
    realize_ppt
  have hmapped := hrun.map_with
    (f := fun c (r : ACT.ChalBindOutput wordActTypes × ActChalBindSimState wordActCarriers) =>
      decide (r.1.req.debit ≤ cfg.maxCredit c.1.1) &&
        cfg.spendSys.verify c.1.1 c.1.2
          (encActSpendStmt
            ⟨c.2.1, r.1.ctxIss, r.1.chal, r.1.req.nf, r.1.req.debit, r.1.req.cNext⟩)
          r.1.req.proof &&
        decide (r.1.req.nf ∈ r.2.honestNullifiers ∧
          (⟨r.1.req.nf, r.1.ctxIss, r.1.chal, r.1.req.debit⟩ :
            ACT.ChalBindEntry wordActTypes) ∉ r.2.logged))
    hpost
  have hbound := IsOraclePPTOn.bind_with
    (second := fun (p : ℕ × List Bool) (kp : List Bool × List Bool) =>
      (fun r : ACT.ChalBindOutput wordActTypes × ActChalBindSimState wordActCarriers =>
        decide (r.1.req.debit ≤ cfg.maxCredit p.1) &&
          cfg.spendSys.verify p.1 p.2
            (encActSpendStmt
              ⟨kp.1, r.1.ctxIss, r.1.chal, r.1.req.nf, r.1.req.debit, r.1.req.cNext⟩)
            r.1.req.proof &&
          decide (r.1.req.nf ∈ r.2.honestNullifiers ∧
            (⟨r.1.req.nf, r.1.ctxIss, r.1.chal, r.1.req.debit⟩ :
              ACT.ChalBindEntry wordActTypes) ∉ r.2.logged)) <$>
        (let vk? : Option (List Bool) := match mode with | .pub => some kp.1 | .priv => none
         (OracleComp.interpret
           (OracleComp.sumHandler
             (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
             (actChalBindZKHandlerWord cfg zkBound p.1 p.2 kp.1 kp.2))
           (A p.1 (encActKeyInput (p.2, kp.1, vk?)))).run ⟨[], [], [], [], []⟩))
    hkey hmapped
  exact hbound.of_eq fun p => by
    simp only [actChalBindZKDistWord, bind_pure_comp]

/-- Support invariant on the `secretOpeningZKOracle` list `zk`: every stored `(msg, r)` has
`msg.nfSec` in `cfg.nfSecretGen n`, `msg.credit ≤ cfg.maxCredit n`, and `r` in
`cfg.com.openSample n`. -/
def ActZKListOk (cfg : WordActConfig) (n : ℕ)
    (zk : List (ActComMsg (List Bool) (List Bool) × List Bool)) : Prop :=
  ∀ e ∈ zk,
    e.1.nfSec ∈ (ProbComp.eval (cfg.nfSecretGen n)).support ∧
    e.1.credit ≤ cfg.maxCredit n ∧
    e.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support

private lemma zkO_prove_bind_congr {Msg Com Stmt AuxWit Proof β : Type}
    (f : (q : SecretOpeningZKQuery Msg Stmt AuxWit) → List (Msg × List Bool) →
      PMF (secretOpeningZKReply Msg Com Stmt AuxWit Proof q × List (Msg × List Bool)))
    {i₁ i₂ : List ℕ} {s₁ s₂ : Stmt} {a₁ a₂ : AuxWit}
    (hi : i₁ = i₂) (hs : s₁ = s₂) (ha : a₁ = a₂) (z : List (Msg × List Bool))
    (g₁ g₂ : Option Proof × List (Msg × List Bool) → PMF β)
    (hg : ∀ x ∈ (f (.prove i₂ s₂ a₂) z).support, g₁ x = g₂ x) :
    (f (.prove i₁ s₁ a₁) z).bind g₁ = (f (.prove i₂ s₂ a₂) z).bind g₂ := by
  subst hi; subst hs; subst ha
  exact Probability.PMF.bind_congr_on_support _ _ _ hg

private lemma runWith_actChalBindZKHandlerWord_eq (cfg : WordActConfig)
    (zkBound : ℕ → ℕ → ℕ) (useSim : Bool) (n Q : ℕ) (ck pk sk : List Bool)
    (hcomLen : ∀ (cid : ℕ) (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
      cid < Q → r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (encProd encNat encBits (cid, cfg.com.eval n ck (encActComMsg m) r)).length ≤
        zkBound n (ck.length + (encActZKQuery (SecretOpeningZKQuery.commit
          (Stmt := ActZKStmt wordActCarriers) (AuxWit := ActZKAux wordActCarriers) m)).length))
    (hpfLen : ∀ (handles : List ℕ) (stmt : ActZKStmt wordActCarriers)
      (aux : ActZKAux wordActCarriers)
      (zk : List (ActComMsg (List Bool) (List Bool) × List Bool)),
      zk.length ≤ Q → ActZKListOk cfg n zk →
      ∀ res ∈ (ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
        (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim
        (.prove handles stmt aux) zk)).support,
        (encSilentOption encActZKProof res.1).length ≤
          zkBound n (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
            (Msg := ActComMsg (List Bool) (List Bool)) handles stmt aux)).length)) :
    ∀ {α : Type} (comp : FunctionOracleComp Unit α)
      (k : ℕ) (st : ActChalBindSimState wordActCarriers)
      (zk : List (ActComMsg (List Bool) (List Bool) × List Bool)),
      comp.IsQueryBounded k →
      zk.length + k ≤ Q →
      ActZKListOk cfg n zk →
      ProbOracleComp.runWith
        (fun (q : SecretOpeningZKQuery (ActComMsg (List Bool) (List Bool))
            (ActZKStmt wordActCarriers) (ActZKAux wordActCarriers)) z =>
          ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
            (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim q z))
        (ProbOracleComp.simulate
          (fun req : Unit × List Bool =>
            let q := actZKQueryDecoder.decode req.2
            encodeActZKReply q <$> ProbOracleComp.query q)
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (actChalBindZKHandlerWord cfg zkBound n ck pk sk))
            comp).run st)) zk =
      ProbOracleComp.runWith
        (fun (q : SecretOpeningZKQuery (ActComMsg (List Bool) (List Bool))
            (ActZKStmt wordActCarriers) (ActZKAux wordActCarriers)) z =>
          ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
            (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim q z))
        ((simulateState (actChalBindZKHandler (cfg.toTyped n ck) pk sk)
          (ProbOracleComp.simulate
            (fun req : Unit × List Bool =>
              let q := actChalBindQueryDecoder.decode req.2
              encodeActChalBindReply q <$> ProbOracleComp.query q)
            comp)).run st) zk := by
  intro α comp
  induction comp with
  | pure a =>
    intro k st zk _ _ _
    simp [simulateState, OracleComp.interpret, ProbOracleComp.simulate, ProbOracleComp.runWith]
  | liftBind q cont ih =>
    intro k st zk hqb hlen hzk
    cases q with
    | inl m =>
      have hqb' : ∀ x, ProbOracleComp.IsQueryBounded (cont x) k := by
        simpa only [ProbOracleComp.IsQueryBounded, OracleComp.IsCostBounded.liftBind_iff,
          Sum.elim_inl, Nat.sub_zero, Nat.zero_le, true_and] using hqb
      have hL :
          ProbOracleComp.runWith
            (fun (q : SecretOpeningZKQuery (ActComMsg (List Bool) (List Bool))
                (ActZKStmt wordActCarriers) (ActZKAux wordActCarriers)) z =>
              ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
                (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim q z))
            (ProbOracleComp.simulate
              (fun req : Unit × List Bool =>
                let q := actZKQueryDecoder.decode req.2
                encodeActZKReply q <$> ProbOracleComp.query q)
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                  (actChalBindZKHandlerWord cfg zkBound n ck pk sk))
                (.liftBind (.inl m) cont)).run st)) zk =
          (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
            ProbOracleComp.runWith
              (fun (q : SecretOpeningZKQuery (ActComMsg (List Bool) (List Bool))
                  (ActZKStmt wordActCarriers) (ActZKAux wordActCarriers)) z =>
                ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
                  (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim q z))
              (ProbOracleComp.simulate
                (fun req : Unit × List Bool =>
                  let q := actZKQueryDecoder.decode req.2
                  encodeActZKReply q <$> ProbOracleComp.query q)
                ((OracleComp.interpret
                  (OracleComp.sumHandler
                    (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                    (actChalBindZKHandlerWord cfg zkBound n ck pk sk))
                  (cont x)).run st)) zk := by
        change ProbOracleComp.runWith _ (ProbOracleComp.simulate _
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun x =>
            StateT.run (OracleComp.interpret _ (cont x)) st)) zk = _
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
          Function.comp_def]
      have hR :
          ProbOracleComp.runWith
            (fun (q : SecretOpeningZKQuery (ActComMsg (List Bool) (List Bool))
                (ActZKStmt wordActCarriers) (ActZKAux wordActCarriers)) z =>
              ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
                (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim q z))
            ((simulateState (actChalBindZKHandler (cfg.toTyped n ck) pk sk)
              (ProbOracleComp.simulate
                (fun req : Unit × List Bool =>
                  let q := actChalBindQueryDecoder.decode req.2
                  encodeActChalBindReply q <$> ProbOracleComp.query q)
                (.liftBind (.inl m) cont))).run st) zk =
          (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
            ProbOracleComp.runWith
              (fun (q : SecretOpeningZKQuery (ActComMsg (List Bool) (List Bool))
                  (ActZKStmt wordActCarriers) (ActZKAux wordActCarriers)) z =>
                ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
                  (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim q z))
              ((simulateState (actChalBindZKHandler (cfg.toTyped n ck) pk sk)
                (ProbOracleComp.simulate
                  (fun req : Unit × List Bool =>
                    let q := actChalBindQueryDecoder.decode req.2
                    encodeActChalBindReply q <$> ProbOracleComp.query q)
                  (cont x))).run st) zk := by
        change ProbOracleComp.runWith _
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun x =>
            (simulateState _ (ProbOracleComp.simulate _ (cont x))).run st) zk = _
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
          Function.comp_def]
      rw [hL, hR]
      exact congrArg _ (funext fun x => ih x k st zk (hqb' x) hlen hzk)
    | inr req =>
      cases k with
      | zero =>
        simp only [ProbOracleComp.IsQueryBounded, OracleComp.IsCostBounded.liftBind_iff,
          Sum.elim_inr] at hqb
        omega
      | succ k' =>
        have hqb' : ∀ w, ProbOracleComp.IsQueryBounded (cont w) k' := by
          simpa only [ProbOracleComp.IsQueryBounded, OracleComp.IsCostBounded.liftBind_iff,
            Sum.elim_inr, Nat.add_sub_cancel, Nat.le_add_left, true_and] using hqb
        let zkO := fun (q : SecretOpeningZKQuery (ActComMsg (List Bool) (List Bool))
            (ActZKStmt wordActCarriers) (ActZKAux wordActCarriers)) z =>
          ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
            (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim q z)
        have hL :
            ProbOracleComp.runWith zkO
              (ProbOracleComp.simulate
                (fun r : Unit × List Bool =>
                  let q := actZKQueryDecoder.decode r.2
                  encodeActZKReply q <$> ProbOracleComp.query q)
                ((OracleComp.interpret
                  (OracleComp.sumHandler
                    (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                    (actChalBindZKHandlerWord cfg zkBound n ck pk sk))
                  (.liftBind (.inr req) cont)).run st)) zk =
            (ProbOracleComp.runWith zkO
              (ProbOracleComp.simulate
                (fun r : Unit × List Bool =>
                  let q := actZKQueryDecoder.decode r.2
                  encodeActZKReply q <$> ProbOracleComp.query q)
                (actChalBindZKHandlerWord cfg zkBound n ck pk sk req st)) zk).bind fun res =>
              ProbOracleComp.runWith zkO
                (ProbOracleComp.simulate
                  (fun r : Unit × List Bool =>
                    let q := actZKQueryDecoder.decode r.2
                    encodeActZKReply q <$> ProbOracleComp.query q)
                  ((OracleComp.interpret
                    (OracleComp.sumHandler
                      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                      (actChalBindZKHandlerWord cfg zkBound n ck pk sk))
                    (cont res.1.1)).run res.1.2)) res.2 := by
          change ProbOracleComp.runWith zkO (ProbOracleComp.simulate _
            (actChalBindZKHandlerWord cfg zkBound n ck pk sk req st >>= fun p =>
              StateT.run (OracleComp.interpret _ (cont p.1)) p.2)) zk = _
          simp only [ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind]
        have hR :
            ProbOracleComp.runWith zkO
              ((simulateState (actChalBindZKHandler (cfg.toTyped n ck) pk sk)
                (ProbOracleComp.simulate
                  (fun r : Unit × List Bool =>
                    let q := actChalBindQueryDecoder.decode r.2
                    encodeActChalBindReply q <$> ProbOracleComp.query q)
                  (.liftBind (.inr req) cont))).run st) zk =
            (ProbOracleComp.runWith zkO
              (actChalBindZKHandler (cfg.toTyped n ck) pk sk
                (actChalBindQueryDecoder.decode req.2) st) zk).bind fun res =>
              ProbOracleComp.runWith zkO
                ((simulateState (actChalBindZKHandler (cfg.toTyped n ck) pk sk)
                  (ProbOracleComp.simulate
                    (fun r : Unit × List Bool =>
                      let q := actChalBindQueryDecoder.decode r.2
                      encodeActChalBindReply q <$> ProbOracleComp.query q)
                    (cont (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2)
                      res.1.1)))).run res.1.2) res.2 := by
          change ProbOracleComp.runWith zkO
            ((actChalBindZKHandler (cfg.toTyped n ck) pk sk
                (actChalBindQueryDecoder.decode req.2) st) >>= fun p =>
              (simulateState _ (ProbOracleComp.simulate _
                (cont (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) p.1)))).run
                p.2) zk = _
          simp only [ProbOracleComp.runWith_bind]
        have hstep :
            ProbOracleComp.runWith zkO
              (ProbOracleComp.simulate
                (fun r : Unit × List Bool =>
                  let q := actZKQueryDecoder.decode r.2
                  encodeActZKReply q <$> ProbOracleComp.query q)
                (actChalBindZKHandlerWord cfg zkBound n ck pk sk req st)) zk =
            (ProbOracleComp.runWith zkO
              (actChalBindZKHandler (cfg.toTyped n ck) pk sk
                (actChalBindQueryDecoder.decode req.2) st) zk).map
              fun p => ((encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) p.1.1,
                p.1.2), p.2) := by
          dsimp only [actChalBindZKHandlerWord, actChalBindZKHandler]
          cases actChalBindQueryDecoder.decode req.2 with
          | issue ireq c₀ ctxIss =>
            simp only [encodeActChalBindReply]
            by_cases hc : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
                actValidInitCredit (cfg.toTyped n ck) c₀ &&
                cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, ireq.c⟩) ireq.proof)) = true
            · have hc' : (!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                  actValidInitCredit (cfg.toTyped n ck) c₀ &&
                  (cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀, ireq.c⟩ ireq.proof)) =
                  true := hc
              rw [ite_eq_left hc, ite_eq_left hc']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · have hc' : ¬(!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                  actValidInitCredit (cfg.toTyped n ck) c₀ &&
                  (cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀, ireq.c⟩ ireq.proof)) =
                  true := hc
              rw [ite_eq_right hc, ite_eq_right hc']
              simp [ProbOracleComp.runWith_sample, WordActConfig.toTyped,
                WordSignatureScheme.toScheme, pmf_norm, Function.comp_def]
          | spend sreq ctxIss chal =>
            simp only [encodeActChalBindReply]
            by_cases hc : (decide (sreq.debit ≤ cfg.maxCredit n) &&
                cfg.spendSys.verify n ck
                  (encActSpendStmt ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩)
                  sreq.proof) = true
            · have hc' : (decide (sreq.debit ≤ (cfg.toTyped n ck).maxCredit) &&
                  (cfg.toTyped n ck).spendSys.verify
                    ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩ sreq.proof) = true := hc
              rw [ite_eq_left hc, ite_eq_left hc']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · have hc' : ¬(decide (sreq.debit ≤ (cfg.toTyped n ck).maxCredit) &&
                  (cfg.toTyped n ck).spendSys.verify
                    ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩ sreq.proof) = true := hc
              rw [ite_eq_right hc, ite_eq_right hc']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          | refund rid amount =>
            simp only [encodeActChalBindReply]
            rcases st.pendingRef[rid]? with _ | _ | refSt <;> dsimp only
            · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · by_cases hc : (!decide (amount ≤ cfg.maxCredit n)) = true
              · have hc' : (!decide (amount ≤ (cfg.toTyped n ck).maxCredit)) = true := hc
                rw [ite_eq_left hc, ite_eq_left hc']
                simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
              · have hc' : ¬(!decide (amount ≤ (cfg.toTyped n ck).maxCredit)) = true := hc
                rw [ite_eq_right hc, ite_eq_right hc']
                simp [ProbOracleComp.runWith_sample, WordActConfig.toTyped,
                  WordSignatureScheme.toScheme, pmf_norm, Function.comp_def]
          | clientIssue c₀ ctxIss =>
            simp only [encodeActChalBindReply]
            by_cases hguard : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
                actValidInitCredit (cfg.toTyped n ck) c₀)) = true
            · have hguard' : (!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                  actValidInitCredit (cfg.toTyped n ck) c₀)) = true := hguard
              rw [ite_eq_left hguard, ite_eq_left hguard']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · have hguard' : ¬(!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                  actValidInitCredit (cfg.toTyped n ck) c₀)) = true := hguard
              rw [ite_eq_right hguard, ite_eq_right hguard']
              have hc₀ : c₀ ≤ cfg.maxCredit n := by
                simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
                  not_or, not_not, Bool.not_eq_false] at hguard
                exact hguard.1.2
              have htInitLe : (if cfg.proofFreeIssue then 0 else c₀) ≤ cfg.maxCredit n := by
                cases cfg.proofFreeIssue <;> simp [hc₀]
              have hcom (msg : ActComMsg (List Bool) (List Bool)) :
                  zkO (.commit msg) zk = (ProbComp.eval (cfg.com.openSample n)).map fun r =>
                    ((zk.length, cfg.com.eval n ck (encActComMsg msg) r), zk ++ [(msg, r)]) := by
                simp [zkO, secretOpeningZKOracle, WordActConfig.toTyped, actBlindComOfWord,
                  blindComOfWord, pmf_norm]
              have hite1 : (if (cfg.toTyped n ck).proofFreeIssue then (0 : ℕ) else c₀) =
                  (if cfg.proofFreeIssue then 0 else c₀) := by
                by_cases hpf : cfg.proofFreeIssue = true
                · have hpf' : (cfg.toTyped n ck).proofFreeIssue = true := hpf
                  rw [ite_eq_left hpf, ite_eq_left hpf']
                · have hpf' : ¬(cfg.toTyped n ck).proofFreeIssue = true := hpf
                  rw [ite_eq_right hpf, ite_eq_right hpf']
              have hite2 : (if (cfg.toTyped n ck).proofFreeIssue then c₀ else (0 : ℕ)) =
                  (if cfg.proofFreeIssue then c₀ else 0) := by
                by_cases hpf : cfg.proofFreeIssue = true
                · have hpf' : (cfg.toTyped n ck).proofFreeIssue = true := hpf
                  rw [ite_eq_left hpf, ite_eq_left hpf']
                · have hpf' : ¬(cfg.toTyped n ck).proofFreeIssue = true := hpf
                  rw [ite_eq_right hpf, ite_eq_right hpf']
              simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
                ProbOracleComp.simulate_map, actZKSim_query,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
                PMF.bind_map, PMF.map_bind, hite1, hite2]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun nfSec hnfSec => ?_
              simp only [hcom, encodeActZKReply, Prod.map_fst, Prod.map_snd,
                id_eq, PMF.bind_map, PMF.map_bind, Function.comp_def, hite1]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
              have htakeCom : List.take (zkBound n (ck.length + (encActZKQuery
                  (SecretOpeningZKQuery.commit (Stmt := ActZKStmt wordActCarriers)
                    (AuxWit := ActZKAux wordActCarriers)
                    ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩)).length))
                  (encProd encNat encBits (zk.length,
                    cfg.com.eval n ck (encActComMsg
                      ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩) r)) =
                  encProd encNat encBits (zk.length,
                    cfg.com.eval n ck (encActComMsg
                      ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩) r) :=
                List.take_of_length_le (hcomLen zk.length _ r (by omega) hr)
              have hccEq : (Decoder.pair Decoder.nat Decoder.bits).decode
                  (List.take (zkBound n (ck.length + (encActZKQuery
                    (SecretOpeningZKQuery.commit (Stmt := ActZKStmt wordActCarriers)
                      (AuxWit := ActZKAux wordActCarriers)
                      ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩)).length))
                    (encProd encNat encBits (zk.length,
                      cfg.com.eval n ck (encActComMsg
                        ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩) r))) =
                  (zk.length, cfg.com.eval n ck (encActComMsg
                    ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩) r) := by
                rw [htakeCom, (Decoder.pair Decoder.nat Decoder.bits).decode_enc]
              have hzk' : ActZKListOk cfg n
                  (zk ++ [(⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r)]) := by
                intro e he
                rcases List.mem_append.mp he with he | he
                · exact hzk e he
                · rw [List.mem_singleton] at he; subst he
                  exact ⟨hnfSec, htInitLe, hr⟩
              have hzkLen' : (zk ++ [((⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩,
                  r) : ActComMsg (List Bool) (List Bool) × List Bool)]).length ≤ Q := by
                simp; omega
              refine zkO_prove_bind_congr zkO (by rw [hccEq]) (by rw [hccEq]) rfl _ _ _
                fun pfRes hpfRes => ?_
              simp only [hccEq]
              have htakePf : List.take (zkBound n (ck.length + (encActZKQuery
                  (SecretOpeningZKQuery.prove (Msg := ActComMsg (List Bool) (List Bool))
                    [zk.length] (Sum.inl ⟨ctxIss, c₀, cfg.com.eval n ck (encActComMsg
                      ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩) r⟩)
                    (Sum.inl ()))).length))
                  (encSilentOption encActZKProof pfRes.1) =
                  encSilentOption encActZKProof pfRes.1 :=
                List.take_of_length_le (hpfLen _ _ _ _ hzkLen' hzk' pfRes hpfRes)
              rw [htakePf, (Decoder.option actZKProofDecoder).decode_enc]
              cases pfRes.1 with
              | none => simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
              | some pfSum =>
                cases pfSum with
                | inr _ =>
                  simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
                | inl pf =>
                  dsimp only
                  by_cases hv : (!cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀,
                      cfg.com.eval n ck (encActComMsg
                        ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩) r⟩) pf) = true
                  · have hv' : (!(cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀,
                        cfg.com.eval n ck (encActComMsg
                          ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩) r⟩ pf) = true :=
                      hv
                    rw [ite_eq_left hv, ite_eq_left hv']
                    simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
                  · have hv' : ¬(!(cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀,
                        cfg.com.eval n ck (encActComMsg
                          ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩) r⟩ pf) = true :=
                      hv
                    rw [ite_eq_right hv, ite_eq_right hv']
                    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
                      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                      PMF.bind_map, PMF.map_bind, Function.comp_def]
                    refine congrArg _ (funext fun σ => ?_)
                    by_cases hsv : (!cfg.sig.verify pk (cfg.tag n ck (cfg.com.eval n ck
                        (encActComMsg ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩) r)
                        (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ) = true
                    · have hsv' : (!(cfg.toTyped n ck).mint.sig.verify pk
                          ((cfg.toTyped n ck).mint.tag
                            (cfg.com.eval n ck (encActComMsg
                              ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩) r)
                            (actIssueAttr (cfg.toTyped n ck).proofFreeIssue c₀ ctxIss)) σ) =
                          true := hsv
                      rw [ite_eq_left hsv, ite_eq_left hsv']
                      simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
                    · have hsv' : ¬(!(cfg.toTyped n ck).mint.sig.verify pk
                          ((cfg.toTyped n ck).mint.tag (cfg.com.eval n ck (encActComMsg
                            ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩) r)
                          (actIssueAttr (cfg.toTyped n ck).proofFreeIssue c₀ ctxIss)) σ) = true :=
                        hsv
                      rw [ite_eq_right hsv, ite_eq_right hsv']
                      simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
                        WordActConfig.toTyped, pmf_norm]
          | clientSpend tid chal debit =>
            simp only [encodeActChalBindReply]
            rcases st.tokens[tid]? with _ | _ | ht <;> dsimp only
            · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · by_cases hguard : (!decide (debit ≤ cfg.maxCredit n ∧ debit ≤ ht.t + ht.x ∧
                  ht.t + ht.x - debit ≤ cfg.maxCredit n)) = true
              · have hguard' : (!decide (debit ≤ (cfg.toTyped n ck).maxCredit ∧
                    debit ≤ ht.t + ht.x ∧
                    ht.t + ht.x - debit ≤ (cfg.toTyped n ck).maxCredit)) = true := hguard
                rw [ite_eq_left hguard, ite_eq_left hguard']
                simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
              · have hguard' : ¬(!decide (debit ≤ (cfg.toTyped n ck).maxCredit ∧
                    debit ≤ ht.t + ht.x ∧
                    ht.t + ht.x - debit ≤ (cfg.toTyped n ck).maxCredit)) = true := hguard
                rw [ite_eq_right hguard, ite_eq_right hguard']
                have htNextLe : ht.t + ht.x - debit ≤ cfg.maxCredit n := by
                  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hguard
                  exact hguard.2.2
                have hcom (msg : ActComMsg (List Bool) (List Bool)) :
                    zkO (.commit msg) zk = (ProbComp.eval (cfg.com.openSample n)).map fun r =>
                      ((zk.length, cfg.com.eval n ck (encActComMsg msg) r),
                        zk ++ [(msg, r)]) := by
                  simp [zkO, secretOpeningZKOracle, WordActConfig.toTyped, actBlindComOfWord,
                    blindComOfWord, pmf_norm]
                simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
                  ProbOracleComp.simulate_map, actZKSim_query,
                  ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                  ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
                  PMF.bind_map, PMF.map_bind, WordActConfig.toTyped]
                refine Probability.PMF.bind_congr_on_support _ _ _ fun nfSecNext hnfNext => ?_
                simp only [hcom, encodeActZKReply, Prod.map_fst, Prod.map_snd,
                  id_eq, PMF.bind_map, PMF.map_bind, Function.comp_def]
                refine Probability.PMF.bind_congr_on_support _ _ _ fun rNext hrNext => ?_
                have htakeCom : List.take (zkBound n (ck.length + (encActZKQuery
                    (SecretOpeningZKQuery.commit (Stmt := ActZKStmt wordActCarriers)
                      (AuxWit := ActZKAux wordActCarriers)
                      ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩)).length))
                    (encProd encNat encBits (zk.length,
                      cfg.com.eval n ck (encActComMsg
                        ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩) rNext)) =
                    encProd encNat encBits (zk.length,
                      cfg.com.eval n ck (encActComMsg
                        ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩) rNext) :=
                  List.take_of_length_le (hcomLen zk.length _ rNext (by omega) hrNext)
                have hccEq : (Decoder.pair Decoder.nat Decoder.bits).decode
                    (List.take (zkBound n (ck.length + (encActZKQuery
                      (SecretOpeningZKQuery.commit (Stmt := ActZKStmt wordActCarriers)
                        (AuxWit := ActZKAux wordActCarriers)
                        ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩)).length))
                      (encProd encNat encBits (zk.length,
                        cfg.com.eval n ck (encActComMsg
                          ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩) rNext))) =
                    (zk.length, cfg.com.eval n ck (encActComMsg
                      ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩) rNext) := by
                  rw [htakeCom, (Decoder.pair Decoder.nat Decoder.bits).decode_enc]
                have hzk' : ActZKListOk cfg n
                    (zk ++ [(⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext)]) := by
                  intro e he
                  rcases List.mem_append.mp he with he | he
                  · exact hzk e he
                  · rw [List.mem_singleton] at he; subst he
                    exact ⟨hnfNext, htNextLe, hrNext⟩
                have hzkLen' : (zk ++ [((⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩,
                    rNext) : ActComMsg (List Bool) (List Bool) × List Bool)]).length ≤ Q := by
                  simp; omega
                refine zkO_prove_bind_congr zkO (by rw [hccEq]) (by rw [hccEq]) rfl _ _ _
                  fun pfRes hpfRes => ?_
                simp only [hccEq]
                have htakePf : List.take (zkBound n (ck.length + (encActZKQuery
                    (SecretOpeningZKQuery.prove (Msg := ActComMsg (List Bool) (List Bool))
                      [ht.cid, zk.length]
                      (Sum.inr ⟨pk, ht.ctxIss, chal, cfg.deriveNf n ht.nfSec, debit,
                        cfg.com.eval n ck (encActComMsg
                          ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩) rNext⟩)
                      (Sum.inr ⟨ht.x, ht.isInit, ht.c, ht.s⟩))).length))
                    (encSilentOption encActZKProof pfRes.1) =
                    encSilentOption encActZKProof pfRes.1 :=
                  List.take_of_length_le (hpfLen _ _ _ _ hzkLen' hzk' pfRes hpfRes)
                rw [htakePf, (Decoder.option actZKProofDecoder).decode_enc]
                cases pfRes.1 with
                | none =>
                  simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
                | some pfSum =>
                  cases pfSum with
                  | inl _ =>
                    simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
                  | inr pf =>
                    simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          | clientFinalize psid resp =>
            simp only [encodeActChalBindReply]
            rcases st.pendingSpends[psid]? with _ | _ | hpsVal <;> dsimp only
            · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · by_cases hc : (decide (resp.refund ≤ cfg.maxCredit n) &&
                  cfg.sig.verify pk
                    (cfg.tag n ck hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩) resp.sig) =
                  true
              · have hc' : (decide (resp.refund ≤ (cfg.toTyped n ck).maxCredit) &&
                    (cfg.toTyped n ck).mint.sig.verify pk
                      ((cfg.toTyped n ck).mint.tag hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩)
                      resp.sig) = true := hc
                rw [ite_eq_left hc, ite_eq_left hc']
                simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
              · have hc' : ¬(decide (resp.refund ≤ (cfg.toTyped n ck).maxCredit) &&
                    (cfg.toTyped n ck).mint.sig.verify pk
                      ((cfg.toTyped n ck).mint.tag hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩)
                      resp.sig) = true := hc
                rw [ite_eq_right hc, ite_eq_right hc']
                simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
        have hstepPres : ∀ (qry : ACT.ChalBindQuery wordActTypes)
            (res : (ACT.chalBindReply wordActTypes qry × ActChalBindSimState wordActCarriers) ×
              List (ActComMsg (List Bool) (List Bool) × List Bool)),
            res ∈ (ProbOracleComp.runWith zkO
              (actChalBindZKHandler (cfg.toTyped n ck) pk sk qry st) zk).support →
            res.2.length + k' ≤ Q ∧ ActZKListOk cfg n res.2 := by
          intro qry res hres
          cases qry with
          | issue _ _ _ =>
            dsimp only [actChalBindZKHandler] at hres
            split_ifs at hres
            · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
              subst hres; exact ⟨by dsimp only; omega, hzk⟩
            · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_pure, PMF.bind_map, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Function.comp_def] at hres
              rcases hres with ⟨_, _, rfl⟩
              exact ⟨by dsimp only; omega, hzk⟩
          | spend _ _ _ =>
            dsimp only [actChalBindZKHandler] at hres
            split_ifs at hres <;>
              (simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres;
               subst hres; exact ⟨by dsimp only; omega, hzk⟩)
          | refund rid _ =>
            dsimp only [actChalBindZKHandler] at hres
            rcases href : st.pendingRef[rid]? with _ | _ | _ <;> simp only [href] at hres
            · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
              subst hres; exact ⟨by dsimp only; omega, hzk⟩
            · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
              subst hres; exact ⟨by dsimp only; omega, hzk⟩
            · split_ifs at hres
              · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
                subst hres; exact ⟨by dsimp only; omega, hzk⟩
              · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                  ProbOracleComp.runWith_pure, PMF.bind_map, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff, Function.comp_def] at hres
                rcases hres with ⟨_, _, rfl⟩
                exact ⟨by dsimp only; omega, hzk⟩
          | clientIssue c₀ ctxIss =>
            dsimp only [actChalBindZKHandler] at hres
            by_cases hguard : (!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀)) = true
            · rw [ite_eq_left hguard] at hres
              simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
              subst hres; exact ⟨by dsimp only; omega, hzk⟩
            · rw [ite_eq_right hguard] at hres
              have hc₀ : c₀ ≤ cfg.maxCredit n := by
                simp only [WordActConfig.toTyped, Bool.not_eq_true', Bool.and_eq_false_iff,
                  not_or, Bool.not_eq_false] at hguard
                exact (of_decide_eq_true hguard.1).2
              have htInitLe : (if cfg.proofFreeIssue then 0 else c₀) ≤ cfg.maxCredit n := by
                cases cfg.proofFreeIssue <;> simp [hc₀]
              simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_query, zkO, pmf_norm, PMF.bind_map, Function.comp_def]
                at hres
              simp only [PMF.mem_support_bind_iff] at hres
              rcases hres with ⟨nfSec, hnfSec, ⟨⟨cid, c⟩, zk1⟩, hcomRes, pfRes, hpfRes, hres⟩
              dsimp only [secretOpeningZKOracle] at hcomRes
              simp only [pmf_norm, PMF.mem_support_map_iff] at hcomRes
              rcases hcomRes with ⟨r, hr, hcomEq⟩
              cases hcomEq
              have hzk2 : pfRes.2 =
                  zk ++ [(⟨nfSec, ctxIss, if (cfg.toTyped n ck).proofFreeIssue then 0 else c₀⟩,
                    r)] :=
                secretOpeningZKOracle_prove_snd_eq _ _ _ _ _ _ _ _ _ hpfRes
              have hok : pfRes.2.length + k' ≤ Q ∧ ActZKListOk cfg n pfRes.2 := by
                rw [hzk2]
                refine ⟨by simp; omega, fun e he => ?_⟩
                rcases List.mem_append.mp he with he | he
                · exact hzk e he
                · rw [List.mem_singleton] at he; subst he
                  exact ⟨hnfSec, htInitLe, hr⟩
              rcases hpf1 : pfRes.1 with _ | (pf | _) <;> simp only [hpf1] at hres
              · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
                subst hres; exact hok
              · by_cases hv : (!(cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀,
                    (cfg.toTyped n ck).mint.com.eval
                      ⟨nfSec, ctxIss, if (cfg.toTyped n ck).proofFreeIssue then 0 else c₀⟩ r⟩
                    pf) = true
                · rw [ite_eq_left hv] at hres
                  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
                  subst hres; exact hok
                · rw [ite_eq_right hv] at hres
                  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                    PMF.bind_map, PMF.mem_support_bind_iff, Function.comp_def] at hres
                  rcases hres with ⟨σ, _, hres⟩
                  by_cases hsv : (!(cfg.toTyped n ck).mint.sig.verify pk
                      ((cfg.toTyped n ck).mint.tag
                        ((cfg.toTyped n ck).mint.com.eval
                          ⟨nfSec, ctxIss, if (cfg.toTyped n ck).proofFreeIssue then 0 else c₀⟩ r)
                        (actIssueAttr (cfg.toTyped n ck).proofFreeIssue c₀ ctxIss)) σ) = true
                  · rw [ite_eq_left hsv] at hres
                    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
                    subst hres; exact hok
                  · rw [ite_eq_right hsv] at hres
                    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
                    subst hres; exact hok
              · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
                subst hres; exact hok
          | clientSpend tid chal debit =>
            dsimp only [actChalBindZKHandler] at hres
            rcases htok : st.tokens[tid]? with _ | _ | ht <;> simp only [htok] at hres
            · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
              subst hres; exact ⟨by dsimp only; omega, hzk⟩
            · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
              subst hres; exact ⟨by dsimp only; omega, hzk⟩
            · by_cases hguard : (!decide (debit ≤ (cfg.toTyped n ck).maxCredit ∧
                  debit ≤ ht.t + ht.x ∧
                  ht.t + ht.x - debit ≤ (cfg.toTyped n ck).maxCredit)) = true
              · rw [ite_eq_left hguard] at hres
                simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
                subst hres; exact ⟨by dsimp only; omega, hzk⟩
              · rw [ite_eq_right hguard] at hres
                have htNextLe : ht.t + ht.x - debit ≤ cfg.maxCredit n := by
                  simp only [WordActConfig.toTyped, Bool.not_eq_true', Bool.not_eq_false] at hguard
                  exact (of_decide_eq_true hguard).2.2
                simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                  ProbOracleComp.runWith_query, zkO, pmf_norm, PMF.bind_map, Function.comp_def]
                  at hres
                simp only [PMF.mem_support_bind_iff] at hres
                rcases hres with ⟨nfSecNext, hnfNext, ⟨⟨cidNext, cNext⟩, zk1⟩, hcomRes,
                  pfRes, hpfRes, hres⟩
                dsimp only [secretOpeningZKOracle] at hcomRes
                simp only [pmf_norm, PMF.mem_support_map_iff] at hcomRes
                rcases hcomRes with ⟨rNext, hrNext, hcomEq⟩
                cases hcomEq
                have hzk2 : pfRes.2 =
                    zk ++ [(⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext)] :=
                  secretOpeningZKOracle_prove_snd_eq _ _ _ _ _ _ _ _ _ hpfRes
                have hok : pfRes.2.length + k' ≤ Q ∧ ActZKListOk cfg n pfRes.2 := by
                  rw [hzk2]
                  refine ⟨by simp; omega, fun e he => ?_⟩
                  rcases List.mem_append.mp he with he | he
                  · exact hzk e he
                  · rw [List.mem_singleton] at he; subst he; exact ⟨hnfNext, htNextLe, hrNext⟩
                rcases hpf1 : pfRes.1 with _ | (_ | _) <;> simp only [hpf1] at hres <;>
                  (simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres;
                   subst hres; exact hok)
          | clientFinalize psid _ =>
            dsimp only [actChalBindZKHandler] at hres
            rcases hps : st.pendingSpends[psid]? with _ | _ | _ <;> simp only [hps] at hres
            · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
              subst hres; exact ⟨by dsimp only; omega, hzk⟩
            · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres
              subst hres; exact ⟨by dsimp only; omega, hzk⟩
            · split_ifs at hres <;>
                (simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hres;
                 subst hres; exact ⟨by dsimp only; omega, hzk⟩)
        rw [hL, hR, hstep, PMF.bind_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun res hres => ?_
        obtain ⟨hlen', hzk'⟩ := hstepPres (actChalBindQueryDecoder.decode req.2) res hres
        exact ih (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) res.1.1)
          k' res.1.2 res.2 (hqb' _) hlen' hzk'

/-- Exact `PMF` law equality between `actZKWordGame` on `actChalBindZKDistWord` and the
`cfg.com.keyGen n`-averaged typed `secretOpeningZKExperiment` of `actChalBindZKDist`, holding for
both worlds `useSim = false` and `useSim = true`. -/
theorem eval_actZKWordGame_actChalBindZKDistWord_eq (cfg : WordActConfig)
    (zkBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode) (A : WordActChalBindAdversary)
    (useSim : Bool) (n Q : ℕ)
    (hQ : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ kp ∈ (ProbComp.eval (cfg.sig.keyGen n)).support,
        (A n (encActKeyInput (ck, kp.1,
          match mode with | .pub => some kp.1 | .priv => none))).IsQueryBounded Q)
    (hcomLen : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (cid : ℕ) (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
        cid < Q → r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (encProd encNat encBits (cid, cfg.com.eval n ck (encActComMsg m) r)).length ≤
          zkBound n (ck.length + (encActZKQuery (SecretOpeningZKQuery.commit
            (Stmt := ActZKStmt wordActCarriers) (AuxWit := ActZKAux wordActCarriers) m)).length))
    (hpfLen : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (handles : List ℕ) (stmt : ActZKStmt wordActCarriers)
        (aux : ActZKAux wordActCarriers)
        (zk : List (ActComMsg (List Bool) (List Bool) × List Bool)),
        zk.length ≤ Q → ActZKListOk cfg n zk →
        ∀ res ∈ (ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
          (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim
          (.prove handles stmt aux) zk)).support,
          (encSilentOption encActZKProof res.1).length ≤
            zkBound n (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
              (Msg := ActComMsg (List Bool) (List Bool)) handles stmt aux)).length)) :
    actZKWordGame cfg (actChalBindZKDistWord cfg zkBound mode A) useSim n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (secretOpeningZKExperiment (cfg.toTyped n ck).mint.com
          (actCombinedSys (cfg.toTyped n ck)) actMkWit
          (actChalBindZKDist (cfg.toTyped n ck) mode (A.toTyped n ck)) useSim) := by
  simp only [actZKWordGame, secretOpeningZKExperiment, WordActZKDistinguisher.toTyped,
    actChalBindZKDistWord, actChalBindZKDist, WordActChalBindAdversary.toTyped,
    ProbComp.eval_map, ProbOracleComp.eval_runState]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck hck => ?_
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
  have hQkp := hQ ck hck kp hkp
  cases mode
  · have hrun := runWith_actChalBindZKHandlerWord_eq cfg zkBound useSim n Q ck kp.1 kp.2
      (hcomLen ck hck) (hpfLen ck hck)
      (A n (encActKeyInput (ck, kp.1, some kp.1)))
      Q ⟨[], [], [], [], []⟩ [] hQkp (by simp) (fun _ h => nomatch h)
    rw [hrun]
    simp only [PMF.pure_map]
    refine congrArg _ (funext fun p => congrArg PMF.pure ?_)
    exact congrArg (_ && ·) (decide_eq_decide.mpr Iff.rfl)
  · have hrun := runWith_actChalBindZKHandlerWord_eq cfg zkBound useSim n Q ck kp.1 kp.2
      (hcomLen ck hck) (hpfLen ck hck)
      (A n (encActKeyInput (ck, kp.1, none)))
      Q ⟨[], [], [], [], []⟩ [] hQkp (by simp) (fun _ h => nomatch h)
    rw [hrun]
    simp only [PMF.pure_map]
    refine congrArg _ (funext fun p => congrArg PMF.pure ?_)
    exact congrArg (_ && ·) (decide_eq_decide.mpr Iff.rfl)

/-- Existence of a unary polynomial-time `zkBound` covering all `secretOpeningZKOracle` commit
and prove replies (both real and simulated) for any unary polynomial-time query bound `Q`. -/
theorem exists_actChalBindZKBound (cfg : WordActConfig)
    {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    ∃ zkBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => zkBound p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      (∀ n ck cid m r, cid < Q n → r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (encProd encNat encBits (cid, cfg.com.eval n ck (encActComMsg m) r)).length ≤
          zkBound n (ck.length + (encActZKQuery (SecretOpeningZKQuery.commit
            (Stmt := ActZKStmt wordActCarriers) (AuxWit := ActZKAux wordActCarriers) m)).length)) ∧
      (∀ n ck useSim handles stmt aux zk, zk.length ≤ Q n → ActZKListOk cfg n zk →
        ∀ res ∈ (ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
          (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim
          (.prove handles stmt aux) zk)).support,
          (encSilentOption encActZKProof res.1).length ≤
            zkBound n (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
              (Msg := ActComMsg (List Bool) (List Bool)) handles stmt aux)).length)) := by
  obtain ⟨rc, rd, hrc⟩ := cfg.com.openSample_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hrc
  obtain ⟨ec, ed, hec⟩ := cfg.com.eval_polyTime.polyBounded_length.exists_le
  simp only [Unlinkability.encSecWordTriple, encUnary_apply, List.length_replicate, encBits_apply,
    length_encProd] at hec
  obtain ⟨nc, nd, hnc⟩ := cfg.nfSecretGen_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hnc
  obtain ⟨mc, md, hmc⟩ := cfg.maxCredit_polyTime.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate] at hmc
  obtain ⟨ipc, ipd, hip⟩ := cfg.issueSys.prove_ppt.length_le
  simp only [Unlinkability.encSecWordTriple, encUnary_apply, List.length_replicate, encBits_apply,
    length_encProd] at hip
  obtain ⟨isc, isd, his⟩ := cfg.issueSys.simulate_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply, length_encProd] at his
  obtain ⟨spc, spd, hsp⟩ := cfg.spendSys.prove_ppt.length_le
  simp only [Unlinkability.encSecWordTriple, encUnary_apply, List.length_replicate, encBits_apply,
    length_encProd] at hsp
  obtain ⟨ssc, ssd, hss⟩ := cfg.spendSys.simulate_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply, length_encProd] at hss
  let rCap (n : ℕ) : ℕ := rc * (n + 1) ^ rd
  let nfCap (n : ℕ) : ℕ := nc * (n + 1) ^ nd
  let maxC (n : ℕ) : ℕ := mc * (n + 1) ^ md
  let witCap (n w : ℕ) : ℕ := 8 * nfCap n + 8 * maxC n + 8 * rCap n + 4 * w + 32
  let zkBound (n w : ℕ) : ℕ :=
    2 * Q n + 1 +
    ec * (4 * n + 4 * w + 4 * rCap n + 16) ^ ed +
    ipc * (4 * n + 4 * w + 4 * witCap n w + 16) ^ ipd +
    isc * (4 * n + 4 * w + 16) ^ isd +
    spc * (4 * n + 4 * w + 4 * witCap n w + 16) ^ spd +
    ssc * (4 * n + 4 * w + 16) ^ ssd + 8
  have hf1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst _ _
  have hf2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have h1p1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hf1 (ComputableInPolyTime.const 1)
  have hrPoly : ComputableInPolyTime (fun p : ℕ × ℕ => rCap p.1)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const rc)
      ((ComputableInPolyTime.unary_pow rd).comp h1p1)
  have hnfPoly : ComputableInPolyTime (fun p : ℕ × ℕ => nfCap p.1)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const nc)
      ((ComputableInPolyTime.unary_pow nd).comp h1p1)
  have hmcPoly : ComputableInPolyTime (fun p : ℕ × ℕ => maxC p.1)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const mc)
      ((ComputableInPolyTime.unary_pow md).comp h1p1)
  have hwitPoly : ComputableInPolyTime (fun p : ℕ × ℕ => witCap p.1 p.2)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) hnfPoly)
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) hmcPoly))
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) hrPoly))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hf2))
      (ComputableInPolyTime.const 32)
  have hQPoly : ComputableInPolyTime (fun p : ℕ × ℕ => Q p.1)
      (encProd encUnary encUnary) encUnary := hQ.comp hf1
  have h4p12 : ComputableInPolyTime (fun p : ℕ × ℕ => 4 * p.1 + 4 * p.2)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hf1)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hf2)
  have hbase : ComputableInPolyTime (fun p : ℕ × ℕ => 4 * p.1 + 4 * p.2 + 16)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add' h4p12 (ComputableInPolyTime.const 16)
  have hbaseR : ComputableInPolyTime (fun p : ℕ × ℕ => 4 * p.1 + 4 * p.2 + 4 * rCap p.1 + 16)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' h4p12
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hrPoly))
      (ComputableInPolyTime.const 16)
  have hbaseW : ComputableInPolyTime
      (fun p : ℕ × ℕ => 4 * p.1 + 4 * p.2 + 4 * witCap p.1 p.2 + 16)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' h4p12
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hwitPoly))
      (ComputableInPolyTime.const 16)
  have ht0 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * Q p.1 + 1)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hQPoly)
      (ComputableInPolyTime.const 1)
  have ht1 : ComputableInPolyTime
      (fun p : ℕ × ℕ => ec * (4 * p.1 + 4 * p.2 + 4 * rCap p.1 + 16) ^ ed)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const ec)
      ((ComputableInPolyTime.unary_pow ed).comp hbaseR)
  have ht2 : ComputableInPolyTime
      (fun p : ℕ × ℕ => ipc * (4 * p.1 + 4 * p.2 + 4 * witCap p.1 p.2 + 16) ^ ipd)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const ipc)
      ((ComputableInPolyTime.unary_pow ipd).comp hbaseW)
  have ht3 : ComputableInPolyTime (fun p : ℕ × ℕ => isc * (4 * p.1 + 4 * p.2 + 16) ^ isd)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const isc)
      ((ComputableInPolyTime.unary_pow isd).comp hbase)
  have ht4 : ComputableInPolyTime
      (fun p : ℕ × ℕ => spc * (4 * p.1 + 4 * p.2 + 4 * witCap p.1 p.2 + 16) ^ spd)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const spc)
      ((ComputableInPolyTime.unary_pow spd).comp hbaseW)
  have ht5 : ComputableInPolyTime (fun p : ℕ × ℕ => ssc * (4 * p.1 + 4 * p.2 + 16) ^ ssd)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const ssc)
      ((ComputableInPolyTime.unary_pow ssd).comp hbase)
  have hzkPoly : ComputableInPolyTime (fun p : ℕ × ℕ => zkBound p.1 p.2)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_add' ht0 ht1) ht2) ht3) ht4) ht5)
      (ComputableInPolyTime.const 8)
  refine ⟨zkBound, hzkPoly, ?_, ?_⟩
  · intro n ck cid m r hcid hr
    have hcidLen : (encNat cid).length ≤ Q n :=
      length_encNat_le_of_lt_two_pow (hcid.trans Nat.lt_two_pow_self)
    have hrL : r.length ≤ rCap n := hrc n r hr
    have hmL : (encActComMsg m).length ≤
        (encActZKQuery (SecretOpeningZKQuery.commit (Stmt := ActZKStmt wordActCarriers)
          (AuxWit := ActZKAux wordActCarriers) m)).length := by
      change (encActComMsg m).length ≤
        (encSum encActComMsg
          (encProd (encList encNat) (encProd encActZKStmt encActZKAux)) (.inl m)).length
      enc_len
    have hbaseLe :
        2 * n + 1 + (2 * ck.length + 1 + (2 * (encActComMsg m).length + 1 + r.length)) + 1 ≤
          4 * n + 4 * (ck.length + (encActZKQuery (SecretOpeningZKQuery.commit
            (Stmt := ActZKStmt wordActCarriers) (AuxWit := ActZKAux wordActCarriers) m)).length) +
          4 * rCap n + 16 := by omega
    have hev := (hec (n, ck, encActComMsg m, r)).trans
      (Nat.mul_le_mul_left ec (Nat.pow_le_pow_left hbaseLe ed))
    dsimp only at hev
    dsimp only [zkBound]
    enc_len
  · intro n ck useSim handles stmt aux zk _ hzk res hres
    dsimp only [secretOpeningZKOracle] at hres
    cases hmk : (handles.mapM fun cid => zk[cid]?).bind (fun entries => actMkWit entries aux) with
    | none =>
      rw [hmk] at hres; supp_cases hres
      simp [encSilentOption_none]
    | some wit =>
      rw [hmk] at hres; dsimp only at hres
      by_cases hrel : (actCombinedSys (cfg.toTyped n ck)).rel stmt wit
      · rw [ite_eq_left hrel] at hres
        have hstmtL : (encActZKStmt stmt).length ≤
            (encActZKQuery (SecretOpeningZKQuery.prove (Msg := ActComMsg (List Bool) (List Bool))
              handles stmt aux)).length := by
          change (encActZKStmt stmt).length ≤
            (encSum encActComMsg
              (encProd (encList encNat) (encProd encActZKStmt encActZKAux))
              (.inr (handles, stmt, aux))).length
          enc_len
        have hauxL : (encActZKAux aux).length ≤
            (encActZKQuery (SecretOpeningZKQuery.prove (Msg := ActComMsg (List Bool) (List Bool))
              handles stmt aux)).length := by
          change (encActZKAux aux).length ≤
            (encSum encActComMsg
              (encProd (encList encNat) (encProd encActZKStmt encActZKAux))
              (.inr (handles, stmt, aux))).length
          enc_len
        have hmemEntries : ∀ (hs : List ℕ) entries, (hs.mapM fun cid => zk[cid]?) = some entries →
            ∀ e ∈ entries, e ∈ zk := by
          intro hs
          induction hs with
          | nil =>
            intro entries hent e he
            simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hent
            subst hent; cases he
          | cons cid tl ih =>
            intro entries hent e he
            rw [List.mapM_cons] at hent
            cases hget : zk[cid]? with
            | none => simp [hget] at hent
            | some e0 =>
              rw [hget] at hent
              cases hrest : tl.mapM (fun cid => zk[cid]?) with
              | none => simp [hrest] at hent
              | some rest =>
                rw [hrest] at hent
                cases Option.some.inj hent
                rcases List.mem_cons.mp he with rfl | he'
                · exact List.mem_of_getElem? hget
                · exact ih rest hrest e he'
        rcases Option.bind_eq_some_iff.mp hmk with ⟨entries, hent, hact⟩
        have hmem := hmemEntries handles entries hent
        cases stmt with
        | inl istmt =>
          have histmtL : (encActIssueStmt istmt).length ≤
              (encActZKStmt (Sum.inl istmt)).length := by
            enc_len
          cases wit with
          | inr _ => exact False.elim hrel
          | inl iwit =>
            dsimp only [actCombinedSys, PresentationSystem.sum, WordActConfig.toTyped] at hres
            cases useSim with
            | true =>
              simp only [↓reduceIte, pmf_norm, PMF.map_comp, Function.comp_def,
                PMF.mem_support_map_iff] at hres
              rcases hres with ⟨pf, hpf, rfl⟩
              have hbaseLe :
                  2 * n + 1 + (2 * ck.length + 1 + (encActIssueStmt istmt).length) + 1 ≤
                    4 * n + 4 * (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
                      (Msg := ActComMsg (List Bool) (List Bool)) handles (.inl istmt)
                        aux)).length) +
                    16 := by omega
              have hpfL := (his (n, ck, encActIssueStmt istmt) pf hpf).trans
                (Nat.mul_le_mul_left isc (Nat.pow_le_pow_left hbaseLe isd))
              dsimp only [zkBound]
              rw [encSilentOption_some, List.length_cons]
              change (encSum encBits encBits (.inl pf)).length + 1 ≤ _
              enc_len
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.map_comp,
                Function.comp_def, PMF.mem_support_map_iff] at hres
              rcases hres with ⟨pf, hpf, rfl⟩
              have hiwitL : (encActIssueWit iwit).length ≤
                  witCap n (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
                    (Msg := ActComMsg (List Bool) (List Bool)) handles (.inl istmt) aux)).length) :=
                by
                cases entries with
                | nil => cases aux <;> simp [actMkWit] at hact
                | cons e0 tl =>
                  cases tl with
                  | nil =>
                    cases aux with
                    | inl u =>
                      cases u
                      simp only [actMkWit, Option.some.injEq, Sum.inl.injEq] at hact
                      subst hact
                      obtain ⟨hnf, _, hr⟩ := hzk e0 (hmem e0 (by simp))
                      have hnfL : e0.1.nfSec.length ≤ nfCap n := hnc n e0.1.nfSec hnf
                      have hrL : e0.2.length ≤ rCap n := hrc n e0.2 hr
                      dsimp only [witCap]; enc_len [encActIssueWit_apply]
                    | inr _ => simp [actMkWit] at hact
                  | cons _ tl2 =>
                    cases tl2 with
                    | nil => cases aux <;> simp [actMkWit] at hact
                    | cons _ _ => cases aux <;> simp [actMkWit] at hact
              have hbaseLe :
                  2 * n + 1 + (2 * ck.length + 1 +
                    (2 * (encActIssueStmt istmt).length + 1 + (encActIssueWit iwit).length)) + 1 ≤
                    4 * n + 4 * (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
                      (Msg := ActComMsg (List Bool) (List Bool)) handles (.inl istmt)
                        aux)).length) +
                    4 * witCap n (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
                      (Msg := ActComMsg (List Bool) (List Bool)) handles (.inl istmt)
                        aux)).length) +
                    16 := by omega
              have hpfL := (hip (n, ck, encActIssueStmt istmt, encActIssueWit iwit) pf hpf).trans
                (Nat.mul_le_mul_left ipc (Nat.pow_le_pow_left hbaseLe ipd))
              dsimp only [zkBound]
              rw [encSilentOption_some, List.length_cons]
              change (encSum encBits encBits (.inl pf)).length + 1 ≤ _
              enc_len
        | inr sstmt =>
          have hsstmtL : (encActSpendStmt sstmt).length ≤
              (encActZKStmt (Sum.inr sstmt)).length := by enc_len
          cases wit with
          | inl _ => exact False.elim hrel
          | inr swit =>
            dsimp only [actCombinedSys, PresentationSystem.sum, WordActConfig.toTyped] at hres
            cases useSim with
            | true =>
              simp only [↓reduceIte, pmf_norm, PMF.map_comp, Function.comp_def,
                PMF.mem_support_map_iff] at hres
              rcases hres with ⟨pf, hpf, rfl⟩
              have hbaseLe :
                  2 * n + 1 + (2 * ck.length + 1 + (encActSpendStmt sstmt).length) + 1 ≤
                    4 * n + 4 * (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
                      (Msg := ActComMsg (List Bool) (List Bool)) handles (.inr sstmt)
                        aux)).length) +
                    16 := by omega
              have hpfL := (hss (n, ck, encActSpendStmt sstmt) pf hpf).trans
                (Nat.mul_le_mul_left ssc (Nat.pow_le_pow_left hbaseLe ssd))
              dsimp only [zkBound]
              rw [encSilentOption_some, List.length_cons]
              change (encSum encBits encBits (.inr pf)).length + 1 ≤ _
              enc_len
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.map_comp,
                Function.comp_def, PMF.mem_support_map_iff] at hres
              rcases hres with ⟨pf, hpf, rfl⟩
              have hswitL : (encActSpendWit swit).length ≤
                  witCap n (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
                    (Msg := ActComMsg (List Bool) (List Bool)) handles (.inr sstmt) aux)).length) :=
                by
                cases entries with
                | nil => cases aux <;> simp [actMkWit] at hact
                | cons e0 tl =>
                  cases tl with
                  | nil => cases aux <;> simp [actMkWit] at hact
                  | cons e1 tl2 =>
                    cases tl2 with
                    | cons _ _ => cases aux <;> simp [actMkWit] at hact
                    | nil =>
                      cases aux with
                      | inl _ => simp [actMkWit] at hact
                      | inr saux =>
                        simp only [actMkWit, Option.some.injEq, Sum.inr.injEq] at hact
                        subst hact
                        obtain ⟨hnf0, hcr0, hr0⟩ := hzk e0 (hmem e0 (by simp))
                        obtain ⟨hnf1, hcr1, hr1⟩ := hzk e1 (hmem e1 (by simp))
                        have hnf0L : e0.1.nfSec.length ≤ nfCap n := hnc n e0.1.nfSec hnf0
                        have hnf1L : e1.1.nfSec.length ≤ nfCap n := hnc n e1.1.nfSec hnf1
                        have hcr0L : (encNat e0.1.credit).length ≤ maxC n :=
                          (length_encNat_mono hcr0).trans (hmc n)
                        have hcr1L : (encNat e1.1.credit).length ≤ maxC n :=
                          (length_encNat_mono hcr1).trans (hmc n)
                        have hr0L : e0.2.length ≤ rCap n := hrc n e0.2 hr0
                        have hr1L : e1.2.length ≤ rCap n := hrc n e1.2 hr1
                        have hsauxL : (encActSpendAux saux).length ≤
                            (encActZKAux (Sum.inr saux)).length := by enc_len
                        have hbool : (encBool saux.isInit).length ≤ 2 := by
                          cases saux.isInit <;> decide
                        have hsauxComp :
                            (encNat saux.x).length + saux.c.length + saux.s.length ≤
                              (encActSpendAux saux).length := by
                          enc_len [encActSpendAux_apply]
                        dsimp only [witCap]
                        enc_len [encActSpendWit_apply]
              have hbaseLe :
                  2 * n + 1 + (2 * ck.length + 1 +
                    (2 * (encActSpendStmt sstmt).length + 1 + (encActSpendWit swit).length)) + 1 ≤
                    4 * n + 4 * (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
                      (Msg := ActComMsg (List Bool) (List Bool)) handles (.inr sstmt)
                        aux)).length) +
                    4 * witCap n (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
                      (Msg := ActComMsg (List Bool) (List Bool)) handles (.inr sstmt)
                        aux)).length) +
                    16 := by omega
              have hpfL := (hsp (n, ck, encActSpendStmt sstmt, encActSpendWit swit) pf hpf).trans
                (Nat.mul_le_mul_left spc (Nat.pow_le_pow_left hbaseLe spd))
              dsimp only [zkBound]
              rw [encSilentOption_some, List.length_cons]
              change (encSum encBits encBits (.inr pf)).length + 1 ≤ _
              enc_len
      · rw [ite_eq_right hrel] at hres; supp_cases hres
        simp [encSilentOption_none]

end ZKDistinguisher

end Cslib.Crypto.AnonymousToken.MintPresent
