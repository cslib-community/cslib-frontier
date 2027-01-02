/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.LazyTable
import CslibFrontier.Probability.PMF.Uniform

/-!
# Flagged Real and Simulated Loops for Salted FROST

Defines the flagged real salted FROST execution `frostRealBadLoop` on salt `a` and the
trapdoor-free flagged simulated loop `frostSimBadLoop`, which uses only the Feldman commitment
vector `C` and the corrupt shares `cs` (never the secret key `sk`). Both return
`(win and not bad, bad)`, where `bad` flags a signing session whose binding-factor or challenge
inputs were already cached on salt `a`. Resampling the honest nonces as `z - e * rho - c * lam * vk`
shows that the two loops have the same law.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.frostRealBadLoop`, `frostSimBadLoop`: flagged loops.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.realLoop_le_realBadLoop`: the real loop wins at most
  as often as the flagged loop wins or flags.
* `Cslib.Crypto.AIROM.SaltedFROST.Internal.realBadLoop_eq_simBadLoop`: exact Real-to-Sim equality.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST.Internal

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal ENNReal

section RealSim

variable {F Party G Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-! ### Flagged Real and Simulated Loops -/

/-- Real execution with sticky `bad` flag, returning `(win and not bad, bad)`. -/
@[expose] public noncomputable def frostRealBadLoop
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (sk : F)
    (r : Shamir.Randomness params) (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (parties : List Party)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    ℕ → List M → Option (FrostSignReply Party G F State) → FrostTable Party G M F →
      PMF (Bool × Bool)
  | rem, log, reply, tbl =>
    let C := Shamir.Feldman.commit params g r sk
    let cs : I → F := fun i => Shamir.share params r sk i.val
    (ProbOracleComp.runWith (lazyRealHandler a H0) (Badv ⟨C, cs, a, reply⟩) tbl).bind
      fun (resp, tbl1) =>
        match resp with
        | .forge m sig =>
          (lazyRealHandler a H0 (a, .sig (sk • g) sig.R m) tbl1).bind fun (c, _) =>
            PMF.pure (decide (m ∉ log ∧ sig.salt = a ∧ sig.z • g = sig.R + c • (sk • g)), false)
        | .sign quorum m corruptCommits nextState =>
          match rem with
          | 0 => PMF.pure (false, false)
          | rem' + 1 =>
            if params.threshold + 1 ≤ quorum.card then
              (PMF.uniformOfFintype (Party → NoncePair F)).bind fun nonces =>
                let honestC := fun i => commitNonces g (nonces i)
                let commits := mergeCommits I honestC corruptCommits
                let B := toCommitList quorum commits
                (ProbOracleComp.runWith (lazyRealHandler a H0)
                    (queryRhoList a m B quorum parties) tbl1).bind fun (rho, tbl2) =>
                  let R := groupCommit quorum commits rho
                  if sessionBad tbl1 quorum (sk • g) m B R then
                    PMF.pure (false, true)
                  else
                    (lazyRealHandler a H0 (a, .sig (sk • g) R m) tbl2).bind fun (c, tbl3) =>
                      let shares := fun i =>
                        partialSign (nonces i) (rho i) (shamirWeight params quorum i)
                          (Shamir.share params r sk i) c
                      let rep : FrostSignReply Party G F State :=
                        { state := nextState
                          honestCommits := fun i =>
                            if i ∈ quorum ∧ i ∉ I then some (honestC i) else none
                          honestShares := fun i =>
                            if i ∈ quorum ∧ i ∉ I then some (shares i) else none }
                      frostRealBadLoop params I g sk r a H0 parties Badv rem' (m :: log)
                        (some rep) tbl3
            else
              PMF.pure (false, false)

/-- Trapdoor-free simulated `EUF-CMA` loop returning `(win and not bad, bad)`. -/
@[expose] public noncomputable def frostSimBadLoop
    (params : Shamir.Params F Party) (I : Finset Party) (g pk : G)
    (C : Fin (params.threshold + 1) → G) (cs : I → F) (a : Salt)
    (H0 : Salt × FrostROInput Party G M → F)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    ℕ → List M → Option (FrostSignReply Party G F State) → FrostTable Party G M F →
      PMF (Bool × Bool)
  | rem, log, reply, tbl =>
    (ProbOracleComp.runWith (lazyRealHandler a H0) (Badv ⟨C, cs, a, reply⟩) tbl).bind
      fun (resp, tbl1) =>
        match resp with
        | .forge m sig =>
          (lazyRealHandler a H0 (a, .sig pk sig.R m) tbl1).bind fun (c, _) =>
            PMF.pure (decide (m ∉ log ∧ sig.salt = a ∧ sig.z • g = sig.R + c • pk), false)
        | .sign quorum m corruptCommits nextState =>
          match rem with
          | 0 => PMF.pure (false, false)
          | rem' + 1 =>
            if params.threshold + 1 ≤ quorum.card then
              (PMF.uniformOfFintype F).bind fun c =>
                (PMF.uniformOfFintype (Party → F)).bind fun rho =>
                  (PMF.uniformOfFintype (Party → F)).bind fun e =>
                    (PMF.uniformOfFintype (Party → F)).bind fun z =>
                      let vk := fun i => Shamir.Feldman.evalCommit C (params.point i)
                      let honestC := fun i =>
                        ⟨z i • g - rho i • (e i • g) - (c * shamirWeight params quorum i) • vk i,
                          e i • g⟩
                      let commits := mergeCommits I honestC corruptCommits
                      let B := toCommitList quorum commits
                      let R := groupCommit quorum commits rho
                      if sessionBad tbl1 quorum pk m B R then
                        PMF.pure (false, true)
                      else
                        let tbl3 := writeSession tbl1 quorum pk m B R rho c
                        let rep : FrostSignReply Party G F State :=
                          { state := nextState
                            honestCommits := fun i =>
                              if i ∈ quorum ∧ i ∉ I then some (honestC i) else none
                            honestShares := fun i =>
                              if i ∈ quorum ∧ i ∉ I then some (z i) else none }
                        frostSimBadLoop params I g pk C cs a H0 Badv rem' (m :: log)
                          (some rep) tbl3
            else
              PMF.pure (false, false)

omit [DecidableEq F] [Fintype G] [Fintype Salt] [Nonempty Salt] [Fintype M] in
/-- The real loop wins at most as often as the flagged real loop wins unflagged or flags. -/
public theorem realLoop_le_realBadLoop
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (sk : F)
    (r : Shamir.Randomness params) (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (parties : List Party)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    ∀ (rem : ℕ) (log : List M) (reply : Option (FrostSignReply Party G F State))
      (tbl : FrostTable Party G M F),
      ((ProbOracleComp.runWith (lazyRealHandler a H0)
          (frostLoop params I g sk r a parties Badv rem log reply) tbl).map Prod.fst) true ≤
        frostRealBadLoop params I g sk r a H0 parties Badv rem log reply tbl (true, false) +
          frostRealBadLoop params I g sk r a H0 parties Badv rem log reply tbl (false, true)
  | rem, log, reply, tbl => by
    rw [frostLoop, frostRealBadLoop, ProbOracleComp.runWith_bind, PMF.map_bind,
      PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun (resp, tbl1) => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | forge m sig =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.bind_apply,
        PMF.pure_apply, ← tsum_add]
      refine tsum_le_tsum fun (c, _) => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases hd : m ∉ log ∧ sig.salt = a ∧ sig.z • g = sig.R + c • (sk • g)
      · simp [hd]
      · simp [hd]
    | sign quorum m corruptCommits nextState =>
      cases rem with
      | zero => simp [ProbOracleComp.runWith_pure]
      | succ rem' =>
        by_cases hauth : params.threshold + 1 ≤ quorum.card
        · simp only [hauth, ↓reduceIte, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, ProbComp.eval_uniform, PMF.map_bind, PMF.bind_map,
            Function.comp_def, PMF.bind_apply, ← tsum_add]
          refine tsum_le_tsum fun nonces => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← tsum_add]
          refine tsum_le_tsum fun (rho, tbl2) => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          by_cases hbad : sessionBad tbl1 quorum (sk • g) m
              (toCommitList quorum
                (mergeCommits I (fun i => commitNonces g (nonces i)) corruptCommits))
              (groupCommit quorum
                (mergeCommits I (fun i => commitNonces g (nonces i)) corruptCommits) rho) = true
          · simp only [hbad, ↓reduceIte, PMF.pure_apply, Prod.mk.injEq, Bool.true_eq_false,
              false_and, zero_add]
            rw [← PMF.bind_apply]
            exact PMF.coe_le_one _ _
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_query,
              PMF.bind_apply, ← tsum_add]
            refine tsum_le_tsum fun (c, tbl3) => ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left
              (realLoop_le_realBadLoop params I g sk r a H0 parties Badv rem' (m :: log) _ tbl3)
              zero_le
        · simp [hauth, ProbOracleComp.runWith_pure]

/-- Programming the challenge on top of the fresh binding-factor table is `writeSession`. -/
private theorem update_rhoTable_eq_writeSession {Party G M F : Type} [Fintype Party]
    [DecidableEq Party] [DecidableEq G] [DecidableEq M] (tbl1 : FrostTable Party G M F)
    (parties : List Party) (hp_mem : ∀ i, i ∈ parties) (quorum : Finset Party) (pk : G) (m : M)
    (B : CommitList Party G) (R : G) (rho : Party → F) (c : F) :
    Function.update (fun x : FrostROInput Party G M => match x with
      | .rho i m' B' => if i ∈ parties ∧ i ∈ quorum ∧ m' = m ∧ B' = B then some (rho i) else tbl1 x
      | .sig _ _ _ => tbl1 x) (.sig pk R m) (some c) = writeSession tbl1 quorum pk m B R rho c := by
  funext x
  cases x with
  | rho i m' B' => simp [writeSession, hp_mem i]
  | sig pk' R' m' =>
    by_cases h : pk' = pk ∧ R' = R ∧ m' = m
    · rcases h with ⟨rfl, rfl, rfl⟩
      simp [writeSession]
    · simp [writeSession, h]

/-- Split a nonce-pair vector into its hiding and binding components. -/
private def noncePairEquiv {Party F : Type} :
    ((Party → F) × (Party → F)) ≃ (Party → NoncePair F) where
  toFun := fun (d, e) i => ⟨d i, e i⟩
  invFun := fun np => (fun i => (np i).d, fun i => (np i).e)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Shifting the hiding nonce by the signature equation recovers the honest commitment pair. -/
private theorem shift_commit_eq {F G : Type} [Field F] [AddCommGroup G] [Module F G] (g : G)
    (d e rho lam share c : F) :
    (⟨(d + (e * rho + lam * share * c)) • g - rho • (e • g) - (c * lam) • (share • g), e • g⟩ :
      CommitPair G) = commitNonces g ⟨d, e⟩ := by
  ext
  · simp only [commitNonces, add_smul, mul_comm e rho, mul_smul,
      show lam * share * c = c * lam * share by ring]
    abel
  · rfl

omit [DecidableEq F] [Fintype G] [Fintype Salt] [Nonempty Salt] [Fintype M] in
private theorem realSession_eq_writeSession
    (I : Finset Party) (g : G) (sk : F)
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (parties : List Party) (hp_nodup : parties.Nodup) (hp_mem : ∀ i, i ∈ parties)
    (quorum : Finset Party) (m : M) (corruptCommits : Party → CommitPair G)
    (tbl1 : FrostTable Party G M F) (d e : Party → F)
    (cont : (Party → F) → F → FrostTable Party G M F → PMF (Bool × Bool)) :
    let honestC := fun i => commitNonces g ⟨d i, e i⟩
    let commits := mergeCommits I honestC corruptCommits
    let B := toCommitList quorum commits
    (ProbOracleComp.runWith (lazyRealHandler a H0)
        (queryRhoList a m B quorum parties) tbl1).bind (fun (rho, tbl2) =>
      if sessionBad tbl1 quorum (sk • g) m B (groupCommit quorum commits rho) then
        PMF.pure (false, true)
      else
        (lazyRealHandler a H0 (a, .sig (sk • g) (groupCommit quorum commits rho) m) tbl2).bind
          fun (c, tbl3) => cont rho c tbl3) =
    (PMF.uniformOfFintype (Party → F)).bind fun rho =>
    (PMF.uniformOfFintype F).bind fun c =>
      let R := groupCommit quorum commits rho
      if sessionBad tbl1 quorum (sk • g) m B R then PMF.pure (false, true)
      else cont (fun i => if i ∈ quorum then rho i else 0) c
        (writeSession tbl1 quorum (sk • g) m B R rho c) := by
  intro honestC commits B
  by_cases hrhoBad : ∃ i ∈ quorum, (tbl1 (.rho i m B)).isSome = true
  · have hsBad : ∀ rho : Party → F,
        sessionBad tbl1 quorum (sk • g) m B (groupCommit quorum commits rho) = true :=
      fun _ => by simp [sessionBad, hrhoBad]
    simp only [hsBad, ↓reduceIte, PMF.bind_const]
  · have hfresh : ∀ i ∈ parties, i ∈ quorum → tbl1 (.rho i m B) = none := fun i _ hi =>
      Option.not_isSome_iff_eq_none.mp fun hs => hrhoBad ⟨i, hi, hs⟩
    rw [runWith_lazyQueryRho_fresh a H0 m B quorum parties hp_nodup tbl1 hfresh, PMF.bind_map]
    refine congrArg _ (funext fun rho => ?_)
    have hrhoEq : (fun i => if i ∈ parties ∧ i ∈ quorum then rho i else 0) =
        (fun i => if i ∈ quorum then rho i else 0) :=
      funext fun i => by simp [hp_mem i]
    have hReq : groupCommit quorum commits (fun i => if i ∈ quorum then rho i else 0) =
        groupCommit quorum commits rho :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    dsimp only [Function.comp_def]
    rw [hrhoEq, hReq]
    by_cases hs : sessionBad tbl1 quorum (sk • g) m B (groupCommit quorum commits rho) = true
    · simp [hs]
    · have hsf : sessionBad tbl1 quorum (sk • g) m B (groupCommit quorum commits rho) = false :=
        Bool.eq_false_iff.mpr hs
      have hsigNone : tbl1 (.sig (sk • g) (groupCommit quorum commits rho) m) = none := by
        simp only [sessionBad, Bool.or_eq_false_iff] at hsf
        exact Option.not_isSome_iff_eq_none.mp (by simp [hsf.2])
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, lazyRealHandler, PMF.bind_map,
        Function.comp_def, hsigNone]
      refine congrArg _ (funext fun c => ?_)
      exact congrArg (cont _ c) (update_rhoTable_eq_writeSession tbl1 parties hp_mem quorum
        (sk • g) m B _ rho c)

private theorem bind_quad_swap {A B C D α : Type}
    (μA : PMF A) (μB : PMF B) (μC : PMF C) (μD : PMF D)
    (f : A → B → C → D → PMF α) :
    (μA.bind fun a => μB.bind fun b => μC.bind fun c => μD.bind fun d => f a b c d) =
    (μD.bind fun d => μC.bind fun c => μB.bind fun b => μA.bind fun a => f a b c d) := by
  simp_rw [PMF.bind_comm μC μD]
  refine (congrArg _ (funext fun a =>
    (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun d => PMF.bind_comm _ _ _)))).trans ?_
  refine (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun d => ?_))
  refine (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun c => ?_))
  exact PMF.bind_comm _ _ _

omit [DecidableEq F] [Fintype G] [Fintype Salt] [Nonempty Salt] [Fintype M] in
/-- **Exact Real-to-Sim equality**: the flagged real loop and the trapdoor-free flagged simulated
loop have the same law. -/
public theorem realBadLoop_eq_simBadLoop
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (sk : F)
    (r : Shamir.Randomness params) (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (parties : List Party) (hp_nodup : parties.Nodup) (hp_mem : ∀ i, i ∈ parties)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    ∀ (rem : ℕ) (log : List M) (reply : Option (FrostSignReply Party G F State))
      (tbl : FrostTable Party G M F),
      frostRealBadLoop params I g sk r a H0 parties Badv rem log reply tbl =
        frostSimBadLoop params I g (sk • g) (Shamir.Feldman.commit params g r sk)
          (fun i => Shamir.share params r sk i.val) a H0 Badv rem log reply tbl
  | rem, log, reply, tbl => by
    rw [frostRealBadLoop, frostSimBadLoop]
    refine congrArg (PMF.bind _) (funext fun (resp, tbl1) => ?_)
    cases resp with
    | forge m sig => rfl
    | sign quorum m corruptCommits nextState =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        dsimp only
        by_cases hauth : params.threshold + 1 ≤ quorum.card
        · simp only [hauth, ↓reduceIte]
          let lam := fun i => shamirWeight params quorum i
          let share := fun i => Shamir.share params r sk i
          rw [← Probability.PMF.uniformOfFintype_map_equiv noncePairEquiv, PMF.bind_map,
            ← Probability.PMF.uniformOfFintype_prod]
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, noncePairEquiv,
            Equiv.coe_fn_mk]
          refine (congrArg _ (funext fun d => congrArg _ (funext fun e =>
            realSession_eq_writeSession I g sk a H0 parties hp_nodup hp_mem quorum m
              corruptCommits tbl1 d e fun rho c tbl3 =>
                frostRealBadLoop params I g sk r a H0 parties Badv rem' (m :: log)
                  (some { state := nextState
                          honestCommits := fun i =>
                            if i ∈ quorum ∧ i ∉ I then some (commitNonces g ⟨d i, e i⟩) else none
                          honestShares := fun i =>
                            if i ∈ quorum ∧ i ∉ I then
                              some (partialSign ⟨d i, e i⟩ (rho i) (lam i) (share i) c)
                            else none })
                  tbl3))).trans ?_
          rw [bind_quad_swap]
          refine congrArg _ (funext fun c => congrArg _ (funext fun rho =>
            congrArg _ (funext fun e => ?_)))
          let shift := Equiv.addRight fun i => e i * rho i + lam i * share i * c
          conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv shift, PMF.bind_map]
          refine congrArg _ (funext fun d => ?_)
          have hCi (i : Party) : (⟨shift d i • g - rho i • (e i • g) -
              (c * shamirWeight params quorum i) • Shamir.Feldman.evalCommit
                (Shamir.Feldman.commit params g r sk) (params.point i), e i • g⟩ : CommitPair G) =
              commitNonces g ⟨d i, e i⟩ := by
            rw [Shamir.Feldman.evalCommit_commit]
            exact shift_commit_eq g (d i) (e i) (rho i) (lam i) (share i) c
          have hP : (fun i => if i ∈ quorum ∧ i ∉ I then
              some (partialSign ⟨d i, e i⟩ (if i ∈ quorum then rho i else 0) (lam i) (share i) c)
              else none) =
              (fun i => if i ∈ quorum ∧ i ∉ I then some (shift d i) else none) :=
            funext fun i => by
              by_cases hi : i ∈ quorum ∧ i ∉ I
              · simp [hi, partialSign, effectiveNonce, shift, add_assoc]
              · simp [hi]
          dsimp only [Function.comp_def]
          simp only [hCi, hP]
          split_ifs
          · rfl
          · exact realBadLoop_eq_simBadLoop params I g sk r a H0 parties hp_nodup hp_mem Badv
              rem' (m :: log) _ _
        · simp [hauth]

end RealSim

end Cslib.Crypto.AIROM.SaltedFROST.Internal
