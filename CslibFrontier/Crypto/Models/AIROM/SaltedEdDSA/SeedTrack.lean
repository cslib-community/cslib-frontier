/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Positivity

/-!
# Internal Seed-Tracking Coupling for Salted EdDSA

Local helper module (not re-exported by the `SaltedEdDSA` umbrella) proving the unified
deterministic-vs-randomized nonce coupling bound `generic_bfrom_abs_sub_le` used by
`CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.NonceHiding`.

Reuses `Cslib.Crypto.AIROM.bfrom_slice_avg_le`, `bfrom_salted_adv_eq_avg`, `abs_plant_step_le`,
and `sum_evalFlag_le` (`SaltedSlice.lean`), `Cslib.Crypto.AIROM.abs_sum_mul_sub_le` (`Core.lean`),
and `Cslib.RandomOracle.interpret_prob_eq_memoize`
(`CslibFrontier/Languages/Probabilistic/RandomOracle/Probabilistic.lean`).
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

open Cslib.Probability
open scoped Probability

/-! ### Generic Unified Loops -/

/-- Generic deterministic-nonce oracle loop parameterized by `onSign` and challenge-only
`finish`. -/
@[expose] public def genericDetOracleLoop {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool) :
    ℕ → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool
  | rem, log, st => do
    let pk := sk • g
    let resp ← B ⟨a, pk, st⟩
    match onSign resp with
    | none =>
      match finish log resp with
      | .inr b => return b
      | .inl (a', R, pk', m, k) =>
        let c ← ProbOracleComp.query (.inr (a', R, pk', m))
        return k c
    | some (m, st') =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r ← ProbOracleComp.query (.inl (a, skSeed, m))
        let R := r • g
        let c ← ProbOracleComp.query (.inr (a, R, pk, m))
        let sig : EddsaSig G F := ⟨R, r + c * sk⟩
        genericDetOracleLoop g a sk skSeed B onSign finish rem' ((m, sig) :: log) (some (st', sig))

/-- Generic memoized randomized-nonce oracle loop parameterized by `onSign` and challenge-only
`finish`. -/
@[expose] public noncomputable def genericRandOracleLoop {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] [DecidableEq M]
    (g : G) (a : Salt) (sk : F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool) :
    ℕ → List (M × F) → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool
  | rem, tbl, log, st => do
    let pk := sk • g
    let resp ← B ⟨a, pk, st⟩
    match onSign resp with
    | none =>
      match finish log resp with
      | .inr b => return b
      | .inl (a', R, pk', m, k) =>
        let c ← ProbOracleComp.query (.inr (a', R, pk', m))
        return k c
    | some (m, st') =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let (r, tbl') ← ProbOracleComp.sample (lookupOrSampleNonce tbl m)
        let R := r • g
        let c ← ProbOracleComp.query (.inr (a, R, pk, m))
        let sig : EddsaSig G F := ⟨R, r + c * sk⟩
        genericRandOracleLoop g a sk B onSign finish rem' tbl' ((m, sig) :: log) (some (st', sig))

/-- Generic deterministic-nonce `BF-ROM` experiment. -/
@[expose] public noncomputable def genericDetExp {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Fintype F] [DecidableEq F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed]
    (g : G) (q : ℕ) (onSign : Resp → Option (M × State))
    (finish : Salt → F → List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp) :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let skSeed ← ProbOracleComp.sample ($ᵗ Seed)
  genericDetOracleLoop g a (sk : F) skSeed B onSign (finish a (sk : F)) q [] none

/-- Generic memoized randomized-nonce `BF-ROM` experiment. -/
@[expose] public noncomputable def genericRandExp {Salt Seed G M F State Resp : Type}
    [AddCommGroup G] [Field F] [Fintype F] [DecidableEq F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq M]
    (g : G) (q : ℕ) (onSign : Resp → Option (M × State))
    (finish : Salt → F → List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp) :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  genericRandOracleLoop g a (sk : F) B onSign (finish a (sk : F)) q [] [] none

/-! ### Nonce-Oracle Projections and `SaltedSlice` Coupling -/

section Internal

variable {Salt Seed G M F State Resp : Type}
  [AddCommGroup G] [Field F] [Fintype F] [Module F G]

private def projNonce (hC : Salt × G × G × M → F) {α : Type} :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) α →
    ProbOracleComp (fun _ : Salt × Seed × M => F) α :=
  ProbOracleComp.simulate fun
    | .inl t => ProbOracleComp.query t
    | .inr x => pure (hC x)

private def evalFinish (hC : Salt × G × G × M → F) :
    (Salt × G × G × M × (F → Bool)) ⊕ Bool → Bool
  | .inr b => b
  | .inl (a', R, pk', m, k) => k (hC (a', R, pk', m))

omit [Fintype F] in
private def blindNonceComp (g : G) (a : Salt) (sk : F)
    (hC : Salt × G × G × M → F) (hN : Salt × Seed × M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool) :
    ℕ → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      ProbOracleComp (fun _ : M => F) Bool
  | rem, log, st => do
    let resp ← ProbOracleComp.sample ((B ⟨a, sk • g, st⟩).run fun d => pure (Sum.elim hN hC d))
    match onSign resp with
    | none => return evalFinish hC (finish log resp)
    | some (m, st') =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r ← ProbOracleComp.query m
        let R := r • g
        let sig : EddsaSig G F := ⟨R, r + hC (a, R, sk • g, m) * sk⟩
        blindNonceComp g a sk hC hN B onSign finish rem' ((m, sig) :: log) (some (st', sig))

private def hitNonceLoop [DecidableEq Salt] [DecidableEq Seed]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (hC : Salt × G × G × M → F) (hN : Salt × Seed × M → F) (f : M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State)) :
    ℕ → Option (State × EddsaSig G F) → ProbComp Bool
  | rem, st =>
    evalFlag hN a skSeed false (projNonce hC (B ⟨a, sk • g, st⟩)) fun resp =>
      match onSign resp with
      | none => pure false
      | some (m, st') =>
        match rem with
        | 0 => pure false
        | rem' + 1 =>
          let R := f m • g
          hitNonceLoop g a sk skSeed hC hN f B onSign rem'
            (some (st', ⟨R, f m + hC (a, R, sk • g, m) * sk⟩))

private def detStepCont (g : G) (a : Salt) (sk : F) (skSeed : Seed) (hC : Salt × G × G × M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool)
    (rem : ℕ) (log : List (M × EddsaSig G F)) (resp : Resp) :
    ProbOracleComp (fun _ : Salt × Seed × M => F) Bool :=
  match onSign resp with
  | none => pure (evalFinish hC (finish log resp))
  | some (m, st') => match rem with
    | 0 => pure false
    | rem' + 1 => do
      let r ← ProbOracleComp.query (a, skSeed, m)
      let R := r • g
      let sig : EddsaSig G F := ⟨R, r + hC (a, R, sk • g, m) * sk⟩
      projNonce hC (genericDetOracleLoop g a sk skSeed B onSign finish rem'
        ((m, sig) :: log) (some (st', sig)))

omit [Fintype F] in
private def blindStepCont (g : G) (a : Salt) (sk : F)
    (hC : Salt × G × G × M → F) (hN : Salt × Seed × M → F) (f : M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool)
    (rem : ℕ) (log : List (M × EddsaSig G F)) (resp : Resp) :
    ProbOracleComp (fun _ : Salt × Seed × M => F) Bool :=
  match onSign resp with
  | none => pure (evalFinish hC (finish log resp))
  | some (m, st') => match rem with
    | 0 => pure false
    | rem' + 1 =>
      let R := f m • g
      let sig : EddsaSig G F := ⟨R, f m + hC (a, R, sk • g, m) * sk⟩
      ProbOracleComp.sample ((blindNonceComp g a sk hC hN B onSign finish rem'
        ((m, sig) :: log) (some (st', sig))).run fun m => pure (f m))

private def hitStepCont [DecidableEq Salt] [DecidableEq Seed]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (hC : Salt × G × G × M → F) (hN : Salt × Seed × M → F) (f : M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State)) (rem : ℕ) (resp : Resp) : ProbComp Bool :=
  match onSign resp with
  | none => pure false
  | some (m, st') => match rem with
    | 0 => pure false
    | rem' + 1 =>
      let R := f m • g
      hitNonceLoop g a sk skSeed hC hN f B onSign rem'
        (some (st', ⟨R, f m + hC (a, R, sk • g, m) * sk⟩))

omit [AddCommGroup G] [Field F] [Fintype F] [Module F G] in
private theorem run_projNonce (hC : Salt × G × G × M → F) (hN : Salt × Seed × M → F) {α : Type}
    (p : ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) α) :
    (projNonce hC p).run (fun t => pure (hN t)) = p.run (fun d => pure (Sum.elim hN hC d)) := by
  simp only [projNonce, ProbOracleComp.run_simulate]
  exact congrArg _ (funext fun | .inl _ => rfl | .inr _ => rfl)

private theorem eval_randOracleLoop_eq_eager [Fintype M] [DecidableEq M] (g : G) (a : Salt)
    (sk : F) (hC : Salt × G × G × M → F) (hN : Salt × Seed × M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool)
    (rem : ℕ) :
    ProbComp.eval ((genericRandOracleLoop g a sk B onSign finish rem [] [] none).run
      fun d => pure (Sum.elim hN hC d)) =
    (uniformOracle M F).bind fun f =>
      ProbComp.eval ((blindNonceComp g a sk hC hN B onSign finish rem [] none).run
        fun m => pure (f m)) := by
  let _ : BEq M := instBEqOfDecidableEq
  have hmem (tbl : List (M × F)) (m : M) :
      ProbComp.eval (lookupOrSampleNonce tbl m) =
        Cslib.memoize (fun _ : M => PMF.uniformOfFintype F) m tbl := by
    have hlk : (tbl.find? fun p => decide (p.1 = m)).map Prod.snd = tbl.lookup m := by
      induction tbl with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k, v⟩
        by_cases h : k = m
        · subst h; simp [List.lookup]
        · simp [List.lookup, h, show (m == k) = false from beq_false_of_ne (Ne.symm h), ih]
    simp only [lookupOrSampleNonce, Cslib.memoize]
    cases hf : tbl.find? (fun p => decide (p.1 = m))
    · simp [← hlk, hf]; rfl
    · simp [← hlk, hf]
  have hloop : ∀ r tbl log st,
      ProbComp.eval ((genericRandOracleLoop g a sk B onSign finish r tbl log st).run
        fun d => pure (Sum.elim hN hC d)) =
      (ProbOracleComp.runWith (Cslib.memoize fun _ : M => PMF.uniformOfFintype F)
        (blindNonceComp g a sk hC hN B onSign finish r log st) tbl).map Prod.fst := by
    intro r
    induction r with
    | zero =>
      intro tbl log st
      rw [genericRandOracleLoop, blindNonceComp]
      simp only [ProbOracleComp.run_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbComp.eval_bind, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r' _ => ?_
      cases onSign r' with
      | none => cases finish log r' <;> simp [evalFinish]
      | some _ => simp
    | succ r ih =>
      intro tbl log st
      rw [genericRandOracleLoop, blindNonceComp]
      simp only [ProbOracleComp.run_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbComp.eval_bind, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r' _ => ?_
      cases onSign r' with
      | none => cases finish log r' <;> simp [evalFinish]
      | some _ =>
        simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
          pure_bind, ProbComp.eval_bind, hmem]
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, tbl'⟩ _ => ih tbl' _ _
  rw [hloop, ← Cslib.RandomOracle.interpret_prob_eq_memoize]
  simp_rw [PMF.pi_uniformOfFintype, ProbOracleComp.interpret_pure_eq_eval_run]
  rfl

omit [Fintype F] in
private theorem abs_det_sub_blind_le [DecidableEq Salt] [DecidableEq Seed]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (hC : Salt × G × G × M → F) (hN : Salt × Seed × M → F) (f : M → F)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (onSign : Resp → Option (M × State))
    (finish : List (M × EddsaSig G F) → Resp → (Salt × G × G × M × (F → Bool)) ⊕ Bool) :
    ∀ rem log st,
      |Pr[(genericDetOracleLoop g a sk skSeed B onSign finish rem log st).run
          fun d => pure (Sum.elim (plantOracle a skSeed hN f) hC d)] -
        Pr[(blindNonceComp g a sk hC hN B onSign finish rem log st).run fun m => pure (f m)]| ≤
      Pr[hitNonceLoop g a sk skSeed hC hN f B onSign rem st] := by
  have hstep_eq (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F)) :
      (genericDetOracleLoop g a sk skSeed B onSign finish rem log st).run
        (fun d => pure (Sum.elim (plantOracle a skSeed hN f) hC d)) =
        ((projNonce hC (B ⟨a, sk • g, st⟩)) >>=
          detStepCont g a sk skSeed hC B onSign finish rem log).run
          (fun t => pure (plantOracle a skSeed hN f t)) ∧
      (blindNonceComp g a sk hC hN B onSign finish rem log st).run (fun m => pure (f m)) =
        ((projNonce hC (B ⟨a, sk • g, st⟩)) >>=
          blindStepCont g a sk hC hN f B onSign finish rem log).run fun t => pure (hN t) := by
    refine ⟨?_, ?_⟩
    · rw [genericDetOracleLoop, ProbOracleComp.run_bind, ProbOracleComp.run_bind, run_projNonce]
      refine congrArg (Bind.bind _) (funext fun resp => ?_)
      dsimp only [detStepCont]
      cases onSign resp with
      | none => cases finish log resp <;>
          simp [evalFinish, ProbOracleComp.run_query, ProbOracleComp.run_pure]
      | some _ => cases rem <;> simp [ProbOracleComp.run_bind, ProbOracleComp.run_query,
          ProbOracleComp.run_pure, run_projNonce]
    · rw [blindNonceComp, ProbOracleComp.run_bind, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, run_projNonce]
      refine congrArg (Bind.bind _) (funext fun resp => ?_)
      dsimp only [blindStepCont]
      cases onSign resp with
      | none => simp [ProbOracleComp.run_pure]
      | some _ => cases rem <;> simp [ProbOracleComp.run_bind, ProbOracleComp.run_query,
          ProbOracleComp.run_pure, ProbOracleComp.run_sample]
  intro rem
  induction rem with
  | zero =>
    intro log st
    rw [(hstep_eq 0 log st).1, (hstep_eq 0 log st).2, hitNonceLoop]
    refine abs_plant_step_le hN f a skSeed _ _ _ fun resp => ?_
    dsimp only [detStepCont, blindStepCont, hitStepCont]
    cases onSign resp <;> simp [ProbOracleComp.run_pure]
  | succ rem ih =>
    intro log st
    rw [(hstep_eq (rem + 1) log st).1, (hstep_eq (rem + 1) log st).2, hitNonceLoop]
    refine abs_plant_step_le hN f a skSeed _ _ _ fun resp => ?_
    dsimp only [detStepCont, blindStepCont, hitStepCont]
    cases onSign resp with
    | none => simp [ProbOracleComp.run_pure]
    | some p =>
      rcases p with ⟨m, st'⟩
      dsimp only
      rw [ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind,
        show plantOracle a skSeed hN f (a, skSeed, m) = f m by simp [plantOracle],
        run_projNonce, ProbOracleComp.run_sample]
      exact ih _ _

omit [Fintype F] in
private theorem sum_hitNonceLoop_le [Fintype Seed] [DecidableEq Salt] [DecidableEq Seed]
    {T : ℕ} (g : G) (a : Salt) (sk : F)
    (hC : Salt × G × G × M → F) (hN : Salt × Seed × M → F) (f : M → F)
    {B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp}
    (hB : ∀ c, (B c).IsQueryBounded T) (onSign : Resp → Option (M × State)) :
    ∀ rem st, ∑ skSeed : Seed, Pr[hitNonceLoop g a sk skSeed hC hN f B onSign rem st] ≤
      (((rem + 1) * T : ℕ) : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro st
    conv_lhs => enter [2, skSeed]; rw [hitNonceLoop]
    have hq : (projNonce hC (B ⟨a, sk • g, st⟩)).IsQueryBounded T :=
      (hB _).simulate fun | .inl t => .query t | .inr _ => .pure _ 1
    refine (sum_evalFlag_le hN a hq _ (C := 0) fun resp => ?_).trans_eq (by simp)
    cases onSign resp <;> simp
  | succ rem ih =>
    intro st
    conv_lhs => enter [2, skSeed]; rw [hitNonceLoop]
    have hq : (projNonce hC (B ⟨a, sk • g, st⟩)).IsQueryBounded T :=
      (hB _).simulate fun | .inl t => .query t | .inr _ => .pure _ 1
    refine (sum_evalFlag_le hN a hq _ (C := (((rem + 1) * T : ℕ) : ℝ)) fun resp => ?_).trans_eq
      (by push_cast; ring)
    cases onSign resp with
    | none =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | some _ => exact ih _

omit [AddCommGroup G] [Field F] [Module F G] in
private theorem toPMF_split_sum {P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [Nonempty F]
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P) :
    let fixedN : Finset (Salt × Seed × M) :=
      open scoped Classical in Finset.univ.filter fun t => Sum.inl t ∈ O.fixed
    let O_nonce : BitFixingOracle (Salt × Seed × M) F fixedN.card :=
      ⟨fixedN, le_rfl, fun t => O.vals (.inl t)⟩
    let pC : Salt × G × G × M → PMF F := fun x =>
      open scoped Classical in
      if Sum.inr x ∈ O.fixed then PMF.pure (O.vals (.inr x)) else PMF.uniformOfFintype F
    O.toPMF = (Probability.PMF.pi pC).bind fun hC =>
      O_nonce.toPMF.map fun hN => Sum.elim hN hC := by
  classical
  intro fixedN O_nonce pC
  ext H
  rw [BitFixingOracle.toPMF_eq_pi, Probability.PMF.pi_apply, Fintype.prod_sum_type,
    PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (H ∘ .inr)]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (H ∘ .inl)]
    · rw [ite_eq_left (funext fun | .inl _ => rfl | .inr _ => rfl),
        BitFixingOracle.toPMF_eq_pi, Probability.PMF.pi_apply, Probability.PMF.pi_apply, mul_comm]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ => by simp [pC])
        (Finset.prod_congr rfl fun _ _ => by simp [O_nonce, fixedN])
    · exact fun _ _ hne => ite_eq_right fun h => hne (funext fun t => (congrFun h (Sum.inl t)).symm)
    · simp
  · intro _ _ hne
    rw [PMF.map_apply, tsum_fintype]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ =>
      ite_eq_right fun h => hne (funext fun x => (congrFun h (Sum.inr x)).symm))
  · simp

end Internal

/-- Unified `(P, T)`-`BF-ROM` distinguishing bound between deterministic and memoized randomized
nonces across uniform `(a, sk, skSeed)`.

Proof rationale (>100L combined across single-use private helpers: 196L total, 0 standalone >60L):
Splits `O` into its challenge coordinates `hC` and nonce coordinates `O_nonce` to preserve the
sharp `P_nonce` budget (since `SaltedSlice.bfrom_slice_avg_le` budgets against `O.fixed.card <= P`)
and bridges `Games.lean`'s list-based `lookupOrSampleNonce` to `Cslib.memoize`.
- *Route:* split `O.toPMF` via `toPMF_split_sum` and average over `hC` and `sk` with
  `abs_sum_mul_sub_le`; apply `bfrom_salted_adv_eq_avg` and `bfrom_slice_avg_le` on `O_nonce`.
- *Facts:* `abs_det_sub_blind_le` via `abs_plant_step_le`, `sum_hitNonceLoop_le` via
  `sum_evalFlag_le`, and `eval_randOracleLoop_eq_eager` via `interpret_prob_eq_memoize`.
- *Tactics:* `PMF.bind_comm`, `ProbOracleComp.run_simulate`, and induction on remaining queries. -/
public theorem generic_bfrom_abs_sub_le {Salt Seed G M F State Resp : Type} {P q T : ℕ}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]
    (g : G) (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaChallenge Salt G F State →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp)
    (hB : ∀ c, (B c).IsQueryBounded T)
    (onSign : Resp → Option (M × State))
    (finish : Salt → F → List (M × EddsaSig G F) → Resp →
      (Salt × G × G × M × (F → Bool)) ⊕ Bool) :
    (Game.advantage
      (bfromGame O (genericDetExp g q onSign finish) B)
      (bfromGame O (genericRandExp g q onSign finish) B) : ℝ) ≤
      ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  classical
  let fixedN : Finset (Salt × Seed × M) := Finset.univ.filter fun t => Sum.inl t ∈ O.fixed
  let O_nonce : BitFixingOracle (Salt × Seed × M) F fixedN.card :=
    ⟨fixedN, le_rfl, fun t => O.vals (.inl t)⟩
  let pC : Salt × G × G × M → PMF F := fun x =>
    if Sum.inr x ∈ O.fixed then PMF.pure (O.vals (.inr x)) else PMF.uniformOfFintype F
  have hcard : fixedN.card = (O.fixed.filter fun d => d.isLeft = true).card :=
    Finset.card_bij (fun t _ => .inl t) (fun _ ht => by simpa [fixedN] using ht)
      (fun _ _ _ _ h => Sum.inl.inj h)
      (fun | .inl t, hd => ⟨t, by simpa [fixedN] using hd, rfl⟩ | .inr _, hd => by simp at hd)
  have hrew (D : (EddsaDomain Salt Seed G M → F) → PMF Bool) :
      ((O.toPMF.bind D) true).toReal = ∑ hC, (Probability.PMF.pi pC hC).toReal *
        ((O_nonce.toPMF.bind fun hN => D (Sum.elim hN hC)) true).toReal := by
    rw [toPMF_split_sum O, PMF.bind_bind, Probability.PMF.bind_apply_toReal]
    exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (by congr 2; exact PMF.bind_map ..)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfromGame, bfromGame, evalAgainstOracle, evalAgainstOracle, hrew, hrew]
  refine (abs_sum_mul_sub_le _ _ _ fun _ => ENNReal.toReal_nonneg).trans <|
    (Finset.sum_le_sum fun hC _ => mul_le_mul_of_nonneg_left (show _ ≤
      (fixedN.card : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) from ?_)
      ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul, hcard])
  simp_rw [genericDetExp, genericRandExp, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform,
    PMF.bind_comm (PMF.uniformOfFintype Salt) (PMF.uniformOfFintype Fˣ)]
  rw [PMF.bind_comm O_nonce.toPMF, PMF.bind_comm O_nonce.toPMF,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  refine (abs_sum_mul_sub_le _ _ _ fun _ => ENNReal.toReal_nonneg).trans <|
    (Finset.sum_le_sum fun sk _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  let dL a s := genericDetOracleLoop g a (sk : F) s B onSign (finish a (sk : F)) q [] none
  let rL a := genericRandOracleLoop g a (sk : F) B onSign (finish a (sk : F)) q [] [] none
  refine (le_of_eq (show _ = (Game.advantage
      (evalAgainstOracle O_nonce.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
        ProbOracleComp.sample ($ᵗ Seed) >>= fun s => projNonce hC (dL a s)))
      (evalAgainstOracle O_nonce.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
        projNonce hC (rL a))) : ℝ) by
    simp only [Game.coe_advantage, Game.coe_succProbability, evalAgainstOracle,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, run_projNonce, dL, rL])).trans ?_
  rw [bfrom_salted_adv_eq_avg O_nonce]
  simpa only [add_zero, run_projNonce, dL, rL] using bfrom_slice_avg_le O_nonce
    (fun a s hN => Pr[(dL a s).run fun d => pure (Sum.elim hN hC d)])
    (fun a hN f => Pr[(blindNonceComp g a (sk : F) hC hN B onSign (finish a (sk : F)) q []
      none).run fun m => pure (f m)])
    (fun a s hN f => Pr[hitNonceLoop g a (sk : F) s hC hN f B onSign q none])
    (fun a hN => Pr[(rL a).run fun d => pure (Sum.elim hN hC d)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a s hN f =>
      abs_det_sub_blind_le g a (sk : F) s hC hN f B onSign (finish a (sk : F)) q [] none)
    (fun a hN f => sum_hitNonceLoop_le g a (sk : F) hC hN f hB onSign q none)
    (err := 0) (fun a hN => by
      have hEq := congrArg (fun ν => (ν true).toReal)
        (eval_randOracleLoop_eq_eager g a (sk : F) hC hN B onSign (finish a (sk : F)) q)
      rw [hEq, Probability.PMF.bind_apply_toReal, sub_self, abs_zero])

end Cslib.Crypto.AIROM.SaltedEdDSA
