/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.TargetGame
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.InrSlice
import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Lazy `(W + W -> F)` Compilation and Pre-Sampling Couplings for Salted PEKS

Internal helper module compiling the clean-salt adaptive PEKS pairing-hitting loop into a single
`(W + W -> F)` oracle program `peksWProg` (with `Sum.inl w` for adversary `H1(a, w)` queries and
`Sum.inr w` for trapdoor queries) and proving:

* `Cslib.Crypto.AIROM.SaltedPEKS.toPMF_eq_bind_saltPlant`: clean-salt decomposition of `O.toPMF`
  into `(H0, alpha, v1, f2)`.
* `Cslib.Crypto.AIROM.SaltedPEKS.hit_saltPlant_eq_peksWProg`: exact correspondence between running
  `peksWProg` against `alpha` and the `logHandler`-logged pairing-hitting loop on `saltPlant`.
* `Cslib.Crypto.AIROM.SaltedPEKS.runWith_lazyHandler_presample`: lazy-vs-eager single-draw
  pre-sampling of the `targetIdx`-th fresh `H1` query via `LazyDraw.runWith_presample_state`.
* `Cslib.Crypto.AIROM.SaltedPEKS.runWith_lazyHandler_complete`: exact eager/lazy completion
  equivalence via `RandomOracle.answer_complete` and `ProbOracleComp.runWith_simulation`.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp Cslib.RandomOracle
open scoped Probability

/-! ### Clean-Salt Decomposition into `(H0, alpha, v1, f2)` -/

section SaltDecomp

variable {F G₁ Gₜ Salt W Tag : Type}
  [Field F] [AddCommGroup G₁] [Module F G₁]

/-- Plant the entire salt-`a` slice `(a, Sum.inl w) |-> (alpha w * g, v1 w)` and
`(a, Sum.inr t) |-> f2 t` into base oracle `H0`. -/
@[expose] public def saltPlant [DecidableEq Salt] (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (g : G₁) (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) :
    SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag
  | (a', Sum.inl w) => if a' = a then (α w • g, v1 w) else H0 (a', Sum.inl w)
  | (a', Sum.inr t) => if a' = a then f2 t else H0 (a', Sum.inr t)

private noncomputable def saltSliceEquiv {g : G₁} (hg : Function.Bijective fun k : F => k • g) :
    ((W → F) × ((W → Tag) × (Gₜ → SaltedPEKSOut G₁ Tag))) ≃
      ((W ⊕ Gₜ) → SaltedPEKSOut G₁ Tag) :=
  let eG : F ≃ G₁ := Equiv.ofBijective (fun k : F => k • g) hg
  { toFun := fun (α, v1, f2) => fun
      | Sum.inl w => (α w • g, v1 w)
      | Sum.inr t => f2 t
    invFun := fun f => (fun w => eG.symm (f (Sum.inl w)).1, fun w => (f (Sum.inl w)).2,
      fun t => f (Sum.inr t))
    left_inv := fun ⟨α, v1, f2⟩ => by
      ext w <;> simp [eG]
    right_inv := fun f => by
      funext x
      cases x with
      | inl w =>
        change (eG (eG.symm (f (Sum.inl w)).1), (f (Sum.inl w)).2) = f (Sum.inl w)
        rw [eG.apply_symm_apply]
      | inr t => rfl }

private theorem extend_eq_saltPlant [DecidableEq Salt] (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) {g : G₁}
    (hg : Function.Bijective fun k : F => k • g)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) :
    Function.extend (fun q : W ⊕ Gₜ => (a, q)) (saltSliceEquiv hg (α, v1, f2)) H0 =
      saltPlant a H0 g α v1 f2 := by
  funext ⟨a', q⟩
  by_cases ha : a' = a
  · subst ha
    have hinj : Function.Injective (fun q : W ⊕ Gₜ => (a', q)) := fun _ _ h => by simpa using h
    cases q <;> simp [saltPlant, saltSliceEquiv, hinj.extend_apply]
  · have hnot : ¬ ∃ q' : W ⊕ Gₜ, (a, q') = (a', q) := fun ⟨_, h⟩ => ha (Prod.mk.inj h).1.symm
    cases q <;> simp [saltPlant, ha, Function.extend_apply' _ _ _ hnot]

/-- Decompose `O.toPMF` on any clean salt `a not in O.fixed.image Prod.fst` into `(H0, alpha, v1,
f2)` using the bijection `k |-> k * g`. -/
public theorem toPMF_eq_bind_saltPlant [Fintype F] [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [DecidableEq Salt] [Fintype W] [DecidableEq W]
    [Fintype Tag] [Nonempty Tag] {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (a : Salt) (ha : a ∉ O.fixed.image Prod.fst)
    (k : (SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) → Game) :
    O.toPMF.bind k =
      O.toPMF.bind fun H0 =>
        (uniformOracle W F).bind fun α =>
          (uniformOracle W Tag).bind fun v1 =>
            (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
              k (saltPlant a H0 g α v1 f2) := by
  have hfree : ∀ q : W ⊕ Gₜ, (a, q) ∉ O.fixed := fun q hm =>
    ha (Finset.mem_image.mpr ⟨(a, q), hm, rfl⟩)
  have h1 := O.toPMF_bind_bind_extend (e := fun q : W ⊕ Gₜ => (a, q))
    (fun _ _ h => by simpa using h) hfree k
  rw [← h1]
  refine congrArg (O.toPMF.bind ·) (funext fun H0 => ?_)
  have h2 := (Probability.PMF.uniformOfFintype_bind_bind_equiv (saltSliceEquiv (W := W) (Gₜ := Gₜ)
    (Tag := Tag) hg) (fun f => k (Function.extend (fun q : W ⊕ Gₜ => (a, q)) f H0))).symm
  rw [uniformOracle, h2]
  refine congrArg ((uniformOracle W F).bind ·) (funext fun α => ?_)
  simp_rw [extend_eq_saltPlant a H0 hg]
  exact (Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _) _).symm

end SaltDecomp

/-! ### Compiled `(W + W -> F)` Program `peksWProg` and Eager Hit Bridge -/

section WProg

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [AddCommGroup G₁] [Module F G₁]

/-- Forward `B`'s oracle queries on salt `a` to `(W + W -> F)` (`Sum.inl w` for `H1(a, w)`),
recording `H2(a, -)` queries in `StateT (List Gt)`. -/
@[expose] public def wSimHandler [DecidableEq Salt] (g : G₁) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) :
    SaltedPEKSDomain Salt W Gₜ →
      StateT (List Gₜ) (ProbOracleComp (fun _ : W ⊕ W => F)) (SaltedPEKSOut G₁ Tag) :=
  fun (a', q) log2 =>
    if a' ≠ a then pure (H0 (a', q), log2)
    else match q with
      | Sum.inr t => pure (f2 t, t :: log2)
      | Sum.inl w => do
        let k ← ProbOracleComp.query (Sum.inl w)
        pure ((k • g, v1 w), log2)

/-- Post-challenge `(W + W -> F)` program answering allowed trapdoor queries via `Sum.inr w`. -/
@[expose] public noncomputable def peksWPostProg [DecidableEq Salt] (g pk : G₁)
    (forbid : Req → W → Bool) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (req : Req) :
    ℕ → Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)) → List Gₜ →
      ProbOracleComp (fun _ : W ⊕ W => F) (List Gₜ)
  | 0, st, log2 => do
    let (_, log2') ← (simulateState (wSimHandler g a H0 v1 f2) (B (a, pk, st))).run log2
    pure log2'
  | rem' + 1, st, log2 => do
    let (resp, log2') ← (simulateState (wSimHandler g a H0 v1 f2) (B (a, pk, st))).run log2
    match resp with
    | .guess _ => pure log2'
    | .challenge _ _ => pure log2'
    | .trapdoor w st' =>
      if forbid req w then pure log2'
      else do
        let k ← ProbOracleComp.query (Sum.inr w)
        peksWPostProg g pk forbid a H0 v1 f2 B req rem' (some (st', .inl (k • pk))) log2'

/-- Full adaptive `(W + W -> F)` program returning `(some (sel req), log2)` on a valid challenge
and `(none, log2)` otherwise. -/
@[expose] public noncomputable def peksWProg [DecidableEq Salt] [Fintype Tag] [Nonempty Tag]
    (g pk u : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ℕ → List W → Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)) → List Gₜ →
      ProbOracleComp (fun _ : W ⊕ W => F) (Option W × List Gₜ)
  | rem, wlog, st, log2 => do
    let (resp, log2') ← (simulateState (wSimHandler g a H0 v1 f2) (B (a, pk, st))).run log2
    match resp with
    | .guess _ => pure (none, log2')
    | .challenge req stStar =>
      if wlog.all (fun w => !forbid req w) then do
        let tagStar ← ProbOracleComp.sample ($ᵗ Tag)
        let log2'' ← peksWPostProg g pk forbid a H0 v1 f2 B req rem
          (some (stStar, .inr ⟨u, tagStar⟩)) log2'
        pure (some (sel req), log2'')
      else pure (none, log2')
    | .trapdoor w st' =>
      match rem with
      | 0 => pure (none, log2')
      | rem' + 1 => do
        let k ← ProbOracleComp.query (Sum.inr w)
        peksWProg g pk u forbid sel a H0 v1 f2 B rem' (w :: wlog)
          (some (st', .inl (k • pk))) log2'

private theorem run_simulateState_wSimHandler_eq {β : Type} [DecidableEq Salt]
    (g : G₁) (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (prog : ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) β) :
    ∀ pre : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag),
      (((simulateState (wSimHandler g a H0 v1 f2) prog).run (Internal.filterInr a pre)).run
        (Sum.elim (fun w => pure (α w)) (fun w => pure (α w)))) =
        (fun z => (z.1, Internal.filterInr a z.2)) <$>
          (((simulateState logHandler prog).run pre).run
            fun d => pure (saltPlant a H0 g α v1 f2 d)) := by
  induction prog using OracleComp.induction with
  | pure _ =>
    intro pre
    simp [simulateState_pure, StateT.run_pure, run_pure]
  | query_bind q cont ih =>
    intro pre
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun c => ProbOracleComp.run
        ((simulateState (wSimHandler g a H0 v1 f2) (cont c)).run (Internal.filterInr a pre)) _) =
        (fun z => (z.1, Internal.filterInr a z.2)) <$> (ProbComp.unifFin m >>= fun c =>
          ProbOracleComp.run ((simulateState logHandler (cont c)).run pre) _)
      rw [map_bind]
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun c => ih c pre)
    | inr d =>
      let H := saltPlant a H0 g α v1 f2
      have hstep := ih (H d) (pre ++ [(d, H d)])
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr d)) cont =
          ProbOracleComp.query (spec := fun _ : SaltedPEKSDomain Salt W Gₜ =>
            SaltedPEKSOut G₁ Tag) d >>= cont from rfl,
        simulateState_bind, simulateState_query, simulateState_bind, simulateState_query,
        StateT.run_bind, StateT.run_bind]
      dsimp only [StateT.run, wSimHandler, logHandler] at hstep ⊢
      rcases d with ⟨a', w | t⟩ <;> by_cases ha : a' = a
      · subst ha
        simpa [H, saltPlant, Internal.filterInr_snoc, bind_assoc, run_bind, run_query, run_pure,
          map_bind] using hstep
      · simpa [H, saltPlant, Internal.filterInr_snoc, ha, run_bind, run_query, run_pure] using hstep
      · subst ha
        simpa [H, saltPlant, Internal.filterInr_snoc, run_bind, run_query, run_pure] using hstep
      · simpa [H, saltPlant, Internal.filterInr_snoc, ha, run_bind, run_query, run_pure] using hstep

private theorem run_peksWPostProg_eq_log [DecidableEq Salt]
    (g : G₁) (forbid : Req → W → Bool) (a : Salt) (sk : F)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (req : Req) :
    ∀ (rem : ℕ) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (pre : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)),
      (peksWPostProg g (sk • g) forbid a H0 v1 f2 B req rem st (Internal.filterInr a pre)).run
        (Sum.elim (fun w => pure (α w)) (fun w => pure (α w))) =
        (fun z => Internal.filterInr a z.2) <$>
          (((simulateState logHandler (saltedPEKSPostLoop forbid a sk (sk • g) B req rem st)).run
            pre).run fun d => pure (saltPlant a H0 g α v1 f2 d))
  | 0, st, pre => by
    rw [peksWPostProg, saltedPEKSPostLoop, simulateState_bind, StateT.run_bind, run_bind, run_bind,
      run_simulateState_wSimHandler_eq, map_bind, bind_map_left]
    refine congrArg (_ >>= ·) (funext fun ⟨resp, _⟩ => by
      cases resp <;> simp [simulateState_pure, StateT.run_pure, run_pure])
  | rem' + 1, st, pre => by
    rw [peksWPostProg, saltedPEKSPostLoop, simulateState_bind, StateT.run_bind, run_bind, run_bind,
      run_simulateState_wSimHandler_eq, map_bind, bind_map_left]
    refine congrArg (_ >>= ·) (funext fun ⟨resp, l1⟩ => ?_)
    cases resp with
    | guess _ => simp [simulateState_pure, StateT.run_pure, run_pure]
    | challenge _ _ => simp [simulateState_pure, StateT.run_pure, run_pure]
    | trapdoor w st' =>
      by_cases hf : forbid req w
      · simp [hf, simulateState_pure, StateT.run_pure, run_pure]
      · have hrec := run_peksWPostProg_eq_log g forbid a sk H0 α v1 f2 B req rem'
          (some (st', .inl (sk • (α w • g)))) (l1 ++ [((a, Sum.inl w), (α w • g, v1 w))])
        rw [Internal.filterInr_snoc] at hrec
        simp only [hf, Bool.false_eq_true, ↓reduceIte, simulateState_bind, simulateState_query,
          StateT.run_bind, run_bind, run_query, map_bind]
        dsimp only [StateT.run, logHandler] at hrec ⊢
        simpa [saltPlant, smul_comm (α w) sk g, run_bind, run_query, run_pure] using hrec

private theorem run_peksWProg_eq_log [DecidableEq Salt] [Fintype Tag] [Nonempty Tag]
    (g : G₁) (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : F)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ∀ (rem : ℕ) (wlog : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (pre : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)),
      (peksWProg g (sk • g) (r • g) forbid sel a H0 v1 f2 B rem wlog st
        (Internal.filterInr a pre)).run
        (Sum.elim (fun w => pure (α w)) (fun w => pure (α w))) =
        (fun ((_, chal), log) => (chal.map sel, Internal.filterInr a log)) <$>
          (((simulateState logHandler (saltedPEKSTrackLoop g forbid
            (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag)
              (Req := Req)) a sk r B rem wlog st)).run pre).run
            fun d => pure (saltPlant a H0 g α v1 f2 d))
  | rem, wlog, st, pre => by
    rw [peksWProg, saltedPEKSTrackLoop, simulateState_bind, StateT.run_bind, run_bind, run_bind,
      run_simulateState_wSimHandler_eq, map_bind, bind_map_left]
    refine congrArg (_ >>= ·) (funext fun ⟨resp, l1⟩ => ?_)
    cases resp with
    | guess _ => simp [simulateState_pure, StateT.run_pure, run_pure]
    | challenge req stStar =>
      by_cases hok : wlog.all (fun w => !forbid req w)
      · simp only [hok, ↓reduceIte, peksIdealChalTag, simulateState_bind, simulateState_sample,
          StateT.run_bind, StateT.run_lift, run_bind, run_sample, run_pure, map_bind, bind_assoc,
          pure_bind]
        refine congrArg (($ᵗ Tag) >>= ·) (funext fun tagStar => ?_)
        rw [run_peksWPostProg_eq_log g forbid a sk H0 α v1 f2 B req rem _ l1, bind_map_left]
        exact congrArg (_ >>= ·) (funext fun _ => by
          simp [simulateState_pure, StateT.run_pure, run_pure])
      · simp [hok, simulateState_pure, StateT.run_pure, run_pure]
    | trapdoor w st' =>
      cases rem with
      | zero => simp [simulateState_pure, StateT.run_pure, run_pure]
      | succ rem' =>
        have hrec := run_peksWProg_eq_log g forbid sel a sk r H0 α v1 f2 B rem' (w :: wlog)
          (some (st', .inl (sk • (α w • g)))) (l1 ++ [((a, Sum.inl w), (α w • g, v1 w))])
        rw [Internal.filterInr_snoc] at hrec
        simp only [simulateState_bind, simulateState_query, StateT.run_bind, run_bind, run_query,
          map_bind]
        dsimp only [StateT.run, logHandler] at hrec ⊢
        simpa [saltPlant, smul_comm (α w) sk g, run_bind, run_query, run_pure] using hrec

/-- Exact hitting-game equivalence on `saltPlant a H0 g alpha v1 f2` in terms of `peksWProg`. -/
public theorem hit_saltPlant_eq_peksWProg [AddCommGroup Gₜ] [Module F Gₜ]
    [DecidableEq Salt] [DecidableEq W] [DecidableEq Gₜ] [Fintype Tag] [Nonempty Tag]
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (a : Salt) (sk r : F) (q : ℕ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    (ProbComp.eval (((simulateState logHandler (saltedPEKSTrackLoop g forbid
      (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag) (Req := Req))
      a sk r B q [] none)).run []).run fun d => pure (saltPlant a H0 g α v1 f2 d)) >>=
      fun ((_, chal), log) => match chal with
        | none => PMF.pure false
        | some req => PMF.pure (log.any fun p =>
            decide (p.1 = (a, Sum.inr (r • pair (peksH1 (saltPlant a H0 g α v1 f2) a (sel req))
              (sk • g)))))) =
    (ProbComp.eval ((peksWProg g (sk • g) (r • g) forbid sel a H0 v1 f2 B q [] none []).run
      (Sum.elim (fun w => pure (α w)) (fun w => pure (α w))))).map fun p =>
        match p.1 with
        | none => false
        | some wStar => decide (r • pair (α wStar • g) (sk • g) ∈ p.2) := by
  have h0 : ([] : List Gₜ) = Internal.filterInr (A := W) (Out := SaltedPEKSOut G₁ Tag) a [] := rfl
  rw [h0, run_peksWProg_eq_log, ProbComp.eval_map, PMF.map_comp, PMF.map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨_, chal⟩, log⟩ => ?_)
  cases chal with
  | none => rfl
  | some req =>
    dsimp only [Function.comp_def, Option.map_some]
    have hpeks : peksH1 (saltPlant a H0 g α v1 f2) a (sel req) = α (sel req) • g := by
      simp [peksH1, saltPlant]
    rw [hpeks]
    have hiff := Internal.mem_filterInr_iff a (r • pair (α (sel req) • g) (sk • g)) log
    by_cases hm : r • pair (α (sel req) • g) (sk • g) ∈ Internal.filterInr a log
    · rw [hiff.mp hm, decide_eq_true hm]
    · have hfalse : (log.any fun p => decide (p.1 = (a, Sum.inr (r • pair (α (sel req) • g)
          (sk • g))))) = false := Bool.eq_false_iff.mpr fun h => hm (hiff.mpr h)
      rw [hfalse, decide_eq_false hm]

end WProg

/-! ### Lazy Planting Handler and Couplings -/

section LazyCoupling

variable {F W : Type} [Fintype F] [Nonempty F] [DecidableEq W]

/-- State of the lazy `(W + W -> F)` handler: partial table `cache`, fresh `Sum.inl` counter
`roCount`, planted `(keyword, scalar)` pair `planted`, and sticky trapdoor-abort flag `aborted`. -/
public structure LazySt (W F : Type) where
  /-- Partial keyword-to-scalar table. -/
  cache : Cache (fun _ : W => F)
  /-- Count of fresh `Sum.inl` (`H1`) queries processed so far. -/
  roCount : ℕ
  /-- Planted `(keyword, scalar)` pair at `targetIdx`, if reached. -/
  planted : Option (W × F)
  /-- Sticky flag set iff a trapdoor (`Sum.inr`) query hit the planted keyword. -/
  aborted : Bool

/-- Lazy `(W + W -> F)` handler drawing the `targetIdx`-th fresh `Sum.inl` scalar from `dR` and
all other fresh scalars uniformly from `F`. -/
@[expose] public noncomputable def lazyHandler (dR : PMF F) (targetIdx : ℕ) :
    (W ⊕ W) → StateT (LazySt W F) PMF F
  | Sum.inl w, st =>
    match st.cache w with
    | some v => PMF.pure (v, st)
    | none =>
      if st.planted = none ∧ st.roCount = targetIdx then
        dR.map fun v => (v, ⟨Function.update st.cache w (some v), st.roCount + 1,
          some (w, v), st.aborted⟩)
      else
        (PMF.uniformOfFintype F).map fun v => (v, ⟨Function.update st.cache w (some v),
          st.roCount + 1, st.planted, st.aborted⟩)
  | Sum.inr w, st =>
    let ab := st.aborted || decide (st.planted.map Prod.fst = some w)
    match st.cache w with
    | some v => PMF.pure (v, ⟨st.cache, st.roCount, st.planted, ab⟩)
    | none =>
      (PMF.uniformOfFintype F).map fun v => (v, ⟨Function.update st.cache w (some v),
        st.roCount, st.planted, ab⟩)

/-- Eager `(W + W -> F)` tracking handler mirroring `lazyHandler` for a fixed table `alpha`. -/
@[expose] public noncomputable def eagerTrackHandler (α : W → F) (targetIdx : ℕ) :
    (W ⊕ W) → StateT (LazySt W F) PMF F
  | Sum.inl w, s =>
    match s.cache w with
    | some _ => PMF.pure (α w, s)
    | none =>
      if s.planted = none ∧ s.roCount = targetIdx then
        PMF.pure (α w, ⟨Function.update s.cache w (some (α w)), s.roCount + 1,
          some (w, α w), s.aborted⟩)
      else
        PMF.pure (α w, ⟨Function.update s.cache w (some (α w)), s.roCount + 1,
          s.planted, s.aborted⟩)
  | Sum.inr w, s =>
    let ab := s.aborted || decide (s.planted.map Prod.fst = some w)
    match s.cache w with
    | some _ => PMF.pure (α w, ⟨s.cache, s.roCount, s.planted, ab⟩)
    | none => PMF.pure (α w, ⟨Function.update s.cache w (some (α w)), s.roCount,
        s.planted, ab⟩)

/-- **Coupling 1 (Pre-sampling `dR = $t F`).** Drawing the planted scalar lazily from `$t F`
equals pre-sampling `c <- $t F` and planting `PMF.pure c`. -/
public theorem runWith_lazyHandler_presample {α : Type} (targetIdx : ℕ)
    (prog : ProbOracleComp (fun _ : W ⊕ W => F) α) :
    ProbOracleComp.runWith (lazyHandler (PMF.uniformOfFintype F) targetIdx) prog
        ⟨fun _ => none, 0, none, false⟩ =
      (PMF.uniformOfFintype F).bind fun c =>
        ProbOracleComp.runWith (lazyHandler (PMF.pure c) targetIdx) prog
          ⟨fun _ => none, 0, none, false⟩ := by
  refine runWith_presample_state (fun d => lazyHandler d targetIdx)
    (PMF.uniformOfFintype F) (fun st => st.planted.map Prod.snd)
    ⟨fun _ => none, 0, none, false⟩ rfl (fun q st => ?_) prog
  cases q with
  | inl w =>
    dsimp only [lazyHandler]
    cases hw : st.cache w with
    | some v => exact presample_pure_step rfl fun _ => by simp [hw]
    | none =>
      by_cases hp : st.planted = none ∧ st.roCount = targetIdx
      · simp only [hp, and_self, ↓reduceIte]
        exact presample_draw_step (by simp [hp.1]) (fun _ => rfl) fun c => by simp [hw, hp]
      · simp only [hp, ↓reduceIte]
        exact presample_map_indep (fun (s : LazySt W F) => s.planted.map Prod.snd)
          (PMF.uniformOfFintype F) id
          (fun v (s : LazySt W F) =>
            ⟨Function.update s.cache w (some v), s.roCount + 1, s.planted, s.aborted⟩)
          (fun _ => rfl) fun _ => by simp [hw, hp]
  | inr w =>
    dsimp only [lazyHandler]
    cases hw : st.cache w with
    | some v => exact presample_pure_step rfl fun _ => by simp [hw]
    | none =>
      exact presample_map_indep (fun (s : LazySt W F) => s.planted.map Prod.snd)
        (PMF.uniformOfFintype F) id
        (fun v (s : LazySt W F) => ⟨Function.update s.cache w (some v), s.roCount, s.planted,
          s.aborted || decide (s.planted.map Prod.fst = some w)⟩)
        (fun _ => rfl) fun _ => by simp [hw]

omit [DecidableEq W] in
/-- `answer_complete` helper for a cache-hit branch with unchanged cache. -/
public theorem Internal.complete_step_some {S : Type} [Fintype W]
    (getCache : S → Cache (fun _ : W => F)) (w : W) (v : F) (s upd : S)
    (hw : getCache s w = some v) (hc : getCache upd = getCache s) :
    let d : W → PMF F := fun _ => PMF.uniformOfFintype F
    let rel : S → PMF (S × (W → F)) := fun st => (complete d (getCache st)).map fun α => (st, α)
    (PMF.pure (v, upd)).bind (fun p => (rel p.2).map (p.1, ·)) =
      (complete d (getCache s)).bind fun α => PMF.pure (α w, (upd, α)) := by
  intro d rel
  simp only [rel, hc, PMF.pure_bind, PMF.map_comp, Function.comp_def]
  rw [PMF.map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun α hα => by
    simp [complete_agrees d (getCache s) α hα w v hw]

/-- `answer_complete` helper for a fresh-query branch extending the cache at `w`. -/
public theorem Internal.complete_step_none {S : Type} [Fintype W]
    (getCache : S → Cache (fun _ : W => F)) (w : W) (s : S)
    (hw : getCache s w = none) (mk : F → S)
    (hcache : ∀ v, getCache (mk v) = Function.update (getCache s) w (some v)) :
    let d : W → PMF F := fun _ => PMF.uniformOfFintype F
    let rel : S → PMF (S × (W → F)) := fun st => (complete d (getCache st)).map fun α => (st, α)
    ((PMF.uniformOfFintype F).map fun v => (v, mk v)).bind (fun p => (rel p.2).map (p.1, ·)) =
      (complete d (getCache s)).bind fun α => PMF.pure (α w, (mk (α w), α)) := by
  intro d rel
  have hac := answer_complete d (getCache s) w
  rw [answer, hw] at hac
  simpa only [rel, d, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def, hcache, PMF.map, PMF.bind_bind, PMF.pure_bind] using
    congrArg (PMF.map fun z : F × (W → F) => (z.1, (mk z.1, z.2))) hac

/-- Generic lazy-to-eager completion wrapper derived from a one-step `answer_complete` simulation
relation. -/
public theorem Internal.runWith_complete_of_step {S α : Type} [Fintype W]
    (getCache : S → Cache (fun _ : W => F))
    (lazyH : (W ⊕ W) → StateT S PMF F)
    (eagerH : (W → F) → (W ⊕ W) → StateT S PMF F)
    (s0 : S) (h0 : getCache s0 = fun _ => none)
    (hstep : ∀ q s,
      let d : W → PMF F := fun _ => PMF.uniformOfFintype F
      let rel : S → PMF (S × (W → F)) := fun st => (complete d (getCache st)).map fun α => (st, α)
      (lazyH q s).bind (fun p => (rel p.2).map (p.1, ·)) =
        (rel s).bind fun p => (eagerH p.2 q p.1).map fun x => (x.1, (x.2, p.2)))
    (prog : ProbOracleComp (fun _ : W ⊕ W => F) α) :
    (ProbOracleComp.runWith lazyH prog s0).bind (fun p =>
        (complete (fun _ : W => PMF.uniformOfFintype F) (getCache p.2)).map fun α =>
          (p.1, p.2, α)) =
      (uniformOracle W F).bind fun α =>
        (ProbOracleComp.runWith (eagerH α) prog s0).map fun p => (p.1, p.2, α) := by
  let f₂ : (W ⊕ W) → StateT (S × (W → F)) PMF F := fun q p =>
    (eagerH p.2 q p.1).map fun x => (x.1, (x.2, p.2))
  let rel : S → PMF (S × (W → F)) := fun s =>
    (complete (fun _ : W => PMF.uniformOfFintype F) (getCache s)).map fun α => (s, α)
  have hsim := runWith_simulation lazyH f₂ rel hstep prog s0
  rw [show rel s0 = (uniformOracle W F).map fun α => (s0, α) by
        simp [rel, h0, uniformOracle, complete_empty, PMF.pi_uniformOfFintype],
    PMF.bind_map] at hsim
  simp only [rel, PMF.map_comp, Function.comp_def] at hsim
  refine hsim.trans (congrArg ((uniformOracle W F).bind ·) (funext fun α => ?_))
  have hpres : ∀ q (p : S × (W → F)), p.2 = α → ∀ v p',
      (v, p') ∈ (f₂ q p).support → p'.2 = α := fun _ ⟨_, _⟩ hα' _ _ hm => by
    obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff ..).mp hm
    exact (Prod.mk.inj (Prod.mk.inj heq).2).2.symm.trans hα'
  have hinv := runWith_map_state_of_invariant f₂ (eagerH α) Prod.fst
    (fun p => p.2 = α) hpres
    (fun _ ⟨_, _⟩ hα' => by
      subst hα'
      simp only [f₂, PMF.map_comp]
      exact PMF.map_id _)
    prog (s0, α) rfl
  have hkeep : (ProbOracleComp.runWith f₂ prog (s0, α)).map (fun (a, s, _) => (a, s, α)) =
      ProbOracleComp.runWith f₂ prog (s0, α) := by
    rw [PMF.map]
    refine (Probability.PMF.bind_congr_on_support _ _ PMF.pure fun ⟨a, s, α'⟩ hx => ?_).trans
      (PMF.bind_pure _)
    dsimp only [Function.comp_def]
    have hα' : α' = α := runWith_invariant f₂ (fun p => p.2 = α) hpres prog _ rfl a (s, α') hx
    rw [hα']
  rw [← hkeep, ← hinv, PMF.map_comp]
  rfl

private theorem lazyHandler_complete_step [Fintype W] (targetIdx : ℕ) (q : W ⊕ W) (s : LazySt W F) :
    let d : W → PMF F := fun _ => PMF.uniformOfFintype F
    let rel : LazySt W F → PMF (LazySt W F × (W → F)) := fun st =>
      (complete d st.cache).map fun α => (st, α)
    (lazyHandler (PMF.uniformOfFintype F) targetIdx q s).bind (fun p =>
      (rel p.2).map (p.1, ·)) =
    (rel s).bind fun p =>
      (eagerTrackHandler p.2 targetIdx q p.1).map fun x => (x.1, (x.2, p.2)) := by
  simp only [PMF.bind_map, Function.comp_def]
  cases q with
  | inl w =>
    dsimp only [lazyHandler, eagerTrackHandler]
    cases hw : s.cache w with
    | some v =>
      simpa only [hw, PMF.pure_map] using
        Internal.complete_step_some LazySt.cache w v s s hw rfl
    | none =>
      by_cases hp : s.planted = none ∧ s.roCount = targetIdx
      · simpa only [hw, hp, and_self, ↓reduceIte, PMF.pure_map] using
          Internal.complete_step_none LazySt.cache w s hw
            (fun v => ⟨Function.update s.cache w (some v), s.roCount + 1, some (w, v), s.aborted⟩)
            fun _ => rfl
      · simpa only [hw, hp, ↓reduceIte, PMF.pure_map] using
          Internal.complete_step_none LazySt.cache w s hw
            (fun v => ⟨Function.update s.cache w (some v), s.roCount + 1, s.planted, s.aborted⟩)
            fun _ => rfl
  | inr w =>
    dsimp only [lazyHandler, eagerTrackHandler]
    cases hw : s.cache w with
    | some v =>
      simpa only [hw, PMF.pure_map] using
        Internal.complete_step_some LazySt.cache w v s
          ⟨s.cache, s.roCount, s.planted, s.aborted || decide (s.planted.map Prod.fst = some w)⟩
          hw rfl
    | none =>
      simpa only [hw, PMF.pure_map] using
        Internal.complete_step_none LazySt.cache w s hw
          (fun v => ⟨Function.update s.cache w (some v), s.roCount, s.planted,
            s.aborted || decide (s.planted.map Prod.fst = some w)⟩) fun _ => rfl

/-- **Coupling 2 (Eager `alpha` = Lazy `lazyHandler ($t F)` + `complete`).** -/
public theorem runWith_lazyHandler_complete [Fintype W] {α : Type} (targetIdx : ℕ)
    (prog : ProbOracleComp (fun _ : W ⊕ W => F) α) :
    (ProbOracleComp.runWith (lazyHandler (PMF.uniformOfFintype F) targetIdx) prog
        ⟨fun _ => none, 0, none, false⟩).bind (fun p =>
          (complete (fun _ : W => PMF.uniformOfFintype F) p.2.cache).map fun α =>
            (p.1, p.2, α)) =
      (uniformOracle W F).bind fun α =>
        (ProbOracleComp.runWith (eagerTrackHandler α targetIdx) prog
          ⟨fun _ => none, 0, none, false⟩).map fun p => (p.1, p.2, α) :=
  Internal.runWith_complete_of_step LazySt.cache
    (lazyHandler (PMF.uniformOfFintype F) targetIdx) (fun α => eagerTrackHandler α targetIdx)
    ⟨fun _ => none, 0, none, false⟩ rfl (lazyHandler_complete_step targetIdx) prog

end LazyCoupling

end Cslib.Crypto.AIROM.SaltedPEKS
