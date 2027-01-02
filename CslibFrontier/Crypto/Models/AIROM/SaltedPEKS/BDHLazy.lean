/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.TargetGame
public import CslibFrontier.Languages.Probabilistic.RandomOracle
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
    (p : (W → F) × ((W → Tag) × (Gₜ → SaltedPEKSOut G₁ Tag))) :
    Function.extend (fun q : W ⊕ Gₜ => (a, q)) (saltSliceEquiv hg p) H0 =
      saltPlant a H0 g p.1 p.2.1 p.2.2 := by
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

private def filterH2 [DecidableEq Salt] (a : Salt)
    (log : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)) : List Gₜ :=
  log.foldl (fun acc e =>
    match e.1 with
    | (a', Sum.inr t) => if a' = a then t :: acc else acc
    | _ => acc) []

omit [Field F] [AddCommGroup G₁] [Module F G₁] in
private theorem filterH2_append [DecidableEq Salt] (a : Salt)
    (l₁ l₂ : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)) :
    filterH2 a (l₁ ++ l₂) =
      l₂.foldl (fun acc e =>
        match e.1 with
        | (a', Sum.inr t) => if a' = a then t :: acc else acc
        | _ => acc) (filterH2 a l₁) := by
  simp [filterH2, List.foldl_append]

omit [Field F] [AddCommGroup G₁] [Module F G₁] in
private theorem mem_filterH2_iff [DecidableEq Salt] [DecidableEq W] [DecidableEq Gₜ] (a : Salt)
    (t : Gₜ) (log : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)) :
    (t ∈ filterH2 a log) ↔ (log.any fun p => decide (p.1 = (a, Sum.inr t))) = true := by
  induction log using List.reverseRecOn with
  | nil => simp [filterH2]
  | append_singleton l e ih =>
    rw [filterH2_append, List.foldl_cons, List.foldl_nil, List.any_append, List.any_cons,
      List.any_nil, Bool.or_false, Bool.or_eq_true, ← ih]
    rcases e with ⟨⟨a', w | t'⟩, _⟩
    · simp
    · by_cases ha : a' = a
      · subst ha
        simp [or_comm, eq_comm]
      · simp [ha]

private theorem run_simulateState_wSimHandler_eq {β : Type} [DecidableEq Salt]
    (g : G₁) (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (prog : ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) β) :
    ∀ pre : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag),
      (((simulateState (wSimHandler g a H0 v1 f2) prog).run (filterH2 a pre)).run
        (Sum.elim (fun w => pure (α w)) (fun w => pure (α w)))) =
        (fun z => (z.1, filterH2 a z.2)) <$>
          (((simulateState logHandler prog).run pre).run
            fun d => pure (saltPlant a H0 g α v1 f2 d)) := by
  induction prog using OracleComp.induction with
  | pure v =>
    intro pre
    simp [simulateState_pure, StateT.run_pure, run_pure]
  | query_bind q cont ih =>
    intro pre
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun c => ProbOracleComp.run
        ((simulateState (wSimHandler g a H0 v1 f2) (cont c)).run (filterH2 a pre)) _) =
        (fun z => (z.1, filterH2 a z.2)) <$> (ProbComp.unifFin m >>= fun c =>
          ProbOracleComp.run ((simulateState logHandler (cont c)).run pre) _)
      rw [map_bind]
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun c => ih c pre)
    | inr d =>
      let H := saltPlant a H0 g α v1 f2
      have hstep := ih (H d) (pre ++ [(d, H d)])
      change (((simulateState (wSimHandler g a H0 v1 f2)
            (ProbOracleComp.query d >>= cont)).run (filterH2 a pre)).run
          (Sum.elim (fun w => pure (α w)) (fun w => pure (α w)))) =
        (fun z => (z.1, filterH2 a z.2)) <$>
          (((simulateState logHandler (ProbOracleComp.query d >>= cont)).run pre).run
            fun d' => pure (H d'))
      rw [simulateState_bind, simulateState_query, simulateState_bind, simulateState_query,
        StateT.run_bind, StateT.run_bind]
      dsimp only [StateT.run, wSimHandler, logHandler] at hstep ⊢
      rcases d with ⟨a', w | t⟩
      · by_cases ha : a' = a
        · subst ha
          have hf : filterH2 a' (pre ++ [((a', Sum.inl w), (α w • g, v1 w))]) =
              filterH2 a' pre := by
            simp [filterH2_append]
          simpa only [H, saltPlant, ne_eq, not_true_eq_false, ↓reduceIte, bind_assoc, pure_bind,
            run_bind, run_query, run_pure, Sum.elim_inl, map_bind, hf] using hstep
        · have hf : filterH2 a (pre ++ [((a', Sum.inl w), H0 (a', Sum.inl w))]) =
              filterH2 a pre := by
            simp [filterH2_append]
          simpa only [H, saltPlant, ha, ne_eq, not_false_eq_true, ↓reduceIte, pure_bind, run_bind,
            run_query, run_pure, hf] using hstep
      · by_cases ha : a' = a
        · subst ha
          have hf : filterH2 a' (pre ++ [((a', Sum.inr t), f2 t)]) = t :: filterH2 a' pre := by
            simp [filterH2_append]
          simpa only [H, saltPlant, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind, run_bind,
            run_query, run_pure, hf] using hstep
        · have hf : filterH2 a (pre ++ [((a', Sum.inr t), H0 (a', Sum.inr t))]) =
              filterH2 a pre := by
            simp [filterH2_append, ha]
          simpa only [H, saltPlant, ha, ne_eq, not_false_eq_true, ↓reduceIte, pure_bind, run_bind,
            run_query, run_pure, hf] using hstep

private theorem run_peksWPostProg_eq_log [DecidableEq Salt]
    (g : G₁) (forbid : Req → W → Bool) (a : Salt) (sk : F)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (req : Req) :
    ∀ (rem : ℕ) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (pre : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)),
      (peksWPostProg g (sk • g) forbid a H0 v1 f2 B req rem st (filterH2 a pre)).run
        (Sum.elim (fun w => pure (α w)) (fun w => pure (α w))) =
        (fun z => filterH2 a z.2) <$>
          (((simulateState logHandler (saltedPEKSPostLoop forbid a sk (sk • g) B req rem st)).run
            pre).run fun d => pure (saltPlant a H0 g α v1 f2 d))
  | 0, st, pre => by
    rw [peksWPostProg, saltedPEKSPostLoop, simulateState_bind, StateT.run_bind, run_bind, run_bind,
      run_simulateState_wSimHandler_eq, map_bind, bind_map_left]
    refine congrArg (_ >>= ·) (funext fun ⟨resp, l1⟩ => ?_)
    cases resp <;> simp [simulateState_pure, StateT.run_pure, run_pure]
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
      · have hsmul : α w • (sk • g) = sk • (α w • g) := smul_comm (α w) sk g
        have hfl : filterH2 a (l1 ++ [((a, Sum.inl w), (α w • g, v1 w))]) = filterH2 a l1 := by
          simp [filterH2_append]
        have hrec := run_peksWPostProg_eq_log g forbid a sk H0 α v1 f2 B req rem'
          (some (st', .inl (sk • (α w • g)))) (l1 ++ [((a, Sum.inl w), (α w • g, v1 w))])
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [simulateState_bind, simulateState_query, StateT.run_bind, run_bind, run_bind,
          run_query, map_bind]
        dsimp only [StateT.run, logHandler] at hrec ⊢
        simpa only [hsmul, ← hfl, saltPlant, ↓reduceIte, pure_bind, run_bind, run_query,
          run_pure, Sum.elim_inr] using hrec

private theorem run_peksWProg_eq_log [DecidableEq Salt] [Fintype Tag] [Nonempty Tag]
    (g : G₁) (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : F)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ∀ (rem : ℕ) (wlog : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (pre : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)),
      (peksWProg g (sk • g) (r • g) forbid sel a H0 v1 f2 B rem wlog st (filterH2 a pre)).run
        (Sum.elim (fun w => pure (α w)) (fun w => pure (α w))) =
        (fun z => (z.1.2.map sel, filterH2 a z.2)) <$>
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
        exact congrArg (_ >>= ·) (funext fun z => by
          simp [simulateState_pure, StateT.run_pure, run_pure])
      · simp [hok, simulateState_pure, StateT.run_pure, run_pure]
    | trapdoor w st' =>
      cases rem with
      | zero => simp [simulateState_pure, StateT.run_pure, run_pure]
      | succ rem' =>
        have hsmul : α w • (sk • g) = sk • (α w • g) := smul_comm (α w) sk g
        have hfl : filterH2 a (l1 ++ [((a, Sum.inl w), (α w • g, v1 w))]) = filterH2 a l1 := by
          simp [filterH2_append]
        have hrec := run_peksWProg_eq_log g forbid sel a sk r H0 α v1 f2 B rem' (w :: wlog)
          (some (st', .inl (sk • (α w • g)))) (l1 ++ [((a, Sum.inl w), (α w • g, v1 w))])
        rw [simulateState_bind, simulateState_query, StateT.run_bind, run_bind, run_bind,
          run_query, map_bind]
        dsimp only [StateT.run, logHandler] at hrec ⊢
        simpa only [hsmul, ← hfl, saltPlant, ↓reduceIte, pure_bind, run_bind, run_query,
          run_pure, Sum.elim_inr] using hrec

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
  have h0 : ([] : List Gₜ) = filterH2 (G₁ := G₁) (W := W) (Tag := Tag) a [] := rfl
  rw [h0, run_peksWProg_eq_log, ProbComp.eval_map, PMF.map_comp, PMF.map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨_, chal⟩, log⟩ => ?_)
  cases chal with
  | none => rfl
  | some req =>
    dsimp only [Function.comp_def, Option.map_some]
    have hpeks : peksH1 (saltPlant a H0 g α v1 f2) a (sel req) = α (sel req) • g := by
      simp [peksH1, saltPlant]
    rw [hpeks]
    have hiff := mem_filterH2_iff a (r • pair (α (sel req) • g) (sk • g)) log
    by_cases hm : r • pair (α (sel req) • g) (sk • g) ∈ filterH2 a log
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

private theorem lazyHandler_complete_step [Fintype W] (targetIdx : ℕ) (q : W ⊕ W) (s : LazySt W F) :
    let d : W → PMF F := fun _ => PMF.uniformOfFintype F
    let rel : LazySt W F → PMF (LazySt W F × (W → F)) := fun st =>
      (complete d st.cache).map fun α => (st, α)
    (lazyHandler (PMF.uniformOfFintype F) targetIdx q s).bind (fun p =>
      (rel p.2).map (p.1, ·)) =
    (rel s).bind fun p =>
      (eagerTrackHandler p.2 targetIdx q p.1).map fun x => (x.1, (x.2, p.2)) := by
  intro d rel
  have hsome (w : W) (v : F) (hw : s.cache w = some v) (upd : LazySt W F)
      (hc : upd.cache = s.cache) :
      (PMF.pure (v, upd)).bind (fun p => (rel p.2).map (p.1, ·)) =
        (complete d s.cache).bind fun α => PMF.pure (α w, (upd, α)) := by
    simp only [rel, hc, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun α hα => ?_
    have hEq : α w = v := complete_agrees d s.cache α hα w v hw
    simp [hEq]
  have hnone (w : W) (hw : s.cache w = none) (mk : F → LazySt W F)
      (hcache : ∀ v, (mk v).cache = Function.update s.cache w (some v)) :
      ((PMF.uniformOfFintype F).map fun v => (v, mk v)).bind (fun p => (rel p.2).map (p.1, ·)) =
        (complete d s.cache).bind fun α => PMF.pure (α w, (mk (α w), α)) := by
    have hac := answer_complete d s.cache w
    rw [answer, hw] at hac
    have hcomp := congrArg (PMF.map fun z : F × (W → F) => (z.1, (mk z.1, z.2))) hac
    simpa only [rel, d, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def, hcache, PMF.map, PMF.bind_bind, PMF.pure_bind] using hcomp
  simp only [rel, PMF.bind_map, Function.comp_def]
  cases q with
  | inl w =>
    dsimp only [lazyHandler, eagerTrackHandler]
    cases hw : s.cache w with
    | some v => simpa only [hw, PMF.pure_map] using hsome w v hw s rfl
    | none =>
      by_cases hp : s.planted = none ∧ s.roCount = targetIdx
      · simpa only [hw, hp, and_self, ↓reduceIte, PMF.pure_map] using
          hnone w hw (fun v => ⟨Function.update s.cache w (some v), s.roCount + 1,
            some (w, v), s.aborted⟩) fun _ => rfl
      · simpa only [hw, hp, ↓reduceIte, PMF.pure_map] using
          hnone w hw (fun v => ⟨Function.update s.cache w (some v), s.roCount + 1,
            s.planted, s.aborted⟩) fun _ => rfl
  | inr w =>
    dsimp only [lazyHandler, eagerTrackHandler]
    cases hw : s.cache w with
    | some v =>
      simpa only [hw, PMF.pure_map] using hsome w v hw
        ⟨s.cache, s.roCount, s.planted, s.aborted || decide (s.planted.map Prod.fst = some w)⟩ rfl
    | none =>
      simpa only [hw, PMF.pure_map] using
        hnone w hw (fun v => ⟨Function.update s.cache w (some v), s.roCount,
          s.planted, s.aborted || decide (s.planted.map Prod.fst = some w)⟩) fun _ => rfl

/-- **Coupling 2 (Eager `alpha` = Lazy `lazyHandler ($t F)` + `complete`).** -/
public theorem runWith_lazyHandler_complete [Fintype W] {α : Type} (targetIdx : ℕ)
    (prog : ProbOracleComp (fun _ : W ⊕ W => F) α) :
    (ProbOracleComp.runWith (lazyHandler (PMF.uniformOfFintype F) targetIdx) prog
        ⟨fun _ => none, 0, none, false⟩).bind (fun p =>
          (complete (fun _ : W => PMF.uniformOfFintype F) p.2.cache).map fun α =>
            (p.1, p.2, α)) =
      (uniformOracle W F).bind fun α =>
        (ProbOracleComp.runWith (eagerTrackHandler α targetIdx) prog
          ⟨fun _ => none, 0, none, false⟩).map fun p => (p.1, p.2, α) := by
  let d : W → PMF F := fun _ => PMF.uniformOfFintype F
  let f₂ : (W ⊕ W) → StateT (LazySt W F × (W → F)) PMF F := fun q p =>
    (eagerTrackHandler p.2 targetIdx q p.1).map fun x => (x.1, (x.2, p.2))
  let rel : LazySt W F → PMF (LazySt W F × (W → F)) := fun s =>
    (complete d s.cache).map fun α => (s, α)
  have hsim := runWith_simulation (lazyHandler (PMF.uniformOfFintype F) targetIdx) f₂ rel
    (lazyHandler_complete_step targetIdx) prog ⟨fun _ => none, 0, none, false⟩
  have hrel0 : rel ⟨fun _ => none, 0, none, false⟩ =
      (uniformOracle W F).map fun α => (⟨fun _ => none, 0, none, false⟩, α) := by
    simp [rel, d, uniformOracle, complete_empty, PMF.pi_uniformOfFintype]
  rw [hrel0, PMF.bind_map] at hsim
  have hproj := congrArg (PMF.map fun x : α × LazySt W F × (W → F) => (x.1, x.2.1, x.2.2)) hsim
  have hlhs : ((ProbOracleComp.runWith (lazyHandler (PMF.uniformOfFintype F) targetIdx) prog
      ⟨fun _ => none, 0, none, false⟩).bind fun p =>
        (rel p.2).map (p.1, ·)).map (fun x => (x.1, x.2.1, x.2.2)) =
      (ProbOracleComp.runWith (lazyHandler (PMF.uniformOfFintype F) targetIdx) prog
        ⟨fun _ => none, 0, none, false⟩).bind fun p =>
          (complete d p.2.cache).map fun α => (p.1, p.2, α) := by
    simp only [rel, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hlhs, PMF.map_bind] at hproj
  refine hproj.trans (congrArg ((uniformOracle W F).bind ·) (funext fun α => ?_))
  have hinv := runWith_map_state_of_invariant f₂ (eagerTrackHandler α targetIdx) Prod.fst
    (fun p => p.2 = α) (fun q ⟨s, α'⟩ hα' _ ⟨s', α''⟩ hm => by
      obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff ..).mp hm
      exact (Prod.mk.inj (Prod.mk.inj heq).2).2 ▸ hα')
    (fun q ⟨s, α'⟩ hα' => by
      subst hα'
      dsimp only [f₂]
      rw [PMF.map_comp]
      exact PMF.map_id _)
    prog (⟨fun _ => none, 0, none, false⟩, α) rfl
  have hkeep : (ProbOracleComp.runWith f₂ prog (⟨fun _ => none, 0, none, false⟩, α)).map
      (fun x => (x.1, x.2.1, α)) =
      (ProbOracleComp.runWith f₂ prog (⟨fun _ => none, 0, none, false⟩, α)).map
        (fun x => (x.1, x.2.1, x.2.2)) := by
    rw [PMF.map, PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, s, α'⟩ hx => ?_
    have h2 : α' = α := runWith_invariant f₂ (fun p => p.2 = α)
      (fun q ⟨s₀, α₀⟩ hα₀ _ ⟨s', α''⟩ hm => by
        obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff ..).mp hm
        exact (Prod.mk.inj (Prod.mk.inj heq).2).2 ▸ hα₀)
      prog (⟨fun _ => none, 0, none, false⟩, α) rfl a (s, α') hx
    subst h2
    rfl
  dsimp only [Function.comp_def]
  rw [← hkeep, ← hinv, PMF.map_comp]
  rfl

end LazyCoupling

end Cslib.Crypto.AIROM.SaltedPEKS
