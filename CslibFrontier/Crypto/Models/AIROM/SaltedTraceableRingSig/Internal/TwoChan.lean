/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Algebra
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.SaltEngine
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.SimEngine
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.LazyEngine
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Positivity

/-!
# Internal Two-Channel Adapter and Shared Soundness Helpers for Salted TRS

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
shared by `TagLink`, `Forge`, `Exculp`, and `Anon`:

* Unbound-challenge soundness predicate (`isUnboundHit`, `prob_isUnboundHit_le`).
* Lazy `queryFin` support lemmas (`run_queryFin_base_eq`, `run_queryFin_chal_support`).
* Two-channel routing (`routeToTwoChan`, cost bounds `isCostBounded_sign_routeToTwoChan` and
  `isCostBounded_chal_routeToTwoChan`, and exact lazy-handler correspondence
  `runWith_trsRealLazy_routeToTwoChan`, `runWith_trsRealLazy_sign_eq`).
* Secret-key-free slope helper (`trsSimSlope`, `trsSimSlope_eq_signSlope`).
* Joint tag+challenge resampling (`bind_resample_tag_chal`) and uniform secret-key re-randomization
  (`bind_uniform_sk_shift`).
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.RandomOracle
open scoped Probability

/-! ### Unbound-Challenge Soundness Predicate -/

section UnboundHit

variable {Salt Issue M G : Type} {q n : ℕ} [AddCommGroup G] [Module (ZMod q) G]

/-- Shared unbound-challenge predicate: `(tag, a1)` is unbound under `H0`, yet `r : ZMod q` admits
a matching OR-proof response summing to `r`. -/
@[expose] public noncomputable def isUnboundHit (g : G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (ch : SaltedTRSChalQuery Issue M G n) (r : ZMod q) : Bool := by
  classical
  let h := trsTagBase H₀ a ch.tag
  let a0 := trsMsgBase H₀ a ch.tag ch.msg
  exact decide (¬ SaltedTRSBinds q g h a0 ch.tag ch.a1 ∧
    ∃ c z : Fin n → ZMod q, ∑ i, c i = r ∧
      trsCommitG g ch.tag ⟨ch.a1, c, z⟩ = ch.commitG ∧
      trsCommitH h a0 ⟨ch.a1, c, z⟩ = ch.commitH)

/-- Each challenge query hits `isUnboundHit` with probability at most `1 / q`. -/
public theorem prob_isUnboundHit_le [Fact q.Prime] (g : G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (ch : SaltedTRSChalQuery Issue M G n) :
    Pr[PMF.uniformOfFintype (ZMod q), {r | isUnboundHit g H₀ a ch r = true}] ≤ 1 / (q : ℝ) := by
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, one_div]
  refine mul_le_of_le_one_left (by positivity) ?_
  have hcard : ({x : ZMod q | x ∈ {r | isUnboundHit g H₀ a ch r = true}} : Finset _).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    have h₁ : isUnboundHit g H₀ a ch r₁ = true := (Finset.mem_filter.mp hr₁).2
    have h₂ : isUnboundHit g H₀ a ch r₂ = true := (Finset.mem_filter.mp hr₂).2
    simp only [isUnboundHit, decide_eq_true_eq] at h₁ h₂
    exact saltedTrs_unique_chal_of_not_binds g _ _ ch.tag ch.a1 ch.commitG ch.commitH
      h₁.1 h₁.2 h₂.2
  exact_mod_cast hcard

end UnboundHit

/-! ### Lazy `queryFin` Support Lemmas -/

section QueryFinLazy

variable {Salt Issue M G : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M] [DecidableEq G] [NeZero q]

/-- Running `queryFin` on base queries `(a, inl (f i))` under `routeChalSnd` leaves the lazy
challenge cache unchanged and returns `H0 (a, inl (f i))`. -/
public theorem run_queryFin_base_eq {m : ℕ} (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (f : Fin m → SaltedTRSBaseQuery Issue M G n)
    (c : List (SaltedTRSChalQuery Issue M G n × ZMod q)) :
    ProbOracleComp.runWith
      (memoize fun _ : SaltedTRSChalQuery Issue M G n => PMF.uniformOfFintype (ZMod q))
      (ProbOracleComp.simulate (routeChalSnd a H₀ f₁)
        (queryFin (R := SaltedTRSOut G q) fun i => (a, .inl (f i)))) c =
      PMF.pure (fun i => H₀ (a, .inl (f i)), c) := by
  induction m generalizing c with
  | zero =>
    simp only [queryFin, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
    exact congrArg (fun x => PMF.pure (x, c)) (funext fun i => Fin.elim0 i)
  | succ m ih =>
    simp only [queryFin, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, routeChalSnd,
      ProbOracleComp.simulate_pure, pure_bind, ProbOracleComp.runWith_bind, ih, PMF.pure_bind,
      ProbOracleComp.runWith_pure]
    exact congrArg (fun x => PMF.pure (x, c)) (funext fun i => by cases i using Fin.cases <;> rfl)

/-- Every challenge query issued via `queryFin` under `routeChalSnd` is recorded in the final lazy
challenge cache. -/
public theorem run_queryFin_chal_support {m : ℕ} (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (f : Fin m → SaltedTRSChalQuery Issue M G n)
    (c : List (SaltedTRSChalQuery Issue M G n × ZMod q))
    {rs : Fin m → SaltedTRSOut G q} {c' : List (SaltedTRSChalQuery Issue M G n × ZMod q)}
    (hmem : (rs, c') ∈ (ProbOracleComp.runWith
      (memoize fun _ : SaltedTRSChalQuery Issue M G n => PMF.uniformOfFintype (ZMod q))
      (ProbOracleComp.simulate (routeChalSnd a H₀ f₁)
        (queryFin (R := SaltedTRSOut G q) fun i => (a, .inr (f i)))) c).support) :
    ∀ i : Fin m, c'.lookup (f i) = some (rs i).2 := by
  induction m generalizing c with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    simp only [queryFin, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, routeChalSnd,
      ↓reduceIte, map_eq_pure_bind, ProbOracleComp.simulate_pure, bind_assoc, pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨v, c₁⟩, hv, ⟨vs, c₂⟩, hvs, heq⟩ := hmem
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hc₁ : c₁.lookup (f 0) = some v := mem_support_memoize_single hv
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using mem_support_memoize_lookup_mono _ c₁ hc₁ hvs
    | succ j => simpa only [Fin.cons_succ] using ih (fun k => f k.succ) c₁ hvs j

end QueryFinLazy

/-! ### Two-Channel Routing and Slope Helpers -/

section TwoChanRoute

variable {Salt Issue M G Log α : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G]

/-- Route a single `SaltedTRSDomain` call to the right channel of `TrsTwoChan` on `(a, inr ch)`
and to `Hbase` everywhere else. -/
@[expose] public def routeToTwoChan (a : Salt)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) :
    SaltedTRSDomain Salt Issue M G n →
      ProbOracleComp (TrsTwoChan Issue M G q n) (SaltedTRSOut G q)
  | (a', .inr ch) =>
    if a' = a then
      (fun c => (f₁ ch, c)) <$>
        ProbOracleComp.query (Sum.inr ch : SaltedTRSSignReq Issue M G n ⊕ _)
    else pure (Hbase (a', .inr ch))
  | d => pure (Hbase d)

omit [DecidableEq Issue] [DecidableEq M] [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] in
/-- Lift any `SaltedTRSComp` into `TrsTwoChan` with zero signing-channel cost. -/
public theorem isCostBounded_sign_routeToTwoChan (a : Salt)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) (prog : SaltedTRSComp Salt Issue M G q n α) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      (ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) prog) 0 := by
  let cost : ℕ ⊕ (SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))
  change OracleComp.IsCostBounded cost _ 0
  induction prog using OracleComp.induction with
  | pure x => exact OracleComp.IsCostBounded.pure x 0
  | query_bind r cont ih =>
    cases r with
    | inl m =>
      have h : PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := rfl
      rw [h, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      refine (OracleComp.IsCostBounded.bind (cost := cost) (n := 0) (m := 0) ?_ ih)
      exact OracleComp.IsCostBounded.liftBind (Sum.inl m) pure 0 fun _ => .pure _ 0
    | inr d =>
      have h : PFunctor.FreeM.bind (OracleComp.query (Sum.inr d)) cont =
          ProbOracleComp.query d >>= cont := rfl
      rw [h, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      refine OracleComp.IsCostBounded.bind (cost := cost) (n := 0) (m := 0) ?_ ih
      rcases d with ⟨a', _ | ch⟩
      · simp only [routeToTwoChan]; exact .pure _ 0
      · by_cases ha : a' = a
        · simp only [routeToTwoChan, ha, ↓reduceIte, map_eq_pure_bind]
          exact OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inr ch)) _ 0 fun _ => .pure _ 0
        · simp only [routeToTwoChan, ha, ↓reduceIte]; exact .pure _ 0

omit [DecidableEq Issue] [DecidableEq M] [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] in
/-- Lift any `T`-query `SaltedTRSComp` into `TrsTwoChan` with at most `T` challenge queries. -/
public theorem isCostBounded_chal_routeToTwoChan (a : Salt)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) {T : ℕ}
    {prog : SaltedTRSComp Salt Issue M G q n α} (hT : prog.IsQueryBounded T) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
      (ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) prog) T := by
  let cost : ℕ ⊕ (SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))
  change OracleComp.IsCostBounded cost _ T
  induction hT with
  | pure x k => exact .pure x k
  | liftBind r cont k _ ih =>
    cases r with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero]
      have h : (OracleComp.query (Sum.inl m) >>= cont : SaltedTRSComp Salt Issue M G q n α) =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := rfl
      rw [h, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      refine (OracleComp.IsCostBounded.bind (cost := cost) (n := 0) (m := k) ?_ ih).mono (by omega)
      exact OracleComp.IsCostBounded.liftBind (Sum.inl m) pure 0 fun _ => .pure _ 0
    | inr d =>
      simp only [Sum.elim_inr]
      have h : (OracleComp.query (Sum.inr d) >>= cont : SaltedTRSComp Salt Issue M G q n α) =
          ProbOracleComp.query d >>= cont := rfl
      rw [h, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      refine (OracleComp.IsCostBounded.bind (cost := cost) (n := 1) (m := k) ?_ ih).mono (by omega)
      rcases d with ⟨a', _ | ch⟩
      · simp only [routeToTwoChan]; exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      · by_cases ha : a' = a
        · simp only [routeToTwoChan, ha, ↓reduceIte, map_eq_pure_bind]
          exact OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inr ch)) _ 0 fun _ => .pure _ 0
        · simp only [routeToTwoChan, ha, ↓reduceIte]
          exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

/-- Lifting any single-channel lazy `memoize` run by tagging on an unchanged log `log`. -/
private theorem runWith_tagLog {Query V S L β : Type}
    (o : (r : Query) → StateT S PMF V) (o' : (r : Query) → StateT (S × L) PMF V)
    (l : L) (ho : ∀ r s, o' r (s, l) = (o r s).map fun (v, s') => (v, (s', l)))
    (prog : ProbOracleComp (fun _ : Query => V) β) :
    ∀ s, ProbOracleComp.runWith o' prog (s, l) =
      (ProbOracleComp.runWith o prog s).map fun (x, s') => (x, (s', l)) := by
  induction prog using OracleComp.induction with
  | pure x => intro s; simp [ProbOracleComp.runWith_pure]
  | query_bind r cont ih =>
    intro s
    cases r with
    | inl m =>
      have h : PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := rfl
      rw [h, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      exact congrArg _ (funext fun i => ih i s)
    | inr d =>
      have h : PFunctor.FreeM.bind (OracleComp.query (Sum.inr d)) cont =
          ProbOracleComp.query d >>= cont := rfl
      rw [h, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_query, ho, PMF.map_bind, PMF.bind_map]
      exact congrArg _ (funext fun (v, s') => ih v s')

/-- Running `simulate (routeToTwoChan ...)` against `trsRealLazyHandler` leaves `log` unchanged and
matches `simulate (routeChalSnd ...)` against `memoize`. -/
public theorem runWith_trsRealLazy_routeToTwoChan [Fact q.Prime] (g : G) (a : Salt)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (skOf : SaltedTRSSignReq Issue M G n → ZMod q)
    (mkLog : SaltedTRSSignReq Issue M G n → Log)
    (prog : SaltedTRSComp Salt Issue M G q n α)
    (cache : List (SaltedTRSChalQuery Issue M G n × ZMod q)) (log : List Log) :
    ProbOracleComp.runWith
      (trsRealLazyHandler g (trsTagBase Hbase a) (trsMsgBase Hbase a) skOf mkLog)
      (ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) prog) (cache, log) =
      (ProbOracleComp.runWith
        (memoize fun _ : SaltedTRSChalQuery Issue M G n => PMF.uniformOfFintype (ZMod q))
        (ProbOracleComp.simulate (routeChalSnd a Hbase f₁) prog) cache).map
        fun (x, c') => (x, (c', log)) := by
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  refine runWith_tagLog _ _ log (fun d c => ?_) prog cache
  rcases d with ⟨a', _ | ch⟩
  · simp only [routeToTwoChan, routeChalSnd, ProbOracleComp.runWith_pure, PMF.pure_map]
  · by_cases ha : a' = a
    · simp only [routeToTwoChan, routeChalSnd, ha, ↓reduceIte, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, trsRealLazyHandler, lazyProgramHandler, pmf_norm,
        Function.comp_def, PMF.map_comp, Prod.map, id_eq]
    · simp only [routeToTwoChan, routeChalSnd, ha, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_map]

/-- One honest signing call under `trsRealLazyHandler` matches `saltedTrsSignRand` routed through
`routeChalSnd` under `memoize`, prepending `mkLog req` to `log`. -/
public theorem runWith_trsRealLazy_sign_eq [Fact q.Prime] (g : G) (a : Salt)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (skOf : SaltedTRSSignReq Issue M G n → ZMod q)
    (mkLog : SaltedTRSSignReq Issue M G n → Log)
    (req : SaltedTRSSignReq Issue M G n)
    (cache : List (SaltedTRSChalQuery Issue M G n × ZMod q)) (log : List Log) :
    trsRealLazyHandler g (trsTagBase Hbase a) (trsMsgBase Hbase a) skOf mkLog (.inl req)
      (cache, log) =
      (ProbOracleComp.runWith
        (memoize fun _ : SaltedTRSChalQuery Issue M G n => PMF.uniformOfFintype (ZMod q))
        (ProbOracleComp.simulate (routeChalSnd a Hbase f₁)
          (saltedTrsSignRand g a req.tag req.msg req.signer (skOf req))) cache).map
        fun (sig, c') => (sig, (c', mkLog req :: log)) := by
  simp only [trsRealLazyHandler, lazyProgramHandler, ↓reduceDIte, saltedTrsSignRand,
    saltedTrsSignComp, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_query, routeChalSnd, ↓reduceIte, ProbOracleComp.simulate_pure,
    pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
    ProbOracleComp.runWith_pure, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    trsTagBase, trsMsgBase, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rfl

/-- Secret-key-free slope computation `alpha_j^(-1) * (h1 tag * pk_j - a0)`. -/
@[expose] public def trsSimSlope [Fact q.Prime] (h1 : SaltedTRSTag Issue G n → ZMod q)
    (msgBase : SaltedTRSTag Issue G n → M → G) (req : SaltedTRSSignReq Issue M G n) : G :=
  (trsPoint q req.signer)⁻¹ • (h1 req.tag • req.tag.ring req.signer - msgBase req.tag req.msg)

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] in
/-- When `Hbase = plantTag a H0 (fun t => h1 t * g) h1s` and `req.tag.ring req.signer = sk * g`,
`trsSimSlope` equals `trsSignSlope`. -/
public theorem trsSimSlope_eq_signSlope [Fact q.Prime] {g : G} (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (req : SaltedTRSSignReq Issue M G n)
    {sk : ZMod q} (hpk : req.tag.ring req.signer = sk • g) :
    let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
    trsSimSlope h1 (trsMsgBase Hbase a) req =
      trsSignSlope (trsTagBase Hbase a req.tag) (trsMsgBase Hbase a req.tag req.msg)
        req.signer sk := by
  simp only [trsSimSlope, trsSignSlope, trsTagBase, plantTag, ↓reduceIte, hpk, smul_comm (h1 _)]

/-- On a fresh salt `a`, jointly resample `H_1(a, tag) = (h1 tag * g, h1s tag)` (for a generator
`g` with `Bijective (w => w * g)`) and `H_3(a, ch) = (f1 ch, f2 ch)`. -/
public theorem bind_resample_tag_chal [Fintype Salt] [Fintype Issue] [Fintype M] [Fintype G]
    [Fact q.Prime] {ε : Type} {P : ℕ} {g : G} (hg : Function.Bijective fun w : ZMod q => w • g)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a)
    (φ : (SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) → PMF ε) :
    O.toPMF.bind φ = O.toPMF.bind fun H₀ =>
      (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
          (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
            (uniformOracle (SaltedTRSChalQuery Issue M G n) (ZMod q)).bind fun f₂ =>
              φ (plantChal a (plantTag a H₀ (fun t => h1 t • g) h1s) f₁ f₂) := by
  rw [bind_resample_chal O ha, bind_resample_tag O ha]
  refine congrArg (O.toPMF.bind ·) (funext fun H₀ => ?_)
  exact uniformOracle_map_comp_equiv (Equiv.ofBijective _ hg) _

/-- Shift a uniform ring secret-key vector `sk` to `fun j => xStar + r j` for uniform
`(xStar, r)`. -/
public theorem bind_uniform_sk_shift {γ : Type} {q n : ℕ} [NeZero q]
    (φ : (Fin n → ZMod q) → PMF γ) :
    (PMF.uniformOfFintype (Fin n → ZMod q)).bind φ =
      (PMF.uniformOfFintype (ZMod q)).bind fun xStar =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun r => φ (fun j => xStar + r j) := by
  have heq (xStar : ZMod q) :
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind (fun r => φ (fun j => xStar + r j)) =
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind φ :=
    Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (fun _ => xStar)) φ
  simp_rw [heq, PMF.bind_const]

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] [DecidableEq Salt] in
/-- A generator `g` with `Bijective (w => w * g)` over prime-order `ZMod q` is nonzero. -/
public theorem bijective_smul_ne_zero [Fact q.Prime] {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) : g ≠ 0 := fun hz =>
  zero_ne_one (hg.injective (show (0 : ZMod q) • g = (1 : ZMod q) • g by simp [hz]))

/-- Secret-key extractor for signing requests from a bijective generator `g`. -/
public noncomputable def trsSkOf {g : G} (hg : Function.Bijective fun w : ZMod q => w • g)
    (req : SaltedTRSSignReq Issue M G n) : ZMod q :=
  (Equiv.ofBijective (fun w : ZMod q => w • g) hg).symm (req.tag.ring req.signer)

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] [DecidableEq Salt] in
/-- `trsSkOf hg` satisfies `req.tag.ring req.signer = trsSkOf hg req * g`. -/
public theorem trsSkOf_spec {g : G} (hg : Function.Bijective fun w : ZMod q => w • g)
    (req : SaltedTRSSignReq Issue M G n) : req.tag.ring req.signer = trsSkOf hg req • g :=
  ((Equiv.ofBijective (fun w : ZMod q => w • g) hg).apply_symm_apply _).symm

/-- Two challenge vectors with distinct sums differ at the index selected by `List.find?`. -/
public theorem find_distinct_chal {q n : ℕ} {c₁ c₂ : Fin n → ZMod q}
    (hsum : ∑ i : Fin n, c₁ i ≠ ∑ i : Fin n, c₂ i) :
    ∃ k : Fin n, (List.finRange n).find? (fun i => decide (c₁ i ≠ c₂ i)) = some k ∧
      c₁ k ≠ c₂ k := by
  have hex : ∃ i ∈ List.finRange n, decide (c₁ i ≠ c₂ i) = true := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp fun heq : c₁ = c₂ => hsum (by rw [heq])
    exact ⟨i, List.mem_finRange i, decide_eq_true hi⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  exact ⟨k, hk, decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (c₁ i ≠ c₂ i)) hk)⟩

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] [DecidableEq Salt] in
/-- Two Schnorr transcripts with the same commitment and distinct challenges extract the witness. -/
public theorem schnorr_extract_eq [Fact q.Prime] {b y : G} {r₁ r₂ c₁ c₂ : ZMod q}
    (hcom : r₁ • b + c₁ • y = r₂ • b + c₂ • y) (hne : c₁ ≠ c₂) :
    y = ((r₁ - r₂) * (c₂ - c₁)⁻¹) • b := by
  have hcd : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hlin : (c₂ - c₁) • y = (r₁ - r₂) • b := by
    rw [sub_smul, sub_smul]
    calc c₂ • y - c₁ • y = (r₂ • b + c₂ • y) - (r₁ • b + c₁ • y) + (r₁ • b - r₂ • b) := by abel
      _ = _ := by rw [← hcom, sub_self, zero_add]
  rw [mul_comm, mul_smul, ← hlin, inv_smul_smul₀ hcd]

end TwoChanRoute

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
