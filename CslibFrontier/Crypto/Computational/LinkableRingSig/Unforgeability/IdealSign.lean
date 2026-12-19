/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.Defs
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Ideal Signing Simulation and Statistical Closeness for Word-Level LSAG

This module proves that replacing real word-level LSAG signing (`lsagSignWord`) and the real
shared word-ROM handler (`lsagRestrictedWordROHandler`) with the key-less ideal simulator
(`lsagSignIdeal`, `lsagRestrictedIdealROHandler`, using `I = β • pk`) incurs bounded statistical
distance across arbitrary lookup-invariant continuations and generic LSAG security games.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.LSAGFuncState`, `lsagStateToFunc`: functional
  random-oracle cache view identifying permutation-equivalent lookup tables.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagGenericGameReal`, `lsagGenericGameIdeal`:
  unified real and ideal word-ROM game templates instantiated by both EUF-CMA and linkability.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagEufCmaAcceptFunc`, `lsagLinkabilityAcceptOk`,
  `lsagLinkabilityAcceptFunc`, `lsagVerifyListProg`: functional-state acceptance predicates and
  multi-signature verification program.

## Main results

* `runWith_lsagRestrictedIdealROHandler_congr_state`: output-distribution invariance under
  lookup-equivalent oracle states.
* `closeTo_bind_lsagSignWord_lsagSignIdeal`: single-signature ideal simulation closeness.
* `table_length_runWith_lsagSignWord_le`, `table_length_runWith_lsagRestrictedWordROHandler_le`:
  table-length growth bounds under `lsagSignWord` and `lsagRestrictedWordROHandler`.
* `closeTo_bind_lsagRestrictedWordROHandler_ideal`: multi-query adaptive handler replacement.
* `closeTo_lsagKeysGen_ideal`, `closeTo_lsagGenericGame_ideal`: key-generation and full
  real-to-ideal game closeness bounds.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace DecodablePrimeOrderGroupFamily

/-- Function-table representation of `LSAGOracleState` identifying permutation-equivalent
random-oracle tables. -/
@[ext]
structure LSAGFuncState where
  /-- Functional view `x ↦ table.lookup x` of the random oracle. -/
  cache : List Bool → Option (List Bool)
  /-- Signed `(ring, msg)` pairs recorded during adversary execution. -/
  signedPairs : List (List (List Bool) × List Bool)
  /-- Honest public keys queried via `Sign`. -/
  signedHonestKeys : List (List Bool)

/-- Map `LSAGOracleState` to `LSAGFuncState`. -/
@[expose] def lsagStateToFunc (st : LSAGOracleState) : LSAGFuncState :=
  ⟨fun x => st.table.lookup x, st.signedPairs, st.signedHonestKeys⟩

section IdealSignSimulation

/-! ### Bounded functional caches and generic Layer-A `runWith` / `CloseTo` helpers -/

/-- Bounded functional random-oracle cache predicate: supported keys lie in a list of length
at most `bound`. -/
private def IsBoundedCache (bound : ℕ) (cache : List Bool → Option (List Bool)) : Prop :=
  ∃ keys : List (List Bool), keys.length ≤ bound ∧ ∀ x, x ∉ keys → cache x = none

private theorem isBoundedCache_mono {b₁ b₂ : ℕ} {c : List Bool → Option (List Bool)}
    (hb : b₁ ≤ b₂) (hc : IsBoundedCache b₁ c) : IsBoundedCache b₂ c :=
  let ⟨keys, hlen, hmiss⟩ := hc
  ⟨keys, hlen.trans hb, hmiss⟩

private theorem isBoundedCache_update {b : ℕ} {c : List Bool → Option (List Bool)}
    (hc : IsBoundedCache b c) (x v : List Bool) :
    IsBoundedCache (b + 1) (Function.update c x (some v)) := by
  rcases hc with ⟨keys, hlen, hmiss⟩
  refine ⟨x :: keys, by simp [hlen], fun y hy => ?_⟩
  simp only [List.mem_cons, not_or] at hy
  simpa only [Function.update_of_ne hy.1] using hmiss y hy.2

private theorem isBoundedCache_of_table_length_le (table : List (List Bool × List Bool)) :
    IsBoundedCache table.length (fun y => table.lookup y) :=
  ⟨table.map Prod.fst, by simp, fun _ hx => List.lookup_eq_none_iff.mpr fun p hp =>
    bne_iff_ne.mpr fun h => hx (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)⟩

/-- Generic step-additive invariant induction over a query-bounded `FunctionOracleComp`. -/
private theorem runWith_queryBounded_invariant {α σ : Type} {k stepMax : ℕ}
    {oracle : Bool × List Bool → StateT σ PMF (List Bool)}
    {P : Bool × List Bool → Prop} {Inv : ℕ → σ → Prop}
    (hmono : ∀ {b₁ b₂ s}, b₁ ≤ b₂ → Inv b₁ s → Inv b₂ s)
    (hstep : ∀ {b s q a s'}, Inv b s → P q → (a, s') ∈ (oracle q s).support →
      Inv (b + stepMax) s')
    {p : FunctionOracleComp Bool α} (hp : p.IsQueryBounded k) (hq : p.QueriesSatisfy P)
    {b : ℕ} {s : σ} (hInv : Inv b s) {a : α} {s' : σ}
    (hmem : (a, s') ∈ (ProbOracleComp.runWith oracle p s).support) :
    Inv (b + k * stepMax) s' := by
  induction hp generalizing b s with
  | pure x n =>
    rw [ProbOracleComp.runWith_pure, PMF.support_pure] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    exact hmono (Nat.le_add_right b _) hInv
  | liftBind q cont n _ ih =>
    cases q with
    | inl r =>
      have hq' := (OracleComp.QueriesSatisfy.liftBind_iff.mp hq).2
      change (a, s') ∈ (ProbOracleComp.runWith _
        (ProbOracleComp.sample (ProbComp.unifFin r) >>= cont) s).support at hmem
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        PMF.bind_map, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨ans, _, hmem⟩
      simpa only [Sum.elim_inl, Nat.zero_mul, Nat.add_zero] using ih ans (hq' ans) hInv hmem
    | inr req =>
      obtain ⟨hreq, hcontQ⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
      change (a, s') ∈ (ProbOracleComp.runWith _
        (ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) req >>= cont)
        s).support at hmem
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨ans, s₁⟩, hst, hrest⟩
      have hih := ih ans (hcontQ ans) (hstep hInv hreq hst) hrest
      have hsum : b + stepMax + n * stepMax = b + (n + 1) * stepMax := by ring
      simpa only [Sum.elim_inr, ← hsum, Nat.add_comm 1 n] using hih

/-- Transfer `CloseTo` across a `repr`-invariant continuation by factoring through `repr`. -/
private theorem closeTo_bind_of_map_eq {α β σ₁ σ₂ : Type} [Nonempty σ₁]
    {μ₁ μ₂ : PMF (α × σ₁)} {ν : PMF (α × σ₂)}
    (repr : σ₁ → σ₂) {ε : ℝ≥0∞}
    (hclose : CloseTo (μ₁.map (Prod.map id repr)) ν ε)
    (hmap : μ₂.map (Prod.map id repr) = ν)
    (cont : α × σ₁ → PMF β)
    (hinv : ∀ a s₁ s₂, repr s₁ = repr s₂ → cont (a, s₁) = cont (a, s₂)) :
    CloseTo (μ₁.bind cont) (μ₂.bind cont) ε := by
  classical
  let pick : σ₂ → σ₁ := Function.extend repr id (fun _ => Classical.arbitrary σ₁)
  have hpick : ∀ a s, cont (a, s) = cont (a, pick (repr s)) := by
    intro a s
    have hEx : ∃ s' : σ₁, repr s' = repr s := ⟨s, rfl⟩
    refine hinv a s (pick (repr s)) ?_
    simp only [pick, Function.extend, dite_eq_left hEx]
    exact hEx.choose_spec.symm
  have hbind := hclose.bind_left (fun p : α × σ₂ => cont (p.1, pick p.2))
  rw [PMF.bind_map, ← hmap, PMF.bind_map] at hbind
  simpa only [Function.comp_def, Prod.map, id_eq, ← hpick] using hbind

/-- Insert entries into a functional cache whenever absent. -/
private def lsagInsertFunc :
    List (List Bool × List Bool) → (List Bool → Option (List Bool)) →
      (List Bool → Option (List Bool))
  | [], cache => cache
  | kv :: rest, cache =>
    let cache' := match cache kv.1 with
      | some _ => cache
      | none => Function.update cache kv.1 (some kv.2)
    lsagInsertFunc rest cache'

private theorem lookup_lsagInsertFreshTable (entries table : List (List Bool × List Bool))
    (x : List Bool) :
    (lsagInsertFreshTable entries table).lookup x =
      lsagInsertFunc entries (fun y => table.lookup y) x := by
  induction entries generalizing table with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [lsagInsertFreshTable, lsagInsertFunc]
    cases table.lookup k with
    | some _ => exact ih table
    | none =>
      simpa only [Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate] using ih ((k, v) :: table)

/-! #### Ideal signing statistical closeness (`lsagSignWord` vs `lsagSignIdeal`) -/

/-- Functional random-oracle hash step mirroring `lsagHashStep` on `cache : List Bool → Option _`.
-/
private noncomputable def lsagHashStepFunc (m : ℕ) (x : List Bool)
    (cache : List Bool → Option (List Bool)) :
    PMF (List Bool × (List Bool → Option (List Bool))) :=
  match cache x with
  | some ans => PMF.pure (ans, cache)
  | none =>
    (PMF.uniformOfFintype (BitString m)).map fun c =>
      let ans := List.ofFn c
      (ans, Function.update cache x (some ans))

private theorem lsagHashStep_toFunc (m : ℕ) (x : List Bool)
    (table : List (List Bool × List Bool)) :
    (lsagHashStep m x table).map (Prod.map id fun tbl y => tbl.lookup y) =
      lsagHashStepFunc m x (fun y => table.lookup y) := by
  dsimp only [lsagHashStep, lsagHashStepFunc]
  cases table.lookup x with
  | some ans => simp [PMF.pure_map]
  | none =>
    rw [PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (BitString m))) (funext fun c => ?_)
    simp only [Function.comp_apply, Prod.map, id_eq]
    congr 1
    exact Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate x (List.ofFn c) table

/-- Replacing `lsagSignSampleCoins n d k` by exact uniform `(u, sVec)` modulo `F.order d` incurs
statistical distance at most `(k + 1) / 2 ^ n`. -/
private theorem closeTo_lsagSignSampleCoins_u (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val)
      ((ProbComp.eval (F.sampleExp n d)).map (· % F.order d))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have h := (F.closeTo_uniform_sampleExp n d).map ZMod.val
  rw [PMF.map_comp] at h
  have hrhs : (ProbComp.eval (F.sampleExp n d)).map
        (ZMod.val ∘ (Nat.cast : ℕ → ZMod (F.order d))) =
      (ProbComp.eval (F.sampleExp n d)).map (· % F.order d) := by
    congr 1 with s
    simp only [Function.comp_apply, ZMod.val_natCast]
  rwa [hrhs] at h

private theorem closeTo_lsagSignSampleCoins (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (k : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sVec =>
          (u.val, List.ofFn fun i => (sVec i).val.bits))
      (ProbComp.eval (F.lsagSignSampleCoins n d k))
      (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  have hu := F.closeTo_lsagSignSampleCoins_u n d
  have hsItem : CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun s => s.val.bits)
      (ProbComp.eval ((fun x => (x % F.order d).bits) <$> F.sampleExp n d))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [PMF.map_comp, ProbComp.eval_map, Function.comp_def] using hu.map Nat.bits
  have hs : CloseTo
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map
        fun sVec => List.ofFn fun i => (sVec i).val.bits)
      (ProbComp.eval (OracleComp.replicate k
        ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)))
      (((k : ℕ) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    have h := CloseTo.iid_replicate hsItem k
    rw [PMF.iid_map, PMF.map_comp] at h
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, Function.comp_def] using h
  have hcomb := hu.bind (fun u _ => hs.map (u, ·))
  rw [lsagSignSampleCoins, ProbComp.eval_bind]
  have hlhsEval :
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val).bind (fun u =>
        ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sVec =>
          List.ofFn fun i => (sVec i).val.bits).map (u, ·)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sVec =>
          (u.val, List.ofFn fun i => (sVec i).val.bits) := by
    simp only [pmf_norm, Function.comp_def]
  have hrhsEval :
      ((ProbComp.eval (F.sampleExp n d)).map (· % F.order d)).bind (fun u =>
        (ProbComp.eval (OracleComp.replicate k
          ((fun x => (x % F.order d).bits) <$> F.sampleExp n d))).map (u, ·)) =
      (ProbComp.eval (F.sampleExp n d)).bind fun u =>
        ProbComp.eval ((fun sWords => (u % F.order d, sWords)) <$>
          OracleComp.replicate k ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)) := by
    simp only [pmf_norm, ProbComp.eval_map, Function.comp_def]
  rw [hlhsEval, hrhsEval] at hcomb
  refine hcomb.mono (le_of_eq ?_)
  rw [← ENNReal.coe_add]
  congr 1
  rw [Nat.cast_add, Nat.cast_one, add_div]
  ring

/-- Shared signing-query context for ideal signing simulation proofs. -/
private structure LSAGSignCtx (F : DecodablePrimeOrderGroupFamily) where
  d : F.Desc
  m : ℕ
  hWord : List Bool
  keyImage : List Bool
  ring : List (List Bool)
  msg : List Bool

/-- Ideal random coins `(u, sVec, cIdeal)` for a ring of length `k` and `m`-bit challenges. -/
private abbrev LSAGSimCoins (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (k m : ℕ) : Type :=
  ZMod (F.order d) × (Fin k → ZMod (F.order d)) × (Fin k → BitString m)

/-- Uniform product distribution on `(u, sVec, cIdeal)`. -/
private noncomputable def lsagSimCoinsPMF (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k m : ℕ) : PMF (LSAGSimCoins F d k m) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
    (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).bind fun sVec =>
      (PMF.iid (PMF.uniformOfFintype (BitString m)) k).map fun cIdeal => (u, sVec, cIdeal)

/-- Functional-cache execution of a deterministic signing loop step. -/
private noncomputable def lsagSignFuncStep {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F)
    (signerIdx : ℕ) (sWords : List (List Bool)) (state : ℕ × List Bool × List Bool) :
    StateT (List Bool → Option (List Bool)) PMF (ℕ × List Bool × List Bool) :=
  fun cache =>
    let (t, c, c0) := state
    let pos := (signerIdx + 1 + t) % ctx.ring.length
    let c0Next := if pos == 0 then c else c0
    let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage
      (ctx.ring.getD pos []) (sWords.getD pos []) c
    let x := lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2
    (lsagHashStepFunc ctx.m x cache).map fun (ans, cache') =>
      ((t + 1, ans.take ctx.m, c0Next), cache')

/-- Recursive functional-cache execution of `lsagSignLoop` matching `OracleComp.iterate`. -/
private noncomputable def lsagSignFuncLoop {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (signerIdx : ℕ) (sWords : List (List Bool)) :
    ℕ → ℕ × List Bool × List Bool → (List Bool → Option (List Bool)) →
      PMF ((ℕ × List Bool × List Bool) × (List Bool → Option (List Bool)))
  | 0, st, cache => PMF.pure (st, cache)
  | steps + 1, st, cache =>
    (lsagSignFuncStep ctx signerIdx sWords st cache).bind fun (st', cache') =>
      lsagSignFuncLoop ctx signerIdx sWords steps st' cache'

private theorem lsagSignFuncLoop_eq_runWith {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (signerIdx : ℕ) (sWords : List (List Bool)) :
    ∀ (steps : ℕ) (init : ℕ × List Bool × List Bool) (table : List (List Bool × List Bool)),
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep ctx.m q.2 s)
        (OracleComp.iterate steps
          (F.lsagSignStep ctx.d ctx.m ctx.hWord ctx.keyImage ctx.ring ctx.msg signerIdx sWords)
          init) table).map (Prod.map id fun tbl y => tbl.lookup y) =
      lsagSignFuncLoop ctx signerIdx sWords steps init (fun y => table.lookup y)
  | 0, init, table => by simp [lsagSignFuncLoop, OracleComp.iterate]
  | steps + 1, init, table => by
    rw [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind, PMF.map_bind]
    have hstep :
        (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep ctx.m q.2 s)
          (F.lsagSignStep ctx.d ctx.m ctx.hWord ctx.keyImage ctx.ring ctx.msg signerIdx sWords
            init) table).map (Prod.map id fun tbl y => tbl.lookup y) =
        lsagSignFuncStep ctx signerIdx sWords init (fun y => table.lookup y) := by
      dsimp only [lsagSignStep, lsagSignFuncStep]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
      rw [PMF.map_bind, ← lsagHashStep_toFunc, PMF.bind_map, PMF.map_comp]
      change (lsagHashStep _ _ _).bind _ = (lsagHashStep _ _ _).bind _
      congr 1 with a
      simp [Function.comp_def, Prod.map]
    simp_rw [lsagSignFuncLoop_eq_runWith ctx signerIdx sWords steps]
    rw [show (fun a : (ℕ × List Bool × List Bool) × List (List Bool × List Bool) =>
        lsagSignFuncLoop ctx signerIdx sWords steps a.1 (fun y => a.2.lookup y)) =
        (fun a => lsagSignFuncLoop ctx signerIdx sWords steps a.1 a.2) ∘
          Prod.map id (fun tbl y => tbl.lookup y) from funext fun ⟨_, _⟩ => rfl,
      ← PMF.bind_map, hstep]
    rfl

/-- Functional-cache execution of `lsagSignWord` given `(u, sWords)` after `lsagSignPrecheck`. -/
private noncomputable def lsagSignWithCoinsFunc {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (signerIdx : ℕ) (skWord : List Bool) (u : ℕ)
    (sWords : List (List Bool)) (cache : List Bool → Option (List Bool)) :
    PMF (WordLSAGSig × (List Bool → Option (List Bool))) :=
  let lhs0 := F.smul (ctx.d, u, F.encode ctx.d (F.generator ctx.d))
  let rhs0 := F.smul (ctx.d, u, ctx.hWord)
  let x0 := lsagHashPointWord ctx.ring ctx.keyImage ctx.msg lhs0 rhs0
  (lsagHashStepFunc ctx.m x0 cache).bind fun (ans0, cache1) =>
    let cStart := ans0.take ctx.m
    let c0Init := if signerIdx + 1 == ctx.ring.length then cStart else []
    (lsagSignFuncLoop ctx signerIdx sWords (ctx.ring.length - 1)
      (0, cStart, c0Init) cache1).map fun ((_, cPi, c0Rest), cache') =>
      let c0 := if signerIdx == 0 then cPi else c0Rest
      let sPi := ((u + F.order ctx.d -
        (ofBits cPi * ofBits skWord) % F.order ctx.d) % F.order ctx.d).bits
      (⟨ctx.keyImage, c0, sWords.take signerIdx ++ sPi :: sWords.drop (signerIdx + 1)⟩, cache')

private theorem lsagSignWord_toFunc {F : DecodablePrimeOrderGroupFamily} {n : ℕ}
    (ctx : LSAGSignCtx F) (signerIdx : ℕ) (skWord : List Bool)
    (hki : ctx.keyImage = F.lsagKeyImage ctx.d ctx.hWord skWord)
    (hpre : F.lsagSignPrecheck ctx.d ctx.hWord ctx.ring signerIdx = true)
    (table : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep ctx.m q.2 s)
      (F.lsagSignWord n ctx.d ctx.m ctx.hWord ctx.ring ctx.msg signerIdx skWord) table).map
        (Prod.map id fun tbl y => tbl.lookup y) =
      (ProbComp.eval (F.lsagSignSampleCoins n ctx.d ctx.ring.length)).bind fun (u, sWords) =>
        lsagSignWithCoinsFunc ctx signerIdx skWord u sWords (fun y => table.lookup y) := by
  rw [lsagSignWord, ite_eq_left hpre]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  dsimp only [lsagSignWithCoinsFunc]
  rw [hki, ← lsagHashStep_toFunc, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  simp only [Function.comp_def, Prod.map, id_eq, lsagSignLoop]
  rw [← hki, ← lsagSignFuncLoop_eq_runWith, PMF.map_comp]
  congr 1 with ⟨⟨_, _, _⟩, _⟩

/-- Deterministic functional-cache loop consuming pre-sampled `BitString ctx.m` values `cSeq`. -/
private def lsagSignDetLoop {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (signerIdx : ℕ) (sWords : List (List Bool)) :
    (steps : ℕ) → (Fin steps → BitString ctx.m) → ℕ × List Bool × List Bool →
      (List Bool → Option (List Bool)) →
      (ℕ × List Bool × List Bool) × (List Bool → Option (List Bool))
  | 0, _, st, cache => (st, cache)
  | steps + 1, cSeq, (t, c, c0), cache =>
    let pos := (signerIdx + 1 + t) % ctx.ring.length
    let c0Next := if pos == 0 then c else c0
    let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage
      (ctx.ring.getD pos []) (sWords.getD pos []) c
    let x := lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2
    let (ans, cache') := match cache x with
      | some a => (a, cache)
      | none =>
        let a := List.ofFn (cSeq 0)
        (a, Function.update cache x (some a))
    lsagSignDetLoop ctx signerIdx sWords steps (Fin.tail cSeq)
      (t + 1, ans.take ctx.m, c0Next) cache'

private theorem lsagSignFuncLoop_eq_iid {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (signerIdx : ℕ) (sWords : List (List Bool)) : ∀ (steps : ℕ)
      (st : ℕ × List Bool × List Bool) (cache : List Bool → Option (List Bool)),
      lsagSignFuncLoop ctx signerIdx sWords steps st cache =
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) steps).map fun cSeq =>
          lsagSignDetLoop ctx signerIdx sWords steps cSeq st cache
  | 0, st, cache => by simp [lsagSignFuncLoop, lsagSignDetLoop, PMF.iid, PMF.pure_map]
  | steps + 1, (t, c, c0), cache => by
    dsimp only [lsagSignFuncLoop, lsagSignFuncStep, lsagSignDetLoop]
    rw [PMF.iid]
    change _ = PMF.map _ ((PMF.uniformOfFintype (BitString ctx.m)).bind fun a =>
      PMF.map (Fin.cons (α := fun _ => BitString ctx.m) a)
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) steps))
    rw [PMF.map_bind]
    cases hlu : cache (lsagHashPointWord ctx.ring ctx.keyImage ctx.msg
        (F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage
          (ctx.ring.getD ((signerIdx + 1 + t) % ctx.ring.length) [])
          (sWords.getD ((signerIdx + 1 + t) % ctx.ring.length) []) c).1
        (F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage
          (ctx.ring.getD ((signerIdx + 1 + t) % ctx.ring.length) [])
          (sWords.getD ((signerIdx + 1 + t) % ctx.ring.length) []) c).2) with
    | some a =>
      simp only [lsagHashStepFunc, hlu, PMF.pure_map, PMF.pure_bind,
        lsagSignFuncLoop_eq_iid ctx signerIdx sWords steps _ cache,
        PMF.map_comp, Function.comp_def, Fin.tail_cons, PMF.bind_const]
    | none =>
      simp only [lsagHashStepFunc, hlu, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun cNew => ?_)
      rw [PMF.map_comp]
      simp only [Function.comp_def, Fin.cons_zero, Fin.tail_cons]
      exact lsagSignFuncLoop_eq_iid ctx signerIdx sWords steps _ _

private def rotateChal {m k : ℕ} [NeZero k] (π : Fin k) (c0 : BitString m)
    (cSeq : Fin (k - 1) → BitString m) : Fin k → BitString m := fun i =>
  let r := (i - (π + 1)).val
  if hr : r = 0 then c0 else cSeq ⟨r - 1, by have := (i - (π + 1)).isLt; omega⟩

private theorem bind_rotateChal_eq_iid {α : Type} (m : ℕ) {k : ℕ} (hk : 0 < k) (π : Fin k)
    (f : (Fin k → BitString m) → PMF α) :
    ((PMF.uniformOfFintype (BitString m)).bind fun c0 =>
      (PMF.iid (PMF.uniformOfFintype (BitString m)) (k - 1)).bind fun cSeq =>
        f (@rotateChal m k ⟨hk.ne'⟩ π c0 cSeq)) =
      (PMF.iid (PMF.uniformOfFintype (BitString m)) k).bind f := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hcons : ∀ c0 (cSeq : Fin ((k' + 1) - 1) → BitString m),
      rotateChal π c0 cSeq = fun i =>
        Fin.cons (α := fun _ => BitString m) c0 (fun j : Fin k' => cSeq j) (i - (π + 1)) := by
    intro c0 cSeq
    funext i
    dsimp only [rotateChal]
    split_ifs with hr
    · have h0 : i - (π + 1) = 0 := Fin.ext hr
      rw [h0, Fin.cons_zero]
    · let j : Fin k' := ⟨(i - (π + 1)).val - 1, by have := (i - (π + 1)).isLt; omega⟩
      have hj : i - (π + 1) = j.succ := Fin.ext (by simp [j]; omega)
      simp only [hj, Fin.cons_succ]
      rfl
  have hL :
      ((PMF.uniformOfFintype (BitString m)).bind fun c0 =>
        (PMF.iid (PMF.uniformOfFintype (BitString m)) ((k' + 1) - 1)).bind fun cSeq =>
          f (rotateChal π c0 cSeq)) =
        ((PMF.iid (PMF.uniformOfFintype (BitString m)) (k' + 1)).map
          (fun c i => c (Equiv.subRight (π + 1) i))).bind f := by
    rw [PMF.iid]
    simp only [pmf_norm, Function.comp_def, hcons]
    rfl
  rw [hL, PMF.bind_map, PMF.iid_uniformOfFintype]
  exact (PMF.uniformOfFintype_bind_equiv
    ((Equiv.subRight (π + 1)).symm.arrowCongr (Equiv.refl (BitString m))) f).trans
    (by rw [← PMF.iid_uniformOfFintype])

/-- Canonical random-oracle query point `t ∈ Fin ctx.ring.length` for `(u, sVec, cIdeal)`.
At `t = π`, commit is `(u • g, u • h)`; elsewhere it uses `sVec t` and `cIdeal t`. -/
private def lsagSimPoint {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (π : Fin ctx.ring.length) (u : ZMod (F.order ctx.d))
    (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) (t : Fin ctx.ring.length) : List Bool :=
  if t = π then
    lsagHashPointWord ctx.ring ctx.keyImage ctx.msg
      (F.smul (ctx.d, u.val, F.encode ctx.d (F.generator ctx.d)))
      (F.smul (ctx.d, u.val, ctx.hWord))
  else
    let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage
      (ctx.ring.getD t.val []) ((sVec t).val.bits) (List.ofFn (cIdeal t))
    lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2

private def IsGoodSimPoints {k : ℕ} (cache : List Bool → Option (List Bool))
    (pts : Fin k → List Bool) : Prop :=
  (∀ t : Fin k, cache (pts t) = none) ∧ Function.Injective pts

private theorem lsagInsertFunc_eq_find_of_good :
    ∀ (entries : List (List Bool × List Bool)) (cache : List Bool → Option (List Bool)),
      (∀ p ∈ entries, cache p.1 = none) → (entries.map Prod.fst).Nodup →
      lsagInsertFunc entries cache = fun y =>
        match entries.find? (fun p => p.1 == y) with
        | some p => some p.2
        | none => cache y
  | [], _, _, _ => funext fun _ => rfl
  | (k, v) :: rest, cache, hmiss, hnodup => by
    have hk : cache k = none := hmiss (k, v) List.mem_cons_self
    have hnodup' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
    have hnk : ∀ p ∈ rest, p.1 ≠ k := fun p hp heq =>
      (List.nodup_cons.mp hnodup).1 (List.mem_map.mpr ⟨p, hp, heq⟩)
    have hmiss' : ∀ p ∈ rest, Function.update cache k (some v) p.1 = none := fun p hp => by
      rw [Function.update_of_ne (hnk p hp)]
      exact hmiss p (List.mem_cons_of_mem _ hp)
    have ih := lsagInsertFunc_eq_find_of_good rest (Function.update cache k (some v)) hmiss' hnodup'
    dsimp only [lsagInsertFunc]
    rw [hk, ih]
    funext y
    by_cases hy : k = y
    · subst hy
      have hnone : rest.find? (fun p => p.1 == k) = none :=
        List.find?_eq_none.mpr fun p hp => by simp [hnk p hp]
      simp [hnone]
    · simp only [List.find?_cons, beq_false_of_ne hy]
      cases rest.find? (fun p => p.1 == y) with
      | some p => rfl
      | none => simp [Function.update_of_ne (Ne.symm hy)]

private theorem rotateChal_step_zero {m k : ℕ} [NeZero k] (π : Fin k) (c0 : BitString m)
    (cSeq : Fin (k - 1) → BitString m) :
    rotateChal π c0 cSeq (π + 1) = c0 := by
  simp [rotateChal]

private theorem rotateChal_step_succ {m k : ℕ} [NeZero k] (π : Fin k) (c0 : BitString m)
    (cSeq : Fin (k - 1) → BitString m) (t : Fin (k - 1)) :
    rotateChal π c0 cSeq
      ⟨(π.val + 1 + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ = cSeq t := by
  have heq : (⟨(π.val + 1 + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) - (π + 1) =
      ⟨t.val + 1, by have := t.isLt; omega⟩ := by
    have h1 : (⟨(π.val + 1 + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) =
        π + 1 + ⟨t.val + 1, by have := t.isLt; omega⟩ := by
      ext
      simp [Fin.add_def, Nat.add_assoc]
    rw [h1, add_sub_cancel_left]
  dsimp only [rotateChal]
  split_ifs with h
  · rw [heq] at h
    simp at h
  · congr 1
    exact Fin.ext (by simp [heq])

/-- Cache reached after inserting `π` and the next `j` ring positions in cyclic order,
characterized cleanly by cyclic distance `(t - π).val ≤ j`. -/
private noncomputable def stepCache (cache0 : List Bool → Option (List Bool)) {m k : ℕ} [NeZero k]
    (pts : Fin k → List Bool) (cIdeal : Fin k → BitString m) (π : Fin k)
    (j : ℕ) : List Bool → Option (List Bool) :=
  fun y =>
    if h : ∃ t : Fin k, pts t = y ∧ (t - π).val ≤ j
    then some (List.ofFn (cIdeal (h.choose + 1)))
    else cache0 y

private theorem stepCache_zero_eq {cache0 : List Bool → Option (List Bool)} {m k : ℕ}
    [NeZero k] (pts : Fin k → List Bool) (cIdeal : Fin k → BitString m) (π : Fin k) :
    Function.update cache0 (pts π) (some (List.ofFn (cIdeal (π + 1)))) =
      stepCache cache0 pts cIdeal π 0 := by
  funext y
  have hiff : ∀ t : Fin k, (t - π).val ≤ 0 ↔ t = π := fun t => by
    rw [Nat.le_zero, ← Fin.val_zero (n := k), Fin.val_inj, sub_eq_zero]
  by_cases hy : y = pts π
  · subst hy
    rw [Function.update_self]
    dsimp only [stepCache]
    split_ifs with h
    · rw [(hiff h.choose).mp h.choose_spec.2]
    · exact absurd ⟨π, rfl, (hiff π).mpr rfl⟩ h
  · rw [Function.update_of_ne hy]
    dsimp only [stepCache]
    split_ifs with h
    · exact absurd ((hiff h.choose).mp h.choose_spec.2 ▸ h.choose_spec.1.symm) hy
    · rfl

private theorem stepCache_eq_update {cache0 : List Bool → Option (List Bool)} {m k : ℕ}
    [NeZero k] {pts : Fin k → List Bool} (hgood : IsGoodSimPoints cache0 pts)
    (cIdeal : Fin k → BitString m) (π : Fin k) (j : ℕ) (hj : j < k - 1) :
    let t := (⟨(π.val + 1 + j) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k)
    stepCache cache0 pts cIdeal π j (pts t) = none ∧
      Function.update (stepCache cache0 pts cIdeal π j) (pts t)
        (some (List.ofFn (cIdeal (t + 1)))) =
      stepCache cache0 pts cIdeal π (j + 1) := by
  intro t
  have hsub : t - π = ⟨j + 1, by omega⟩ := by
    have htEq : t = π + ⟨j + 1, by omega⟩ := by
      ext
      simp [t, Fin.add_def, Nat.add_assoc, Nat.add_comm 1 j]
    rw [htEq, add_sub_cancel_left]
  refine ⟨?_, funext fun y => ?_⟩
  · dsimp only [stepCache]
    split_ifs with h
    · have hrt := hgood.2 h.choose_spec.1
      have hle := h.choose_spec.2
      rw [hrt, hsub] at hle
      simp at hle
    · exact hgood.1 t
  · by_cases hy : y = pts t
    · subst hy
      rw [Function.update_self]
      dsimp only [stepCache]
      split_ifs with h
      · rw [hgood.2 h.choose_spec.1]
      · exact absurd ⟨t, rfl, by rw [hsub]⟩ h
    · simp only [Function.update_of_ne hy, stepCache]
      split_ifs with h₁ h₂ h₂
      · rw [hgood.2 (h₁.choose_spec.1.trans h₂.choose_spec.1.symm)]
      · exact absurd ⟨h₁.choose, h₁.choose_spec.1, Nat.le_succ_of_le h₁.choose_spec.2⟩ h₂
      · rcases Nat.le_succ_iff.mp h₂.choose_spec.2 with hle | heq
        · exact absurd ⟨h₂.choose, h₂.choose_spec.1, hle⟩ h₁
        · have hsubEq : h₂.choose - π = t - π := Fin.ext (by rw [heq, hsub])
          have htEq : h₂.choose = t := sub_left_injective hsubEq
          exact absurd (htEq ▸ h₂.choose_spec.1.symm) hy
      · rfl

private theorem lsagSignDetLoop_c0_ite {m k : ℕ} [NeZero k] (π : Fin k)
    (cIdeal : Fin k → BitString m) (c0Acc : List Bool) (j : ℕ) (hjLt : j < k - 1) :
    let tFin : Fin k := ⟨(π.val + 1 + j) % k, Nat.mod_lt _ (NeZero.pos k)⟩
    (if ∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0 then List.ofFn (cIdeal 0) else
      if ((π.val + 1 + j) % k == 0) = true then List.ofFn (cIdeal tFin) else c0Acc) =
      if ∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0 then
        List.ofFn (cIdeal 0)
      else c0Acc := by
  intro tFin
  have hsplit : (∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0) ↔
      ((π.val + 1 + j) % k = 0 ∨ ∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0) :=
    ⟨fun ⟨i, hi2, hi1, hi0⟩ =>
      (Nat.eq_or_lt_of_le hi1).elim (fun h => Or.inl (h ▸ hi0)) fun h => Or.inr ⟨i, hi2, h, hi0⟩,
     fun h => h.elim (fun h0 => ⟨j, hjLt, le_rfl, h0⟩) fun ⟨i, hi2, hi1, hi0⟩ =>
      ⟨i, hi2, by omega, hi0⟩⟩
  by_cases h0 : (π.val + 1 + j) % k = 0
  · have ht0 : tFin = 0 := Fin.ext h0
    have hex : ∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0 := ⟨j, hjLt, le_rfl, h0⟩
    simp [h0, ht0, hex]
  · have hiff : (∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0) ↔
        (∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0) := by
      rw [hsplit]
      simp [h0]
    rw [beq_false_of_ne h0]
    by_cases h1 : ∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0
    · simp only [h1, ite_true, hiff.mp h1]
    · simp only [h1, ite_false, Bool.false_eq_true,
        show ¬∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0 from fun h => h1 (hiff.mpr h)]

private theorem lsagSignDetLoop_step_eq {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length) (u : ZMod (F.order ctx.d))
    (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (c0 : BitString ctx.m) (cSeq : Fin (ctx.ring.length - 1) → BitString ctx.m)
    (cache0 : List Bool → Option (List Bool)) {steps j : ℕ}
    (hj : j + (steps + 1) = ctx.ring.length - 1) (c0Acc : List Bool)
    (hgood : IsGoodSimPoints cache0 (lsagSimPoint ctx π u sVec (rotateChal π c0 cSeq))) :
    let cIdeal := rotateChal π c0 cSeq
    let pts := lsagSimPoint ctx π u sVec cIdeal
    let tFin : Fin ctx.ring.length :=
      ⟨(π.val + 1 + j) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩
    lsagSignDetLoop ctx π.val (List.ofFn fun i => (sVec i).val.bits) (steps + 1)
      (fun t => cSeq ⟨j + t.val, by omega⟩) (j, List.ofFn (cIdeal tFin), c0Acc)
      (stepCache cache0 pts cIdeal π j) =
      lsagSignDetLoop ctx π.val (List.ofFn fun i => (sVec i).val.bits) steps
        (fun t => cSeq ⟨j + 1 + t.val, by omega⟩)
        (j + 1,
          List.ofFn (cIdeal ⟨(π.val + 1 + (j + 1)) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩),
          if ((π.val + 1 + j) % ctx.ring.length == 0) = true then
            List.ofFn (cIdeal tFin) else c0Acc)
        (stepCache cache0 pts cIdeal π (j + 1)) := by
  intro cIdeal pts tFin
  have hjLt : j < ctx.ring.length - 1 := by omega
  have hk := NeZero.pos ctx.ring.length
  have htNePi : tFin ≠ π := fun h => by
    have hsub : tFin - π = ⟨j + 1, by omega⟩ := by
      have htEq : tFin = π + ⟨j + 1, by omega⟩ := by
        ext
        simp [tFin, Fin.add_def, Nat.add_assoc, Nat.add_comm 1 j]
      rw [htEq, add_sub_cancel_left]
    rw [h, sub_self] at hsub
    have h0 := congrArg Fin.val hsub
    simp at h0
  have hxEq : lsagHashPointWord ctx.ring ctx.keyImage ctx.msg
      (F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage (ctx.ring.getD tFin.val [])
        ((List.ofFn fun i => (sVec i).val.bits).getD tFin.val []) (List.ofFn (cIdeal tFin))).1
      (F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage (ctx.ring.getD tFin.val [])
        ((List.ofFn fun i => (sVec i).val.bits).getD tFin.val []) (List.ofFn (cIdeal tFin))).2 =
      pts tFin := by
    simp [pts, lsagSimPoint, htNePi, List.getD_eq_getElem?_getD, tFin.isLt]
  obtain ⟨hmissJ, hupdJ⟩ := stepCache_eq_update hgood cIdeal π j hjLt
  have hid : (⟨(π.val + 1 + j + 1) % ctx.ring.length, Nat.mod_lt _ hk⟩ : Fin ctx.ring.length) =
      tFin + 1 := Fin.ext (by simp [tFin, Fin.add_def, Nat.add_assoc])
  have hansEq : List.ofFn (cSeq ⟨j, hjLt⟩) = List.ofFn (cIdeal (tFin + 1)) :=
    congrArg List.ofFn (hid ▸ rotateChal_step_succ π c0 cSeq ⟨j, hjLt⟩).symm
  have htake : (List.ofFn (cSeq ⟨j, hjLt⟩)).take ctx.m =
      List.ofFn (cIdeal ⟨(π.val + 1 + (j + 1)) % ctx.ring.length, Nat.mod_lt _ hk⟩) := by
    rw [hansEq, List.take_of_length_le (by simp)]
    exact congrArg (List.ofFn ∘ cIdeal) hid.symm
  have htail : (Fin.tail fun t : Fin (steps + 1) => cSeq ⟨j + t.val, by omega⟩) =
      fun t : Fin steps => cSeq ⟨j + 1 + t.val, by omega⟩ :=
    funext fun t => congrArg cSeq (Fin.ext (by dsimp [Fin.tail]; omega))
  dsimp only [lsagSignDetLoop]
  rw [show (π.val + 1 + j) % ctx.ring.length = tFin.val from rfl, hxEq, hmissJ]
  simp only [Fin.val_zero, Nat.add_zero]
  rw [htake, hansEq, hupdJ, htail]

private theorem lsagSignDetLoop_agree {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length) (u : ZMod (F.order ctx.d))
    (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (c0 : BitString ctx.m) (cSeq : Fin (ctx.ring.length - 1) → BitString ctx.m)
    (cache0 : List Bool → Option (List Bool)) :
    let cIdeal := rotateChal π c0 cSeq
    let pts := lsagSimPoint ctx π u sVec cIdeal
    IsGoodSimPoints cache0 pts →
    ∀ (steps j : ℕ) (hj : j + steps = ctx.ring.length - 1) (c0Acc : List Bool),
      let posJ : Fin ctx.ring.length :=
        ⟨(π.val + 1 + j) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩
      let c0Final := if ∃ i < ctx.ring.length - 1, j ≤ i ∧ (π.val + 1 + i) % ctx.ring.length = 0
        then List.ofFn (cIdeal 0) else c0Acc
      lsagSignDetLoop ctx π.val (List.ofFn fun i => (sVec i).val.bits) steps
        (fun t => cSeq ⟨j + t.val, by omega⟩) (j, List.ofFn (cIdeal posJ), c0Acc)
        (stepCache cache0 pts cIdeal π j) =
        ((ctx.ring.length - 1, List.ofFn (cIdeal π), c0Final),
          stepCache cache0 pts cIdeal π (ctx.ring.length - 1)) := by
  intro cIdeal pts hgood steps
  induction steps with
  | zero =>
    intro j hj c0Acc
    obtain rfl : j = ctx.ring.length - 1 := by omega
    have hpos := NeZero.pos ctx.ring.length
    have hpi : (⟨(π.val + 1 + (ctx.ring.length - 1)) % ctx.ring.length, Nat.mod_lt _ hpos⟩ :
        Fin ctx.ring.length) = π := Fin.ext (by
      have h : π.val + 1 + (ctx.ring.length - 1) = π.val + ctx.ring.length := by omega
      change (π.val + 1 + (ctx.ring.length - 1)) % ctx.ring.length = π.val
      rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt π.isLt])
    have hex : ¬∃ i < ctx.ring.length - 1, ctx.ring.length - 1 ≤ i ∧
        (π.val + 1 + i) % ctx.ring.length = 0 := by rintro ⟨i, hi2, hi1, -⟩; omega
    dsimp only [lsagSignDetLoop]
    rw [hpi]
    simp only [hex, ite_false]
  | succ steps ih =>
    intro j hj c0Acc
    dsimp only
    rw [lsagSignDetLoop_step_eq ctx π u sVec c0 cSeq cache0 hj c0Acc hgood, ih (j + 1) (by omega) _]
    exact congrArg (fun x => ((ctx.ring.length - 1, List.ofFn (cIdeal π), x), _))
      (lsagSignDetLoop_c0_ite π cIdeal c0Acc j (by omega))

private theorem lsagIdealEntry_eq_simPoint {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (h : F.Carrier ctx.d) (sk : ZMod (F.order ctx.d))
    (hh : ctx.hWord = F.encode ctx.d h) (hki : ctx.keyImage = F.encode ctx.d (sk • h))
    (π : Fin ctx.ring.length)
    (hpk : ctx.ring.getD π.val [] = F.encode ctx.d (sk • F.generator ctx.d))
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) (t : Fin ctx.ring.length) :
    let sIdeal := Function.update sVec π
      (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk)
    let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage (ctx.ring.getD t.val [])
      ((List.ofFn fun i => (sIdeal i).val.bits).getD t.val [])
      ((List.ofFn fun i => List.ofFn (cIdeal i)).getD t.val [])
    lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2 =
      lsagSimPoint ctx π u sVec cIdeal t := by
  intro sIdeal commit
  have hsGet : (List.ofFn fun i : Fin ctx.ring.length => (sIdeal i).val.bits).getD t.val [] =
      (sIdeal t).val.bits := by simp [List.getD_eq_getElem?_getD, t.isLt]
  have hcGet : (List.ofFn fun i : Fin ctx.ring.length => List.ofFn (cIdeal i)).getD t.val [] =
      List.ofFn (cIdeal t) := by simp [List.getD_eq_getElem?_getD, t.isLt]
  dsimp only [commit]
  rw [hsGet, hcGet]
  by_cases ht : t = π
  · subst ht
    have : NeZero (F.order ctx.d) := ⟨(F.prime_order ctx.d).ne_zero⟩
    simp only [lsagSimPoint, ite_true, sIdeal, Function.update_self, lsagStepCommitWord, hpk,
      ofBits_bits, ZMod.natCast_zmod_val, F.smul_encode, F.add_encode, hh, hki]
    congr 1 <;>
    · congr 1
      rw [← mul_smul, ← add_smul, sub_add_cancel]
  · simp only [lsagSimPoint, show (t = π) = False from eq_false ht, ite_false, sIdeal,
      Function.update_of_ne ht]

private theorem lsagIdealEntries_find_some {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (h : F.Carrier ctx.d) (sk : ZMod (F.order ctx.d))
    (hh : ctx.hWord = F.encode ctx.d h) (hki : ctx.keyImage = F.encode ctx.d (sk • h))
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length)
    (hpk : ctx.ring.getD π.val [] = F.encode ctx.d (sk • F.generator ctx.d))
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m)
    (hinj : Function.Injective (lsagSimPoint ctx π u sVec cIdeal))
    (t0 : Fin ctx.ring.length) :
    let pts := lsagSimPoint ctx π u sVec cIdeal
    let sIdeal := Function.update sVec π
      (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk)
    let entries := F.lsagIdealEntries ctx.d ctx.hWord ctx.keyImage ctx.ring ctx.msg
      (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (cIdeal i))
    entries.find? (fun p => p.1 == pts t0) = some (pts t0, List.ofFn (cIdeal (t0 + 1))) := by
  intro pts sIdeal entries
  have hk := NeZero.pos ctx.ring.length
  have hiLt : t0.val < entries.length := by simp [entries, t0.isLt]
  refine List.find?_eq_some_iff_getElem.mpr ⟨by simp, t0.val, hiLt, ?_, fun j hj => ?_⟩
  · have he := lsagIdealEntry_eq_simPoint ctx h sk hh hki π hpk u sVec cIdeal t0
    have hid : (⟨(t0.val + 1) % ctx.ring.length, Nat.mod_lt _ hk⟩ : Fin ctx.ring.length) = t0 + 1 :=
      Fin.ext (by simp [Fin.add_def])
    have hc : (List.ofFn fun i : Fin ctx.ring.length => List.ofFn (cIdeal i)).getD
        ((t0.val + 1) % ctx.ring.length) [] = List.ofFn (cIdeal (t0 + 1)) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.mod_lt _ hk,
        dite_true, Option.getD_some]
      exact congrArg (List.ofFn ∘ cIdeal) hid
    simp only [entries, lsagIdealEntries, List.getElem_map, List.getElem_range]
    dsimp only at he
    rw [he, hc]
  · have hjLt : j < ctx.ring.length := by simp [entries] at hiLt; omega
    have he := lsagIdealEntry_eq_simPoint ctx h sk hh hki π hpk u sVec cIdeal ⟨j, hjLt⟩
    simp only [entries, lsagIdealEntries, List.getElem_map, List.getElem_range]
    dsimp only at he
    rw [he]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    intro hEq
    have hval := congrArg Fin.val (hinj hEq)
    simp at hval
    omega

private theorem lsagIdealEntries_to_stepCache {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (h : F.Carrier ctx.d) (sk : ZMod (F.order ctx.d))
    (hh : ctx.hWord = F.encode ctx.d h) (hki : ctx.keyImage = F.encode ctx.d (sk • h))
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length)
    (hpk : ctx.ring.getD π.val [] = F.encode ctx.d (sk • F.generator ctx.d))
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) (cache0 : List Bool → Option (List Bool)) :
    let pts := lsagSimPoint ctx π u sVec cIdeal
    let sIdeal := Function.update sVec π
      (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk)
    let entries := F.lsagIdealEntries ctx.d ctx.hWord ctx.keyImage ctx.ring ctx.msg
      (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (cIdeal i))
    IsGoodSimPoints cache0 pts →
    lsagInsertFunc entries cache0 = stepCache cache0 pts cIdeal π (ctx.ring.length - 1) := by
  intro pts sIdeal entries hgood
  have hmap : entries.map Prod.fst = List.ofFn pts :=
    List.ext_getElem (by simp [entries]) fun i hi _ => by
      simp only [entries, lsagIdealEntries, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact lsagIdealEntry_eq_simPoint ctx h sk hh hki π hpk u sVec cIdeal
        ⟨i, by simpa [entries] using hi⟩
  have hnodup : (entries.map Prod.fst).Nodup := by rw [hmap, List.nodup_ofFn]; exact hgood.2
  have hmiss : ∀ p ∈ entries, cache0 p.1 = none := fun p hp => by
    obtain ⟨t, ht⟩ := List.mem_ofFn.mp (hmap ▸ List.mem_map_of_mem hp)
    exact ht ▸ hgood.1 t
  rw [lsagInsertFunc_eq_find_of_good entries cache0 hmiss hnodup]
  funext y
  by_cases hy : ∃ t : Fin ctx.ring.length, pts t = y
  · obtain ⟨t0, rfl⟩ := hy
    have hfind := lsagIdealEntries_find_some ctx h sk hh hki π hpk u sVec cIdeal hgood.2 t0
    dsimp only [stepCache]
    rw [hfind]
    split_ifs with h
    · rw [hgood.2 h.choose_spec.1]
    · exact absurd ⟨t0, rfl, Nat.le_sub_one_of_lt (t0 - π).isLt⟩ h
  · have hnone : entries.find? (fun p => p.1 == y) = none := List.find?_eq_none.mpr fun p hp => by
      obtain ⟨t, ht⟩ := List.mem_ofFn.mp (hmap ▸ List.mem_map_of_mem hp)
      simp only [beq_iff_eq]
      exact fun hEq => hy ⟨t, ht.trans hEq⟩
    rw [hnone]
    dsimp only [stepCache]
    split_ifs with h
    · exact absurd ⟨h.choose, h.choose_spec.1⟩ hy
    · rfl

/-- Deterministic functional-cache execution of `lsagSignWithCoinsFunc` taking all `k` challenge
coins `(c0, cSeq)`. -/
private def lsagSignDetAllCoins {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (signerIdx : ℕ) (skWord : List Bool) (u : ℕ) (sWords : List (List Bool))
    (c0 : BitString ctx.m) (cSeq : Fin (ctx.ring.length - 1) → BitString ctx.m)
    (cache : List Bool → Option (List Bool)) :
    WordLSAGSig × (List Bool → Option (List Bool)) :=
  let lhs0 := F.smul (ctx.d, u, F.encode ctx.d (F.generator ctx.d))
  let rhs0 := F.smul (ctx.d, u, ctx.hWord)
  let x0 := lsagHashPointWord ctx.ring ctx.keyImage ctx.msg lhs0 rhs0
  let (ans0, cache1) := match cache x0 with
    | some ans => (ans, cache)
    | none =>
      let ans := List.ofFn c0
      (ans, Function.update cache x0 (some ans))
  let cStart := ans0.take ctx.m
  let c0Init := if signerIdx + 1 == ctx.ring.length then cStart else []
  let ((_, cPi, c0Rest), cache') := lsagSignDetLoop ctx signerIdx sWords
    (ctx.ring.length - 1) cSeq (0, cStart, c0Init) cache1
  let c0Out := if signerIdx == 0 then cPi else c0Rest
  let sPi := ((u + F.order ctx.d -
    (ofBits cPi * ofBits skWord) % F.order ctx.d) % F.order ctx.d).bits
  (⟨ctx.keyImage, c0Out, sWords.take signerIdx ++ sPi :: sWords.drop (signerIdx + 1)⟩, cache')

private theorem lsagSignWithCoinsFunc_eq_detAll {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (signerIdx : ℕ) (skWord : List Bool) (u : ℕ)
    (sWords : List (List Bool)) (cache : List Bool → Option (List Bool)) :
    lsagSignWithCoinsFunc ctx signerIdx skWord u sWords cache =
      (PMF.uniformOfFintype (BitString ctx.m)).bind fun c0 =>
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) (ctx.ring.length - 1)).map fun cSeq =>
          lsagSignDetAllCoins ctx signerIdx skWord u sWords c0 cSeq cache := by
  dsimp only [lsagSignWithCoinsFunc, lsagSignDetAllCoins]
  cases hlu : cache (lsagHashPointWord ctx.ring ctx.keyImage ctx.msg
      (F.smul (ctx.d, u, F.encode ctx.d (F.generator ctx.d))) (F.smul (ctx.d, u, ctx.hWord))) <;>
    simp [lsagHashStepFunc, hlu, lsagSignFuncLoop_eq_iid, PMF.map_comp,
      Function.comp_def, PMF.bind_const, PMF.bind_map]

/-- Deterministic signing parameterized directly by an ideal `Fin ctx.ring.length → BitString ctx.m`
vector. -/
private def lsagSignFromIdealCoins {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length) (skWord : List Bool)
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) (cache : List Bool → Option (List Bool)) :
    WordLSAGSig × (List Bool → Option (List Bool)) :=
  lsagSignDetAllCoins ctx π.val skWord u.val
    (List.ofFn fun i => (sVec i).val.bits) (cIdeal (π + 1))
    (fun t => cIdeal ⟨(π.val + 1 + t.val + 1) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩)
    cache

private theorem lsagSignWithCoinsFunc_eq_ideal_coins {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) [NeZero ctx.ring.length] (π : Fin ctx.ring.length) (skWord : List Bool)
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cache : List Bool → Option (List Bool)) :
    lsagSignWithCoinsFunc ctx π.val skWord u.val (List.ofFn fun i => (sVec i).val.bits) cache =
      (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).map fun cIdeal =>
        lsagSignFromIdealCoins ctx π skWord u sVec cIdeal cache := by
  rw [lsagSignWithCoinsFunc_eq_detAll]
  have hconv : ∀ c0 (cSeq : Fin (ctx.ring.length - 1) → BitString ctx.m),
      lsagSignDetAllCoins ctx π.val skWord u.val (List.ofFn fun i => (sVec i).val.bits)
          c0 cSeq cache =
        lsagSignFromIdealCoins ctx π skWord u sVec (rotateChal π c0 cSeq) cache := fun c0 cSeq => by
    dsimp only [lsagSignFromIdealCoins]
    rw [rotateChal_step_zero]
    congr 1
    exact funext fun t => (rotateChal_step_succ π c0 cSeq t).symm
  simp only [PMF.map, Function.comp_def, hconv]
  exact bind_rotateChal_eq_iid ctx.m (NeZero.pos ctx.ring.length) π
    (fun cIdeal => PMF.pure (lsagSignFromIdealCoins ctx π skWord u sVec cIdeal cache))

private theorem c0Out_eq_ideal_zero {k m : ℕ} [NeZero k] (π : Fin k)
    (cIdeal : Fin k → BitString m) :
    let cStart := List.ofFn (cIdeal (π + 1))
    let c0Init := if π.val + 1 == k then cStart else []
    let c0Final :=
      if ∃ i < k - 1, 0 ≤ i ∧ (π.val + 1 + i) % k = 0 then List.ofFn (cIdeal 0) else c0Init
    (if π.val == 0 then List.ofFn (cIdeal π) else c0Final) = List.ofFn (cIdeal 0) := by
  intro cStart c0Init c0Final
  by_cases h0 : π.val = 0
  · have hp : π = 0 := Fin.ext h0
    simp [hp]
  · have hk : 2 ≤ k := by have := π.isLt; omega
    have hex : ∃ i < k - 1, 0 ≤ i ∧ (π.val + 1 + i) % k = 0 := by
      refine ⟨k - (π.val + 1), by omega, Nat.zero_le _, ?_⟩
      by_cases hwrap : π.val + 1 = k
      · simp [hwrap]
      · rw [show π.val + 1 + (k - (π.val + 1)) = k by omega, Nat.mod_self]
    dsimp only [c0Final]
    simp only [beq_false_of_ne h0, Bool.false_eq_true, ite_false, hex, ite_true]

private theorem sPi_eq_sub (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (u sk : ZMod (F.order d)) (cPi : List Bool) :
    ((u.val + F.order d - (ofBits cPi * ofBits sk.val.bits) % F.order d) % F.order d).bits =
      (u - (ofBits cPi : ZMod (F.order d)) * sk).val.bits := by
  congr 1
  have hlt : (ofBits cPi * sk.val) % F.order d < F.order d :=
    Nat.mod_lt _ (F.prime_order d).pos
  rw [ofBits_bits, ← ZMod.val_natCast (n := F.order d), Nat.cast_sub (by omega),
    Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

private theorem rotateChal_self {m k : ℕ} [NeZero k] (π : Fin k) (cIdeal : Fin k → BitString m) :
    rotateChal π (cIdeal (π + 1))
      (fun t => cIdeal ⟨(π.val + 1 + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩) = cIdeal := by
  funext i
  dsimp only [rotateChal]
  split_ifs with hr
  · rw [sub_eq_zero.mp (Fin.ext hr)]
  · have hsum : (⟨(π.val + 1 + ((i - (π + 1)).val - 1) + 1) % k,
        Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) = (π + 1) + (i - (π + 1)) := by
      apply Fin.ext
      dsimp only
      rw [Fin.val_add, Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1
      omega
    rw [hsum, add_sub_cancel]

/-- Ideal simulation output from coins `x = (u, sVec, cIdeal)`. -/
private def lsagSimIdealOut {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length) (sk : ZMod (F.order ctx.d))
    (cache : List Bool → Option (List Bool))
    (x : LSAGSimCoins F ctx.d ctx.ring.length ctx.m) :
    WordLSAGSig × (List Bool → Option (List Bool)) :=
  let (u, sVec, cIdeal) := x
  let sIdeal := Function.update sVec π
    (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk)
  let entries := F.lsagIdealEntries ctx.d ctx.hWord ctx.keyImage ctx.ring ctx.msg
    (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (cIdeal i))
  (⟨ctx.keyImage, List.ofFn (cIdeal 0), List.ofFn fun i => (sIdeal i).val.bits⟩,
    lsagInsertFunc entries cache)

private theorem lsagSignFromIdealCoins_agree_on_good {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (h : F.Carrier ctx.d) (sk : ZMod (F.order ctx.d))
    (hh : ctx.hWord = F.encode ctx.d h) (hki : ctx.keyImage = F.encode ctx.d (sk • h))
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length)
    (hpk : ctx.ring.getD π.val [] = F.encode ctx.d (sk • F.generator ctx.d))
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) (cache0 : List Bool → Option (List Bool))
    (hgood : IsGoodSimPoints cache0 (lsagSimPoint ctx π u sVec cIdeal)) :
    lsagSignFromIdealCoins ctx π sk.val.bits u sVec cIdeal cache0 =
      lsagSimIdealOut ctx π sk cache0 (u, sVec, cIdeal) := by
  have hrot := rotateChal_self π cIdeal
  have hx0 : lsagHashPointWord ctx.ring ctx.keyImage ctx.msg
      (F.smul (ctx.d, u.val, F.encode ctx.d (F.generator ctx.d)))
      (F.smul (ctx.d, u.val, ctx.hWord)) = lsagSimPoint ctx π u sVec cIdeal π := by
    simp [lsagSimPoint]
  have hloop := lsagSignDetLoop_agree ctx π u sVec (cIdeal (π + 1))
    (fun t => cIdeal ⟨(π.val + 1 + t.val + 1) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩)
    cache0 (by rwa [hrot]) (ctx.ring.length - 1) 0 (by simp)
    (if π.val + 1 == ctx.ring.length then (List.ofFn (cIdeal (π + 1))).take ctx.m else [])
  dsimp only at hloop
  rw [hrot] at hloop
  have hpos0 : (⟨(π.val + 1 + 0) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩ :
      Fin ctx.ring.length) = π + 1 := Fin.ext (by simp [Fin.add_def])
  rw [hpos0, ← stepCache_zero_eq _ cIdeal π] at hloop
  dsimp only [lsagSignFromIdealCoins, lsagSignDetAllCoins, lsagSimIdealOut]
  rw [hx0, hgood.1 π]
  dsimp only
  have htake : (List.ofFn (cIdeal (π + 1))).take ctx.m = List.ofFn (cIdeal (π + 1)) :=
    List.take_of_length_le (by simp)
  rw [htake]
  rw [htake, show (fun t : Fin (ctx.ring.length - 1) =>
      cIdeal ⟨(π.val + 1 + (0 + t.val) + 1) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩) =
      fun t : Fin (ctx.ring.length - 1) =>
        cIdeal ⟨(π.val + 1 + t.val + 1) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩ from
      funext fun t => by simp] at hloop
  rw [hloop]
  dsimp only
  have hresp :
      (List.ofFn fun i : Fin ctx.ring.length => (sVec i).val.bits).take π.val ++
        (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk).val.bits ::
          (List.ofFn fun i : Fin ctx.ring.length => (sVec i).val.bits).drop (π.val + 1) =
        List.ofFn fun i : Fin ctx.ring.length =>
          (Function.update sVec π
            (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk) i).val.bits := by
    rw [← (List.set_eq_take_append_cons_drop ..).trans (ite_eq_left (by simp [π.isLt]))]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    by_cases h : i = π.val <;> simp [h, Fin.ext_iff, Ne.symm]
  rw [c0Out_eq_ideal_zero π cIdeal, sPi_eq_sub, hresp,
    lsagIdealEntries_to_stepCache ctx h sk hh hki π hpk u sVec cIdeal cache0 hgood]

/-! #### Collision-probability upper bound for `IsGoodSimPoints` -/

private theorem lsagSimPoint_inj_u {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (π : Fin ctx.ring.length) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) :
    Function.Injective fun u : ZMod (F.order ctx.d) => lsagSimPoint ctx π u sVec cIdeal π := by
  intro u₁ u₂ hEq
  simp only [lsagSimPoint, ite_true, lsagHashPointWord] at hEq
  have hlhs := congrArg WordLSAGHashQuery.lhs (encWordLSAGHashQuery.injective hEq)
  dsimp only at hlhs
  rw [F.smul_encode, F.smul_encode, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hlhs
  exact F.smul_generator_injective ctx.d (F.encode_injective ctx.d hlhs)

private theorem lsagSimPoint_inj_s {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (π t : Fin ctx.ring.length) (ht : t ≠ π)
    (hpkRing : ctx.ring.all (fun pk => F.isElem (ctx.d, pk)) = true)
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) :
    Function.Injective fun s : ZMod (F.order ctx.d) =>
      lsagSimPoint ctx π u (Function.update sVec t s) cIdeal t := by
  intro s₁ s₂ hEq
  have hpkMem : F.isElem (ctx.d, ctx.ring.getD t.val []) = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some]
    exact List.all_eq_true.mp hpkRing _ (List.getElem_mem t.isLt)
  obtain ⟨y, hy⟩ := (F.isElem_eq_true_iff ctx.d _).mp hpkMem
  simp only [lsagSimPoint, show (t = π) = False from eq_false ht, ite_false,
    Function.update_self, lsagStepCommitWord, lsagHashPointWord] at hEq
  have hlhs := congrArg WordLSAGHashQuery.lhs (encWordLSAGHashQuery.injective hEq)
  dsimp only at hlhs
  simp only [← hy, ofBits_bits, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val] at hlhs
  exact F.smul_generator_injective ctx.d (add_right_cancel (F.encode_injective ctx.d hlhs))

private theorem toOuterMeasure_uniform_mem_list_le {α β : Type} [Fintype α] [Nonempty α]
    {f : α → β} (hf : Function.Injective f) (L : List β) :
    (PMF.uniformOfFintype α).toOuterMeasure { a | f a ∈ L } ≤
      (L.length : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  let S : Finset α := Finset.univ.filter fun a => f a ∈ L
  have hsum : (∑ a : α, Set.indicator { a | f a ∈ L } (PMF.uniformOfFintype α) a) =
      (S.card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    simp only [S, Set.indicator, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply,
      Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  have hcard : S.card ≤ L.length :=
    (Finset.card_le_card_of_injOn f (fun a ha => by simpa [S] using ha) hf.injOn).trans
      (List.toFinset_card_le L)
  rw [hsum, div_eq_mul_inv]
  gcongr

private theorem toOuterMeasure_iid_coord_mem_list_le {α β : Type} [Fintype α] [Nonempty α]
    {k : ℕ} (t : Fin k) (g : (Fin k → α) → β) (L : (Fin k → α) → List β) {M : ℕ}
    (hLupd : ∀ v a, L (Function.update v t a) = L v)
    (hLlen : ∀ v, (L v).length ≤ M)
    (hg : ∀ v, Function.Injective fun a => g (Function.update v t a)) :
    (PMF.iid (PMF.uniformOfFintype α) k).toOuterMeasure { v | g v ∈ L v } ≤
      (M : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [← PMF.iid_bind_update (PMF.uniformOfFintype α) t]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun v => ?_
  calc ((PMF.uniformOfFintype α).map (Function.update v t)).toOuterMeasure { w | g w ∈ L w }
      = (PMF.uniformOfFintype α).toOuterMeasure { y | g (Function.update v t y) ∈ L v } := by
          rw [PMF.toOuterMeasure_map_apply]
          congr 1 with y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, hLupd v y]
    _ ≤ ((L v).length : ℝ≥0∞) / Fintype.card α := toOuterMeasure_uniform_mem_list_le (hg v) (L v)
    _ ≤ (M : ℝ≥0∞) / Fintype.card α := by gcongr; exact hLlen v

/-- Forbidden hash points before index `t`: previously cached `keys` plus prior ring points. -/
private def lsagSimPrevPts {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (keys : List (List Bool)) (t : Fin ctx.ring.length)
    (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) : List (List Bool) :=
  keys ++ (List.finRange t.val).map fun j =>
    let jFin : Fin ctx.ring.length := ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
    let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage (ctx.ring.getD jFin.val [])
      (sVec jFin).val.bits (List.ofFn (cIdeal jFin))
    lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2

private theorem toOuterMeasure_badPi_le {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    {b : ℕ} (π : Fin ctx.ring.length) (keys : List (List Bool)) (hkeys : keys.length ≤ b) :
    (lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m).toOuterMeasure
      { x | lsagSimPoint ctx π x.1 x.2.1 x.2.2 π ∈
        keys ++ ((List.finRange ctx.ring.length).filter (fun t => decide (t ≠ π))).map
          (lsagSimPoint ctx π x.1 x.2.1 x.2.2) } ≤
      ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d := by
  have hswap : lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).bind fun sVec =>
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).bind fun cIdeal =>
          (PMF.uniformOfFintype (ZMod (F.order ctx.d))).map fun u => (u, sVec, cIdeal) := by
    simp only [lsagSimCoinsPMF, PMF.map, Function.comp_def]
    pmf_swap
  rw [hswap]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun sVec =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun cIdeal => ?_
  let L : List (List Bool) :=
    keys ++ ((List.finRange ctx.ring.length).filter (fun t => decide (t ≠ π))).map fun t =>
      let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage (ctx.ring.getD t.val [])
        (sVec t).val.bits (List.ofFn (cIdeal t))
      lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2
  have hLlen : L.length ≤ b + ctx.ring.length := by
    simp only [L, List.length_append, List.length_map]
    have hfil := List.length_filter_le (fun t : Fin ctx.ring.length => decide (t ≠ π))
      (List.finRange ctx.ring.length)
    rw [List.length_finRange] at hfil
    omega
  have hpre :
      ((PMF.uniformOfFintype (ZMod (F.order ctx.d))).map fun u => (u, sVec, cIdeal)).toOuterMeasure
        { x | lsagSimPoint ctx π x.1 x.2.1 x.2.2 π ∈
          keys ++ ((List.finRange ctx.ring.length).filter (fun t => decide (t ≠ π))).map
            (lsagSimPoint ctx π x.1 x.2.1 x.2.2) } =
        (PMF.uniformOfFintype (ZMod (F.order ctx.d))).toOuterMeasure
          { u | lsagSimPoint ctx π u sVec cIdeal π ∈ L } := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1 with u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, L, List.mem_append, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor <;> rintro (h | ⟨t, ht, hpt⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, by simpa only [lsagSimPoint, ht, ite_false] using hpt⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, by simpa only [lsagSimPoint, ht, ite_false] using hpt⟩
  rw [hpre]
  calc (PMF.uniformOfFintype (ZMod (F.order ctx.d))).toOuterMeasure _
      ≤ (L.length : ℝ≥0∞) / Fintype.card (ZMod (F.order ctx.d)) :=
        toOuterMeasure_uniform_mem_list_le (lsagSimPoint_inj_u ctx π sVec cIdeal) L
    _ ≤ ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d := by
        rw [ZMod.card]
        gcongr

private theorem toOuterMeasure_badOther_le {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) {b : ℕ} (π t : Fin ctx.ring.length) (hne : t ≠ π)
    (hpkRing : ctx.ring.all (fun pk => F.isElem (ctx.d, pk)) = true)
    (keys : List (List Bool)) (hkeys : keys.length ≤ b) :
    (lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m).toOuterMeasure
      { x | t ≠ π ∧ lsagSimPoint ctx π x.1 x.2.1 x.2.2 t ∈
        lsagSimPrevPts ctx keys t x.2.1 x.2.2 } ≤
      ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d := by
  dsimp only [lsagSimCoinsPMF]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun u => ?_
  have hswap2 :
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).bind fun sVec =>
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).map fun cIdeal =>
          (u, sVec, cIdeal)) =
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).bind fun cIdeal =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).map fun sVec =>
            (u, sVec, cIdeal) := by
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
  rw [hswap2]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun cIdeal => ?_
  rw [PMF.toOuterMeasure_map_apply]
  have hset : ((fun sVec => (u, sVec, cIdeal)) ⁻¹'
      { x | t ≠ π ∧ lsagSimPoint ctx π x.1 x.2.1 x.2.2 t ∈
        lsagSimPrevPts ctx keys t x.2.1 x.2.2 }) =
      { sVec | lsagSimPoint ctx π u sVec cIdeal t ∈ lsagSimPrevPts ctx keys t sVec cIdeal } := by
    ext sVec
    simp [hne]
  rw [hset]
  calc (PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).toOuterMeasure _
      ≤ ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / Fintype.card (ZMod (F.order ctx.d)) :=
        toOuterMeasure_iid_coord_mem_list_le t
          (fun sVec => lsagSimPoint ctx π u sVec cIdeal t)
          (fun sVec => lsagSimPrevPts ctx keys t sVec cIdeal)
          (fun sVec a =>
            congrArg (keys ++ ·) (List.map_congr_left fun (j : Fin t.val) _ => by
              dsimp only
              rw [Function.update_of_ne (Fin.ne_of_val_ne j.isLt.ne)]))
          (fun sVec => by
            simp only [lsagSimPrevPts, List.length_append, List.length_map, List.length_finRange]
            have := t.isLt
            omega)
          (fun sVec => lsagSimPoint_inj_s ctx π t hne hpkRing u sVec cIdeal)
    _ = ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d := by rw [ZMod.card]

private theorem lsag_mem_badSim_union {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (π : Fin ctx.ring.length) (keys : List (List Bool))
    {cache0 : List Bool → Option (List Bool)} (hmiss : ∀ x, x ∉ keys → cache0 x = none) :
    { x : LSAGSimCoins F ctx.d ctx.ring.length ctx.m |
      ¬IsGoodSimPoints cache0 (lsagSimPoint ctx π x.1 x.2.1 x.2.2) } ⊆
      { x | lsagSimPoint ctx π x.1 x.2.1 x.2.2 π ∈
        keys ++ ((List.finRange ctx.ring.length).filter (fun t => decide (t ≠ π))).map
          (lsagSimPoint ctx π x.1 x.2.1 x.2.2) } ∪
      ⋃ t ∈ Finset.univ.erase π,
        { x | t ≠ π ∧ lsagSimPoint ctx π x.1 x.2.1 x.2.2 t ∈
          lsagSimPrevPts ctx keys t x.2.1 x.2.2 } := by
  rintro ⟨u, sVec, cIdeal⟩ hx
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    Finset.mem_erase, Finset.mem_univ, and_true] at hnot
  obtain ⟨hpi, hoth⟩ := hnot
  have hltOther : ∀ {a b : Fin ctx.ring.length}, a ≠ π → b ≠ π → a.val < b.val →
      lsagSimPoint ctx π u sVec cIdeal a = lsagSimPoint ctx π u sVec cIdeal b → False :=
    fun {a b} ha hb hlt hEq => by
    apply hoth b hb
    refine ⟨hb, List.mem_append_right _ (List.mem_map.mpr ⟨⟨a.val, hlt⟩, List.mem_finRange _, ?_⟩)⟩
    simpa only [lsagSimPoint, ha, ite_false] using hEq
  apply hx
  refine ⟨fun t => hmiss _ ?_, fun t₁ t₂ hEq => ?_⟩
  · by_cases ht : t = π
    · subst ht
      exact fun hmem => hpi (List.mem_append_left _ hmem)
    · exact fun hmem => hoth t ht ⟨ht, List.mem_append_left _ hmem⟩
  · by_cases h1 : t₁ = π <;> by_cases h2 : t₂ = π
    · exact h1.trans h2.symm
    · exact False.elim (hpi (List.mem_append_right _
        (List.mem_map.mpr ⟨t₂, by simp [h2], (h1 ▸ hEq).symm⟩)))
    · exact False.elim (hpi (List.mem_append_right _
        (List.mem_map.mpr ⟨t₁, by simp [h1], h2 ▸ hEq⟩)))
    · rcases lt_trichotomy t₁.val t₂.val with hlt | heq | hgt
      · exact False.elim (hltOther h1 h2 hlt hEq)
      · exact Fin.ext heq
      · exact False.elim (hltOther h2 h1 hgt hEq.symm)

private theorem toOuterMeasure_badSim_le {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length)
    (hpkRing : ctx.ring.all (fun pk => F.isElem (ctx.d, pk)) = true)
    {b : ℕ} {cache0 : List Bool → Option (List Bool)} (hc : IsBoundedCache b cache0) :
    (lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m).toOuterMeasure
      { x | ¬IsGoodSimPoints cache0 (lsagSimPoint ctx π x.1 x.2.1 x.2.2) } ≤
      (((ctx.ring.length * (b + ctx.ring.length) : ℕ) : ℝ≥0) / F.order ctx.d : ℝ≥0) := by
  rcases hc with ⟨keys, hkeys, hmiss⟩
  let μ := lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m
  let badPi : Set (LSAGSimCoins F ctx.d ctx.ring.length ctx.m) :=
    { x | lsagSimPoint ctx π x.1 x.2.1 x.2.2 π ∈
      keys ++ ((List.finRange ctx.ring.length).filter (fun t => decide (t ≠ π))).map
        (lsagSimPoint ctx π x.1 x.2.1 x.2.2) }
  let badOther (t : Fin ctx.ring.length) : Set (LSAGSimCoins F ctx.d ctx.ring.length ctx.m) :=
    { x | t ≠ π ∧ lsagSimPoint ctx π x.1 x.2.1 x.2.2 t ∈ lsagSimPrevPts ctx keys t x.2.1 x.2.2 }
  have hbi : μ.toOuterMeasure (badPi ∪ ⋃ t ∈ Finset.univ.erase π, badOther t) ≤
      μ.toOuterMeasure badPi + ∑ t ∈ Finset.univ.erase π, μ.toOuterMeasure (badOther t) :=
    le_trans (MeasureTheory.measure_union_le badPi _)
      (add_le_add le_rfl (MeasureTheory.measure_biUnion_finset_le (Finset.univ.erase π) badOther))
  refine (μ.toOuterMeasure.mono (lsag_mem_badSim_union ctx π keys hmiss)).trans (hbi.trans ?_)
  have hoth : ∑ t ∈ Finset.univ.erase π, μ.toOuterMeasure (badOther t) ≤
      ∑ _t ∈ Finset.univ.erase π, ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d :=
    Finset.sum_le_sum fun t ht =>
      toOuterMeasure_badOther_le ctx π t (Finset.mem_erase.mp ht).1 hpkRing keys hkeys
  calc _ ≤ ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d +
          ∑ _t ∈ Finset.univ.erase π, ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d :=
        add_le_add (toOuterMeasure_badPi_le ctx π keys hkeys) hoth
    _ = ((1 + (ctx.ring.length - 1) : ℕ) : ℝ≥0∞) *
          (((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ π), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ = (((ctx.ring.length * (b + ctx.ring.length) : ℕ) : ℝ≥0) / F.order ctx.d : ℝ≥0) := by
        have hk : 0 < ctx.ring.length := NeZero.pos ctx.ring.length
        rw [show 1 + (ctx.ring.length - 1) = ctx.ring.length by omega]
        push_cast
        rw [mul_div_assoc', mul_comm]

/-- Functional-cache view of `lsagSignIdeal`. -/
private noncomputable def lsagSignIdealFunc {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (cache : List Bool → Option (List Bool)) :
    PMF (WordLSAGSig × (List Bool → Option (List Bool))) := do
  let sVec ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length
  let cVec ← PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length
  let sWords := List.ofFn fun i => (sVec i).val.bits
  let cWords := List.ofFn fun i => List.ofFn (cVec i)
  let entries := F.lsagIdealEntries ctx.d ctx.hWord ctx.keyImage ctx.ring ctx.msg sWords cWords
  return (⟨ctx.keyImage, cWords.getD 0 [], sWords.take ctx.ring.length⟩,
    lsagInsertFunc entries cache)

private theorem lsagSignIdeal_toFunc {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (table : List (List Bool × List Bool)) :
    (F.lsagSignIdeal ctx.d ctx.m ctx.hWord ctx.keyImage ctx.ring ctx.msg table).map
        (Prod.map id fun tbl y => tbl.lookup y) =
      lsagSignIdealFunc ctx (fun y => table.lookup y) := by
  simp only [lsagSignIdeal, lsagSignIdealFunc, lsagSignIdealWithCoins, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun sVec => congrArg (PMF.bind _) (funext fun cVec => ?_))
  simp only [Prod.map, id_eq]
  congr 1
  congr 1
  exact funext (lookup_lsagInsertFreshTable _ _)

private theorem lsagSignIdealFromCoins_eq_func {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (sk : ZMod (F.order ctx.d)) [NeZero ctx.ring.length]
    (π : Fin ctx.ring.length) (cache : List Bool → Option (List Bool)) :
    (lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m).map (lsagSimIdealOut ctx π sk cache) =
      lsagSignIdealFunc ctx cache := by
  simp only [lsagSimCoinsPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hswap :
      ((PMF.uniformOfFintype (ZMod (F.order ctx.d))).bind fun u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).bind fun sVec =>
          (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).map fun cIdeal =>
            lsagSimIdealOut ctx π sk cache (u, sVec, cIdeal)) =
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).bind fun cIdeal =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).bind fun sVec =>
            (PMF.uniformOfFintype (ZMod (F.order ctx.d))).map fun u =>
              lsagSimIdealOut ctx π sk cache (u, sVec, cIdeal) := by
    simp only [PMF.map, Function.comp_def]
    pmf_swap
  rw [hswap]
  conv_rhs =>
    simp only [lsagSignIdealFunc, pmf_norm]
    rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun cIdeal => ?_)
  let shift := (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk
  have hget : (List.ofFn fun i : Fin ctx.ring.length => List.ofFn (cIdeal i)).getD 0 [] =
      List.ofFn (cIdeal 0) := by simp [NeZero.pos ctx.ring.length]
  conv_rhs =>
    rw [← PMF.iid_bind_update (PMF.uniformOfFintype (ZMod (F.order ctx.d))) π, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun sVec => ?_)
  rw [show ((PMF.uniformOfFintype (ZMod (F.order ctx.d))).map fun u =>
        lsagSimIdealOut ctx π sk cache (u, sVec, cIdeal)) =
      (PMF.uniformOfFintype (ZMod (F.order ctx.d))).map fun y =>
        lsagSimIdealOut ctx π sk cache (y + shift, sVec, cIdeal) from by
      simpa only [PMF.map, Function.comp_def, Equiv.coe_addRight] using
        (Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addRight shift)
          (fun u => PMF.pure (lsagSimIdealOut ctx π sk cache (u, sVec, cIdeal)))).symm]
  simp only [pmf_norm, lsagSimIdealOut, shift, add_sub_cancel_right, hget]
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  have htake : (List.ofFn fun i : Fin ctx.ring.length =>
      (Function.update sVec π y i).val.bits).take ctx.ring.length =
      List.ofFn fun i : Fin ctx.ring.length => (Function.update sVec π y i).val.bits :=
    List.take_of_length_le (by simp)
  simp only [Function.comp_apply, htake]

private theorem closeTo_lsagSignWord_lsagSignIdealFunc (F : DecodablePrimeOrderGroupFamily)
    {n m b : ℕ} {d : F.Desc} (h : F.Carrier d) (sk : ZMod (F.order d))
    (ring : List (List Bool)) (msg : List Bool) [NeZero ring.length] (π : Fin ring.length)
    (hpk : ring.getD π.val [] = F.encode d (sk • F.generator d))
    (hpre : F.lsagSignPrecheck d (F.encode d h) ring π.val = true)
    (table : List (List Bool × List Bool)) (hc : IsBoundedCache b (fun y => table.lookup y)) :
    CloseTo
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagSignWord n d m (F.encode d h) ring msg π.val sk.val.bits) table).map
          (Prod.map id fun tbl y => tbl.lookup y))
      (lsagSignIdealFunc ⟨d, m, F.encode d h, F.encode d (sk • h), ring, msg⟩
        (fun y => table.lookup y))
      (((ring.length + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ring.length * (b + ring.length) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) := by
  let ctx : LSAGSignCtx F := ⟨d, m, F.encode d h, F.encode d (sk • h), ring, msg⟩
  have hki : ctx.keyImage = F.lsagKeyImage d ctx.hWord sk.val.bits := by
    simp [lsagKeyImage, ctx, F.smul_encode]
  have hpkRing : ring.all (fun pk => F.isElem (d, pk)) = true :=
    (by simpa [lsagSignPrecheck] using hpre : _ ∧ _).2
  rw [lsagSignWord_toFunc ctx π.val sk.val.bits hki hpre table]
  let μ := lsagSimCoinsPMF F d ring.length m
  let fReal (x : LSAGSimCoins F d ring.length m) :=
    lsagSignFromIdealCoins ctx π sk.val.bits x.1 x.2.1 x.2.2 (fun y => table.lookup y)
  let fIdeal := lsagSimIdealOut ctx π sk (fun y => table.lookup y)
  have hcoins : CloseTo
      ((ProbComp.eval (F.lsagSignSampleCoins n d ring.length)).bind fun p =>
        lsagSignWithCoinsFunc ctx π.val sk.val.bits p.1 p.2 (fun y => table.lookup y))
      (μ.map fReal) (((ring.length + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    have h1 := ((closeTo_lsagSignSampleCoins F n d ring.length).symm).bind_left
      fun p => lsagSignWithCoinsFunc ctx π.val sk.val.bits p.1 p.2 (fun y => table.lookup y)
    rw [PMF.bind_bind] at h1
    have hrealEq :
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.map (fun sVec => (a.val, List.ofFn fun i => (sVec i).val.bits))
            (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length)).bind fun p =>
              lsagSignWithCoinsFunc ctx π.val sk.val.bits p.1 p.2 (fun y => table.lookup y)) =
          μ.map fReal := by
      simp only [μ, lsagSimCoinsPMF, pmf_norm, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun u => congrArg (PMF.bind _) (funext fun sVec => ?_))
      exact lsagSignWithCoinsFunc_eq_ideal_coins ctx π sk.val.bits u sVec _
    rwa [hrealEq] at h1
  let bad := { x : LSAGSimCoins F d ring.length m |
    ¬IsGoodSimPoints (fun y => table.lookup y) (lsagSimPoint ctx π x.1 x.2.1 x.2.2) }
  have hbad0 : CloseTo (μ.map fReal) (μ.map fIdeal) (μ.toOuterMeasure bad) := by
    simpa only [PMF.bind_pure_comp] using Cslib.Interactive.CloseTo.bind_of_eq_on μ
      (PMF.pure ∘ fReal) (PMF.pure ∘ fIdeal) bad fun ⟨u, sVec, cIdeal⟩ _ hnot =>
        congrArg PMF.pure (lsagSignFromIdealCoins_agree_on_good ctx h sk rfl rfl π hpk u sVec
          cIdeal _ (not_not.mp hnot))
  have hbad := hbad0.mono (toOuterMeasure_badSim_le ctx π hpkRing hc)
  rw [← lsagSignIdealFromCoins_eq_func ctx sk π (fun y => table.lookup y)]
  simpa only [ENNReal.coe_add] using hcoins.trans hbad

/-! #### Functional restricted ideal handler and multi-query adaptive closeness -/

/-- Functional-cache restricted ideal word-ROM handler mirroring `lsagRestrictedIdealROHandler`. -/
private noncomputable def lsagRestrictedIdealFuncROHandler (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (pkList : List (List Bool))
    (beta : ZMod (F.order d)) (forbid : List Bool → Bool) :
    Bool × List Bool → StateT LSAGFuncState PMF (List Bool)
  | (true, x), st => do
    let res ← lsagHashStepFunc m x st.cache
    return (res.1, { st with cache := res.2 })
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if forbid (req.ring.getD req.signerIdx []) then PMF.pure ([], st)
    else if F.lsagSignPrecheck d hWord req.ring req.signerIdx then
      let pk := req.ring.getD req.signerIdx []
      if pkList.contains pk then do
        let keyImage := F.smul (d, beta.val, pk)
        let res ← lsagSignIdealFunc ⟨d, m, hWord, keyImage, req.ring, req.msg⟩ st.cache
        return (encWordLSAGSig res.1,
          { cache := res.2
            signedPairs := (req.ring, req.msg) :: st.signedPairs
            signedHonestKeys := pk :: st.signedHonestKeys })
      else
        PMF.pure ([], st)
    else
      PMF.pure ([], st)

private theorem lsagRestrictedIdealROHandler_toFunc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (pkList : List (List Bool))
    (beta : ZMod (F.order d)) (forbid : List Bool → Bool)
    (q : Bool × List Bool) (st : LSAGOracleState) :
    (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid q st).map
        (Prod.map id lsagStateToFunc) =
      lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid q (lsagStateToFunc st) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagRestrictedIdealROHandler, lsagIdealROHandler,
      lsagRestrictedIdealFuncROHandler, lsagStateToFunc]
    split_ifs
    · simp [PMF.pure_map, lsagStateToFunc]
    · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      rw [← lsagSignIdeal_toFunc ⟨d, m, hWord, _, _, _⟩ st.table, PMF.bind_map, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun res => ?_)
      simp [PMF.pure_map, lsagStateToFunc]
    · simp [PMF.pure_map, lsagStateToFunc]
    · simp [PMF.pure_map, lsagStateToFunc]
  · dsimp only [lsagRestrictedIdealROHandler, lsagIdealROHandler,
      lsagRestrictedIdealFuncROHandler, lsagStateToFunc]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [← lsagHashStep_toFunc m word st.table, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun res => ?_)
    simp [PMF.pure_map, lsagStateToFunc]

private theorem runWith_lsagHashStep_toFunc {α : Type} (m : ℕ)
    (program : FunctionOracleComp Bool α) (table : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      program table).map (Prod.map id fun tbl y => tbl.lookup y) =
      ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStepFunc m q.2 s)
        program (fun y => table.lookup y) :=
  ProbOracleComp.runWith_map_state _ _ (fun tbl y => tbl.lookup y)
    (fun q s => lsagHashStep_toFunc m q.2 s) program table

/-- Running a function oracle program with `lsagRestrictedIdealROHandler` gives the same marginal
output distribution for any two oracle states with equal lookup tables, signed pairs, and signed
honest keys. -/
theorem runWith_lsagRestrictedIdealROHandler_congr_state {α : Type}
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (pkList : List (List Bool)) (beta : ZMod (F.order d)) (forbid : List Bool → Bool)
    (program : FunctionOracleComp Bool α) {s₁ s₂ : LSAGOracleState}
    (htbl : (fun y => s₁.table.lookup y) = fun y => s₂.table.lookup y)
    (hpairs : s₁.signedPairs = s₂.signedPairs)
    (hkeys : s₁.signedHonestKeys = s₂.signedHonestKeys) :
    (ProbOracleComp.runWith
      (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) program s₁).map Prod.fst =
      (ProbOracleComp.runWith
        (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) program s₂).map Prod.fst := by
  have hrun : ∀ s, (ProbOracleComp.runWith
      (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) program s).map Prod.fst =
      (ProbOracleComp.runWith
        (lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid) program
        (lsagStateToFunc s)).map Prod.fst := fun s => by
    rw [← ProbOracleComp.runWith_map_state _ _ lsagStateToFunc
      (fun q st => F.lsagRestrictedIdealROHandler_toFunc d m hWord pkList beta forbid q st),
      PMF.map_comp]
    rfl
  have hst : lsagStateToFunc s₁ = lsagStateToFunc s₂ := by
    ext <;> simp [lsagStateToFunc, htbl, hpairs, hkeys]
  rw [hrun s₁, hrun s₂, hst]

private theorem isBoundedCache_lsagHashStep {m b : ℕ} {x : List Bool}
    {table : List (List Bool × List Bool)} (hc : IsBoundedCache b (fun y => table.lookup y))
    {ans : List Bool} {table' : List (List Bool × List Bool)}
    (hmem : (ans, table') ∈ (lsagHashStep m x table).support) :
    IsBoundedCache (b + 1) (fun y => table'.lookup y) := by
  dsimp only [lsagHashStep] at hmem
  cases hlu : table.lookup x with
  | some a =>
    rw [hlu, PMF.support_pure] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    exact isBoundedCache_mono (Nat.le_succ b) hc
  | none =>
    rw [hlu, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨c, _, hcEq⟩
    cases hcEq
    rw [Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate]
    exact isBoundedCache_update hc x (List.ofFn c)

private theorem isQueryBounded_iterate {α Query : Type} {spec : Query → Type} {k : ℕ}
    (step : α → ProbOracleComp spec α) (hstep : ∀ a, ProbOracleComp.IsQueryBounded (step a) k) :
    ∀ steps init, ProbOracleComp.IsQueryBounded (OracleComp.iterate steps step init) (steps * k)
  | 0, init => by
    dsimp only [OracleComp.iterate]
    rw [Nat.zero_mul]
    exact IsCostBounded.pure init 0
  | steps + 1, init => by
    rw [OracleComp.iterate_succ_bind, show (steps + 1) * k = k + steps * k by ring]
    exact IsCostBounded.bind (hstep init) (fun a => isQueryBounded_iterate step hstep steps a)

private theorem isQueryBounded_lsagSignStep (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (signerIdx : ℕ) (sWords : List (List Bool))
    (state : ℕ × List Bool × List Bool) :
    ProbOracleComp.IsQueryBounded
      (F.lsagSignStep d m hWord keyImage ring msg signerIdx sWords state) 1 := by
  dsimp only [lsagSignStep]
  refine IsCostBounded.mono ?_ (show 1 + 0 ≤ 1 by omega)
  exact IsCostBounded.bind
    ((isCostBounded_map_iff (List.take m) _ 1).mpr
      (ProbOracleComp.isCostBounded_query (fun _ => 1) _))
    fun _ => IsCostBounded.pure _ 0

private theorem isQueryBounded_lsagSignWord (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (hWord : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (signerIdx : ℕ) (skWord : List Bool) :
    ProbOracleComp.IsQueryBounded
      (F.lsagSignWord n d m hWord ring msg signerIdx skWord) (max 1 ring.length) := by
  dsimp only [lsagSignWord]
  by_cases hpre : F.lsagSignPrecheck d hWord ring signerIdx = true
  · simp only [hpre, ite_true, lsagSignLoop]
    have hpos : 0 < ring.length := by
      simp only [lsagSignPrecheck, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hpre
      rcases hpre with ⟨⟨⟨_, hne⟩, _⟩, _⟩
      exact List.length_pos_of_ne_nil hne
    have hsamp : ProbOracleComp.IsQueryBounded
        (ProbOracleComp.sample (spec := fun _ : Bool × List Bool => List Bool)
          (F.lsagSignSampleCoins n d ring.length)) 0 :=
      ProbOracleComp.isCostBounded_sample (fun _ => 1) (F.lsagSignSampleCoins n d ring.length)
    refine IsCostBounded.mono ?_
      (show 0 + (1 + (ring.length - 1) * 1) ≤ max 1 ring.length by omega)
    exact IsCostBounded.bind hsamp (m := 1 + (ring.length - 1) * 1) fun coins =>
      IsCostBounded.bind
        ((isCostBounded_map_iff (List.take m) _ 1).mpr
          (ProbOracleComp.isCostBounded_query (fun _ => 1) _))
        (m := (ring.length - 1) * 1) fun _ =>
          (isCostBounded_map_iff _ _ ((ring.length - 1) * 1)).mpr
            (isQueryBounded_iterate (k := 1) _
              (F.isQueryBounded_lsagSignStep d m hWord (F.lsagKeyImage d hWord skWord)
                ring msg signerIdx coins.2)
              (ring.length - 1) _)
  · simp only [hpre]
    exact IsCostBounded.pure _ _

private theorem isBoundedCache_runWith_lsagHashStep {α : Type} {m b k : ℕ}
    {p : FunctionOracleComp Bool α} (hp : ProbOracleComp.IsQueryBounded p k)
    {table : List (List Bool × List Bool)} (hc : IsBoundedCache b (fun y => table.lookup y))
    {a : α} {table' : List (List Bool × List Bool)}
    (hmem : (a, table') ∈ (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s) p table).support) :
    IsBoundedCache (b + k) (fun y => table'.lookup y) := by
  simpa only [mul_one] using runWith_queryBounded_invariant (σ := List (List Bool × List Bool))
    (stepMax := 1) (P := fun _ => True)
    (Inv := fun b (tbl : List (List Bool × List Bool)) => IsBoundedCache b (fun y => tbl.lookup y))
    (fun hle ht => isBoundedCache_mono hle ht)
    (fun ht _ hst => isBoundedCache_lsagHashStep ht hst)
    hp (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _) hc hmem

private theorem isBoundedCache_lsagRestrictedWordROHandler (F : DecodablePrimeOrderGroupFamily)
    {n m b ringMax : ℕ} {d : F.Desc} {hWord : List Bool}
    {keyPairs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    {q : Bool × List Bool} {st : LSAGOracleState}
    (hc : IsBoundedCache b (fun y => st.table.lookup y))
    (hring : q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)
    {ans : List Bool} {st' : LSAGOracleState}
    (hmem : (ans, st') ∈
      (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid q st).support) :
    IsBoundedCache (b + max 1 ringMax) (fun y => st'.table.lookup y) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler] at hmem
    split_ifs at hmem with hforb hpre
    · rw [PMF.support_pure] at hmem
      obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
      exact isBoundedCache_mono (Nat.le_add_right b _) hc
    · split at hmem
      · supp_cases hmem with ⟨⟨sig, tbl'⟩, hrun, _, rfl⟩
        have hb := isBoundedCache_runWith_lsagHashStep
          (F.isQueryBounded_lsagSignWord n d m hWord _ _ _ _) hc hrun
        exact isBoundedCache_mono (Nat.add_le_add_left (max_le_max le_rfl (hring rfl)) b) hb
      · rw [PMF.support_pure] at hmem
        obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
        exact isBoundedCache_mono (Nat.le_add_right b _) hc
    · rw [PMF.support_pure] at hmem
      obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
      exact isBoundedCache_mono (Nat.le_add_right b _) hc
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler] at hmem
    supp_cases hmem with ⟨⟨res, tbl'⟩, hstep, _, rfl⟩
    exact isBoundedCache_mono (Nat.add_le_add_left (le_max_left 1 ringMax) b)
      (isBoundedCache_lsagHashStep hc hstep)

private theorem find?_keyPairs_iff_contains (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {L : ℕ} (sks : Fin L → ZMod (F.order d)) (pk : List Bool) :
    let keyPairs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    (keyPairs.find? (fun p => p.1 == pk) = none → pkList.contains pk = false) ∧
      (∀ pk' skWord, keyPairs.find? (fun p => p.1 == pk) = some (pk', skWord) →
        pkList.contains pk = true ∧ ∃ π : Fin L,
          pk = F.encode d (sks π • F.generator d) ∧ skWord = (sks π).val.bits) := by
  intro keyPairs pkList
  constructor
  · intro hnone
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
    rintro ⟨pair, hpair, hpk⟩
    have hfalse := List.find?_eq_none.mp hnone pair hpair
    rw [hpk, beq_self_eq_true] at hfalse
    exact hfalse rfl
  · intro pk' skWord hsome
    have hmem := List.mem_of_find?_eq_some hsome
    have hpkEq : pk' = pk := beq_iff_eq.mp (by simpa using List.find?_some hsome)
    have hcon : pkList.contains pk = true :=
      List.contains_iff_mem.mpr (hpkEq ▸ List.mem_map.mpr ⟨(pk', skWord), hmem, rfl⟩)
    rcases List.mem_ofFn.mp hmem with ⟨π, hpi⟩
    exact ⟨hcon, π, hpkEq.symm.trans (congrArg Prod.fst hpi.symm), congrArg Prod.snd hpi.symm⟩

private theorem closeTo_lsagRestrictedWordROHandler_step (F : DecodablePrimeOrderGroupFamily)
    {n m b ringMax L : ℕ} (d : F.Desc) (beta : ZMod (F.order d))
    (sks : Fin L → ZMod (F.order d)) (forbid : List Bool → Bool)
    (q : Bool × List Bool) (st : LSAGOracleState)
    (hc : IsBoundedCache b (fun y => st.table.lookup y))
    (hring : q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    CloseTo
      ((F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid q st).map
        (Prod.map id lsagStateToFunc))
      (lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid q (lsagStateToFunc st))
      ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ringMax * (b + ringMax) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) : ℝ≥0∞) := by
  intro hWord keyPairs pkList
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler, lsagRestrictedIdealFuncROHandler]
    let req := decoderWordLSAGSignReq.decode word
    let pk := req.ring.getD req.signerIdx []
    split_ifs with hforb hpre hcon
    · rw [PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
    · cases hfind : keyPairs.find? (fun p => p.1 == pk) with
      | none =>
        have hfalse := (F.find?_keyPairs_iff_contains d sks pk).1 hfind
        change pkList.contains pk = true at hcon
        rw [hfalse] at hcon
        exact False.elim (Bool.false_ne_true hcon)
      | some p =>
        rcases p with ⟨pk', skWord⟩
        obtain ⟨_, π, hpkF, hskF⟩ := (F.find?_keyPairs_iff_contains d sks pk).2 pk' skWord hfind
        have hlt : req.signerIdx < req.ring.length := by
          simp only [lsagSignPrecheck, Bool.and_eq_true, decide_eq_true_eq] at hpre
          exact hpre.1.2
        have : NeZero req.ring.length := ⟨Nat.ne_zero_of_lt hlt⟩
        have hkeyImg : F.encode d (sks π • (beta • F.generator d)) = F.smul (d, beta.val, pk) := by
          rw [← mul_smul, mul_comm, mul_smul, hpkF, F.smul_encode, ZMod.natCast_zmod_val]
        let mkFunc : WordLSAGSig × (List Bool → Option (List Bool)) → List Bool × LSAGFuncState :=
          fun res => (encWordLSAGSig res.1,
            { cache := res.2, signedPairs := (req.ring, req.msg) :: st.signedPairs,
              signedHonestKeys := pk :: st.signedHonestKeys })
        have hsign := (closeTo_lsagSignWord_lsagSignIdealFunc F (n := n) (m := m) (b := b)
          (beta • F.generator d) (sks π) req.ring req.msg ⟨req.signerIdx, hlt⟩ hpkF hpre st.table
          hc).map mkFunc
        have hlen : req.ring.length ≤ ringMax := hring rfl
        rw [PMF.map_comp, ← hskF, hkeyImg] at hsign
        have hmono : CloseTo _ _ _ := hsign.mono (ENNReal.coe_le_coe.mpr (by gcongr :
          ((req.ring.length + 1 : ℕ) : ℝ≥0) / 2 ^ n +
            ((req.ring.length * (b + req.ring.length) : ℕ) : ℝ≥0) / F.order d ≤
          ((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n +
            ((ringMax * (b + ringMax) : ℕ) : ℝ≥0) / F.order d))
        simpa only [pmf_norm, Function.comp_def, Prod.map, id_eq, mkFunc, lsagStateToFunc,
          PMF.map] using hmono
    · cases hfind : keyPairs.find? (fun p => p.1 == pk) with
      | none =>
        rw [PMF.pure_map]
        exact (CloseTo.refl _).mono zero_le
      | some p =>
        rcases p with ⟨pk', skWord⟩
        exact absurd ((F.find?_keyPairs_iff_contains d sks pk).2 pk' skWord hfind).1 hcon
    · rw [PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler,
      lsagRestrictedIdealFuncROHandler, lsagStateToFunc]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [← lsagHashStep_toFunc m word st.table, PMF.bind_map, PMF.map_bind]
    simp only [PMF.pure_map, Function.comp_def, Prod.map, id_eq]
    exact (CloseTo.refl _).mono zero_le

private theorem closeTo_runWith_boundedCache {α σ₁ σ₂ : Type}
    (h1 : Bool × List Bool → StateT σ₁ PMF (List Bool))
    (h2 : Bool × List Bool → StateT σ₂ PMF (List Bool))
    (repr : σ₁ → σ₂) (inv : ℕ → σ₁ → Prop) (P : Bool × List Bool → Prop)
    (stepMax : ℕ) (err : ℕ → ℝ≥0) (hmono : ∀ b₁ b₂, b₁ ≤ b₂ → err b₁ ≤ err b₂)
    (hstep : ∀ q s b, inv b s → P q → CloseTo ((h1 q s).map (Prod.map id repr)) (h2 q (repr s))
      (err b : ℝ≥0∞))
    (hpres : ∀ q s b a s', inv b s → P q → (a, s') ∈ (h1 q s).support → inv (b + stepMax) s')
    (prog : FunctionOracleComp Bool α) {Q : ℕ} (hd : prog.IsQueryBounded Q)
    (hq : prog.QueriesSatisfy P) :
    ∀ b s, inv b s →
      CloseTo ((ProbOracleComp.runWith h1 prog s).map (Prod.map id repr))
        (ProbOracleComp.runWith h2 prog (repr s))
        ((((Q : ℕ) : ℝ≥0) * err (b + Q * stepMax) : ℝ≥0) : ℝ≥0∞) := by
  induction hd with
  | pure x N =>
    intro b s _
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact (CloseTo.refl _).mono zero_le
  | liftBind q cont N _ ih =>
    intro b s hs
    cases q with
    | inl r =>
      have hq' := (OracleComp.QueriesSatisfy.liftBind_iff.mp hq).2
      change CloseTo
        ((ProbOracleComp.runWith h1 (ProbOracleComp.sample (ProbComp.unifFin r) >>= cont) s).map
          (Prod.map id repr))
        (ProbOracleComp.runWith h2 (ProbOracleComp.sample (ProbComp.unifFin r) >>= cont) (repr s))
        _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
        PMF.map_bind]
      exact CloseTo.bind_right _ fun ans _ => ih ans (hq' ans) b s hs
    | inr req =>
      obtain ⟨hreq, hcontQ⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
      change CloseTo
        ((ProbOracleComp.runWith h1 (ProbOracleComp.query req >>= cont) s).map (Prod.map id repr))
        (ProbOracleComp.runWith h2 (ProbOracleComp.query req >>= cont) (repr s)) _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      have hcont : ∀ p ∈ (h1 req s).support,
          CloseTo ((ProbOracleComp.runWith h1 (cont p.1) p.2).map (Prod.map id repr))
            (ProbOracleComp.runWith h2 (cont p.1) (repr p.2))
            ((((N : ℕ) : ℝ≥0) * err ((b + stepMax) + N * stepMax) : ℝ≥0) : ℝ≥0∞) := fun p hp =>
        ih p.1 (hcontQ p.1) (b + stepMax) p.2 (hpres req s b p.1 p.2 hs hreq hp)
      have h2bind := (hstep req s b hs hreq).bind_left fun y =>
        ProbOracleComp.runWith h2 (cont y.1) y.2
      rw [PMF.bind_map] at h2bind
      refine ((CloseTo.bind_right (h1 req s) hcont).trans h2bind).mono ?_
      have hsum : b + stepMax + N * stepMax = b + (N + 1) * stepMax := by ring
      have herr := hmono b (b + (N + 1) * stepMax) (Nat.le_add_right _ _)
      rw [hsum, ← ENNReal.coe_add]
      refine ENNReal.coe_le_coe.mpr ?_
      calc ((N : ℕ) : ℝ≥0) * err _ + err b
          ≤ ((N : ℕ) : ℝ≥0) * err _ + err _ := add_le_add_right herr _
        _ = ((N + 1 : ℕ) : ℝ≥0) * err _ := by
            simp only [Sum.elim_inr]
            push_cast
            ring

/-- Replace word-level LSAG signing (`lsagSignWord`) by ideal key-less simulation
(`lsagSignIdeal`) inside any continuation `cont` that depends on the random-oracle table only
through `table.lookup`. -/
theorem closeTo_bind_lsagSignWord_lsagSignIdeal {β : Type}
    (F : DecodablePrimeOrderGroupFamily) {n m : ℕ} {d : F.Desc}
    (h : F.Carrier d) (sk : ZMod (F.order d))
    (ring : List (List Bool)) (msg : List Bool) (π : Fin ring.length)
    (hpk : ring.getD π.val [] = F.encode d (sk • F.generator d))
    (hpre : F.lsagSignPrecheck d (F.encode d h) ring π.val = true)
    (table : List (List Bool × List Bool))
    (cont : WordLSAGSig → List (List Bool × List Bool) → PMF β)
    (hinv : ∀ sig t₁ t₂, (fun y => t₁.lookup y) = (fun y => t₂.lookup y) →
      cont sig t₁ = cont sig t₂) :
    CloseTo
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagSignWord n d m (F.encode d h) ring msg π.val sk.val.bits) table).bind
          fun p => cont p.1 p.2)
      ((F.lsagSignIdeal d m (F.encode d h) (F.encode d (sk • h)) ring msg table).bind
          fun p => cont p.1 p.2)
      (((ring.length + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ring.length * (table.length + ring.length) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) := by
  have : NeZero ring.length := ⟨π.pos.ne'⟩
  have hclose := F.closeTo_lsagSignWord_lsagSignIdealFunc (n := n) (m := m)
    (b := table.length) h sk ring msg π hpk hpre table (isBoundedCache_of_table_length_le table)
  have hmap := lsagSignIdeal_toFunc
    (⟨d, m, F.encode d h, F.encode d (sk • h), ring, msg⟩ : LSAGSignCtx F) table
  exact closeTo_bind_of_map_eq (fun (t : List (List Bool × List Bool)) y => t.lookup y)
    hclose hmap (fun p => cont p.1 p.2) hinv

/-- Running `lsagSignWord` under `lsagHashStep` grows the random-oracle table by at most
`max 1 ring.length`. -/
theorem table_length_runWith_lsagSignWord_le (F : DecodablePrimeOrderGroupFamily)
    {n m : ℕ} {d : F.Desc} {hWord : List Bool} {ring : List (List Bool)} {msg : List Bool}
    {idx : ℕ} {skWord : List Bool} {table : List (List Bool × List Bool)}
    {sig : WordLSAGSig} {table' : List (List Bool × List Bool)}
    (hmem : (sig, table') ∈ (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagSignWord n d m hWord ring msg idx skWord) table).support) :
    table'.length ≤ table.length + max 1 ring.length := by
  simpa only [mul_one] using runWith_queryBounded_invariant (stepMax := 1)
    (P := fun _ => True) (Inv := fun b t => t.length ≤ b)
    (fun hle ht => ht.trans hle)
    (fun ht _ hst => (table_length_lsagHashStep_le hst).trans (by omega))
    (F.isQueryBounded_lsagSignWord n d m hWord ring msg idx skWord)
    (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _) le_rfl hmem

/-- Single-step `table.length` growth under `lsagRestrictedWordROHandler`. -/
private theorem table_length_lsagRestrictedWordROHandler_step
    (F : DecodablePrimeOrderGroupFamily) {n m ringMax : ℕ} {d : F.Desc}
    {hWord : List Bool} {keyPairs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    {req : Bool × List Bool}
    (hreq : req.1 = false → (decoderWordLSAGSignReq.decode req.2).ring.length ≤ ringMax)
    {st : LSAGOracleState} {ans : List Bool} {st₁ : LSAGOracleState}
    (hstep : (ans, st₁) ∈
      (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid req st).support) :
    st₁.table.length ≤ st.table.length + max 1 ringMax := by
  rcases req with ⟨_ | _, word⟩
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler] at hstep
    split_ifs at hstep
    · rw [PMF.support_pure] at hstep
      obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
      exact Nat.le_add_right _ _
    · split at hstep
      · supp_cases hstep with ⟨⟨sig, tbl'⟩, hrun, _, rfl⟩
        have hs := F.table_length_runWith_lsagSignWord_le hrun
        have hl := hreq rfl
        dsimp only at hs hl ⊢
        omega
      · rw [PMF.support_pure] at hstep
        obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
        exact Nat.le_add_right _ _
    · rw [PMF.support_pure] at hstep
      obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
      exact Nat.le_add_right _ _
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler] at hstep
    supp_cases hstep with ⟨⟨_, tbl'⟩, hrun, _, rfl⟩
    have hs := table_length_lsagHashStep_le hrun
    dsimp only at hs ⊢
    omega

/-- Running a query-bounded program with `lsagRestrictedWordROHandler` grows `table.length` by at
most `Q * max 1 ringMax`. -/
theorem table_length_runWith_lsagRestrictedWordROHandler_le {α : Type}
    (F : DecodablePrimeOrderGroupFamily) {n m ringMax Q : ℕ} {d : F.Desc}
    {hWord : List Bool} {keyPairs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    {prog : FunctionOracleComp Bool α} (hd : prog.IsQueryBounded Q)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax))
    {st : LSAGOracleState} {a : α} {st' : LSAGOracleState}
    (hmem : (a, st') ∈ (ProbOracleComp.runWith
      (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid) prog st).support) :
    st'.table.length ≤ st.table.length + Q * max 1 ringMax :=
  runWith_queryBounded_invariant (stepMax := max 1 ringMax)
    (Inv := fun b s => s.table.length ≤ b)
    (fun hle hs => hs.trans hle)
    (fun hs hq' hst => (F.table_length_lsagRestrictedWordROHandler_step hq' hst).trans (by omega))
    hd hq le_rfl hmem

/-- Replace `lsagRestrictedWordROHandler` by `lsagRestrictedIdealROHandler` inside any continuation
`cont` that depends on `LSAGOracleState` only through `table.lookup`, `signedPairs`, and
`signedHonestKeys`. -/
theorem closeTo_bind_lsagRestrictedWordROHandler_ideal {α β : Type}
    (F : DecodablePrimeOrderGroupFamily) {n m ringMax L Q b : ℕ}
    (d : F.Desc) (beta : ZMod (F.order d)) (sks : Fin L → ZMod (F.order d))
    (forbid : List Bool → Bool) (prog : FunctionOracleComp Bool α)
    (hd : prog.IsQueryBounded Q)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax))
    (st : LSAGOracleState) (htbl : st.table.length ≤ b)
    (cont : α × LSAGOracleState → PMF β)
    (hinv : ∀ a s₁ s₂, (fun y => s₁.table.lookup y) = (fun y => s₂.table.lookup y) →
      s₁.signedPairs = s₂.signedPairs → s₁.signedHonestKeys = s₂.signedHonestKeys →
      cont (a, s₁) = cont (a, s₂)) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    let stepMax := max 1 ringMax
    let err : ℝ≥0 := ((Q : ℕ) : ℝ≥0) *
      ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((ringMax * (b + Q * stepMax + ringMax) : ℕ) : ℝ≥0) / F.order d)
    CloseTo
      ((ProbOracleComp.runWith (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid)
        prog st).bind cont)
      ((ProbOracleComp.runWith (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid)
        prog st).bind cont)
      err := by
  intro hWord keyPairs pkList stepMax err
  have : Nonempty LSAGOracleState := ⟨{}⟩
  have hrun := closeTo_runWith_boundedCache
    (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid)
    (lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid) lsagStateToFunc
    (fun b' s => IsBoundedCache b' (fun y => s.table.lookup y))
    (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)
    stepMax (fun b' => ((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n +
      ((ringMax * (b' + ringMax) : ℕ) : ℝ≥0) / F.order d)
    (fun _ _ h => by gcongr)
    (fun q s b' hb hq' => F.closeTo_lsagRestrictedWordROHandler_step (n := n) (m := m) d beta sks
      forbid q s hb hq')
    (fun q s b' a s' hb hq' hmem => F.isBoundedCache_lsagRestrictedWordROHandler hb hq' hmem)
    prog hd hq b st (isBoundedCache_mono htbl (isBoundedCache_of_table_length_le st.table))
  have htoFunc : (ProbOracleComp.runWith
      (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) prog st).map
        (Prod.map id lsagStateToFunc) =
      ProbOracleComp.runWith
        (lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid) prog
        (lsagStateToFunc st) :=
    ProbOracleComp.runWith_map_state _ _ lsagStateToFunc
      (fun q s => F.lsagRestrictedIdealROHandler_toFunc d m hWord pkList beta forbid q s) prog st
  exact closeTo_bind_of_map_eq lsagStateToFunc hrun htoFunc cont fun a s₁ s₂ hEq =>
    hinv a s₁ s₂ (congrArg LSAGFuncState.cache hEq) (congrArg LSAGFuncState.signedPairs hEq)
      (congrArg LSAGFuncState.signedHonestKeys hEq)

end IdealSignSimulation

/-! ### Key generation and generic real-to-ideal game closeness -/

/-- Replace `lsagKeysGen k n d` by `k` ideal uniform `ZMod (F.order d)` keypairs within
`k / 2 ^ n`. -/
theorem closeTo_lsagKeysGen_ideal (F : DecodablePrimeOrderGroupFamily)
    (k n : ℕ) (d : F.Desc) :
    CloseTo
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sks =>
        List.ofFn fun i : Fin k => (F.encode d (sks i • F.generator d), (sks i).val.bits))
      (ProbComp.eval (F.lsagKeysGen k n d))
      (((k : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  have hrep := CloseTo.iid_replicate (F.closeTo_schnorrSigKeyGen n d) k
  rw [lsagKeysGen]
  have hid : (PMF.iid (F.schnorrIdealKeyGen d) k).map List.ofFn =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sks =>
        List.ofFn fun i : Fin k => (F.encode d (sks i • F.generator d), (sks i).val.bits) := by
    rw [PrimeOrderGroupFamily.schnorrIdealKeyGen, PMF.iid_map, PMF.map_comp]
    rfl
  rw [← hid]
  refine hrep.mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div]

/-- Generic real word-ROM game template for LSAG EUF-CMA and computational linkability. -/
@[expose] noncomputable def lsagGenericGameReal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (n : ℕ) : Game := do
  let d ← setup n
  let hWord ← ProbComp.eval (F.lsagTagBaseGen n d)
  let keyPairs ← ProbComp.eval (F.lsagKeysGen (ringSize n) n d)
  let pkList := keyPairs.map Prod.fst
  let res ← ProbOracleComp.runWith
    (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (verifyProg res.1 (chalBits n) d hWord) res.2.table
  return accept d pkList res.1 res.2 ver.1

/-- Generic ideal word-ROM game template using uniform `(β, sks)` and `lsagIdealROHandler`. -/
@[expose] noncomputable def lsagGenericGameIdeal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (n : ℕ) : Game := do
  let d ← setup n
  let beta ← PMF.uniformOfFintype (ZMod (F.order d))
  let hWord := F.encode d (beta • F.generator d)
  let sks ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)
  let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
  let res ← ProbOracleComp.runWith
    (F.lsagIdealROHandler d (chalBits n) hWord pkList beta)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (verifyProg res.1 (chalBits n) d hWord) res.2.table
  return accept d pkList res.1 res.2 ver.1

/-- Post-verification continuation depends on `LSAGOracleState` only through `lsagStateToFunc`. -/
private theorem lsagPostVerify_congr_state {Out Ver : Type} (F : DecodablePrimeOrderGroupFamily)
    (m : ℕ) (d : F.Desc) (hWord : List Bool) (pkList : List (List Bool))
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (haccept : ∀ out st ver, accept d pkList out st ver =
      acceptFunc d pkList out (lsagStateToFunc st) ver)
    (out : Out) (s₁ s₂ : LSAGOracleState)
    (htbl : (fun y => s₁.table.lookup y) = fun y => s₂.table.lookup y)
    (hpairs : s₁.signedPairs = s₂.signedPairs)
    (hkeys : s₁.signedHonestKeys = s₂.signedHonestKeys) :
    ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (verifyProg out m d hWord) s₁.table).bind fun ver =>
        PMF.pure (accept d pkList out s₁ ver.1)) =
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) s₂.table).bind fun ver =>
          PMF.pure (accept d pkList out s₂ ver.1)) := by
  have hto (s : LSAGOracleState) :
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) s.table).bind fun ver =>
          PMF.pure (accept d pkList out s ver.1)) =
        (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStepFunc m q.2 s)
          (verifyProg out m d hWord) (lsagStateToFunc s).cache).map
            (fun ver => acceptFunc d pkList out (lsagStateToFunc s) ver.1) := by
    dsimp only [lsagStateToFunc]
    rw [← runWith_lsagHashStep_toFunc, PMF.map_comp, ← PMF.bind_pure_comp]
    congr 1 with ver
    simp [Function.comp_def, Prod.map, haccept, lsagStateToFunc]
  have hst : lsagStateToFunc s₁ = lsagStateToFunc s₂ := by
    ext <;> simp [lsagStateToFunc, htbl, hpairs, hkeys]
  rw [hto s₁, hto s₂, hst]

/-- Bounded statistical closeness between `lsagGenericGameReal` and `lsagGenericGameIdeal`. -/
theorem closeTo_lsagGenericGame_ideal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (haccept : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptFunc d pkList out (lsagStateToFunc st) ver)
    (n : ℕ) (Q ringMax : ℕ)
    (hQ : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded Q ∧
        (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
          (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax))
    (qMin : ℕ) (hqMin : ∀ d ∈ (setup n).support, qMin ≤ F.order d) (hqPos : 0 < qMin) :
    let stepMax := max 1 ringMax
    let err : ℝ≥0 := ((1 + ringSize n : ℕ) : ℝ≥0) / 2 ^ n +
      ((Q : ℕ) : ℝ≥0) * ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((ringMax * (Q * stepMax + ringMax) : ℕ) : ℝ≥0) / qMin)
    CloseTo
      (F.lsagGenericGameReal setup ringSize chalBits program verifyProg accept n)
      (F.lsagGenericGameIdeal setup ringSize chalBits program verifyProg accept n)
      err := by
  intro stepMax err
  unfold lsagGenericGameReal lsagGenericGameIdeal
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  peel_binds d
  have hord : (qMin : ℝ≥0) ≤ F.order d := Nat.cast_le.mpr (hqMin d d_mem)
  let cont (hWord : List Bool) (pkList : List (List Bool)) (res : Out × LSAGOracleState) : Game :=
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
      (verifyProg res.1 (chalBits n) d hWord) res.2.table).bind fun ver =>
      PMF.pure (accept d pkList res.1 res.2 ver.1)
  have htag : ProbComp.eval (F.lsagTagBaseGen n d) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        (fun beta => F.encode d (beta • F.generator d)) := by
    simp only [lsagTagBaseGen, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, Function.comp_def,
      F.smul_encode, PMF.map]
  rw [htag, PMF.bind_map]
  let realRun (beta : ZMod (F.order d)) (keyPairs : List (List Bool × List Bool)) : Game :=
    let hWord := F.encode d (beta • F.generator d)
    let pkList := keyPairs.map Prod.fst
    (ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
      (program (n, ⟨d, hWord, pkList⟩)) {}).bind (cont hWord pkList)
  have hpkMap (sks : Fin (ringSize n) → ZMod (F.order d)) :
      (List.ofFn fun i : Fin (ringSize n) =>
        (F.encode d (sks i • F.generator d), (sks i).val.bits)).map Prod.fst =
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d) := by
    simp [Function.comp_def]
  have h1 := ((F.closeTo_uniform_sampleExp n d).symm).bind_left fun beta =>
    (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).bind (realRun beta)
  have h2 := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun beta _ =>
    ((F.closeTo_lsagKeysGen_ideal (ringSize n) n d).symm).bind_left (realRun beta)
  have h3 := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun beta _ =>
    CloseTo.bind_right (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n))
      fun sks _ => by
        let hWord := F.encode d (beta • F.generator d)
        let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
        obtain ⟨hqb1, hqb2⟩ := hQ d d_mem hWord pkList
        have hr := F.closeTo_bind_lsagRestrictedWordROHandler_ideal (n := n) (m := chalBits n)
          (ringMax := ringMax) (b := 0) d beta sks (fun _ => false)
          (program (n, ⟨d, hWord, pkList⟩)) hqb1 hqb2 {} le_rfl (cont hWord pkList)
          fun out s₁ s₂ ht hp hk =>
            F.lsagPostVerify_congr_state (chalBits n) d hWord pkList verifyProg acceptFunc accept
              (haccept d pkList) out s₁ s₂ ht hp hk
        simpa only [lsagRestrictedWordROHandler_false, lsagRestrictedIdealROHandler_false,
          hpkMap, zero_add] using hr
  simp only [PMF.bind_map, Function.comp_def, realRun, hpkMap] at h2
  have htot := (h1.trans h2).trans h3
  refine htot.mono ?_
  rw [← ENNReal.coe_add, ← ENNReal.coe_add]
  refine ENNReal.coe_le_coe.mpr ?_
  have hdiv : ((ringMax * (Q * stepMax + ringMax) : ℕ) : ℝ≥0) / F.order d ≤
      ((ringMax * (Q * stepMax + ringMax) : ℕ) : ℝ≥0) / qMin :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hqPos) hord
  dsimp only [err]
  rw [show ((1 + ringSize n : ℕ) : ℝ≥0) / 2 ^ n = 1 / 2 ^ n + (ringSize n : ℝ≥0) / 2 ^ n by
    rw [Nat.cast_add, Nat.cast_one, add_div]]
  gcongr

/-! ### Instantiations for EUF-CMA and computational linkability -/

/-- Functional-state view of `lsagEufCmaAccept`. -/
@[expose] def lsagEufCmaAcceptFunc (pkList : List (List Bool)) (fg : WordLSAGForge)
    (st : LSAGFuncState) (verifyOk : Bool) : Bool :=
  verifyOk && fg.ring.all (fun pk => pkList.contains pk) &&
    !st.signedPairs.contains (fg.ring, fg.msg)

/-- `lsagEufCmaGame` is definitionally an instance of `lsagGenericGameReal`. -/
theorem lsagEufCmaGame_eq_genericReal (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge) (n : ℕ) :
    F.lsagEufCmaGame setup ringSize chalBits program n =
      F.lsagGenericGameReal setup ringSize chalBits program
        (fun fg m d hWord => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        (fun _ pkList fg st ok => lsagEufCmaAccept pkList fg st ok) n :=
  rfl

/-- Linkability acceptance check taking the already-aggregated verification Boolean `ok`. -/
@[expose] def lsagLinkabilityAcceptOk (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pkList : List (List Bool)) (out : WordLSAGLinkOut)
    (st : LSAGOracleState) (ok : Bool) : Bool :=
  let corruptPks := out.corruptKeys.map Prod.fst
  F.lsagValidCorruptPairs d out.corruptKeys && ok &&
    out.sigs.all (fun fg => fg.ring.all fun pk =>
      pkList.contains pk || corruptPks.contains pk) &&
    lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) &&
    decide (out.corruptKeys.length + st.signedHonestKeys.dedup.length < out.sigs.length)

/-- Functional-state view of `lsagLinkabilityAcceptOk`. -/
@[expose] def lsagLinkabilityAcceptFunc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pkList : List (List Bool)) (out : WordLSAGLinkOut)
    (st : LSAGFuncState) (ok : Bool) : Bool :=
  let corruptPks := out.corruptKeys.map Prod.fst
  F.lsagValidCorruptPairs d out.corruptKeys && ok &&
    out.sigs.all (fun fg => fg.ring.all fun pk =>
      pkList.contains pk || corruptPks.contains pk) &&
    lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) &&
    decide (out.corruptKeys.length + st.signedHonestKeys.dedup.length < out.sigs.length)

/-- Verification oracle program checking every signature in `out.sigs`. -/
@[expose] noncomputable def lsagVerifyListProg (F : DecodablePrimeOrderGroupFamily)
    (out : WordLSAGLinkOut) (m : ℕ) (d : F.Desc) (hWord : List Bool) :
    FunctionOracleComp Bool (List Bool) :=
  out.sigs.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig

private theorem lsagVerifyListProg_length (F : DecodablePrimeOrderGroupFamily) {Store : Type}
    (oracle : Bool × List Bool → StateT Store PMF (List Bool))
    (out : WordLSAGLinkOut) (m : ℕ) (d : F.Desc) (hWord : List Bool) (st : Store)
    {res : List Bool × Store}
    (hmem : res ∈ (ProbOracleComp.runWith oracle
      (F.lsagVerifyListProg out m d hWord) st).support) :
    res.1.length = out.sigs.length := by
  suffices ∀ (l : List WordLSAGForge) (st0 : Store) (r : List Bool × Store),
      r ∈ (ProbOracleComp.runWith oracle
        (l.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) st0).support →
        r.1.length = l.length from this out.sigs st res hmem
  intro l
  induction l with
  | nil =>
    intro st0 r hr
    simp only [List.mapM_nil, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hr
    rw [hr]
    rfl
  | cons hd tl ih =>
    intro st0 r hr
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨r1, _, ⟨r2, hr2, rfl⟩⟩
    simp [ih r1.2 r2 hr2]

/-- `lsagLinkabilityGame` coincides with `lsagGenericGameReal` instantiated with
`lsagVerifyListProg` and `lsagLinkabilityAcceptOk`. -/
theorem lsagLinkabilityGame_eq_genericReal (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut) (n : ℕ) :
    F.lsagLinkabilityGame setup ringSize chalBits program n =
      F.lsagGenericGameReal setup ringSize chalBits program
        F.lsagVerifyListProg (fun d pkList out st ver =>
          F.lsagLinkabilityAcceptOk d pkList out st (ver.all id)) n := by
  unfold lsagLinkabilityGame lsagGenericGameReal lsagVerifyListProg
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  peel_binds d hWord keyPairs res ver
  have hlen := F.lsagVerifyListProg_length _ res.1 (chalBits n) d _ res.2.table ver_mem
  simp only [lsagLinkabilityAccept, lsagLinkabilityAcceptOk, hlen, beq_self_eq_true, Bool.and_true]

/-- `lsagLinkabilityAcceptOk` agrees with `lsagLinkabilityAcceptFunc` through `lsagStateToFunc`. -/
theorem lsagLinkabilityAcceptOk_eq_func (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pkList : List (List Bool)) (out : WordLSAGLinkOut)
    (st : LSAGOracleState) (ok : Bool) :
    F.lsagLinkabilityAcceptOk d pkList out st ok =
      F.lsagLinkabilityAcceptFunc d pkList out (lsagStateToFunc st) ok :=
  rfl

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
