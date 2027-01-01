/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.HashFamily.Collisions

/-!
# Adaptive Composition of a Universal Hash Family and a Uniform Random Function

This module proves the adaptive `q`-query switching bound between composing a uniform random
function `fOut : Digest -> Tag` with a keyed hash `h kh : M -> Digest` sampled from a seed law
`seed : PMF KH` satisfying `IsUniversalHash seed h eps`, and a single uniform random function
`rf : M -> Tag`:

```
Adv(fOut . h_{kh}, rf) <= q.choose 2 * eps.
```

Because `IsDeltaUniversalHash.isUniversalHash` holds for every additive group `Digest`, the bound
applies immediately to `eps`-almost-Delta-universal (`eps`-AXU) hash families as well.

## Main results

* `Cslib.Crypto.AIROM.SaltedCWMAC.advantage_compose_uhf_le`: adaptive `q`-query distinguishing
  advantage bound `q.choose 2 * eps` for any `eps`-almost-universal hash family and any `q`-query
  Boolean oracle program (handling repeated queries, `q = 0`, and `eps = 0`).
* `Cslib.Crypto.AIROM.SaltedCWMAC.advantage_compose_axu_le`: corollary for `eps`-almost-Delta-
  universal (`eps`-AXU) hash families.
-/

namespace Cslib.Crypto.AIROM.SaltedCWMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

variable {M Digest Tag : Type}

private def lookupIn [DecidableEq Digest] (fIn : M → Digest) (seen : List (M × Tag))
    (x : Digest) : Option Tag :=
  (seen.find? fun p => decide (fIn p.1 = x)).map Prod.snd

private def lookupVal [DecidableEq M] (seen : List (M × Tag)) (m : M) : Option Tag :=
  (seen.find? fun p => decide (p.1 = m)).map Prod.snd

private def overrideIn [DecidableEq Digest] (fIn : M → Digest) (seen : List (M × Tag))
    (fOut : Digest → Tag) (x : Digest) : Tag :=
  (lookupIn fIn seen x).getD (fOut x)

private noncomputable def lazyRealH {Mid : Type} [DecidableEq M] [DecidableEq Mid]
    [Fintype Tag] [Nonempty Tag] (fIn : M → Mid) (m : M) :
    StateT (List (M × Tag)) PMF Tag :=
  fun seen =>
    match lookupVal seen m with
    | some t => PMF.pure (t, seen)
    | none =>
      match lookupIn fIn seen (fIn m) with
      | some t => PMF.pure (t, (m, t) :: seen)
      | none => (PMF.uniformOfFintype Tag).map fun t => (t, (m, t) :: seen)

private noncomputable def lazyIdealH [DecidableEq M] [Fintype Tag] [Nonempty Tag]
    (m : M) : StateT (List (M × Tag)) PMF Tag :=
  fun seen =>
    match lookupVal seen m with
    | some t => PMF.pure (t, seen)
    | none => (PMF.uniformOfFintype Tag).map fun t => (t, (m, t) :: seen)

private theorem lazyRealH_id_eq_lazyIdealH [DecidableEq M] [Fintype Tag] [Nonempty Tag] :
    lazyRealH (M := M) (Mid := M) (Tag := Tag) id = lazyIdealH := by
  funext m seen
  simp only [lazyRealH, lazyIdealH, lookupVal, lookupIn, id_eq]
  cases (seen.find? fun p => decide (p.1 = m)).map Prod.snd <;> simp

private def collBad [DecidableEq M] [DecidableEq Digest] (fIn : M → Digest)
    (seen : List (M × Tag)) (m : M) (_ : Tag) (_ : List (M × Tag)) : Bool :=
  (lookupVal seen m).isNone && (lookupIn fIn seen (fIn m)).isSome

private theorem lookupIn_of_lookupVal [DecidableEq M] [DecidableEq Digest]
    (fIn : M → Digest) {seen : List (M × Tag)}
    (hcons : ∀ a ∈ seen, ∀ b ∈ seen, fIn a.1 = fIn b.1 → a.2 = b.2)
    {m : M} {t : Tag} (hl : lookupVal seen m = some t) :
    lookupIn fIn seen (fIn m) = some t := by
  simp only [lookupVal, Option.map_eq_some_iff] at hl
  obtain ⟨p, hp, rfl⟩ := hl
  have hpm := List.mem_of_find?_eq_some hp
  have hp1 : p.1 = m := by simpa using List.find?_some hp
  cases hf : seen.find? (fun q => decide (fIn q.1 = fIn m)) with
  | none =>
    have hfalse := List.find?_eq_none.mp hf p hpm
    simp [hp1] at hfalse
  | some q =>
    have hqm := List.mem_of_find?_eq_some hf
    have hq1 : fIn q.1 = fIn m := by simpa using List.find?_some hf
    simp only [lookupIn, hf, Option.map_some]
    exact congrArg some (hcons q hqm p hpm (hq1.trans (congrArg fIn hp1.symm)))

private theorem overrideIn_cons_of_some [DecidableEq Digest] (fIn : M → Digest)
    {seen : List (M × Tag)} {m : M} {t : Tag} (h : lookupIn fIn seen (fIn m) = some t)
    (fOut : Digest → Tag) :
    overrideIn fIn ((m, t) :: seen) fOut = overrideIn fIn seen fOut := by
  funext x
  simp only [overrideIn, lookupIn, List.find?_cons]
  by_cases hx : fIn m = x
  · subst hx
    simp only [decide_true, Option.map_some, Option.getD_some]
    exact (congrArg (fun o => o.getD (fOut (fIn m))) h).symm
  · simp [hx]

private theorem overrideIn_update_of_none [DecidableEq Digest] (fIn : M → Digest)
    {seen : List (M × Tag)} {m : M} (h : lookupIn fIn seen (fIn m) = none)
    (fOut : Digest → Tag) (t : Tag) :
    overrideIn fIn seen (Function.update fOut (fIn m) t) =
      overrideIn fIn ((m, t) :: seen) fOut := by
  funext x
  simp only [overrideIn, lookupIn, List.find?_cons]
  by_cases hx : fIn m = x
  · subst hx
    simp only [decide_true, Option.map_some, Option.getD_some]
    simpa [lookupIn] using congrArg (fun o => o.getD t) h
  · simp [hx, Function.update_of_ne (Ne.symm hx)]

private theorem runWith_query_inl {α σ : Type}
    (oracle : M → StateT σ PMF Tag) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : M => Tag) α) (s : σ) :
    runWith oracle (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) s =
      (PMF.uniformOfFintype (Fin (n + 1))).bind fun c => runWith oracle (cont c) s := by
  rw [PFunctor.FreeM.bind_eq_bind]
  change runWith oracle (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) s = _
  rw [runWith_sample_bind, ProbComp.eval_unifFin]

private theorem hcons_cons_of_some [DecidableEq Digest]
    (fIn : M → Digest) {seen : List (M × Tag)} {m : M} {t : Tag}
    (hcons : ∀ a ∈ seen, ∀ b ∈ seen, fIn a.1 = fIn b.1 → a.2 = b.2)
    (hi : lookupIn fIn seen (fIn m) = some t) :
    ∀ a ∈ (m, t) :: seen, ∀ b ∈ (m, t) :: seen, fIn a.1 = fIn b.1 → a.2 = b.2 := by
  have hspec := (Option.map_eq_some_iff.mp hi).choose_spec
  have hmem := List.mem_of_find?_eq_some hspec.1
  have hp1 : fIn (Option.map_eq_some_iff.mp hi).choose.1 = fIn m := by
    simpa using List.find?_some hspec.1
  rintro a ha b hb hab
  rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
  · rfl
  · exact hspec.2.symm.trans (hcons _ hmem b hb (hp1.trans hab))
  · exact (hcons a ha _ hmem (hab.trans hp1.symm)).trans hspec.2
  · exact hcons a ha b hb hab

private theorem hcons_cons_of_none [DecidableEq Digest]
    (fIn : M → Digest) {seen : List (M × Tag)} {m : M} (t : Tag)
    (hcons : ∀ a ∈ seen, ∀ b ∈ seen, fIn a.1 = fIn b.1 → a.2 = b.2)
    (hnone : lookupIn fIn seen (fIn m) = none) :
    ∀ a ∈ (m, t) :: seen, ∀ b ∈ (m, t) :: seen, fIn a.1 = fIn b.1 → a.2 = b.2 := by
  rintro a ha b hb hab
  rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
  · rfl
  · exact absurd (List.find?_eq_none.mp (Option.map_eq_none_iff.mp hnone) b hb)
      (by simp [hab.symm])
  · exact absurd (List.find?_eq_none.mp (Option.map_eq_none_iff.mp hnone) a ha)
      (by simp [hab])
  · exact hcons a ha b hb hab

private theorem bind_uniform_overrideIn_eq_runWith {α Mid : Type}
    [DecidableEq M] [Fintype Mid] [DecidableEq Mid] [Fintype Tag] [Nonempty Tag]
    (fIn : M → Mid) (P : ProbOracleComp (fun _ : M => Tag) α) :
    ∀ (seen : List (M × Tag)),
      (∀ a ∈ seen, ∀ b ∈ seen, fIn a.1 = fIn b.1 → a.2 = b.2) →
      (uniformOracle Mid Tag).bind (fun fOut =>
        ProbComp.eval (P.run fun m => pure (overrideIn fIn seen fOut (fIn m)))) =
        (runWith (lazyRealH fIn) P seen).map Prod.fst := by
  induction P using OracleComp.induction with
  | pure v =>
    intro seen _
    simp [PMF.bind_const]
  | query_bind q cont ih =>
    intro seen hcons
    cases q with
    | inl n =>
      rw [runWith_query_inl, PMF.map_bind]
      change (uniformOracle Mid Tag).bind (fun fOut =>
        ProbComp.eval ((ProbOracleComp.sample (ProbComp.unifFin n) >>= cont).run _)) = _
      simp_rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_unifFin]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun c => ih c seen hcons)
    | inr m =>
      rw [PFunctor.FreeM.bind_eq_bind]
      change (uniformOracle Mid Tag).bind (fun fOut =>
        ProbComp.eval ((ProbOracleComp.query (spec := fun _ : M => Tag) m >>= cont).run _)) =
        (runWith (lazyRealH fIn)
          (ProbOracleComp.query (spec := fun _ : M => Tag) m >>= cont) seen).map Prod.fst
      simp_rw [run_bind, run_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        runWith_bind, runWith_query, PMF.map_bind]
      unfold lazyRealH
      cases hv : lookupVal seen m with
      | some t =>
        simp only [overrideIn, lookupIn_of_lookupVal fIn hcons hv, Option.getD_some, PMF.pure_bind]
        exact ih t seen hcons
      | none =>
        cases hi : lookupIn fIn seen (fIn m) with
        | some t =>
          have hval : ∀ fOut, overrideIn fIn seen fOut (fIn m) = t := fun _ => by
            simp [overrideIn, hi]
          simp_rw [hval, PMF.pure_bind, ← overrideIn_cons_of_some fIn hi]
          exact ih t ((m, t) :: seen) (hcons_cons_of_some fIn hcons hi)
        | none =>
          conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update (fIn m)]
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
          refine congrArg (PMF.bind _) (funext fun t => ?_)
          simp_rw [show ∀ fOut, overrideIn fIn seen (Function.update fOut (fIn m) t) (fIn m) = t
            from fun _ => by simp [overrideIn, hi], overrideIn_update_of_none fIn hi]
          exact ih t ((m, t) :: seen) (hcons_cons_of_none fIn t hcons hi)

private theorem inv_lazyIdealH_latch [DecidableEq M] [DecidableEq Digest]
    [Fintype Tag] [Nonempty Tag] (fIn : M → Digest) (P : ProbOracleComp (fun _ : M => Tag) Bool)
    {a : Bool} {seen : List (M × Tag)} {flag : Bool}
    (hmem : (a, (seen, flag)) ∈
      (runWith (OracleComp.withLatch lazyIdealH (collBad fIn)) P ([], false)).support) :
    (seen.map Prod.fst).Nodup ∧ (flag = true → ¬ (seen.map (fIn ∘ Prod.fst)).Nodup) := by
  refine runWith_withLatch_invariant lazyIdealH (collBad fIn)
    (fun s fl => (s.map Prod.fst).Nodup ∧ (fl = true → ¬ (s.map (fIn ∘ Prod.fst)).Nodup))
    (fun m s fl ⟨hnd, hfl⟩ t s' hstep => ?_) P ⟨by simp, by simp⟩ hmem
  unfold lazyIdealH at hstep
  cases hv : lookupVal s m with
  | some _ =>
    simp only [hv, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    simpa [collBad, hv] using ⟨hnd, hfl⟩
  | none =>
    simp only [hv, PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
    obtain ⟨_, _, rfl, rfl⟩ := hstep
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun hor => ?_⟩
    · obtain ⟨p, hp, hpm⟩ := List.mem_map.mp hm
      have hnone := List.find?_eq_none.mp (Option.map_eq_none_iff.mp hv) p hp
      simp [hpm] at hnone
    · rcases Bool.or_eq_true_iff.mp hor with h1 | h2
      · intro hnd'
        exact hfl h1 (List.nodup_cons.mp hnd').2
      · intro hnd'
        simp only [collBad, hv, Option.isNone_none, Bool.true_and, lookupIn,
          Option.isSome_map] at h2
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h2
        exact (List.nodup_cons.mp hnd').1
          (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp⟩)

private theorem length_runWith_lazyIdealH_le [DecidableEq M] [Fintype Tag] [Nonempty Tag]
    {P : ProbOracleComp (fun _ : M => Tag) Bool} {k : ℕ} (hP : P.IsQueryBounded k) :
    ∀ (s₀ : List (M × Tag)) {a : Bool} {s : List (M × Tag)},
      (a, s) ∈ (runWith lazyIdealH P s₀).support → s.length ≤ s₀.length + k := by
  induction hP with
  | pure _ _ => exact fun _ _ _ hm => by simp_all [runWith_pure]
  | liftBind q cont n _ ih =>
    intro s₀ a s hm
    cases q with
    | inl d =>
      rw [← PFunctor.FreeM.bind_eq_bind, runWith_query_inl, PMF.mem_support_bind_iff] at hm
      exact hm.elim fun c hc => by simpa using ih c s₀ hc.2
    | inr m =>
      change (a, s) ∈ (runWith lazyIdealH (ProbOracleComp.query m >>= cont) s₀).support at hm
      rw [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨t, s₁⟩, h1, h2⟩ := hm
      have hstep : s₁.length ≤ s₀.length + 1 := by
        cases hv : lookupVal s₀ m <;> simp only [lazyIdealH, hv, PMF.mem_support_pure_iff,
          PMF.mem_support_map_iff, Prod.mk.injEq] at h1
        · obtain ⟨_, _, _, rfl⟩ := h1
          simp
        · simp [h1.2]
      exact (ih t s₁ h2).trans (Nat.add_right_comm s₀.length 1 n ▸ Nat.add_le_add_right hstep n)

private theorem bind_uniform_eq_runWith_withLatch {α Mid : Type}
    [DecidableEq M] [Fintype Mid] [DecidableEq Mid] [Fintype Tag] [Nonempty Tag]
    (fIn : M → Mid) (bad : List (M × Tag) → M → Tag → List (M × Tag) → Bool)
    (P : ProbOracleComp (fun _ : M => Tag) α) :
    ((uniformOracle Mid Tag).bind fun fOut =>
      ProbComp.eval (P.run fun m => pure (fOut (fIn m)))) =
      (runWith (OracleComp.withLatch (lazyRealH fIn) bad) P ([], false)).map Prod.fst := by
  have h0 := bind_uniform_overrideIn_eq_runWith fIn P [] (by simp)
  simp only [overrideIn, lookupIn, List.find?_nil, Option.map_none, Option.getD_none] at h0
  rw [h0, ← runWith_withLatch_map_fst (lazyRealH fIn) bad, PMF.map_comp]
  rfl

private theorem advantage_compose_pw_le [Fintype M] [DecidableEq M]
    [Fintype Digest] [DecidableEq Digest] [Fintype Tag] [Nonempty Tag]
    (P : ProbOracleComp (fun _ : M => Tag) Bool) (fIn : M → Digest) :
    (Game.advantage
      ((uniformOracle Digest Tag).bind fun fOut =>
        ProbComp.eval (P.run fun m => pure (fOut (fIn m))))
      ((uniformOracle M Tag).bind fun rf =>
        ProbComp.eval (P.run fun m => pure (rf m))) : ℝ≥0∞) ≤
      ((runWith lazyIdealH P []).map fun z =>
        decide (¬ (z.2.map (fIn ∘ Prod.fst)).Nodup)) true := by
  have hreal_eq := bind_uniform_eq_runWith_withLatch fIn (collBad fIn) P
  have hideal_eq : ((uniformOracle M Tag).bind fun rf =>
      ProbComp.eval (P.run fun m => pure (rf m))) =
      (runWith (OracleComp.withLatch lazyIdealH (collBad fIn)) P ([], false)).map Prod.fst := by
    simpa only [lazyRealH_id_eq_lazyIdealH, id_eq] using
      bind_uniform_eq_runWith_withLatch (id : M → M) (collBad fIn) P
  have hclose := ((ProbOracleComp.identicalUntilBad_withLatch lazyIdealH (lazyRealH fIn)
    (collBad fIn) fun m seen _ _ hnb => by
      unfold lazyIdealH lazyRealH
      cases hv : lookupVal seen m with
      | some _ => rfl
      | none =>
        simp only [collBad, hv, Option.isNone_none, Bool.true_and] at hnb
        cases h : lookupIn fIn seen (fIn m)
        · simp
        · simp [h] at hnb).closeTo_run P ([], false)).map Prod.fst
  rw [Game.closeTo_iff_coe_advantage_le, Game.advantage_comm, ← hreal_eq, ← hideal_eq] at hclose
  refine hclose.trans (le_of_le_of_eq ?_ (by
    rw [← runWith_withLatch_map_fst lazyIdealH (collBad fIn) P [] false, PMF.map_comp]))
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hmem : x ∈
      (runWith (OracleComp.withLatch lazyIdealH (collBad fIn)) P ([], false)).support
  · by_cases hbad : OracleComp.FlagBad x.2
    · rw [Set.indicator_of_mem hbad, Set.indicator_of_mem (by
        simp [(inv_lazyIdealH_latch fIn P hmem).2 hbad])]
    · simp [hbad]
  · rw [PMF.mem_support_iff, not_not] at hmem
    simp [Set.indicator_apply, hmem]

private theorem seed_not_nodup_le {KH : Type} {q : ℕ} {ε : ℝ≥0}
    {seed : PMF KH} {h : KH → M → Digest} (hh : IsUniversalHash seed h (ε : ℝ≥0∞))
    (seen : List (M × Tag)) (hnd : (seen.map Prod.fst).Nodup) (hlen : seen.length ≤ q) :
    seed.toOuterMeasure {kh | ¬ (seen.map (h kh ∘ Prod.fst)).Nodup} ≤
      (q.choose 2 : ℝ≥0∞) * (ε : ℝ≥0∞) := by
  classical
  let S : Finset M := (seen.map Prod.fst).toFinset
  have hsub : {kh : KH | ¬ (seen.map (h kh ∘ Prod.fst)).Nodup} ⊆
      {kh : KH | ¬ Set.InjOn (h kh) S} := fun kh hbad hinj => by
    apply hbad
    rw [show seen.map (h kh ∘ Prod.fst) = (seen.map Prod.fst).map (h kh) by
      simp [List.map_map]]
    exact (List.nodup_map_iff_inj_on hnd).mpr fun x hx y hy hxy =>
      hinj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) hxy
  have hcard : S.card ≤ q := (List.toFinset_card_le _).trans (by simpa using hlen)
  exact ((MeasureTheory.measure_mono hsub).trans (hh.toOuterMeasure_not_injOn_le S)).trans
    (by gcongr)

/-- **Adaptive UHF-then-RO Composition Switching Bound.** For any `eps`-almost-universal hash
family `(seed, h)` and any `q`-query Boolean oracle program `P`, the composition `fOut . h kh`
(with `kh <- seed` and `fOut <- uniformOracle Digest Tag` independent) is indistinguishable from a
uniform random function `rf <- uniformOracle M Tag` with advantage at most `q.choose 2 * eps`. -/
public theorem advantage_compose_uhf_le {KH : Type}
    [Fintype M] [DecidableEq M] [Fintype Digest] [DecidableEq Digest]
    [Fintype Tag] [Nonempty Tag] {q : ℕ} {ε : ℝ≥0}
    (seed : PMF KH) (h : KH → M → Digest) (hh : IsUniversalHash seed h ε)
    (P : ProbOracleComp (fun _ : M => Tag) Bool) (hP : P.IsQueryBounded q) :
    (Game.advantage
      (seed.bind fun kh => (uniformOracle Digest Tag).bind fun fOut =>
        ProbComp.eval (P.run fun m => pure (fOut (h kh m))))
      ((uniformOracle M Tag).bind fun rf =>
        ProbComp.eval (P.run fun m => pure (rf m))) : ℝ) ≤
      (q.choose 2 : ℝ) * (ε : ℝ) := by
  have htop : ((q.choose 2 : ℝ≥0∞) * (ε : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  suffices hbd : (Game.advantage
      (seed.bind fun kh => (uniformOracle Digest Tag).bind fun fOut =>
        ProbComp.eval (P.run fun m => pure (fOut (h kh m))))
      (seed.bind fun _ => (uniformOracle M Tag).bind fun rf =>
        ProbComp.eval (P.run fun m => pure (rf m))) : ℝ≥0∞) ≤
      (q.choose 2 : ℝ≥0∞) * (ε : ℝ≥0∞) by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal,
      PMF.bind_const] using ENNReal.toReal_mono htop hbd
  refine ((Game.coe_advantage_bind_le_tsum seed _ _).trans
    (tsum_le_tsum fun kh =>
      mul_le_mul_of_nonneg_left (advantage_compose_pw_le P (h kh)) zero_le)).trans ?_
  have hswap : (∑' kh : KH, seed kh *
      ((runWith lazyIdealH P []).map fun z => decide (¬ (z.2.map (h kh ∘ Prod.fst)).Nodup)) true) =
      ∑' z, (runWith lazyIdealH P []) z *
        seed.toOuterMeasure {kh | ¬ (z.2.map (h kh ∘ Prod.fst)).Nodup} := by
    rw [← PMF.bind_apply]
    simp_rw [PMF.map]
    rw [PMF.bind_comm, PMF.bind_apply]
    refine tsum_congr fun z => congrArg ((runWith lazyIdealH P []) z * ·) ?_
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    exact tsum_congr fun kh => by
      by_cases hb : (z.2.map (h kh ∘ Prod.fst)).Nodup <;> simp [hb]
  rw [hswap]
  calc ∑' z, (runWith lazyIdealH P []) z *
        seed.toOuterMeasure {kh | ¬ (z.2.map (h kh ∘ Prod.fst)).Nodup}
      ≤ ∑' z, (runWith lazyIdealH P []) z * ((q.choose 2 : ℝ≥0∞) * (ε : ℝ≥0∞)) := by
        refine tsum_le_tsum fun z => ?_
        by_cases hz : z ∈ (runWith lazyIdealH P []).support
        · let kh0 : KH := seed.support_nonempty.some
          obtain ⟨⟨_, _, _⟩, hfl, hmap⟩ := (PMF.mem_support_map_iff _ _ _).mp
            ((runWith_withLatch_map_fst lazyIdealH (collBad (h kh0)) P [] false).symm ▸ hz)
          obtain ⟨_, rfl⟩ := Prod.mk.inj hmap
          exact mul_le_mul_of_nonneg_left
            (seed_not_nodup_le hh z.2 (inv_lazyIdealH_latch (h kh0) P hfl).1
              (by simpa using length_runWith_lazyIdealH_le hP [] hz)) zero_le
        · rw [PMF.mem_support_iff, not_not] at hz
          simp [hz]
    _ = (q.choose 2 : ℝ≥0∞) * (ε : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Adaptive AXU-then-RO Composition Switching Bound.** Corollary of `advantage_compose_uhf_le`
for `eps`-almost-Delta-universal (`eps`-AXU) hash families. -/
public theorem advantage_compose_axu_le {KH : Type}
    [Fintype M] [DecidableEq M] [AddGroup Digest] [Fintype Digest] [DecidableEq Digest]
    [Fintype Tag] [Nonempty Tag] {q : ℕ} {ε : ℝ≥0}
    (seed : PMF KH) (h : KH → M → Digest) (hh : IsDeltaUniversalHash seed h ε)
    (P : ProbOracleComp (fun _ : M => Tag) Bool) (hP : P.IsQueryBounded q) :
    (Game.advantage
      (seed.bind fun kh => (uniformOracle Digest Tag).bind fun fOut =>
        ProbComp.eval (P.run fun m => pure (fOut (h kh m))))
      ((uniformOracle M Tag).bind fun rf =>
        ProbComp.eval (P.run fun m => pure (rf m))) : ℝ) ≤
      (q.choose 2 : ℝ) * (ε : ℝ) :=
  advantage_compose_uhf_le seed h hh.isUniversalHash P hP

end Cslib.Crypto.AIROM.SaltedCWMAC
