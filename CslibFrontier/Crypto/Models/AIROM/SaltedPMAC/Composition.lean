/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.UniformBound

/-!
# Adaptive Composition of XOR-Hash and a Uniform Outer Random Function

This internal module proves the adaptive `q`-query switching bound between composing a uniform
position-tagged XOR-hash table `fIn : BitString m x Fin L -> BitString m` with an independent
uniform outer random function `fOut : BitString m -> BitString m`, and a single uniform random
function `rf : PMACMsg m L -> BitString m`:

```
Adv(fOut . xorHash fIn, rf) <= q.choose 2 / 2 ^ m.
```

The digest collision union bound reuses `Cslib.Crypto.UHF.isDeltaUniversalHash_xorHash`.
-/

namespace Cslib.Crypto.AIROM.SaltedPMAC

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Compose

variable {M Mid Tag : Type}

private def lookupIn [DecidableEq Mid] (h : M → Mid) (seen : List (M × Tag))
    (x : Mid) : Option Tag :=
  (seen.find? fun p => decide (h p.1 = x)).map Prod.snd

private def lookupVal [DecidableEq M] (seen : List (M × Tag)) (m : M) : Option Tag :=
  lookupIn id seen m

private def overrideIn [DecidableEq Mid] (h : M → Mid) (seen : List (M × Tag))
    (fOut : Mid → Tag) (x : Mid) : Tag :=
  (lookupIn h seen x).getD (fOut x)

private noncomputable def lazyRealH [DecidableEq M] [DecidableEq Mid]
    [Fintype Tag] [Nonempty Tag] (h : M → Mid) (m : M) :
    StateT (List (M × Tag)) PMF Tag :=
  fun seen =>
    match lookupVal seen m with
    | some t => PMF.pure (t, seen)
    | none =>
      match lookupIn h seen (h m) with
      | some t => PMF.pure (t, (m, t) :: seen)
      | none => (PMF.uniformOfFintype Tag).map fun t => (t, (m, t) :: seen)

private noncomputable def lazyIdealH [DecidableEq M] [Fintype Tag] [Nonempty Tag]
    (m : M) : StateT (List (M × Tag)) PMF Tag :=
  fun seen =>
    match lookupVal seen m with
    | some t => PMF.pure (t, seen)
    | none => (PMF.uniformOfFintype Tag).map fun t => (t, (m, t) :: seen)

private theorem lazyRealH_id_eq_lazyIdealH [DecidableEq M] [Fintype Tag] [Nonempty Tag] :
    lazyRealH (M := M) (Tag := Tag) id = lazyIdealH := by
  funext m seen
  simp only [lazyRealH, lazyIdealH, lookupVal, id_eq]
  cases lookupIn id seen m <;> simp

private def collBad [DecidableEq M] [DecidableEq Mid] (h : M → Mid)
    (seen : List (M × Tag)) (m : M) (_ : Tag) (_ : List (M × Tag)) : Bool :=
  (lookupVal seen m).isNone && (lookupIn h seen (h m)).isSome

private theorem lookupIn_of_lookupVal [DecidableEq M] [DecidableEq Mid]
    (h : M → Mid) {seen : List (M × Tag)}
    (hcons : ∀ a ∈ seen, ∀ b ∈ seen, h a.1 = h b.1 → a.2 = b.2)
    {m : M} {t : Tag} (hl : lookupVal seen m = some t) :
    lookupIn h seen (h m) = some t := by
  simp only [lookupVal, lookupIn, Option.map_eq_some_iff] at hl
  obtain ⟨p, hp, rfl⟩ := hl
  have hpm := List.mem_of_find?_eq_some hp
  have hp1 : p.1 = m := by simpa using List.find?_some hp
  cases hf : seen.find? (fun q => decide (h q.1 = h m)) with
  | none =>
    have hfalse := List.find?_eq_none.mp hf p hpm
    simp [hp1] at hfalse
  | some q =>
    have hqm := List.mem_of_find?_eq_some hf
    have hq1 : h q.1 = h m := by simpa using List.find?_some hf
    simp only [lookupIn, hf, Option.map_some]
    exact congrArg some (hcons q hqm p hpm (hq1.trans (congrArg h hp1.symm)))

private theorem overrideIn_cons_of_some [DecidableEq Mid] (h : M → Mid)
    {seen : List (M × Tag)} {m : M} {t : Tag} (hl : lookupIn h seen (h m) = some t)
    (fOut : Mid → Tag) :
    overrideIn h ((m, t) :: seen) fOut = overrideIn h seen fOut := by
  funext x
  simp only [overrideIn, lookupIn, List.find?_cons]
  by_cases hx : h m = x
  · subst hx
    simp only [decide_true, Option.map_some, Option.getD_some]
    exact (congrArg (fun o => o.getD (fOut (h m))) hl).symm
  · simp [hx]

private theorem overrideIn_update_of_none [DecidableEq Mid] (h : M → Mid)
    {seen : List (M × Tag)} {m : M} (hl : lookupIn h seen (h m) = none)
    (fOut : Mid → Tag) (t : Tag) :
    overrideIn h seen (Function.update fOut (h m) t) =
      overrideIn h ((m, t) :: seen) fOut := by
  funext x
  simp only [overrideIn, lookupIn, List.find?_cons]
  by_cases hx : h m = x
  · subst hx
    simp only [decide_true, Option.map_some, Option.getD_some]
    simpa [lookupIn] using congrArg (fun o => o.getD t) hl
  · simp [hx, Function.update_of_ne (Ne.symm hx)]

private theorem runWith_query_inl {α σ : Type}
    (oracle : M → StateT σ PMF Tag) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : M => Tag) α) (s : σ) :
    runWith oracle (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) s =
      (PMF.uniformOfFintype (Fin (n + 1))).bind fun c => runWith oracle (cont c) s := by
  rw [PFunctor.FreeM.bind_eq_bind]
  change runWith oracle (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) s = _
  rw [runWith_sample_bind, ProbComp.eval_unifFin]

private theorem hcons_cons_of_some [DecidableEq Mid]
    (h : M → Mid) {seen : List (M × Tag)} {m : M} {t : Tag}
    (hcons : ∀ a ∈ seen, ∀ b ∈ seen, h a.1 = h b.1 → a.2 = b.2)
    (hi : lookupIn h seen (h m) = some t) :
    ∀ a ∈ (m, t) :: seen, ∀ b ∈ (m, t) :: seen, h a.1 = h b.1 → a.2 = b.2 := by
  have hspec := (Option.map_eq_some_iff.mp hi).choose_spec
  have hmem := List.mem_of_find?_eq_some hspec.1
  have hp1 : h (Option.map_eq_some_iff.mp hi).choose.1 = h m := by
    simpa using List.find?_some hspec.1
  rintro a ha b hb hab
  rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
  · rfl
  · exact hspec.2.symm.trans (hcons _ hmem b hb (hp1.trans hab))
  · exact (hcons a ha _ hmem (hab.trans hp1.symm)).trans hspec.2
  · exact hcons a ha b hb hab

private theorem hcons_cons_of_none [DecidableEq Mid]
    (h : M → Mid) {seen : List (M × Tag)} {m : M} (t : Tag)
    (hcons : ∀ a ∈ seen, ∀ b ∈ seen, h a.1 = h b.1 → a.2 = b.2)
    (hnone : lookupIn h seen (h m) = none) :
    ∀ a ∈ (m, t) :: seen, ∀ b ∈ (m, t) :: seen, h a.1 = h b.1 → a.2 = b.2 := by
  rintro a ha b hb hab
  rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
  · rfl
  · exact absurd (List.find?_eq_none.mp (Option.map_eq_none_iff.mp hnone) b hb)
      (by simp [hab.symm])
  · exact absurd (List.find?_eq_none.mp (Option.map_eq_none_iff.mp hnone) a ha)
      (by simp [hab])
  · exact hcons a ha b hb hab

private theorem bind_uniform_overrideIn_eq_runWith {α : Type}
    [DecidableEq M] [Fintype Mid] [DecidableEq Mid] [Fintype Tag] [Nonempty Tag]
    (h : M → Mid) (P : ProbOracleComp (fun _ : M => Tag) α) :
    ∀ (seen : List (M × Tag)),
      (∀ a ∈ seen, ∀ b ∈ seen, h a.1 = h b.1 → a.2 = b.2) →
      (uniformOracle Mid Tag).bind (fun fOut =>
        ProbComp.eval (P.run fun m => pure (overrideIn h seen fOut (h m)))) =
        (runWith (lazyRealH h) P seen).map Prod.fst := by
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
        (runWith (lazyRealH h)
          (ProbOracleComp.query (spec := fun _ : M => Tag) m >>= cont) seen).map Prod.fst
      simp_rw [run_bind, run_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        runWith_bind, runWith_query, PMF.map_bind]
      unfold lazyRealH
      cases hv : lookupVal seen m with
      | some t =>
        simp only [overrideIn, lookupIn_of_lookupVal h hcons hv, Option.getD_some, PMF.pure_bind]
        exact ih t seen hcons
      | none =>
        cases hi : lookupIn h seen (h m) with
        | some t =>
          have hval : ∀ fOut, overrideIn h seen fOut (h m) = t := fun _ => by
            simp [overrideIn, hi]
          simp_rw [hval, PMF.pure_bind, ← overrideIn_cons_of_some h hi]
          exact ih t ((m, t) :: seen) (hcons_cons_of_some h hcons hi)
        | none =>
          conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update (h m)]
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
          refine congrArg (PMF.bind _) (funext fun t => ?_)
          simp_rw [show ∀ fOut, overrideIn h seen (Function.update fOut (h m) t) (h m) = t
            from fun _ => by simp [overrideIn, hi], overrideIn_update_of_none h hi]
          exact ih t ((m, t) :: seen) (hcons_cons_of_none h t hcons hi)

private theorem inv_lazyIdealH_latch [DecidableEq M] [DecidableEq Mid]
    [Fintype Tag] [Nonempty Tag] (h : M → Mid) (P : ProbOracleComp (fun _ : M => Tag) Bool)
    {a : Bool} {seen : List (M × Tag)} {flag : Bool}
    (hmem : (a, (seen, flag)) ∈
      (runWith (OracleComp.withLatch lazyIdealH (collBad h)) P ([], false)).support) :
    (seen.map Prod.fst).Nodup ∧ (flag = true → ¬ (seen.map (h ∘ Prod.fst)).Nodup) := by
  refine runWith_withLatch_invariant lazyIdealH (collBad h)
    (fun s fl => (s.map Prod.fst).Nodup ∧ (fl = true → ¬ (s.map (h ∘ Prod.fst)).Nodup))
    (fun m s fl ⟨hnd, hfl⟩ t s' hstep => ?_) P ⟨by simp, by simp⟩ hmem
  unfold lazyIdealH at hstep
  cases hv : lookupVal s m with
  | some t0 =>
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

private theorem bind_uniform_eq_runWith_withLatch {α : Type}
    [DecidableEq M] [Fintype Mid] [DecidableEq Mid] [Fintype Tag] [Nonempty Tag]
    (h : M → Mid) (bad : List (M × Tag) → M → Tag → List (M × Tag) → Bool)
    (P : ProbOracleComp (fun _ : M => Tag) α) :
    ((uniformOracle Mid Tag).bind fun fOut =>
      ProbComp.eval (P.run fun m => pure (fOut (h m)))) =
      (runWith (OracleComp.withLatch (lazyRealH h) bad) P ([], false)).map Prod.fst := by
  have h0 := bind_uniform_overrideIn_eq_runWith h P [] (by simp)
  simp only [overrideIn, lookupIn, List.find?_nil, Option.map_none, Option.getD_none] at h0
  rw [h0, ← runWith_withLatch_map_fst (lazyRealH h) bad, PMF.map_comp]
  rfl

private theorem advantage_compose_pw_le [Fintype M] [DecidableEq M]
    [Fintype Mid] [DecidableEq Mid] [Fintype Tag] [Nonempty Tag]
    (P : ProbOracleComp (fun _ : M => Tag) Bool) (h : M → Mid) :
    (Game.advantage
      ((uniformOracle Mid Tag).bind fun fOut =>
        ProbComp.eval (P.run fun m => pure (fOut (h m))))
      ((uniformOracle M Tag).bind fun rf =>
        ProbComp.eval (P.run fun m => pure (rf m))) : ℝ≥0∞) ≤
      ((runWith lazyIdealH P []).map fun z =>
        decide (¬ (z.2.map (h ∘ Prod.fst)).Nodup)) true := by
  have hreal_eq := bind_uniform_eq_runWith_withLatch h (collBad h) P
  have hideal_eq : ((uniformOracle M Tag).bind fun rf =>
      ProbComp.eval (P.run fun m => pure (rf m))) =
      (runWith (OracleComp.withLatch lazyIdealH (collBad h)) P ([], false)).map Prod.fst := by
    simpa only [lazyRealH_id_eq_lazyIdealH, id_eq] using
      bind_uniform_eq_runWith_withLatch (id : M → M) (collBad h) P
  have hclose := ((ProbOracleComp.identicalUntilBad_withLatch lazyIdealH (lazyRealH h)
    (collBad h) fun m seen _ _ hnb => by
      unfold lazyIdealH lazyRealH
      cases hv : lookupVal seen m with
      | some _ => rfl
      | none =>
        simp only [collBad, hv, Option.isNone_none, Bool.true_and] at hnb
        cases hf : lookupIn h seen (h m)
        · simp
        · simp [hf] at hnb).closeTo_run P ([], false)).map Prod.fst
  rw [Game.closeTo_iff_coe_advantage_le, Game.advantage_comm, ← hreal_eq, ← hideal_eq] at hclose
  refine hclose.trans (le_of_le_of_eq ?_ (by
    rw [← runWith_withLatch_map_fst lazyIdealH (collBad h) P [] false, PMF.map_comp]))
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hmem : x ∈
      (runWith (OracleComp.withLatch lazyIdealH (collBad h)) P ([], false)).support
  · by_cases hbad : OracleComp.FlagBad x.2
    · rw [Set.indicator_of_mem hbad, Set.indicator_of_mem (by
        simp [(inv_lazyIdealH_latch h P hmem).2 hbad])]
    · simp [hbad]
  · rw [PMF.mem_support_iff, not_not] at hmem
    simp [Set.indicator_apply, hmem]

private theorem prob_not_nodup_xorHash_le {m L q : ℕ}
    (seen : List (PMACMsg m L × BitString m))
    (hnd : (seen.map Prod.fst).Nodup) (hlen : seen.length ≤ q) :
    (uniformOracle (BitString m × Fin L) (BitString m)).toOuterMeasure
      {fIn | ¬ (seen.map (fun p => UHF.xorHash fIn p.1)).Nodup} ≤
      (q.choose 2 : ℝ≥0∞) / (2 ^ m : ℝ≥0∞) := by
  let pairs := (Finset.univ : Finset (Fin seen.length)).powersetCard 2
  have hsub : {fIn : BitString m × Fin L → BitString m |
        ¬ (seen.map (fun p => UHF.xorHash fIn p.1)).Nodup} ⊆
      ⋃ s ∈ pairs, {fIn | ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
        UHF.xorHash fIn seen[i].1 = UHF.xorHash fIn seen[j].1} := by
    intro fIn hf
    simp only [Set.mem_ofPred_eq, List.nodup_iff_injective_getElem, Function.Injective,
      not_forall] at hf
    obtain ⟨i, j, heq, hne⟩ := hf
    let i' : Fin seen.length := ⟨i.val, by simpa using i.isLt⟩
    let j' : Fin seen.length := ⟨j.val, by simpa using j.isLt⟩
    have hij : i' ≠ j' := fun h =>
      hne (Fin.ext (congrArg (Fin.val : Fin seen.length → ℕ) h))
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair hij⟩) ?_
    exact ⟨i', Finset.mem_insert_self _ _, j',
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hij,
      by simpa [i', j'] using heq⟩
  refine (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ s ∈ pairs,
      (uniformOracle (BitString m × Fin L) (BitString m)).toOuterMeasure
        {fIn | ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
          UHF.xorHash fIn seen[i].1 = UHF.xorHash fIn seen[j].1} ≤
        (2 ^ m : ℝ≥0∞)⁻¹ := by
    intro s hs
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    have hmsg_ne : seen[i].1 ≠ seen[j].1 := fun heq => hij <| Fin.ext (by
      simpa using congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩) (by simpa using heq)))
    have hset : {fIn : BitString m × Fin L → BitString m |
          ∃ a ∈ ({i, j} : Finset _), ∃ b ∈ ({i, j} : Finset _), a ≠ b ∧
            UHF.xorHash fIn seen[a].1 = UHF.xorHash fIn seen[b].1} ⊆
        {fIn | UHF.xorHash fIn seen[i].1 = UHF.xorHash fIn seen[j].1} := by
      rintro fIn ⟨a, ha, b, hb, hab, heq⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact heq
      · exact heq.symm
      · exact absurd rfl hab
    have hdu := UHF.isDeltaUniversalHash_xorHash (X := BitString m) (Y := BitString m) (ℓ := L)
      seen[i].1 seen[j].1 hmsg_ne
    refine (MeasureTheory.measure_mono hset).trans ?_
    simpa only [uniformOracle, BitString.card, Nat.cast_pow, Nat.cast_ofNat, sub_eq_zero] using
      hdu 0
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    div_eq_mul_inv]
  gcongr

/-- **Adaptive XOR-Hash Composition Bound.** Any `q`-query Boolean oracle program distinguishes
`fOut . xorHash fIn` (with independent uniform `fIn : BitString m x Fin L -> BitString m` and
`fOut : BitString m -> BitString m`) from a single uniform random function
`rf : PMACMsg m L -> BitString m` with advantage at most `q.choose 2 / 2 ^ m`. -/
public theorem advantage_compose_xorHash_le {m L q : ℕ}
    (P : ProbOracleComp (fun _ : PMACMsg m L => BitString m) Bool) (hP : P.IsQueryBounded q) :
    (Game.advantage
      ((uniformOracle (BitString m × Fin L) (BitString m)).bind fun fIn =>
        (uniformOracle (BitString m) (BitString m)).bind fun fOut =>
          ProbComp.eval (P.run fun msg => pure (fOut (UHF.xorHash fIn msg))))
      ((uniformOracle (PMACMsg m L) (BitString m)).bind fun rf =>
        ProbComp.eval (P.run fun msg => pure (rf msg))) : ℝ) ≤
      (q.choose 2 : ℝ) / (2 : ℝ) ^ m := by
  suffices hbd : (Game.advantage
      ((uniformOracle (BitString m × Fin L) (BitString m)).bind fun fIn =>
        (uniformOracle (BitString m) (BitString m)).bind fun fOut =>
          ProbComp.eval (P.run fun msg => pure (fOut (UHF.xorHash fIn msg))))
      ((uniformOracle (BitString m × Fin L) (BitString m)).bind fun _ =>
        (uniformOracle (PMACMsg m L) (BitString m)).bind fun rf =>
          ProbComp.eval (P.run fun msg => pure (rf msg))) : ℝ≥0∞) ≤
      (q.choose 2 : ℝ≥0∞) / (2 ^ m : ℝ≥0∞) by
    have htop : ((q.choose 2 : ℝ≥0∞) / (2 ^ m : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
    simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ENNReal.coe_toReal, PMF.bind_const] using ENNReal.toReal_mono htop hbd
  refine ((Game.coe_advantage_bind_le_tsum (uniformOracle (BitString m × Fin L) (BitString m))
      _ _).trans (tsum_le_tsum fun fIn =>
        mul_le_mul_of_nonneg_left (advantage_compose_pw_le P (fun msg => UHF.xorHash fIn msg))
          zero_le)).trans ?_
  rw [← PMF.bind_apply, uniformOracle]
  exact Probability.PMF.bind_uniformOfFintype_map_true_le (runWith lazyIdealH P [])
    (fun fIn z => decide (¬ (z.2.map ((fun msg => UHF.xorHash fIn msg) ∘ Prod.fst)).Nodup))
    _ fun z hz => by
      let f0 : PMACMsg m L → BitString m := fun _ => 0
      obtain ⟨⟨_, _, _⟩, hfl, hmap⟩ := (PMF.mem_support_map_iff _ _ _).mp
        ((runWith_withLatch_map_fst lazyIdealH (collBad f0) P [] false).symm ▸ hz)
      obtain ⟨_, rfl⟩ := Prod.mk.inj hmap
      simpa only [uniformOracle, Set.mem_ofPred_eq, decide_eq_true_eq, Function.comp_def] using
        prob_not_nodup_xorHash_le z.2 (inv_lazyIdealH_latch f0 P hfl).1
          (by simpa using length_runWith_lazyIdealH_le hP [] hz)

end Compose

end Cslib.Crypto.AIROM.SaltedPMAC
