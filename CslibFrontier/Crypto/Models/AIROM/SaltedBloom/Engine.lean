/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBloom.Defs
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product -- shake: keep (uniformOfFintype_update)
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bit-Fixing Random Oracle Bound for Salted Bloom Filters

This module proves the `(P, T)`-`BF-ROM` false-positive probability bound for a salted `k`-hash,
`m`-bit Bloom filter storing `D : Finset X`:
`P / |Salt| + (T + 1) * (min 1 (D.card * k / m)) ^ k`.

## Main results

* `Cslib.Crypto.AIROM.SaltedBloom.toPMF_bind_plantNonMembers`: resampling all non-member coordinates
  under a salt `a` with no fixed coordinates preserves `O.toPMF`.
* `Cslib.Crypto.AIROM.SaltedBloom.bfrom_saltedBloom_le`: unconditional concrete `(P, T)`-`BF-ROM`
  false-positive upper bound.

## Implementation notes

For a good salt `a` (carrying no coordinates in `O.fixed`), all coordinates `(a, i, x)` with
`x not in D` are planted from an independent uniform table `g : Fin k x X -> Fin m`, while `H`
fixes the Bloom filter bit set `S := bloomBits H a D` and answers all other queries locally. On
the reduced oracle `g`, we track the supermartingale score
`sum_{x touched, alive} (|S| / m) ^ rem(x)`, whose expected increase per fresh query is at most
`(|S| / m) ^ k`.
-/

namespace Cslib.Crypto.AIROM.SaltedBloom

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-- Replace all coordinates `(a, i, x)` with `x not in D` in `H` by the values of `g`. -/
@[expose] public def plantNonMembers {Salt X : Type} {k m : ℕ} [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (D : Finset X) (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m) :
    Salt × Fin k × X → Fin m :=
  fun (a', i, x) => if a' = a ∧ x ∉ D then g (i, x) else H (a', i, x)

private def plantSlice {Salt X : Type} {k m : ℕ} [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (s : Finset (Fin k × X))
    (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m) : Salt × Fin k × X → Fin m :=
  fun (a', i, x) => if a' = a ∧ (i, x) ∈ s then g (i, x) else H (a', i, x)

private theorem toPMF_bind_plantSlice {Salt X : Type} {k m P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (O : BitFixingOracle (Salt × Fin k × X) (Fin m) P) (a : Salt) :
    ∀ (s : Finset (Fin k × X)), (∀ q ∈ s, (a, q) ∉ O.fixed) →
      (O.toPMF.bind fun H =>
        (uniformOracle (Fin k × X) (Fin m)).map fun g => plantSlice a s H g) = O.toPMF := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    have h0 (H : Salt × Fin k × X → Fin m) :
        ((uniformOracle (Fin k × X) (Fin m)).map fun g => plantSlice a ∅ H g) = PMF.pure H := by
      have heq : (fun g => plantSlice a ∅ H g) = Function.const _ H :=
        funext fun _ => funext fun ⟨_, _, _⟩ => by simp [plantSlice]
      rw [heq, PMF.map_const]
    exact (congrArg (O.toPMF.bind ·) (funext h0)).trans (PMF.bind_pure _)
  | @insert q s hqs ih =>
    intro hdisj
    have hq : (a, q) ∉ O.fixed := hdisj q (Finset.mem_insert_self q s)
    have hcomm (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m) (y : Fin m) :
        plantSlice a (insert q s) H (Function.update g q y) =
          plantSlice a s (Function.update H (a, q) y) g := by
      funext ⟨a', i, x⟩
      by_cases h0 : (a', i, x) = (a, q)
      · rcases h0 with ⟨rfl, rfl⟩
        simp [plantSlice, hqs]
      · simp only [plantSlice, Finset.mem_insert, Function.update_of_ne h0]
        by_cases h2 : a' = a ∧ (i, x) ∈ s
        · have hne : (i, x) ≠ q := fun h => hqs (h ▸ h2.2)
          simp [h2, Function.update_of_ne hne]
        · have h1 : ¬ (a' = a ∧ ((i, x) = q ∨ (i, x) ∈ s)) := by
            rintro ⟨rfl, heq | hs⟩
            · exact h0 (by simp [heq])
            · exact h2 ⟨rfl, hs⟩
          simp [h2, h1]
    have hstep (H : Salt × Fin k × X → Fin m) :
        ((uniformOracle (Fin k × X) (Fin m)).map fun g => plantSlice a (insert q s) H g) =
          (PMF.uniformOfFintype (Fin m)).bind fun y =>
            (uniformOracle (Fin k × X) (Fin m)).map fun g =>
              plantSlice a s (Function.update H (a, q) y) g := by
      conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update q]
      simp only [uniformOracle, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, hcomm]
    calc _ = (O.toPMF.bind fun H => (PMF.uniformOfFintype (Fin m)).bind fun y =>
            (uniformOracle (Fin k × X) (Fin m)).map fun g =>
              plantSlice a s (Function.update H (a, q) y) g) :=
          congrArg (O.toPMF.bind ·) (funext hstep)
      _ = ((O.toPMF.bind fun H => (PMF.uniformOfFintype (Fin m)).map fun y =>
            Function.update H (a, q) y).bind fun H =>
              (uniformOracle (Fin k × X) (Fin m)).map fun g => plantSlice a s H g) := by
          simp only [pmf_norm, Function.comp_def]
      _ = O.toPMF := by
          rw [O.toPMF_bind_update_uniform hq,
            ih fun q' hq' => hdisj q' (Finset.mem_insert_of_mem hq')]

/-- For any salt `a` with no fixed coordinates in `O.fixed`, resampling all non-member coordinates
`(a, i, x)` (`x not in D`) independently and uniformly preserves `O.toPMF`. -/
public theorem toPMF_bind_plantNonMembers {Salt X : Type} {k m P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (O : BitFixingOracle (Salt × Fin k × X) (Fin m) P) (a : Salt) (D : Finset X)
    (hfa : ∀ u ∈ O.fixed, match u with | (a', _, _) => a' ≠ a) :
    (O.toPMF.bind fun H =>
      (uniformOracle (Fin k × X) (Fin m)).map fun g => plantNonMembers a D H g) = O.toPMF := by
  let s : Finset (Fin k × X) := Finset.univ.filter fun q => q.2 ∉ D
  have heq : (fun (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m) =>
      plantSlice a s H g) = plantNonMembers a D := by
    funext H g ⟨a', i, x⟩
    simp [plantSlice, plantNonMembers, s]
  simpa only [heq] using toPMF_bind_plantSlice O a s fun ⟨i, x⟩ _ hm => hfa (a, i, x) hm rfl

private def simAdv {Salt X α : Type} {k m : ℕ} [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (D : Finset X) (H : Salt × Fin k × X → Fin m) :
    ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) α →
      ProbOracleComp (fun _ : Fin k × X => Fin m) α
  | .pure v => .pure v
  | .liftBind (.inl d) cont => OracleComp.query (.inl d) >>= fun c => simAdv a D H (cont c)
  | .liftBind (.inr (a', i, x)) cont =>
    if a' = a ∧ x ∉ D then ProbOracleComp.query (i, x) >>= fun r => simAdv a D H (cont r)
    else simAdv a D H (cont (H (a', i, x)))

private theorem isQueryBounded_simAdv {Salt X α : Type} {k m : ℕ} [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (D : Finset X) (H : Salt × Fin k × X → Fin m)
    {p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) α} {t : ℕ} (hp : p.IsQueryBounded t) :
    (simAdv a D H p).IsQueryBounded t := by
  induction hp with
  | pure v n => exact .pure v n
  | liftBind q cont n _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      exact .liftBind (Sum.inl d) (fun c => simAdv a D H (cont c)) n ih
    | inr u =>
      rcases u with ⟨a', i, x⟩
      simp only [Sum.elim_inr]
      change (if a' = a ∧ x ∉ D then
          ProbOracleComp.query (i, x) >>= fun r => simAdv a D H (cont r)
        else simAdv a D H (cont (H (a', i, x)))).IsQueryBounded (n + 1)
      split_ifs
      · exact ((IsQueryBounded.query (i, x)).bind fun r => ih r).mono (Nat.add_comm 1 n).le
      · exact (ih (H (a', i, x))).mono (Nat.le_succ n)

private theorem run_simAdv {Salt X α : Type} {k m : ℕ} [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (D : Finset X) (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m) :
    ∀ p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) α,
      (simAdv a D H p).run (fun q => pure (g q)) =
        p.run (fun u => pure (plantNonMembers a D H g u))
  | .pure _ => rfl
  | .liftBind (.inl d) cont => by
    change ProbOracleComp.run
        (OracleComp.query (Sum.inl d) >>= fun c => simAdv a D H (cont c)) _ =
      ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= cont) _
    simp only [run_bind, run_simAdv a D H g]
    rfl
  | .liftBind (.inr (a', i, x)) cont => by
    have hstep : ProbOracleComp.run
        (PFunctor.FreeM.liftBind (Sum.inr (a', i, x)) cont)
        (fun u => pure (plantNonMembers a D H g u)) =
      ProbOracleComp.run (cont (plantNonMembers a D H g (a', i, x)))
        (fun u => pure (plantNonMembers a D H g u)) := by
      change ProbOracleComp.run
          (OracleComp.query (spec := probOracleSpec (fun _ : Salt × Fin k × X => Fin m))
            (Sum.inr (a', i, x)) >>= cont) _ = _
      rw [run_bind]
      rfl
    change ProbOracleComp.run (if a' = a ∧ x ∉ D then
        ProbOracleComp.query (i, x) >>= fun r => simAdv a D H (cont r)
      else simAdv a D H (cont (H (a', i, x)))) _ =
      ProbOracleComp.run (PFunctor.FreeM.liftBind (Sum.inr (a', i, x)) cont) _
    rw [hstep]
    by_cases hE : a' = a ∧ x ∉ D
    · simp [hE, plantNonMembers, run_bind, run_query, run_simAdv a D H g]
    · simp [hE, plantNonMembers, run_simAdv a D H g]

/-- Fixed-bit-set Bloom filter check over the reduced oracle `Fin k x X -> Fin m`: run `p` to
obtain `x`, query its `k` hash probes, and accept iff `x not in D` and all probes lie in `S`. -/
@[expose] public noncomputable def fixedBloomCheck {X : Type} {k m : ℕ} [DecidableEq X]
    (S : Finset (Fin m)) (D : Finset X) (p : ProbOracleComp (fun _ : Fin k × X => Fin m) X) :
    ProbOracleComp (fun _ : Fin k × X => Fin m) Bool := do
  let x ← p
  let probes ← queryList ((List.finRange k).map fun i => (i, x))
  return decide (x ∉ D ∧ ∀ b ∈ probes, b ∈ S)

private theorem fixedBloomCheck_bind {X α : Type} {k m : ℕ} [DecidableEq X]
    (S : Finset (Fin m)) (D : Finset X) (p : ProbOracleComp (fun _ : Fin k × X => Fin m) α)
    (cont : α → ProbOracleComp (fun _ : Fin k × X => Fin m) X) :
    fixedBloomCheck S D (p >>= cont) = p >>= fun v => fixedBloomCheck S D (cont v) := by
  simp [fixedBloomCheck, bind_assoc]

/-- Planting non-member coordinates leaves `bloomBits` unchanged. -/
public theorem bloomBits_plantNonMembers {Salt X : Type} {k m : ℕ}
    [DecidableEq Salt] [DecidableEq X] (a : Salt) (D : Finset X)
    (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m) :
    bloomBits (plantNonMembers a D H g) a D = bloomBits H a D := by
  ext b
  simp only [bloomBits, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, j, rfl⟩
    exact ⟨y, hy, j, by simp [plantNonMembers, hy]⟩
  · rintro ⟨y, hy, j, rfl⟩
    exact ⟨y, hy, j, by simp [plantNonMembers, hy]⟩

private theorem run_bloomCheck_plantNonMembers {Salt X : Type} {k m : ℕ}
    [DecidableEq Salt] [DecidableEq X] (a : Salt) (D : Finset X)
    (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m)
    (p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X) :
    (bloomCheck a D p).run (fun u => pure (plantNonMembers a D H g u)) =
      (fixedBloomCheck (bloomBits H a D) D (simAdv a D H p)).run (fun q => pure (g q)) := by
  rw [run_bloomCheck, fixedBloomCheck]
  simp only [run_bind, run_queryList, run_pure, pure_bind, run_simAdv a D H g]
  refine congrArg (_ >>= ·) (funext fun x => ?_)
  congr 1
  rw [decide_eq_decide]
  refine and_congr_right fun hx => ?_
  simp only [bloomAccepts, bloomBits_plantNonMembers, plantNonMembers, hx, not_false_eq_true,
    and_self, ↓reduceIte, List.map_map, Function.comp_def, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff]

/-- Whether every already-queried probe of `x` in `(J, z)` lands in the Bloom bit set `S`. -/
@[expose] public def bloomAlive {X : Type} {k m : ℕ} (S : Finset (Fin m))
    (J : Finset (Fin k × X)) (z : Fin k × X → Fin m) (x : X) : Prop :=
  ∀ i : Fin k, (i, x) ∈ J → z (i, x) ∈ S

/-- Decidability of `bloomAlive`. -/
public instance {X : Type} {k m : ℕ} [DecidableEq X] (S : Finset (Fin m))
    (J : Finset (Fin k × X)) (z : Fin k × X → Fin m) (x : X) :
    Decidable (bloomAlive S J z x) := by
  unfold bloomAlive
  infer_instance

/-- Number of hash probes of `x` not yet queried in `J`. -/
@[expose] public def bloomRem {X : Type} {k : ℕ} [DecidableEq X]
    (J : Finset (Fin k × X)) (x : X) : ℕ :=
  (Finset.univ.filter fun i : Fin k => (i, x) ∉ J).card

/-- Supermartingale potential scoring every touched alive element `x` by
`(|S| / m) ^ bloomRem J x`. -/
@[expose] public noncomputable def bloomScore {X : Type} {k m : ℕ} [DecidableEq X]
    (S : Finset (Fin m)) (J : Finset (Fin k × X)) (z : Fin k × X → Fin m) : ℝ :=
  ∑ x ∈ J.image Prod.snd,
    if bloomAlive S J z x then ((S.card : ℝ) / (m : ℝ)) ^ bloomRem J x else 0

private theorem bloomScore_nonneg {X : Type} {k m : ℕ} [DecidableEq X]
    (S : Finset (Fin m)) (J : Finset (Fin k × X)) (z : Fin k × X → Fin m) :
    0 ≤ bloomScore S J z :=
  Finset.sum_nonneg fun _ _ => by
    split_ifs
    · positivity
    · exact le_rfl

private theorem bloomScore_empty {X : Type} {k m : ℕ} [DecidableEq X]
    (S : Finset (Fin m)) (z : Fin k × X → Fin m) :
    bloomScore S ∅ z = 0 := by
  simp [bloomScore]

private theorem bloomAlive_insert_of_ne {X : Type} {k m : ℕ} [DecidableEq X]
    {S : Finset (Fin m)} {J : Finset (Fin k × X)} {z : Fin k × X → Fin m}
    {i : Fin k} {x y : X} (hyx : y ≠ x) (r : Fin m) :
    bloomAlive S (insert (i, x) J) (Function.update z (i, x) r) y ↔ bloomAlive S J z y := by
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · have hne : (j, y) ≠ (i, x) := fun e => hyx (Prod.mk.inj e).2
    simpa [Function.update_of_ne hne] using h j (Finset.mem_insert_of_mem hj)
  · rcases Finset.mem_insert.mp hj with heq | hj'
    · exact absurd (Prod.mk.inj heq).2 hyx
    · have hne : (j, y) ≠ (i, x) := fun e => hyx (Prod.mk.inj e).2
      simpa [Function.update_of_ne hne] using h j hj'

private theorem bloomRem_insert_of_ne {X : Type} {k : ℕ} [DecidableEq X]
    {J : Finset (Fin k × X)} {i : Fin k} {x y : X} (hyx : y ≠ x) :
    bloomRem (insert (i, x) J) y = bloomRem J y := by
  unfold bloomRem
  refine congrArg Finset.card (Finset.ext fun j => ?_)
  have hne : (j, y) ≠ (i, x) := fun e => hyx (Prod.mk.inj e).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hne, false_or]

private theorem bloomAlive_insert_self_iff {X : Type} {k m : ℕ} [DecidableEq X]
    {S : Finset (Fin m)} {J : Finset (Fin k × X)} {z : Fin k × X → Fin m}
    {i : Fin k} {x : X} (hqJ : (i, x) ∉ J) (r : Fin m) :
    bloomAlive S (insert (i, x) J) (Function.update z (i, x) r) x ↔
      r ∈ S ∧ bloomAlive S J z x := by
  constructor
  · intro h
    refine ⟨by simpa using h i (Finset.mem_insert_self _ _), fun j hj => ?_⟩
    have hne : (j, x) ≠ (i, x) := fun e => hqJ (e ▸ hj)
    simpa [Function.update_of_ne hne] using h j (Finset.mem_insert_of_mem hj)
  · rintro ⟨hr, hz⟩ j hj
    rcases Finset.mem_insert.mp hj with heq | hj'
    · simpa [heq] using hr
    · have hne : (j, x) ≠ (i, x) := fun e => hqJ (e ▸ hj')
      simpa [Function.update_of_ne hne] using hz j hj'

private theorem bloomRem_eq_succ_insert_self {X : Type} {k : ℕ} [DecidableEq X]
    {J : Finset (Fin k × X)} {i : Fin k} {x : X} (hqJ : (i, x) ∉ J) :
    bloomRem J x = bloomRem (insert (i, x) J) x + 1 := by
  have hset : (Finset.univ.filter fun j : Fin k => (j, x) ∉ J) =
      insert i (Finset.univ.filter fun j : Fin k => (j, x) ∉ insert (i, x) J) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq,
      and_true]
    by_cases hj : j = i
    · subst hj
      simp [hqJ]
    · simp [hj]
  have hni : i ∉ Finset.univ.filter fun j : Fin k => (j, x) ∉ insert (i, x) J := by
    simp
  rw [bloomRem, bloomRem, hset, Finset.card_insert_of_notMem hni]

private theorem bloomRem_eq_k_of_notMem {X : Type} {k : ℕ} [DecidableEq X]
    {J : Finset (Fin k × X)} {x : X} (hx : x ∉ J.image Prod.snd) :
    bloomRem J x = k := by
  have h : (Finset.univ.filter fun j : Fin k => (j, x) ∉ J) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun hj => hx (Finset.mem_image.mpr ⟨(j, x), hj, rfl⟩)
  rw [bloomRem, h, Finset.card_univ, Fintype.card_fin]

/-- One-query supermartingale drift bound for `bloomScore` when querying a fresh coordinate
`(i, x) not in J`. -/
public theorem sum_bloomScore_insert_le {X : Type} {k m : ℕ}
    [DecidableEq X] [Nonempty (Fin m)]
    (S : Finset (Fin m)) {J : Finset (Fin k × X)} (z : Fin k × X → Fin m)
    {i : Fin k} {x : X} (hqJ : (i, x) ∉ J) :
    ∑ r : Fin m, bloomScore S (insert (i, x) J) (Function.update z (i, x) r) ≤
      (m : ℝ) * (bloomScore S J z + ((S.card : ℝ) / (m : ℝ)) ^ k) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)
  set p : ℝ := (S.card : ℝ) / (m : ℝ)
  let term (J' : Finset (Fin k × X)) (z' : Fin k × X → Fin m) (y : X) : ℝ :=
    if bloomAlive S J' z' y then p ^ bloomRem J' y else 0
  have hx_sum (v : ℝ) : (∑ r : Fin m, if r ∈ S then v else 0) = (m : ℝ) * (p * v) := by
    rw [Fintype.sum_ite_mem_const S v 0, mul_zero, add_zero]
    dsimp only [p]
    field_simp [hm_pos.ne']
  have hsplit (r : Fin m) :
      bloomScore S (insert (i, x) J) (Function.update z (i, x) r) =
        term (insert (i, x) J) (Function.update z (i, x) r) x +
          ∑ y ∈ (J.image Prod.snd).erase x, term J z y := by
    unfold bloomScore
    rw [Finset.image_insert, show insert x (J.image Prod.snd) =
        insert x ((J.image Prod.snd).erase x) by simp,
      Finset.sum_insert (Finset.notMem_erase x _)]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      simp only [term, bloomAlive_insert_of_ne hyx r, bloomRem_insert_of_ne hyx, p]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hx : x ∈ J.image Prod.snd
  · have hx_term : (∑ r : Fin m, term (insert (i, x) J) (Function.update z (i, x) r) x) =
        (m : ℝ) * term J z x := by
      simp_rw [term, bloomAlive_insert_self_iff hqJ]
      by_cases ha : bloomAlive S J z x
      · simp only [ha, and_true, ↓reduceIte, hx_sum, bloomRem_eq_succ_insert_self hqJ, pow_succ']
      · simp [ha]
    rw [hx_term, ← mul_add, show bloomScore S J z = ∑ y ∈ J.image Prod.snd, term J z y from rfl,
      ← Finset.add_sum_erase (J.image Prod.snd) (term J z) hx]
    nlinarith [show 0 ≤ p ^ k by positivity]
  · have ha : bloomAlive S J z x := fun j hj =>
      absurd (Finset.mem_image.mpr ⟨(j, x), hj, rfl⟩) hx
    have hx_term : (∑ r : Fin m, term (insert (i, x) J) (Function.update z (i, x) r) x) =
        (m : ℝ) * p ^ k := by
      simp_rw [term, bloomAlive_insert_self_iff hqJ, ha, and_true, hx_sum]
      rw [← pow_succ', ← bloomRem_eq_succ_insert_self hqJ, bloomRem_eq_k_of_notMem hx]
    rw [hx_term, Finset.erase_eq_of_notMem hx,
      show bloomScore S J z = ∑ y ∈ J.image Prod.snd, term J z y from rfl]
    linarith

/-- Exact uniform probability bound for agreeing with `(J, z)` and landing all `k` probes of `x`
in `S`, when `x` is alive on `(J, z)`. -/
public theorem uniform_inter_all_mem_le {X : Type} {k m : ℕ}
    [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (S : Finset (Fin m)) (J : Finset (Fin k × X)) (z : Fin k × X → Fin m) (x : X)
    (ha : bloomAlive S J z x) :
    Pr[uniformOracle (Fin k × X) (Fin m),
        {g | (∀ u ∈ J, g u = z u) ∧ ∀ i : Fin k, g (i, x) ∈ S}] ≤
      ((S.card : ℝ) / (m : ℝ)) ^ bloomRem J x / (m : ℝ) ^ J.card := by
  have hm_ne : (m : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (by simpa using Fintype.card_ne_zero (α := Fin m) : m ≠ 0)
  let U : Finset (Fin k × X) := (Finset.univ.filter fun i : Fin k => (i, x) ∉ J).image (·, x)
  have hU_card : U.card = bloomRem J x :=
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  have hdisj : Disjoint J U := Finset.disjoint_left.mpr fun _ hu hm =>
    let ⟨_, hi, he⟩ := Finset.mem_image.mp hm
    (Finset.mem_filter.mp hi).2 (he ▸ hu)
  let f (u : Fin k × X) (r : Fin m) : ℝ≥0∞ :=
    if u ∈ J then (if r = z u then (m : ℝ≥0∞)⁻¹ else 0)
    else if u ∈ U then (if r ∈ S then (m : ℝ≥0∞)⁻¹ else 0) else (m : ℝ≥0∞)⁻¹
  have hprod : (∑ g : Fin k × X → Fin m,
      Set.indicator {g | (∀ u ∈ J, g u = z u) ∧ ∀ i : Fin k, g (i, x) ∈ S}
        (fun g => uniformOracle (Fin k × X) (Fin m) g) g) =
      ∏ u : Fin k × X, ∑ r : Fin m, f u r := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : (∀ u ∈ J, g u = z u) ∧ ∀ i : Fin k, g (i, x) ∈ S
    · rw [Set.indicator_of_mem hg, uniformOracle, PMF.uniformOfFintype_apply, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun u _ => by
        by_cases huJ : u ∈ J
        · simp [f, huJ, hg.1 u huJ]
        · by_cases huU : u ∈ U
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huU
            simp [f, huJ, huU, hg.2 i]
          · simp [f, huJ, huU]
    · rw [Set.indicator_of_notMem hg]
      by_cases hJ : ∀ u ∈ J, g u = z u
      · obtain ⟨i, hi⟩ := not_forall.mp fun hall => hg ⟨hJ, hall⟩
        have hix : (i, x) ∉ J := fun hm => hi (hJ (i, x) hm ▸ ha i hm)
        have hU : (i, x) ∈ U := Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hix⟩, rfl⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ (i, x)) (by simp [f, hix, hU, hi])).symm
      · obtain ⟨u, hu, hne⟩ := by simpa only [not_forall] using hJ
        exact (Finset.prod_eq_zero (Finset.mem_univ u) (by simp [f, hu, hne])).symm
  have heq : (uniformOracle (Fin k × X) (Fin m)).toOuterMeasure
      {g | (∀ u ∈ J, g u = z u) ∧ ∀ i : Fin k, g (i, x) ∈ S} =
      ((S.card : ℝ≥0∞) / (m : ℝ≥0∞)) ^ bloomRem J x / (m : ℝ≥0∞) ^ J.card := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, hprod]
    trans ∏ u : Fin k × X, if u ∈ J then (m : ℝ≥0∞)⁻¹
        else if u ∈ U then (S.card : ℝ≥0∞) / (m : ℝ≥0∞) else 1
    · exact Finset.prod_congr rfl fun u _ => by
        by_cases huJ : u ∈ J
        · simp [f, huJ]
        · by_cases huU : u ∈ U
          · simp [f, huJ, huU, div_eq_mul_inv]
          · simp [f, huJ, huU, ENNReal.mul_inv_cancel hm_ne (ENNReal.natCast_ne_top m)]
    · rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const, Finset.prod_const,
        show (Finset.univ.filter (· ∉ J)).filter (· ∈ U) = U from
          Finset.ext fun u => ⟨fun h => (Finset.mem_filter.mp h).2, fun hu =>
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u,
              Finset.disjoint_right.mp hdisj hu⟩, hu⟩⟩,
        hU_card, ← ENNReal.inv_pow, mul_comm, ← div_eq_mul_inv]
  exact le_of_eq <| (congrArg ENNReal.toReal heq).trans <| by simp [ENNReal.toReal_div]

private theorem cylinderAcc_fixedBloom_pure_le {X : Type} {k m : ℕ}
    [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (S : Finset (Fin m)) (D : Finset X) (J : Finset (Fin k × X)) (z : Fin k × X → Fin m)
    (x : X) (n : ℕ) :
    cylinderAcc (uniformOracle (Fin k × X) (Fin m)) J z (fixedBloomCheck S D (pure x)) ≤
      (bloomScore S J z + (n + 1 : ℝ) * ((S.card : ℝ) / (m : ℝ)) ^ k) / (m : ℝ) ^ J.card := by
  have hzero_rhs : 0 ≤
      (bloomScore S J z + (n + 1 : ℝ) * ((S.card : ℝ) / (m : ℝ)) ^ k) / (m : ℝ) ^ J.card :=
    div_nonneg (add_nonneg (bloomScore_nonneg S J z) (by positivity)) (by positivity)
  by_cases hxD : x ∈ D
  · refine (le_of_eq ?_).trans hzero_rhs
    exact Finset.sum_eq_zero fun g _ => by
      simp [fixedBloomCheck, run_queryList, hxD]
  · have hle_ev : cylinderAcc (uniformOracle (Fin k × X) (Fin m)) J z
        (fixedBloomCheck S D (pure x)) ≤
        Pr[uniformOracle (Fin k × X) (Fin m),
          {g | (∀ u ∈ J, g u = z u) ∧ ∀ i : Fin k, g (i, x) ∈ S}] := by
      rw [Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_le_sum fun g _ => ?_
      by_cases hg : ∀ u ∈ J, g u = z u
      · by_cases hS : ∀ i : Fin k, g (i, x) ∈ S
        · rw [ite_eq_left hg, ite_eq_left ⟨hg, hS⟩]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg
            (Probability.PMF.toReal_apply_le_one _ _)
        · rw [ite_eq_left hg, ite_eq_right fun h => hS h.2]
          simp [fixedBloomCheck, run_queryList, hxD, hS]
      · rw [ite_eq_right hg, ite_eq_right fun h => hg h.1]
    by_cases ha : bloomAlive S J z x
    · refine hle_ev.trans ((uniform_inter_all_mem_le S J z x ha).trans ?_)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      by_cases hxm : x ∈ J.image Prod.snd
      · have hsingle := Finset.single_le_sum
          (f := fun y => if bloomAlive S J z y then ((S.card : ℝ) / (m : ℝ)) ^ bloomRem J y else 0)
          (fun _ _ => by
            split_ifs
            · positivity
            · exact le_rfl) hxm
        simp only [ha, ↓reduceIte] at hsingle
        unfold bloomScore
        have : 0 ≤ (n + 1 : ℝ) * ((S.card : ℝ) / (m : ℝ)) ^ k := by positivity
        linarith
      · rw [bloomRem_eq_k_of_notMem hxm]
        nlinarith [bloomScore_nonneg S J z,
          show 0 ≤ ((S.card : ℝ) / (m : ℝ)) ^ k by positivity, Nat.cast_nonneg (α := ℝ) n]
    · have hzero : Pr[uniformOracle (Fin k × X) (Fin m),
          {g | (∀ u ∈ J, g u = z u) ∧ ∀ i : Fin k, g (i, x) ∈ S}] = 0 := by
        rw [Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun g _ => ite_eq_right ?_
        rintro ⟨hg, hS⟩
        exact ha fun i hi => by
          rw [← hg (i, x) hi]
          exact hS i
      exact (hle_ev.trans_eq hzero).trans hzero_rhs

/-- Cylinder-level false-positive bound for a `t`-query program against a fixed Bloom bit set
`S`, tracked by `bloomScore`. -/
public theorem cylinderAcc_fixedBloomCheck_le {X : Type} {k m : ℕ}
    [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (S : Finset (Fin m)) (D : Finset X)
    {p : ProbOracleComp (fun _ : Fin k × X => Fin m) X} {t : ℕ} (hp : p.IsQueryBounded t) :
    ∀ (J : Finset (Fin k × X)) (z : Fin k × X → Fin m),
      cylinderAcc (uniformOracle (Fin k × X) (Fin m)) J z (fixedBloomCheck S D p) ≤
        (bloomScore S J z + (t + 1 : ℝ) * ((S.card : ℝ) / (m : ℝ)) ^ k) /
          (m : ℝ) ^ J.card := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)
  induction hp with
  | pure x n =>
    intro J z
    exact cylinderAcc_fixedBloom_pure_le S D J z x n
  | liftBind q cont n _ ih =>
    intro J z
    rw [fixedBloomCheck_bind]
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      rw [cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J z)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      rcases q with ⟨i, x⟩
      simp only [Sum.elim_inr]
      by_cases hqJ : (i, x) ∈ J
      · rw [cylinderAcc_query_inr_mem _ z hqJ]
        refine (ih (z (i, x)) J z).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        push_cast
        have hp_nn : 0 ≤ ((S.card : ℝ) / (m : ℝ)) ^ k := by positivity
        linarith
      · rw [cylinderAcc_split_coord _ z hqJ]
        have hstep := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
          ih r (insert (i, x) J) (Function.update z (i, x) r)
        have hcard : (insert (i, x) J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
        simp_rw [hcard, ← Finset.sum_div] at hstep
        refine hstep.trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hsc := sum_bloomScore_insert_le S z hqJ
        rw [pow_succ']
        have hnum : (∑ r : Fin m, bloomScore S (insert (i, x) J) (Function.update z (i, x) r)) +
            (m : ℝ) * ((n + 1 : ℝ) * ((S.card : ℝ) / (m : ℝ)) ^ k) ≤
            (m : ℝ) * (bloomScore S J z + ((n + 1 : ℕ) + 1 : ℝ) *
              ((S.card : ℝ) / (m : ℝ)) ^ k) := by
          cast_linarith
        calc _ ≤ (m : ℝ) * (bloomScore S J z + ((n + 1 : ℕ) + 1 : ℝ) *
                ((S.card : ℝ) / (m : ℝ)) ^ k) / ((m : ℝ) * (m : ℝ) ^ J.card) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = _ := by
              field_simp [hm_pos.ne']

/-- Per-good-salt `BF-ROM` bound: when no fixed coordinate in `O.fixed` uses salt `a`, every
`T`-query program succeeds with probability at most `(T + 1) * (min 1 (D.card * k / m)) ^ k`. -/
public theorem bfrom_saltedBloom_good_salt_le {Salt X : Type} {k m P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (D : Finset X) (O : BitFixingOracle (Salt × Fin k × X) (Fin m) P) {a : Salt}
    (hfa : ∀ u ∈ O.fixed, match u with | (a', _, _) => a' ≠ a)
    (p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X) (hp : p.IsQueryBounded T) :
    Pr[evalAgainstOracle O.toPMF (bloomCheck a D p)] ≤
      (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k := by
  have hplant := congrArg (fun ν : PMF (Salt × Fin k × X → Fin m) =>
    Pr[evalAgainstOracle ν (bloomCheck a D p)]) (toPMF_bind_plantNonMembers O a D hfa).symm
  rw [hplant]
  simp only [evalAgainstOracle, pmf_norm, Function.comp_def, Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  have hinner : ∑ g : Fin k × X → Fin m, (uniformOracle (Fin k × X) (Fin m) g).toReal *
      Pr[(bloomCheck a D p).run fun u => pure (plantNonMembers a D H g u)] =
      cylinderAcc (uniformOracle (Fin k × X) (Fin m)) ∅ (fun _ => ⟨0, by
        exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)⟩)
        (fixedBloomCheck (bloomBits H a D) D (simAdv a D H p)) := by
    rw [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    exact Finset.sum_congr rfl fun g _ => by rw [run_bloomCheck_plantNonMembers]
  refine (le_of_eq hinner).trans ?_
  have hb := cylinderAcc_fixedBloomCheck_le (bloomBits H a D) D (isQueryBounded_simAdv a D H hp)
    ∅ (fun _ => ⟨0, by exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)⟩)
  rw [bloomScore_empty, zero_add, Finset.card_empty, pow_zero, div_one] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_left₀ (by positivity) (bloomBits_card_div_le_min H a D) k

/-- **BF-ROM Salted Bloom Filter False-Positive Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x Fin k x X -> Fin m`, every `T`-query adversary given a uniform salt `a` finds an accepted
non-member `x not in D` with probability at most
`P / |Salt| + (T + 1) * (min 1 (D.card * k / m)) ^ k`. -/
public theorem bfrom_saltedBloom_le {Salt X : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] {k m P T : ℕ} [Nonempty (Fin m)]
    (D : Finset X) (O : BitFixingOracle (Salt × Fin k × X) (Fin m) P)
    (B : Salt → ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X)
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedBloomExp k m D) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k := by
  have hS_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) := by exact_mod_cast Fintype.card_pos (α := Salt)
  set bound : ℝ := (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k
  have hbound_nn : 0 ≤ bound := by positivity
  have havg : (Game.succProbability (bfromGame O (saltedBloomExp k m D) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ *
        ∑ a : Salt, Pr[evalAgainstOracle O.toPMF (bloomCheck a D (B a))] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    have hrun (H : Salt × Fin k × X → Fin m) :
        Pr[(saltedBloomExp k m D B).run fun x => pure (H x)] =
          (Fintype.card Salt : ℝ)⁻¹ *
            ∑ a : Salt, Pr[(bloomCheck a D (B a)).run fun x => pure (H x)] := by
      unfold saltedBloomExp
      simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal]
      rw [← Finset.mul_sum]
    simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring
  let bad : Finset Salt := O.fixed.image Prod.fst
  rw [havg]
  calc (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, Pr[evalAgainstOracle O.toPMF (bloomCheck a D (B a))]
      ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, if a ∈ bad then (1 : ℝ) else bound := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
        by_cases ha : a ∈ bad
        · rw [ite_eq_left ha]
          exact Probability.PMF.toReal_apply_le_one _ _
        · rw [ite_eq_right ha]
          have hfa : ∀ u ∈ O.fixed, match u with | (a', _, _) => a' ≠ a := by
            rintro ⟨a', i, x⟩ hu heq
            exact ha (Finset.mem_image.mpr ⟨(a', i, x), hu, heq⟩)
          exact bfrom_saltedBloom_good_salt_le D O hfa (B a) (hB a)
    _ = (Fintype.card Salt : ℝ)⁻¹ *
          ((bad.card : ℝ) * 1 + ((Fintype.card Salt : ℝ) - (bad.card : ℝ)) * bound) := by
        rw [Fintype.sum_ite_mem_const bad (1 : ℝ) bound]
    _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ((P : ℝ) + (Fintype.card Salt : ℝ) * bound) := by
        have hbad : (bad.card : ℝ) ≤ (P : ℝ) := by
          exact_mod_cast Finset.card_image_le.trans O.card_le
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) bad.card]
    _ = (P : ℝ) / (Fintype.card Salt : ℝ) + bound := by
        field_simp [hS_pos.ne']

end Cslib.Crypto.AIROM.SaltedBloom
