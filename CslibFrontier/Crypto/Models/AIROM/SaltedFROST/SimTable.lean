/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.ZeroQuery
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith

/-!
# Lazy Random-Oracle Table Infrastructure for Salted FROST

Provides the partial salt-`a` random-oracle table (`FrostTable`), session collision check
(`sessionBad`), session programmer (`writeSession`), table-cardinality growth bounds, uniform
coordinate splitting (`bind_uniform_update`), and the lazy-vs-eager random-oracle equivalence
(`runWith_lazyReal_eq_uniform`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFROST.FrostTable`, `mergeFrostTable`, `tableCard`, `sessionBad`,
  `writeSession`, `lazyRealHandler`.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.tableCard_writeSession_le`,
  `tableCard_update_le`, `tableCard_le_of_mem_support_runWith_lazyReal`: table size growth bounds.
* `Cslib.Crypto.AIROM.SaltedFROST.bind_uniform_update`: uniform coordinate resampling lemma.
* `Cslib.Crypto.AIROM.SaltedFROST.runWith_lazyReal_eq_uniform`: lazy-vs-eager RO equivalence.
* `Cslib.Crypto.AIROM.SaltedFROST.runWith_lazyQueryRho_fresh`: fresh batch binding-factor query
  distribution.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Lazy Table Operations -/

/-- Partial table recording cached or programmed salt-`a` random-oracle entries. -/
public abbrev FrostTable (Party G M F : Type) : Type :=
  FrostROInput Party G M → Option F

/-- Extend a partial table `tbl` with a total fallback oracle `h`. -/
@[expose] public def mergeFrostTable {Party G M F : Type} (tbl : FrostTable Party G M F)
    (h : FrostROInput Party G M → F) : FrostROInput Party G M → F :=
  fun x => (tbl x).getD (h x)

/-- Count the number of defined entries in a partial table. -/
@[expose] public noncomputable def tableCard {Party G M F : Type}
    [Fintype Party] [DecidableEq Party] [Fintype G] [Fintype M]
    (tbl : FrostTable Party G M F) : ℕ :=
  open scoped Classical in (Finset.univ.filter fun x => (tbl x).isSome).card

/-- Check whether any binding-factor or challenge input for a session is already in `tbl`. -/
@[expose] public def sessionBad {Party G M F : Type} [DecidableEq Party]
    (tbl : FrostTable Party G M F) (quorum : Finset Party) (pk : G) (m : M)
    (B : CommitList Party G) (R : G) : Bool :=
  (decide (∃ i ∈ quorum, (tbl (.rho i m B)).isSome)) || (tbl (.sig pk R m)).isSome

/-- Program all binding factors `rho` (for `i ∈ quorum`) and signature challenge `c` into `tbl`. -/
@[expose] public def writeSession {Party G M F : Type}
    [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M]
    (tbl : FrostTable Party G M F) (quorum : Finset Party) (pk : G) (m : M)
    (B : CommitList Party G) (R : G) (rho : Party → F) (c : F) : FrostTable Party G M F :=
  fun x => match x with
    | .rho i m' B' => if i ∈ quorum ∧ m' = m ∧ B' = B then some (rho i) else tbl x
    | .sig pk' R' m' => if pk' = pk ∧ R' = R ∧ m' = m then some c else tbl x

/-- Writing a signing session increases `tableCard` by at most `|Party| + 1`. -/
public theorem tableCard_writeSession_le {Party G M F : Type}
    [Fintype Party] [DecidableEq Party] [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    (tbl : FrostTable Party G M F) (quorum : Finset Party) (pk : G) (m : M)
    (B : CommitList Party G) (R : G) (rho : Party → F) (c : F) :
    tableCard (writeSession tbl quorum pk m B R rho c) ≤
      tableCard tbl + Fintype.card Party + 1 := by
  classical
  unfold tableCard
  let s0 := Finset.univ.filter fun x => (tbl x).isSome
  let sRho := Finset.univ.image fun i : Party => FrostROInput.rho i m B
  let sSig : Finset (FrostROInput Party G M) := {.sig pk R m}
  have hsub : (Finset.univ.filter fun x => (writeSession tbl quorum pk m B R rho c x).isSome) ⊆
      s0 ∪ sRho ∪ sSig := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases x with
    | rho i m' B' =>
      by_cases h : i ∈ quorum ∧ m' = m ∧ B' = B
      · rcases h with ⟨_, rfl, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      · simp only [writeSession, h, ↓reduceIte] at hx
        exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, hx⟩))
    | sig pk' R' m' =>
      by_cases h : pk' = pk ∧ R' = R ∧ m' = m
      · rcases h with ⟨rfl, rfl, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · simp only [writeSession, h, ↓reduceIte] at hx
        exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, hx⟩))
  have hc1 := (Finset.card_union_le (s0 ∪ sRho) sSig).trans
    (Nat.add_le_add_right (Finset.card_union_le s0 sRho) _)
  have hc2 : sRho.card ≤ Fintype.card Party := Finset.card_image_le
  have hc3 : sSig.card = 1 := Finset.card_singleton _
  have hc0 : s0.card = (Finset.univ.filter fun x => (tbl x).isSome).card := rfl
  exact (Finset.card_le_card hsub).trans (by omega)

/-- Updating one table entry increases `tableCard` by at most `1`. -/
public theorem tableCard_update_le {Party G M F : Type}
    [Fintype Party] [DecidableEq Party] [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    (tbl : FrostTable Party G M F) (x : FrostROInput Party G M) (v : F) :
    tableCard (Function.update tbl x (some v)) ≤ tableCard tbl + 1 := by
  classical
  unfold tableCard
  have hsub : (Finset.univ.filter fun y => (Function.update tbl x (some v) y).isSome) ⊆
      insert x (Finset.univ.filter fun y => (tbl y).isSome) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    by_cases heq : y = x
    · exact heq ▸ Finset.mem_insert_self _ _
    · rw [Function.update_of_ne heq] at hy
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨by simp, hy⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-! ### Uniform Coordinate Splitting and Lazy Oracle Handler -/

private theorem card_update_eq {D F : Type} [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] (x : D) (v : F) (f : D → F) (hfx : f x = v) :
    (Finset.univ.filter fun h : D → F => Function.update h x v = f).card = Fintype.card F :=
  Finset.card_bij (fun h _ => h x) (fun _ _ => Finset.mem_univ _)
    (fun h1 hh1 h2 hh2 heq => funext fun y => by
      by_cases hy : y = x
      · exact hy ▸ heq
      · have h1' := congrFun (Finset.mem_filter.mp hh1).2 y
        have h2' := congrFun (Finset.mem_filter.mp hh2).2 y
        simpa [Function.update_of_ne hy] using h1'.trans h2'.symm)
    fun w _ => ⟨Function.update f x w, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext y
      by_cases hy : y = x
      · simp [hy, hfx]
      · simp [Function.update_of_ne hy], by simp⟩

private theorem uniformOracle_split_coord {D F : Type}
    [Fintype D] [DecidableEq D] [Fintype F] [Nonempty F] (x : D) :
    (PMF.uniformOfFintype F).bind (fun v =>
      (PMF.uniformOfFintype (D → F)).map fun h => (v, Function.update h x v)) =
      (PMF.uniformOfFintype (D → F)).map fun h => (h x, h) := by
  classical
  ext ⟨v, f⟩
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  by_cases hfx : f x = v
  · rw [Finset.sum_eq_single v]
    · have hl : ∑ h : D → F, (if (v, f) = (v, Function.update h x v) then
            (Fintype.card (D → F) : ENNReal)⁻¹ else 0) =
          (Fintype.card F : ENNReal) * (Fintype.card (D → F) : ENNReal)⁻¹ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          ← card_update_eq x v f hfx]
        have hfilt : (Finset.univ.filter fun h : D → F => (v, f) = (v, Function.update h x v)) =
            Finset.univ.filter fun h : D → F => Function.update h x v = f := by
          ext h
          simp [eq_comm]
        rw [hfilt]
      rw [hl, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero (α := F))
        (ENNReal.natCast_ne_top _), one_mul, Finset.sum_eq_single f]
      · simp [hfx]
      · intro h _ hne
        simp [Ne.symm hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro w _ hne
      have hz : ∑ h : D → F, (if (v, f) = (w, Function.update h x w) then
          (Fintype.card (D → F) : ENNReal)⁻¹ else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      rw [hz, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hl : ∑ w : F, (Fintype.card F : ENNReal)⁻¹ *
        ∑ h : D → F, (if (v, f) = (w, Function.update h x w) then
          (Fintype.card (D → F) : ENNReal)⁻¹ else 0) = 0 :=
      Finset.sum_eq_zero fun w _ => mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun h _ => by
        by_cases hvw : v = w
        · subst hvw
          simp [show f ≠ Function.update h x v from fun heq => hfx (by simp [heq])]
        · simp [hvw]
    have hr : ∑ h : D → F, (if (v, f) = (h x, h) then
        (Fintype.card (D → F) : ENNReal)⁻¹ else 0) = 0 :=
      Finset.sum_eq_zero fun h _ => by
        by_cases hf : f = h
        · subst hf
          simp [Ne.symm hfx]
        · simp [hf]
    rw [hl, hr]

/-- Resampling one coordinate `x` of a uniform function `h : D → F` with an independent uniform
value `v : F` leaves `(h x, h)` uniformly distributed. -/
public theorem bind_uniform_update {D F γ : Type}
    [Fintype D] [DecidableEq D] [Fintype F] [Nonempty F]
    (x : D) (k : F → (D → F) → PMF γ) :
    (PMF.uniformOfFintype (D → F)).bind (fun h =>
      (PMF.uniformOfFintype F).bind fun v => k v (Function.update h x v)) =
      (PMF.uniformOfFintype (D → F)).bind fun h => k (h x) h := by
  have h := congrArg (PMF.bind · (fun p => k p.1 p.2))
    (uniformOracle_split_coord (D := D) (F := F) x)
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at h
  exact (PMF.bind_comm _ _ _).trans h

/-- Stateful lazy uniform random-oracle handler on salt `a` (delegating `a' ≠ a` to `H0`). -/
@[expose] public noncomputable def lazyRealHandler {Party G Salt M F : Type}
    [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M] [DecidableEq Salt]
    [Fintype F] [Nonempty F]
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F) :
    (Salt × FrostROInput Party G M) → StateT (FrostTable Party G M F) PMF F :=
  fun (a', x) tbl =>
    if a' = a then
      match tbl x with
      | some v => PMF.pure (v, tbl)
      | none => (PMF.uniformOfFintype F).map fun v => (v, Function.update tbl x (some v))
    else PMF.pure (H0 (a', x), tbl)

private theorem lazyReal_step_sim {Party G Salt M F : Type}
    [Fintype Party] [DecidableEq Party] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [DecidableEq Salt]
    [Fintype F] [Nonempty F]
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (q : Salt × FrostROInput Party G M) (t : FrostTable Party G M F) :
    (lazyRealHandler a H0 q t).bind
        (fun p => ((PMF.uniformOfFintype (FrostROInput Party G M → F)).map
          (mergeFrostTable p.2)).map (p.1, ·)) =
      ((PMF.uniformOfFintype (FrostROInput Party G M → F)).map (mergeFrostTable t)).bind
        fun h => (PMF.pure (plantFrostSlice a H0 h q, h) :
          PMF (F × (FrostROInput Party G M → F))) := by
  classical
  rcases q with ⟨a', x⟩
  by_cases ha : a' = a
  · subst ha
    cases htx : t x with
    | some v =>
      simp only [lazyRealHandler, ↓reduceIte, htx, PMF.pure_bind, PMF.bind_map,
        PMF.map_comp, Function.comp_def, plantFrostSlice_self, mergeFrostTable,
        Option.getD_some]
      rfl
    | none =>
      simp only [lazyRealHandler, ↓reduceIte, htx, PMF.bind_map,
        Function.comp_def, plantFrostSlice_self]
      have hupd (v : F) (h : FrostROInput Party G M → F) :
          mergeFrostTable (Function.update t x (some v)) h =
            Function.update (mergeFrostTable t h) x v :=
        funext fun y => by
          by_cases hy : y = x
          · simp [hy, mergeFrostTable]
          · simp [mergeFrostTable, Function.update_of_ne hy]
      have hcongr (v : F) (h : FrostROInput Party G M → F) :
          mergeFrostTable t (Function.update h x v) = Function.update (mergeFrostTable t h) x v :=
        funext fun y => by
          by_cases hy : y = x
          · simp [hy, mergeFrostTable, htx]
          · simp [mergeFrostTable, Function.update_of_ne hy]
      have hsp := congrArg (PMF.map fun p : F × (FrostROInput Party G M → F) =>
        (p.1, mergeFrostTable t p.2))
        (uniformOracle_split_coord (D := FrostROInput Party G M) (F := F) x)
      have hmx (f : FrostROInput Party G M → F) : mergeFrostTable t f x = f x := by
        simp [mergeFrostTable, htx]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hcongr] at hsp
      simpa only [PMF.map_comp, Function.comp_def, hupd, hmx, PMF.map,
        PMF.bind_bind, PMF.pure_bind] using hsp
  · simp only [lazyRealHandler, ha, ↓reduceIte, PMF.pure_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def, plantFrostSlice_ne ha]
    rfl

/-- Running any `ProbOracleComp` against `lazyRealHandler` starting from `tbl` matches running it
against `plantFrostSlice a H0 (mergeFrostTable tbl h)` for uniform `h`. -/
public theorem runWith_lazyReal_eq_uniform {Party G Salt M F α : Type}
    [Fintype Party] [DecidableEq Party] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [DecidableEq Salt]
    [Fintype F] [Nonempty F]
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (prog : ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α)
    (tbl : FrostTable Party G M F) :
    (ProbOracleComp.runWith (lazyRealHandler a H0) prog tbl).map Prod.fst =
      (PMF.uniformOfFintype (FrostROInput Party G M → F)).bind fun h =>
        ProbComp.eval
          (prog.run fun q => pure (plantFrostSlice a H0 (mergeFrostTable tbl h) q)) := by
  let eager : (Salt × FrostROInput Party G M) → StateT (FrostROInput Party G M → F) PMF F :=
    fun q h => PMF.pure (plantFrostSlice a H0 h q, h)
  let rel : FrostTable Party G M F → PMF (FrostROInput Party G M → F) :=
    fun t => (PMF.uniformOfFintype (FrostROInput Party G M → F)).map (mergeFrostTable t)
  have hsim := ProbOracleComp.runWith_simulation (lazyRealHandler a H0) eager rel
    (lazyReal_step_sim a H0) prog tbl
  have hproj := congrArg (PMF.map Prod.fst) hsim
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, rel, PMF.bind_map] at hproj
  have heager (h : FrostROInput Party G M → F) :
      (ProbOracleComp.runWith eager prog h).map Prod.fst =
        ProbComp.eval (prog.run fun q => pure (plantFrostSlice a H0 h q)) := by
    have hr := ProbOracleComp.runWith_readOnly
      (fun q h' => PMF.pure (plantFrostSlice a H0 h' q)) prog h
    have hfst := congrArg (PMF.map Prod.fst) hr
    simpa [eager, PMF.map_comp, Function.comp_def, OracleComp.evalWith_eq_interpret,
      ProbOracleComp.eval_interpret, ProbOracleComp.run, show (fun x => x) = id from rfl,
      PMF.map_id] using hfst
  have hconst (x : α × FrostTable Party G M F) :
      PMF.map (fun _ : FrostROInput Party G M → F => x.1)
        (PMF.uniformOfFintype (FrostROInput Party G M → F)) = PMF.pure x.1 :=
    PMF.map_const _ x.1
  simp_rw [hconst, heager] at hproj
  exact hproj

/-- Any `T`-query-bounded program run through `lazyRealHandler` increases `tableCard` by at most
`T`. -/
public theorem tableCard_le_of_mem_support_runWith_lazyReal {Party G Salt M F α : Type}
    [Fintype Party] [DecidableEq Party] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [DecidableEq Salt]
    [Fintype F] [Nonempty F]
    {T : ℕ} (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    {prog : ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α}
    (hprog : prog.IsQueryBounded T) :
    ∀ {tbl tbl' : FrostTable Party G M F} {v : α},
      (v, tbl') ∈ (ProbOracleComp.runWith (lazyRealHandler a H0) prog tbl).support →
      tableCard tbl' ≤ tableCard tbl + T := by
  induction hprog with
  | pure v n =>
    intro tbl tbl' v' hm
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rw [hm.2]
    omega
  | liftBind q cont _ _ hih =>
    intro tbl tbl' v' hm
    cases q with
    | inl k =>
      change (v', tbl') ∈ (ProbOracleComp.runWith (lazyRealHandler a H0)
        (OracleComp.query (Sum.inl k) >>= cont) tbl).support at hm
      rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨c, t1⟩, ht1, hrest⟩ := hm
      have ht1' : t1 = tbl := by
        simp only [ProbOracleComp.runWith, OracleComp.runWith_query, OracleComp.sumHandler,
          PMF.mem_support_map_iff] at ht1
        obtain ⟨_, _, heq⟩ := ht1
        exact (Prod.mk.inj heq).2.symm
      exact hih c (ht1' ▸ hrest)
    | inr p =>
      rcases p with ⟨a', x⟩
      change (v', tbl') ∈ (ProbOracleComp.runWith (lazyRealHandler a H0)
        (ProbOracleComp.query (a', x) >>= cont) tbl).support at hm
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨r, t1⟩, hr, hrest⟩ := hm
      have hstep : tableCard t1 ≤ tableCard tbl + 1 := by
        by_cases ha : a' = a
        · simp only [lazyRealHandler, ha, ↓reduceIte] at hr
          cases htx : tbl x with
          | some w =>
            simp only [htx, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
            rw [hr.2]
            omega
          | none =>
            simp only [htx, PMF.mem_support_map_iff, Prod.mk.injEq] at hr
            obtain ⟨w, _, _, rfl⟩ := hr
            exact tableCard_update_le tbl x w
        · simp only [lazyRealHandler, ha, ↓reduceIte, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hr
          rw [hr.2]
          omega
      have htail := hih r hrest
      dsimp only [Sum.elim_inr] at htail ⊢
      omega

/-- Exact joint distribution of fresh `queryRhoList` calls under `lazyRealHandler`. -/
public theorem runWith_lazyQueryRho_fresh {Party G Salt M F : Type}
    [Zero F] [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M]
    [DecidableEq Salt] [Fintype F] [Nonempty F]
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (m : M) (B : CommitList Party G)
    (quorum : Finset Party) (ps : List Party) (hps : ps.Nodup)
    (tbl : FrostTable Party G M F)
    (hfresh : ∀ i ∈ ps, i ∈ quorum → tbl (.rho i m B) = none) :
    ProbOracleComp.runWith (lazyRealHandler a H0) (queryRhoList a m B quorum ps) tbl =
      (PMF.uniformOfFintype (Party → F)).map fun rho =>
        (fun i => if i ∈ ps ∧ i ∈ quorum then rho i else 0,
         fun x => match x with
           | .rho i m' B' =>
             if i ∈ ps ∧ i ∈ quorum ∧ m' = m ∧ B' = B then some (rho i) else tbl x
           | .sig _ _ _ => tbl x) := by
  classical
  induction ps with
  | nil =>
    have htbl : (fun x => match x with
        | FrostROInput.rho _ _ _ => tbl x
        | FrostROInput.sig _ _ _ => tbl x) = tbl :=
      funext fun x => by cases x <;> rfl
    have hnil : (fun _ : Party → F => (fun _ : Party => (0 : F), fun x => match x with
        | FrostROInput.rho _ _ _ => tbl x
        | FrostROInput.sig _ _ _ => tbl x)) = Function.const (Party → F) (fun _ => 0, tbl) :=
      funext fun _ => Prod.ext rfl htbl
    simp only [queryRhoList, ProbOracleComp.runWith_pure, List.not_mem_nil, false_and, ↓reduceIte]
    rw [hnil, PMF.map_const]
  | cons i ps ih =>
    rw [List.nodup_cons] at hps
    have ih' := ih hps.2 (fun j hj hq => hfresh j (List.mem_cons_of_mem i hj) hq)
    simp only [queryRhoList, ProbOracleComp.runWith_bind, ih', PMF.bind_map, Function.comp_def]
    by_cases hi : i ∈ quorum
    · simp only [hi, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        lazyRealHandler]
      have hnone : tbl (.rho i m B) = none := hfresh i List.mem_cons_self hi
      simp only [hnone, hps.1, false_and, ↓reduceIte, PMF.bind_map,
        ProbOracleComp.runWith_pure]
      have heq_fn (rho : Party → F) (v : F) :
          (Function.update (fun j => if j ∈ ps ∧ j ∈ quorum then rho j else 0) i v,
           Function.update (fun x : FrostROInput Party G M => match x with
             | .rho j m' B' =>
               if j ∈ ps ∧ j ∈ quorum ∧ m' = m ∧ B' = B then some (rho j) else tbl x
             | .sig _ _ _ => tbl x) (.rho i m B) (some v)) =
          (fun j => if j ∈ i :: ps ∧ j ∈ quorum then Function.update rho i v j else 0,
           fun x : FrostROInput Party G M => match x with
             | .rho j m' B' =>
               if j ∈ i :: ps ∧ j ∈ quorum ∧ m' = m ∧ B' = B then
                 some (Function.update rho i v j)
               else tbl x
             | .sig _ _ _ => tbl x) := by
        refine Prod.ext (funext fun j => ?_) (funext fun x => ?_)
        · by_cases hji : j = i
          · simp [hji, hi]
          · simp [hji]
        · cases x with
          | rho j m' B' =>
            by_cases hji : j = i
            · subst hji
              by_cases hm : m' = m ∧ B' = B
              · simp [hi, hm]
              · simp [hps.1, hi, hm]
            · simp [hji]
          | sig _ _ _ => rfl
      refine (congrArg (PMF.bind (PMF.uniformOfFintype (Party → F))) (funext fun rho =>
        congrArg (PMF.bind (PMF.uniformOfFintype F)) (funext fun v =>
          congrArg PMF.pure (heq_fn rho v)))).trans ?_
      exact bind_uniform_update i fun _ rho =>
        PMF.pure
          (fun j => if j ∈ i :: ps ∧ j ∈ quorum then rho j else 0,
           fun x : FrostROInput Party G M => match x with
             | .rho j m' B' =>
               if j ∈ i :: ps ∧ j ∈ quorum ∧ m' = m ∧ B' = B then some (rho j) else tbl x
             | .sig _ _ _ => tbl x)
    · simp only [hi, ↓reduceIte, ProbOracleComp.runWith_pure]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (Party → F))) (funext fun rho => ?_)
      refine congrArg PMF.pure (Prod.ext (funext fun j => ?_) (funext fun x => ?_))
      · by_cases hji : j = i
        · simp [hji, hi]
        · simp [hji]
      · cases x with
        | rho j m' B' =>
          by_cases hji : j = i
          · simp [hji, hi]
          · simp [hji]
        | sig _ _ _ => rfl

end Cslib.Crypto.AIROM.SaltedFROST
