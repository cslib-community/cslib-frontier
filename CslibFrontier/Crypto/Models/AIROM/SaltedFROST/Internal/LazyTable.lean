/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.Slice
public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.Table
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Lazy Salt-`a` Random Oracle for the Salted FROST Simulator

Defines the stateful lazy handler `lazyRealHandler` that samples salt-`a` answers on first use and
answers other salts from a base oracle `H0`, proves that it has the same law as a uniformly
planted salt-`a` slice, bounds the table growth of query-bounded runs, and computes the joint law
of a batch of fresh binding-factor queries.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.lazyRealHandler`: lazy salt-`a` handler.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.runWith_lazyReal_eq_uniform`: lazy-vs-eager random
  oracle equivalence.
* `Cslib.Crypto.AIROM.SaltedFROST.Internal.tableCard_le_of_mem_support_runWith_lazyReal`: table
  growth of query-bounded runs.
* `Cslib.Crypto.AIROM.SaltedFROST.Internal.runWith_lazyQueryRho_fresh`: fresh batch
  binding-factor query distribution.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST.Internal

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Uniform Coordinate Splitting and Lazy Oracle Handler -/

private theorem uniformOracle_split_coord {D F : Type}
    [Fintype D] [DecidableEq D] [Fintype F] [Nonempty F] (x : D) :
    (PMF.uniformOfFintype F).bind (fun v =>
      (PMF.uniformOfFintype (D → F)).map fun h => (v, Function.update h x v)) =
      (PMF.uniformOfFintype (D → F)).map fun h => (h x, h) := by
  have h := Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => x)
    (fun _ _ => rfl) fun f : D → F => PMF.pure (f x, f)
  simp only [PMF.map, Function.comp_def]
  rw [PMF.bind_comm]
  simpa only [Function.update_self] using h

/-- Stateful lazy uniform random-oracle handler on salt `a` (delegating `a' != a` to `H0`). -/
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

/-- One fresh binding-factor query extends the restricted binding factors and the table. -/
private theorem lazyQueryRho_step_eq {Party G M F : Type} [Zero F] [Fintype Party]
    [DecidableEq Party] [DecidableEq G] [DecidableEq M] (tbl : FrostTable Party G M F) (m : M)
    (B : CommitList Party G) (quorum : Finset Party) (i : Party) (ps : List Party) (hips : i ∉ ps)
    (hi : i ∈ quorum) (hnone : tbl (.rho i m B) = none) (rho : Party → F) (v : F) :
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
        · simp [hips, hi, hm]
      · simp [hji]
    | sig _ _ _ => rfl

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
    simp only [queryRhoList, ProbOracleComp.runWith_pure, List.not_mem_nil, false_and, ↓reduceIte]
    refine (PMF.map_const _ _).symm.trans
      (congrArg (PMF.map · _) (funext fun _ => Prod.ext rfl (funext fun x => ?_)))
    cases x with
    | rho => rfl
    | sig => rfl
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
      refine (congrArg (PMF.bind (PMF.uniformOfFintype (Party → F))) (funext fun rho =>
        congrArg (PMF.bind (PMF.uniformOfFintype F)) (funext fun v =>
          congrArg PMF.pure
            (lazyQueryRho_step_eq tbl m B quorum i ps hps.1 hi hnone rho v)))).trans ?_
      exact Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => i)
        (fun _ _ => rfl) fun rho => PMF.pure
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

end Cslib.Crypto.AIROM.SaltedFROST.Internal
