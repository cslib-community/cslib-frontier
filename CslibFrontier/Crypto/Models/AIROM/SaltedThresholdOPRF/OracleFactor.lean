/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHGame

/-!
# Internal Bit-Fixing Oracle Factorization and RO-Simulator Bridges for Threshold OPRF

Internal proof-scaffolding module (not re-exported by `SaltedThresholdOPRF.lean`):
1. Factors any `BitFixingOracle` on the domain-separated threshold OPRF oracle
   `Salt x OPRFORequest X G -> OPRFOReply G Out` into an auxiliary draw `H_aux <- O.toPMF` and a
   restricted `hashIn`-only `BitFixingOracle` draw `H_in <- (restrictHashIn O).toPMF` via
   `combineOracle`.
2. Defines `simOprfRo`, which forwards `.hashIn` queries to `Salt x X -> G`, answers `.output`
   fields and `.hashOut` queries from `H_aux`, and records salt-`a` `.hashOut` queries in `outLog`.
3. Proves query-count preservation, `outLog` length bounds, exact equivalence with `runState`
   logging under `combineOracle H_in H_aux`, and exact equivalence with
   `saltedThreshOPRFPlantOracle` under `combineOracle H_in0 H_aux`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped ENNReal

/-! ### Bit-Fixing Oracle Factorization -/

section OracleFactor

variable {Salt X G Out : Type}

/-- Restrict a bit-fixing oracle on the domain-separated threshold OPRF oracle to its `.hashIn`
group-element coordinates `Salt x X -> G`. -/
@[expose] public def restrictHashIn [Fintype Salt] [Fintype X]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G] {P : ℕ}
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P) :
    BitFixingOracle (Salt × X) G P where
  fixed := Finset.univ.filter fun p : Salt × X => (p.1, OPRFORequest.hashIn p.2) ∈ O.fixed
  card_le := by
    let f : Salt × X → SaltedThreshOPRFDomain Salt X G := fun p => (p.1, .hashIn p.2)
    have hinj : Function.Injective f := by
      rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
      simp only [f, Prod.mk.injEq, OPRFORequest.hashIn.injEq] at h
      exact Prod.ext h.1 h.2
    have hsub : (Finset.univ.filter fun p : Salt × X => f p ∈ O.fixed).image f ⊆ O.fixed := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_filter.mp hp).2
    calc (Finset.univ.filter fun p : Salt × X => f p ∈ O.fixed).card
        = ((Finset.univ.filter fun p : Salt × X => f p ∈ O.fixed).image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ O.fixed.card := Finset.card_le_card hsub
      _ ≤ P := O.card_le
  vals p := (O.vals (p.1, OPRFORequest.hashIn p.2)).groupElem

/-- Combine a `hashIn` oracle `H_in : Salt x X -> G` with an auxiliary full OPRF oracle `H_aux`,
taking `.hashIn` group elements from `H_in` and everything else from `H_aux`. -/
@[expose] public def combineOracle (H_in : Salt × X → G)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) :
    SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out
  | (a, .hashIn x) => ⟨H_in (a, x), (H_aux (a, .hashIn x)).output⟩
  | (a, .hashOut x N) => H_aux (a, .hashOut x N)

private def domainEquivSum (Salt X G : Type) :
    SaltedThreshOPRFDomain Salt X G ≃ (Salt × X) ⊕ (Salt × X × G) where
  toFun
    | (a, .hashIn x) => .inl (a, x)
    | (a, .hashOut x N) => .inr (a, x, N)
  invFun
    | .inl (a, x) => (a, .hashIn x)
    | .inr (a, x, N) => (a, .hashOut x N)
  left_inv := by
    rintro ⟨a, x | ⟨x, N⟩⟩ <;> rfl
  right_inv := by
    rintro (⟨a, x⟩ | ⟨a, x, N⟩) <;> rfl

private theorem coord_hashIn_marginal [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X]
    [Fintype G] [Nonempty G] [DecidableEq G] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {P : ℕ} (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (a : Salt) (x : X) (r : OPRFOReply G Out) :
    let cIn : PMF G :=
      if (a, x) ∈ (restrictHashIn O).fixed then PMF.pure ((restrictHashIn O).vals (a, x))
      else PMF.uniformOfFintype G
    let cO : PMF (OPRFOReply G Out) :=
      if (a, OPRFORequest.hashIn x) ∈ O.fixed then PMF.pure (O.vals (a, .hashIn x))
      else PMF.uniformOfFintype (OPRFOReply G Out)
    cIn r.groupElem * (∑ u : OPRFOReply G Out, cO u * if u.output = r.output then 1 else 0) =
      cO r := by
  intro cIn cO
  have hmem : (a, x) ∈ (restrictHashIn O).fixed ↔ (a, OPRFORequest.hashIn x) ∈ O.fixed := by
    simp [restrictHashIn]
  by_cases hd : (a, OPRFORequest.hashIn x) ∈ O.fixed
  · dsimp only [cIn, cO]
    rw [ite_eq_left (hmem.mpr hd), ite_eq_left hd,
      Finset.sum_eq_single (O.vals (a, .hashIn x))
        (fun _ _ hne => by simp [PMF.pure_apply, hne])
        (fun h => absurd (Finset.mem_univ _) h)]
    simp only [restrictHashIn, PMF.pure_apply, ite_true, one_mul]
    rcases r with ⟨g1, o1⟩
    rcases O.vals (a, .hashIn x) with ⟨g2, o2⟩
    by_cases hg : g1 = g2 <;> by_cases ho : o1 = o2 <;> simp [hg, ho, Ne.symm]
  · have hcnt : ∑ u : OPRFOReply G Out, (if u.output = r.output then (1 : ℝ≥0∞) else 0) =
        (Fintype.card G : ℝ≥0∞) := by
      rw [Fintype.sum_equiv (OPRFOReply.equivProd G Out)
        (fun u : OPRFOReply G Out => if u.output = r.output then (1 : ℝ≥0∞) else 0)
        (fun p : G × Out => if p.2 = r.output then (1 : ℝ≥0∞) else 0) (fun _ => rfl),
        Fintype.sum_prod_type]
      simp [Finset.sum_ite_eq']
    simp only [cIn, cO, hd, mt hmem.mp hd, ↓reduceIte, PMF.uniformOfFintype_apply, ← Finset.mul_sum,
      hcnt]
    rw [mul_left_comm, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]

/-- Exact bit-fixing oracle factorization: drawing `H_aux <- O.toPMF` and an independent
`H_in <- (restrictHashIn O).toPMF` and combining via `combineOracle` reproduces `O.toPMF`. -/
public theorem toPMF_bind_restrictHashIn_combine [Fintype Salt] [DecidableEq Salt] [Fintype X]
    [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G] [Fintype Out] [Nonempty Out] {P : ℕ}
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P) :
    (O.toPMF.bind fun H_aux =>
      (restrictHashIn O).toPMF.map fun H_in => combineOracle H_in H_aux) = O.toPMF := by
  classical
  ext H
  let H_in0 : Salt × X → G := fun p => (H (p.1, .hashIn p.2)).groupElem
  let pred : ∀ d : SaltedThreshOPRFDomain Salt X G, OPRFOReply G Out → Prop
    | (a, .hashIn x), u => u.output = (H (a, .hashIn x)).output
    | (a, .hashOut x N), u => u = H (a, .hashOut x N)
  have hiff (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (H_in : Salt × X → G) :
      H = combineOracle H_in H_aux ↔ H_in = H_in0 ∧ ∀ d, pred d (H_aux d) := by
    refine ⟨fun h => ⟨funext fun ⟨a, x⟩ => ?_, fun ⟨a, req⟩ => ?_⟩,
      fun ⟨h1, h2⟩ => h1 ▸ funext fun ⟨a, req⟩ => ?_⟩
    · simpa [combineOracle, H_in0] using
        congrArg OPRFOReply.groupElem (congrFun h (a, .hashIn x)).symm
    · cases req with
      | hashIn x =>
        simpa [combineOracle, pred] using
          congrArg OPRFOReply.output (congrFun h (a, .hashIn x)).symm
      | hashOut x N =>
        simpa [combineOracle, pred] using (congrFun h (a, .hashOut x N)).symm
    · cases req with
      | hashIn x =>
        rcases hh : H (a, .hashIn x) with ⟨g1, o1⟩
        simpa [combineOracle, H_in0, pred, hh] using (h2 (a, .hashIn x)).symm
      | hashOut x N => exact (h2 (a, .hashOut x N)).symm
  have hinner (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) :
      ((restrictHashIn O).toPMF.map fun H_in => combineOracle H_in H_aux) H =
        (restrictHashIn O).toPMF H_in0 * (if ∀ d, pred d (H_aux d) then 1 else 0) := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single H_in0]
    · by_cases hp : ∀ d, pred d (H_aux d)
      · rw [ite_eq_left ((hiff H_aux H_in0).mpr ⟨rfl, hp⟩), ite_eq_left hp, mul_one]
      · rw [ite_eq_right (fun h => hp ((hiff _ _).mp h).2), ite_eq_right hp, mul_zero]
    · exact fun _ _ hne => ite_eq_right fun h => hne ((hiff _ _).mp h).1
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [PMF.bind_apply, tsum_fintype, hinner, mul_left_comm (O.toPMF _), ← Finset.mul_sum]
  let cO (d : SaltedThreshOPRFDomain Salt X G) : PMF (OPRFOReply G Out) :=
    if d ∈ O.fixed then PMF.pure (O.vals d) else PMF.uniformOfFintype (OPRFOReply G Out)
  have hprod_aux : ∑ H_aux, O.toPMF H_aux * (if ∀ d, pred d (H_aux d) then 1 else 0) =
      ∏ d, ∑ u : OPRFOReply G Out, cO d u * if pred d u then 1 else 0 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun H_aux _ => ?_
    rw [O.toPMF_eq_pi, Probability.PMF.pi_apply, Finset.prod_mul_distrib]
    congr 1
    by_cases hp : ∀ d, pred d (H_aux d)
    · simp [hp]
    · obtain ⟨d, hd⟩ := not_forall.mp hp
      rw [ite_eq_right hp, Finset.prod_eq_zero (Finset.mem_univ d) (ite_eq_right hd)]
  rw [hprod_aux, (restrictHashIn O).toPMF_eq_pi, Probability.PMF.pi_apply,
    Fintype.prod_equiv (domainEquivSum Salt X G) _ (fun s =>
      ∑ u : OPRFOReply G Out, cO ((domainEquivSum Salt X G).symm s) u *
        if pred ((domainEquivSum Salt X G).symm s) u then 1 else 0) (fun _ => by simp),
    Fintype.prod_sum_type, ← mul_assoc, ← Finset.prod_mul_distrib, O.toPMF_eq_pi,
    Probability.PMF.pi_apply, Fintype.prod_equiv (domainEquivSum Salt X G) _
      (fun s => cO ((domainEquivSum Salt X G).symm s) (H ((domainEquivSum Salt X G).symm s)))
      (fun _ => by simp [cO]), Fintype.prod_sum_type]
  congr 1
  · exact Finset.prod_congr rfl fun ⟨a, x⟩ _ => coord_hashIn_marginal O a x (H (a, .hashIn x))
  · exact Finset.prod_congr rfl fun ⟨a, x, N⟩ _ => by
      dsimp only [domainEquivSum, Equiv.coe_fn_symm_mk, pred]
      rw [Finset.sum_eq_single (H (a, .hashOut x N)) (fun _ _ h => by simp [h])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp

end OracleFactor

/-! ### Threshold OPRF RO Simulator and `.hashOut` Log Bridge -/

section SimRo

variable {Salt X G Out : Type}

/-- Extract the chronological list of salt-`a` `.hashOut` queries `(x, N)` from a full query log. -/
@[expose] public def extractOutLog [DecidableEq Salt] (a : Salt) :
    List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out) → List (X × G)
  | [] => []
  | ((a', .hashOut x N), _) :: rest =>
    if a' = a then (x, N) :: extractOutLog a rest else extractOutLog a rest
  | ((_, .hashIn _), _) :: rest => extractOutLog a rest

/-- `extractOutLog` distributes over list append. -/
public theorem extractOutLog_append [DecidableEq Salt] (a : Salt)
    (l₁ l₂ : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)) :
    extractOutLog a (l₁ ++ l₂) = extractOutLog a l₁ ++ extractOutLog a l₂ := by
  induction l₁ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨a', x | ⟨x, N⟩⟩, rep⟩
    · exact ih
    · by_cases ha : a' = a <;> simp [extractOutLog, ha, ih]

/-- Membership in `extractOutLog a l` agrees with the `List.any` predicate in
`saltedThreshOPRFHitExperiment`. -/
public theorem mem_extractOutLog_iff [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (a : Salt) (l : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out)) (x : X) (N : G) :
    (x, N) ∈ extractOutLog a l ↔
      (l.any fun entry => decide (entry.1 = (a, OPRFORequest.hashOut x N))) = true := by
  induction l with
  | nil => simp [extractOutLog]
  | cons hd tl ih =>
    rcases hd with ⟨⟨a', x' | ⟨x', N'⟩⟩, rep⟩
    · simpa [extractOutLog] using ih
    · by_cases ha : a' = a
      · subst ha
        simp only [extractOutLog, ↓reduceIte, List.mem_cons, List.any_cons, Bool.or_eq_true,
          decide_eq_true_eq, Prod.mk.injEq, OPRFORequest.hashOut.injEq, true_and, ih]
        constructor <;> rintro (⟨h1, h2⟩ | h)
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr h
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr h
      · simp [extractOutLog, ha, ih]

/-- Simulate a domain-separated threshold OPRF oracle computation over a `hashIn`-only oracle
`Salt x X -> G` given an auxiliary full oracle `H_aux`, appending salt-`a` `.hashOut` queries to
`outLog`. -/
@[expose] public noncomputable def simOprfRo [DecidableEq Salt] {α : Type} (a : Salt)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) :
    ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out) α →
      List (X × G) → ProbOracleComp (fun _ : Salt × X => G) (α × List (X × G))
  | .pure v, outLog => pure (v, outLog)
  | .liftBind (.inl m) cont, outLog =>
    PFunctor.FreeM.liftBind (.inl m) fun c => simOprfRo a H_aux (cont c) outLog
  | .liftBind (.inr (a', .hashIn x)) cont, outLog =>
    ProbOracleComp.query (a', x) >>= fun gVal =>
      simOprfRo a H_aux (cont ⟨gVal, (H_aux (a', .hashIn x)).output⟩) outLog
  | .liftBind (.inr (a', .hashOut x N)) cont, outLog =>
    simOprfRo a H_aux (cont (H_aux (a', .hashOut x N)))
      (if a' = a then outLog ++ [(x, N)] else outLog)

/-- `simOprfRo` preserves the per-path query bound `T`. -/
public theorem isQueryBounded_simOprfRo [DecidableEq Salt] {α : Type} (a : Salt)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) :
    ∀ {T : ℕ} {p : ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out) α},
      p.IsQueryBounded T → ∀ outLog : List (X × G),
      (simOprfRo a H_aux p outLog).IsQueryBounded T := by
  intro T p hp
  induction hp with
  | pure v n =>
    intro outLog
    exact .pure (v, outLog) n
  | liftBind q cont m _ ih =>
    intro outLog
    cases q with
    | inl k =>
      exact OracleComp.IsCostBounded.liftBind (Sum.inl k) _ m fun c => ih c outLog
    | inr d =>
      rcases d with ⟨a', x | ⟨x, N⟩⟩
      · exact ((IsQueryBounded.query (a', x)).bind (m := m) fun gVal =>
          ih ⟨gVal, (H_aux (a', .hashIn x)).output⟩ outLog).mono (Nat.le_of_eq (Nat.add_comm 1 m))
      · exact (ih (H_aux (a', .hashOut x N))
          (if a' = a then outLog ++ [(x, N)] else outLog)).mono (by simp)

/-- Every output `outLog'` produced by `simOprfRo` on a `T`-query computation has length at most
`outLog.length + T`. -/
public theorem length_outLog_simOprfRo_le [DecidableEq Salt] {α : Type} (a : Salt)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (H_in : Salt × X → G) :
    ∀ {T : ℕ} {p : ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out) α},
      p.IsQueryBounded T → ∀ (outLog : List (X × G)) (z : α × List (X × G)),
      z ∈ (ProbComp.eval ((simOprfRo a H_aux p outLog).run fun q => pure (H_in q))).support →
      z.2.length ≤ outLog.length + T := by
  intro T p hp
  induction hp with
  | pure v n =>
    intro outLog z hz
    change z ∈ (ProbComp.eval ((pure (v, outLog) : ProbOracleComp (fun _ : Salt × X => G) _).run
      fun q => pure (H_in q))).support at hz
    simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Nat.le_add_right _ _
  | liftBind q cont m _ ih =>
    intro outLog z hz
    cases q with
    | inl k =>
      change z ∈ (ProbComp.eval (ProbComp.unifFin k >>= fun c =>
        (simOprfRo a H_aux (cont c) outLog).run fun q => pure (H_in q))).support at hz
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨c, _, hcz⟩ := hz
      simpa using ih c outLog z hcz
    | inr d =>
      rcases d with ⟨a', x | ⟨x, N⟩⟩
      · change z ∈ (ProbComp.eval ((ProbOracleComp.query (a', x) >>= fun gVal =>
          simOprfRo a H_aux (cont ⟨gVal, (H_aux (a', .hashIn x)).output⟩) outLog).run
            fun q => pure (H_in q))).support at hz
        rw [run_bind, run_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hz
        have hle := ih _ outLog z hz
        simp only [Sum.elim_inr]
        omega
      · have hle := ih _ (if a' = a then outLog ++ [(x, N)] else outLog) z hz
        simp only [Sum.elim_inr]
        by_cases ha : a' = a
        · simp only [ha, ↓reduceIte, List.length_append, List.length_singleton] at hle
          omega
        · simp only [ha, ↓reduceIte] at hle
          omega

/-- Running `simOprfRo` against `H_in` agrees with `runState` logging under
`combineOracle H_in H_aux` followed by `extractOutLog a`. -/
public theorem eval_simOprfRo_eq_runState [DecidableEq Salt] {α : Type} (a : Salt)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (H_in : Salt × X → G)
    (p : ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out) α) :
    ∀ pre : List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out),
      ProbComp.eval ((simOprfRo a H_aux p (extractOutLog a pre)).run fun q => pure (H_in q)) =
        (ProbComp.eval ((p.runState fun d l =>
          pure (combineOracle H_in H_aux d, l ++ [(d, combineOracle H_in H_aux d)])).run pre)).map
            fun z => (z.1, extractOutLog a z.2) := by
  induction p with
  | pure v =>
    intro pre
    dsimp only [simOprfRo]
    simp [run_pure, runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | liftBind q cont ih =>
    intro pre
    cases q with
    | inl m =>
      change ProbComp.eval (ProbComp.unifFin m >>= fun c =>
        (simOprfRo a H_aux (cont c) (extractOutLog a pre)).run fun q => pure (H_in q)) =
        (ProbComp.eval (ProbComp.unifFin m >>= fun c =>
          (ProbOracleComp.runState (cont c) _).run pre)).map _
      rw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun c => ih c pre)
    | inr d =>
      rcases d with ⟨a', x | ⟨x, N⟩⟩
      · have hlog : extractOutLog a (pre ++ [((a', .hashIn x),
            combineOracle H_in H_aux (a', .hashIn x))]) = extractOutLog a pre := by
          simp [extractOutLog_append, extractOutLog]
        have hstep := ih ⟨H_in (a', x), (H_aux (a', .hashIn x)).output⟩
          (pre ++ [((a', .hashIn x), combineOracle H_in H_aux (a', .hashIn x))])
        rw [hlog] at hstep
        change ProbComp.eval ((simOprfRo a H_aux
          (cont ⟨H_in (a', x), (H_aux (a', .hashIn x)).output⟩) (extractOutLog a pre)).run
            fun q => pure (H_in q)) =
          (ProbComp.eval (pure (combineOracle H_in H_aux (a', .hashIn x),
            pre ++ [((a', .hashIn x), combineOracle H_in H_aux (a', .hashIn x))]) >>= fun z =>
              (ProbOracleComp.runState (cont z.1) _).run z.2)).map _
        simpa [combineOracle] using hstep
      · have hlog : extractOutLog a (pre ++ [((a', .hashOut x N),
            combineOracle H_in H_aux (a', .hashOut x N))]) =
            if a' = a then extractOutLog a pre ++ [(x, N)] else extractOutLog a pre := by
          by_cases ha : a' = a <;> simp [extractOutLog_append, extractOutLog, ha]
        have hstep := ih (H_aux (a', .hashOut x N))
          (pre ++ [((a', .hashOut x N), combineOracle H_in H_aux (a', .hashOut x N))])
        rw [hlog] at hstep
        change ProbComp.eval ((simOprfRo a H_aux (cont (H_aux (a', .hashOut x N)))
          (if a' = a then extractOutLog a pre ++ [(x, N)] else extractOutLog a pre)).run
            fun q => pure (H_in q)) =
          (ProbComp.eval (pure (combineOracle H_in H_aux (a', .hashOut x N),
            pre ++ [((a', .hashOut x N), combineOracle H_in H_aux (a', .hashOut x N))]) >>=
              fun z => (ProbOracleComp.runState (cont z.1) _).run z.2)).map _
        simpa [combineOracle] using hstep

/-- Running `simOprfRo` under `saltedFdhPlantOracle` agrees with running `p` directly under
`saltedThreshOPRFPlantOracle` with `H0 = combineOracle H_in0 H_aux`. -/
public theorem eval_runState_simOprfRo_eq_plant {F : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq Salt] [DecidableEq X] {α : Type} (g : G) (a : Salt)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (H_in0 : Salt × X → G)
    (r : X → F) (y : G) (idx : ℕ)
    (p : ProbOracleComp (fun _ : SaltedThreshOPRFDomain Salt X G => OPRFOReply G Out) α) :
    ∀ (fdh : SaltedFdhSimState X) (outLog : List (X × G)),
      ProbComp.eval (((simOprfRo a H_aux p outLog).runState
          (saltedFdhPlantOracle (PK := Unit) (fun _ v => v) () a H_in0 (fun u => r u • g) y
            idx)).run fdh) =
        (ProbComp.eval ((p.runState
          (saltedThreshOPRFPlantOracle g a (combineOracle H_in0 H_aux) r y idx)).run
            ⟨fdh, outLog⟩)).map fun ⟨v, st⟩ => ((v, st.outLog), st.fdh) := by
  induction p with
  | pure v =>
    intro fdh outLog
    dsimp only [simOprfRo]
    simp [runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | liftBind q cont ih =>
    intro fdh outLog
    cases q with
    | inl m =>
      change ProbComp.eval (ProbComp.unifFin m >>= fun c =>
        (ProbOracleComp.runState (simOprfRo a H_aux (cont c) outLog) _).run fdh) =
        (ProbComp.eval (ProbComp.unifFin m >>= fun c =>
          (ProbOracleComp.runState (cont c) _).run
            (⟨fdh, outLog⟩ : SaltedThreshOPRFSimState X G))).map _
      rw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun c => ih c fdh outLog)
    | inr d =>
      rcases d with ⟨a', x | ⟨x, N⟩⟩
      · have hor : (fun p : Salt × X => H_in0 (p.1, p.2)) = H_in0 := funext fun ⟨_, _⟩ => rfl
        change ProbComp.eval ((saltedFdhPlantOracle (PK := Unit) (fun _ v => v) () a H_in0
            (fun u => r u • g) y idx (a', x)).run fdh >>= fun z =>
          (ProbOracleComp.runState
            (simOprfRo a H_aux (cont ⟨z.1, (H_aux (a', .hashIn x)).output⟩) outLog) _).run z.2) =
          (ProbComp.eval (((saltedThreshOPRFPlantOracle g a (combineOracle H_in0 H_aux) r y idx
            (a', .hashIn x)).run ⟨fdh, outLog⟩) >>= fun z =>
              (ProbOracleComp.runState (cont z.1) _).run z.2)).map _
        dsimp only [StateT.run, saltedThreshOPRFPlantOracle, combineOracle]
        rw [hor, bind_assoc, ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun ⟨gVal, fdh'⟩ => ?_)
        simp only [pure_bind]
        exact ih ⟨gVal, (H_aux (a', .hashIn x)).output⟩ fdh' outLog
      · change ProbComp.eval ((ProbOracleComp.runState
          (simOprfRo a H_aux (cont (H_aux (a', .hashOut x N)))
            (if a' = a then outLog ++ [(x, N)] else outLog)) _).run fdh) =
          (ProbComp.eval (((saltedThreshOPRFPlantOracle g a (combineOracle H_in0 H_aux) r y idx
            (a', .hashOut x N)).run ⟨fdh, outLog⟩) >>= fun z =>
              (ProbOracleComp.runState (cont z.1) _).run z.2)).map _
        dsimp only [StateT.run, saltedThreshOPRFPlantOracle, combineOracle]
        rw [pure_bind]
        exact ih (H_aux (a', .hashOut x N)) fdh (if a' = a then outLog ++ [(x, N)] else outLog)

end SimRo

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
