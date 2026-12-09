/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.PseudoBoolean.DynamicProgramming
public import CslibFrontier.Logics.Propositional.PseudoBoolean.RupComplete
import CslibFrontier.Logics.Propositional.PseudoBoolean.Fast

/-!
# Shared VeriPB layered dynamic-programming proof-logging engine

Common `VeriPB` reification, forward state-graph emission, backward alive/dead state refutation,
RUP domain-removal, and exact dynamic-programming completeness kernel shared by `KnapsackDP`,
`KnapsackPropagator`, `KnapsackTrick`, and `KnapsackTrickProof`, following §3 of
[Demirović et al.][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024] and
[Gocht, McCreesh and Nordström][GochtMcCreeshNordstrom2022].

## Main definitions

* `LayeredEngine.Runner`, `LayeredEngine.ReifyLaw`: abstract `VeriPB` proof-log runner and
  four-step reification interface.
* `LayeredEngine.LayerOps`, `LayeredEngine.DNode`, `LayeredEngine.dLayerOps`: structural
  decision-diagram accessors and concrete `D`-dimensional node, transition, and layer records.
* `LayeredEngine.nodeStepsGen`, `LayeredEngine.dTrSteps`, `LayeredEngine.fwdLayers`: generic node
  reification, `D`-dimensional transition derivation, and forward layer sweep emitters.
* `LayeredEngine.PropSpec`, `LayeredEngine.PropSpec.backAll`, `LayeredEngine.PropSpec.remAll`:
  bundled exact dynamic-programming propagator specification, backward sweep, and RUP domain
  removals over item-choice type `κ`.

## Main results

* `LayeredEngine.reifyNodeGen_spec`, `LayeredEngine.dTrSteps_spec`, `LayeredEngine.rup_alo0_gen`,
  `LayeredEngine.polRupConj_spec`: soundness of `D`-dimensional node reification, transition
  derivation, layer-`0` at-least-one RUP, and cutting-planes-plus-RUP state refutations.
* `LayeredEngine.fwdLayers_spec`, `LayeredEngine.deadFinalGen_spec`: soundness of the forward
  layered sweep and final-layer dead-node refutation pass.
* `LayeredEngine.PropSpec.emitItems_spec`, `LayeredEngine.PropSpec.mem_lay_iff`,
  `LayeredEngine.PropSpec.forall_not_alive_iff`: soundness of the backward/removal passes and
  exact dynamic-programming completeness over `κ`.

## References

* [E. Demirović, C. McCreesh, M. J. McIlree, J. Nordström, A. Oertel, K. Sidorov, *Pseudo-Boolean
  Reasoning About States and Transitions to Certify Dynamic Programming and Decision Diagram
  Algorithms*][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024]
* [S. Gocht, C. McCreesh, J. Nordström, *An Auditable Constraint Programming
  Solver*][GochtMcCreeshNordstrom2022]
-/

public section

namespace Cslib.Logic.PL.VeriPB.Knapsack.LayeredEngine

open Std.Sat (Literal)
open PBConstr

/-! ### Clauses, range sums, lookups, and abstract `Runner` -/

/-- Disjunctive clause `⋁_{ℓ ∈ ls} ℓ` encoded as a degree-`1` pseudo-Boolean constraint. -/
@[expose] def clause (ls : List (Literal ℕ)) : PBConstr := ⟨ls.map ((1, ·)), 1⟩

theorem holds_clause (σ : ℕ → Bool) (ls : List (Literal ℕ)) :
    (clause ls).Holds σ ↔ ∃ l ∈ ls, Literal.eval σ l = true := by
  simp only [clause, Holds, lhs, List.map_map]
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.mem_cons,
      exists_eq_or_imp, ← ih]
    cases h : Literal.eval σ l <;> simp [termVal, h]

theorem holds_negate_clause (σ : ℕ → Bool) (ls : List (Literal ℕ)) :
    (clause ls).negate.Holds σ → Consistent σ (ls.map Std.Sat.Literal.negate) := by
  rw [holds_negate, holds_clause]; intro h l hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  simp only [Literal.eval_negate, Bool.not_eq_true']
  by_contra h'; exact h ⟨m, hm, by simpa using h'⟩

theorem vars_clause {ls : List (Literal ℕ)} {x : ℕ} (h : x ∈ (clause ls).vars) :
    ∃ l ∈ ls, l.fst = x := by simpa [clause, PBConstr.vars, List.map_map] using h
theorem rup_clause {db : List (ℕ × PBConstr)} {ls : List (Literal ℕ)} {hs : List Hint}
    (h : RupOk db (clause ls).negate hs (ls.map Std.Sat.Literal.negate ++ [])) :
    rup db (clause ls) (.neg :: hs) = true :=
  rup_of_rupOk (RupOk.imp rfl (nodup_vars_negate _) (fun σ _ hc => holds_negate_clause σ ls hc) h)
theorem rupOk_id_imp {db : List (ℕ × PBConstr)} {neg c : PBConstr} {k : ℕ} {hs : List Hint}
    {K L : List (Literal ℕ)} (hk : lookup db k = some c) (hd : (c.terms.map termVar).Nodup)
    (hi : ∀ σ, Consistent σ K → c.Holds σ → Consistent σ L) (hrest : RupOk db neg hs (L ++ K)) :
    RupOk db neg (.id k :: hs) K := RupOk.imp hk hd hi hrest
theorem rupOk_id_conflict {db : List (ℕ × PBConstr)} {neg c : PBConstr} {k : ℕ} {hs : List Hint}
    {K : List (Literal ℕ)} (hk : lookup db k = some c) (hd : (c.terms.map termVar).Nodup)
    (hi : ∀ σ, Consistent σ K → ¬ c.Holds σ) : RupOk db neg (.id k :: hs) K :=
  RupOk.conflict hk hd hi
theorem lit_of {σ : ℕ → Bool} {K : List (Literal ℕ)} (h : Consistent σ K) {v : ℕ} {b : Bool}
    (hl : (v, b) ∈ K) : σ v = b := by simpa using h _ hl
theorem consistent_append {σ : ℕ → Bool} {A B : List (Literal ℕ)} :
    Consistent σ (A ++ B) ↔ Consistent σ A ∧ Consistent σ B := by
  simp only [Consistent, List.mem_append]
  exact ⟨fun h => ⟨fun l hl => h l (.inl hl), fun l hl => h l (.inr hl)⟩,
    fun ⟨ha, hb⟩ l hl => hl.elim (ha l) (hb l)⟩

/-- Lookup the value paired with `x` in `l`, defaulting to `0` when absent. -/
@[expose] def plook {α : Type} [BEq α] (l : List (α × ℕ)) (x : α) : ℕ :=
  ((l.find? (·.fst == x)).map (·.snd)).getD 0
theorem plook_mem {α : Type} [BEq α] [LawfulBEq α] {l : List (α × ℕ)} {x : α}
    (h : ∃ k, (x, k) ∈ l) : (x, plook l x) ∈ l := by
  obtain ⟨k, hk⟩ := h; rcases hf : l.find? (·.fst == x) with _ | y
  · exact absurd (List.find?_eq_none.mp hf _ hk) (by simp)
  · have heq := List.find?_some hf; simp only [beq_iff_eq] at heq
    simp only [plook, hf, Option.map_some, Option.getD_some]
    rw [← heq]; exact List.mem_of_find?_eq_some hf

/-- Refutation clause `D ⇒ ¬S`, written as `clause (negD ++ [(S, false)])`. -/
@[expose] def deadClause (negD : List (Literal ℕ)) (S : ℕ) : PBConstr :=
  clause (negD ++ [(S, false)])
theorem negate_map_negate (ante : List (Literal ℕ)) :
    (ante.map Std.Sat.Literal.negate).map Std.Sat.Literal.negate = ante := by
  simp [List.map_map, Function.comp_def, negate_negate]
theorem eval_map_negate {ante : List (Literal ℕ)} {σ : ℕ → Bool} (h : Consistent σ ante) :
    ∀ l ∈ ante.map Std.Sat.Literal.negate, Literal.eval σ l = false := by
  intro l hl; obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl; simp [Literal.eval_negate, h m hm]
theorem negate_deadClause_eq (ante : List (Literal ℕ)) (v : ℕ) (b : Bool) :
    (ante.map Std.Sat.Literal.negate ++ [(v, !b)]).map Std.Sat.Literal.negate ++ [] =
      ante ++ [(v, b)] := by
  rw [List.map_append, negate_map_negate]; simp [Std.Sat.Literal.negate]

theorem holds_negD_false_iff (ante : List (Literal ℕ)) (v : ℕ) (σ : ℕ → Bool) :
    (clause (ante.map Std.Sat.Literal.negate ++ [(v, false)])).Holds σ ↔
      (Consistent σ ante → σ v = false) := by
  rw [holds_clause]
  refine ⟨fun ⟨l, hl, hev⟩ hD => ?_, fun h => ?_⟩
  · rcases List.mem_append.mp hl with hl | hl
    · simp [eval_map_negate hD l hl] at hev
    · simp only [List.mem_singleton] at hl; subst hl; simpa using hev
  · by_contra hne; push Not at hne
    have hD : Consistent σ ante := fun l hl => by
      simpa [Literal.eval_negate] using
        hne l.negate (List.mem_append_left _ (List.mem_map_of_mem hl))
    have hv := hne (v, false) (List.mem_append_right _ (List.mem_singleton_self _))
    simp [h hD] at hv

theorem holds_deadClause_false {ante : List (Literal ℕ)} {σ : ℕ → Bool} (hD : Consistent σ ante)
    {S : ℕ} (h : (deadClause (ante.map Std.Sat.Literal.negate) S).normalize.Holds σ) :
    σ S = false := (holds_negD_false_iff ante S σ).mp ((holds_normalize σ _).mp h) hD

theorem false_of_lookup_negD {M v : ℕ} {b : Bool} {ante : List (Literal ℕ)}
    {db : List (ℕ × PBConstr)} {cid : ℕ} {σ : ℕ → Bool}
    (hlk : lookup db cid = some (clause (ante.map Std.Sat.Literal.negate ++ [(v, !b)])).normalize)
    (hAnteVars : ∀ l ∈ ante.map Std.Sat.Literal.negate, l.fst < M) (hv : v < M)
    (hRunSnd : ∀ c, lookup db cid = some c → (∀ x ∈ c.vars, x < M) → c.Holds σ)
    (hCons : Consistent σ ante) (hVal : σ v = b) : False := by
  have hc := hRunSnd _ hlk fun x hx => by
    obtain ⟨l, hl, rfl⟩ := vars_clause (mem_vars_of_mem_vars_normalize hx)
    rcases List.mem_append.mp hl with hl | hl
    · exact hAnteVars l hl
    · simp only [List.mem_singleton] at hl; subst hl; exact hv
  rw [holds_normalize, holds_clause] at hc; obtain ⟨l, hl, hev⟩ := hc
  rcases List.mem_append.mp hl with hl | hl
  · simp [eval_map_negate hCons l hl] at hev
  · simp only [List.mem_singleton] at hl; subst hl; simp [hVal] at hev

/-- Database extension preorder: every constraint lookup in `db` succeeds identically in `db'`. -/
@[expose] def Sub (db db' : List (ℕ × PBConstr)) : Prop :=
  ∀ k c, lookup db k = some c → lookup db' k = some c
theorem Sub.refl (db : List (ℕ × PBConstr)) : Sub db db := fun _ _ h => h
theorem Sub.trans {a b c : List (ℕ × PBConstr)} (h₁ : Sub a b) (h₂ : Sub b c) : Sub a c :=
  fun k x h => h₂ k x (h₁ k x h)
theorem push_push (e : ProofLog) (a b : List TopStep) (m k m' k' : ℕ) :
    (e.push a m k).push b m' k' = e.push (a ++ b) (m + m') (k + k') := by
  simp [ProofLog.push, Nat.add_assoc]
theorem vars_add {c d : PBConstr} {x : ℕ} (h : x ∈ (c.add d).vars) :
    x ∈ c.vars ∨ x ∈ d.vars := by simpa [PBConstr.vars] using mem_vars_of_mem_vars_normalize h
theorem polEval_add {db : List (ℕ × PBConstr)} {a b : ℕ} {c d : PBConstr}
    (ha : lookup db a = some c) (hb : lookup db b = some d) :
    polEval db [.id a, .id b, .add] [] = some [c.add d] := by simp [polEval, ha, hb]

private theorem sum_range_le_one {m : ℕ} (f : ℕ → ℕ) (h1 : ∀ j < m, f j ≤ 1) :
    ((List.range m).map f).sum ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    have := ih fun j hj => h1 j (by omega); have := h1 m (by omega); omega

theorem sum_range_one_zero {m j : ℕ} (f : ℕ → ℕ) (h1 : ∀ i < m, f i ≤ 1) (hj : j < m)
    (hfj : f j = 0) : ((List.range m).map f).sum + 1 ≤ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    by_cases hjm : j = m
    · have := sum_range_le_one (m := m) f fun i hi => h1 i (by omega)
      have : f m = 0 := hjm ▸ hfj; omega
    · have := ih (fun i hi => h1 i (by omega)) (by omega); have := h1 m (by omega); omega

theorem lhs_filterMap_range (σ : ℕ → Bool) (m : ℕ) (c lit : ℕ → ℕ) (pol : Bool) :
    lhs σ ((List.range m).filterMap fun k => if c k = 0 then none else some (c k, (lit k, pol))) =
      ((List.range m).map fun k => if σ (lit k) = pol then c k else 0).sum := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      lhs_append, List.map_append, List.sum_append, ih]
    split_ifs with h
    · simp [h]
    · simp only [lhs_cons, lhs_nil, termVal, Literal.eval_mk, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      cases σ (lit m) <;> cases pol <;> simp

theorem vars_filterMap_range {m : ℕ} {c lit : ℕ → ℕ} {pol : Bool} {x : ℕ}
    (h : x ∈ ((List.range m).filterMap fun k =>
      if c k = 0 then none else some (c k, (lit k, pol))).map termVar) :
    ∃ k < m, lit k = x := by
  simp only [List.mem_map, List.mem_filterMap, List.mem_range] at h
  obtain ⟨t, ⟨k, hk, ht⟩, rfl⟩ := h; split_ifs at ht; cases ht; exact ⟨k, hk, rfl⟩

theorem nodup_filterMap_range (m : ℕ) (c lit : ℕ → ℕ) (pol : Bool)
    (hlit : ∀ k < m, ∀ k' < m, lit k = lit k' → k = k') :
    (((List.range m).filterMap fun k =>
      if c k = 0 then none else some (c k, (lit k, pol))).map termVar).Nodup := by
  rw [List.map_filterMap, List.nodup_iff_pairwise_ne, List.pairwise_filterMap]
  refine List.nodup_range.imp_of_mem fun hk hk' hne x hx y hy hxy => ?_
  have hdig (j z : ℕ)
      (hz : (if c j = 0 then none else some (c j, (lit j, pol))).map termVar = some z) :
      lit j = z := by
    by_cases hj : c j = 0
    · simp [hj] at hz
    · simpa only [hj, ite_false, Option.map_some, Option.some.injEq, termVar_mk] using hz
  exact hne (hlit _ (List.mem_range.mp hk) _ (List.mem_range.mp hk')
    ((hdig _ x hx).trans (hxy.trans (hdig _ y hy).symm)))

/-- Abstract proof-log runner over `VeriPB` databases with formula-variable cutoff `M`. -/
structure Runner (M : ℕ) where
  /-- Checker execution invariant relating the accumulated `ProofLog` and current database. -/
  Run : ProofLog → List (ℕ × PBConstr) → Prop
  /-- Next fresh extension variable stays at or above the formula-variable cutoff `M`. -/
  var_ge : ∀ {e db}, Run e db → M ≤ e.var
  /-- Every constraint in `db` mentions only variables below `e.var`. -/
  vars_lt : ∀ {e db}, Run e db → ∀ {k c}, lookup db k = some c → ∀ v ∈ c.vars, v < e.var
  /-- Soundness of pushing a cutting-planes `pol` derivation step. -/
  pol : ∀ {e db}, Run e db → ∀ {ops c}, polEval db ops [] = some [c] → (∀ v ∈ c.vars, v < e.var) →
    Run (e.push [.step (.pol ops)] 1 0) ((e.next, c) :: db) ∧ Sub db ((e.next, c) :: db)
  /-- Soundness of pushing a reverse unit propagation (`rup`) step. -/
  rup : ∀ {e db}, Run e db → ∀ {c hs}, rup db c hs = true → (∀ v ∈ c.vars, v < e.var) →
    Run (e.push [.step (.rup c hs)] 1 0) ((e.next, c.normalize) :: db) ∧
      Sub db ((e.next, c.normalize) :: db)

/-- Specification of a four-step `VeriPB.reify` extension-variable introduction on `R`. -/
@[expose] def ReifyLaw {M : ℕ} (R : Runner M) : Prop :=
  ∀ {e db}, R.Run e db → ∀ {c}, (∀ v ∈ c.vars, v < e.var) → (∃ σ, c.Holds σ) →
    R.Run (e.push (VeriPB.reify e.var c) 4 1)
      ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
        (e.next + 1, (impl [(e.var, true)] c).normalize) :: db) ∧
    Sub db ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
      (e.next + 1, (impl [(e.var, true)] c).normalize) :: db)

namespace Runner

variable {M : ℕ} (R : Runner M)

theorem add {e : ProofLog} {db : List (ℕ × PBConstr)} (h : R.Run e db) {a b : ℕ} {c d : PBConstr}
    (ha : lookup db a = some c) (hb : lookup db b = some d) :
    R.Run (e.push [.step (.pol [.id a, .id b, .add])] 1 0) ((e.next, c.add d) :: db) ∧
      Sub db ((e.next, c.add d) :: db) :=
  R.pol h (polEval_add ha hb) fun v hv => (vars_add hv).elim (R.vars_lt h ha v) (R.vars_lt h hb v)

private theorem reify' (hR : ReifyLaw R) {e : ProofLog} {db : List (ℕ × PBConstr)} (h : R.Run e db)
    {c : PBConstr} (hv : ∀ v ∈ c.vars, v < e.var) (hsat : ∃ σ, c.Holds σ) :
    ∃ db', R.Run (e.push (VeriPB.reify e.var c) 4 1) db' ∧ Sub db db' ∧
      lookup db' (e.next + 1) = some (impl [(e.var, true)] c).normalize ∧
      lookup db' (e.next + 3) = some (impl [(e.var, false)] c.negate).normalize := by
  obtain ⟨h', s'⟩ := hR h hv hsat
  exact ⟨_, h', s', by simp (disch := omega) only [lookup_cons, ite_eq_right, ↓reduceIte],
    (lookup_cons _ _ _ _).trans (ite_eq_left rfl)⟩

end Runner

/-! ### `D`-dimensional node reification, transition templates, and generic loops -/

/-- Conjunction constraint `∑_{d < D} z_d ≥ D` over `D` dimension indicator variables. -/
@[expose] def cSVars (D : ℕ) (zOf : ℕ → ℕ) : PBConstr :=
  ⟨(List.range D).map fun d => (1, (zOf d, true)), D⟩

/-- Conjunction constraint `∑_{d < D} x_{v + d} ≥ D` over `D` consecutive variables from `v`. -/
@[expose] def cSGen (D v : ℕ) : PBConstr := cSVars D (v + ·)

private theorem holds_cSVars (σ : ℕ → Bool) (D : ℕ) (zOf : ℕ → ℕ) :
    (cSVars D zOf).Holds σ ↔ ∀ d < D, σ (zOf d) = true := by
  simp only [cSVars, Holds, lhs, List.map_map, Function.comp_def, termVal, Literal.eval_mk,
    Nat.one_mul]
  refine ⟨fun h d hd => ?_, fun hall => ?_⟩
  · by_contra hf; simp only [Bool.not_eq_true] at hf
    have := sum_range_one_zero (fun k => (σ (zOf k) == true).toNat)
      (fun i _ => by cases σ (zOf i) <;> simp) hd (by simp [hf])
    omega
  · rw [List.map_congr_left (g := fun _ => 1) fun d hd => by simp [hall d (List.mem_range.mp hd)]]
    rw [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, Nat.mul_one]

private theorem holds_cSGen (σ : ℕ → Bool) (D v : ℕ) :
    (cSGen D v).Holds σ ↔ ∀ d < D, σ (v + d) = true := holds_cSVars σ D (v + ·)

private theorem vars_cSGen {D v x : ℕ} (h : x ∈ (cSGen D v).vars) : v ≤ x ∧ x < v + D := by
  simp only [cSGen, cSVars, PBConstr.vars, List.map_map, List.mem_map, List.mem_range,
    Function.comp_apply, termVar_mk] at h
  obtain ⟨d, hd, rfl⟩ := h; omega

/-- Reification steps for `D` dimension constraints at `v .. v + D - 1` and their conjunction. -/
@[expose] def nodeStepsGen (D : ℕ) (cDim : ℕ → PBConstr) (v : ℕ) : List TopStep :=
  ((List.range D).flatMap fun d => VeriPB.reify (v + d) (cDim d)) ++
    VeriPB.reify (v + D) (cSGen D v)

private theorem reify_dims_aux {M : ℕ} (R : Runner M) (hR : ReifyLaw R) (cDim : ℕ → PBConstr) :
    ∀ (k : ℕ) {e : ProofLog} {db : List (ℕ × PBConstr)}, R.Run e db →
      (∀ d < k, (∀ x ∈ (cDim d).vars, x < e.var + d) ∧ (∃ σ, (cDim d).Holds σ)) →
      ∃ db', R.Run (e.push ((List.range k).flatMap fun d => VeriPB.reify (e.var + d) (cDim d))
          (4 * k) k) db' ∧ Sub db db' ∧ ∀ d < k,
        lookup db' (e.next + 4 * d + 1) = some (impl [(e.var + d, true)] (cDim d)).normalize ∧
        lookup db' (e.next + 4 * d + 3) =
          some (impl [(e.var + d, false)] (cDim d).negate).normalize
  | 0, e, db, h, _ =>
    ⟨db, by simpa [ProofLog.push] using h, Sub.refl _, fun _ hd => absurd hd (Nat.not_lt_zero _)⟩
  | k + 1, e, db, h, hdims => by
    obtain ⟨db₁, h₁, s₁, hfb₁⟩ := reify_dims_aux R hR cDim k h fun d hd => hdims d (by omega)
    obtain ⟨hvk, hsatk⟩ := hdims k (Nat.lt_succ_self k)
    obtain ⟨db', h₂, s₂, fk, bk⟩ := R.reify' hR h₁ (c := cDim k)
      (by simpa [ProofLog.push] using hvk) hsatk
    have heq : (e.push ((List.range k).flatMap fun d => VeriPB.reify (e.var + d) (cDim d))
        (4 * k) k).push (VeriPB.reify (e.var + k) (cDim k)) 4 1 =
        e.push ((List.range (k + 1)).flatMap fun d => VeriPB.reify (e.var + d) (cDim d))
          (4 * (k + 1)) (k + 1) := by rw [push_push]; simp [List.range_succ, Nat.mul_succ]
    simp only [ProofLog.push] at fk bk
    have h₂' : R.Run ((e.push ((List.range k).flatMap fun d => VeriPB.reify (e.var + d) (cDim d))
        (4 * k) k).push (VeriPB.reify (e.var + k) (cDim k)) 4 1) db' := h₂
    rw [heq] at h₂'
    refine ⟨db', h₂', s₁.trans s₂, fun d hd => ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hlt | rfl
    · exact ⟨s₂ _ _ (hfb₁ d hlt).left, s₂ _ _ (hfb₁ d hlt).right⟩
    · exact ⟨by simpa [Nat.add_assoc] using fk, by simpa [Nat.add_assoc] using bk⟩

theorem reifyNodeGen_spec {M : ℕ} (R : Runner M) (hR : ReifyLaw R) (D : ℕ) (cDim : ℕ → PBConstr)
    {e : ProofLog} {db : List (ℕ × PBConstr)} (h : R.Run e db)
    (hdims : ∀ d < D, (∀ x ∈ (cDim d).vars, x < e.var + d) ∧ (∃ σ, (cDim d).Holds σ)) :
    ∃ db', R.Run (e.push (nodeStepsGen D cDim e.var) (4 * (D + 1)) (D + 1)) db' ∧ Sub db db' ∧
      (∀ d < D,
        lookup db' (e.next + 4 * d + 1) = some (impl [(e.var + d, true)] (cDim d)).normalize ∧
        lookup db' (e.next + 4 * d + 3) =
          some (impl [(e.var + d, false)] (cDim d).negate).normalize) ∧
      lookup db' (e.next + 4 * D + 1) = some (impl [(e.var + D, true)] (cSGen D e.var)).normalize ∧
      lookup db' (e.next + 4 * D + 3) =
        some (impl [(e.var + D, false)] (cSGen D e.var).negate).normalize := by
  obtain ⟨db₁, h₁, s₁, hfb⟩ := reify_dims_aux R hR cDim D h hdims
  obtain ⟨db', h₂, s₂, fS, bS⟩ := R.reify' hR h₁ (c := cSGen D e.var)
    (fun v hv => by have := vars_cSGen hv; simp only [ProofLog.push]; omega)
    ⟨fun _ => true, (holds_cSGen _ D e.var).mpr fun _ _ => rfl⟩
  have heq : (e.push ((List.range D).flatMap fun d => VeriPB.reify (e.var + d) (cDim d))
      (4 * D) D).push (VeriPB.reify (e.var + D) (cSGen D e.var)) 4 1 =
      e.push (nodeStepsGen D cDim e.var) (4 * (D + 1)) (D + 1) := by
    rw [push_push, nodeStepsGen, Nat.mul_succ]
  simp only [ProofLog.push] at fS bS
  have h₂' : R.Run ((e.push ((List.range D).flatMap fun d => VeriPB.reify (e.var + d) (cDim d))
      (4 * D) D).push (VeriPB.reify (e.var + D) (cSGen D e.var)) 4 1) db' := h₂
  rw [heq] at h₂'
  exact ⟨db', h₂', s₁.trans s₂, fun d hd => ⟨s₂ _ _ (hfb d hd).left, s₂ _ _ (hfb d hd).right⟩,
    by simpa [Nat.add_assoc] using fS, by simpa [Nat.add_assoc] using bS⟩

/-- Cutting-planes addition and RUP steps certifying a `D`-dimensional state transition clause. -/
@[expose] def dTrSteps (D : ℕ) (uFwd tBwd : ℕ → ℕ) (uSf tSb : ℕ) (trCl : PBConstr)
    (preHints : List Hint) (e : ProofLog) : List TopStep :=
  ((List.range D).map fun d => .step (.pol [.id (uFwd d), .id (tBwd d), .add])) ++
    [.step (.rup trCl ((.neg :: preHints) ++ [.id uSf] ++
      ((List.range D).map fun d => .id (e.next + d)) ++ [.id tSb]))]

private theorem run_add_dims {M : ℕ} (R : Runner M) (uFwd tBwd : ℕ → ℕ) (cFwd cBwd : ℕ → PBConstr) :
    ∀ (k : ℕ) {e : ProofLog} {db : List (ℕ × PBConstr)}, R.Run e db →
      (∀ d < k, lookup db (uFwd d) = some (cFwd d) ∧ lookup db (tBwd d) = some (cBwd d)) →
      ∃ db', R.Run (e.push ((List.range k).map fun d =>
          .step (.pol [.id (uFwd d), .id (tBwd d), .add])) k 0) db' ∧
        Sub db db' ∧ ∀ d < k, lookup db' (e.next + d) = some ((cFwd d).add (cBwd d))
  | 0, e, db, h, _ =>
    ⟨db, by simpa [ProofLog.push] using h, Sub.refl _, fun _ hd => absurd hd (Nat.not_lt_zero _)⟩
  | k + 1, e, db, h, hlk => by
    obtain ⟨db₁, h₁, s₁, hall₁⟩ := run_add_dims R uFwd tBwd cFwd cBwd k h fun d hd =>
      hlk d (by omega)
    obtain ⟨hfk, hbk⟩ := hlk k (Nat.lt_succ_self k)
    obtain ⟨h₂, s₂⟩ := R.add h₁ (s₁ _ _ hfk) (s₁ _ _ hbk)
    have heq : (e.push ((List.range k).map fun d =>
        .step (.pol [.id (uFwd d), .id (tBwd d), .add])) k 0).push
        [.step (.pol [.id (uFwd k), .id (tBwd k), .add])] 1 0 =
        e.push ((List.range (k + 1)).map fun d =>
          .step (.pol [.id (uFwd d), .id (tBwd d), .add])) (k + 1) 0 := by
      rw [push_push, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [heq] at h₂
    refine ⟨_, h₂, s₁.trans s₂, fun d hd => ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hlt | rfl
    · exact s₂ _ _ (hall₁ d hlt)
    · simpa [ProofLog.push] using (lookup_cons _ _ _ _).trans (ite_eq_left rfl)

theorem dTrSteps_spec {M : ℕ} (R : Runner M) (D : ℕ) {uVar tVar : ℕ → ℕ} {uS tS uSf tSb : ℕ}
    {uFwd tBwd : ℕ → ℕ} {cU cT : ℕ → PBConstr} {negChoiceLit : Literal ℕ} {preHints : List Hint}
    {auxLits : List (Literal ℕ)} {e : ProofLog} {db : List (ℕ × PBConstr)} (h : R.Run e db)
    (huS_lt : uS < e.var) (htS_lt : tS < e.var) (hlit_lt : negChoiceLit.fst < e.var)
    (hfw : ∀ d < D, lookup db (uFwd d) = some (impl [(uVar d, true)] (cU d)).normalize)
    (hbw : ∀ d < D, lookup db (tBwd d) = some (impl [(tVar d, false)] (cT d).negate).normalize)
    (huSf : lookup db uSf = some (impl [(uS, true)] (cSVars D uVar)).normalize)
    (htSb : lookup db tSb = some (impl [(tS, false)] (cSVars D tVar).negate).normalize)
    (hpre : ∀ db', Sub db db' → ∀ neg rest,
      let K_init := [(uS, true), Std.Sat.Literal.negate negChoiceLit, (tS, false)]
      RupOk db' neg rest (auxLits ++ K_init) → RupOk db' neg (preHints ++ rest) K_init)
    (hdim : ∀ d < D, ∀ σ,
      Consistent σ (auxLits ++ [(uS, true), Std.Sat.Literal.negate negChoiceLit, (tS, false)]) →
      σ (uVar d) = true →
      ((impl [(uVar d, true)] (cU d)).normalize.add
        (impl [(tVar d, false)] (cT d).negate).normalize).Holds σ → σ (tVar d) = true) :
    let trCl := clause [(uS, false), negChoiceLit, (tS, true)]
    ∃ db', R.Run (e.push (dTrSteps D uFwd tBwd uSf tSb trCl preHints e) (D + 1) 0) db' ∧
      Sub db db' ∧ lookup db' (e.next + D) = some trCl.normalize := by
  intro trCl
  obtain ⟨db₁, h₁, s₁, hall⟩ := run_add_dims R uFwd tBwd
    (fun d => (impl [(uVar d, true)] (cU d)).normalize)
    (fun d => (impl [(tVar d, false)] (cT d).negate).normalize) D h fun d hd => ⟨hfw d hd, hbw d hd⟩
  let K_init := [(uS, true), Std.Sat.Literal.negate negChoiceLit, (tS, false)]
  let uLits := (List.range D).map fun d => (uVar d, true)
  let addHints := (List.range D).map fun d => Hint.id (e.next + d)
  have hr : rup db₁ trCl ((.neg :: preHints) ++ [.id uSf] ++ addHints ++ [.id tSb]) = true := by
    rw [show (.neg :: preHints) ++ [.id uSf] ++ addHints ++ [.id tSb] =
      .neg :: (preHints ++ ([.id uSf] ++ (addHints ++ [.id tSb]))) by simp [List.append_assoc]]
    refine rup_clause ?_
    rw [show [(uS, false), negChoiceLit, (tS, true)].map Std.Sat.Literal.negate ++ [] = K_init by
      simp [K_init, Std.Sat.Literal.negate]]
    refine hpre db₁ s₁ trCl.negate ([.id uSf] ++ (addHints ++ [.id tSb])) ?_
    rw [List.singleton_append]
    refine rupOk_id_imp (L := uLits) (s₁ _ _ huSf) (nodup_termVar_normalize _) ?_ ?_
    · intro σ hσ hc; rw [holds_normalize, holds_impl] at hc
      have hallU := (holds_cSVars σ D uVar).mp
        (hc (by simp [lit_of hσ (v := uS) (b := true) (by simp)]))
      intro l hl; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
      simpa using hallU d (List.mem_range.mp hd)
    · let pairs := (List.range D).map fun d => (Hint.id (e.next + d), (tVar d, true))
      rw [show addHints = pairs.map (·.fst) by simp [pairs, addHints, List.map_map]]
      refine RupOk.imps (K₀ := uLits ++ (auxLits ++ K_init)) (rest := [.id tSb]) pairs
        (uLits ++ (auxLits ++ K_init)) (fun l hl => hl) ?_ ?_
      · intro x hx; obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hx
        have hd : d < D := List.mem_range.mp hd_mem
        refine ⟨_, hall d hd, nodup_termVar_normalize _, fun σ hσ hc => ?_⟩
        simpa using hdim d hd σ (consistent_append.mp hσ).right
          (lit_of hσ (List.mem_append_left _ (List.mem_map.mpr ⟨d, hd_mem, rfl⟩))) hc
      · refine rupOk_id_conflict (s₁ _ _ htSb) (nodup_termVar_normalize _) fun σ hσ hc => ?_
        rw [holds_normalize, holds_impl_neg_negate] at hc
        have h1 := hc ((holds_cSVars σ D tVar).mpr fun d hd =>
          lit_of hσ (List.mem_append_left _ (List.mem_map.mpr
            ⟨(Hint.id (e.next + d), (tVar d, true)),
              List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩, rfl⟩)))
        have h2 := lit_of hσ (v := tS) (b := false) (by simp [K_init])
        simp [h1] at h2
  obtain ⟨h₂, s₂⟩ := R.rup h₁ hr fun v hv => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv
    simp only [ProofLog.push, Nat.add_zero, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    rcases hl with rfl | rfl | rfl <;> assumption
  have heq : (e.push ((List.range D).map fun d =>
      .step (.pol [.id (uFwd d), .id (tBwd d), .add])) D 0).push
      [.step (.rup trCl ((.neg :: preHints) ++ [.id uSf] ++ addHints ++ [.id tSb]))] 1 0 =
      e.push (dTrSteps D uFwd tBwd uSf tSb trCl preHints e) (D + 1) 0 := by rw [push_push]; rfl
  rw [heq] at h₂
  exact ⟨_, h₂, s₁.trans s₂,
    by simpa [ProofLog.push] using (lookup_cons _ _ _ _).trans (ite_eq_left rfl)⟩

theorem rup_alo0_gen (ante : List (Literal ℕ)) (D uS uSb : ℕ) (uVar uBwd : ℕ → ℕ)
    (cDim0 : ℕ → PBConstr) {db : List (ℕ × PBConstr)}
    (hbw : ∀ d < D, lookup db (uBwd d) = some (impl [(uVar d, false)] (cDim0 d).negate).normalize)
    (hsb : lookup db uSb = some (impl [(uS, false)] (cSVars D uVar).negate).normalize)
    (hz : ∀ d < D, ∀ σ, (cDim0 d).Holds σ) :
    rup db (clause (ante.map Std.Sat.Literal.negate ++ [(uS, true)]))
      (.neg :: (((List.range D).map fun d => Hint.id (uBwd d)) ++ [.id uSb])) = true := by
  refine rup_clause ?_
  rw [show (ante.map Std.Sat.Literal.negate ++ [(uS, true)]).map Std.Sat.Literal.negate ++ [] =
    ante ++ [(uS, false)] by rw [List.map_append, negate_map_negate]; simp [Std.Sat.Literal.negate]]
  let pairs := (List.range D).map fun d => (Hint.id (uBwd d), (uVar d, true))
  rw [show ((List.range D).map fun d => Hint.id (uBwd d)) = pairs.map (·.fst) by
    simp [pairs, List.map_map]]
  refine RupOk.imps (K₀ := ante ++ [(uS, false)]) (rest := [.id uSb]) pairs
    (ante ++ [(uS, false)]) (fun l hl => hl) ?_ ?_
  · intro x hx; obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hx
    have hd : d < D := List.mem_range.mp hd_mem
    refine ⟨_, hbw d hd, nodup_termVar_normalize _, fun σ _ hc => ?_⟩
    rw [holds_normalize, holds_impl_neg_negate] at hc; simpa using hc (hz d hd σ)
  · refine rupOk_id_conflict hsb (nodup_termVar_normalize _) fun σ hσ hc => ?_
    rw [holds_normalize, holds_impl_neg_negate] at hc
    have h1 := hc ((holds_cSVars σ D uVar).mpr fun d hd =>
      lit_of hσ (List.mem_append_left _ (List.mem_map.mpr
        ⟨(Hint.id (uBwd d), (uVar d, true)),
          List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩, rfl⟩)))
    have h2 := lit_of hσ (v := uS) (b := false) (by simp)
    simp [h1] at h2

theorem polRupConj_spec {M : ℕ} (R : Runner M) (D uS sfId : ℕ) (zOf : ℕ → ℕ)
    {ops : List PolOp} {c : PBConstr} {clLits auxLits : List (Literal ℕ)} {preHints : List Hint}
    {e : ProofLog} {db : List (ℕ × PBConstr)} (h : R.Run e db)
    (hp : polEval db ops [] = some [c]) (hvc : ∀ v ∈ c.vars, v < e.var)
    (hnd : (c.terms.map termVar).Nodup)
    (hclVars : ∀ l ∈ clLits, l.fst < e.var) (huS_mem : (uS, false) ∈ clLits)
    (hsf : lookup db sfId = some (impl [(uS, true)] (cSVars D zOf)).normalize)
    (hpre : ∀ db', Sub db db' → ∀ neg rest,
      let K_init := clLits.map Std.Sat.Literal.negate ++ []
      RupOk db' neg rest (auxLits ++ K_init) → RupOk db' neg (preHints ++ rest) K_init)
    (hsem : ∀ σ, Consistent σ (auxLits ++ (clLits.map Std.Sat.Literal.negate ++ [])) →
      (∀ d < D, σ (zOf d) = true) → ¬ c.Holds σ) :
    ∃ db', R.Run (e.push [.step (.pol ops),
        .step (.rup (clause clLits) ((.neg :: preHints) ++ [.id sfId, .id e.next]))] 2 0) db' ∧
      Sub db db' ∧ lookup db' (e.next + 1) = some (clause clLits).normalize := by
  obtain ⟨h₁, s₁⟩ := R.pol h hp hvc
  have hr : rup ((e.next, c) :: db) (clause clLits)
      ((.neg :: preHints) ++ [.id sfId, .id e.next]) = true := by
    rw [List.cons_append]; refine rup_clause (hpre _ s₁ _ _ ?_)
    let zLits := (List.range D).map fun d => (zOf d, true)
    refine rupOk_id_imp (L := zLits) (s₁ _ _ hsf) (nodup_termVar_normalize _) ?_ ?_
    · intro σ hσ hc; rw [holds_normalize, holds_impl] at hc
      have huT : σ uS = true := lit_of hσ (List.mem_append_right _ (List.mem_append_left _
        (by simpa [Std.Sat.Literal.negate] using
          List.mem_map_of_mem (f := Std.Sat.Literal.negate) huS_mem)))
      have hall := (holds_cSVars σ D zOf).mp (hc (by simp [huT]))
      intro l hl; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
      simpa using hall d (List.mem_range.mp hd)
    · refine rupOk_id_conflict ((lookup_cons _ _ _ _).trans (ite_eq_left rfl)) hnd fun σ hσ hc =>
        hsem σ (consistent_append.mp hσ).right (fun d hd =>
          lit_of hσ (List.mem_append_left _ (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩))) hc
  obtain ⟨h₂, s₂⟩ := R.rup h₁ hr fun v hv => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv; exact hclVars l hl
  rw [push_push] at h₂
  exact ⟨_, h₂, s₁.trans s₂,
    by simpa [ProofLog.push] using (lookup_cons _ _ _ _).trans (ite_eq_left rfl)⟩

/-! ### Generic proof-emitting list combinators -/

/-- Map a proof-emitting step across a layer of nodes, threading the `ProofLog`. -/
@[expose] def transLayer {ν ω : Type} (stepOut : ProofLog → ν → ProofLog × ω) :
    ProofLog → List ν → ProofLog × List ω
  | e, [] => (e, [])
  | e, u :: us =>
    let r := stepOut e u
    let q := transLayer stepOut r.fst us
    (q.fst, r.snd :: q.snd)

theorem transLayer_spec {M : ℕ} (R : Runner M) {ν ω : Type} (outNode : ω → ν)
    (NodeP : List (ℕ × PBConstr) → ℕ → ν → Prop)
    (hNodeMono : ∀ {db db' V V' u}, NodeP db V u → Sub db db' → V ≤ V' → NodeP db' V' u)
    (OutP : List (ℕ × PBConstr) → ℕ → ω → Prop)
    (hOutMono : ∀ {db db' V V' o}, OutP db V o → Sub db db' → V ≤ V' → OutP db' V' o)
    (stepOut : ProofLog → ν → ProofLog × ω)
    (hStep : ∀ e db u, R.Run e db → NodeP db e.var u →
      ∃ db', R.Run (stepOut e u).fst db' ∧ Sub db db' ∧ outNode (stepOut e u).snd = u ∧
        OutP db' (stepOut e u).fst.var (stepOut e u).snd ∧ (stepOut e u).fst.var = e.var) :
    ∀ (L : List ν) (e : ProofLog) (db : List (ℕ × PBConstr)), R.Run e db →
      (∀ u ∈ L, NodeP db e.var u) →
      ∃ db', R.Run (transLayer stepOut e L).fst db' ∧ Sub db db' ∧
        (transLayer stepOut e L).snd.map outNode = L ∧
        (∀ o ∈ (transLayer stepOut e L).snd, OutP db' (transLayer stepOut e L).fst.var o) ∧
        (transLayer stepOut e L).fst.var = e.var
  | [], e, db, h, _ => ⟨db, h, Sub.refl _, rfl, by simp [transLayer], rfl⟩
  | u :: L, e, db, h, hL => by
    obtain ⟨db₁, h₁, s₁, hu₁, hok₁, hv₁⟩ := hStep e db u h (hL u List.mem_cons_self)
    obtain ⟨db', h', s', hmap, hall, hv⟩ := transLayer_spec R outNode NodeP hNodeMono OutP
      hOutMono stepOut hStep L _ db₁ h₁
      fun v hv' => by rw [hv₁]; exact hNodeMono (hL v (List.mem_cons_of_mem _ hv')) s₁ le_rfl
    refine ⟨db', h', s₁.trans s', by simp [transLayer, hmap, hu₁], ?_,
      by simp [transLayer, hv, hv₁]⟩
    simp only [transLayer, List.mem_cons]
    rintro o (rfl | ho); exacts [hOutMono hok₁ s' (by rw [hv, hv₁]), hall o ho]

/-- Map a list-producing proof-emitting step across inputs and concatenate emitted outputs. -/
@[expose] def flatTransLayer {α β : Type} (step : ProofLog → α → ProofLog × List β) :
    ProofLog → List α → ProofLog × List β
  | e, [] => (e, [])
  | e, a :: as =>
    let q := step e a
    let q' := flatTransLayer step q.fst as
    (q'.fst, q.snd ++ q'.snd)

theorem flatTransLayer_spec {M : ℕ} (R : Runner M) {α β : Type}
    (ElemP : List (ℕ × PBConstr) → ℕ → α → Prop)
    (hEMono : ∀ {db db' V V' a}, ElemP db V a → Sub db db' → V ≤ V' → ElemP db' V' a)
    (OutP : List (ℕ × PBConstr) → β → Prop)
    (hOMono : ∀ {db db' y}, OutP db y → Sub db db' → OutP db' y)
    (CovP : α → List β → Prop)
    (hCovSub : ∀ {a ys zs}, CovP a ys → (∀ y ∈ ys, y ∈ zs) → CovP a zs)
    (step : ProofLog → α → ProofLog × List β)
    (hStep : ∀ e db a, R.Run e db → ElemP db e.var a →
      ∃ db', R.Run (step e a).fst db' ∧ Sub db db' ∧
        (∀ y ∈ (step e a).snd, OutP db' y) ∧ CovP a (step e a).snd ∧ (step e a).fst.var = e.var) :
    ∀ (as : List α) (e : ProofLog) (db : List (ℕ × PBConstr)), R.Run e db →
      (∀ a ∈ as, ElemP db e.var a) →
      ∃ db', R.Run (flatTransLayer step e as).fst db' ∧ Sub db db' ∧
        (∀ y ∈ (flatTransLayer step e as).snd, OutP db' y) ∧
        (∀ a ∈ as, CovP a (flatTransLayer step e as).snd) ∧
        (flatTransLayer step e as).fst.var = e.var
  | [], e, db, h, _ => ⟨db, h, Sub.refl _, by simp [flatTransLayer], by simp, rfl⟩
  | a :: as, e, db, h, has => by
    obtain ⟨db₁, h₁, s₁, hout₁, hcov₁, hv₁⟩ := hStep e db a h (has a List.mem_cons_self)
    obtain ⟨db', h', s', hout, hcov, hv⟩ := flatTransLayer_spec R ElemP hEMono OutP hOMono CovP
      hCovSub step hStep as _ db₁ h₁
      fun a' ha' => by rw [hv₁]; exact hEMono (has a' (List.mem_cons_of_mem _ ha')) s₁ le_rfl
    refine ⟨db', h', s₁.trans s', ?_, ?_, by simp only [flatTransLayer]; exact hv.trans hv₁⟩
    · simp only [flatTransLayer, List.mem_append]
      rintro y (hy | hy); exacts [hOMono (hout₁ y hy) s', hout y hy]
    · simp only [flatTransLayer, List.mem_cons]
      rintro a' (rfl | ha')
      · exact hCovSub hcov₁ fun y hy => List.mem_append_left _ hy
      · exact hCovSub (hcov a' ha') fun y hy => List.mem_append_right _ hy

/-- Emit proof steps and outputs only on list elements satisfying `keep`. -/
@[expose] def emitFilter {α β : Type} (keep : α → Bool) (step : ProofLog → α → ProofLog × β) :
    ProofLog → List α → ProofLog × List β
  | e, [] => (e, [])
  | e, a :: as =>
    if keep a then
      let s := step e a
      let r := emitFilter keep step s.fst as
      (r.fst, s.snd :: r.snd)
    else emitFilter keep step e as

private theorem emitFilter_spec {M : ℕ} (R : Runner M) {α β : Type} (keep : α → Bool)
    (step : ProofLog → α → ProofLog × β) (ElemOk : α → List (ℕ × PBConstr) → ℕ → Prop)
    (hEMono : ∀ {a db db' V V'}, ElemOk a db V → Sub db db' → V ≤ V' → ElemOk a db' V')
    (OutOk : α → List (ℕ × PBConstr) → β → Prop)
    (hOMono : ∀ {a db db' y}, OutOk a db y → Sub db db' → OutOk a db' y)
    (hStep : ∀ {a e db}, R.Run e db → ElemOk a db e.var → keep a = true →
      ∃ db', R.Run (step e a).fst db' ∧ Sub db db' ∧ OutOk a db' (step e a).snd ∧
        (step e a).fst.var = e.var) :
    ∀ (as : List α) (e : ProofLog) (db : List (ℕ × PBConstr)), R.Run e db →
      (∀ a ∈ as, ElemOk a db e.var) →
      ∃ db', R.Run (emitFilter keep step e as).fst db' ∧ Sub db db' ∧
        (∀ y ∈ (emitFilter keep step e as).snd, ∃ a ∈ as, keep a = true ∧ OutOk a db' y) ∧
        (∀ a ∈ as, keep a = true → ∃ y ∈ (emitFilter keep step e as).snd, OutOk a db' y) ∧
        (emitFilter keep step e as).fst.var = e.var
  | [], e, db, h, _ => ⟨db, h, Sub.refl _, by simp [emitFilter], by simp, rfl⟩
  | a :: as, e, db, h, has => by
    by_cases hk : keep a = true
    · obtain ⟨db₁, h₁, s₁, hout₁, hv₁⟩ := hStep h (has a List.mem_cons_self) hk
      obtain ⟨db', h', s', hys, hcov, hv⟩ := emitFilter_spec R keep step ElemOk hEMono OutOk
        hOMono hStep as _ db₁ h₁
        fun a' ha' => by rw [hv₁]; exact hEMono (has a' (List.mem_cons_of_mem _ ha')) s₁ le_rfl
      simp only [emitFilter, hk, ↓reduceIte]
      refine ⟨db', h', s₁.trans s', ?_, ?_, hv.trans hv₁⟩
      · intro y hy; rcases List.mem_cons.mp hy with hy | hy
        · subst hy; exact ⟨a, List.mem_cons_self, hk, hOMono hout₁ s'⟩
        · obtain ⟨a', ha', hk', hok⟩ := hys y hy
          exact ⟨a', List.mem_cons_of_mem _ ha', hk', hok⟩
      · intro a' ha' hk'; rcases List.mem_cons.mp ha' with rfl | ha'
        · exact ⟨(step e a').snd, List.mem_cons_self, hOMono hout₁ s'⟩
        · obtain ⟨y, hy, hok⟩ := hcov a' ha' hk'; exact ⟨y, List.mem_cons_of_mem _ hy, hok⟩
    · have hkF : keep a = false := by simpa using hk
      obtain ⟨db', h', s', hys, hcov, hv⟩ := emitFilter_spec R keep step ElemOk hEMono OutOk
        hOMono hStep as e db h fun a' ha' => has a' (List.mem_cons_of_mem _ ha')
      simp only [emitFilter, hkF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨db', h', s', fun y hy => ?_, fun a' ha' hk' => ?_, hv⟩
      · obtain ⟨a', ha', hk', hok⟩ := hys y hy
        exact ⟨a', List.mem_cons_of_mem _ ha', hk', hok⟩
      · rcases List.mem_cons.mp ha' with rfl | ha'; exacts [absurd hk' hk, hcov a' ha' hk']

/-- Emit a single `rup` step and tagged output for each list element satisfying `keep`. -/
@[expose] def emitRupFilter {α β : Type} (keep : α → Bool) (cl : α → PBConstr)
    (hints : α → List Hint) (mkOut : α → ℕ → β) : ProofLog → List α → ProofLog × List β :=
  emitFilter keep fun e a => (e.push [.step (.rup (cl a) (hints a))] 1 0, mkOut a e.next)

theorem emitRupFilter_spec {M : ℕ} (R : Runner M) {α β : Type}
    (keep : α → Bool) (cl : α → PBConstr) (hints : α → List Hint) (mkOut : α → ℕ → β)
    (ElemOk : α → List (ℕ × PBConstr) → ℕ → Prop)
    (hEMono : ∀ {a db db' V V'}, ElemOk a db V → Sub db db' → V ≤ V' → ElemOk a db' V')
    (hStep : ∀ {a e db}, R.Run e db → ElemOk a db e.var → keep a = true →
      rup db (cl a) (hints a) = true ∧ ∀ v ∈ (cl a).vars, v < e.var)
    (as : List α) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : R.Run e db)
    (has : ∀ a ∈ as, ElemOk a db e.var) :
    ∃ db', R.Run (emitRupFilter keep cl hints mkOut e as).fst db' ∧ Sub db db' ∧
      (∀ y ∈ (emitRupFilter keep cl hints mkOut e as).snd, ∃ a ∈ as, keep a = true ∧
        ∃ cid, y = mkOut a cid ∧ lookup db' cid = some (cl a).normalize) ∧
      (∀ a ∈ as, keep a = true →
        ∃ cid, mkOut a cid ∈ (emitRupFilter keep cl hints mkOut e as).snd) ∧
      (emitRupFilter keep cl hints mkOut e as).fst.var = e.var := by
  obtain ⟨db', h', s', hys, hcov, hv⟩ := emitFilter_spec R keep
    (fun e a => (e.push [.step (.rup (cl a) (hints a))] 1 0, mkOut a e.next)) ElemOk hEMono
    (fun a db₁ y => ∃ cid, y = mkOut a cid ∧ lookup db₁ cid = some (cl a).normalize)
    (fun ⟨cid, hy, hlk⟩ hs => ⟨cid, hy, hs _ _ hlk⟩)
    (fun h₁ ha hk => by
      obtain ⟨hr, hvars⟩ := hStep h₁ ha hk; obtain ⟨h₂, s₂⟩ := R.rup h₁ hr hvars
      exact ⟨_, h₂, s₂, ⟨_, rfl, (lookup_cons _ _ _ _).trans (ite_eq_left rfl)⟩,
        by simp [ProofLog.push]⟩)
    as e db h has
  exact ⟨db', h', s', hys, fun a ha hk =>
    let ⟨_, hy, cid, heq, _⟩ := hcov a ha hk; ⟨cid, heq ▸ hy⟩, hv⟩

/-! ### Structural diagram operations, `D`-dimensional concrete records, and forward sweep -/

/-- Structural accessors and constructors for nodes, transitions, outgoing bundles, and layers. -/
structure LayerOps (κ ν τ ω Λ : Type) where
  /-- Default placeholder node returned on out-of-bounds or missing lookups. -/
  noNode : ν
  /-- Underlying `(weight, profit)` state of a node. -/
  stOf : ν → ℕ × ℕ
  /-- Combined state indicator variable of a node. -/
  sOf : ν → ℕ
  /-- Item choice value labeling a transition. -/
  trVal : τ → κ
  /-- Target node of a transition. -/
  trTgt : τ → ν
  /-- Database constraint ID certifying a transition implication. -/
  trId : τ → ℕ
  /-- Source node of an outgoing transition bundle. -/
  outNode : ω → ν
  /-- Kept outgoing transitions from `outNode`. -/
  outTr : ω → List τ
  /-- Database constraint ID of the outgoing successor disjunction clause. -/
  outSucc : ω → ℕ
  /-- Construct a layer record from index, nodes, outgoing bundles, and ALO constraint ID. -/
  mkLayerRec : ℕ → List ν → List ω → ℕ → Λ
  /-- Layer index of a layer record. -/
  layIdx : Λ → ℕ
  /-- Nodes belonging to a layer record. -/
  layNodes : Λ → List ν
  /-- Outgoing transition bundles of a layer record. -/
  layOuts : Λ → List ω
  /-- Database constraint ID of the layer's at-least-one clause. -/
  layAlo : Λ → ℕ

/-- Constructor/projection laws for `LayerOps.mkLayerRec`. -/
@[expose] def LayerOpsOk {κ ν τ ω Λ : Type} (G : LayerOps κ ν τ ω Λ) : Prop :=
  ∀ i L outs alo,
    G.layIdx (G.mkLayerRec i L outs alo) = i ∧ G.layNodes (G.mkLayerRec i L outs alo) = L ∧
    G.layOuts (G.mkLayerRec i L outs alo) = outs ∧ G.layAlo (G.mkLayerRec i L outs alo) = alo

/-- Concrete `D`-dimensional node record storing `(w, p)` state, base variable `v`, and ID `c`. -/
structure DNode where
  /-- Dynamic-programming `(weight, profit)` state of the node. -/
  st : ℕ × ℕ
  /-- Base extension variable index allocated for the node's `D + 1` reifications. -/
  v : ℕ
  /-- Base constraint ID preceding the node's `4 * (D + 1)` reification steps. -/
  c : ℕ

/-- Extension variable `u.v + d` for dimension `d` of node `u`. -/
@[expose] def DNode.z (u : DNode) (d : ℕ) : ℕ := u.v + d
/-- Constraint ID of the forward reification implication for dimension `d` of `u`. -/
@[expose] def DNode.fwd (u : DNode) (d : ℕ) : ℕ := u.c + 4 * d + 1
/-- Constraint ID of the backward reification implication for dimension `d` of `u`. -/
@[expose] def DNode.bwd (u : DNode) (d : ℕ) : ℕ := u.c + 4 * d + 3
/-- Combined state indicator variable `u.v + D` of a `D`-dimensional node `u`. -/
@[expose] def DNode.sVar (D : ℕ) (u : DNode) : ℕ := u.v + D
/-- Default placeholder `DNode`. -/
@[expose] def noDNode : DNode := ⟨(0, 0), 0, 0⟩

/-- Concrete transition record labeled by choice `val : κ` to target `DNode` `tgt` with ID `id`. -/
structure DTr (κ : Type) where
  /-- Item choice value labeling the transition. -/
  val : κ
  /-- Target node in the next layer. -/
  tgt : DNode
  /-- Database constraint ID of the transition clause. -/
  id : ℕ

/-- Outgoing transition bundle from a `DNode` `u`. -/
structure DOut (κ : Type) where
  /-- Source node of the outgoing bundle. -/
  u : DNode
  /-- Kept transitions leaving `u`. -/
  tr : List (DTr κ)
  /-- Database constraint ID of `u`'s successor disjunction clause. -/
  succ : ℕ

/-- Concrete layer record for `D`-dimensional decision diagrams over choice type `κ`. -/
structure DLayer (κ : Type) where
  /-- Layer index `i`. -/
  i : ℕ
  /-- Reified nodes of layer `i`. -/
  nodes : List DNode
  /-- Outgoing transition bundles from `nodes`. -/
  outs : List (DOut κ)
  /-- Database constraint ID of layer `i`'s at-least-one clause. -/
  alo : ℕ

/-- Canonical `LayerOps` instance for `D`-dimensional `DNode`/`DTr`/`DOut`/`DLayer` records. -/
@[expose] def dLayerOps (κ : Type) (D : ℕ) : LayerOps κ DNode (DTr κ) (DOut κ) (DLayer κ) :=
  ⟨noDNode, DNode.st, DNode.sVar D, DTr.val, DTr.tgt, DTr.id, DOut.u, DOut.tr, DOut.succ,
    DLayer.mk, DLayer.i, DLayer.nodes, DLayer.outs, DLayer.alo⟩

theorem dLayerOps_ok (κ : Type) (D : ℕ) : LayerOpsOk (dLayerOps κ D) :=
  fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- Reify a list of `(w, p)` states into `D`-dimensional `DNode` records. -/
@[expose] def mkDLayer (D : ℕ) (cDim : (ℕ × ℕ) → ℕ → PBConstr) :
    ProofLog → List (ℕ × ℕ) → ProofLog × List DNode
  | e, [] => (e, [])
  | e, st :: sts =>
    let u : DNode := ⟨st, e.var, e.next⟩
    let r := mkDLayer D cDim (e.push (nodeStepsGen D (cDim st) e.var) (4 * (D + 1)) (D + 1)) sts
    (r.fst, u :: r.snd)

/-- Well-formedness and database lookup invariant for a reified `D`-dimensional `DNode`. -/
structure DNodeOk (M D : ℕ) (Bnd : (ℕ × ℕ) → Prop) (cDim : (ℕ × ℕ) → ℕ → PBConstr)
    (db : List (ℕ × PBConstr)) (V : ℕ) (u : DNode) : Prop where
  /-- Node state satisfies the layer state bound `Bnd`. -/
  bnd : Bnd u.st
  /-- Node base variable lies at or above the formula-variable cutoff `M`. -/
  nv : M ≤ u.v
  /-- All `D + 1` extension variables of `u` lie below `V`. -/
  lt : u.v + D < V
  /-- Forward reification constraints for all `d < D` are present in `db`. -/
  fw : ∀ d < D, lookup db (u.fwd d) = some (impl [(u.z d, true)] (cDim u.st d)).normalize
  /-- Backward reification constraints for all `d < D` are present in `db`. -/
  bw : ∀ d < D, lookup db (u.bwd d) = some (impl [(u.z d, false)] (cDim u.st d).negate).normalize
  /-- Forward state conjunction implication is present in `db`. -/
  sf : lookup db (u.fwd D) = some (impl [(u.sVar D, true)] (cSGen D u.v)).normalize
  /-- Backward state conjunction implication is present in `db`. -/
  sb : lookup db (u.bwd D) = some (impl [(u.sVar D, false)] (cSGen D u.v).negate).normalize

theorem DNodeOk.mono {M D : ℕ} {Bnd : (ℕ × ℕ) → Prop} {cDim : (ℕ × ℕ) → ℕ → PBConstr}
    {db db' : List (ℕ × PBConstr)} {V V' : ℕ} {u : DNode}
    (h : DNodeOk M D Bnd cDim db V u) (hs : Sub db db') (hV : V ≤ V') :
    DNodeOk M D Bnd cDim db' V' u :=
  ⟨h.bnd, h.nv, by have := h.lt; omega, fun d hd => hs _ _ (h.fw d hd),
    fun d hd => hs _ _ (h.bw d hd), hs _ _ h.sf, hs _ _ h.sb⟩

theorem mkDLayer_spec {M : ℕ} (R : Runner M) (hR : ReifyLaw R) (D : ℕ) (Bnd : (ℕ × ℕ) → Prop)
    (cDim : (ℕ × ℕ) → ℕ → PBConstr)
    (hcDim : ∀ st, Bnd st → ∀ d < D, (∀ x ∈ (cDim st d).vars, x < M) ∧ ∃ σ, (cDim st d).Holds σ) :
    ∀ (sts : List (ℕ × ℕ)) (e : ProofLog) (db : List (ℕ × PBConstr)), R.Run e db →
      (∀ st ∈ sts, Bnd st) →
      ∃ db', R.Run (mkDLayer D cDim e sts).fst db' ∧ Sub db db' ∧
        (mkDLayer D cDim e sts).snd.map DNode.st = sts ∧
        (∀ u ∈ (mkDLayer D cDim e sts).snd,
          DNodeOk M D Bnd cDim db' (mkDLayer D cDim e sts).fst.var u) ∧
        e.var ≤ (mkDLayer D cDim e sts).fst.var ∧ e.next ≤ (mkDLayer D cDim e sts).fst.next
  | [], e, db, h, _ => ⟨db, h, Sub.refl _, rfl, by simp [mkDLayer], by simp [mkDLayer],
      by simp [mkDLayer]⟩
  | st :: sts, e, db, h, hsts => by
    have hb := hsts st List.mem_cons_self
    have hM := R.var_ge h
    obtain ⟨db₁, h₁, s₁, hfb, fS, bS⟩ := reifyNodeGen_spec R hR D (cDim st) h fun d hd => by
      obtain ⟨hv, hsat⟩ := hcDim st hb d hd; exact ⟨fun x hx => by have := hv x hx; omega, hsat⟩
    obtain ⟨db', hr, hs, hmap, hok, hv, hnx⟩ := mkDLayer_spec R hR D Bnd cDim hcDim sts _ db₁ h₁
      fun s hs' => hsts s (List.mem_cons_of_mem _ hs')
    refine ⟨db', hr, s₁.trans hs, by simp [mkDLayer, hmap], ?_,
      by simp only [mkDLayer]; exact le_trans (by simp [ProofLog.push]) hv,
      by simp only [mkDLayer]; exact le_trans (by simp [ProofLog.push]) hnx⟩
    simp only [mkDLayer, List.mem_cons]
    rintro u (rfl | hu)
    · have hv' : e.var + (D + 1) ≤ (mkDLayer D cDim
        (e.push (nodeStepsGen D (cDim st) e.var) (4 * (D + 1)) (D + 1)) sts).fst.var :=
        le_trans (by simp [ProofLog.push]) hv
      exact ⟨hb, hM, by dsimp only; omega, fun d hd => hs _ _ (hfb d hd).left,
        fun d hd => hs _ _ (hfb d hd).right, hs _ _ fS, hs _ _ bS⟩
    · exact hok u hu

/-- First node in `L` matching target state `st` under `pred`, or `noNode` if none matches. -/
@[expose] def findTgt {ν : Type} (noNode : ν) (stOf : ν → ℕ × ℕ)
    (pred : (ℕ × ℕ) → (ℕ × ℕ) → Bool) (L : List ν) (st : ℕ × ℕ) : ν :=
  (L.find? fun t => pred (stOf t) st).getD noNode

theorem findTgt_spec {ν : Type} (noNode : ν) (stOf : ν → ℕ × ℕ)
    (pred : (ℕ × ℕ) → (ℕ × ℕ) → Bool) {L : List ν} {st : ℕ × ℕ}
    (h : ∃ t ∈ L, pred (stOf t) st = true) :
    findTgt noNode stOf pred L st ∈ L ∧ pred (stOf (findTgt noNode stOf pred L st)) st = true := by
  obtain ⟨t, ht, hp⟩ := h
  rcases hf : L.find? (fun t => pred (stOf t) st) with _ | t'
  · exact absurd (List.find?_eq_none.mp hf t ht) (by simp [hp])
  · have hp' := List.find?_some hf
    simp only [findTgt, hf, Option.getD_some]
    exact ⟨List.mem_of_find?_eq_some hf, hp'⟩

/-- Target node of the outgoing transition labeled `b` in `o`, or `G.noNode` if absent. -/
@[expose] def findTrTgt {κ ν τ ω Λ : Type} [BEq κ] (G : LayerOps κ ν τ ω Λ) (o : ω) (b : κ) : ν :=
  (((G.outTr o).find? (fun x => G.trVal x == b)).map G.trTgt).getD G.noNode

/-- Constraint ID of the outgoing transition labeled `b` in `o`, or `0` if absent. -/
@[expose] def findTrTau {κ ν τ ω Λ : Type} [BEq κ] (G : LayerOps κ ν τ ω Λ) (o : ω) (b : κ) : ℕ :=
  (((G.outTr o).find? (fun x => G.trVal x == b)).map G.trId).getD 0

private theorem findTr_spec {κ ν τ ω Λ : Type} [BEq κ] [LawfulBEq κ] (G : LayerOps κ ν τ ω Λ)
    {o : ω} {b : κ} (hb : b ∈ (G.outTr o).map G.trVal) :
    ∃ x ∈ G.outTr o, G.trVal x = b ∧ findTrTgt G o b = G.trTgt x ∧ findTrTau G o b = G.trId x := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  rcases hf : (G.outTr o).find? (fun y => G.trVal y == G.trVal x) with _ | y
  · exact absurd (List.find?_eq_none.mp hf x hx) (by simp)
  · have heq := List.find?_some hf; simp only [beq_iff_eq] at heq
    exact ⟨y, List.mem_of_find?_eq_some hf, heq, by simp [findTrTgt, hf], by simp [findTrTau, hf]⟩

/-- Layer at-least-one clause `D ⇒ ⋁_{u ∈ L} S_u`. -/
@[expose] def aloClauseGen {ν : Type} (negD : List (Literal ℕ)) (sOf : ν → ℕ) (L : List ν) :
    PBConstr := clause (negD ++ L.map fun u => (sOf u, true))

theorem rupOk_alo_gen {ν : Type} (ante : List (Literal ℕ)) (sOf : ν → ℕ)
    {db : List (ℕ × PBConstr)} {neg : PBConstr} {k : ℕ} {hs : List Hint} {L : List ν}
    {K : List (Literal ℕ)}
    (halo : lookup db k = some (aloClauseGen (ante.map Std.Sat.Literal.negate) sOf L).normalize)
    (hD : ∀ l ∈ ante, l ∈ K) (hL : ∀ u ∈ L, (sOf u, false) ∈ K) : RupOk db neg (.id k :: hs) K :=
  rupOk_id_conflict halo (nodup_termVar_normalize _) fun σ hσ hc => by
    rw [holds_normalize, aloClauseGen, holds_clause] at hc
    obtain ⟨l, hl, hev⟩ := hc
    rcases List.mem_append.mp hl with hl | hl
    · simp [eval_map_negate (fun m hm => hσ m (hD m hm)) l hl] at hev
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl; simp [lit_of hσ (hL u hu)] at hev

/-- Emit `k` forward dynamic-programming layers with transitions and at-least-one clauses. -/
@[expose] def fwdLayers {κ ν τ ω Λ : Type} (G : LayerOps κ ν τ ω Λ) (negD : List (Literal ℕ))
    (nextStates : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ))
    (mkLayer : ℕ → ProofLog → List (ℕ × ℕ) → ProofLog × List ν)
    (trans : ℕ → List ν → ProofLog → List ν → ProofLog × List ω) :
    ℕ → ℕ → ProofLog → List ν → ℕ → List Λ → ProofLog × List Λ
  | 0, i, e, L, alo, recs => (e, G.mkLayerRec i L [] alo :: recs)
  | k + 1, i, e, L, alo, recs =>
    let r₁ := mkLayer (i + 1) e (nextStates i (L.map G.stOf))
    let r₂ := trans i r₁.snd r₁.fst L
    let e' := r₂.fst.push [.step (.rup (aloClauseGen negD G.sOf r₁.snd)
      (.neg :: r₂.snd.map (fun o => .id (G.outSucc o)) ++ [.id alo]))] 1 0
    fwdLayers G negD nextStates mkLayer trans k (i + 1) e' r₁.snd r₂.fst.next
      (G.mkLayerRec i L r₂.snd alo :: recs)

/-- Well-formedness invariant for a single forward layer record `r` at index `i`. -/
structure LayOkGen {κ ν τ ω Λ : Type} (G : LayerOps κ ν τ ω Λ) (negD : List (Literal ℕ))
    (layStates : ℕ → List (ℕ × ℕ)) (NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → ν → Prop)
    (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (r : Λ) : Prop where
  /-- Layer record index equals `i`. -/
  idx : G.layIdx r = i
  /-- States of `G.layNodes r` match `layStates i`. -/
  lay : (G.layNodes r).map G.stOf = layStates i
  /-- Every node of `r` satisfies `NodeOk i db V`. -/
  nodes : ∀ u ∈ G.layNodes r, NodeOk i db V u
  /-- Layer at-least-one constraint is stored at `G.layAlo r` in `db`. -/
  alo : lookup db (G.layAlo r) = some (aloClauseGen negD G.sOf (G.layNodes r)).normalize

theorem LayOkGen.mono {κ ν τ ω Λ : Type} {G : LayerOps κ ν τ ω Λ} {negD : List (Literal ℕ)}
    {layStates : ℕ → List (ℕ × ℕ)} {NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → ν → Prop}
    (hMono : ∀ {i db db' V V' u}, NodeOk i db V u → Sub db db' → V ≤ V' → NodeOk i db' V' u)
    {i : ℕ} {db db' : List (ℕ × PBConstr)} {V V' : ℕ} {r : Λ}
    (h : LayOkGen G negD layStates NodeOk i db V r) (hs : Sub db db') (hV : V ≤ V') :
    LayOkGen G negD layStates NodeOk i db' V' r :=
  ⟨h.idx, h.lay, fun u hu => hMono (h.nodes u hu) hs hV, hs _ _ h.alo⟩

/-- Well-formedness invariant for the reverse-ordered chain of completed forward layers. -/
@[expose] def ChainGen {κ ν τ ω Λ : Type} (G : LayerOps κ ν τ ω Λ) (negD : List (Literal ℕ))
    (layStates : ℕ → List (ℕ × ℕ)) (NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → ν → Prop)
    (OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List ν → ω → Prop)
    (db : List (ℕ × PBConstr)) (V : ℕ) : ℕ → List ν → List Λ → Prop
  | _, _, [] => True
  | j, L', r :: rs =>
    G.layIdx r + 1 = j ∧ LayOkGen G negD layStates NodeOk (G.layIdx r) db V r ∧
    (G.layOuts r).map G.outNode = G.layNodes r ∧
    (∀ o ∈ G.layOuts r, OutOk (G.layIdx r) db V L' o) ∧
    ChainGen G negD layStates NodeOk OutOk db V (G.layIdx r) (G.layNodes r) rs

theorem ChainGen.mono {κ ν τ ω Λ : Type} {G : LayerOps κ ν τ ω Λ} {negD : List (Literal ℕ)}
    {layStates : ℕ → List (ℕ × ℕ)} {NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → ν → Prop}
    {OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List ν → ω → Prop}
    (hNMono : ∀ {i db db' V V' u}, NodeOk i db V u → Sub db db' → V ≤ V' → NodeOk i db' V' u)
    (hOMono : ∀ {i db db' V V' L' o}, OutOk i db V L' o → Sub db db' → V ≤ V' → OutOk i db' V' L' o)
    {db db' : List (ℕ × PBConstr)} {V V' : ℕ} (hs : Sub db db') (hV : V ≤ V') :
    ∀ {j : ℕ} {L' : List ν} {rs : List Λ},
      ChainGen G negD layStates NodeOk OutOk db V j L' rs →
      ChainGen G negD layStates NodeOk OutOk db' V' j L' rs
  | _, _, [], _ => trivial
  | _, _, _ :: _, ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2.mono @hNMono hs hV, h3, fun o ho => hOMono (h4 o ho) hs hV,
      ChainGen.mono @hNMono @hOMono hs hV h5⟩

theorem fwdLayers_spec {M n : ℕ} (R : Runner M) {κ ν τ ω Λ : Type} (G : LayerOps κ ν τ ω Λ)
    (hG : LayerOpsOk G) (ante : List (Literal ℕ))
    (hAnteVars : ∀ l ∈ ante.map Std.Sat.Literal.negate, l.fst < M)
    (nextStates : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)) (layStates : ℕ → List (ℕ × ℕ))
    (hLaySucc : ∀ i, layStates (i + 1) = nextStates i (layStates i))
    (NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → ν → Prop)
    (hNMono : ∀ {i db db' V V' u}, NodeOk i db V u → Sub db db' → V ≤ V' → NodeOk i db' V' u)
    (hNodeSVar : ∀ {i db V u}, NodeOk i db V u → G.sOf u < V)
    (OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List ν → ω → Prop)
    (hOMono : ∀ {i db db' V V' L' o}, OutOk i db V L' o → Sub db db' → V ≤ V' →
      OutOk i db' V' L' o)
    (mkLayer : ℕ → ProofLog → List (ℕ × ℕ) → ProofLog × List ν)
    (hMkLayer : ∀ i ≤ n, ∀ e db, R.Run e db →
      ∃ db', R.Run (mkLayer i e (layStates i)).fst db' ∧ Sub db db' ∧
        (mkLayer i e (layStates i)).snd.map G.stOf = layStates i ∧
        (∀ u ∈ (mkLayer i e (layStates i)).snd,
          NodeOk i db' (mkLayer i e (layStates i)).fst.var u) ∧
        e.var ≤ (mkLayer i e (layStates i)).fst.var)
    (trans : ℕ → List ν → ProofLog → List ν → ProofLog × List ω)
    (hTrans : ∀ i < n, ∀ L L' e db, R.Run e db → L.map G.stOf = layStates i →
      L'.map G.stOf = layStates (i + 1) → (∀ u ∈ L, NodeOk i db e.var u) →
      (∀ t ∈ L', NodeOk (i + 1) db e.var t) →
      ∃ db', R.Run (trans i L' e L).fst db' ∧ Sub db db' ∧
        (trans i L' e L).snd.map G.outNode = L ∧
        (∀ o ∈ (trans i L' e L).snd, OutOk i db' (trans i L' e L).fst.var L' o) ∧
        (trans i L' e L).fst.var = e.var)
    (hSuccFalse : ∀ i < n, ∀ db V L' o, OutOk i db V L' o →
      ∃ c, lookup db (G.outSucc o) = some c ∧ (c.terms.map termVar).Nodup ∧
        ∀ σ K, (∀ l ∈ ante, l ∈ K) → (∀ t ∈ L', (G.sOf t, false) ∈ K) →
          Consistent σ K → c.Holds σ → σ (G.sOf (G.outNode o)) = false) :
    let negD := ante.map Std.Sat.Literal.negate
    ∀ (k i : ℕ) (e : ProofLog) (L : List ν) (alo : ℕ) (recs : List Λ) (db : List (ℕ × PBConstr)),
      i + k = n → R.Run e db →
      LayOkGen G negD layStates NodeOk i db e.var (G.mkLayerRec i L [] alo) →
      ChainGen G negD layStates NodeOk OutOk db e.var i L recs →
      recs.map G.layIdx = (List.range i).reverse →
      ∃ db', R.Run (fwdLayers G negD nextStates mkLayer trans k i e L alo recs).fst db' ∧
        Sub db db' ∧ ∃ rn rs,
          (fwdLayers G negD nextStates mkLayer trans k i e L alo recs).snd = rn :: rs ∧
          LayOkGen G negD layStates NodeOk n db'
            (fwdLayers G negD nextStates mkLayer trans k i e L alo recs).fst.var rn ∧
          ChainGen G negD layStates NodeOk OutOk db'
            (fwdLayers G negD nextStates mkLayer trans k i e L alo recs).fst.var n
            (G.layNodes rn) rs ∧ rs.map G.layIdx = (List.range n).reverse := by
  intro negD k
  induction k with
  | zero =>
    intro i e L alo recs db hk h hL hc hidx
    simp only [Nat.add_zero] at hk; subst hk
    exact ⟨db, h, Sub.refl _, _, recs, rfl, hL, by rw [(hG i L [] alo).right.left]; exact hc, hidx⟩
  | succ k ih =>
    intro i e L alo recs db hk h hL hc hidx
    have hi : i < n := by omega
    obtain ⟨_, gNodes, _, gAlo⟩ := hG i L [] alo
    have hLl : L.map G.stOf = layStates i := by rw [← gNodes]; exact hL.lay
    have hns_eq : nextStates i (L.map G.stOf) = layStates (i + 1) := by rw [hLl, ← hLaySucc i]
    obtain ⟨db₁, h₁, s₁, hmap₁, hok₁, hv₁⟩ := hMkLayer (i + 1) (by omega) e db h
    rw [← hns_eq] at h₁ hmap₁ hok₁ hv₁
    set r₁ := mkLayer (i + 1) e (nextStates i (L.map G.stOf))
    have hlay₁ : r₁.snd.map G.stOf = layStates (i + 1) := hmap₁.trans hns_eq
    obtain ⟨db₂, h₂, s₂, hmap₂, hok₂, hv₂⟩ := hTrans i hi L r₁.snd r₁.fst db₁ h₁ hLl hlay₁
      (fun u hu => hNMono (hL.nodes u (by rw [gNodes]; exact hu)) s₁ hv₁) hok₁
    set r₂ := trans i r₁.snd r₁.fst L
    have halo_prev : lookup db₂ alo = some (aloClauseGen negD G.sOf L).normalize :=
      s₂ _ _ (s₁ _ _ (by have ha := hL.alo; rwa [gAlo, gNodes] at ha))
    have hrup : rup db₂ (aloClauseGen negD G.sOf r₁.snd)
        (.neg :: r₂.snd.map (fun o => .id (G.outSucc o)) ++ [.id alo]) = true := by
      refine rup_clause ?_
      rw [show (negD ++ r₁.snd.map fun u => (G.sOf u, true)).map Std.Sat.Literal.negate ++ [] =
          ante ++ r₁.snd.map fun u => (G.sOf u, false) by
        rw [List.map_append, negate_map_negate]
        simp [List.map_map, Function.comp_def, Std.Sat.Literal.negate]]
      let K₀ := ante ++ r₁.snd.map fun u => (G.sOf u, false)
      let pairs := r₂.snd.map fun o => (Hint.id (G.outSucc o), (G.sOf (G.outNode o), false))
      rw [show (r₂.snd.map fun o => Hint.id (G.outSucc o)) = pairs.map (·.fst) by
        simp [pairs, List.map_map]]
      refine RupOk.imps (K₀ := K₀) (rest := [.id alo]) pairs K₀ (fun l hl => hl) ?_ ?_
      · intro x hx; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
        obtain ⟨c, hc_lk, hnd, hsem⟩ := hSuccFalse i hi db₂ r₂.fst.var r₁.snd o (hok₂ o ho)
        refine ⟨c, hc_lk, hnd, fun σ hσ hc' => ?_⟩
        simp [hsem σ K₀ (fun l hl => List.mem_append_left _ hl)
          (fun t ht => List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) hσ hc']
      · refine rupOk_alo_gen ante G.sOf halo_prev (fun m hm => by simp [K₀, hm]) fun u hu => ?_
        rw [← hmap₂] at hu; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hu
        exact List.mem_append_left _ (List.mem_map.mpr
          ⟨(Hint.id (G.outSucc o), (G.sOf (G.outNode o), false)),
            List.mem_map.mpr ⟨o, ho, rfl⟩, rfl⟩)
    obtain ⟨h₃, s₃⟩ := R.rup h₂ hrup fun v hv => by
      obtain ⟨l, hl, rfl⟩ := vars_clause hv
      rcases List.mem_append.mp hl with hl | hl
      · have := hAnteVars l hl; have := R.var_ge h₂; omega
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl; rw [hv₂]; exact hNodeSVar (hok₁ t ht)
    have hV : r₁.fst.var ≤ (r₂.fst.push [.step (.rup (aloClauseGen negD G.sOf r₁.snd)
        (.neg :: r₂.snd.map (fun o => .id (G.outSucc o)) ++ [.id alo]))] 1 0).var := by
      simp [ProofLog.push, hv₂]
    have hs := s₁.trans (s₂.trans s₃)
    obtain ⟨gIdx', gNodes', -, gAlo'⟩ := hG (i + 1) r₁.snd [] r₂.fst.next
    obtain ⟨gIdxR, gNodesR, gOutsR, gAloR⟩ := hG i L r₂.snd alo
    let e₃ := r₂.fst.push [.step (.rup (aloClauseGen negD G.sOf r₁.snd)
      (.neg :: r₂.snd.map (fun o => .id (G.outSucc o)) ++ [.id alo]))] 1 0
    let db₃ := (r₂.fst.next, (aloClauseGen negD G.sOf r₁.snd).normalize) :: db₂
    have hChainNext : ChainGen G negD layStates NodeOk OutOk db₃ e₃.var (i + 1) r₁.snd
        (G.mkLayerRec i L r₂.snd alo :: recs) :=
      ⟨by rw [gIdxR],
        by rw [gIdxR]; exact ⟨gIdxR, by rw [gNodesR]; exact hLl,
          fun u hu => hNMono (hL.nodes u (by rw [gNodes]; rw [gNodesR] at hu; exact hu))
            hs (le_trans hv₁ hV),
          by rw [gAloR, gNodesR]; exact s₃ _ _ halo_prev⟩,
        by rw [gOutsR, gNodesR]; exact hmap₂,
        fun o ho => by
          rw [gIdxR]
          exact hOMono (hok₂ o (by rw [gOutsR] at ho; exact ho)) s₃ (by rw [hv₂]; exact hV),
        by rw [gIdxR, gNodesR]; exact hc.mono @hNMono @hOMono hs (le_trans hv₁ hV)⟩
    obtain ⟨db', h', s', rest⟩ := ih (i + 1) e₃ r₁.snd r₂.fst.next
      (G.mkLayerRec i L r₂.snd alo :: recs) db₃ (by omega) h₃
      ⟨gIdx', by rw [gNodes']; exact hlay₁,
        fun u hu => hNMono (hok₁ u (by rw [gNodes'] at hu; exact hu)) (s₂.trans s₃) hV,
        by rw [gAlo', gNodes']; exact (lookup_cons _ _ _ _).trans (ite_eq_left rfl)⟩
      hChainNext (by simp [List.range_succ, gIdxR, hidx])
    exact ⟨db', h', hs.trans s', rest⟩

/-! ### Bundled backward refutation, RUP domain-removal, and exact DP completeness (`PropSpec`) -/

/-- Every `(S, cid)` pair in `dl` indexes `deadClause negD S` in `db`. -/
@[expose] def DeadOkGen (negD : List (Literal ℕ)) (db : List (ℕ × PBConstr))
    (dl : List (ℕ × ℕ)) : Prop := ∀ x ∈ dl, lookup db x.snd = some (deadClause negD x.fst).normalize

theorem DeadOkGen.mono {negD : List (Literal ℕ)} {db db' : List (ℕ × PBConstr)}
    {dl : List (ℕ × ℕ)} (h : DeadOkGen negD db dl) (hs : Sub db db') : DeadOkGen negD db' dl :=
  fun x hx => hs _ _ (h x hx)

/-- Refute every final-layer node whose state fails `finalOk`. -/
@[expose] def deadFinalGen {ν : Type} (stOf : ν → ℕ × ℕ) (sOf : ν → ℕ)
    (finalOk : (ℕ × ℕ) → Bool) (refuteNode : ProofLog → ν → ProofLog × ℕ) :
    ProofLog → List ν → ProofLog × List (ℕ × ℕ) :=
  emitFilter (fun t => !finalOk (stOf t)) fun e t =>
    let step := refuteNode e t; (step.fst, (sOf t, step.snd))

theorem deadFinalGen_spec {M : ℕ} (R : Runner M) {ν : Type} (stOf : ν → ℕ × ℕ) (sOf : ν → ℕ)
    (finalOk : (ℕ × ℕ) → Bool) (negD : List (Literal ℕ))
    (NodeP : List (ℕ × PBConstr) → ℕ → ν → Prop)
    (hNMono : ∀ {db db' V V' t}, NodeP db V t → Sub db db' → V ≤ V' → NodeP db' V' t)
    (refuteNode : ProofLog → ν → ProofLog × ℕ)
    (hRefute : ∀ e db t, R.Run e db → NodeP db e.var t → finalOk (stOf t) = false →
      ∃ db', R.Run (refuteNode e t).fst db' ∧ Sub db db' ∧
        lookup db' (refuteNode e t).snd = some (deadClause negD (sOf t)).normalize ∧
        (refuteNode e t).fst.var = e.var)
    (ts : List ν) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : R.Run e db)
    (hts : ∀ t ∈ ts, NodeP db e.var t) :
    ∃ db', R.Run (deadFinalGen stOf sOf finalOk refuteNode e ts).fst db' ∧ Sub db db' ∧
      DeadOkGen negD db' (deadFinalGen stOf sOf finalOk refuteNode e ts).snd ∧
      (∀ t ∈ ts, finalOk (stOf t) = false →
        ∃ k, (sOf t, k) ∈ (deadFinalGen stOf sOf finalOk refuteNode e ts).snd) ∧
      (deadFinalGen stOf sOf finalOk refuteNode e ts).fst.var = e.var := by
  obtain ⟨db', h', s', hys, hcov, hv⟩ := emitFilter_spec R (fun t => !finalOk (stOf t))
    (fun e t => let step := refuteNode e t; (step.fst, (sOf t, step.snd)))
    (fun t db₁ V₁ => NodeP db₁ V₁ t) (fun ht hs hV => hNMono ht hs hV)
    (fun t db₁ (y : ℕ × ℕ) =>
      y.fst = sOf t ∧ lookup db₁ y.snd = some (deadClause negD (sOf t)).normalize)
    (fun ⟨h1, h2⟩ hs => ⟨h1, hs _ _ h2⟩)
    (fun {t e₁ db₁} h₁ ht hk => by
      obtain ⟨db₂, h₂, s₂, hlk, hv₂⟩ := hRefute e₁ db₁ t h₁ ht (by simpa using hk)
      exact ⟨db₂, h₂, s₂, ⟨rfl, hlk⟩, hv₂⟩)
    ts e db h hts
  refine ⟨db', h', s', fun y hy => ?_, fun t ht hf => ?_, hv⟩
  · obtain ⟨t, _, _, h1, h2⟩ := hys y hy; rwa [h1]
  · obtain ⟨y, hy, h1, _⟩ := hcov t ht (by simp [hf]); exact ⟨y.snd, h1 ▸ hy⟩

/-- Per-layer record produced during the backward alive/dead sweep. -/
structure BackRec (Λ : Type) where
  /-- Forward layer record at this step. -/
  layer : Λ
  /-- Alive states in the successor layer `i + 1`. -/
  alive : List (ℕ × ℕ)
  /-- Pairs `(S, cid)` of dead successor-layer node variables and their refutation IDs. -/
  dead : List (ℕ × ℕ)

/-- Emitted domain-removal certificate entry for an unsupported `(item, val)` choice. -/
structure RemEntry (κ : Type) where
  /-- Item (layer) index `j`. -/
  item : ℕ
  /-- Unsupported choice value `b : κ` removed from item `j`'s domain. -/
  val : κ
  /-- Database constraint ID of the derived domain-removal clause. -/
  cid : ℕ

/-- Bundled exact dynamic-programming propagator specification over item-choice type `κ`. -/
structure PropSpec (κ ν τ ω Λ : Type) extends LayerOps κ ν τ ω Λ where
  /-- Number of items (layers) in the dynamic program. -/
  n : ℕ
  /-- Formula-variable cutoff below which problem literals reside. -/
  M : ℕ
  /-- Domain-assumption antecedent literals under which propagation runs. -/
  ante : List (Literal ℕ)
  /-- Active domain choices for item `i`. -/
  domVals : ℕ → List κ
  /-- Weight increment contributed by choice `b` at item `i`. -/
  stepW : ℕ → κ → ℕ
  /-- Profit-loss (or auxiliary cost) increment contributed by choice `b` at item `i`. -/
  stepP : ℕ → κ → ℕ
  /-- Predicate testing whether a final `(weight, profit)` state at layer `n` is feasible. -/
  finalOk : (ℕ × ℕ) → Bool
  /-- Literal negating the choice `x_i = b` in transition and domain-removal clauses. -/
  negChoiceLit : ℕ → κ → Literal ℕ

namespace PropSpec

section Core

variable {κ ν τ ω Λ : Type} (P : PropSpec κ ν τ ω Λ)

/-- Negated domain antecedent literals `P.ante.map Literal.negate`. -/
@[expose] def negD : List (Literal ℕ) := P.ante.map Std.Sat.Literal.negate
/-- Successor `(weight, profit)` state after choosing `b` for item `i`. -/
@[expose] def succSt (i : ℕ) (st : ℕ × ℕ) (b : κ) : ℕ × ℕ :=
  (st.fst + P.stepW i b, st.snd + P.stepP i b)
/-- Transition implication clause `S_u ∧ choice(i, b) ⇒ S_t`. -/
@[expose] def trClause (i : ℕ) (u : ν) (b : κ) (t : ν) : PBConstr :=
  clause [(P.sOf u, false), P.negChoiceLit i b, (P.sOf t, true)]
/-- Domain-removal clause `D ⇒ ¬choice(i, b)`. -/
@[expose] def remClause (i : ℕ) (b : κ) : PBConstr := clause (P.negD ++ [P.negChoiceLit i b])

/-- Backward-reachable states at layer `i` with `k` remaining steps. -/
@[expose] def aliveAt (lay : ℕ → List (ℕ × ℕ)) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, i => (lay i).filter P.finalOk
  | k + 1, i =>
    let A := aliveAt lay k (i + 1)
    (lay i).filter fun st => (P.domVals i).any fun b => P.succSt i st b ∈ A

/-- Backward-reachable states at layer `i` of the `P.n`-layer diagram. -/
@[expose] def alive (lay : ℕ → List (ℕ × ℕ)) (i : ℕ) : List (ℕ × ℕ) := P.aliveAt lay (P.n - i) i

private theorem alive_lt (lay : ℕ → List (ℕ × ℕ)) {i : ℕ} (hi : i < P.n) :
    P.alive lay i = (lay i).filter fun st =>
      (P.domVals i).any fun b => P.succSt i st b ∈ P.alive lay (i + 1) := by
  simp only [alive]; rw [show P.n - i = (P.n - (i + 1)) + 1 by omega]; rfl

private theorem alive_n (lay : ℕ → List (ℕ × ℕ)) :
    P.alive lay P.n = (lay P.n).filter P.finalOk := by
  simp [alive, aliveAt]

/-- Emit dead-node refutation clauses across layer `i` given alive successor states `A`. -/
@[expose] def deadLayer (i : ℕ) (A : List (ℕ × ℕ)) (dl : List (ℕ × ℕ)) :
    ProofLog → List ω → ProofLog × List (ℕ × ℕ) :=
  emitRupFilter (fun o => !((P.domVals i).any fun b => P.succSt i (P.stOf (P.outNode o)) b ∈ A))
    (fun o => deadClause P.negD (P.sOf (P.outNode o)))
    (fun o => .neg :: (P.outTr o).map (fun x => .id (plook dl (P.sOf (P.trTgt x)))) ++
      [.id (P.outSucc o)])
    (fun o cid => (P.sOf (P.outNode o), cid))

/-- Run the backward alive/dead refutation sweep across a reversed list of layers. -/
@[expose] def backAll :
    ProofLog → List (ℕ × ℕ) → List (ℕ × ℕ) → List Λ → ProofLog × List (BackRec Λ)
  | e, _, _, [] => (e, [])
  | e, A, dl, r :: rs =>
    let d := P.deadLayer (P.layIdx r) A dl e (P.layOuts r)
    let A' := ((P.layNodes r).map P.stOf).filter fun st =>
      (P.domVals (P.layIdx r)).any fun b => P.succSt (P.layIdx r) st b ∈ A
    let q := backAll d.fst A' d.snd rs
    (q.fst, ⟨r, A, dl⟩ :: q.snd)

/-- Exact-DP outgoing transition bundle invariant at layer `i` into successor nodes `L'`. -/
structure ExactOutOk (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (L' : List ν) (o : ω) : Prop where
  /-- Source node state variable lies below `V`. -/
  uS_lt : P.sOf (P.outNode o) < V
  /-- Emitted transitions cover `P.domVals i` in order. -/
  vals : (P.outTr o).map P.trVal = P.domVals i
  /-- Each transition points to an exact `P.succSt` node in `L'` with its clause in `db`. -/
  tr : ∀ x ∈ P.outTr o, P.trTgt x ∈ L' ∧
    P.stOf (P.trTgt x) = P.succSt i (P.stOf (P.outNode o)) (P.trVal x) ∧
    lookup db (P.trId x) = some (P.trClause i (P.outNode o) (P.trVal x) (P.trTgt x)).normalize
  /-- Outgoing successor disjunction clause refutes `P.outNode o` when all targets are false. -/
  succ : ∃ c, lookup db (P.outSucc o) = some c ∧ (c.terms.map termVar).Nodup ∧
    ∀ σ K, (∀ l ∈ P.ante, l ∈ K) → (∀ x ∈ P.outTr o, (P.sOf (P.trTgt x), false) ∈ K) →
      Consistent σ K → c.Holds σ → σ (P.sOf (P.outNode o)) = false

theorem ExactOutOk.mono {i : ℕ} {db db' : List (ℕ × PBConstr)} {V V' : ℕ} {L' : List ν} {o : ω}
    (h : P.ExactOutOk i db V L' o) (hs : Sub db db') (hV : V ≤ V') : P.ExactOutOk i db' V' L' o :=
  ⟨by have := h.uS_lt; omega, h.vals,
    fun x hx => ⟨(h.tr x hx).left, (h.tr x hx).right.left, hs _ _ (h.tr x hx).right.right⟩,
    let ⟨c, h1, h2, h3⟩ := h.succ; ⟨c, hs _ _ h1, h2, h3⟩⟩

private structure BackAt (lay : ℕ → List (ℕ × ℕ)) (db : List (ℕ × PBConstr)) (V : ℕ)
    (next : List ν) (x : BackRec Λ) : Prop where
  lt : P.layIdx x.layer < P.n
  layEq : (P.layNodes x.layer).map P.stOf = lay (P.layIdx x.layer)
  alo : lookup db (P.layAlo x.layer) =
    some (aloClauseGen P.negD P.sOf (P.layNodes x.layer)).normalize
  outs : (P.layOuts x.layer).map P.outNode = P.layNodes x.layer
  out : ∀ o ∈ P.layOuts x.layer, P.ExactOutOk (P.layIdx x.layer) db V next o
  aliveEq : x.alive = P.alive lay (P.layIdx x.layer + 1)
  deadOk : DeadOkGen P.negD db x.dead
  cover : ∀ t ∈ next, P.stOf t ∉ x.alive → ∃ k, (P.sOf t, k) ∈ x.dead

private theorem BackAt.mono {lay : ℕ → List (ℕ × ℕ)} {db db' : List (ℕ × PBConstr)} {V V' : ℕ}
    {next : List ν} {x : BackRec Λ} (h : P.BackAt lay db V next x) (hs : Sub db db')
    (hV : V ≤ V') : P.BackAt lay db' V' next x :=
  ⟨h.lt, h.layEq, hs _ _ h.alo, h.outs, fun o ho => (h.out o ho).mono P hs hV,
    h.aliveEq, h.deadOk.mono hs, h.cover⟩

private theorem backAll_spec (R : Runner P.M) (hAnteVars : ∀ l ∈ P.negD, l.fst < P.M)
    (lay : ℕ → List (ℕ × ℕ)) (NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → ν → Prop)
    (hNMono : ∀ {i db db' V V' u}, NodeOk i db V u → Sub db db' → V ≤ V' → NodeOk i db' V' u) :
    ∀ (rs : List Λ) (e : ProofLog) (A : List (ℕ × ℕ)) (dl : List (ℕ × ℕ)) (j : ℕ) (L' : List ν)
      (db : List (ℕ × PBConstr)), R.Run e db →
      ChainGen P.toLayerOps P.negD lay NodeOk P.ExactOutOk db e.var j L' rs → j ≤ P.n →
      A = P.alive lay j → DeadOkGen P.negD db dl →
      (∀ t ∈ L', P.stOf t ∉ A → ∃ k, (P.sOf t, k) ∈ dl) →
      ∃ db', R.Run (P.backAll e A dl rs).fst db' ∧ Sub db db' ∧
        (∀ x ∈ (P.backAll e A dl rs).snd, ∃ next, P.BackAt lay db' e.var next x) ∧
        (P.backAll e A dl rs).snd.map BackRec.layer = rs ∧ (P.backAll e A dl rs).fst.var = e.var
  | [], e, _, _, _, _, db, h, _, _, _, _, _ => ⟨db, h, Sub.refl _, by simp [backAll], rfl, rfl⟩
  | r :: rs, e, A, dl, j, L', db, h, ⟨hij, hlay, houts, hout, hc⟩, hj, hA, hdl, hcov => by
    let i := P.layIdx r
    have hi : i < P.n := by omega
    obtain ⟨db₁, h₁, s₁, hys₁, hcov₁, hv₁⟩ := emitRupFilter_spec R
      (fun o => !((P.domVals i).any fun b => P.succSt i (P.stOf (P.outNode o)) b ∈ A))
      (fun o => deadClause P.negD (P.sOf (P.outNode o)))
      (fun o => .neg :: (P.outTr o).map (fun x => .id (plook dl (P.sOf (P.trTgt x)))) ++
        [.id (P.outSucc o)])
      (fun o cid => (P.sOf (P.outNode o), cid))
      (fun o db₂ V₂ => P.ExactOutOk i db₂ V₂ L' o ∧ DeadOkGen P.negD db₂ dl)
      (fun ⟨ho, hd⟩ hs hV => ⟨ho.mono P hs hV, hd.mono hs⟩)
      (fun {o e₂ db₂} h₂ ⟨ho, hd⟩ hk => by
        have hany' :
            ((P.domVals i).any fun b => P.succSt i (P.stOf (P.outNode o)) b ∈ A) = false :=
          by simpa using hk
        refine ⟨?_, fun v hv => by
          obtain ⟨l, hl, rfl⟩ := vars_clause hv
          rcases List.mem_append.mp hl with hl | hl
          · have := hAnteVars l hl; have := R.var_ge h₂; omega
          · simp only [List.mem_singleton] at hl; subst hl; exact ho.uS_lt⟩
        refine rup_clause ?_
        have hneg := negate_deadClause_eq P.ante (P.sOf (P.outNode o)) true
        simp only [Bool.not_true] at hneg; rw [negD, hneg]
        let K₀ := P.ante ++ [(P.sOf (P.outNode o), true)]
        let pairs := (P.outTr o).map fun x =>
          (Hint.id (plook dl (P.sOf (P.trTgt x))), (P.sOf (P.trTgt x), false))
        rw [show ((P.outTr o).map fun x => Hint.id (plook dl (P.sOf (P.trTgt x)))) =
          pairs.map (·.fst) by simp [pairs, List.map_map]]
        refine RupOk.imps (K₀ := K₀) (rest := [.id (P.outSucc o)]) pairs K₀ (fun l hl => hl) ?_ ?_
        · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨htm, hts, -⟩ := ho.tr x hx
          have hmem := plook_mem (hcov _ htm fun hA' => by
            simp only [List.any_eq_false, decide_eq_true_eq] at hany'
            exact hany' _ (ho.vals ▸ List.mem_map_of_mem hx) (hts ▸ hA'))
          refine ⟨_, hd _ hmem, nodup_termVar_normalize _, fun σ hσ hc' => ?_⟩
          simp [holds_deadClause_false (consistent_append.mp hσ).left hc']
        · obtain ⟨cs, hcs_lk, hcs_nd, hcs_sem⟩ := ho.succ
          refine rupOk_id_conflict hcs_lk hcs_nd fun σ hσ hc' => ?_
          have hf := hcs_sem σ (pairs.map (·.snd) ++ K₀)
            (fun l hl => List.mem_append_right _ (List.mem_append_left _ hl))
            (fun x hx => List.mem_append_left _ (List.mem_map.mpr
              ⟨(Hint.id (plook dl (P.sOf (P.trTgt x))), (P.sOf (P.trTgt x), false)),
                List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)) hσ hc'
          exact Bool.noConfusion ((lit_of hσ (v := P.sOf (P.outNode o)) (b := true)
            (by simp [K₀])).symm.trans hf))
      (P.layOuts r) e db h fun o ho => ⟨hout o ho, hdl⟩
    set d := P.deadLayer i A dl e (P.layOuts r)
    change d.fst.var = e.var at hv₁
    have hd₁ : DeadOkGen P.negD db₁ d.snd := fun y hy => by
      obtain ⟨o, _, _, cid, rfl, hlk⟩ := hys₁ y hy; exact hlk
    obtain ⟨db', h', s', hall, hmap, hv⟩ := backAll_spec R hAnteVars lay NodeOk hNMono rs d.fst
      (((P.layNodes r).map P.stOf).filter fun st => (P.domVals i).any fun b => P.succSt i st b ∈ A)
      d.snd i (P.layNodes r) db₁ h₁
      (by
        rw [hv₁]
        exact hc.mono @hNMono (fun {_ _ _ _ _ _ _} ho hs hV => ho.mono P hs hV) s₁ le_rfl)
      (by omega) (by rw [P.alive_lt lay hi, hlay.lay, hA, hij]) hd₁ fun t ht hn => by
        rw [← houts] at ht; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ht
        have hst : P.stOf (P.outNode o) ∈ (P.layNodes r).map P.stOf := by
          rw [← houts]; exact List.mem_map.mpr ⟨P.outNode o, List.mem_map.mpr ⟨o, ho, rfl⟩, rfl⟩
        have hanyF :
            ((P.domVals i).any fun b => P.succSt i (P.stOf (P.outNode o)) b ∈ A) = false := by
          simp only [List.any_eq_false, decide_eq_true_eq]
          simpa [List.mem_filter, hst] using hn
        exact hcov₁ o ho (by simp [hanyF])
    refine ⟨db', h', s₁.trans s', ?_,
      by simp only [backAll, List.map_cons, List.cons.injEq, true_and]; exact hmap,
      by simp only [backAll]; exact hv.trans hv₁⟩
    simp only [backAll, List.mem_cons]
    rintro x (rfl | hx)
    · exact ⟨L', hi, hlay.lay, (s₁.trans s') _ _ hlay.alo, houts,
        fun o ho => (hout o ho).mono P (s₁.trans s') le_rfl,
        by rw [hA, hij], hdl.mono (s₁.trans s'), hcov⟩
    · obtain ⟨nx, hnx⟩ := hall x hx; rw [hv₁] at hnx; exact ⟨nx, hnx⟩

end Core

section Removals

variable {κ ν τ ω Λ : Type} [BEq κ] (P : PropSpec κ ν τ ω Λ)

/-- Emit RUP domain-removal clauses for unsupported choices at a single layer. -/
@[expose] def remLayer (remClauseFn : ℕ → κ → PBConstr) (x : BackRec Λ) :
    ProofLog → List κ → ProofLog × List (RemEntry κ) :=
  let i := P.layIdx x.layer
  emitRupFilter
    (fun b => (P.layOuts x.layer).all fun o => P.succSt i (P.stOf (P.outNode o)) b ∉ x.alive)
    (remClauseFn i)
    (fun b => .neg :: (P.layOuts x.layer).map
        (fun o => .id (plook x.dead (P.sOf (findTrTgt P.toLayerOps o b)))) ++
      (P.layOuts x.layer).map (fun o => .id (findTrTau P.toLayerOps o b)) ++
      [.id (P.layAlo x.layer)])
    (RemEntry.mk i)

/-- Emit RUP domain-removal clauses across all layers from backward records. -/
@[expose] def remAll (remClauseFn : ℕ → κ → PBConstr) :
    ProofLog → List (BackRec Λ) → ProofLog × List (RemEntry κ) :=
  flatTransLayer fun e x => P.remLayer remClauseFn x e (P.domVals (P.layIdx x.layer))

variable [LawfulBEq κ]

theorem emitItems_spec (R : Runner P.M) (hAnteVars : ∀ l ∈ P.negD, l.fst < P.M)
    (hChoiceVar : ∀ i < P.n, ∀ b ∈ P.domVals i, (P.negChoiceLit i b).fst < P.M)
    (remClauseFn : ℕ → κ → PBConstr) (hRemEq : ∀ i b, remClauseFn i b = P.remClause i b)
    (lay : ℕ → List (ℕ × ℕ)) (NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → ν → Prop)
    (hNMono : ∀ {i db db' V V' u}, NodeOk i db V u → Sub db db' → V ≤ V' → NodeOk i db' V' u)
    {rn : Λ} {rs : List Λ} {e_d : ProofLog} {dl_n : List (ℕ × ℕ)} {db_d : List (ℕ × PBConstr)}
    (hRun_d : R.Run e_d db_d) (hLay_n : (P.layNodes rn).map P.stOf = lay P.n)
    (hChain : ChainGen P.toLayerOps P.negD lay NodeOk P.ExactOutOk db_d e_d.var P.n
      (P.layNodes rn) rs)
    (hIdx : rs.map P.layIdx = (List.range P.n).reverse)
    (hDead_n : DeadOkGen P.negD db_d dl_n)
    (hCov_n : ∀ t ∈ P.layNodes rn, P.finalOk (P.stOf t) = false → ∃ k, (P.sOf t, k) ∈ dl_n) :
    let bp := P.backAll e_d (((P.layNodes rn).map P.stOf).filter P.finalOk) dl_n rs
    let rp := P.remAll remClauseFn bp.fst bp.snd
    ∃ db', R.Run rp.fst db' ∧ Sub db_d db' ∧ rp.fst.var = e_d.var ∧
      (∀ y ∈ rp.snd, y.val ∈ P.domVals y.item ∧ y.item < P.n ∧
        lookup db' y.cid = some (remClauseFn y.item y.val).normalize) ∧
      (∀ j < P.n, ∀ b ∈ P.domVals j, (∀ st ∈ lay j, P.succSt j st b ∉ P.alive lay (j + 1)) →
        ∃ cid, (⟨j, b, cid⟩ : RemEntry κ) ∈ rp.snd) := by
  intro bp rp
  obtain ⟨db_b, h_b, s_b, hall_b, hmap_b, hv_b⟩ := P.backAll_spec R hAnteVars lay NodeOk @hNMono rs
    e_d (((P.layNodes rn).map P.stOf).filter P.finalOk) dl_n P.n (P.layNodes rn) db_d hRun_d
    hChain le_rfl (by rw [P.alive_n lay, hLay_n]) hDead_n fun t ht hn => hCov_n t ht (by
      have : P.stOf t ∈ (P.layNodes rn).map P.stOf := List.mem_map_of_mem ht
      simpa [List.mem_filter, this] using hn)
  obtain ⟨db_r, h_r, s_r, hys_r, hcov_r, hv_r⟩ :=
    flatTransLayer_spec R (fun db₁ V₁ x => ∃ next, P.BackAt lay db₁ V₁ next x)
      (fun ⟨nx, hx⟩ hs hV => ⟨nx, hx.mono P hs hV⟩)
      (fun db₁ y => y.val ∈ P.domVals y.item ∧ y.item < P.n ∧
        lookup db₁ y.cid = some (remClauseFn y.item y.val).normalize)
      (fun ⟨h1, h2, h3⟩ hs => ⟨h1, h2, hs _ _ h3⟩)
      (fun x ys => ∀ b ∈ P.domVals (P.layIdx x.layer),
        ((P.layOuts x.layer).all fun o =>
          P.succSt (P.layIdx x.layer) (P.stOf (P.outNode o)) b ∉ x.alive) = true →
        ∃ cid, (⟨P.layIdx x.layer, b, cid⟩ : RemEntry κ) ∈ ys)
      (fun hc hsub b hb hall => let ⟨cid, hm⟩ := hc b hb hall; ⟨cid, hsub _ hm⟩)
      (fun e₁ x => P.remLayer remClauseFn x e₁ (P.domVals (P.layIdx x.layer)))
      (fun e₁ db₁ x h₁ ⟨next, hx⟩ => by
        let i := P.layIdx x.layer
        obtain ⟨db', h', s', hys, hcov, hv⟩ := emitRupFilter_spec R
          (fun b => (P.layOuts x.layer).all fun o =>
            P.succSt i (P.stOf (P.outNode o)) b ∉ x.alive)
          (remClauseFn i)
          (fun b => .neg :: (P.layOuts x.layer).map
              (fun o => .id (plook x.dead (P.sOf (findTrTgt P.toLayerOps o b)))) ++
            (P.layOuts x.layer).map (fun o => .id (findTrTau P.toLayerOps o b)) ++
            [.id (P.layAlo x.layer)])
          (RemEntry.mk i)
          (fun b db₂ V₂ => P.BackAt lay db₂ V₂ next x ∧ b ∈ P.domVals i)
          (fun ⟨hx', hb⟩ hs hV => ⟨hx'.mono P hs hV, hb⟩)
          (fun {b e₂ db₂} h₂ ⟨hx', hb⟩ hall => by
            refine ⟨?_, fun v hv' => by
              rw [hRemEq, remClause] at hv'; obtain ⟨l, hl, rfl⟩ := vars_clause hv'
              have hM := R.var_ge h₂
              rcases List.mem_append.mp hl with hl | hl
              · have := hAnteVars l hl; omega
              · simp only [List.mem_singleton] at hl; subst hl
                have := hChoiceVar i hx'.lt b hb; omega⟩
            rw [hRemEq]
            have hall' : ∀ o ∈ P.layOuts x.layer,
                P.succSt i (P.stOf (P.outNode o)) b ∉ x.alive := by simpa using hall
            have htr : ∀ o ∈ P.layOuts x.layer, ∃ y ∈ P.outTr o, P.trVal y = b ∧
                findTrTgt P.toLayerOps o b = P.trTgt y ∧
                findTrTau P.toLayerOps o b = P.trId y :=
              fun o ho => findTr_spec P.toLayerOps (by rw [(hx'.out o ho).vals]; exact hb)
            rw [show ∀ p q s : List Hint, (Hint.neg :: p) ++ q ++ s = .neg :: (p ++ (q ++ s)) from
              fun _ _ _ => by simp]
            refine rup_clause ?_
            let posLit := Std.Sat.Literal.negate (P.negChoiceLit i b)
            rw [show (P.negD ++ [P.negChoiceLit i b]).map Std.Sat.Literal.negate ++ [] =
                P.ante ++ [posLit] by
              rw [List.map_append, negD, negate_map_negate]; simp [posLit]]
            let K₀ := P.ante ++ [posLit]
            let pairs1 := (P.layOuts x.layer).map fun o =>
              (Hint.id (plook x.dead (P.sOf (findTrTgt P.toLayerOps o b))),
                (P.sOf (findTrTgt P.toLayerOps o b), false))
            rw [show ((P.layOuts x.layer).map fun o =>
                Hint.id (plook x.dead (P.sOf (findTrTgt P.toLayerOps o b)))) =
              pairs1.map (·.fst) by simp [pairs1, List.map_map]]
            refine RupOk.imps (K₀ := K₀)
              (rest := (P.layOuts x.layer).map (fun o => .id (findTrTau P.toLayerOps o b)) ++
                [.id (P.layAlo x.layer)])
              pairs1 K₀ (fun l hl => hl) ?_ ?_
            · intro y hy; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
              obtain ⟨z, hz, rfl, ht, -⟩ := htr o ho; obtain ⟨hzm, hzs, -⟩ := (hx'.out o ho).tr z hz
              have hdead : lookup db₂
                  (plook x.dead (P.sOf (findTrTgt P.toLayerOps o (P.trVal z)))) =
                  some (deadClause P.negD
                    (P.sOf (findTrTgt P.toLayerOps o (P.trVal z)))).normalize := by
                rw [ht]; exact hx'.deadOk _ (plook_mem (hx'.cover _ hzm (hzs ▸ hall' o ho)))
              refine ⟨_, hdead, nodup_termVar_normalize _, fun σ hσ hc => ?_⟩
              simp [holds_deadClause_false (consistent_append.mp hσ).left hc]
            · let K₁ := pairs1.map (·.snd) ++ K₀
              let pairs2 := (P.layOuts x.layer).map fun o =>
                (Hint.id (findTrTau P.toLayerOps o b), (P.sOf (P.outNode o), false))
              rw [show ((P.layOuts x.layer).map fun o => Hint.id (findTrTau P.toLayerOps o b)) =
                pairs2.map (·.fst) by simp [pairs2, List.map_map]]
              refine RupOk.imps (K₀ := K₁) (rest := [.id (P.layAlo x.layer)]) pairs2 K₁
                (fun l hl => hl) ?_ ?_
              · intro y hy; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
                obtain ⟨z, hz, hzb, ht, hτ⟩ := htr o ho
                obtain ⟨-, -, hzl⟩ := (hx'.out o ho).tr z hz
                refine ⟨_, hτ ▸ hzl, nodup_termVar_normalize _, fun σ hσ hc => ?_⟩
                rw [hzb, trClause, holds_normalize, holds_clause] at hc
                have hTgtF : σ (P.sOf (P.trTgt z)) = false := ht ▸ lit_of hσ
                  (List.mem_append_left _ (List.mem_map.mpr
                    ⟨(Hint.id (plook x.dead (P.sOf (findTrTgt P.toLayerOps o b))),
                      (P.sOf (findTrTgt P.toLayerOps o b), false)),
                      List.mem_map.mpr ⟨o, ho, rfl⟩, rfl⟩))
                have hChF : Literal.eval σ (P.negChoiceLit i b) = false := by
                  simpa [posLit, Literal.eval_negate] using
                    hσ posLit (List.mem_append_right _ (by simp [K₀]))
                obtain ⟨l, hl, hev⟩ := hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl
                · exact hev
                · rw [show P.layIdx x.layer = i from rfl, hChF] at hev; cases hev
                · simp [hTgtF] at hev
              · refine rupOk_alo_gen P.ante P.sOf hx'.alo (fun m hm => by simp [K₁, K₀, hm])
                  fun u hu => ?_
                rw [← hx'.outs] at hu; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hu
                exact List.mem_append_left _ (List.mem_map.mpr
                  ⟨(Hint.id (findTrTau P.toLayerOps o b), (P.sOf (P.outNode o), false)),
                    List.mem_map.mpr ⟨o, ho, rfl⟩, rfl⟩))
          (P.domVals i) e₁ db₁ h₁ fun b hb => ⟨hx, hb⟩
        exact ⟨db', h', s', fun y hy => by
          obtain ⟨b, hb, _, cid, rfl, hlk⟩ := hys y hy; exact ⟨hb, hx.lt, hlk⟩, hcov, hv⟩)
      bp.snd bp.fst db_b h_b fun x hx => by rw [hv_b]; exact hall_b x hx
  refine ⟨db_r, h_r, s_b.trans s_r, hv_r.trans hv_b, hys_r, fun j hj b hb hall => ?_⟩
  have hjr : j ∈ (bp.snd.map BackRec.layer).map P.layIdx := by rw [hmap_b, hIdx]; simpa using hj
  rw [List.map_map] at hjr; obtain ⟨x, hx, hxj⟩ := List.mem_map.mp hjr
  simp only [Function.comp_apply] at hxj
  obtain ⟨nx, hnx⟩ := hall_b x hx
  refine (hcov_r x hx b (hxj ▸ hb) ?_).imp fun cid hcid => hxj ▸ hcid
  simp only [List.all_eq_true, decide_eq_true_eq]; intro o ho
  have hst : P.stOf (P.outNode o) ∈ lay (P.layIdx x.layer) :=
    hnx.layEq ▸ List.mem_map_of_mem (hnx.outs ▸ List.mem_map_of_mem ho)
  rw [hnx.aliveEq, hxj]; exact hall _ (hxj ▸ hst)

end Removals

/-! ### Exact dynamic-programming prefix/suffix sums and completeness over choices `κ` -/

section ExactDP

variable {κ ν τ ω Λ : Type} (P : PropSpec κ ν τ ω Λ)

/-- Prefix sum `∑_{j < i} step j (c j)` along item-choice sequence `c`. -/
@[expose] def preChoice {κ : Type} (step : ℕ → κ → ℕ) (c : ℕ → κ) (i : ℕ) : ℕ :=
  ((List.range i).map fun j => step j (c j)).sum
private def sfxChoice {κ : Type} (step : ℕ → κ → ℕ) (c : ℕ → κ) (i m : ℕ) : ℕ :=
  ((List.range' i (m - i)).map fun j => step j (c j)).sum
/-- Cumulative `(weight, profit)` state reached at layer `i` by choice sequence `c`. -/
@[expose] def stChoice (c : ℕ → κ) (i : ℕ) : ℕ × ℕ :=
  (preChoice P.stepW c i, preChoice P.stepP c i)
private def finChoice (c : ℕ → κ) (i : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  (st.fst + sfxChoice P.stepW c i P.n, st.snd + sfxChoice P.stepP c i P.n)
/-- Every item `j ∈ [i, m)` selects a value `c j` in its active domain `P.domVals j`. -/
@[expose] def AllowedChoice (c : ℕ → κ) (i m : ℕ) : Prop := ∀ j, i ≤ j → j < m → c j ∈ P.domVals j
/-- Choice `b` for item `j` extends to an allowed full assignment satisfying `P.finalOk`. -/
@[expose] def SupportedChoice (j : ℕ) (b : κ) : Prop :=
  ∃ c, P.AllowedChoice c 0 P.n ∧ c j = b ∧ P.finalOk (P.stChoice c P.n) = true

theorem preChoice_succ {κ : Type} (step : ℕ → κ → ℕ) (c : ℕ → κ) (i : ℕ) :
    preChoice step c (i + 1) = preChoice step c i + step i (c i) := by
  simp [preChoice, List.range_succ]
private theorem preChoice_congr {κ : Type} {c d : ℕ → κ} {i : ℕ} (h : ∀ j < i, c j = d j)
    (step : ℕ → κ → ℕ) : preChoice step c i = preChoice step d i := by
  simp only [preChoice]; congr 1
  exact List.map_congr_left fun j hj => by rw [h j (List.mem_range.mp hj)]
private theorem sfxChoice_congr {κ : Type} {c d : ℕ → κ} {i m : ℕ}
    (h : ∀ j, i ≤ j → j < m → c j = d j)
    (step : ℕ → κ → ℕ) : sfxChoice step c i m = sfxChoice step d i m := by
  simp only [sfxChoice]; congr 1; refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range'_1] at hj; rw [h j hj.left (by omega)]
private theorem sfxChoice_cons {κ : Type} {step : ℕ → κ → ℕ} {c : ℕ → κ} {i m : ℕ} (h : i < m) :
    sfxChoice step c i m = step i (c i) + sfxChoice step c (i + 1) m := by
  simp only [sfxChoice]; rw [show m - i = (m - (i + 1)) + 1 by omega, List.range'_succ]; simp
private theorem sfxChoice_self {κ : Type} (step : ℕ → κ → ℕ) (c : ℕ → κ) (m : ℕ) :
    sfxChoice step c m m = 0 := by simp [sfxChoice]
private theorem preChoice_eq_add_sfxChoice {κ : Type} (step : ℕ → κ → ℕ) (c : ℕ → κ) {i m : ℕ}
    (h : i ≤ m) : preChoice step c m = preChoice step c i + sfxChoice step c i m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k generalizing i with
  | zero => simp [sfxChoice]
  | succ k ih =>
    rw [sfxChoice_cons (by omega), show i + (k + 1) = (i + 1) + k by omega, ih (by omega),
      preChoice_succ]
    omega
private theorem stChoice_eq_finChoice (c : ℕ → κ) {i : ℕ} (h : i ≤ P.n) :
    P.stChoice c P.n = P.finChoice c i (P.stChoice c i) := by
  simp [stChoice, finChoice, preChoice_eq_add_sfxChoice _ c h]
private theorem finChoice_succ (c : ℕ → κ) {i : ℕ} (h : i < P.n) (st : ℕ × ℕ) :
    P.finChoice c i st = P.finChoice c (i + 1) (P.succSt i st (c i)) := by
  simp only [finChoice, succSt, sfxChoice_cons h]; ext <;> simp <;> omega

theorem mem_lay_iff [Inhabited κ] {lay : ℕ → List (ℕ × ℕ)} (h0 : lay 0 = [(0, 0)])
    (hsucc : ∀ i, lay (i + 1) =
      ((lay i).flatMap fun st => (P.domVals i).map (P.succSt i st)).dedup) :
    ∀ {i : ℕ} {st : ℕ × ℕ}, st ∈ lay i ↔ ∃ c, P.AllowedChoice c 0 i ∧ P.stChoice c i = st
  | 0, st => by
    rw [h0, List.mem_singleton]
    exact ⟨fun h => ⟨fun _ => default, fun _ _ hj => absurd hj (Nat.not_lt_zero _),
      by simp [h, stChoice, preChoice]⟩, fun ⟨c, _, h⟩ => by rw [← h]; simp [stChoice, preChoice]⟩
  | i + 1, st => by
    rw [hsucc i]; simp only [List.mem_dedup, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨st₀, h₀, b, hb, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (mem_lay_iff h0 hsucc (i := i)).mp h₀
      classical
      refine ⟨Function.update c i b, fun j _ hj => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa using hb
        · rw [Function.update_of_ne hji]; exact hc j (Nat.zero_le _) (by omega)
      · have hcon : ∀ j < i, Function.update c i b j = c j :=
          fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _
        simp only [stChoice, succSt, preChoice_succ, Function.update_self, preChoice_congr hcon]
    · rintro ⟨c, hc, rfl⟩
      exact ⟨P.stChoice c i, (mem_lay_iff h0 hsucc (i := i)).mpr
        ⟨c, fun j h0' hj => hc j h0' (Nat.lt_succ_of_lt hj), rfl⟩,
        c i, hc i (Nat.zero_le _) (Nat.lt_succ_self i), by simp [stChoice, succSt, preChoice_succ]⟩

private theorem mem_alive_iff [Inhabited κ] {lay : ℕ → List (ℕ × ℕ)}
    (hnext : ∀ {i st b}, st ∈ lay i → b ∈ P.domVals i → P.succSt i st b ∈ lay (i + 1)) :
    ∀ (k : ℕ) {i : ℕ} (_ : i + k = P.n) {st : ℕ × ℕ},
      st ∈ P.alive lay i ↔
        st ∈ lay i ∧ ∃ c, P.AllowedChoice c i P.n ∧ P.finalOk (P.finChoice c i st) = true
  | 0, i, hk, st => by
    simp only [Nat.add_zero] at hk; subst hk; rw [P.alive_n lay, List.mem_filter]
    have hf : ∀ c : ℕ → κ, P.finChoice c P.n st = st := fun _ => by simp [finChoice, sfxChoice_self]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => default,
      fun _ h1' h2' => absurd h2' (Nat.not_lt.mpr h1'), by rw [hf]; exact h2⟩,
      fun ⟨h1, _, _, h2⟩ => ⟨h1, by rw [hf] at h2; exact h2⟩⟩
  | k + 1, i, hk, st => by
    have hi : i < P.n := by omega
    rw [P.alive_lt lay hi, List.mem_filter]; simp only [List.any_eq_true, decide_eq_true_eq]
    refine and_congr_right fun hst => ⟨?_, ?_⟩
    · rintro ⟨b, hb, hA⟩
      obtain ⟨-, c, hc, hfin⟩ := (mem_alive_iff hnext k (i := i + 1) (by omega)).mp hA
      classical
      refine ⟨Function.update c i b, fun j hij hj => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa using hb
        · rw [Function.update_of_ne hji]; exact hc j (by omega) hj
      · rw [P.finChoice_succ _ hi, Function.update_self, ← hfin]; simp only [finChoice]
        rw [sfxChoice_congr fun j hj _ => Function.update_of_ne (Nat.ne_of_gt hj) _ _,
          sfxChoice_congr fun j hj _ => Function.update_of_ne (Nat.ne_of_gt hj) _ _]
    · rintro ⟨c, hc, hfin⟩
      refine ⟨c i, hc i le_rfl hi, (mem_alive_iff hnext k (i := i + 1) (by omega)).mpr
        ⟨hnext hst (hc i le_rfl hi), c, fun j hj h' => hc j (by omega) h', ?_⟩⟩
      rw [← P.finChoice_succ _ hi]; exact hfin

theorem forall_not_alive_iff [Inhabited κ] {lay : ℕ → List (ℕ × ℕ)} (h0 : lay 0 = [(0, 0)])
    (hsucc : ∀ i, lay (i + 1) =
      ((lay i).flatMap fun st => (P.domVals i).map (P.succSt i st)).dedup)
    {j : ℕ} (hj : j < P.n) {b : κ} (hb : b ∈ P.domVals j) :
    (∀ st ∈ lay j, P.succSt j st b ∉ P.alive lay (j + 1)) ↔ ¬ P.SupportedChoice j b := by
  have hnext : ∀ {i st b'}, st ∈ lay i → b' ∈ P.domVals i → P.succSt i st b' ∈ lay (i + 1) := by
    intro i st b' hst hb'; rw [hsucc i]
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨st, hst, List.mem_map.mpr ⟨b', hb', rfl⟩⟩)
  refine ⟨fun hall ⟨c, hc, hcj, hfin⟩ => ?_, fun hns st hst hA => ?_⟩
  · have hst : P.stChoice c j ∈ lay j :=
      (P.mem_lay_iff h0 hsucc).mpr ⟨c, fun x h0' hx => hc x h0' (by omega), rfl⟩
    refine hall (P.stChoice c j) hst ((P.mem_alive_iff hnext (P.n - (j + 1)) (by omega)).mpr
      ⟨hnext hst hb, c, fun x _ h2 => hc x (Nat.zero_le _) h2, ?_⟩)
    rw [← hcj, ← P.finChoice_succ _ hj, ← P.stChoice_eq_finChoice c hj.le]; exact hfin
  · obtain ⟨c₁, hc₁, rfl⟩ := (P.mem_lay_iff h0 hsucc).mp hst
    obtain ⟨-, c₂, hc₂, hfin⟩ := (P.mem_alive_iff hnext (P.n - (j + 1)) (by omega)).mp hA
    let c : ℕ → κ := fun x => if x < j then c₁ x else if x = j then b else c₂ x
    have h1 : ∀ x < j, c x = c₁ x := fun x hx => by simp [c, hx]
    have h2 : ∀ x, j + 1 ≤ x → x < P.n → c x = c₂ x := fun x hx _ => by
      simp [c, show ¬ x < j by omega, show x ≠ j by omega]
    have hcj : c j = b := by simp [c]
    refine hns ⟨c, fun x _ hx => ?_, hcj, ?_⟩
    · by_cases hxlt : x < j
      · rw [h1 x hxlt]; exact hc₁ x (Nat.zero_le _) hxlt
      · by_cases hxeq : x = j
        · subst hxeq; rw [hcj]; exact hb
        · rw [h2 x (by omega) hx]; exact hc₂ x (by omega) hx
    · rw [P.stChoice_eq_finChoice c hj.le, P.finChoice_succ _ hj, hcj]
      have hst_eq : P.stChoice c j = P.stChoice c₁ j := by
        simp only [stChoice]; rw [preChoice_congr h1, preChoice_congr h1]
      rw [hst_eq, ← hfin]; simp only [finChoice]; rw [sfxChoice_congr h2, sfxChoice_congr h2]

end ExactDP

end PropSpec

end Cslib.Logic.PL.VeriPB.Knapsack.LayeredEngine

end
