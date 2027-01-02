/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.BDHSim
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import Mathlib.Tactic.Ring

/-!
# Full-Transcript List Handler and `Sum.inl` Cost Bounds for Salted PEKS

Internal helper module defining `eagerListHandler` (recording the ordered fresh `Sum.inl` query
list `roList` and trapdoor list `traps`), projecting it onto `eagerTrackHandler alpha k`, and
proving the `Sum.inl` query-cost bound `(q + 2) * T` for `peksWProg` together with its
unreached-target consequences (`runWith_eagerList_roList_le`, `runWith_lazyHandler_unreached`,
`runWith_lazyHandler_unreached_noAbort`).
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp Cslib.RandomOracle
open scoped Probability

/-! ### Full-Transcript `eagerListHandler` -/

section ListTrack

variable {F W : Type} [DecidableEq W]

/-- Full-transcript state for `(W + W -> F)` execution: partial table `cache`, ordered fresh
`Sum.inl` queries `roList`, and trapdoor queries `traps`. -/
public structure ListSt (W F : Type) where
  /-- Partial keyword-to-scalar table. -/
  cache : Cache (fun _ : W => F)
  /-- Fresh `Sum.inl` keywords in query order. -/
  roList : List W
  /-- Keywords queried to `Sum.inr` (`trapdoor`). -/
  traps : List W

/-- Eager `(W + W -> F)` handler recording `cache`, `roList`, and `traps`. -/
@[expose] public noncomputable def eagerListHandler (α : W → F) :
    (W ⊕ W) → StateT (ListSt W F) PMF F
  | Sum.inl w, st =>
    match st.cache w with
    | some _ => PMF.pure (α w, st)
    | none => PMF.pure (α w, ⟨Function.update st.cache w (some (α w)), st.roList ++ [w], st.traps⟩)
  | Sum.inr w, st =>
    match st.cache w with
    | some _ => PMF.pure (α w, ⟨st.cache, st.roList, w :: st.traps⟩)
    | none => PMF.pure (α w, ⟨Function.update st.cache w (some (α w)), st.roList, w :: st.traps⟩)

/-- Project `ListSt` onto `LazySt` at target index `k`. -/
@[expose] public def listToLazy (α : W → F) (k : ℕ) (st : ListSt W F) : LazySt W F :=
  ⟨st.cache, st.roList.length, (st.roList[k]?).map fun w => (w, α w),
    match st.roList[k]? with
    | none => false
    | some w => decide (w ∈ st.traps)⟩

/-- Coherence invariant maintained by `eagerListHandler`. -/
@[expose] public def listInv (st : ListSt W F) : Prop :=
  (∀ w, (st.cache w).isSome → w ∈ st.roList ∨ w ∈ st.traps) ∧
    (∀ w ∈ st.roList, (st.cache w).isSome) ∧
    (∀ w ∈ st.traps, (st.cache w).isSome)

/-- `eagerListHandler` preserves `listInv`. -/
public theorem eagerListHandler_inv (α : W → F) :
    ∀ q (st : ListSt W F), listInv st → ∀ v st',
      (v, st') ∈ (eagerListHandler α q st).support → listInv st' := by
  intro q st ⟨h1, h2, h3⟩ v st' hm
  cases q with
  | inl w =>
    dsimp only [eagerListHandler] at hm
    cases hw : st.cache w with
    | some _ =>
      simp only [hw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      exact hm.2 ▸ ⟨h1, h2, h3⟩
    | none =>
      simp only [hw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rw [hm.2]
      refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
      · by_cases huw : u = w
        · exact Or.inl (by simp [huw])
        · simp only [Function.update_of_ne huw] at hu
          exact (h1 u hu).imp (fun h => List.mem_append_left _ h) id
      · by_cases huw : u = w
        · simp [huw]
        · simp only [List.mem_append, List.mem_singleton, huw, or_false] at hu
          simp [huw, h2 u hu]
      · by_cases huw : u = w
        · simp [huw]
        · simp [huw, h3 u hu]
  | inr w =>
    dsimp only [eagerListHandler] at hm
    cases hw : st.cache w with
    | some _ =>
      simp only [hw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rw [hm.2]
      exact ⟨fun u hu => (h1 u hu).imp id (List.mem_cons_of_mem w), h2, fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · simp [hw]
        · exact h3 u hu'⟩
    | none =>
      simp only [hw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rw [hm.2]
      refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
      · by_cases huw : u = w
        · exact Or.inr (by simp [huw])
        · simp only [Function.update_of_ne huw] at hu
          exact (h1 u hu).imp id (List.mem_cons_of_mem w)
      · by_cases huw : u = w
        · simp [huw]
        · simp [huw, h2 u hu]
      · by_cases huw : u = w
        · simp [huw]
        · simp only [List.mem_cons, huw, false_or] at hu
          simp [huw, h3 u hu]

private theorem listToLazy_append_inl (α : W → F) (k : ℕ) (st : ListSt W F) (w : W)
    (hw : st.cache w = none) (hinv : listInv st) :
    listToLazy α k ⟨Function.update st.cache w (some (α w)), st.roList ++ [w], st.traps⟩ =
      if (st.roList[k]?).map (fun x => (x, α x)) = none ∧ st.roList.length = k then
        ⟨Function.update st.cache w (some (α w)), st.roList.length + 1, some (w, α w),
          match st.roList[k]? with | none => false | some u => decide (u ∈ st.traps)⟩
      else
        ⟨Function.update st.cache w (some (α w)), st.roList.length + 1,
          (st.roList[k]?).map fun x => (x, α x),
          match st.roList[k]? with | none => false | some u => decide (u ∈ st.traps)⟩ := by
  have hnt : w ∉ st.traps := fun hm => by
    have hsome := hinv.2.2 w hm
    simp [hw] at hsome
  unfold listToLazy
  simp only [List.length_append, List.length_singleton]
  by_cases hlt : k < st.roList.length
  · have hne : st.roList.length ≠ k := by omega
    simp [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, hne]
  · have hge : st.roList.length ≤ k := Nat.le_of_not_lt hlt
    rw [List.getElem?_eq_none hge, List.getElem?_append_right hge]
    by_cases heq : st.roList.length = k
    · simp [heq, hnt]
    · have hlen : ([w] : List W).length ≤ k - st.roList.length := by
        simp only [List.length_singleton]
        omega
      simp [heq, List.getElem?_eq_none hlen]

/-- Projecting `eagerListHandler alpha` via `listToLazy alpha k` recovers `eagerTrackHandler`. -/
public theorem runWith_eagerList_map_toLazy {β : Type} (α : W → F)
    (k : ℕ) (prog : ProbOracleComp (fun _ : W ⊕ W => F) β) :
    (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map
        (fun p => (p.1, listToLazy α k p.2)) =
      ProbOracleComp.runWith (eagerTrackHandler α k) prog ⟨fun _ => none, 0, none, false⟩ := by
  refine runWith_map_state_of_invariant (eagerListHandler α) (eagerTrackHandler α k)
    (listToLazy α k) listInv (eagerListHandler_inv α) (fun q st hinv => ?_) prog
    ⟨fun _ => none, [], []⟩ ⟨by simp, by simp, by simp⟩
  cases q with
  | inl w =>
    dsimp only [eagerListHandler, eagerTrackHandler]
    cases hw : st.cache w with
    | some _ => simp [listToLazy, hw, PMF.pure_map]
    | none =>
      simp only [PMF.pure_map, listToLazy_append_inl α k st w hw hinv]
      have hcache : (listToLazy α k st).cache w = none := hw
      rw [hcache]
      dsimp only
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd h1 h2
      · exact absurd h3 h1
      · rfl
  | inr w =>
    dsimp only [eagerListHandler, eagerTrackHandler]
    have hab_eq :
        (match st.roList[k]? with | none => false | some u => decide (u ∈ w :: st.traps)) =
        ((match st.roList[k]? with | none => false | some u => decide (u ∈ st.traps)) ||
          decide (((st.roList[k]?).map fun x => (x, α x)).map Prod.fst = some w)) := by
      cases st.roList[k]? with
      | none => simp
      | some u =>
        simp only [Option.map_some, Option.some.injEq, List.mem_cons]
        by_cases huw : u = w <;> simp [huw]
    cases hw : st.cache w <;>
      · simp only [hw, PMF.pure_map, listToLazy, hab_eq]
        rfl

/-- Forgetting `ListSt` recovers deterministic execution of `prog` against `alpha`. -/
public theorem runWith_eagerList_map_fst {β : Type} (α : W → F)
    (prog : ProbOracleComp (fun _ : W ⊕ W => F) β) :
    (ProbOracleComp.runWith (eagerListHandler α) prog ⟨fun _ => none, [], []⟩).map Prod.fst =
      ProbComp.eval (prog.run (Sum.elim (fun w => pure (α w)) (fun w => pure (α w)))) := by
  let h1 : (W ⊕ W) → StateT Unit PMF F := fun q s => (PMF.pure (Sum.elim α α q)).map (·, s)
  have hunit := runWith_map_state (eagerListHandler α) h1 (fun _ => ()) (fun q st => by
    cases q with
    | inl w => dsimp only [eagerListHandler, h1]; cases st.cache w <;> simp [PMF.pure_map]
    | inr w => dsimp only [eagerListHandler, h1]; cases st.cache w <;> simp [PMF.pure_map])
    prog ⟨fun _ => none, [], []⟩
  have hro := runWith_readOnly (fun (q : W ⊕ W) (_ : Unit) => PMF.pure (Sum.elim α α q)) prog ()
  have hproj := congrArg (PMF.map Prod.fst) (hunit.trans hro)
  simp only [PMF.map_comp, Function.comp_def] at hproj
  rw [show (fun x : β => x) = id from rfl, PMF.map_id] at hproj
  rw [hproj, OracleComp.evalWith_eq_interpret, interpret_pure_eq_eval_run]
  exact congrArg (fun f => ProbComp.eval (prog.run f)) (funext fun | .inl _ => rfl | .inr _ => rfl)

end ListTrack

/-! ### `Sum.inl` Cost Bounds and Unreached-Target Lemmas -/

section CostBounds

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [AddCommGroup G₁] [Module F G₁]
  [DecidableEq Salt]

/-- Cost assigning `1` to `Sum.inl` (`H1`) queries and `0` to `Sum.inr` (`trapdoor`) queries. -/
@[expose] public def inlCost : W ⊕ W → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

private theorem isCostBounded_wSimHandler {T : ℕ} (g : G₁) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {β : Type} {p : ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) β}
    (hp : p.IsQueryBounded T) (log2 : List Gₜ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) inlCost)
      ((simulateState (wSimHandler (F := F) g a H0 v1 f2) p).run log2) T := by
  have hstep : ∀ d l, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) inlCost)
      (wSimHandler (F := F) g a H0 v1 f2 d l) 1 := fun ⟨a', q⟩ l => by
    dsimp only [wSimHandler]
    by_cases ha : a' = a
    · simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte]
      cases q with
      | inr t => exact .pure _ 1
      | inl w =>
        exact (ProbOracleComp.isCostBounded_query (spec := fun _ : W ⊕ W => F) inlCost
          (Sum.inl w)).bind fun k => .pure _ 0
    · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte]
      exact .pure _ 1
  exact OracleComp.IsCostBounded.run_interpret (cost := Sum.elim (fun _ => 0) (fun _ => 1))
    (cost' := Sum.elim (fun _ => 0) inlCost) (handler := OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (wSimHandler (F := F) g a H0 v1 f2))
    (fun q l => by
      cases q with
      | inl n =>
        dsimp only [OracleComp.sumHandler, StateT.lift, Sum.elim_inl]
        have hs := isCostBounded_sample (spec := fun _ : W ⊕ W => F) inlCost (ProbComp.unifFin n)
        exact hs.bind fun x => .pure (x, l) 0
      | inr d => exact hstep d l) hp log2

private theorem isCostBounded_peksWPostProg {T : ℕ} (g pk : G₁) (forbid : Req → W → Bool)
    (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T)
    (req : Req) :
    ∀ (rem : ℕ) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag))) (log2 : List Gₜ),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) inlCost)
        (peksWPostProg (F := F) g pk forbid a H0 v1 f2 B req rem st log2) ((rem + 1) * T)
  | 0, st, log2 => by
    unfold peksWPostProg
    refine ((isCostBounded_wSimHandler g a H0 v1 f2 (hB _) log2).bind
      fun _ => .pure _ 0).mono (by simp)
  | rem' + 1, st, log2 => by
    unfold peksWPostProg
    have heq : T + (rem' + 1) * T = (rem' + 2) * T := by ring
    refine ((isCostBounded_wSimHandler g a H0 v1 f2 (hB _) log2).bind
      fun ⟨resp, l2⟩ => ?_).mono heq.le
    cases resp with
    | guess _ => exact .pure _ _
    | challenge _ _ => exact .pure _ _
    | trapdoor w st' =>
      by_cases hf : forbid req w
      · simpa [hf] using OracleComp.IsCostBounded.pure l2 ((rem' + 1) * T)
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) inlCost)
            (ProbOracleComp.query (spec := fun _ : W ⊕ W => F) (Sum.inr w)) 0 :=
          ProbOracleComp.isCostBounded_query inlCost (Sum.inr w)
        exact (hq.bind fun k => isCostBounded_peksWPostProg g pk forbid a H0 v1 f2 hB req
          rem' (some (st', .inl (k • pk))) l2).mono (by omega)

/-- `peksWProg` makes at most `(rem + 2) * T` `Sum.inl` (`H1`) queries on every path. -/
public theorem isCostBounded_peksWProg [Fintype Tag] [Nonempty Tag] {T : ℕ} (g pk u : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (wlog : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (log2 : List Gₜ),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) inlCost)
        (peksWProg (F := F) g pk u forbid sel a H0 v1 f2 B rem wlog st log2) ((rem + 2) * T)
  | rem, wlog, st, log2 => by
    unfold peksWProg
    have heq : T + (rem + 1) * T = (rem + 2) * T := by ring
    refine ((isCostBounded_wSimHandler g a H0 v1 f2 (hB _) log2).bind
      fun ⟨resp, l2⟩ => ?_).mono heq.le
    cases resp with
    | guess _ => exact .pure _ _
    | challenge req stStar =>
      dsimp only
      by_cases hok : wlog.all (fun w => !forbid req w)
      · rw [ite_eq_left hok]
        have hs := isCostBounded_sample (spec := fun _ : W ⊕ W => F) inlCost ($ᵗ Tag)
        exact (hs.bind fun tagStar =>
          (isCostBounded_peksWPostProg g pk forbid a H0 v1 f2 hB req rem
            (some (stStar, .inr ⟨u, tagStar⟩)) l2).bind fun _ => .pure _ 0).mono (by omega)
      · rw [ite_eq_right hok]
        exact .pure _ _
    | trapdoor w st' =>
      cases rem with
      | zero => exact .pure _ _
      | succ rem' =>
        have hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) inlCost)
            (ProbOracleComp.query (spec := fun _ : W ⊕ W => F) (Sum.inr w)) 0 :=
          ProbOracleComp.isCostBounded_query inlCost (Sum.inr w)
        exact (hq.bind fun k => isCostBounded_peksWProg g pk u forbid sel a H0 v1 f2 hB
          rem' (w :: wlog) (some (st', .inl (k • pk))) l2).mono (by ring_nf; omega)

omit [Field F] [AddCommGroup G₁] [Module F G₁] [DecidableEq Salt] in
/-- A `Sum.inl`-cost bound `N` bounds `roList.length` growth under `eagerListHandler`. -/
public theorem runWith_eagerList_roList_le [DecidableEq W] {β : Type} {N : ℕ} (α : W → F)
    {prog : ProbOracleComp (fun _ : W ⊕ W => F) β}
    (hN : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) inlCost) prog N) :
    ∀ (st : ListSt W F) (v : β) (st' : ListSt W F),
      (v, st') ∈ (ProbOracleComp.runWith (eagerListHandler α) prog st).support →
      st'.roList.length ≤ st.roList.length + N := by
  induction hN with
  | pure a n =>
    intro st v st' hm
    simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rw [hm.2]
    omega
  | liftBind q cont n hcont ih =>
    intro st v st' hm
    cases q with
    | inl m =>
      change (v, st') ∈ (ProbOracleComp.runWith (eagerListHandler α)
        (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) st).support at hm
      rw [runWith_bind, runWith_sample, ProbComp.eval_unifFin, PMF.bind_map,
        PMF.mem_support_bind_iff] at hm
      obtain ⟨c, _, hc⟩ := hm
      simpa using ih c st v st' hc
    | inr q' =>
      change (v, st') ∈ (ProbOracleComp.runWith (eagerListHandler α)
        (ProbOracleComp.query q' >>= cont) st).support at hm
      rw [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨r, st1⟩, h1, h2⟩ := hm
      have hrec := ih r st1 v st' h2
      cases q' with
      | inl w =>
        dsimp only [eagerListHandler, inlCost, Sum.elim_inr] at h1 ⊢
        cases hw : st.cache w <;> simp only [hw, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
        · rw [h1.2] at hrec
          simp only [List.length_append, List.length_singleton] at hrec
          omega
        · rw [h1.2] at hrec
          omega
      | inr w =>
        dsimp only [eagerListHandler, inlCost, Sum.elim_inr] at h1 ⊢
        cases hw : st.cache w <;> simp only [hw, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1 <;>
          (rw [h1.2] at hrec; omega)

omit [Field F] [AddCommGroup G₁] [Module F G₁] [DecidableEq Salt] in
/-- When `st.roCount + N <= targetIdx`, `lazyHandler ($t F) targetIdx` never reaches `targetIdx`
and coincides with `lazyHandler (PMF.pure c) targetIdx` for every `c`. -/
public theorem runWith_lazyHandler_unreached [Fintype F] [Nonempty F] [DecidableEq W]
    {β : Type} {N targetIdx : ℕ}
    (c : F) {prog : ProbOracleComp (fun _ : W ⊕ W => F) β}
    (hN : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) inlCost) prog N) :
    ∀ (st : LazySt W F), st.roCount + N ≤ targetIdx →
      ProbOracleComp.runWith (lazyHandler (PMF.uniformOfFintype F) targetIdx) prog st =
        ProbOracleComp.runWith (lazyHandler (PMF.pure c) targetIdx) prog st := by
  induction hN with
  | pure a n =>
    intro st _
    simp [runWith_pure]
  | liftBind q cont n hcont ih =>
    intro st hle
    cases q with
    | inl m =>
      change ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) st =
        ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) st
      rw [runWith_bind, runWith_bind, runWith_sample, runWith_sample, ProbComp.eval_unifFin,
        PMF.bind_map, PMF.bind_map]
      exact congrArg ((PMF.uniformOfFintype (Fin (m + 1))).bind ·)
        (funext fun r => ih r st (by simpa using hle))
    | inr q' =>
      change ProbOracleComp.runWith _
          (ProbOracleComp.query (spec := fun _ : W ⊕ W => F) q' >>= cont) st =
        ProbOracleComp.runWith _
          (ProbOracleComp.query (spec := fun _ : W ⊕ W => F) q' >>= cont) st
      rw [runWith_bind, runWith_bind, runWith_query, runWith_query]
      cases q' with
      | inl w =>
        dsimp only [lazyHandler, inlCost, Sum.elim_inr] at hle ⊢
        have hne : st.roCount ≠ targetIdx := by omega
        cases hw : st.cache w with
        | some v =>
          simp only [PMF.pure_bind]
          exact ih v st (by omega)
        | none =>
          simp only [hne, and_false, ↓reduceIte, PMF.bind_map, Function.comp_def]
          exact congrArg ((PMF.uniformOfFintype F).bind ·)
            (funext fun v => ih v _ (by dsimp only; omega))
      | inr w =>
        dsimp only [lazyHandler, inlCost, Sum.elim_inr] at hle ⊢
        cases hw : st.cache w with
        | some v =>
          simp only [PMF.pure_bind]
          exact ih v _ (by dsimp only; omega)
        | none =>
          simp only [PMF.bind_map, Function.comp_def]
          exact congrArg ((PMF.uniformOfFintype F).bind ·)
            (funext fun v => ih v _ (by dsimp only; omega))

omit [Field F] [AddCommGroup G₁] [Module F G₁] [DecidableEq Salt] in
/-- When `st.roCount + N <= targetIdx`, `lazyHandler (PMF.pure c) targetIdx` never plants or
aborts. -/
public theorem runWith_lazyHandler_unreached_noAbort [Fintype F] [Nonempty F] [DecidableEq W]
    {β : Type} {N targetIdx : ℕ} (c : F) {prog : ProbOracleComp (fun _ : W ⊕ W => F) β}
    (hN : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) inlCost) prog N) :
    ∀ (st : LazySt W F), st.roCount + N ≤ targetIdx → st.planted = none → st.aborted = false →
      ∀ v st', (v, st') ∈ (ProbOracleComp.runWith (lazyHandler (PMF.pure c) targetIdx) prog
        st).support → st'.planted = none ∧ st'.aborted = false := by
  induction hN with
  | pure a n =>
    intro st _ hpl hab v st' hm
    simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hm.2 ▸ ⟨hpl, hab⟩
  | liftBind q cont n hcont ih =>
    intro st hle hpl hab v st' hm
    cases q with
    | inl m =>
      change (v, st') ∈ (ProbOracleComp.runWith (lazyHandler (PMF.pure c) targetIdx)
        (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) st).support at hm
      rw [runWith_bind, runWith_sample, ProbComp.eval_unifFin, PMF.bind_map,
        PMF.mem_support_bind_iff] at hm
      obtain ⟨r, _, hr⟩ := hm
      exact ih r st (by simpa using hle) hpl hab v st' hr
    | inr q' =>
      change (v, st') ∈ (ProbOracleComp.runWith (lazyHandler (PMF.pure c) targetIdx)
        (ProbOracleComp.query q' >>= cont) st).support at hm
      rw [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨r, st1⟩, h1, h2⟩ := hm
      cases q' with
      | inl w =>
        dsimp only [lazyHandler, inlCost, Sum.elim_inr] at hle h1
        have hne : st.roCount ≠ targetIdx := by omega
        cases hw : st.cache w <;> simp only [hw, hne, and_false, ↓reduceIte] at h1
        · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at h1
          obtain ⟨_, _, _, hst1⟩ := h1
          exact ih r st1 (by rw [← hst1]; dsimp only; omega) (by rw [← hst1]; exact hpl)
            (by rw [← hst1]; exact hab) v st' h2
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
          exact ih r st1 (by rw [h1.2]; omega) (h1.2 ▸ hpl) (h1.2 ▸ hab) v st' h2
      | inr w =>
        dsimp only [lazyHandler, inlCost, Sum.elim_inr] at hle h1
        cases hw : st.cache w <;>
          simp only [hw, hpl, hab, Option.map_none, reduceCtorEq, decide_false, Bool.or_false] at h1
        · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at h1
          obtain ⟨_, _, _, hst1⟩ := h1
          exact ih r st1 (by rw [← hst1]; dsimp only; omega) (by rw [← hst1])
            (by rw [← hst1]) v st' h2
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
          exact ih r st1 (by rw [h1.2]; dsimp only; omega) (by rw [h1.2]) (by rw [h1.2]) v st' h2

end CostBounds

end Cslib.Crypto.AIROM.SaltedPEKS
