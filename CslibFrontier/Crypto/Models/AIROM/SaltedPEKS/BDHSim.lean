/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.BDHLazy
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Lazy-to-Eager BDH Simulator Coupling for Salted PEKS

Internal helper module proving Coupling 3 of the BDOP04 BDH reduction:
1. `runWith_lazyHandler_pure_eq_lazySim`: forgets the planted keyword's cache entry from
   `lazyHandler (PMF.pure c) targetIdx` to obtain `lazySimHandler c targetIdx`.
2. `runWith_lazySim_eq_eager`: relates `lazySimHandler c targetIdx` to eager `alpha <- (W -> F)`
   running `eagerSimHandler alpha c targetIdx` via `RandomOracle.answer_complete`.
3. `runWith_eagerSim_eq_saltedPEKSSimLoop`: proves that running `peksWProg` under
   `eagerSimHandler alpha c targetIdx` and projecting `(res, st) |-> if st.aborted then none else
   some res.2` equals `ProbComp.eval (saltedPEKSSimLoop ... (c * g) targetIdx ...)`.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp Cslib.RandomOracle

section SimCoupling

variable {F W : Type} [Fintype F] [Nonempty F] [DecidableEq W]

/-- State of the BDH simulator handler: unplanted keyword table `cache`, fresh `Sum.inl` count
`roCount`, planted keyword `planted` (not stored in `cache`), and sticky abort flag `aborted`. -/
public structure SimSt (W F : Type) where
  /-- Partial table of unplanted keywords. -/
  cache : Cache (fun _ : W => F)
  /-- Count of fresh `Sum.inl` queries processed so far. -/
  roCount : ℕ
  /-- Planted keyword at `targetIdx`, if reached. -/
  planted : Option W
  /-- Sticky flag set iff a trapdoor (`Sum.inr`) query hit the planted keyword. -/
  aborted : Bool

/-- Lazy BDH simulator handler for fixed planted scalar `c` (never inserts the planted keyword
into `cache`). -/
@[expose] public noncomputable def lazySimHandler (c : F) (targetIdx : ℕ) :
    (W ⊕ W) → StateT (SimSt W F) PMF F
  | Sum.inl w, st =>
    if st.planted = some w then PMF.pure (c, st)
    else match st.cache w with
      | some v => PMF.pure (v, st)
      | none =>
        if st.planted = none ∧ st.roCount = targetIdx then
          PMF.pure (c, ⟨st.cache, st.roCount + 1, some w, st.aborted⟩)
        else
          (PMF.uniformOfFintype F).map fun v => (v, ⟨Function.update st.cache w (some v),
            st.roCount + 1, st.planted, st.aborted⟩)
  | Sum.inr w, st =>
    if st.planted = some w then PMF.pure (c, ⟨st.cache, st.roCount, st.planted, true⟩)
    else match st.cache w with
      | some v => PMF.pure (v, st)
      | none =>
        (PMF.uniformOfFintype F).map fun v => (v, ⟨Function.update st.cache w (some v),
          st.roCount, st.planted, st.aborted⟩)

/-- Eager BDH simulator handler for fixed table `alpha` and planted scalar `c`. -/
@[expose] public noncomputable def eagerSimHandler (α : W → F) (c : F) (targetIdx : ℕ) :
    (W ⊕ W) → StateT (SimSt W F) PMF F
  | Sum.inl w, st =>
    if st.planted = some w then PMF.pure (c, st)
    else match st.cache w with
      | some _ => PMF.pure (α w, st)
      | none =>
        if st.planted = none ∧ st.roCount = targetIdx then
          PMF.pure (c, ⟨st.cache, st.roCount + 1, some w, st.aborted⟩)
        else
          PMF.pure (α w, ⟨Function.update st.cache w (some (α w)), st.roCount + 1,
            st.planted, st.aborted⟩)
  | Sum.inr w, st =>
    if st.planted = some w then PMF.pure (c, ⟨st.cache, st.roCount, st.planted, true⟩)
    else match st.cache w with
      | some _ => PMF.pure (α w, st)
      | none =>
        PMF.pure (α w, ⟨Function.update st.cache w (some (α w)), st.roCount,
          st.planted, st.aborted⟩)

/-- Project `LazySt` onto `SimSt` by erasing the planted keyword from `cache`. -/
@[expose] public def lazyToSim (st : LazySt W F) : SimSt W F :=
  ⟨match st.planted with
    | none => st.cache
    | some (wp, _) => Function.update st.cache wp none,
   st.roCount, st.planted.map Prod.fst, st.aborted⟩

private def lazyPureInv (c : F) (st : LazySt W F) : Prop :=
  ∀ wp val, st.planted = some (wp, val) → val = c ∧ st.cache wp = some c

omit [Fintype F] [Nonempty F] in
private theorem lazyPureInv_update {c : F} {st : LazySt W F} (hinv : lazyPureInv c st)
    {w : W} (hw : st.cache w = none) {v : F} {rc : ℕ} {ab : Bool} :
    lazyPureInv c ⟨Function.update st.cache w (some v), rc, st.planted, ab⟩ := by
  intro wp val hpl
  obtain ⟨rfl, hcw⟩ := hinv wp val hpl
  have hne : wp ≠ w := fun h => by
    rw [h, hw] at hcw
    simp at hcw
  exact ⟨rfl, by simp [hne, hcw]⟩

private theorem lazyHandler_pure_inv (c : F) (targetIdx : ℕ) :
    ∀ q (st : LazySt W F), lazyPureInv c st → ∀ v st',
      (v, st') ∈ (lazyHandler (PMF.pure c) targetIdx q st).support → lazyPureInv c st' := by
  intro q st hinv v st' hm
  cases q with
  | inl w =>
    dsimp only [lazyHandler] at hm
    cases hw : st.cache w with
    | some _ =>
      simp only [hw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      exact hm.2 ▸ hinv
    | none =>
      simp only [hw] at hm
      by_cases hp : st.planted = none ∧ st.roCount = targetIdx
      · simp only [hp, and_self, ↓reduceIte, PMF.pure_map, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hm
        intro wp val hpl
        rw [hm.2] at hpl
        rcases Prod.mk.inj (Option.some.inj hpl) with ⟨rfl, rfl⟩
        rw [hm.2]
        exact ⟨rfl, by simp⟩
      · simp only [hp, ↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
        obtain ⟨_, _, _, hst⟩ := hm
        exact hst ▸ lazyPureInv_update hinv hw
  | inr w =>
    dsimp only [lazyHandler] at hm
    cases hw : st.cache w with
    | some _ =>
      simp only [hw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      intro wp val hpl
      rw [hm.2] at hpl ⊢
      exact hinv wp val hpl
    | none =>
      simp only [hw, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
      obtain ⟨_, _, _, hst⟩ := hm
      exact hst ▸ lazyPureInv_update hinv hw

private theorem lazyHandler_pure_map_step (c : F) (targetIdx : ℕ) (q : W ⊕ W) (st : LazySt W F)
    (hinv : lazyPureInv c st) :
    (lazyHandler (PMF.pure c) targetIdx q st).map (fun x => (x.1, lazyToSim x.2)) =
      lazySimHandler c targetIdx q (lazyToSim st) := by
  have hcomm {w wp : W} (hne : w ≠ wp) (rc : ℕ) (ab : Bool) :
      (PMF.uniformOfFintype F).map (fun v => (v, (⟨Function.update (Function.update st.cache w
          (some v)) wp none, rc, some wp, ab⟩ : SimSt W F))) =
      (PMF.uniformOfFintype F).map (fun v => (v, (⟨Function.update (Function.update st.cache wp
          none) w (some v), rc, some wp, ab⟩ : SimSt W F))) :=
    congrArg (fun fn => PMF.map fn _) (funext fun _ =>
      Prod.ext rfl (by simp [Function.update_comm hne]))
  cases q with
  | inl w =>
    dsimp only [lazyHandler, lazySimHandler, lazyToSim]
    cases hpl : st.planted with
    | none =>
      simp only [Option.map_none, reduceCtorEq, ↓reduceIte, true_and]
      cases hw : st.cache w with
      | some _ => simp [hpl, PMF.pure_map]
      | none =>
        by_cases hr : st.roCount = targetIdx
        · have hupd : Function.update (Function.update st.cache w (some c)) w none = st.cache := by
            rw [Function.update_idem, ← hw, Function.update_eq_self]
          simp [hr, PMF.pure_map, hupd]
        · simp [hr, PMF.map_comp, Function.comp_def]
    | some p =>
      rcases p with ⟨wp, val⟩
      obtain ⟨rfl, hcw⟩ := hinv wp val hpl
      by_cases hww : w = wp
      · subst hww
        simp [hcw, hpl, PMF.pure_map]
      · simp only [Option.map_some, Option.some.injEq, Ne.symm hww, ↓reduceIte, reduceCtorEq,
          false_and, Function.update_of_ne hww]
        cases st.cache w with
        | some _ => simp [hpl, PMF.pure_map]
        | none =>
          simp only [PMF.map_comp, Function.comp_def]
          exact hcomm hww _ _
  | inr w =>
    dsimp only [lazyHandler, lazySimHandler, lazyToSim]
    cases hpl : st.planted with
    | none =>
      simp only [Option.map_none, reduceCtorEq, decide_false, Bool.or_false, ↓reduceIte]
      cases st.cache w <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
    | some p =>
      rcases p with ⟨wp, val⟩
      obtain ⟨rfl, hcw⟩ := hinv wp val hpl
      by_cases hww : w = wp
      · subst hww
        simp [hcw, PMF.pure_map]
      · simp only [Option.map_some, Option.some.injEq, Ne.symm hww, decide_false, Bool.or_false,
          ↓reduceIte, Function.update_of_ne hww]
        cases st.cache w with
        | some _ => simp [PMF.pure_map]
        | none =>
          simp only [PMF.map_comp, Function.comp_def]
          exact hcomm hww _ _

/-- Any planted value under `lazyHandler (PMF.pure c) k` equals `c`. -/
public theorem runWith_lazyHandler_pure_val_inv {α : Type} (c : F) (k : ℕ)
    (prog : ProbOracleComp (fun _ : W ⊕ W => F) α) :
    ∀ x st, (x, st) ∈ (ProbOracleComp.runWith (lazyHandler (PMF.pure c) k) prog
        ⟨fun _ => none, 0, none, false⟩).support →
      ∀ wp val, st.planted = some (wp, val) → val = c :=
  fun x st hm wp val hpl =>
    (runWith_invariant (lazyHandler (PMF.pure c) k) (lazyPureInv c)
      (lazyHandler_pure_inv c k) prog ⟨fun _ => none, 0, none, false⟩
      (fun _ _ h => by simp at h) x st hm wp val hpl).1

/-- **Coupling 3a:** Projecting `lazyHandler (PMF.pure c) targetIdx` via `lazyToSim` gives
`lazySimHandler c targetIdx`. -/
public theorem runWith_lazyHandler_pure_eq_lazySim {α : Type} (c : F) (targetIdx : ℕ)
    (prog : ProbOracleComp (fun _ : W ⊕ W => F) α) :
    (ProbOracleComp.runWith (lazyHandler (PMF.pure c) targetIdx) prog
        ⟨fun _ => none, 0, none, false⟩).map (fun p => (p.1, lazyToSim p.2)) =
      ProbOracleComp.runWith (lazySimHandler c targetIdx) prog ⟨fun _ => none, 0, none, false⟩ :=
  runWith_map_state_of_invariant (lazyHandler (PMF.pure c) targetIdx) (lazySimHandler c targetIdx)
    lazyToSim (lazyPureInv c) (lazyHandler_pure_inv c targetIdx)
    (lazyHandler_pure_map_step c targetIdx) prog ⟨fun _ => none, 0, none, false⟩
    (fun _ _ h => by simp at h)

private theorem lazySimHandler_complete_step [Fintype W] (c : F) (targetIdx : ℕ) (q : W ⊕ W)
    (s : SimSt W F) :
    let d : W → PMF F := fun _ => PMF.uniformOfFintype F
    let rel : SimSt W F → PMF (SimSt W F × (W → F)) := fun st =>
      (complete d st.cache).map fun α => (st, α)
    (lazySimHandler c targetIdx q s).bind (fun p => (rel p.2).map (p.1, ·)) =
    (rel s).bind fun p =>
      (eagerSimHandler p.2 c targetIdx q p.1).map fun x => (x.1, (x.2, p.2)) := by
  intro d rel
  have hpure (v : F) (upd : SimSt W F) (hc : upd.cache = s.cache) :
      (PMF.pure (v, upd)).bind (fun p => (rel p.2).map (p.1, ·)) =
        (complete d s.cache).bind fun α => PMF.pure (v, (upd, α)) := by
    simp [rel, hc, PMF.map]
  have hsome (w : W) (v : F) (hw : s.cache w = some v) (upd : SimSt W F)
      (hc : upd.cache = s.cache) :
      (PMF.pure (v, upd)).bind (fun p => (rel p.2).map (p.1, ·)) =
        (complete d s.cache).bind fun α => PMF.pure (α w, (upd, α)) := by
    simp only [rel, hc, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.map]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun α hα => by
      simp [complete_agrees d s.cache α hα w v hw]
  have hnone (w : W) (hw : s.cache w = none) (mk : F → SimSt W F)
      (hcache : ∀ v, (mk v).cache = Function.update s.cache w (some v)) :
      ((PMF.uniformOfFintype F).map fun v => (v, mk v)).bind (fun p => (rel p.2).map (p.1, ·)) =
        (complete d s.cache).bind fun α => PMF.pure (α w, (mk (α w), α)) := by
    have hac := answer_complete d s.cache w
    rw [answer, hw] at hac
    simpa only [rel, d, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def, hcache, PMF.map, PMF.bind_bind, PMF.pure_bind] using
      congrArg (PMF.map fun z : F × (W → F) => (z.1, (mk z.1, z.2))) hac
  simp only [rel, PMF.bind_map, Function.comp_def]
  cases q with
  | inl w =>
    dsimp only [lazySimHandler, eagerSimHandler]
    by_cases hpl : s.planted = some w
    · simpa only [hpl, ↓reduceIte, PMF.pure_map] using hpure c s rfl
    · simp only [hpl, ↓reduceIte]
      cases hw : s.cache w with
      | some v => simpa only [hw, PMF.pure_map] using hsome w v hw s rfl
      | none =>
        by_cases hp : s.planted = none ∧ s.roCount = targetIdx
        · simpa only [hw, hp, and_self, ↓reduceIte, PMF.pure_map] using
            hpure c ⟨s.cache, s.roCount + 1, some w, s.aborted⟩ rfl
        · simpa only [hw, hp, ↓reduceIte, PMF.pure_map] using
            hnone w hw
              (fun v => ⟨Function.update s.cache w (some v), s.roCount + 1, s.planted, s.aborted⟩)
              fun _ => rfl
  | inr w =>
    dsimp only [lazySimHandler, eagerSimHandler]
    by_cases hpl : s.planted = some w
    · simpa only [hpl, ↓reduceIte, PMF.pure_map] using
        hpure c ⟨s.cache, s.roCount, s.planted, true⟩ rfl
    · simp only [hpl, ↓reduceIte]
      cases hw : s.cache w with
      | some v => simpa only [hw, PMF.pure_map] using hsome w v hw s rfl
      | none =>
        simpa only [hw, PMF.pure_map] using
          hnone w hw
            (fun v => ⟨Function.update s.cache w (some v), s.roCount, s.planted, s.aborted⟩)
            fun _ => rfl

/-- **Coupling 3b:** `lazySimHandler c targetIdx` equals drawing `alpha <- uniformOracle W F` and
running `eagerSimHandler alpha c targetIdx`. -/
public theorem runWith_lazySim_eq_eager [Fintype W] {α : Type} (c : F) (targetIdx : ℕ)
    (prog : ProbOracleComp (fun _ : W ⊕ W => F) α) :
    ProbOracleComp.runWith (lazySimHandler c targetIdx) prog ⟨fun _ => none, 0, none, false⟩ =
      (uniformOracle W F).bind fun α =>
        ProbOracleComp.runWith (eagerSimHandler α c targetIdx) prog
          ⟨fun _ => none, 0, none, false⟩ := by
  let f₂ : (W ⊕ W) → StateT (SimSt W F × (W → F)) PMF F := fun q p =>
    (eagerSimHandler p.2 c targetIdx q p.1).map fun x => (x.1, (x.2, p.2))
  let rel : SimSt W F → PMF (SimSt W F × (W → F)) := fun s =>
    (complete (fun _ : W => PMF.uniformOfFintype F) s.cache).map fun α => (s, α)
  have hsim := runWith_simulation (lazySimHandler c targetIdx) f₂ rel
    (lazySimHandler_complete_step c targetIdx) prog ⟨fun _ => none, 0, none, false⟩
  rw [show rel ⟨fun _ => none, 0, none, false⟩ =
      (uniformOracle W F).map fun α => (⟨fun _ => none, 0, none, false⟩, α) by
        simp [rel, uniformOracle, complete_empty, PMF.pi_uniformOfFintype], PMF.bind_map] at hsim
  have hproj := congrArg (PMF.map fun (a, s, _) => (a, s)) hsim
  simp only [rel, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.mk.eta,
    show ∀ p : α × SimSt W F, (complete (fun _ : W => PMF.uniformOfFintype F) p.2.cache).map
      (fun _ => p) = PMF.pure p from fun p => PMF.map_const _ p, PMF.bind_pure] at hproj
  refine hproj.trans (congrArg ((uniformOracle W F).bind ·) (funext fun α => ?_))
  exact runWith_map_state_of_invariant f₂ (eagerSimHandler α c targetIdx) Prod.fst
    (fun p => p.2 = α) (fun _ ⟨_, _⟩ hα' _ _ hm => by
      obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff ..).mp hm
      exact (Prod.mk.inj (Prod.mk.inj heq).2).2.symm.trans hα')
    (fun _ ⟨_, _⟩ hα' => by
      subst hα'
      simp only [f₂, PMF.map_comp]
      exact PMF.map_id _)
    prog (⟨fun _ => none, 0, none, false⟩, α) rfl

end SimCoupling

/-! ### Coupling 3c: `eagerSimHandler` Matches `saltedPEKSSimLoop` -/

section SimLoopMatch

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [DecidableEq Salt] [DecidableEq W]

private def simToSt (α : W → F) (sim : SaltedPEKSSimState W Gₜ) : SimSt W F :=
  ⟨fun w => if sim.planted = some w then none else if w ∈ sim.seen then some (α w) else none,
    sim.roCount, sim.planted, false⟩

omit [Field F] in
private theorem simToSt_insert_seen (α : W → F) (sim : SaltedPEKSSimState W Gₜ) (w : W)
    (hpl : sim.planted ≠ some w) (hseen : w ∉ sim.seen) (rc : ℕ) (l2 : List Gₜ) :
    simToSt α ⟨w :: sim.seen, rc, sim.planted, l2⟩ =
      ⟨Function.update (simToSt α sim).cache w (some (α w)), rc, sim.planted, false⟩ := by
  simp only [simToSt, SimSt.mk.injEq, and_true]
  funext w'
  by_cases h : w' = w
  · subst h
    simp [hpl]
  · simp [h]

omit [Field F] in
private theorem simToSt_plant (α : W → F) (sim : SaltedPEKSSimState W Gₜ) (w : W)
    (hpl : sim.planted = none) (hseen : w ∉ sim.seen) (rc : ℕ) (l2 : List Gₜ) :
    simToSt α ⟨w :: sim.seen, rc, some w, l2⟩ =
      ⟨(simToSt α sim).cache, rc, some w, false⟩ := by
  simp only [simToSt, SimSt.mk.injEq, and_true]
  funext w'
  by_cases h : w' = w
  · subst h
    simp [hpl, hseen]
  · simp [h, hpl, Ne.symm h]

omit [Field F] in
private theorem runWith_eagerSim_aborted_map {β γ : Type} (α : W → F) (c : F) (targetIdx : ℕ)
    (prog : ProbOracleComp (fun _ : W ⊕ W => F) β) (st : SimSt W F) (hab : st.aborted = true)
    (f : β → γ) :
    (ProbOracleComp.runWith (eagerSimHandler α c targetIdx) prog st).map
      (fun p => if p.2.aborted then (none : Option γ) else some (f p.1)) = PMF.pure none := by
  have hinv := runWith_invariant (eagerSimHandler α c targetIdx) (fun s => s.aborted = true)
    (fun q s hs _ _ hm => by
      cases q with
      | inl w =>
        dsimp only [eagerSimHandler] at hm
        by_cases hpl : s.planted = some w
        · simp only [hpl, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          exact hm.2 ▸ hs
        · simp only [hpl, ↓reduceIte] at hm
          cases hcw : s.cache w with
          | some _ =>
            simp only [hcw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            exact hm.2 ▸ hs
          | none =>
            simp only [hcw] at hm
            split_ifs at hm <;> (
              simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              exact hm.2 ▸ hs)
      | inr w =>
        dsimp only [eagerSimHandler] at hm
        by_cases hpl : s.planted = some w
        · simp only [hpl, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          exact hm.2 ▸ rfl
        · simp only [hpl, ↓reduceIte] at hm
          cases hcw : s.cache w <;>
            simp only [hcw, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm <;>
            exact hm.2 ▸ hs)
    prog st hab
  rw [PMF.map]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure none) fun ⟨x, s'⟩ hm => by
    simp [hinv x s' hm]).trans (PMF.bind_const _ _)

private theorem runWith_eagerSim_simulateState {β : Type}
    (g : G₁) (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) (c : F) (targetIdx : ℕ)
    (prog : ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) β) :
    ∀ (sim : SaltedPEKSSimState W Gₜ),
      ProbOracleComp.runWith (eagerSimHandler α c targetIdx)
          ((simulateState (wSimHandler g a H0 v1 f2) prog).run sim.log2) (simToSt α sim) =
        (ProbComp.eval ((ProbOracleComp.runState prog
          (saltedPEKSSimOracle g a H0 α v1 f2 (c • g) targetIdx)).run sim)).map
          fun z => ((z.1, z.2.log2), simToSt α z.2) := by
  induction prog using OracleComp.induction with
  | pure v =>
    intro sim
    simp [simulateState_pure, StateT.run_pure, runWith_pure, runState_pure, ProbComp.eval_pure,
      PMF.pure_map]
  | query_bind q cont ih =>
    intro sim
    cases q with
    | inl m =>
      have hbind : PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := rfl
      rw [hbind, simulateState_bind, StateT.run_bind, simulateState_sample, StateT.run_lift,
        runWith_bind, runWith_bind, runWith_sample, runState_bind, StateT.run_bind,
        runState_sample, StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_bind,
        ProbComp.eval_unifFin, PMF.bind_bind, PMF.map_bind, PMF.bind_bind]
      simp only [runWith_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun c0 => ih c0 sim)
    | inr d =>
      have hbind : PFunctor.FreeM.bind (OracleComp.query (Sum.inr d)) cont =
          ProbOracleComp.query (spec := fun _ : SaltedPEKSDomain Salt W Gₜ =>
            SaltedPEKSOut G₁ Tag) d >>= cont := rfl
      rw [hbind, simulateState_bind, simulateState_query, StateT.run_bind, runState_bind,
        runState_query, StateT.run_bind]
      dsimp only [StateT.run, wSimHandler, saltedPEKSSimOracle]
      rcases d with ⟨a', w | t⟩
      · by_cases ha : a' = a
        · subst ha
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, bind_assoc, pure_bind, runWith_bind,
            runWith_query, ProbComp.eval_bind]
          dsimp only [eagerSimHandler]
          by_cases hpl : sim.planted = some w
          · simpa only [StateT.run, simToSt, hpl, ↓reduceIte, PMF.pure_bind, ProbComp.eval_pure,
              runWith_pure] using ih (c • g, v1 w) sim
          · by_cases hseen : w ∈ sim.seen
            · simpa only [StateT.run, simToSt, hpl, hseen, ↓reduceIte, PMF.pure_bind,
                ProbComp.eval_pure, runWith_pure] using ih (α w • g, v1 w) sim
            · by_cases hp : sim.planted = none ∧ sim.roCount = targetIdx
              · have hih := ih (c • g, v1 w) ⟨w :: sim.seen, sim.roCount + 1, some w, sim.log2⟩
                rw [simToSt_plant α sim w hp.1 hseen (sim.roCount + 1) sim.log2] at hih
                simpa only [StateT.run, simToSt, hpl, hseen, hp, and_self, reduceCtorEq, ↓reduceIte,
                  PMF.pure_bind, ProbComp.eval_pure, runWith_pure] using hih
              · have hih := ih (α w • g, v1 w) ⟨w :: sim.seen, sim.roCount + 1, sim.planted,
                  sim.log2⟩
                rw [simToSt_insert_seen α sim w hpl hseen (sim.roCount + 1) sim.log2] at hih
                simpa only [StateT.run, simToSt, hpl, hseen, hp, ↓reduceIte, PMF.pure_bind,
                  ProbComp.eval_pure, runWith_pure] using hih
        · simpa only [StateT.run, ha, ne_eq, not_false_eq_true, ↓reduceIte, pure_bind, runWith_bind,
            runWith_pure, PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_pure] using
            ih (H0 (a', Sum.inl w)) sim
      · by_cases ha : a' = a
        · subst ha
          simpa only [StateT.run, simToSt, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind,
            runWith_bind, runWith_pure, PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_pure] using
            ih (f2 t) ⟨sim.seen, sim.roCount, sim.planted, t :: sim.log2⟩
        · simpa only [StateT.run, ha, ne_eq, not_false_eq_true, ↓reduceIte, pure_bind, runWith_bind,
            runWith_pure, PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_pure] using
            ih (H0 (a', Sum.inr t)) sim

omit [Field F] in
private theorem eagerSim_trapdoor_step {β γ : Type} (α : W → F) (c : F) (targetIdx : ℕ)
    (sim : SaltedPEKSSimState W Gₜ) (w : W) (f : β → γ)
    (k : F → ProbOracleComp (fun _ : W ⊕ W => F) β) (rhs : PMF (Option γ))
    (hrec : ∀ sim'', sim'' = ⟨if w ∈ sim.seen then sim.seen else w :: sim.seen,
        sim.roCount, sim.planted, sim.log2⟩ → sim.planted ≠ some w →
      (ProbOracleComp.runWith (eagerSimHandler α c targetIdx) (k (α w)) (simToSt α sim'')).map
        (fun p => if p.2.aborted then none else some (f p.1)) = rhs) :
    (ProbOracleComp.runWith (eagerSimHandler α c targetIdx)
      (ProbOracleComp.query (Sum.inr w) >>= k) (simToSt α sim)).map
      (fun p => if p.2.aborted then none else some (f p.1)) =
      if sim.planted = some w then PMF.pure none else rhs := by
  rw [runWith_bind, runWith_query, PMF.map_bind]
  dsimp only [eagerSimHandler]
  by_cases hpl : sim.planted = some w
  · simp only [simToSt, hpl, ↓reduceIte, PMF.pure_bind]
    exact runWith_eagerSim_aborted_map α c targetIdx _ _ rfl f
  · by_cases hseen : w ∈ sim.seen
    · simpa only [simToSt, hpl, hseen, ↓reduceIte, PMF.pure_bind] using
        hrec sim (by simp [hseen]) hpl
    · have hst := simToSt_insert_seen α sim w hpl hseen sim.roCount sim.log2
      have h := hrec ⟨w :: sim.seen, sim.roCount, sim.planted, sim.log2⟩ (by simp [hseen]) hpl
      rw [hst] at h
      simpa only [simToSt, hpl, hseen, ↓reduceIte, PMF.pure_bind] using h

private theorem runWith_eagerSim_postLoop (g pk : G₁) (forbid : Req → W → Bool) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) (c : F) (targetIdx : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (req : Req) :
    ∀ (rem : ℕ) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (sim : SaltedPEKSSimState W Gₜ),
      (ProbOracleComp.runWith (eagerSimHandler α c targetIdx)
          (peksWPostProg g pk forbid a H0 v1 f2 B req rem st sim.log2) (simToSt α sim)).map
          (fun p => if p.2.aborted then none else some p.1) =
        ProbComp.eval (saltedPEKSSimPostLoop g pk forbid a H0 α v1 f2 (c • g) targetIdx B req
          rem st sim)
  | 0, st, sim => by
    rw [peksWPostProg, saltedPEKSSimPostLoop, runWith_bind, runWith_eagerSim_simulateState,
      ProbComp.eval_bind, PMF.map_bind, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => by
      simp [runWith_pure, simToSt, ProbComp.eval_pure])
  | rem' + 1, st, sim => by
    rw [peksWPostProg, saltedPEKSSimPostLoop, runWith_bind, runWith_eagerSim_simulateState,
      ProbComp.eval_bind, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨resp, sim'⟩ => ?_)
    dsimp only [Function.comp_def]
    cases resp with
    | guess _ => simp [runWith_pure, simToSt, ProbComp.eval_pure]
    | challenge _ _ => simp [runWith_pure, simToSt, ProbComp.eval_pure]
    | trapdoor w st' =>
      by_cases hf : forbid req w
      · simp [hf, runWith_pure, simToSt, ProbComp.eval_pure]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, apply_ite ProbComp.eval, ProbComp.eval_pure]
        simpa only [runWith_bind, runWith_query, PMF.map_bind, id_eq] using
          eagerSim_trapdoor_step α c targetIdx sim' w id
          (fun k => peksWPostProg g pk forbid a H0 v1 f2 B req rem'
            (some (st', .inl (k • pk))) sim'.log2) _
          fun sim'' hsim'' _ => by
            subst hsim''
            exact runWith_eagerSim_postLoop g pk forbid a H0 α v1 f2 c
              targetIdx B req rem' (some (st', .inl (α w • pk)))
              ⟨if w ∈ sim'.seen then sim'.seen else w :: sim'.seen,
                sim'.roCount, sim'.planted, sim'.log2⟩

private theorem runWith_eagerSim_loop_aux [Fintype Tag] [Nonempty Tag]
    (g pk u : G₁) (forbid : Req → W → Bool) (sel : Req → W) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) (c : F) (targetIdx : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ∀ (rem : ℕ) (wlog : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (sim : SaltedPEKSSimState W Gₜ),
      (ProbOracleComp.runWith (eagerSimHandler α c targetIdx)
          (peksWProg g pk u forbid sel a H0 v1 f2 B rem wlog st sim.log2) (simToSt α sim)).map
          (fun ((_, log2), st') => if st'.aborted then none else some log2) =
        ProbComp.eval (saltedPEKSSimLoop g pk u forbid a H0 α v1 f2 (c • g) targetIdx B rem wlog
          st sim)
  | rem, wlog, st, sim => by
    rw [peksWProg, saltedPEKSSimLoop, runWith_bind, runWith_eagerSim_simulateState,
      ProbComp.eval_bind, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨resp, sim'⟩ => ?_)
    dsimp only [Function.comp_def]
    cases resp with
    | guess _ => simp [runWith_pure, simToSt, ProbComp.eval_pure]
    | challenge req stStar =>
      by_cases hok : wlog.all (fun w => !forbid req w)
      · simp only [hok, ↓reduceIte, runWith_bind, runWith_sample, ProbComp.eval_bind,
          ProbComp.eval_uniform, PMF.map_bind, PMF.bind_map, Function.comp_def]
        refine congrArg ((PMF.uniformOfFintype Tag).bind ·) (funext fun tagStar => ?_)
        simpa only [runWith_pure, PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.map,
          Function.comp_def] using
          runWith_eagerSim_postLoop g pk forbid a H0 α v1 f2 c targetIdx B req rem
            (some (stStar, .inr ⟨u, tagStar⟩)) sim'
      · simp [hok, runWith_pure, simToSt, ProbComp.eval_pure]
    | trapdoor w st' =>
      cases rem with
      | zero => simp [runWith_pure, simToSt, ProbComp.eval_pure]
      | succ rem' =>
        simp only [apply_ite ProbComp.eval, ProbComp.eval_pure]
        simpa only [runWith_bind, runWith_query, PMF.map_bind] using
          eagerSim_trapdoor_step α c targetIdx sim' w Prod.snd
          (fun k => peksWProg g pk u forbid sel a H0 v1 f2 B rem' (w :: wlog)
            (some (st', .inl (k • pk))) sim'.log2) _
          fun sim'' hsim'' _ => by
            subst hsim''
            exact runWith_eagerSim_loop_aux g pk u forbid sel a H0 α v1 f2
              c targetIdx B rem' (w :: wlog) (some (st', .inl (α w • pk)))
              ⟨if w ∈ sim'.seen then sim'.seen else w :: sim'.seen,
                sim'.roCount, sim'.planted, sim'.log2⟩

/-- **Coupling 3c:** Running `peksWProg` under `eagerSimHandler alpha c targetIdx` from the empty
state and projecting `(res, st) |-> if st.aborted then none else some res.2` equals
`ProbComp.eval (saltedPEKSSimLoop ... (c * g) targetIdx ...)`. -/
public theorem runWith_eagerSim_eq_saltedPEKSSimLoop [Fintype Tag] [Nonempty Tag]
    (g pk u : G₁) (forbid : Req → W → Bool) (sel : Req → W) (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag) (c : F) (targetIdx : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (q : ℕ) :
    (ProbOracleComp.runWith (eagerSimHandler α c targetIdx)
        (peksWProg g pk u forbid sel a H0 v1 f2 B q [] none [])
        ⟨fun _ => none, 0, none, false⟩).map
        (fun ((_, log2), st) => if st.aborted then none else some log2) =
      ProbComp.eval (saltedPEKSSimLoop g pk u forbid a H0 α v1 f2 (c • g) targetIdx B q []
        none ⟨[], 0, none, []⟩) := by
  have h0 : (⟨fun _ => none, 0, none, false⟩ : SimSt W F) =
      simToSt α (⟨[], 0, none, []⟩ : SaltedPEKSSimState W Gₜ) := by
    simp [simToSt]
  rw [h0]
  exact runWith_eagerSim_loop_aux g pk u forbid sel a H0 α v1 f2 c targetIdx B q [] none
    ⟨[], 0, none, []⟩

end SimLoopMatch

end Cslib.Crypto.AIROM.SaltedPEKS
