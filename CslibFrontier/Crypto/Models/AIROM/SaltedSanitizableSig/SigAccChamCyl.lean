/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SigAccProg
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Chameleon-Slice Planting and Simulation Lifting for Signer-Accountability

Internal proof scaffolding for `SigAccCham.lean` (not re-exported by the umbrella module). Defines
the `(a, .cham ...)` slice embedding `chamEmbed`, oracle planting `plantCham`, programmed-table
invariant `ProgInv`, programmed-coordinate independence
`run_sigAccProgModeLoop_update_cham_of_mem_prog`, and the query-bounded `SaltedSlice.cylSum`
simulation coupling `chamCyl_simulateState_sub_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section ChamCyl

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype R] [DecidableEq Salt] [DecidableEq FixMsg] [DecidableEq MutMsg]
  [DecidableEq R]

/-- Embedding of chameleon inputs into the `(a, .cham ...)` oracle slice. -/
@[expose] public def chamEmbed (a : Salt) (u : ChamInput FixMsg MutMsg R) :
    Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R :=
  (a, .cham u)

omit [AddCommGroup R] [Fintype R] [DecidableEq Salt] [DecidableEq FixMsg] [DecidableEq MutMsg]
  [DecidableEq R] in
/-- `chamEmbed a` is injective. -/
public theorem chamEmbed_injective (a : Salt) :
    Function.Injective (chamEmbed (SanPK := SanPK) (Nonce := Nonce) (FixMsg := FixMsg)
      (MutMsg := MutMsg) (R := R) a) := by
  intro u1 u2 h
  simpa [chamEmbed] using h

/-- Replaces the `(a, .cham ...)` slice of `H` with `g`. -/
@[expose] public def plantCham (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (g : ChamInput FixMsg MutMsg R → R) :
    Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R
  | (a', .cham u) => if a' = a then g u else H (a', .cham u)
  | q => H q

omit [AddCommGroup R] [Fintype R] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R] in
/-- `Function.extend (chamEmbed a) g H` coincides pointwise with `plantCham a H g`. -/
public theorem extend_eq_plantCham (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (g : ChamInput FixMsg MutMsg R → R) :
    Function.extend (chamEmbed a) g H = plantCham a H g := by
  funext ⟨a', q'⟩
  cases q' with
  | cham u =>
    by_cases ha : a' = a
    · rw [ha]
      simpa [chamEmbed, plantCham] using
        (chamEmbed_injective (SanPK := SanPK) (Nonce := Nonce) a).extend_apply g H u
    · have hnot : ¬ ∃ u0, chamEmbed (SanPK := SanPK) (Nonce := Nonce) a u0 = (a', .cham u) := by
        rintro ⟨_, h⟩
        exact ha (congrArg Prod.fst h).symm
      simp [plantCham, ha, Function.extend_apply' _ _ _ hnot]
  | sig pkSan fm tc h =>
    have hnot : ¬ ∃ u0 : ChamInput FixMsg MutMsg R,
        chamEmbed (SanPK := SanPK) (Nonce := Nonce) a u0 = (a', .sig pkSan fm tc h) := by
      rintro ⟨_, h0⟩
      cases h0
    simp [plantCham, Function.extend_apply' _ _ _ hnot]
  | com x =>
    have hnot : ¬ ∃ u0 : ChamInput FixMsg MutMsg R,
        chamEmbed (SanPK := SanPK) (Nonce := Nonce) a u0 = (a', .com x) := by
      rintro ⟨_, h0⟩
      cases h0
    simp [plantCham, Function.extend_apply' _ _ _ hnot]
  | tag x fm mm =>
    have hnot : ¬ ∃ u0 : ChamInput FixMsg MutMsg R,
        chamEmbed (SanPK := SanPK) (Nonce := Nonce) a u0 = (a', .tag x fm mm) := by
      rintro ⟨_, h0⟩
      cases h0
    simp [plantCham, Function.extend_apply' _ _ _ hnot]

/-- Invariant linking the programmed `.cham` table `pst.prog` to the reference slice `g0`. -/
@[expose] public def ProgInv (pst : SigAccProgState FixMsg MutMsg R)
    (g0 : ChamInput FixMsg MutMsg R → R) : Prop :=
  ∀ u v, lookupProg u pst.prog = some v → u ∈ pst.seen ∧ g0 u = v

omit [AddCommGroup R] [Fintype R] in
private theorem run_simulateState_update_cham_of_mem_prog (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (u : ChamInput FixMsg MutMsg R) (g : ChamInput FixMsg MutMsg R → R) (y : R) :
    ∀ {α : Type}
      (p : ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α)
      (pst : SigAccProgState FixMsg MutMsg R),
      (lookupProg u pst.prog).isSome →
      ((ProbOracleComp.simulateState (sigAccProgHandler a) p).run pst).run
          (fun q => pure (plantCham a H (Function.update g u y) q)) =
        ((ProbOracleComp.simulateState (sigAccProgHandler a) p).run pst).run
          (fun q => pure (plantCham a H g q)) := by
  intro α p
  induction p using OracleComp.induction with
  | pure v =>
    intro _ _
    rfl
  | query_bind q cont ih =>
    intro pst hmem
    cases q with
    | inl d =>
      change ((ProbOracleComp.simulateState (sigAccProgHandler a)
        (ProbOracleComp.sample (ProbComp.unifFin d) >>= cont)).run pst).run _ =
        ((ProbOracleComp.simulateState (sigAccProgHandler a)
          (ProbOracleComp.sample (ProbComp.unifFin d) >>= cont)).run pst).run _
      simp only [simulateState_bind, simulateState_sample, StateT.run_bind]
      simp only [StateT.run, StateT.lift, run_bind, run_sample, bind_assoc, pure_bind]
      exact congrArg _ (funext fun c => ih c pst hmem)
    | inr q =>
      change ((ProbOracleComp.simulateState (sigAccProgHandler a)
        (ProbOracleComp.query q >>= cont)).run pst).run _ =
        ((ProbOracleComp.simulateState (sigAccProgHandler a)
          (ProbOracleComp.query q >>= cont)).run pst).run _
      simp only [simulateState_bind, simulateState_query, StateT.run_bind]
      simp only [StateT.run, run_bind]
      rcases q with ⟨a', q'⟩
      cases q' with
      | cham u' =>
        unfold sigAccProgHandler
        by_cases ha : a' = a
        · subst a'
          by_cases hu : u' = u
          · subst u'
            rcases Option.isSome_iff_exists.mp hmem with ⟨w, hw⟩
            simp only [↓reduceIte, hw, run_pure, pure_bind]
            exact ih w pst hmem
          · simp only [↓reduceIte]
            cases hlu : lookupProg u' pst.prog with
            | some w =>
              simp only [run_pure, pure_bind]
              exact ih w pst hmem
            | none =>
              simp only [run_bind, run_query, run_pure, pure_bind, plantCham, ↓reduceIte,
                Function.update_of_ne hu]
              exact ih (g u') ⟨if u' ∈ pst.seen then pst.seen else u' :: pst.seen, pst.prog⟩ hmem
        · simp only [ha, ↓reduceIte, run_bind, run_query, run_pure, pure_bind, plantCham]
          exact ih (H (a', .cham u')) pst hmem
      | sig _ _ _ _ | com _ | tag _ _ _ =>
        simp only [sigAccProgHandler, run_bind, run_query, run_pure, pure_bind, plantCham]
        exact ih (H (a', _)) pst hmem

/-- Once `u` is programmed in `pst.prog`, `sigAccProgModeLoop` never reads the underlying
`(a, .cham u)` coordinate of `g`. -/
private theorem run_sigAccProgModeLoop_update_cham_of_mem_prog
    (mode : SigAccMode) (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (u : ChamInput FixMsg MutMsg R) (g : ChamInput FixMsg MutMsg R → R) (y : R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (rem : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
      (st : Option (State × Option (SanitSig Salt R))) (pst : SigAccProgState FixMsg MutMsg R),
      (lookupProg u pst.prog).isSome →
      ProbComp.eval ((sigAccProgModeLoop mode fwdSig fwdSan pkSan a B rem sanLog st pst).run
          fun q => pure (plantCham a H (Function.update g u y) q)) =
        ProbComp.eval ((sigAccProgModeLoop mode fwdSig fwdSan pkSan a B rem sanLog st pst).run
          fun q => pure (plantCham a H g q))
  | rem, sanLog, st, pst, hmem => by
    conv_lhs => rw [sigAccProgModeLoop]
    conv_rhs => rw [sigAccProgModeLoop]
    rw [run_bind, run_bind, run_simulateState_update_cham_of_mem_prog a H u g y _ pst hmem,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨resp, pst'⟩ hsupp => ?_
    have hmem' : (lookupProg u pst'.prog).isSome := by
      rw [run_simulateState_prog_const a (plantCham a H g) _ pst _ hsupp]
      exact hmem
    cases resp with
    | frame pkSig m sig proof =>
      simp only [run_bind, run_simulateState_update_cham_of_mem_prog a H u g y _ pst' hmem',
        ProbComp.eval_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨h1, ver⟩, pst1⟩ hsupp1 => ?_
      have hmem1 : (lookupProg u pst1.prog).isSome := by
        rw [run_simulateState_prog_const a (plantCham a H g) _ pst' _ hsupp1]
        exact hmem'
      simp only [run_simulateState_update_cham_of_mem_prog a H u g y _ pst1 hmem1]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
      cases mode <;> cases proof <;> simp [run_pure]
    | sanit pkSig m sig mMut' st' =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        simp only [run_bind, run_simulateState_update_cham_of_mem_prog a H u g y _ pst' hmem',
          ProbComp.eval_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨h, ver⟩, pst''⟩ hsupp2 => ?_
        have hmem'' : (lookupProg u pst''.prog).isSome := by
          rw [run_simulateState_prog_const a (plantCham a H g) _ pst' _ hsupp2]
          exact hmem'
        by_cases hv : ver
        · simp only [hv, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind]
          refine congrArg (PMF.bind _)
            (funext fun t' => congrArg (PMF.bind _) (funext fun r' => ?_))
          by_cases hseen : (⟨m.fixed, sig.tagCom, mMut', t'⟩ : ChamInput FixMsg MutMsg R) ∈
              pst''.seen
          · simp [hseen]
          · simp only [hseen, ↓reduceIte]
            have hmem''' : (lookupProg u ((⟨m.fixed, sig.tagCom, mMut', t'⟩,
                h - fwdSan pkSan r') :: pst''.prog)).isSome := by
              unfold lookupProg
              split_ifs
              · rfl
              · exact hmem''
            exact run_sigAccProgModeLoop_update_cham_of_mem_prog mode fwdSig fwdSan pkSan a H u g y
              B rem' _ _ _ hmem'''
        · simp only [hv]
          exact run_sigAccProgModeLoop_update_cham_of_mem_prog mode fwdSig fwdSan pkSan a H u g y
            B rem' _ _ _ hmem''

private theorem chamCyl_cham_query_step [Fintype FixMsg] [Fintype MutMsg] (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) {α : Type}
    (u : ChamInput FixMsg MutMsg R)
    (cont : R → ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α)
    (kR : α → (ChamInput FixMsg MutMsg R → R) → ProbComp Bool)
    (kP : α × SigAccProgState FixMsg MutMsg R → (ChamInput FixMsg MutMsg R → R) → ProbComp Bool)
    {C : ℝ} (seen : List (ChamInput FixMsg MutMsg R))
    (prog : List (ChamInput FixMsg MutMsg R × R)) (g0 : ChamInput FixMsg MutMsg R → R)
    (hinv : ProgInv ⟨seen, prog⟩ g0)
    (hihSeen : ∀ v, cylSum seen.toFinset g0 (fun g => Pr[(ProbOracleComp.run (cont v)
        fun q => pure (plantCham a H g q)) >>= fun r => kR r g]) ≤
      cylSum seen.toFinset g0 (fun g => Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState
        (sigAccProgHandler a) (cont v)).run ⟨seen, prog⟩) fun q => pure (plantCham a H g q)) >>=
        fun x => kP x g]) + C * cylSum seen.toFinset g0 (fun _ => 1))
    (hihFresh : u ∉ seen → ∀ y,
      cylSum (u :: seen).toFinset (Function.update g0 u y) (fun g => Pr[(ProbOracleComp.run (cont y)
        fun q => pure (plantCham a H g q)) >>= fun r => kR r g]) ≤
      cylSum (u :: seen).toFinset (Function.update g0 u y) (fun g => Pr[(ProbOracleComp.run
        ((ProbOracleComp.simulateState (sigAccProgHandler a) (cont y)).run ⟨u :: seen, prog⟩)
          fun q => pure (plantCham a H g q)) >>= fun x => kP x g]) +
        C * cylSum (u :: seen).toFinset (Function.update g0 u y) (fun _ => 1)) :
    cylSum seen.toFinset g0 (fun g => Pr[(ProbOracleComp.run (cont (plantCham a H g (a, .cham u)))
        fun q => pure (plantCham a H g q)) >>= fun v => kR v g]) ≤
      cylSum seen.toFinset g0 (fun g => Pr[(((sigAccProgHandler a (a, .cham u)).run
        ⟨seen, prog⟩).run fun q => pure (plantCham a H g q)) >>= fun x =>
          (ProbOracleComp.run ((ProbOracleComp.simulateState (sigAccProgHandler a)
            (cont x.1)).run x.2) fun q => pure (plantCham a H g q)) >>= fun y => kP y g]) +
        C * cylSum seen.toFinset g0 (fun _ => 1) := by
  have hpl (g : ChamInput FixMsg MutMsg R → R) : plantCham a H g (a, .cham u) = g u := by
    simp [plantCham]
  simp_rw [hpl]
  cases hlu : lookupProg u prog with
  | some w =>
    have hw := hinv u w hlu
    have hr (g : ChamInput FixMsg MutMsg R → R) :
        ((sigAccProgHandler a (a, .cham u)).run ⟨seen, prog⟩).run
          (fun q => pure (plantCham a H g q)) = pure (w, ⟨seen, prog⟩) := by
      simp [StateT.run, sigAccProgHandler, hlu, run_pure]
    simp_rw [hr, pure_bind]
    rw [cylSum_congr seen.toFinset g0 (g₂ := fun g => Pr[(ProbOracleComp.run (cont w)
        fun q => pure (plantCham a H g q)) >>= fun v => kR v g])
      fun g hc => by rw [hc u (List.mem_toFinset.mpr hw.1), hw.2]]
    exact hihSeen w
  | none =>
    have hr (g : ChamInput FixMsg MutMsg R → R) :
        ((sigAccProgHandler a (a, .cham u)).run ⟨seen, prog⟩).run
          (fun q => pure (plantCham a H g q)) =
        pure (g u, ⟨if u ∈ seen then seen else u :: seen, prog⟩) := by
      simp [StateT.run, sigAccProgHandler, hlu, run_query, hpl]
    simp_rw [hr, pure_bind]
    by_cases hu : u ∈ seen
    · simp only [hu, ↓reduceIte]
      rw [cylSum_congr seen.toFinset g0 fun g hc => by rw [hc u (List.mem_toFinset.mpr hu)]]
      conv_rhs =>
        arg 1
        rw [cylSum_congr seen.toFinset g0 fun g hc => by rw [hc u (List.mem_toFinset.mpr hu)]]
      exact hihSeen (g0 u)
    · simp only [hu, ↓reduceIte]
      have hu' : u ∉ seen.toFinset := List.mem_toFinset.not.mpr hu
      rw [cylSum_split_eval seen.toFinset g0 hu' (fun y g => Pr[(ProbOracleComp.run (cont y)
          fun q => pure (plantCham a H g q)) >>= fun v => kR v g]),
        cylSum_split_eval seen.toFinset g0 hu' (fun y g => Pr[(ProbOracleComp.run
          ((ProbOracleComp.simulateState (sigAccProgHandler a) (cont y)).run ⟨u :: seen, prog⟩)
            fun q => pure (plantCham a H g q)) >>= fun x => kP x g]),
        cylSum_split seen.toFinset g0 hu' (fun _ => (1 : ℝ)), Finset.mul_sum,
        ← Finset.sum_add_distrib]
      simp_rw [← List.toFinset_cons]
      exact Finset.sum_le_sum fun y _ => hihFresh hu y

omit [AddCommGroup R] [Fintype R] in
private theorem run_sigAccProgHandler_nonCham (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pst : SigAccProgState FixMsg MutMsg R) (a' : Salt)
    (q' : SanitRoQuery SanPK FixMsg MutMsg Nonce R)
    (hnc : ∀ u, (a', q') ≠ (a, .cham u)) :
    (∀ g : ChamInput FixMsg MutMsg R → R, plantCham a H g (a', q') = H (a', q')) ∧
    (∀ g : ChamInput FixMsg MutMsg R → R,
      ((sigAccProgHandler a (a', q')).run pst).run (fun q => pure (plantCham a H g q)) =
        pure (H (a', q'), pst)) := by
  cases q' with
  | cham u =>
    have ha : a' ≠ a := fun h => hnc u (congrArg (·, SanitRoQuery.cham u) h)
    exact ⟨fun _ => by simp [plantCham, ha],
      fun _ => by simp [StateT.run, sigAccProgHandler, ha, run_query, plantCham]⟩
  | sig _ _ _ _ | com _ | tag _ _ _ =>
    exact ⟨fun _ => rfl, fun _ => by simp [StateT.run, sigAccProgHandler, run_query, plantCham]⟩

private theorem chamCyl_sample_step [Fintype FixMsg] [Fintype MutMsg] (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) {α : Type} {d : ℕ}
    (cont : Fin (d + 1) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α)
    (kR : α → (ChamInput FixMsg MutMsg R → R) → ProbComp Bool)
    (kP : α × SigAccProgState FixMsg MutMsg R → (ChamInput FixMsg MutMsg R → R) → ProbComp Bool)
    {C : ℝ} (pst : SigAccProgState FixMsg MutMsg R) (g0 : ChamInput FixMsg MutMsg R → R)
    (h : ∀ c : Fin (d + 1),
      cylSum pst.seen.toFinset g0 (fun g => Pr[(ProbOracleComp.run (cont c)
        fun q => pure (plantCham a H g q)) >>= fun v => kR v g]) ≤
      cylSum pst.seen.toFinset g0 (fun g => Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState
        (sigAccProgHandler a) (cont c)).run pst) fun q => pure (plantCham a H g q)) >>=
        fun x => kP x g]) + C * cylSum pst.seen.toFinset g0 (fun _ => 1)) :
    cylSum pst.seen.toFinset g0 (fun g => Pr[(ProbOracleComp.run
        (ProbOracleComp.sample (ProbComp.unifFin d) >>= cont)
        fun q => pure (plantCham a H g q)) >>= fun v => kR v g]) ≤
      cylSum pst.seen.toFinset g0 (fun g => Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState
        (sigAccProgHandler a) (ProbOracleComp.sample (ProbComp.unifFin d) >>= cont)).run pst)
        fun q => pure (plantCham a H g q)) >>= fun x => kP x g]) +
        C * cylSum pst.seen.toFinset g0 (fun _ => 1) := by
  simp_rw [run_bind, run_sample, bind_assoc, ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin, ← Finset.mul_sum,
    prob_run_simulateState_sample]
  exact cylSum_unifFin_avg_le pst.seen.toFinset g0
    (fun c g => Pr[(ProbOracleComp.run (cont c) fun q => pure (plantCham a H g q)) >>=
      fun v => kR v g])
    (fun c g => Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState (sigAccProgHandler a)
      (cont c)).run pst) fun q => pure (plantCham a H g q)) >>= fun x => kP x g]) h

/-- Query-bounded cylinder simulation lift: couples running `p` directly against `plantCham a H g`
to running `p` through `simulateState (sigAccProgHandler a)` while tracking `ProgInv` and
`pst.seen.length`. -/
public theorem chamCyl_simulateState_sub_le [Fintype FixMsg] [Fintype MutMsg] (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) {α : Type}
    {p : ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α}
    {n : ℕ} (hp : p.IsQueryBounded n)
    (kR : α → (ChamInput FixMsg MutMsg R → R) → ProbComp Bool)
    (kP : α × SigAccProgState FixMsg MutMsg R → (ChamInput FixMsg MutMsg R → R) → ProbComp Bool)
    {C : ℝ} :
    ∀ (pst : SigAccProgState FixMsg MutMsg R) (g0 : ChamInput FixMsg MutMsg R → R),
      ProgInv pst g0 →
      (∀ (v : α) (pst' : SigAccProgState FixMsg MutMsg R) (g0' : ChamInput FixMsg MutMsg R → R),
        pst'.prog = pst.prog → pst'.seen.length ≤ pst.seen.length + n → ProgInv pst' g0' →
        cylSum pst'.seen.toFinset g0' (fun g => Pr[kR v g]) ≤
          cylSum pst'.seen.toFinset g0' (fun g => Pr[kP (v, pst') g]) +
            C * cylSum pst'.seen.toFinset g0' (fun _ => 1)) →
      cylSum pst.seen.toFinset g0 (fun g => Pr[(ProbOracleComp.run p
          fun q => pure (plantCham a H g q)) >>= fun v => kR v g]) ≤
        cylSum pst.seen.toFinset g0 (fun g => Pr[(ProbOracleComp.run
          ((ProbOracleComp.simulateState (sigAccProgHandler a) p).run pst)
            fun q => pure (plantCham a H g q)) >>= fun x => kP x g]) +
          C * cylSum pst.seen.toFinset g0 (fun _ => 1) := by
  induction hp with
  | pure v n =>
    intro pst g0 hinv hbase
    simpa [simulateState_pure, StateT.run_pure, run_pure] using
      hbase v pst g0 rfl (Nat.le_add_right _ _) hinv
  | liftBind q cont n _ ih =>
    intro pst g0 hinv hbase
    rcases q with d | ⟨a', q'⟩
    · exact chamCyl_sample_step a H cont kR kP pst g0 fun c => ih c pst g0 hinv hbase
    · have hbase' : ∀ v pst' g0', pst'.prog = pst.prog → pst'.seen.length ≤ pst.seen.length + n →
          ProgInv pst' g0' → cylSum pst'.seen.toFinset g0' (fun g => Pr[kR v g]) ≤
            cylSum pst'.seen.toFinset g0' (fun g => Pr[kP (v, pst') g]) +
              C * cylSum pst'.seen.toFinset g0' (fun _ => 1) :=
        fun v pst' g0' hp hl => hbase v pst' g0' hp (by
          dsimp only [Sum.elim]
          omega)
      change cylSum pst.seen.toFinset g0 (fun g => Pr[(ProbOracleComp.run
          (ProbOracleComp.query (a', q') >>= cont) fun q => pure (plantCham a H g q)) >>=
          fun v => kR v g]) ≤
        cylSum pst.seen.toFinset g0 (fun g => Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState
          (sigAccProgHandler a) (ProbOracleComp.query (a', q') >>= cont)).run pst)
          fun q => pure (plantCham a H g q)) >>= fun x => kP x g]) + _
      simp only [simulateState_bind, simulateState_query, StateT.run_bind, run_bind, run_query,
        bind_assoc, pure_bind]
      rcases pst with ⟨seen, prog⟩
      by_cases hcham : ∃ u, (a', q') = (a, .cham u)
      · rcases hcham with ⟨u, heq⟩
        cases heq
        refine chamCyl_cham_query_step a H u cont kR kP seen prog g0 hinv
          (fun v => ih v ⟨seen, prog⟩ g0 hinv hbase') fun hu y =>
          ih y ⟨u :: seen, prog⟩ (Function.update g0 u y) (fun w v hw => ?_)
            (fun v pst' g0' hp hl => hbase v pst' g0' hp (by
              simp only [List.length_cons, Sum.elim_inr] at hl ⊢
              omega))
        have ⟨hws, hgw⟩ := hinv w v hw
        exact ⟨List.mem_cons_of_mem u hws,
          by rwa [Function.update_of_ne (fun (h : w = u) => hu (h ▸ hws))]⟩
      · have ⟨hpl, hr⟩ := run_sigAccProgHandler_nonCham a H ⟨seen, prog⟩ a' q'
          (fun u h => hcham ⟨u, h⟩)
        simp_rw [hpl, hr, pure_bind]
        exact ih (H (a', q')) ⟨seen, prog⟩ g0 hinv hbase'

/-- Leaf coupling for the `.frame` branch of `sigAccLoop` vs. `sigAccProgModeLoop .full`. -/
public theorem chamCyl_frame_step [Fintype FixMsg] [Fintype MutMsg]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (sanLog : List (SanitMsg FixMsg MutMsg)) (pkSig : SigPK) (m : SanitMsg FixMsg MutMsg)
    (sig : SanitSig Salt R) (proof : Option (SanitProof MutMsg Nonce R))
    (pst' : SigAccProgState FixMsg MutMsg R) (g0' : ChamInput FixMsg MutMsg R → R)
    (hinv' : ProgInv pst' g0') {C : ℝ} (hC : 0 ≤ C) :
    cylSum pst'.seen.toFinset g0' (fun g => Pr[((do
        let (h1, ver) ← saltedSanitVerifyOracle (fun pk => fSig pk) (fun pk => fSan pk)
          pkSig pkSan a m sig
        let verdict ← saltedSanitJudgeGivenVerOracle (fun pk => fSan pk) pkSan a m sig h1 ver proof
        return decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer)).run
          fun q => pure (plantCham a H g q))]) ≤
      cylSum pst'.seen.toFinset g0' (fun g => Pr[((do
        let ((h1, ver), pst1) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
          (saltedSanitVerifyOracle (fun pk => fSig pk) (fun pk => fSan pk) pkSig pkSan a m
            sig)).run pst'
        let (verdict, _) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
          (saltedSanitJudgeGivenVerOracle (fun pk => fSan pk) pkSan a m sig h1 ver proof)).run pst1
        return decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer)).run
          fun q => pure (plantCham a H g q))]) +
        C * cylSum pst'.seen.toFinset g0' (fun _ => 1) := by
  simp only [run_bind, run_pure]
  have h0 : 0 * cylSum pst'.seen.toFinset g0' (fun _ => 1) ≤
      C * cylSum pst'.seen.toFinset g0' (fun _ => 1) :=
    mul_le_mul_of_nonneg_right hC (cylSum_nonneg _ _ fun _ => zero_le_one)
  refine le_trans ?_ (add_le_add le_rfl h0)
  refine chamCyl_simulateState_sub_le a H (isQueryBounded_saltedSanitVerifyOracle
    (Nonce := Nonce) (fun pk => fSig pk) (fun pk => fSan pk) pkSig pkSan a m sig)
    (fun (h1, ver) g => (ProbOracleComp.run (saltedSanitJudgeGivenVerOracle (Nonce := Nonce)
      (fun pk => fSan pk) pkSan a m sig h1 ver proof) fun q => pure (plantCham a H g q)) >>=
      fun verdict => pure (decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer)))
    (fun ((h1, ver), pst1) g => (ProbOracleComp.run ((ProbOracleComp.simulateState
      (sigAccProgHandler a) (saltedSanitJudgeGivenVerOracle (Nonce := Nonce) (fun pk => fSan pk)
        pkSan a m sig h1 ver proof)).run pst1) fun q => pure (plantCham a H g q)) >>=
      fun (verdict, _) => pure (decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer)))
    pst' g0' hinv' (C := 0) fun ⟨h1, ver⟩ pst1 g01 _ _ hinv1 =>
      chamCyl_simulateState_sub_le a H (isQueryBounded_saltedSanitJudgeGivenVerOracle
        (Nonce := Nonce) (fun pk => fSan pk) pkSan a m sig h1 ver proof)
        (fun verdict _ => pure (decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer)))
        (fun (verdict, _) _ => pure (decide (m ∉ sanLog ∧
          verdict = AccountabilityVerdict.sanitizer)))
        pst1 g01 hinv1 (C := 0) fun _ _ _ _ _ _ => by simp

/-- Valid-sanitization step coupling a real `sigAccLoop` chameleon adaptation to programmed
`sigAccProgModeLoop .full` over the fresh chameleon coordinate `uOut`. -/
public theorem chamCyl_sanit_valid_step [Fintype FixMsg] [Fintype MutMsg] {M : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (rem' : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
    (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) (mMut' : MutMsg) (st' : State)
    (h : R) (pst'' : SigAccProgState FixMsg MutMsg R) (g0'' : ChamInput FixMsg MutMsg R → R)
    (hinv'' : ProgInv pst'' g0'')
    (ih : ∀ (sanLog' : List (SanitMsg FixMsg MutMsg))
        (st1 : Option (State × Option (SanitSig Salt R)))
        (pst1 : SigAccProgState FixMsg MutMsg R) (g01 : ChamInput FixMsg MutMsg R → R),
        ProgInv pst1 g01 → pst1.seen.length ≤ pst''.seen.length + 1 →
        cylSum pst1.seen.toFinset g01 (fun g => Pr[(sigAccLoop fSig fSan pkSan a B rem' sanLog'
          st1).run fun q => pure (plantCham a H g q)]) ≤
        cylSum pst1.seen.toFinset g01 (fun g => Pr[(sigAccProgModeLoop .full (fun pk => fSig pk)
          (fun pk => fSan pk) pkSan a B rem' sanLog' st1 pst1).run
            fun q => pure (plantCham a H g q)]) +
          (((rem' * M : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
            cylSum pst1.seen.toFinset g01 (fun _ => 1))
    (t' : R) :
    let uOut : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, mMut', t'⟩
    cylSum pst''.seen.toFinset g0'' (fun g => Pr[(sigAccLoop fSig fSan pkSan a B rem'
        (⟨m.fixed, mMut'⟩ :: sanLog) (some (st', some ⟨a, sig.tagCom, t',
          (fSan pkSan).symm (h - plantCham a H g (a, .cham uOut)), sig.fdhPreimage⟩))).run
            fun q => pure (plantCham a H g q)]) ≤
      cylSum pst''.seen.toFinset g0'' (fun g => ∑ r' : R, (Fintype.card R : ℝ)⁻¹ *
        Pr[(if uOut ∈ pst''.seen then pure false
            else sigAccProgModeLoop .full (fun pk => fSig pk) (fun pk => fSan pk) pkSan a B rem'
              (⟨m.fixed, mMut'⟩ :: sanLog)
              (some (st', some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩))
              ⟨uOut :: pst''.seen, (uOut, h - fSan pkSan r') :: pst''.prog⟩).run
          fun q => pure (plantCham a H g q)]) +
      (if uOut ∈ pst''.seen then (1 : ℝ) else (((rem' * M : ℕ) : ℝ) / (Fintype.card R : ℝ))) *
        cylSum pst''.seen.toFinset g0'' (fun _ => 1) := by
  intro uOut
  by_cases hmem : uOut ∈ pst''.seen
  · simp only [hmem, ↓reduceIte, run_pure, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
      ENNReal.toReal_zero, mul_zero, Finset.sum_const_zero, one_mul, cylSum_zero, zero_add]
    exact cylSum_le _ _ fun _ _ => Probability.PMF.toReal_apply_le_one _ _
  · have hpl (g : ChamInput FixMsg MutMsg R → R) : plantCham a H g (a, .cham uOut) = g uOut := by
      simp [plantCham]
    have hmem' : uOut ∉ pst''.seen.toFinset := List.mem_toFinset.not.mpr hmem
    simp only [hmem, ↓reduceIte, hpl]
    rw [cylSum_split_eval pst''.seen.toFinset g0'' hmem' (fun ch' g => Pr[(sigAccLoop fSig fSan
        pkSan a B rem' (⟨m.fixed, mMut'⟩ :: sanLog) (some (st', some ⟨a, sig.tagCom, t',
          (fSan pkSan).symm (h - ch'), sig.fdhPreimage⟩))).run fun q => pure (plantCham a H g q)])]
    simp_rw [← List.toFinset_cons, ← Finset.mul_sum]
    rw [cylSum_const_mul, cylSum_fin_sum]
    let e : R ≃ R := (fSan pkSan).toEquiv.trans (Equiv.subLeft h)
    let J' := (uOut :: pst''.seen).toFinset
    let g0' (r' : R) := Function.update g0'' uOut (h - fSan pkSan r')
    have heL : ∑ ch' : R, cylSum J' (Function.update g0'' uOut ch') (fun g => Pr[(sigAccLoop fSig
          fSan pkSan a B rem' (⟨m.fixed, mMut'⟩ :: sanLog) (some (st', some ⟨a, sig.tagCom, t',
            (fSan pkSan).symm (h - ch'), sig.fdhPreimage⟩))).run fun q => pure (plantCham a H g q)])
        = ∑ r' : R, cylSum J' (g0' r') (fun g => Pr[(sigAccLoop fSig fSan pkSan a B rem'
          (⟨m.fixed, mMut'⟩ :: sanLog) (some (st', some ⟨a, sig.tagCom, t', r',
            sig.fdhPreimage⟩))).run fun q => pure (plantCham a H g q)]) :=
      (Fintype.sum_equiv e _ _ fun r' => by simp [e, g0']).symm
    have heR : (Fintype.card R : ℝ)⁻¹ * ∑ r' : R, cylSum pst''.seen.toFinset g0'' (fun g =>
          Pr[(sigAccProgModeLoop .full (fun pk => fSig pk) (fun pk => fSan pk) pkSan a B rem'
            (⟨m.fixed, mMut'⟩ :: sanLog) (some (st', some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩))
            ⟨uOut :: pst''.seen, (uOut, h - fSan pkSan r') :: pst''.prog⟩).run
              fun q => pure (plantCham a H g q)]) =
        ∑ r' : R, cylSum J' (g0' r') (fun g => Pr[(sigAccProgModeLoop .full (fun pk => fSig pk)
          (fun pk => fSan pk) pkSan a B rem' (⟨m.fixed, mMut'⟩ :: sanLog)
          (some (st', some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩))
          ⟨uOut :: pst''.seen, (uOut, h - fSan pkSan r') :: pst''.prog⟩).run
            fun q => pure (plantCham a H g q)]) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      simpa only [J', g0', List.toFinset_cons] using (cylSum_insert_indep pst''.seen.toFinset g0''
        hmem' (h - fSan pkSan r') fun g y => congrArg (fun ν : PMF Bool => (ν true).toReal)
          (run_sigAccProgModeLoop_update_cham_of_mem_prog .full _ _ pkSan a H uOut g y B rem'
            _ _ _ (by simp [lookupProg]))).symm
    have he1 : ∑ r' : R, cylSum J' (g0' r') (fun _ => (1 : ℝ)) =
        cylSum pst''.seen.toFinset g0'' (fun _ => 1) := by
      rw [cylSum_split pst''.seen.toFinset g0'' hmem' (fun _ => (1 : ℝ))]
      simp_rw [← List.toFinset_cons]
      exact Fintype.sum_equiv e _ _ fun r' => by simp [e, J', g0']
    rw [heL, heR, ← he1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r' _ => ih _ _ ⟨uOut :: pst''.seen,
      (uOut, h - fSan pkSan r') :: pst''.prog⟩ (g0' r') (fun w v hlu => ?_) (by simp)
    unfold lookupProg at hlu
    by_cases hwu : w = uOut
    · subst w
      simp only [↓reduceIte, Option.some.injEq] at hlu
      exact ⟨List.mem_cons_self, by simp [g0', hlu]⟩
    · simp only [hwu, ↓reduceIte] at hlu
      have ⟨hws, hgw⟩ := hinv'' w v hlu
      exact ⟨List.mem_cons_of_mem uOut hws, by
        dsimp only [g0']
        rwa [Function.update_of_ne hwu]⟩

end ChamCyl

end Cslib.Crypto.AIROM.SaltedSanitizableSig
