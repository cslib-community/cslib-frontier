/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.AnonTag
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Tactic.Linarith

/-!
# Internal Side-Independence and Index Properties for `anonTagPreLoop`

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
proving side-independence of `mode = false` (`anonTagPre_false_indep`), unchallenged-branch
agreement (`anonTagPre_none_eq`), and the challenge-index bound `anonTagPre_idx_lt`
(`k < ts.length + (r + 1) * (T + 1)`).
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.ProbOracleComp

section AnonTagProps

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

private theorem anonTagPost_fst_indep (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (chal : Issue)
    (j₁ j₂ : Fin n) (k₁ k₂ : ℕ) (h1 : SaltedTRSTag Issue G n → ZMod q) :
    ∀ r st c3 ts,
      (ProbComp.eval ((anonTagPostLoop g a ring H₀ h1s f₁ B chal j₁ k₁ r st c3 ts).run
          fun t => pure (h1 t))).map Prod.fst =
        (ProbComp.eval ((anonTagPostLoop g a ring H₀ h1s f₁ B chal j₂ k₂ r st c3 ts).run
          fun t => pure (h1 t))).map Prod.fst := fun r st c3 ts =>
  (simSign_post_indep_log g a ring H₀ h1 h1s f₁ B chal j₁ k₁ r st c3 ts []).trans
    (simSign_post_indep_log g a ring H₀ h1 h1s f₁ B chal j₂ k₂ r st c3 ts []).symm

/-- In `mode = false`, the Boolean output of `anonTagPreLoop` is independent of `side`. -/
public theorem anonTagPre_false_indep (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) :
    ∀ r seen st c3 ts,
      (ProbComp.eval ((anonTagPreLoop false false g a ring H₀ h1s f₁ B r seen st c3 ts).run
          fun t => pure (h1 t))).map Prod.fst =
        (ProbComp.eval ((anonTagPreLoop false true g a ring H₀ h1s f₁ B r seen st c3 ts).run
          fun t => pure (h1 t))).map Prod.fst
  | r, seen, st, c3, ts => by
    rw [anonTagPreLoop, anonTagPreLoop]
    simp only [run_bind, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun | (act, (c3₁, ts₁)) => ?_)
    cases act with
    | guess => simp [ProbComp.eval_pure]
    | challenge issue j₀ j₁ m st' =>
      dsimp only; split_ifs
      · simp [ProbComp.eval_pure]
      · simp only [anonTagChalSlope, Bool.false_eq_true, ↓reduceIte, run_bind, run_query, run_map,
          run_sample, pure_bind, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind, PMF.bind_map,
          Function.comp_def]
        exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun p =>
          anonTagPost_fst_indep g a ring H₀ h1s f₁ B issue j₀ j₁ _ _ h1 r (some (st', p.1)) p.2 _))
    | sign =>
      cases r with
      | zero => simp [ProbComp.eval_pure]
      | succ r' =>
        simp only [run_bind, run_query, pure_bind, ProbComp.eval_bind, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun ⟨_, _⟩ =>
          anonTagPre_false_indep g a ring H₀ h1 h1s f₁ B r' _ _ _ _)

private theorem anonTagPost_none_false (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (chal : Issue) (j : Fin n) (k : ℕ) :
    ∀ r st c3 ts,
      (ProbComp.eval ((anonTagPostLoop g a ring H₀ h1s f₁ B chal j k r st c3 ts).run
          fun t => pure (h1 t))).map (fun p => p.1 && p.2.isNone) = PMF.pure false
  | r, st, c3, ts => by
    rw [anonTagPostLoop]
    simp only [run_bind, ProbComp.eval_bind, PMF.map_bind]
    refine (congrArg (PMF.bind _) (funext fun | (act, (c3₁, ts₁)) => ?_)).trans (PMF.bind_const _ _)
    cases act with
    | guess | challenge => simp [ProbComp.eval_pure]
    | sign issue _ _ _ =>
      cases r with
      | zero => simp [ProbComp.eval_pure]
      | succ r' =>
        dsimp only; split_ifs
        · simp [ProbComp.eval_pure]
        · simp only [run_bind, run_query, pure_bind, ProbComp.eval_bind, PMF.map_bind]
          exact (congrArg (PMF.bind _) (funext fun ⟨_, _⟩ =>
            anonTagPost_none_false g a ring H₀ h1 h1s f₁ B chal j k r' _ _ _)).trans
            (PMF.bind_const _ _)

/-- `anonTagPreLoop` assigns identical probability to unchallenged (`opt = none`) runs in
`mode = true` and `mode = false`. -/
public theorem anonTagPre_none_eq (side : Bool) (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) :
    ∀ r seen st c3 ts,
      (ProbComp.eval ((anonTagPreLoop true side g a ring H₀ h1s f₁ B r seen st c3 ts).run
          fun t => pure (h1 t))).map (fun p => p.1 && p.2.isNone) =
        (ProbComp.eval ((anonTagPreLoop false side g a ring H₀ h1s f₁ B r seen st c3 ts).run
          fun t => pure (h1 t))).map (fun p => p.1 && p.2.isNone)
  | r, seen, st, c3, ts => by
    rw [anonTagPreLoop, anonTagPreLoop]
    simp only [run_bind, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun | (act, (c3₁, ts₁)) => ?_)
    cases act with
    | guess => simp [ProbComp.eval_pure]
    | challenge issue j₀ j₁ m st' =>
      dsimp only; split_ifs
      · simp [ProbComp.eval_pure]
      · simp only [anonTagChalSlope, ↓reduceIte, Bool.false_eq_true, run_bind, run_query, run_map,
          run_sample, pure_bind, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind, PMF.bind_map,
          Function.comp_def, anonTagPost_none_false, PMF.bind_const]
    | sign =>
      cases r with
      | zero => simp [ProbComp.eval_pure]
      | succ r' =>
        simp only [run_bind, run_query, pure_bind, ProbComp.eval_bind, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun ⟨_, _⟩ =>
          anonTagPre_none_eq side g a ring H₀ h1 h1s f₁ B r' _ _ _ _)

private theorem anonTagPost_opt_eq (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (chal : Issue) (j : Fin n) (k : ℕ) :
    ∀ r st c3 ts {b opt},
      (b, opt) ∈ (ProbComp.eval ((anonTagPostLoop g a ring H₀ h1s f₁ B chal j k r st c3 ts).run
          fun t => pure (h1 t))).support →
      opt = some (j, k)
  | r, st, c3, ts, b, opt, hm => by
    rw [anonTagPostLoop] at hm
    simp only [run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨act, ⟨c3₁, ts₁⟩⟩, -, hrest⟩ := hm
    cases act with
    | guess | challenge =>
      simp only [run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
      exact hrest.2
    | sign issue _ _ _ =>
      cases r with
      | zero =>
        simp only [run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
        exact hrest.2
      | succ r' =>
        dsimp only at hrest; split_ifs at hrest
        · simp only [run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
          exact hrest.2
        · simp only [run_bind, run_query, pure_bind, ProbComp.eval_bind,
            PMF.mem_support_bind_iff] at hrest
          obtain ⟨⟨sig, c3₂⟩, -, hrec⟩ := hrest
          exact anonTagPost_opt_eq g a ring H₀ h1 h1s f₁ B chal j k r' _ c3₂ _ hrec

private theorem runWith_unit_pure {ι : Type} {β : ι → Type} {α : Type}
    (f : ∀ i, β i) (p : ProbOracleComp β α) :
    ProbOracleComp.runWith (fun i (_ : Unit) => PMF.pure (f i, ())) p () =
      (ProbComp.eval (p.run fun i => pure (f i))).map (·, ()) := by
  induction p using OracleComp.induction with
  | pure x => simp [ProbOracleComp.runWith_pure, run_pure, ProbComp.eval_pure]
  | query_bind r cont ih =>
    cases r with
    | inl m =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
        ProbOracleComp.sample (ProbComp.unifFin m) >>= cont from rfl]
      simp only [ProbOracleComp.runWith_sample_bind, run_bind, run_sample, ProbComp.eval_bind,
        PMF.map_bind]
      exact congrArg _ (funext ih)
    | inr i =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr i)) cont =
        ProbOracleComp.query i >>= cont from rfl]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, run_bind, run_query,
        pure_bind, pmf_norm]
      exact ih (f i)

/-- Every supported output `(b, some (j, k))` of `anonTagPreLoop` satisfies
`k < ts.length + (r + 1) * (T + 1)`. -/
public theorem anonTagPre_idx_lt (mode side : Bool) (g : G) (a : Salt) (ring : Fin n → G)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G)
    {T : ℕ} {B : SaltedTRSAnonOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ r seen st c3 ts {b j k},
      (b, some (j, k)) ∈ (ProbComp.eval ((anonTagPreLoop mode side g a ring H₀ h1s f₁ B
          r seen st c3 ts).run fun t => pure (h1 t))).support →
      k < ts.length + (r + 1) * (T + 1)
  | r, seen, st, c3, ts, b, j, k, hm => by
    rw [anonTagPreLoop] at hm
    simp only [run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨act, ⟨c3₁, ts₁⟩⟩, h1m, hrest⟩ := hm
    have h1m' : ((act, (c3₁, ts₁)), ()) ∈ (ProbOracleComp.runWith
        (fun t (_ : Unit) => PMF.pure (h1 t, ()))
        ((ProbOracleComp.simulateState (anonTagRoute g a H₀ h1s f₁) (B ⟨a, ring, st⟩)).run
          (c3, ts)) ()).support := by
      rw [runWith_unit_pure, PMF.mem_support_map_iff]
      exact ⟨(act, (c3₁, ts₁)), h1m, rfl⟩
    obtain ⟨_, _, hlen₁⟩ := anonTagRoute_support_mono g a H₀ h1s f₁ _ (hB _) c3 ts () h1m'
    cases act with
    | guess => simp [ProbComp.eval_pure] at hrest
    | challenge issue j₀ j₁ m st' =>
      dsimp only at hrest; split_ifs at hrest
      · simp [ProbComp.eval_pure] at hrest
      · simp only [run_bind, run_query, pure_bind, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hrest
        obtain ⟨_, -, ⟨sig, c3₂⟩, -, hpost⟩ := hrest
        have hopt := anonTagPost_opt_eq g a ring H₀ h1 h1s f₁ B issue _ _ r _ c3₂ _ hpost
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hopt)
        have hlt := tagIdx_lt_length (insertTag_mem_self ⟨issue, ring⟩ ts₁)
        have hins := length_insertTag_le ⟨issue, ring⟩ ts₁
        nlinarith
    | sign issue j' m st' =>
      cases r with
      | zero => simp [ProbComp.eval_pure] at hrest
      | succ r' =>
        simp only [run_bind, run_query, pure_bind, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hrest
        obtain ⟨⟨sig, c3₂⟩, -, hrec⟩ := hrest
        have hlt := anonTagPre_idx_lt mode side g a ring H₀ h1 h1s f₁ hB r' _ _ c3₂ _ hrec
        have hins := length_insertTag_le ⟨issue, ring⟩ ts₁
        nlinarith

end AnonTagProps

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
