/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.SliceTrack
public import CslibFrontier.Crypto.Models.AIROM.SliceTrack
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Generic Right-Branch (`Sum.inr`) Salted-Slice Helpers

Internal reusable helpers for planting, forwarding, log-filtering, and tracking the
`(a, Sum.inr -)` slice of a domain-separated salted random oracle `Salt x (A + B) -> Out`, plus
product-marginal `cylinderAcc` challenge inequalities for `G1 x Tag` codomains.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS.Internal

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedVRF
open scoped Probability

section InrSlice

variable {Salt A B Out : Type}

/-- Plant only the `(a, Sum.inr -)` slice of a domain-separated salted oracle. -/
@[expose] public def inrPlant [DecidableEq Salt] (a : Salt)
    (H0 : Salt × (A ⊕ B) → Out) (f : B → Out) : Salt × (A ⊕ B) → Out
  | (a', Sum.inr t) => if a' = a then f t else H0 (a', Sum.inr t)
  | d => H0 d

/-- Forward only `(a, Sum.inr t)` queries to `B -> Out`; answer all other queries from `H0`. -/
@[expose] public def inrSliceHandler [DecidableEq Salt] (a : Salt)
    (H0 : Salt × (A ⊕ B) → Out) : Salt × (A ⊕ B) → ProbOracleComp (fun _ : B => Out) Out
  | (a', Sum.inr t) => if a' = a then ProbOracleComp.query t else pure (H0 (a', Sum.inr t))
  | d => pure (H0 d)

/-- `Function.extend` along `t |-> (a, Sum.inr t)` agrees with `inrPlant`. -/
public theorem extend_eq_inrPlant [DecidableEq Salt] (a : Salt)
    (H0 : Salt × (A ⊕ B) → Out) (f : B → Out) :
    Function.extend (fun t : B => (a, (Sum.inr t : A ⊕ B))) f H0 = inrPlant a H0 f := by
  funext ⟨a', q⟩
  cases q with
  | inl _ => simp [inrPlant]
  | inr t =>
    by_cases ha : a' = a
    · subst ha
      have hinj : Function.Injective (fun t : B => (a', (Sum.inr t : A ⊕ B))) :=
        fun _ _ h => by simpa using h
      simp [inrPlant, hinj.extend_apply]
    · have hnot : ¬ ∃ t' : B, (a, (Sum.inr t' : A ⊕ B)) = (a', Sum.inr t) := fun ⟨_, h⟩ =>
        ha (Prod.mk.inj h).1.symm
      simp [inrPlant, ha, Function.extend_apply' _ _ _ hnot]

/-- Running an `inrSliceHandler`-simulated program against `f` matches running against
`inrPlant a H0 f`. -/
public theorem run_simulate_inrSliceHandler {α : Type} [DecidableEq Salt]
    (a : Salt) (H0 : Salt × (A ⊕ B) → Out) (f : B → Out)
    (prog : ProbOracleComp (fun _ : Salt × (A ⊕ B) => Out) α) :
    (ProbOracleComp.simulate (inrSliceHandler a H0) prog).run (fun t => pure (f t)) =
      prog.run (fun d => pure (inrPlant a H0 f d)) := by
  rw [ProbOracleComp.run_simulate]
  congr 1
  funext ⟨a', q⟩
  cases q with
  | inl _ => simp [inrSliceHandler, inrPlant, run_pure]
  | inr t =>
    by_cases ha : a' = a <;> simp [inrSliceHandler, inrPlant, ha, run_query, run_pure]

/-- Bridge `bindTrack` over `inrSliceHandler` to `runState` query logging under `inrPlant`. -/
public theorem run_bindTrack_inrSlice_eq_runState {α β : Type}
    [DecidableEq Salt] [DecidableEq A] [DecidableEq B]
    (a : Salt) (H0 : Salt × (A ⊕ B) → Out) (f : B → Out)
    (p : ProbOracleComp (fun _ : Salt × (A ⊕ B) => Out) α)
    (k₁ : α → List B → ProbOracleComp (fun _ : B => Out) β)
    (k₂ : α → List ((Salt × (A ⊕ B)) × Out) → ProbComp β) :
    ∀ (seen : List B) (pre : List ((Salt × (A ⊕ B)) × Out)),
      (∀ tStar : B, decide (tStar ∈ seen) = pre.any fun q => decide (q.1 = (a, Sum.inr tStar))) →
      (∀ (v : α) (seen' : List B) (pre' : List ((Salt × (A ⊕ B)) × Out)),
        (∀ tStar : B,
          decide (tStar ∈ seen') = pre'.any fun q => decide (q.1 = (a, Sum.inr tStar))) →
        (k₁ v seen').run (fun t => pure (f t)) = k₂ v pre') →
      (bindTrack (ProbOracleComp.simulate (inrSliceHandler a H0) p) seen k₁).run
          (fun t => pure (f t)) =
        ((p.runState fun d l =>
            pure (inrPlant a H0 f d, l ++ [(d, inrPlant a H0 f d)])).run pre) >>=
          fun (v, l) => k₂ v l :=
  Cslib.Crypto.AIROM.run_bindTrack_simulate_eq_runState (fun t : B => (a, (Sum.inr t : A ⊕ B)))
    (fun _ _ h => by simpa using h) (inrSliceHandler a H0) (inrPlant a H0 f) f
    (fun t => by simp [inrSliceHandler, inrPlant])
    (fun d hne => by
      rcases d with ⟨a', w | t⟩
      · simp [inrSliceHandler, inrPlant]
      · have ha : a' ≠ a := fun h => hne t (by simp [h])
        simp [inrSliceHandler, inrPlant, ha])
    p k₁ k₂

/-- Extract all `(a, Sum.inr t)` query inputs from a log, newest first. -/
@[expose] public def filterInr [DecidableEq Salt] (a : Salt)
    (log : List ((Salt × (A ⊕ B)) × Out)) : List B :=
  log.foldl (fun acc e =>
    match e.1 with
    | (a', Sum.inr t) => if a' = a then t :: acc else acc
    | _ => acc) []

/-- Append law for `filterInr`. -/
public theorem filterInr_snoc [DecidableEq Salt] (a : Salt)
    (log : List ((Salt × (A ⊕ B)) × Out)) (d : Salt × (A ⊕ B)) (v : Out) :
    filterInr a (log ++ [(d, v)]) =
      match d with
      | (a', Sum.inr t) => if a' = a then t :: filterInr a log else filterInr a log
      | _ => filterInr a log := by
  simp only [filterInr, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Membership characterization for `filterInr`. -/
public theorem mem_filterInr_iff [DecidableEq Salt] [DecidableEq A] [DecidableEq B] (a : Salt)
    (t : B) (log : List ((Salt × (A ⊕ B)) × Out)) :
    (t ∈ filterInr a log) ↔ (log.any fun p => decide (p.1 = (a, Sum.inr t))) = true := by
  induction log using List.reverseRecOn with
  | nil => simp [filterInr]
  | append_singleton l e ih =>
    rcases e with ⟨⟨a', w | t'⟩, v⟩
    · simp only [filterInr_snoc, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
        Prod.mk.injEq, reduceCtorEq, and_false, decide_false, ih]
    · by_cases ha : a' = a
      · subst ha
        rw [filterInr_snoc]
        simp only [↓reduceIte, List.mem_cons, List.any_append, List.any_cons, List.any_nil,
          Bool.or_false, Prod.mk.injEq, Sum.inr.injEq, true_and]
        rw [ih, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨fun h => h.elim (fun he => Or.inr he.symm) Or.inl,
          fun h => h.elim Or.inr (fun he => Or.inl he.symm)⟩
      · rw [filterInr_snoc]
        simp only [ha, ↓reduceIte, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
          Prod.mk.injEq, false_and, decide_false, ih]

end InrSlice

section CylinderProd

/-- Marginalize a `Tag` draw to the second coordinate of a uniform `G1 x Tag` draw under
`cylinderAcc`. -/
private theorem cylinderAcc_sample_snd_eq_prod {D G₁ Tag : Type}
    [Fintype D] [DecidableEq D] [Fintype G₁] [Nonempty G₁] [DecidableEq G₁]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (J : Finset D) (z : D → G₁ × Tag)
    (post : Tag → ProbOracleComp (fun _ : D => G₁ × Tag) Bool) :
    cylinderAcc (uniformOracle D (G₁ × Tag)) J z
        (ProbOracleComp.sample ($ᵗ Tag) >>= post) =
      cylinderAcc (uniformOracle D (G₁ × Tag)) J z
        (ProbOracleComp.sample ($ᵗ (G₁ × Tag)) >>= fun y => post y.2) := by
  have h1 (f : D → G₁ × Tag) :
      Pr[(ProbOracleComp.sample ($ᵗ Tag) >>= post).run fun t => pure (f t)] =
        Pr[(ProbOracleComp.sample ($ᵗ (G₁ × Tag)) >>= fun y => post y.2).run
          fun t => pure (f t)] := by
    let k : Tag → PMF Bool := fun u => ProbComp.eval ((post u).run fun t => pure (f t))
    have hprod : (PMF.uniformOfFintype (G₁ × Tag)).bind (fun y => k y.2) =
        (PMF.uniformOfFintype Tag).bind k := by
      rw [show (fun y : G₁ × Tag => k y.2) = k ∘ Prod.snd from rfl,
        ← PMF.bind_map, Probability.PMF.uniformOfFintype_prod_map_snd]
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact congrArg (fun ν : PMF Bool => (ν true).toReal) hprod.symm
  unfold cylinderAcc
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : ∀ x ∈ J, f x = z x
  · rw [ite_eq_left h, ite_eq_left h, h1 f]
  · rw [ite_eq_right h, ite_eq_right h]

/-- One-step `cylinderAcc` difference bound replacing `Prod.snd <$> query tStar` by `$t Tag`. -/
public theorem abs_cylinderAcc_snd_challenge_le {D G₁ Tag : Type}
    [Fintype D] [DecidableEq D] [Fintype G₁] [Nonempty G₁] [DecidableEq G₁]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (tStar : D) (post : Tag → ProbOracleComp (fun _ : D => G₁ × Tag) Bool)
    (J : Finset D) (z : D → G₁ × Tag) (seen : List D)
    (htMem : tStar ∈ J → tStar ∈ seen) :
    |cylinderAcc (uniformOracle D (G₁ × Tag)) J z
        (ProbOracleComp.query tStar >>= fun y => post y.2) -
      cylinderAcc (uniformOracle D (G₁ × Tag)) J z
        (ProbOracleComp.sample ($ᵗ Tag) >>= post)| ≤
      cylinderAcc (uniformOracle D (G₁ × Tag)) J z
        (ProbOracleComp.sample ($ᵗ Tag) >>= fun u =>
          bindTrack (post u) seen fun _ s => pure (decide (tStar ∈ s))) := by
  rw [cylinderAcc_sample_snd_eq_prod J z post,
    cylinderAcc_sample_snd_eq_prod J z fun u =>
      bindTrack (post u) seen fun _ s => pure (decide (tStar ∈ s))]
  by_cases ht : tStar ∈ J
  · have hrhs : cylinderAcc (uniformOracle D (G₁ × Tag)) J z
        (ProbOracleComp.sample ($ᵗ (G₁ × Tag)) >>= fun y =>
          bindTrack (post y.2) seen fun _ s => pure (decide (tStar ∈ s))) =
        Pr[uniformOracle D (G₁ × Tag), {H | ∀ x ∈ J, H x = z x}] := by
      simp only [cylinderAcc_sample_unif_eq, cylinderAcc_bindTrack_mem _ tStar _ _ _ (htMem ht),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity : (Fintype.card (G₁ × Tag) : ℝ) ≠ 0)]
    rw [hrhs]
    have h1 := cylinderAcc_le_cylinder (uniformOracle D (G₁ × Tag)) J z
      (ProbOracleComp.query tStar >>= fun y => post y.2)
    have h2 := cylinderAcc_le_cylinder (uniformOracle D (G₁ × Tag)) J z
      (ProbOracleComp.sample ($ᵗ (G₁ × Tag)) >>= fun y => post y.2)
    have hnn1 := cylinderAcc_nonneg (uniformOracle D (G₁ × Tag)) J z
      (ProbOracleComp.query tStar >>= fun y => post y.2)
    have hnn2 := cylinderAcc_nonneg (uniformOracle D (G₁ × Tag)) J z
      (ProbOracleComp.sample ($ᵗ (G₁ × Tag)) >>= fun y => post y.2)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · change |cylinderAcc _ J z (OracleComp.query (Sum.inr tStar) >>= fun y => post y.2) - _| ≤ _
    rw [cylinderAcc_split_coord _ z ht, cylinderAcc_sample_unif_eq, cylinderAcc_sample_unif_eq,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ =>
      abs_cylinderAcc_insert_sub_le_bindTrack tStar y (post y.2) J ht z seen)

end CylinderProd

end Cslib.Crypto.AIROM.SaltedPEKS.Internal
