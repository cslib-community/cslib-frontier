/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind

/-!
# Shared oracle-coupling and indexing helpers for AKE reductions

Generic `ProbOracleComp.runWith` coupling, presampling, `List.zipIdx` lookup, and list-encoding
length lemmas shared across the BR93, eCK, and MSKE security proofs.

## Main results

* `Cslib.Crypto.Protocols.AKE.length_encList_append_singleton`: bit-length of appending a single
  element under `encList`.
* `Cslib.Crypto.Protocols.AKE.runWith_eq_of_inv`: invariant-guarded handler agreement for `runWith`.
* `Cslib.Crypto.Protocols.AKE.runWith_presample_once`: presampling a one-shot draw outside
  `runWith` once a monotone `done` predicate is triggered.
* `Cslib.Crypto.Protocols.AKE.runWith_map_eq_of_rel_dead`: relational coupling for `runWith` with
  monotone dead-state predicates.
* `Cslib.Crypto.Protocols.AKE.exists_find?_zipIdx_of_any`,
  `Cslib.Crypto.Protocols.AKE.spec_of_find?_zipIdx_eq_some`,
  `Cslib.Crypto.Protocols.AKE.find?_zipIdx_map_snd_eq`: `List.zipIdx.find?` specification and
  agreement lemmas.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Probability.PMF

/-- Encoding length of appending a single element to a list. -/
theorem length_encList_append_singleton {α : Type} (enc : α ↪ List Bool) (l : List α)
    (x : α) :
    (encList enc (l ++ [x])).length = (encList enc l).length + 2 * (enc x).length + 1 := by
  simp only [length_encList, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]
  omega

/-- Two stateful handlers that agree on an invariant induce identical `runWith` distributions. -/
theorem runWith_eq_of_inv {Query α State : Type} {spec : Query → Type}
    (h₁ h₂ : (q : Query) → StateT State PMF (spec q)) (inv : State → Prop)
    (hpres : ∀ q s, inv s → ∀ a s', (a, s') ∈ (h₁ q s).support → inv s')
    (heq : ∀ q s, inv s → h₁ q s = h₂ q s)
    (prog : ProbOracleComp spec α) (s : State) (hs : inv s) :
    ProbOracleComp.runWith h₁ prog s = ProbOracleComp.runWith h₂ prog s := by
  have hid₁ : (fun x : α × State => (x.1, id x.2)) = id := funext fun ⟨_, _⟩ => rfl
  have h := ProbOracleComp.runWith_map_state_of_invariant h₁ h₂ id inv hpres
    (fun q s hs => by
      have hid₂ : (fun x : spec q × State => (x.1, id x.2)) = id := funext fun ⟨_, _⟩ => rfl
      rw [hid₂, PMF.map_id]
      exact heq q s hs) prog s hs
  rw [hid₁, PMF.map_id] at h
  exact h

/-- Presampling a one-shot draw outside `ProbOracleComp.runWith` once a monotone `done` predicate
is triggered yields the same distribution. -/
theorem runWith_presample_once {Query α State R : Type} {spec : Query → Type}
    (h : PMF R → (q : Query) → StateT State PMF (spec q)) (dR : PMF R) (done : State → Prop)
    (hdone_eq : ∀ d₁ d₂ q s, done s → h d₁ q s = h d₂ q s)
    (hdone_pres : ∀ d q s, done s → ∀ a s', (a, s') ∈ (h d q s).support → done s')
    (hstep : ∀ q s, ¬ done s →
      ((∀ d₁ d₂, h d₁ q s = h d₂ q s) ∧ ∀ a s', (a, s') ∈ (h dR q s).support → ¬ done s') ∨
      (h dR q s = dR.bind (fun r => h (PMF.pure r) q s) ∧
        ∀ r a s', (a, s') ∈ (h (PMF.pure r) q s).support → done s'))
    (prog : ProbOracleComp spec α) (s : State) (hs : ¬ done s) :
    ProbOracleComp.runWith (h dR) prog s =
      dR.bind fun r => ProbOracleComp.runWith (h (PMF.pure r)) prog s := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => simp only [ProbOracleComp.runWith_pure, PMF.bind_const]
  | query_bind q cont ih =>
    cases q with
    | inl k =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun r => ih r s hs)
    | inr req =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      dsimp only [StateT.run]
      rcases hstep req s hs with ⟨heq, hnot⟩ | ⟨hbind, hdone⟩
      · simp_rw [heq (PMF.pure _) dR]
        rw [PMF.bind_comm]
        exact PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ hm => ih a s' (hnot a s' hm)
      · rw [hbind, PMF.bind_bind]
        refine congrArg dR.bind (funext fun x =>
          PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ hm => ?_)
        exact runWith_eq_of_inv (h dR) (h (PMF.pure x)) done (hdone_pres dR)
          (hdone_eq dR (PMF.pure x)) (cont a) s' (hdone x a s' hm)

/-- Direct relational coupling for `runWith` with monotone dead-state predicates: if `rel`
implies `post₁ = post₂`, `dead₁`/`dead₂` are monotone and force `post₁ = false`/`post₂ = false`,
and every `rel`-related query either couples onto `rel ∨ (dead₁ ∧ dead₂)` or lands unconditionally
in `dead₁`/`dead₂`, then the post-processed output distributions are identical. -/
theorem runWith_map_eq_of_rel_dead {Query S₁ S₂ : Type} {spec : Query → Type}
    (h₁ : (q : Query) → StateT S₁ PMF (spec q)) (h₂ : (q : Query) → StateT S₂ PMF (spec q))
    (rel : S₁ → S₂ → Prop) (dead₁ : S₁ → Prop) (dead₂ : S₂ → Prop)
    (post₁ : Bool × S₁ → Bool) (post₂ : Bool × S₂ → Bool)
    (hpost : ∀ b s₁ s₂, rel s₁ s₂ → post₁ (b, s₁) = post₂ (b, s₂))
    (hdead₁_post : ∀ b s₁, dead₁ s₁ → post₁ (b, s₁) = false)
    (hdead₂_post : ∀ b s₂, dead₂ s₂ → post₂ (b, s₂) = false)
    (hdead₁_mono : ∀ q s₁, dead₁ s₁ → ∀ a s₁', (a, s₁') ∈ (h₁ q s₁).support → dead₁ s₁')
    (hdead₂_mono : ∀ q s₂, dead₂ s₂ → ∀ a s₂', (a, s₂') ∈ (h₂ q s₂).support → dead₂ s₂')
    (hstep : ∀ q s₁ s₂, rel s₁ s₂ →
      (∃ μ : PMF (spec q × S₁ × S₂),
        μ.map (fun (a, s₁', _) => (a, s₁')) = h₁ q s₁ ∧
        μ.map (fun (a, _, s₂') => (a, s₂')) = h₂ q s₂ ∧
        ∀ a s₁' s₂', (a, s₁', s₂') ∈ μ.support →
          rel s₁' s₂' ∨ (dead₁ s₁' ∧ dead₂ s₂')) ∨
      ((∀ a s₁', (a, s₁') ∈ (h₁ q s₁).support → dead₁ s₁') ∧
       (∀ a s₂', (a, s₂') ∈ (h₂ q s₂).support → dead₂ s₂')))
    (prog : ProbOracleComp spec Bool) (s₁ : S₁) (s₂ : S₂) (hrel : rel s₁ s₂) :
    (ProbOracleComp.runWith h₁ prog s₁).map post₁ =
      (ProbOracleComp.runWith h₂ prog s₂).map post₂ := by
  have hkill {S : Type} (h : (q : Query) → StateT S PMF (spec q))
      (dead : S → Prop) (post : Bool × S → Bool)
      (hdp : ∀ b s, dead s → post (b, s) = false)
      (hdm : ∀ q s, dead s → ∀ a s', (a, s') ∈ (h q s).support → dead s')
      (p : ProbOracleComp spec Bool) (t : S) (ht : dead t) :
      (ProbOracleComp.runWith h p t).map post = PMF.pure false := by
    refine PMF.ext fun b => ?_
    have hsupp : ∀ x ∈ (ProbOracleComp.runWith h p t).support, post x = false := by
      intro x hx
      exact hdp x.1 x.2 (ProbOracleComp.runWith_invariant h dead hdm p t ht x.1 x.2 hx)
    rw [PMF.map_apply]
    cases b with
    | true =>
      simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
      exact tsum_eq_zero_iff.mpr fun x => by
        by_cases hx : (ProbOracleComp.runWith h p t) x = 0
        · simp [hx]
        · have := hsupp x ((PMF.mem_support_iff _ _).mpr hx)
          simp [this]
    | false =>
      simp only [PMF.pure_apply, ↓reduceIte]
      trans ∑' x, (ProbOracleComp.runWith h p t) x
      · exact tsum_congr fun x => by
          by_cases hx : (ProbOracleComp.runWith h p t) x = 0
          · simp [hx]
          · have := hsupp x ((PMF.mem_support_iff _ _).mpr hx)
            simp [this]
      · exact PMF.tsum_coe _
  induction prog using OracleComp.induction generalizing s₁ s₂ with
  | pure b =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, hpost b s₁ s₂ hrel]
  | query_bind q cont ih =>
    cases q with
    | inl k =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      exact congrArg (PMF.bind _) (funext fun x => ih x s₁ s₂ hrel)
    | inr req =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      dsimp only [StateT.run]
      rcases hstep req s₁ s₂ hrel with ⟨μ, hμ₁, hμ₂, hμsupp⟩ | ⟨hd₁, hd₂⟩
      · rw [← hμ₁, ← hμ₂, PMF.bind_map, PMF.bind_map]
        refine PMF.bind_congr_on_support μ _ _ fun x hx => ?_
        rcases x with ⟨a, s₁', s₂'⟩
        rcases hμsupp a s₁' s₂' hx with hrel' | ⟨hd₁', hd₂'⟩
        · exact ih a s₁' s₂' hrel'
        · dsimp only [Function.comp_def]
          rw [hkill h₁ dead₁ post₁ hdead₁_post hdead₁_mono (cont a) s₁' hd₁',
            hkill h₂ dead₂ post₂ hdead₂_post hdead₂_mono (cont a) s₂' hd₂']
      · have hL : ((h₁ req s₁).bind fun x =>
            (ProbOracleComp.runWith h₁ (cont x.1) x.2).map post₁) = PMF.pure false := by
          trans (h₁ req s₁).bind fun _ => PMF.pure false
          · exact PMF.bind_congr_on_support _ _ _ fun x hx =>
              hkill h₁ dead₁ post₁ hdead₁_post hdead₁_mono (cont x.1) x.2 (hd₁ x.1 x.2 hx)
          · exact PMF.bind_const _ _
        have hR : ((h₂ req s₂).bind fun x =>
            (ProbOracleComp.runWith h₂ (cont x.1) x.2).map post₂) = PMF.pure false := by
          trans (h₂ req s₂).bind fun _ => PMF.pure false
          · exact PMF.bind_congr_on_support _ _ _ fun x hx =>
              hkill h₂ dead₂ post₂ hdead₂_post hdead₂_mono (cont x.1) x.2 (hd₂ x.1 x.2 hx)
          · exact PMF.bind_const _ _
        rw [hL, hR]

/-- If `l.any p = true`, then `l.zipIdx.find? (fun x => p x.1)` returns an element and its valid
index. -/
theorem exists_find?_zipIdx_of_any {α : Type} (l : List α) (p : α → Bool)
    (hany : l.any p = true) :
    ∃ a i, l.zipIdx.find? (fun x => p x.1) = some (a, i) ∧ i < l.length ∧
      l[i]? = some a ∧ p a = true := by
  cases hf : l.zipIdx.find? (fun x => p x.1) with
  | none =>
    rw [List.any_eq_true] at hany
    rcases hany with ⟨a, ha, hpa⟩
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨i, hi, rfl⟩
    have hmem : (l[i], i) ∈ l.zipIdx := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hi], by simp⟩
    have := List.find?_eq_none.mp hf (l[i], i) hmem
    simp [hpa] at this
  | some x =>
    rcases x with ⟨a, i⟩
    have hpa : p a = true := List.find?_some (p := fun y : α × ℕ => p y.1) hf
    have hmem : (a, i) ∈ l.zipIdx := List.mem_of_find?_eq_some hf
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨k, hk, heq⟩
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨l[k], k, rfl, hk, List.getElem?_eq_getElem hk, hpa⟩

/-- If `l.zipIdx.find? pred = some (a, k)`, then `k < l.length`, `l[k] = a`, and
`pred (a, k) = true`. -/
theorem spec_of_find?_zipIdx_eq_some {α : Type} {l : List α} {pred : α × ℕ → Bool}
    {a : α} {k : ℕ} (hf : l.zipIdx.find? pred = some (a, k)) :
    ∃ hk : k < l.length, l[k] = a ∧ pred (a, k) = true := by
  have hp := List.find?_some hf
  have hmem := List.mem_of_find?_eq_some hf
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨m, hm, heq⟩
  simp only [List.length_zipIdx] at hm
  simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact ⟨hm, rfl, hp⟩

/-- Two equal-length lists agreeing pointwise on predicate `p` yield the same first-match index in
`zipIdx.find?`. -/
theorem find?_zipIdx_map_snd_eq {α : Type} {l₁ l₂ : List α} (hlen : l₁.length = l₂.length)
    (p : α → Bool) (hpoint : ∀ k (h1 : k < l₁.length) (h2 : k < l₂.length), p l₁[k] = p l₂[k]) :
    (l₁.zipIdx.find? fun x => p x.1).map Prod.snd =
      (l₂.zipIdx.find? fun x => p x.1).map Prod.snd := by
  have hgen : ∀ (n : ℕ) (xs ys : List α), xs.length = ys.length →
      (∀ k (h1 : k < xs.length) (h2 : k < ys.length), p xs[k] = p ys[k]) →
      ((xs.zipIdx n).find? fun x => p x.1).map Prod.snd =
        ((ys.zipIdx n).find? fun x => p x.1).map Prod.snd := by
    intro n xs
    induction xs generalizing n with
    | nil => intro ys hly _; cases ys <;> simp_all
    | cons x xs ih =>
      intro ys hly hpt
      cases ys with
      | nil => simp at hly
      | cons y ys =>
        simp only [List.zipIdx_cons, List.find?_cons]
        have h0 := hpt 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h0
        rw [h0]
        cases p y
        · exact ih (n + 1) ys (by simpa using hly) fun k hk1 hk2 =>
            hpt (k + 1) (by simpa using hk1) (by simpa using hk2)
        · rfl
  exact hgen 0 l₁ l₂ hlen hpoint

end Cslib.Crypto.Protocols.AKE
