/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Lazy-vs-Eager Single-Draw Sampling for Stateful Oracle Handlers

Generic lazy-vs-eager single-draw pre-sampling rules for stateful PMF handlers run via
`Cslib.ProbOracleComp.runWith` (distinct from the stateless oracle pre-sampling in
`CslibFrontier.Languages.Probabilistic.Presample`).

## Main definitions

* `Cslib.ProbOracleComp.presampleRelate`: relational coupling pairing an oracle state `s` with a
  value recovered via `read s` (if already drawn) or freshly sampled from `dR`.

* `Cslib.ProbOracleComp.writeOnceRelate`, `Cslib.ProbOracleComp.writeOnceEager`: the coupling and
  the eager handler for a draw that the handler makes at most once and records in its state
  through a flag `drawn : S → Bool`.

## Interface lemmas

* `Cslib.ProbOracleComp.presampleRelate_fst_eq`: every pair in the support of `presampleRelate`
  retains `s` in its first coordinate.
* `Cslib.ProbOracleComp.presample_pure_step`, `Cslib.ProbOracleComp.presample_draw_step`,
  `Cslib.ProbOracleComp.presample_indep_step`, `Cslib.ProbOracleComp.presample_map_indep`,
  `Cslib.ProbOracleComp.presample_coord_ne`, `Cslib.ProbOracleComp.presample_coord_self`:
  single-step pre-sampling helpers for pure `read`-preserving steps, single-draw recovery steps,
  general `read`-preserving transitions, mapped transitions, and per-coordinate slot updates on
  `ι → σ`.

## Main results

* `Cslib.ProbOracleComp.runWith_presample`: lifting a single-step pre-sampling commutation to full
  adaptive `ProbOracleComp` executions via `runWith`.
* `Cslib.ProbOracleComp.runWith_writeOnce_eq_bind`: a write-once draw can be made up front; its
  step hypotheses are discharged with `Cslib.ProbOracleComp.writeOnce_fresh_const`,
  `Cslib.ProbOracleComp.writeOnce_fresh_draw` and `Cslib.ProbOracleComp.writeOnce_fresh_pure`.
-/

public section

namespace Cslib.ProbOracleComp

open Probability

/-- Couple a handler state `s` with a single parameter drawn lazily from `dR` on first access,
recovering it via `read s` once recorded. -/
@[expose] noncomputable def presampleRelate {State R : Type} (dR : PMF R)
    (read : State → Option R) (s : State) : PMF (State × R) :=
  match read s with
  | none => dR.map (s, ·)
  | some r => PMF.pure (s, r)

/-- Every pair in the support of `presampleRelate d₀ read s` retains `s` in its first coordinate. -/
theorem presampleRelate_fst_eq {State R : Type} {d₀ : PMF R} {read : State → Option R}
    {s s' : State} {r : R} (hm : (s', r) ∈ (presampleRelate d₀ read s).support) : s' = s := by
  dsimp only [presampleRelate] at hm
  cases h : read s with
  | none =>
    simp only [h, PMF.mem_support_map_iff] at hm
    rcases hm with ⟨_, _, heq⟩
    cases heq
    rfl
  | some _ =>
    simp only [h, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hm.1

/-- Shared lazy-vs-eager single-draw pre-sampling rule for stateful PMF handlers. -/
theorem runWith_presample {Query α State R : Type} {spec : Query → Type}
    (step : PMF R → (q : Query) → StateT State PMF (spec q))
    (dR : PMF R) (read : State → Option R) (s₀ : State) (h₀ : read s₀ = none)
    (hstep : ∀ q s,
      (step dR q s).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind fun p =>
        (step (PMF.pure p.2) q p.1).map fun (x : spec q × State) => (x.1, (x.2, p.2)))
    (prog : ProbOracleComp spec α) :
    (ProbOracleComp.runWith (step dR) prog s₀).map Prod.fst =
      dR.bind fun r => (ProbOracleComp.runWith (step (PMF.pure r)) prog s₀).map Prod.fst := by
  let f₂ : (q : Query) → StateT (State × R) PMF (spec q) :=
    fun q p => (step (PMF.pure p.2) q p.1).map fun x => (x.1, (x.2, p.2))
  have h := runWith_map_fst_simulation_of_invariant (step dR) f₂ (presampleRelate dR read)
    (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun q s _ => hstep q s) prog s₀ trivial
  rw [h]
  dsimp only [presampleRelate]
  rw [h₀, PMF.bind_map]
  refine congrArg dR.bind (funext fun r => ?_)
  exact ProbOracleComp.runWith_map_fst_of_invariant f₂ (step (PMF.pure r)) Prod.fst
    (fun p => p.2 = r)
    (fun q p hp _ p' hm => by
      rw [PMF.mem_support_map_iff] at hm
      rcases hm with ⟨_, _, heq⟩
      cases heq
      exact hp)
    (fun q p hp => by
      subst hp
      simp only [f₂, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _)
    prog (s₀, r) rfl

/-- Single-step pre-sampling helper for a general transition `m` whose support leaves `read`
invariant and whose switched handler commutes `r` out untouched. -/
theorem presample_indep_step {α State R : Type} {d₀ : PMF R} {read : State → Option R}
    {s : State} (m : PMF (α × State)) {g : State × R → PMF (α × (State × R))}
    (hread : ∀ a s', (a, s') ∈ m.support → read s' = read s)
    (hg : ∀ r, g (s, r) = m.map fun p => (p.1, (p.2, r))) :
    m.bind (fun p => (presampleRelate d₀ read p.2).map (p.1, ·)) =
      (presampleRelate d₀ read s).bind g := by
  have hsup : m.bind (fun p => (presampleRelate d₀ read p.2).map (p.1, ·)) =
      m.bind (fun p => (presampleRelate d₀ read s).map fun q => (p.1, (p.2, q.2))) := by
    refine Probability.PMF.bind_congr_on_support m _ _ fun ⟨a, s'⟩ hm => ?_
    simp only [presampleRelate, hread a s' hm]
    cases read s with
    | none => simp only [PMF.map_comp, Function.comp_def]
    | some _ => simp only [PMF.pure_map]
  rw [hsup]
  dsimp only [presampleRelate]
  cases read s with
  | none =>
    simp only [pmf_norm, hg]
    simp only [PMF.map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  | some _ =>
    simp only [pmf_norm, hg]
    rfl

/-- Single-step pre-sampling helper for pure transitions that leave `read` invariant. -/
theorem presample_pure_step {α State R : Type} {dR : PMF R} {read : State → Option R}
    {a : α} {s s' : State} {g : State × R → PMF (α × (State × R))}
    (hread : read s' = read s) (hg : ∀ r, g (s, r) = PMF.pure (a, (s', r))) :
    (PMF.pure (a, s')).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind g :=
  presample_indep_step (PMF.pure (a, s'))
    (fun _ _ hm => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2 ▸ hread)
    fun r => by rw [PMF.pure_map, hg r]

/-- Single-step pre-sampling helper for the unique step that draws from `dR` and records the
result so `read` recovers it. -/
theorem presample_draw_step {α State R : Type} {dR : PMF R} {read : State → Option R}
    {s : State} {out : R → α × State} {g : State × R → PMF (α × (State × R))}
    (hnone : read s = none) (hsome : ∀ r, read (out r).2 = some r)
    (hg : ∀ r, g (s, r) = PMF.pure ((out r).1, ((out r).2, r))) :
    (dR.map out).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind g := by
  simp only [presampleRelate, hnone, PMF.bind_map, Function.comp_def, hg]
  refine congrArg dR.bind (funext fun r => ?_)
  simp only [hsome r, PMF.pure_map]

/-- Single-step pre-sampling helper for a mapped transition `m.map fun t => (res t, upd t s)`
whose update preserves `read s`. -/
theorem presample_map_indep {α τ State R : Type} {d₀ : PMF R}
    (read : State → Option R) {s : State} (m : PMF τ)
    (res : τ → α) (upd : τ → State → State)
    (hread : ∀ t, read (upd t s) = read s)
    {g : State × R → PMF (α × (State × R))}
    (hg : ∀ r, g (s, r) = (m.map fun t => (res t, upd t s)).map fun x => (x.1, (x.2, r))) :
    (m.map fun t => (res t, upd t s)).bind
        (fun p => (presampleRelate d₀ read p.2).map (p.1, ·)) =
      (presampleRelate d₀ read s).bind g := by
  refine presample_indep_step _ (fun _ _ hm => ?_) hg
  rw [PMF.mem_support_map_iff] at hm
  rcases hm with ⟨t, _, heq⟩
  cases heq
  exact hread t

/-- Updating coordinate `j ≠ j₀` of `ι → σ` preserves `fun st => read (st j₀)` and commutes with
single-draw pre-sampling at `j₀`. -/
theorem presample_coord_ne {α ι σ τ R : Type} [DecidableEq ι] {d₀ : PMF R}
    (read : σ → Option R) {j j₀ : ι} (hj : j ≠ j₀) (st : ι → σ)
    (m : PMF (α × τ)) (wrap : τ → σ)
    {g : (ι → σ) × R → PMF (α × ((ι → σ) × R))}
    (hg : ∀ r, g (st, r) =
      (m.map fun p => (p.1, Function.update st j (wrap p.2))).map fun x => (x.1, (x.2, r))) :
    (m.map fun p => (p.1, Function.update st j (wrap p.2))).bind
        (fun p => (presampleRelate d₀ (fun s => read (s j₀)) p.2).map (p.1, ·)) =
      (presampleRelate d₀ (fun s => read (s j₀)) st).bind g :=
  presample_map_indep (fun (s : ι → σ) => read (s j₀)) m (fun p => p.1)
    (fun p s => Function.update s j (wrap p.2))
    (fun p => congrArg read (Function.update_of_ne (Ne.symm hj) (wrap p.2) st)) hg

/-- Lifting a single-slot pre-sampling step on `τ` into coordinate `j₀` of `ι → σ`, where
`proj : σ → τ` reads slot `j₀`, `wrap : τ → σ` writes it back, and `slotRead` agrees with
`read ∘ proj` on wrapped and arbitrary states. -/
theorem presample_coord_self {α ι σ τ R : Type} [DecidableEq ι] {d₀ : PMF R}
    (slotRead : σ → Option R) (read : τ → Option R) (proj : σ → τ) (wrap : τ → σ)
    (hwrap : ∀ t, slotRead (wrap t) = read t) (hproj : ∀ s, slotRead s = read (proj s))
    (j₀ : ι) (st : ι → σ) (f : PMF R → τ → PMF (α × τ))
    (hf : (f d₀ (proj (st j₀))).bind
        (fun p => (presampleRelate d₀ read p.2).map (p.1, ·)) =
      (presampleRelate d₀ read (proj (st j₀))).bind fun p =>
        (f (PMF.pure p.2) p.1).map fun x => (x.1, (x.2, p.2))) :
    ((f d₀ (proj (st j₀))).map fun p =>
        (p.1, Function.update st j₀ (wrap p.2))).bind
        (fun p => (presampleRelate d₀ (fun s => slotRead (s j₀)) p.2).map (p.1, ·)) =
      (presampleRelate d₀ (fun s => slotRead (s j₀)) st).bind fun p =>
        ((f (PMF.pure p.2) (proj (p.1 j₀))).map fun q =>
            (q.1, Function.update p.1 j₀ (wrap q.2))).map
          fun x => (x.1, (x.2, p.2)) := by
  have hrel : ∀ s',
      presampleRelate d₀ (fun s => slotRead (s j₀)) (Function.update st j₀ (wrap s')) =
        (presampleRelate d₀ read s').map
          fun y => (Function.update st j₀ (wrap y.1), y.2) := fun s' => by
    dsimp only [presampleRelate]
    rw [Function.update_self, hwrap s']
    cases read s' with
    | none => simp only [PMF.map_comp, Function.comp_def]
    | some _ => simp only [PMF.pure_map]
  have hst : presampleRelate d₀ (fun s => slotRead (s j₀)) st =
      (presampleRelate d₀ read (proj (st j₀))).map fun y => (st, y.2) := by
    dsimp only [presampleRelate]
    rw [hproj (st j₀)]
    cases read (proj (st j₀)) with
    | none => simp only [PMF.map_comp, Function.comp_def]
    | some _ => simp only [PMF.pure_map]
  have h1 : ((f d₀ (proj (st j₀))).map fun p =>
        (p.1, Function.update st j₀ (wrap p.2))).bind
        (fun p => (presampleRelate d₀ (fun s => slotRead (s j₀)) p.2).map (p.1, ·)) =
      ((f d₀ (proj (st j₀))).bind
        (fun p => (presampleRelate d₀ read p.2).map (p.1, ·))).map
        fun z => (z.1, (Function.update st j₀ (wrap z.2.1), z.2.2)) := by
    simp only [pmf_norm, Function.comp_def, hrel]
  rw [h1, hf, hst, PMF.map_bind, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨s', r⟩ hm => ?_
  obtain rfl := presampleRelate_fst_eq hm
  simp only [pmf_norm, Function.comp_def]

/-! ### Write-once draws recorded in the handler state -/

/-- Pre-sampling coupling relation for a write-once draw tracked by `drawn : S → Bool`. -/
@[expose] noncomputable def writeOnceRelate {S R : Type} (drawn : S → Bool) (dR : PMF R)
    (s : S) : PMF (S × Option R) :=
  if drawn s then PMF.pure (s, none) else dR.map fun r => (s, some r)

/-- Eagerly pre-sampled handler corresponding to `step` once `r` is drawn upfront. Does not depend
on the draw distribution `dR`. -/
@[expose] noncomputable def writeOnceEager {Query S R : Type} {spec : Query → Type}
    (step : PMF R → (q : Query) → StateT S PMF (spec q)) (drawn : S → Bool) (r₀ : R)
    (q : Query) : StateT (S × Option R) PMF (spec q)
  | (s, some r) =>
      (step (PMF.pure r) q s).map fun p => (p.1, (p.2, if drawn p.2 then none else some r))
  | (s, none) =>
      (step (PMF.pure r₀) q s).map fun p => (p.1, (p.2, none))

/-- Generic write-once pre-sampling lemma: if `step dR` uses `dR` at most once (moving `drawn` from
`false` to `true`), then running `step dR` from `s₀` equals drawing `r ~ dR` upfront and running
the `dR`-independent eager handler `writeOnceEager step drawn r₀`. -/
theorem runWith_writeOnce_eq_bind {Query α S R : Type} {spec : Query → Type}
    (step : PMF R → (q : Query) → StateT S PMF (spec q)) (drawn : S → Bool) (r₀ : R)
    (dR : PMF R) (s₀ : S) (h₀ : drawn s₀ = false)
    (hspent : ∀ q s, drawn s = true →
      step dR q s = step (PMF.pure r₀) q s ∧
        ∀ p ∈ (step (PMF.pure r₀) q s).support, drawn p.2 = true)
    (hfresh : ∀ q s, drawn s = false →
      (step dR q s).bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
        dR.bind fun r => (step (PMF.pure r) q s).map fun p =>
          (p.1, (p.2, if drawn p.2 then none else some r)))
    (prog : ProbOracleComp spec α) :
    (ProbOracleComp.runWith (step dR) prog s₀).map Prod.fst =
      dR.bind fun r =>
        (ProbOracleComp.runWith (writeOnceEager step drawn r₀) prog (s₀, some r)).map Prod.fst := by
  have hsim := runWith_map_fst_simulation_of_invariant (step dR) (writeOnceEager step drawn r₀)
    (writeOnceRelate drawn dR) (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun q s _ => by
      cases hd : drawn s with
      | true =>
        obtain ⟨heq, hsupp⟩ := hspent q s hd
        rw [heq]
        simp only [writeOnceRelate, writeOnceEager, hd, ↓reduceIte, PMF.pure_bind,
          ← PMF.bind_pure_comp]
        refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
        simp only [hsupp p hp, ↓reduceIte, PMF.pure_bind, Function.comp_def]
      | false =>
        simp only [writeOnceRelate, hd, Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
        exact hfresh q s hd) prog s₀ trivial
  rw [hsim]
  simp only [writeOnceRelate, h₀, Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
  rfl

/-- Fresh-step helper: a `dR`-independent transition preserving `drawn = false` commutes with
`writeOnceRelate`. -/
theorem writeOnce_fresh_const {α S R : Type} {drawn : S → Bool} {dR : PMF R}
    (m : PMF (α × S)) (hm : ∀ p ∈ m.support, drawn p.2 = false) :
    m.bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
      dR.bind fun r => m.map fun p => (p.1, (p.2, if drawn p.2 then none else some r)) := by
  have h1 : m.bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
      m.bind fun p => dR.bind fun r => PMF.pure (p.1, (p.2, some r)) := by
    refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
    simp only [writeOnceRelate, hm p hp, Bool.false_eq_true, ↓reduceIte,
      ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  have h2 : dR.bind (fun r => m.map fun p => (p.1, (p.2, if drawn p.2 then none else some r))) =
      dR.bind fun r => m.bind fun p => PMF.pure (p.1, (p.2, some r)) := by
    refine congrArg dR.bind (funext fun r => ?_)
    rw [← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
    simp only [hm p hp, Bool.false_eq_true, ↓reduceIte, Function.comp_def]
  rw [h1, h2, PMF.bind_comm]

/-- Fresh-step helper: a single `dR`-draw step setting `drawn = true` commutes with
`writeOnceRelate`. -/
theorem writeOnce_fresh_draw {α S R : Type} {drawn : S → Bool} {dR : PMF R}
    (k : R → PMF (α × S)) (hk : ∀ r, ∀ p ∈ (k r).support, drawn p.2 = true) :
    (dR.bind k).bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
      dR.bind fun r => (k r).map fun p => (p.1, (p.2, if drawn p.2 then none else some r)) := by
  rw [PMF.bind_bind]
  refine congrArg dR.bind (funext fun r => ?_)
  rw [← PMF.bind_pure_comp]
  refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
  simp only [writeOnceRelate, hk r p hp, ↓reduceIte, PMF.pure_map, Function.comp_def]

/-- Fresh-step helper for a deterministic `PMF.pure` transition preserving `drawn = false`. -/
theorem writeOnce_fresh_pure {α S R : Type} (drawn : S → Bool) {dR : PMF R}
    (a : α) {s : S} (hs : drawn s = false) :
    (PMF.pure (a, s)).bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
      dR.bind fun r => (PMF.pure (a, s)).map fun p =>
        (p.1, (p.2, if drawn p.2 then none else some r)) :=
  writeOnce_fresh_const (PMF.pure (a, s)) fun p hp => by
    rw [PMF.mem_support_pure_iff] at hp; subst hp; exact hs

end Cslib.ProbOracleComp
