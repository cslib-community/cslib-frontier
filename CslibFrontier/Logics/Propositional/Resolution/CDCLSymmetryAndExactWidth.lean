/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Semantics.LTS.Basic
public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CountingPrinciple
public import CslibFrontier.Logics.Propositional.OrderingPrinciple
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Pigeonhole.Extension
public import CslibFrontier.Logics.Propositional.Resolution
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.Tautology
import CslibFrontier.Logics.Propositional.Resolution.PigeonholeSpace
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-`Real` Two-Way `CDCL ↔ Resolution`, Symmetry-Rule `PHP`, and Exact Resolution Widths

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` (`assert_not_exists Real`,
`assert_not_exists Complex`) propositional Resolution proof complexity:

1. **Quantitative `CDCL ↔ Resolution` Equivalence** [PipatsrisawatDarwiche2011]
   [AtseriasFichteThurley2011]: minimal proof-complexity 1-UIP asserting `CDCL` LTS over
   `Clause V` (with explicit reverse-trail `ConflictResolves`, complementing the algorithmic
   solver transition system in `CslibFrontier.Algorithms.Lean.CDCL.System` without cross-layer
   imports), simulating general Resolution in `(n + 2) (w + 1) s` steps and extracting Resolution
   in `(2 n + 1) T + 1` lines.
2. **Krishnamurthy Global Symmetry-Rule Resolution (`SymRes`)** [Krishnamurthy1985]: soundness,
   rigid-formula collapse, and exact `(2 n² + 2 n + 1)`-line refutation of
   `CNF.pigeonhole (n + 1) n`.
3. **Exact Zero-Slack Resolution Width Laws** [Stalmarck1996] [BonetGalesi2001]
   [AtseriasDalmau2008]: exact `iff`s for `pigeonhole`, `pigeonholeExt`, `ordering`, and
   `countTwo (2 * k + 1)` (with sharp `2 k`-pebble Duplicator strategy existence vs. `2 k + 1`
   impossibility).

## Main definitions

* `Cslib.Logic.PL.CDCLTrailEntry`, `Cslib.Logic.PL.CDCLState`, `Cslib.Logic.PL.CDCLMove`:
  trail entries, solver states, and transition labels of 1-UIP `CDCL`.
* `Cslib.Logic.PL.CNF.ConflictResolves`, `Cslib.Logic.PL.CNF.CDCLStep`,
  `Cslib.Logic.PL.CNF.cdclLTS`, `Cslib.Logic.PL.CNF.CDCLRefutableInSteps`: reverse-trail conflict
  resolution, 1-UIP `CDCL` transitions, labelled transition system, and bounded-step refutability.
* `Cslib.Logic.PL.CNF.IsSymmetry`, `Cslib.Logic.PL.CNF.IsSymProof`,
  `Cslib.Logic.PL.CNF.SymRefutableInSize`: global formula symmetries and Krishnamurthy's `SymRes`
  proof system.

## Main results

* `Cslib.Logic.PL.CNF.CDCLRefutableInSteps.refutableInSize`: soundness and `(2 n + 1) T + 1`
  extraction from `CDCL` to general Resolution.
* `Cslib.Logic.PL.CNF.IsProof.cdclRefutableInSteps_of_width_le`,
  `Cslib.Logic.PL.CNF.RefutableInSize.cdclRefutableInSteps`: width-sensitive and general
  polynomial simulation of Resolution by 1-UIP `CDCL`.
* `Cslib.Logic.PL.CNF.symRefutableInSize_sound_and_rigid`: soundness of `SymRes`, inclusion of
  Resolution, and equivalence on rigid formulas.
* `Cslib.Logic.PL.CNF.symRefutableInSize_pigeonhole_succ`: Krishnamurthy's `(2 n² + 2 n + 1)`-line
  `SymRes` refutation of `CNF.pigeonhole (n + 1) n`.
* `Cslib.Logic.PL.CNF.refutableInWidth_pigeonhole_iff`,
  `Cslib.Logic.PL.CNF.refutableInWidth_pigeonholeExt_iff`: exact Resolution refutation widths of
  `CNF.pigeonhole m n` and `CNF.pigeonholeExt m n` for `n < m`.
* `Cslib.Logic.PL.CNF.refutableInWidth_ordering_iff_and_cdcl`: exact Resolution refutation width
  and polynomial `CDCL` refutation bound for `CNF.ordering n`.
* `Cslib.Logic.PL.CNF.nonempty_duplicatorStrategy_countTwo`,
  `Cslib.Logic.PL.CNF.refutableInWidth_countTwo_iff`: winning `2 k`-pebble Duplicator strategy,
  exact width `2 k`, and `(2 k + 1)`-pebble impossibility on `CNF.countTwo (2 * k + 1)`.

## References

* [M. Ajtai, *Parity and the Pigeonhole Principle*][Ajtai1990]
* [A. Atserias, V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [A. Atserias, J. K. Fichte, M. Thurley, *Clause-Learning Algorithms with Many Restarts and
  Bounded-Width Resolution*][AtseriasFichteThurley2011]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
* [M. L. Bonet, N. Galesi, *Optimality of size-width tradeoffs for resolution*][BonetGalesi2001]
* [B. Krishnamurthy, *Short proofs for tricky formulas*][Krishnamurthy1985]
* [K. Pipatsrisawat, A. Darwiche, *On the power of clause-learning SAT solvers as resolution
  engines*][PipatsrisawatDarwiche2011]
* [G. Stålmarck, *Short resolution proofs for a sequence of tricky formulas*][Stalmarck1996]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. 1-UIP `CDCL` Transition System and Two-Way Polynomial Equivalence with Resolution -/

/-- Entry on a proof-complexity `CDCL` trail: assigned literal and optional propagation reason. -/
structure CDCLTrailEntry (V : Type*) where
  /-- Assigned literal on the trail. -/
  lit : Literal V
  /-- `none` for a branching decision, or `some r` for unit propagation from reason clause `r`. -/
  reason : Option (Clause V)

/-- Solver state of 1-UIP `CDCL`: active clause database and newest-first assignment trail. -/
structure CDCLState (V : Type*) where
  /-- Active CNF database (initial clauses plus learned clauses). -/
  clauses : CNF V
  /-- Newest-first assignment trail. -/
  trail : List (CDCLTrailEntry V)

/-- Transition label of 1-UIP `CDCL` with asserting learning, backjumping, and restarts. -/
inductive CDCLMove (V : Type*) where
  /-- Branch on an unassigned literal `l`. -/
  | decide (l : Literal V)
  /-- Unit-propagate `l` from clause `c`. -/
  | propagate (c : Clause V) (l : Literal V)
  /-- Learn 1-UIP asserting clause `learned`, backjump to `bjTrail`, and propagate `uip`. -/
  | learnBackjump (conflict learned : Clause V) (uip : Literal V)
      (bjTrail : List (CDCLTrailEntry V))
  /-- Learn the empty clause from a level-`0` conflict. -/
  | learnEmpty (conflict : Clause V)
  /-- Clear the assignment trail while keeping all learned clauses. -/
  | restart

namespace CNF

/-- Reverse-trail input-resolution chain peeling propagated literals during conflict analysis. -/
inductive ConflictResolves [DecidableEq V] :
    List (CDCLTrailEntry V) → Clause V → Clause V → Prop where
  /-- Stop with the current conflict clause. -/
  | done {tr : List (CDCLTrailEntry V)} {c : Clause V} : ConflictResolves tr c c
  /-- Skip the head trail entry without resolving. -/
  | skip {e : CDCLTrailEntry V} {tr : List (CDCLTrailEntry V)} {c d : Clause V}
      (h : ConflictResolves tr c d) : ConflictResolves (e :: tr) c d
  /-- Resolve the active conflict clause `c` against the head propagation reason `r` on `l.1`. -/
  | resolve {l : Literal V} {r c d : Clause V} {tr : List (CDCLTrailEntry V)}
      (hl : l.negate ∈ c) (hr : l ∈ r)
      (h : ConflictResolves tr (if l.2 then r.resolvent c l.1 else c.resolvent r l.1) d) :
      ConflictResolves (⟨l, some r⟩ :: tr) c d

/-- Valid transition step of 1-UIP `CDCL` on formula `φ`. -/
inductive CDCLStep [DecidableEq V] (φ : CNF V) :
    CDCLState V → CDCLMove V → CDCLState V → Prop where
  /-- Branch on an unassigned variable occurring in `φ.vars`. -/
  | decide {S : CDCLState V} {l : Literal V}
      (hv : l.1 ∈ φ.vars) (hunset : ∀ e ∈ S.trail, e.lit.1 ≠ l.1) :
      CDCLStep φ S (.decide l) ⟨S.clauses, ⟨l, none⟩ :: S.trail⟩
  /-- Unit-propagate unassigned literal `l ∈ c` when all other literals of `c` are falsified. -/
  | propagate {S : CDCLState V} {c : Clause V} {l : Literal V}
      (hc : c ∈ S.clauses) (hl : l ∈ c) (hunset : ∀ e ∈ S.trail, e.lit.1 ≠ l.1)
      (hunit : ∀ x ∈ c, x ≠ l → ∃ e ∈ S.trail, e.lit = x.negate) :
      CDCLStep φ S (.propagate c l) ⟨S.clauses, ⟨l, some c⟩ :: S.trail⟩
  /-- Derive asserting clause `d` by `ConflictResolves`, backjump over a decision, and propagate. -/
  | learnBackjump {S : CDCLState V} {c d : Clause V} {uip : Literal V}
      {bjTrail : List (CDCLTrailEntry V)}
      (hc : c ∈ S.clauses) (hfals : ∀ x ∈ c, ∃ e ∈ S.trail, e.lit = x.negate)
      (hres : ConflictResolves S.trail c d) (huip : uip ∈ d)
      (hsuff : ∃ pre dec, S.trail = pre ++ ⟨dec, none⟩ :: bjTrail)
      (hunset : ∀ e ∈ bjTrail, e.lit.1 ≠ uip.1)
      (hassert : ∀ x ∈ d, x ≠ uip → ∃ e ∈ bjTrail, e.lit = x.negate) :
      CDCLStep φ S (.learnBackjump c d uip bjTrail)
        ⟨d :: S.clauses, ⟨uip, some d⟩ :: bjTrail⟩
  /-- Derive the empty clause `[]` from a falsified clause via `ConflictResolves`. -/
  | learnEmpty {S : CDCLState V} {c : Clause V}
      (hc : c ∈ S.clauses) (hfals : ∀ x ∈ c, ∃ e ∈ S.trail, e.lit = x.negate)
      (hres : ConflictResolves S.trail c []) :
      CDCLStep φ S (.learnEmpty c) ⟨[] :: S.clauses, []⟩
  /-- Restart the trail to `[]` preserving `S.clauses`. -/
  | restart {S : CDCLState V} :
      CDCLStep φ S .restart ⟨S.clauses, []⟩

/-- Labelled transition system of 1-UIP `CDCL` on `φ`. -/
@[expose] def cdclLTS [DecidableEq V] (φ : CNF V) : LTS (CDCLState V) (CDCLMove V) where
  Tr S m S' := φ.CDCLStep S m S'

/-- `φ` is refutable by 1-UIP `CDCL` in at most `T` transitions from `⟨φ, []⟩`. -/
@[expose] def CDCLRefutableInSteps [DecidableEq V] (φ : CNF V) (T : ℕ) : Prop :=
  ∃ (ms : List (CDCLMove V)) (S : CDCLState V),
    φ.cdclLTS.MTr ⟨φ, []⟩ ms S ∧ [] ∈ S.clauses ∧ ms.length ≤ T

private theorem fst_mem_vars_of_mem {φ : CNF V} {c : Clause V} (hc : c ∈ φ) {l : Literal V}
    (hl : l ∈ c) : l.1 ∈ φ.vars :=
  mem_vars.2 ⟨c, hc, l.2, by rcases l with ⟨_, _⟩; exact hl⟩

private theorem ensure_in_proof [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (hp : φ.IsProof ls) {c : Clause V} (hc : c ∈ φ ∨ c ∈ ls) :
    ∃ ext : List (Clause V), φ.IsProof (ext ++ ls) ∧ ext.length ≤ 1 ∧ c ∈ ext ++ ls := by
  rcases hc with hc | hc
  · exact ⟨[c], hp.mem hc, le_rfl, List.mem_cons_self⟩
  · exact ⟨[], hp, Nat.zero_le _, hc⟩

private theorem ConflictResolves.replay [DecidableEq V] {φ : CNF V}
    {tr : List (CDCLTrailEntry V)} {c d : Clause V} (h : ConflictResolves tr c d)
    {ls : List (Clause V)} (hp : φ.IsProof ls) (hc : c ∈ ls)
    (htr : ∀ l r, ⟨l, some r⟩ ∈ tr → r ∈ φ ∨ r ∈ ls) :
    ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧ ext.length ≤ 2 * tr.length ∧ d ∈ ext ++ ls := by
  induction h generalizing ls with
  | done => exact ⟨[], hp, Nat.zero_le _, hc⟩
  | skip _ ih =>
    obtain ⟨ext, hp', hlen, hd⟩ :=
      ih hp hc fun l r hlr => htr l r (List.mem_cons_of_mem _ hlr)
    exact ⟨ext, hp', hlen.trans (by simp only [List.length_cons]; omega), hd⟩
  | @resolve l r c d tr hl hr _ ih =>
    obtain ⟨ext₁, hp₁, hlen₁, hr_mem⟩ :=
      ensure_in_proof hp (htr l r List.mem_cons_self)
    have hc_mem : c ∈ ext₁ ++ ls := List.mem_append_right _ hc
    let res : Clause V := if l.2 then r.resolvent c l.1 else c.resolvent r l.1
    have hp_res : φ.IsProof (res :: (ext₁ ++ ls)) := by
      rcases l with ⟨v, b⟩
      cases b
      · exact hp₁.resolvent v hc_mem hr_mem hl hr
      · exact hp₁.resolvent v hr_mem hc_mem hr hl
    obtain ⟨ext₂, hp₂, hlen₂, hd⟩ := ih hp_res List.mem_cons_self fun l' r' hlr' =>
      (htr l' r' (List.mem_cons_of_mem _ hlr')).imp id fun hmem =>
        List.mem_cons_of_mem _ (List.mem_append_right _ hmem)
    refine ⟨ext₂ ++ res :: ext₁, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc, List.cons_append] using hp₂
    · simp only [List.length_append, List.length_cons]
      omega
    · simpa only [List.append_assoc, List.cons_append] using hd

private structure CDCLStateInv [DecidableEq V] (φ : CNF V) (S : CDCLState V)
    (ls : List (Clause V)) : Prop where
  proof : φ.IsProof ls
  clauses_ok : ∀ c ∈ S.clauses, c ∈ φ ∨ c ∈ ls
  trail_vars : ∀ e ∈ S.trail, e.lit.1 ∈ φ.vars
  trail_nodup : (S.trail.map fun e => e.lit.1).Nodup
  reasons_ok : ∀ l r, ⟨l, some r⟩ ∈ S.trail → r ∈ S.clauses

private theorem CDCLStateInv.trail_length_le [DecidableEq V] {φ : CNF V} {S : CDCLState V}
    {ls : List (Clause V)} (h : CDCLStateInv φ S ls) :
    S.trail.length ≤ φ.vars.toFinset.card := by
  have hsub : (S.trail.map fun e => e.lit.1).toFinset ⊆ φ.vars.toFinset := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
    exact List.mem_toFinset.2 (h.trail_vars e he)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.trail_nodup, List.length_map] at hcard
  exact hcard

private theorem CDCLStateInv.step [DecidableEq V] {φ : CNF V} {S S' : CDCLState V}
    {m : CDCLMove V} {ls : List (Clause V)} (h : CDCLStateInv φ S ls)
    (hstep : φ.CDCLStep S m S') :
    ∃ ext : List (Clause V),
      ext.length ≤ 2 * φ.vars.toFinset.card + 1 ∧ CDCLStateInv φ S' (ext ++ ls) := by
  have hconf : ∀ {c₀ d₀ : Clause V}, c₀ ∈ S.clauses → ConflictResolves S.trail c₀ d₀ →
      ∃ ext : List (Clause V),
        ext.length ≤ 2 * φ.vars.toFinset.card + 1 ∧ φ.IsProof (ext ++ ls) ∧
        d₀ ∈ ext ++ ls ∧ ∀ x ∈ d₀ :: S.clauses, x ∈ φ ∨ x ∈ ext ++ ls := by
    intro c₀ d₀ hc₀ hres₀
    obtain ⟨ext₁, hp₁, hlen₁, hc₁⟩ := ensure_in_proof h.proof (h.clauses_ok c₀ hc₀)
    obtain ⟨ext₂, hp₂, hlen₂, hd⟩ := hres₀.replay hp₁ hc₁ fun l r hlr =>
      (h.clauses_ok r (h.reasons_ok l r hlr)).imp id (List.mem_append_right _)
    have htr_len := h.trail_length_le
    refine ⟨ext₂ ++ ext₁, by rw [List.length_append]; omega,
      by simpa only [List.append_assoc] using hp₂,
      by simpa only [List.append_assoc] using hd, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr (by simpa only [List.append_assoc] using hd)
    · exact (h.clauses_ok x hx).imp id (List.mem_append_right _)
  cases hstep with
  | @decide l hv hunset =>
    refine ⟨[], Nat.zero_le _, h.proof, h.clauses_ok, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hv
      · exact h.trail_vars e he
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, h.trail_nodup⟩
      rintro hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hmem
      exact hunset e he heq
    · intro l' r' hlr
      rcases List.mem_cons.1 hlr with hno | hlr
      · cases hno
      · exact h.reasons_ok l' r' hlr
  | @propagate c l hc hl hunset _ =>
    have hlv : l.1 ∈ φ.vars := by
      rcases h.clauses_ok c hc with hcφ | hcls
      · exact fst_mem_vars_of_mem hcφ hl
      · exact h.proof.fst_mem_vars hcls hl
    refine ⟨[], Nat.zero_le _, h.proof, h.clauses_ok, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hlv
      · exact h.trail_vars e he
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, h.trail_nodup⟩
      rintro hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hmem
      exact hunset e he heq
    · intro l' r' hlr
      rcases List.mem_cons.1 hlr with heq | hlr
      · rcases CDCLTrailEntry.mk.inj heq with ⟨_, hsome⟩
        rcases Option.some.inj hsome with rfl
        exact hc
      · exact h.reasons_ok l' r' hlr
  | @learnBackjump c d uip bjTrail hc _ hres huip hsuff hunset _ =>
    obtain ⟨ext, hlen_ext, hp_ext, hd_mem, hcl_ext⟩ := hconf hc hres
    obtain ⟨pre, dec, htr_eq⟩ := hsuff
    have hbj_mem : ∀ e ∈ bjTrail, e ∈ S.trail := fun e he => by
      rw [htr_eq]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
    have hbj_nodup : (bjTrail.map fun e => e.lit.1).Nodup := by
      have hnd := h.trail_nodup
      rw [htr_eq, List.map_append, List.map_cons] at hnd
      exact (List.nodup_cons.1 hnd.of_append_right).2
    refine ⟨ext, hlen_ext, hp_ext, hcl_ext, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hp_ext.fst_mem_vars hd_mem huip
      · exact h.trail_vars e (hbj_mem e he)
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hbj_nodup⟩
      rintro hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hmem
      exact hunset e he heq
    · intro l' r' hlr
      rcases List.mem_cons.1 hlr with heq | hlr
      · rcases CDCLTrailEntry.mk.inj heq with ⟨_, hsome⟩
        rcases Option.some.inj hsome with rfl
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.reasons_ok l' r' (hbj_mem _ hlr))
  | @learnEmpty c hc _ hres =>
    obtain ⟨ext, hlen_ext, hp_ext, -, hcl_ext⟩ := hconf hc hres
    exact ⟨ext, hlen_ext, hp_ext, hcl_ext, by simp, List.nodup_nil, by simp⟩
  | restart =>
    exact ⟨[], Nat.zero_le _, h.proof,
      fun x hx => (h.clauses_ok x hx).imp id (List.mem_append_right _),
      by simp, List.nodup_nil, by simp⟩

/-- Soundness and `(2 n + 1) T + 1` extraction from `CDCL` to general Resolution. -/
theorem CDCLRefutableInSteps.refutableInSize [DecidableEq V] {φ : CNF V} {T : ℕ}
    (h : φ.CDCLRefutableInSteps T) :
    φ.RefutableInSize ((2 * φ.vars.toFinset.card + 1) * T + 1) ∧ ¬ φ.Satisfiable := by
  obtain ⟨ms, S, hmtr, hnil, hlen⟩ := h
  have hrun : ∀ {S₀ S₁ : CDCLState V} {ms : List (CDCLMove V)} {ls₀ : List (Clause V)},
      φ.cdclLTS.MTr S₀ ms S₁ → CDCLStateInv φ S₀ ls₀ →
      ∃ ext : List (Clause V),
        ext.length ≤ (2 * φ.vars.toFinset.card + 1) * ms.length ∧
        CDCLStateInv φ S₁ (ext ++ ls₀) := by
    intro S₀ S₁ ms ls₀ hm hinv
    induction hm generalizing ls₀ with
    | refl => exact ⟨[], Nat.zero_le _, hinv⟩
    | stepL hst _ ih =>
      obtain ⟨ext₁, hlen₁, hinv₁⟩ := hinv.step hst
      obtain ⟨ext₂, hlen₂, hinv₂⟩ := ih hinv₁
      refine ⟨ext₂ ++ ext₁, ?_, by simpa only [List.append_assoc] using hinv₂⟩
      rw [List.length_append, List.length_cons, Nat.mul_succ]
      omega
  have hinit : CDCLStateInv φ ⟨φ, []⟩ [] :=
    ⟨.nil, fun _ hc => Or.inl hc, by simp, List.nodup_nil, by simp⟩
  obtain ⟨ls, hls_len, hinv⟩ := hrun hmtr hinit
  rw [List.append_nil] at hinv
  obtain ⟨ext, hp, hext_len, hnil_mem⟩ := ensure_in_proof hinv.proof (hinv.clauses_ok [] hnil)
  have href : φ.RefutableInSize ((2 * φ.vars.toFinset.card + 1) * T + 1) := by
    refine ⟨ext ++ ls, hp, hnil_mem, ?_⟩
    rw [List.length_append]
    have hmul :
        (2 * φ.vars.toFinset.card + 1) * ms.length ≤ (2 * φ.vars.toFinset.card + 1) * T :=
      Nat.mul_le_mul_left _ hlen
    omega
  exact ⟨href, exists_refutableInSize_iff_not_satisfiable.1 ⟨_, href⟩⟩

private theorem cdcl_decide_list [DecidableEq V] {φ DB : CNF V} :
    ∀ (u : List (Literal V)),
      (∀ l ∈ u, l.1 ∈ φ.vars) → (u.map Prod.fst).Nodup →
      ∃ ms : List (CDCLMove V),
        φ.cdclLTS.MTr ⟨DB, []⟩ ms ⟨DB, u.map fun l => ⟨l.negate, none⟩⟩ ∧
        ms.length = u.length
  | [], _, _ => ⟨[], .refl, rfl⟩
  | a :: u, hvars, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ms, hmtr, hlen⟩ :=
      cdcl_decide_list u (fun l hl => hvars l (List.mem_cons_of_mem _ hl)) hnd.2
    have ha_var : a.negate.1 ∈ φ.vars := by
      have ha := hvars a List.mem_cons_self
      rcases a with ⟨v, b⟩
      exact ha
    have hunset : ∀ e ∈ (u.map fun l => (⟨l.negate, none⟩ : CDCLTrailEntry V)),
        e.lit.1 ≠ a.negate.1 := by
      intro e he hcontra
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
      have heq : l.1 = a.1 := by
        rcases l with ⟨v₁, b₁⟩
        rcases a with ⟨v₂, b₂⟩
        exact hcontra
      exact hnd.1 (heq ▸ List.mem_map_of_mem hl)
    have htr_step :
        φ.cdclLTS.Tr ⟨DB, u.map fun l => ⟨l.negate, none⟩⟩ (.decide a.negate)
          ⟨DB, (a :: u).map fun l => ⟨l.negate, none⟩⟩ := by
      exact CDCLStep.decide ha_var hunset
    refine ⟨ms ++ [.decide a.negate], hmtr.stepR _ htr_step, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, hlen]

private theorem exists_split_first_decision :
    ∀ {u : List (Literal V)} {d : Clause V},
      d ≠ [] → (∀ x ∈ d, x ∈ u) →
      ∃ (pre₀ bjTrail : List (CDCLTrailEntry V)) (dec : Literal V),
        (u.map fun l => (⟨l.negate, none⟩ : CDCLTrailEntry V)) =
          pre₀ ++ ⟨dec, none⟩ :: bjTrail ∧
        dec.negate ∈ d ∧
        ∀ x ∈ d, x ≠ dec.negate → ∃ e ∈ bjTrail, e.lit = x.negate
  | [], d, hd, hdu => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil d hd
    exact absurd (hdu x hx) List.not_mem_nil
  | a :: u, d, hd, hdu => by
    classical
    by_cases ha : a ∈ d
    · refine ⟨[], u.map fun l => ⟨l.negate, none⟩, a.negate, rfl, ?_, ?_⟩
      · simpa only [negate_negate] using ha
      · intro x hx hxa
        rw [negate_negate] at hxa
        have hxu : x ∈ u := (List.mem_cons.1 (hdu x hx)).resolve_left hxa
        exact ⟨⟨x.negate, none⟩, List.mem_map_of_mem hxu, rfl⟩
    · have hdu' : ∀ x ∈ d, x ∈ u := fun x hx =>
        (List.mem_cons.1 (hdu x hx)).resolve_left fun hxa => ha (hxa ▸ hx)
      obtain ⟨pre₀, bjTrail, dec, hsplit, hdec, hbj⟩ := exists_split_first_decision hd hdu'
      refine ⟨⟨a.negate, none⟩ :: pre₀, bjTrail, dec, ?_, hdec, hbj⟩
      simp only [List.map_cons, List.cons_append, hsplit]

private theorem resolvent_taut_or_disjoint [DecidableEq V] {c₁ c₂ : Clause V} {v : V}
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
    (hnt : isTautClause (c₁.resolvent c₂ v) = false) :
    (isTautClause c₂ = false ∧ ∀ l ∈ c₂, l ∈ c₁.resolvent c₂ v) ∨
    (isTautClause c₁ = false ∧ ∀ l ∈ c₁, l ∈ c₁.resolvent c₂ v) ∨
    (isTautClause c₁ = false ∧ isTautClause c₂ = false ∧
      ∀ l ∈ c₁.resolvent c₂ v, l.1 ≠ v) := by
  have hno_both : ∀ x, ¬ ((x, true) ∈ c₁.resolvent c₂ v ∧ (x, false) ∈ c₁.resolvent c₂ v) := by
    intro x ⟨ht, hf⟩
    have htaut : isTautClause (c₁.resolvent c₂ v) = true := by
      simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
      exact ⟨(x, true), ht, hf⟩
    exact Bool.false_ne_true (hnt.symm.trans htaut)
  by_cases ht₁ : isTautClause c₁ = true
  · obtain ⟨⟨x, b⟩, hxb, hxneg⟩ := by
      simpa only [isTautClause, List.any_eq_true, decide_eq_true_eq] using ht₁
    by_cases hxv : x = v
    · subst hxv
      have hvf₁ : (x, false) ∈ c₁ := by cases b <;> simp_all [Std.Sat.Literal.negate]
      have hsub₂ : ∀ l ∈ c₂, l ∈ c₁.resolvent c₂ x := by
        intro l hl
        by_cases hlf : l = (x, false)
        · subst hlf
          exact Clause.mem_resolvent.2 (Or.inl ⟨hvf₁, by simp⟩)
        · exact Clause.mem_resolvent.2 (Or.inr ⟨hl, hlf⟩)
      have hnt₂ : isTautClause c₂ = false := by
        rw [Bool.eq_false_iff]
        intro ht₂
        obtain ⟨⟨y, by_⟩, hy, hyneg⟩ := by
          simpa only [isTautClause, List.any_eq_true, decide_eq_true_eq] using ht₂
        cases by_
        · exact hno_both y ⟨hsub₂ _ hyneg, hsub₂ _ hy⟩
        · exact hno_both y ⟨hsub₂ _ hy, hsub₂ _ hyneg⟩
      exact Or.inl ⟨hnt₂, hsub₂⟩
    · exfalso
      have hxt : (x, true) ∈ c₁ := by cases b <;> simp_all [Std.Sat.Literal.negate]
      have hxf : (x, false) ∈ c₁ := by cases b <;> simp_all [Std.Sat.Literal.negate]
      exact hno_both x
        ⟨Clause.mem_resolvent.2 (Or.inl ⟨hxt, fun h => hxv (Prod.mk.inj h).1⟩),
         Clause.mem_resolvent.2 (Or.inl ⟨hxf, by simp⟩)⟩
  · rw [Bool.not_eq_true] at ht₁
    by_cases ht₂ : isTautClause c₂ = true
    · obtain ⟨⟨x, b⟩, hxb, hxneg⟩ := by
        simpa only [isTautClause, List.any_eq_true, decide_eq_true_eq] using ht₂
      by_cases hxv : x = v
      · subst hxv
        have hvt₂ : (x, true) ∈ c₂ := by cases b <;> simp_all [Std.Sat.Literal.negate]
        have hsub₁ : ∀ l ∈ c₁, l ∈ c₁.resolvent c₂ x := by
          intro l hl
          by_cases hlt : l = (x, true)
          · subst hlt
            exact Clause.mem_resolvent.2 (Or.inr ⟨hvt₂, by simp⟩)
          · exact Clause.mem_resolvent.2 (Or.inl ⟨hl, hlt⟩)
        exact Or.inr (Or.inl ⟨ht₁, hsub₁⟩)
      · exfalso
        have hxt : (x, true) ∈ c₂ := by cases b <;> simp_all [Std.Sat.Literal.negate]
        have hxf : (x, false) ∈ c₂ := by cases b <;> simp_all [Std.Sat.Literal.negate]
        exact hno_both x
          ⟨Clause.mem_resolvent.2 (Or.inr ⟨hxt, by simp⟩),
           Clause.mem_resolvent.2 (Or.inr ⟨hxf, fun h => hxv (Prod.mk.inj h).1⟩)⟩
    · rw [Bool.not_eq_true] at ht₂
      refine Or.inr (Or.inr ⟨ht₁, ht₂, ?_⟩)
      rintro ⟨x, b⟩ hl rfl
      rcases Clause.mem_resolvent.1 hl with ⟨hl₁, hne₁⟩ | ⟨hl₂, hne₂⟩
      · have hb : b = false := by cases b <;> simp_all
        subst hb
        have htaut₁ : isTautClause c₁ = true := by
          simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
          exact ⟨(x, true), hv₁, hl₁⟩
        exact Bool.false_ne_true (ht₁.symm.trans htaut₁)
      · have hb : b = true := by cases b <;> simp_all
        subst hb
        have htaut₂ : isTautClause c₂ = true := by
          simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
          exact ⟨(x, true), hl₂, hv₂⟩
        exact Bool.false_ne_true (ht₂.symm.trans htaut₂)

/-- Simulate one resolution step `c₁' ⋈_v c₂'` in at most `|vars(φ)| + 2` 1-UIP `CDCL` moves
from an empty trail, either deriving `[]` or learning `c₁'.resolvent c₂' v` and restarting. -/
private theorem cdcl_sim_resolvent [DecidableEq V] {φ DB : CNF V} {c₁' c₂' R : Clause V} {v : V}
    (hc₁'DB : c₁' ∈ DB) (hc₂'DB : c₂' ∈ DB) (hv₁' : (v, true) ∈ c₁') (hv₂' : (v, false) ∈ c₂')
    (htR : isTautClause R = false) (hR_vars : ∀ l ∈ R, l.1 ∈ φ.vars) (hv_mem : v ∈ φ.vars)
    (hv_notin : ∀ l ∈ R, l.1 ≠ v)
    (hc₁'sub : ∀ l ∈ c₁', l = (v, true) ∨ l ∈ R)
    (hc₂'sub : ∀ l ∈ c₂', l = (v, false) ∨ l ∈ R) :
    (∃ (ms : List (CDCLMove V)) (S : CDCLState V),
      φ.cdclLTS.MTr ⟨DB, []⟩ ms S ∧ [] ∈ S.clauses ∧
      ms.length ≤ φ.vars.toFinset.card + 2) ∨
    (∃ ms : List (CDCLMove V),
      φ.cdclLTS.MTr ⟨DB, []⟩ ms ⟨c₁'.resolvent c₂' v :: DB, []⟩ ∧
      ms.length ≤ φ.vars.toFinset.card + 2) := by
  let u := R.dedup
  have hu_nd : (u.map Prod.fst).Nodup := nodup_map_fst_dedup_of_not_isTautClause htR
  have hu_len_lt : u.length + 1 ≤ φ.vars.toFinset.card := by
    have hsub_er : (u.map Prod.fst).toFinset ⊆ φ.vars.toFinset.erase v := by
      intro x hx
      obtain ⟨l, hlu, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      have hlR : l ∈ R := List.mem_dedup.1 hlu
      exact Finset.mem_erase.2 ⟨hv_notin l hlR, List.mem_toFinset.2 (hR_vars l hlR)⟩
    have hv_fin : v ∈ φ.vars.toFinset := List.mem_toFinset.2 hv_mem
    have hcard_u : (u.map Prod.fst).toFinset.card = u.length := by
      rw [List.toFinset_card_of_nodup hu_nd, List.length_map]
    have hle : (u.map Prod.fst).toFinset.card + 1 ≤ φ.vars.toFinset.card := by finset_card
    omega
  obtain ⟨ms_dec, hmtr_dec, hlen_dec⟩ :=
    cdcl_decide_list (DB := DB) u (fun l hl => hR_vars l (List.mem_dedup.1 hl)) hu_nd
  set tr₀ := u.map fun l => (⟨l.negate, none⟩ : CDCLTrailEntry V)
  have hv_unset : ∀ e ∈ tr₀, e.lit.1 ≠ v := by
    intro e he
    obtain ⟨⟨x, b⟩, hlu, rfl⟩ := List.mem_map.1 he
    exact hv_notin (x, b) (List.mem_dedup.1 hlu)
  have hunit₁ : ∀ x ∈ c₁', x ≠ (v, true) → ∃ e ∈ tr₀, e.lit = x.negate := fun x hx hxv =>
    ⟨⟨x.negate, none⟩,
      List.mem_map_of_mem (List.mem_dedup.2 ((hc₁'sub x hx).resolve_left hxv)), rfl⟩
  have hprop : φ.CDCLStep ⟨DB, tr₀⟩ (.propagate c₁' (v, true))
      ⟨DB, ⟨(v, true), some c₁'⟩ :: tr₀⟩ :=
    CDCLStep.propagate hc₁'DB hv₁' hv_unset hunit₁
  set tr₁ := ⟨(v, true), some c₁'⟩ :: tr₀
  have hfals₂ : ∀ x ∈ c₂', ∃ e ∈ tr₁, e.lit = x.negate := fun x hx => by
    by_cases hxv : x = (v, false)
    · subst hxv
      exact ⟨⟨(v, true), some c₁'⟩, List.mem_cons_self, rfl⟩
    · exact ⟨⟨x.negate, none⟩,
        List.mem_cons_of_mem _
          (List.mem_map_of_mem (List.mem_dedup.2 ((hc₂'sub x hx).resolve_left hxv))), rfl⟩
  set d := c₁'.resolvent c₂' v
  have hd_sub_R : ∀ l ∈ d, l ∈ R := fun l hl => by
    rcases Clause.mem_resolvent.1 hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
    · exact (hc₁'sub l h1).resolve_left hne
    · exact (hc₂'sub l h2).resolve_left hne
  have hres_d : ConflictResolves tr₁ c₂' d :=
    ConflictResolves.resolve hv₂' hv₁' ConflictResolves.done
  by_cases hd_nil : d = []
  · rw [hd_nil] at hres_d
    have hlearn0 : φ.CDCLStep ⟨DB, tr₁⟩ (.learnEmpty c₂') ⟨[] :: DB, []⟩ :=
      CDCLStep.learnEmpty hc₂'DB hfals₂ hres_d
    refine Or.inl ⟨_, ⟨[] :: DB, []⟩, (hmtr_dec.stepR _ hprop).stepR _ hlearn0,
      List.mem_cons_self, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, hlen_dec]
    omega
  · have hdu : ∀ x ∈ d, x ∈ u := fun x hx => List.mem_dedup.2 (hd_sub_R x hx)
    obtain ⟨pre₀, bjTrail, dec, hsplit, hdec_in, hassert⟩ := exists_split_first_decision hd_nil hdu
    have hsuff : ∃ pre dec', tr₁ = pre ++ ⟨dec', none⟩ :: bjTrail :=
      ⟨⟨(v, true), some c₁'⟩ :: pre₀, dec, by dsimp only [tr₁, tr₀]; rw [hsplit, List.cons_append]⟩
    have hunset_bj : ∀ e ∈ bjTrail, e.lit.1 ≠ dec.negate.1 := by
      have htr₀_nd : (tr₀.map fun e => e.lit.1).Nodup := by
        have heq : (tr₀.map fun e => e.lit.1) = u.map Prod.fst := by
          simp only [tr₀, List.map_map]
          exact List.map_congr_left fun ⟨_, _⟩ _ => rfl
        rwa [heq]
      dsimp only [tr₀] at htr₀_nd
      rw [hsplit, List.map_append, List.map_cons] at htr₀_nd
      have hnotmem := (List.nodup_cons.1 htr₀_nd.of_append_right).1
      intro e he hcontra
      have hsame : dec.negate.1 = dec.1 := by rcases dec with ⟨_, _⟩; rfl
      rw [hsame] at hcontra
      exact hnotmem (hcontra ▸ List.mem_map_of_mem he)
    have hbj_step : φ.CDCLStep ⟨DB, tr₁⟩ (.learnBackjump c₂' d dec.negate bjTrail)
        ⟨d :: DB, ⟨dec.negate, some d⟩ :: bjTrail⟩ :=
      CDCLStep.learnBackjump hc₂'DB hfals₂ hres_d hdec_in hsuff hunset_bj hassert
    refine Or.inr ⟨_, ((hmtr_dec.stepR _ hprop).stepR _ hbj_step).stepR _ CDCLStep.restart, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, hlen_dec]
    omega

private theorem cdcl_sim_proof [DecidableEq V] {φ : CNF V} {ls : List (Clause V)} {w : ℕ}
    (hp : φ.IsProof ls) (hw : ∀ c ∈ ls, isTautClause c = false → c.width ≤ w) :
    (∃ (ms : List (CDCLMove V)) (S : CDCLState V),
      φ.cdclLTS.MTr ⟨φ, []⟩ ms S ∧ [] ∈ S.clauses ∧
      ms.length ≤ (φ.vars.toFinset.card + 2) * (w + 1) * ls.length) ∨
    (∃ (ms : List (CDCLMove V)) (DB : CNF V),
      φ.cdclLTS.MTr ⟨φ, []⟩ ms ⟨DB, []⟩ ∧
      ms.length ≤ (φ.vars.toFinset.card + 2) * (w + 1) * ls.length ∧
      φ ⊆ DB ∧
      ∀ c ∈ ls, isTautClause c = true ∨ ∃ c' ∈ DB, ∀ l ∈ c', l ∈ c) := by
  induction hp with
  | nil => exact Or.inr ⟨[], φ, .refl, Nat.zero_le _, fun _ h => h, by simp⟩
  | @mem ls₀ c _ hc ih =>
    rcases ih (fun c' hc' ht => hw c' (List.mem_cons_of_mem _ hc') ht) with
      ⟨ms, S, hmtr, hnilS, hlen⟩ | ⟨ms, DB, hmtr, hlen, hsub, hcov⟩
    · refine Or.inl ⟨ms, S, hmtr, hnilS, hlen.trans ?_⟩
      simp only [List.length_cons, Nat.mul_succ]
      omega
    · refine Or.inr ⟨ms, DB, hmtr, hlen.trans ?_, hsub, fun x hx =>
        (List.mem_cons.1 hx).elim (fun h => h ▸ Or.inr ⟨c, hsub hc, fun _ hl => hl⟩) (hcov x)⟩
      simp only [List.length_cons, Nat.mul_succ]
      omega
  | @resolvent ls₀ c₁ c₂ v h₀ h₁ h₂ hv₁ hv₂ ih =>
    set R := c₁.resolvent c₂ v
    have hstep_le :
        (φ.vars.toFinset.card + 2) * (w + 1) * ls₀.length +
          (φ.vars.toFinset.card + 2) * (w + 1) =
        (φ.vars.toFinset.card + 2) * (w + 1) * (R :: ls₀).length := by
      simp only [List.length_cons, Nat.mul_succ]
    rcases ih (fun c' hc' ht => hw c' (List.mem_cons_of_mem _ hc') ht) with
      ⟨ms, S, hmtr, hnilS, hlen⟩ | ⟨ms, DB, hmtr, hlen, hsub, hcov⟩
    · exact Or.inl ⟨ms, S, hmtr, hnilS, hlen.trans (by omega)⟩
    · by_cases htR : isTautClause R = true
      · exact Or.inr ⟨ms, DB, hmtr, hlen.trans (by omega), hsub, fun x hx =>
          (List.mem_cons.1 hx).elim (fun h => h ▸ Or.inl htR) (hcov x)⟩
      · rw [Bool.not_eq_true] at htR
        have habsorb : ∀ {c' : Clause V}, c' ∈ DB → (∀ l ∈ c', l ∈ R) →
            ∃ (ms' : List (CDCLMove V)) (DB' : CNF V),
              φ.cdclLTS.MTr ⟨φ, []⟩ ms' ⟨DB', []⟩ ∧
              ms'.length ≤ (φ.vars.toFinset.card + 2) * (w + 1) * (R :: ls₀).length ∧
              φ ⊆ DB' ∧
              ∀ c ∈ R :: ls₀, isTautClause c = true ∨ ∃ c'' ∈ DB', ∀ l ∈ c'', l ∈ c :=
          fun hc'DB hsubR => ⟨ms, DB, hmtr, hlen.trans (by omega), hsub, fun x hx =>
            (List.mem_cons.1 hx).elim (fun h => h ▸ Or.inr ⟨_, hc'DB, hsubR⟩) (hcov x)⟩
        rcases resolvent_taut_or_disjoint hv₁ hv₂ htR with
          ⟨ht₂, hsub₂⟩ | ⟨ht₁, hsub₁⟩ | ⟨ht₁, ht₂, hv_notin⟩
        · obtain ⟨p', hp'DB, hp'sub⟩ := (hcov c₂ h₂).resolve_left (by simp [ht₂])
          exact Or.inr (habsorb hp'DB fun l hl => hsub₂ l (hp'sub l hl))
        · obtain ⟨p', hp'DB, hp'sub⟩ := (hcov c₁ h₁).resolve_left (by simp [ht₁])
          exact Or.inr (habsorb hp'DB fun l hl => hsub₁ l (hp'sub l hl))
        · obtain ⟨c₁', hc₁'DB, hc₁'sub⟩ := (hcov c₁ h₁).resolve_left (by simp [ht₁])
          obtain ⟨c₂', hc₂'DB, hc₂'sub⟩ := (hcov c₂ h₂).resolve_left (by simp [ht₂])
          by_cases hv₁' : (v, true) ∈ c₁'
          · by_cases hv₂' : (v, false) ∈ c₂'
            · have hR_vars : ∀ l ∈ R, l.1 ∈ φ.vars := fun l hl =>
                (Clause.mem_resolvent.1 hl).elim (fun h => h₀.fst_mem_vars h₁ h.1)
                  (fun h => h₀.fst_mem_vars h₂ h.1)
              have hmul : φ.vars.toFinset.card + 2 ≤ (φ.vars.toFinset.card + 2) * (w + 1) :=
                Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
              rcases cdcl_sim_resolvent hc₁'DB hc₂'DB hv₁' hv₂' htR hR_vars
                (h₀.fst_mem_vars h₁ hv₁) hv_notin
                (fun l hl => by_cases (fun h => Or.inl h) fun h =>
                  Or.inr (Clause.mem_resolvent.2 (Or.inl ⟨hc₁'sub l hl, h⟩)))
                (fun l hl => by_cases (fun h => Or.inl h) fun h =>
                  Or.inr (Clause.mem_resolvent.2 (Or.inr ⟨hc₂'sub l hl, h⟩))) with
                ⟨ms', S, hmtr', hnilS, hlen'⟩ | ⟨ms', hmtr', hlen'⟩
              · refine Or.inl ⟨ms ++ ms', S, hmtr.comp _ hmtr', hnilS, ?_⟩
                rw [List.length_append, ← hstep_le]
                omega
              · refine Or.inr ⟨ms ++ ms', c₁'.resolvent c₂' v :: DB, hmtr.comp _ hmtr', ?_,
                  fun _ hz => List.mem_cons_of_mem _ (hsub hz), fun x hx => ?_⟩
                · rw [List.length_append, ← hstep_le]
                  omega
                · rcases List.mem_cons.1 hx with rfl | hx
                  · exact Or.inr ⟨_, List.mem_cons_self,
                      Clause.resolvent_subset_resolvent hc₁'sub hc₂'sub⟩
                  · exact (hcov x hx).imp id fun ⟨c', hc', hsub'⟩ =>
                      ⟨c', List.mem_cons_of_mem _ hc', hsub'⟩
            · exact Or.inr (habsorb hc₂'DB (Clause.subset_resolvent_right hc₂'sub hv₂'))
          · exact Or.inr (habsorb hc₁'DB (Clause.subset_resolvent_left hc₁'sub hv₁'))

private theorem IsProof.cdclRefutableInSteps_of_not_taut_width_le [DecidableEq V] {φ : CNF V}
    {ls : List (Clause V)} {w : ℕ} (hp : φ.IsProof ls) (hnil : [] ∈ ls)
    (hw : ∀ c ∈ ls, isTautClause c = false → c.width ≤ w) :
    φ.CDCLRefutableInSteps ((φ.vars.toFinset.card + 2) * (w + 1) * ls.length) := by
  rcases cdcl_sim_proof hp hw with hdone | ⟨ms, DB, hmtr, hlen, -, hcov⟩
  · exact hdone
  · obtain ⟨c', hc'DB, hc'sub⟩ := (hcov [] hnil).resolve_left (by simp [isTautClause])
    have hc'nil : c' = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil (hc'sub l hl)
    exact ⟨ms, ⟨DB, []⟩, hmtr, hc'nil ▸ hc'DB, hlen⟩

/-- **Pipatsrisawat–Darwiche / Atserias–Fichte–Thurley (2011) Width-Sensitive Simulation:** any
`s`-line, width-`≤ w` Resolution refutation compiles into `(n + 2) (w + 1) s` `CDCL` steps. -/
theorem IsProof.cdclRefutableInSteps_of_width_le [DecidableEq V] {φ : CNF V}
    {ls : List (Clause V)} {w : ℕ} (hp : φ.IsProof ls) (hnil : [] ∈ ls)
    (hw : ∀ c ∈ ls, c.width ≤ w) :
    φ.CDCLRefutableInSteps ((φ.vars.toFinset.card + 2) * (w + 1) * ls.length) :=
  hp.cdclRefutableInSteps_of_not_taut_width_le hnil fun c hc _ => hw c hc

/-- Unconditional `(n + 2) (n + 1) s` polynomial simulation of general Resolution by `CDCL`. -/
theorem RefutableInSize.cdclRefutableInSteps [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSize s) :
    φ.CDCLRefutableInSteps
      ((φ.vars.toFinset.card + 2) * (φ.vars.toFinset.card + 1) * s) := by
  obtain ⟨ls, hp, hnil, hlen⟩ := h
  have hw : ∀ c ∈ ls, isTautClause c = false → c.width ≤ φ.vars.toFinset.card := by
    intro c hc ht
    have hnd := nodup_map_fst_dedup_of_not_isTautClause ht
    have hsub : (c.dedup.map Prod.fst).toFinset ⊆ φ.vars.toFinset := by
      intro v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      exact List.mem_toFinset.2 (hp.fst_mem_vars hc (List.mem_dedup.1 hl))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
    have hw_eq : c.width = c.dedup.length := by
      rw [Clause.width, ← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup c)]
    omega
  obtain ⟨ms, S, hmtr, hnilS, hms_len⟩ := hp.cdclRefutableInSteps_of_not_taut_width_le hnil hw
  exact ⟨ms, S, hmtr, hnilS, hms_len.trans (Nat.mul_le_mul_left _ hlen)⟩

/-! ### 2. Krishnamurthy Global Symmetry-Rule Resolution (`SymRes`) and Quadratic `PHP^{n+1}_n` -/

/-- Global clause-set symmetry `π : Equiv.Perm V` preserving `φ` up to literal-set equality. -/
@[expose] def IsSymmetry [DecidableEq V] (φ : CNF V) (π : Equiv.Perm V) : Prop :=
  ∀ c ∈ φ, ∃ d ∈ φ, (c.relabel π).toFinset = d.toFinset

/-- Krishnamurthy's symmetry-rule resolution (`SymRes`) derivations from `φ`. -/
inductive IsSymProof [DecidableEq V] (φ : CNF V) : List (Clause V) → Prop where
  /-- Empty derivation. -/
  | nil : IsSymProof φ []
  /-- Introduce an input clause `c ∈ φ`. -/
  | mem {ls : List (Clause V)} {c : Clause V} (h : IsSymProof φ ls) (hc : c ∈ φ) :
      IsSymProof φ (c :: ls)
  /-- Resolve two earlier lines `c₁, c₂` on pivot `v`. -/
  | resolve {ls : List (Clause V)} {c₁ c₂ : Clause V} (v : V) (h : IsSymProof φ ls)
      (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
      IsSymProof φ (c₁.resolvent c₂ v :: ls)
  /-- Apply a global formula symmetry `π` to an earlier line `c`. -/
  | sym {ls : List (Clause V)} {c : Clause V} (π : Equiv.Perm V) (h : IsSymProof φ ls)
      (hπ : φ.IsSymmetry π) (hc : c ∈ ls) :
      IsSymProof φ (c.relabel π :: ls)

/-- `φ` has a `SymRes` refutation of at most `s` lines. -/
@[expose] def SymRefutableInSize [DecidableEq V] (φ : CNF V) (s : ℕ) : Prop :=
  ∃ ls, φ.IsSymProof ls ∧ [] ∈ ls ∧ ls.length ≤ s

private theorem eval_comp_of_isSymmetry [DecidableEq V] {φ : CNF V} {π : Equiv.Perm V}
    (hπ : φ.IsSymmetry π) {σ : V → Bool} (hσ : φ.eval σ = true) :
    φ.eval (σ ∘ π) = true := by
  rw [eval_eq_true_iff] at hσ ⊢
  intro c hc
  obtain ⟨d, hd, hfin⟩ := hπ c hc
  rw [← Clause.eval_relabel, Clause.eval_eq_true_iff]
  obtain ⟨l, hld, hlσ⟩ := (Clause.eval_eq_true_iff σ d).1 (hσ d hd)
  exact ⟨l, List.mem_toFinset.1 (hfin ▸ List.mem_toFinset.2 hld), hlσ⟩

private theorem IsSymProof.eval_eq_true [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsSymProof ls) :
    ∀ {c : Clause V}, c ∈ ls → ∀ {σ : V → Bool}, φ.eval σ = true → c.eval σ = true := by
  induction h with
  | nil => simp
  | mem _ hc ih =>
    intro c' hc' σ hσ
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact (eval_eq_true_iff σ φ).1 hσ _ hc
    · exact ih hc' hσ
  | resolve v _ h₁ h₂ _ _ ih =>
    intro c' hc' σ hσ
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact Clause.eval_resolvent v (ih h₁ hσ) (ih h₂ hσ)
    · exact ih hc' hσ
  | sym π _ hπ hc ih =>
    intro c' hc' σ hσ
    rcases List.mem_cons.1 hc' with rfl | hc'
    · rw [Clause.eval_relabel]
      exact ih hc (eval_comp_of_isSymmetry hπ hσ)
    · exact ih hc' hσ

private theorem IsProof.toSymProof [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) : φ.IsSymProof ls := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih => exact ih.mem hc
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih => exact ih.resolve v h₁ h₂ hv₁ hv₂

/-- Soundness of `SymRes`, inclusion `Resolution ≤ SymRes`, and collapse on rigid formulas. -/
theorem symRefutableInSize_sound_and_rigid [DecidableEq V] {φ : CNF V} {s : ℕ} :
    (φ.SymRefutableInSize s → ¬ φ.Satisfiable) ∧
      (φ.RefutableInSize s → φ.SymRefutableInSize s) ∧
      ((∀ π : Equiv.Perm V, φ.IsSymmetry π → π = 1) →
        (φ.SymRefutableInSize s ↔ φ.RefutableInSize s)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ls, hp, hnil, -⟩ ⟨σ, hσ⟩
    have := hp.eval_eq_true hnil hσ
    simp at this
  · rintro ⟨ls, hp, hnil, hlen⟩
    exact ⟨ls, hp.toSymProof, hnil, hlen⟩
  · intro hrigid
    refine ⟨?_, fun ⟨ls, hp, hnil, hlen⟩ => ⟨ls, hp.toSymProof, hnil, hlen⟩⟩
    have hstrip : ∀ {ls : List (Clause V)}, φ.IsSymProof ls →
        ∃ ls' : List (Clause V),
          φ.IsProof ls' ∧ ls'.length ≤ ls.length ∧ ∀ c ∈ ls, c ∈ ls' := by
      intro ls hp
      induction hp with
      | nil => exact ⟨[], .nil, le_rfl, by simp⟩
      | mem _ hc ih =>
        obtain ⟨ls', hp', hlen', hsub⟩ := ih
        exact ⟨_ :: ls', hp'.mem hc, Nat.succ_le_succ hlen',
          fun x hx => (List.mem_cons.1 hx).elim (· ▸ List.mem_cons_self)
            fun hx' => List.mem_cons_of_mem _ (hsub x hx')⟩
      | resolve v _ h₁ h₂ hv₁ hv₂ ih =>
        obtain ⟨ls', hp', hlen', hsub⟩ := ih
        exact ⟨_ :: ls', hp'.resolvent v (hsub _ h₁) (hsub _ h₂) hv₁ hv₂,
          Nat.succ_le_succ hlen',
          fun x hx => (List.mem_cons.1 hx).elim (· ▸ List.mem_cons_self)
            fun hx' => List.mem_cons_of_mem _ (hsub x hx')⟩
      | @sym _ c π _ hπ hc ih =>
        obtain ⟨ls', hp', hlen', hsub⟩ := ih
        have hπ1 := hrigid π hπ
        subst hπ1
        have hrel : c.relabel (⇑(1 : Equiv.Perm V)) = c := Clause.relabel_id c
        refine ⟨ls', hp', hlen'.trans (Nat.le_succ _), fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [hrel]
          exact hsub c hc
        · exact hsub x hx
    rintro ⟨ls, hp, hnil, hlen⟩
    obtain ⟨ls', hp', hlen', hsub⟩ := hstrip hp
    exact ⟨ls', hp', hsub [] hnil, hlen'.trans hlen⟩

private theorem isSymmetry_pigeonhole_prodCongr {m n : ℕ}
    (σP : Equiv.Perm (Fin m)) (σH : Equiv.Perm (Fin n)) :
    (pigeonhole m n).IsSymmetry (Equiv.prodCongr σP σH) := by
  intro c hc
  rcases mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
  · refine ⟨pigeonClause n (σP i), mem_pigeonhole.2 (Or.inl ⟨σP i, rfl⟩), ?_⟩
    ext ⟨⟨p, h⟩, b⟩
    simp only [List.mem_toFinset, Clause.mem_relabel_iff, pigeonClause, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, Equiv.prodCongr_apply]
    constructor
    · rintro ⟨⟨p₀, h₀⟩, ⟨j₀, hij₀, rfl⟩, hmap⟩
      rcases Prod.mk.inj hij₀ with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hmap with ⟨rfl, rfl⟩
      exact ⟨σH j₀, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨j₀, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨(i, σH.symm j₀), ⟨σH.symm j₀, rfl, rfl⟩,
        Prod.ext rfl (Equiv.apply_symm_apply σH j₀)⟩
  · have hne : σP i ≠ σP i' := fun h => hii'.ne (σP.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨holeClause (σP i) (σP i') (σH j),
        mem_pigeonhole.2 (Or.inr ⟨σP i, σP i', σH j, hlt, rfl⟩), ?_⟩
      ext l
      simp only [holeClause, Clause.relabel, List.map_cons, List.map_nil, Prod.map_apply, id_eq,
        Equiv.prodCongr_apply, List.toFinset_cons, List.toFinset_nil]
    · refine ⟨holeClause (σP i') (σP i) (σH j),
        mem_pigeonhole.2 (Or.inr ⟨σP i', σP i, σH j, hgt, rfl⟩), ?_⟩
      ext l
      simp only [holeClause, Clause.relabel, List.map_cons, List.map_nil, Prod.map_apply, id_eq,
        Equiv.prodCongr_apply, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert]
      tauto

private def IsPHPTailClause (n k : ℕ) (c : Clause (Fin (n + 1) × Fin n)) : Prop :=
  ∀ l ∈ c, ∃ (i : Fin (n + 1)) (j : Fin n), i.val ≤ k ∧ k ≤ j.val ∧ l = ((i, j), true)

private def IsPHPHoleElim (n k : ℕ) (p₀ : Fin (n + 1)) (h : Fin n)
    (c : Clause (Fin (n + 1) × Fin n)) : Prop :=
  ∀ l ∈ c, l = ((p₀, h), false) ∨
    ∃ (i : Fin (n + 1)) (j : Fin n), i.val ≤ k ∧ k + 1 ≤ j.val ∧ l = ((i, j), true)

private theorem php_sym_elim_hole (n : ℕ) {k : ℕ} (hk : k < n)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (hp : (pigeonhole (n + 1) n).IsSymProof ls)
    {gk : Clause (Fin (n + 1) × Fin n)} (hgk_mem : gk ∈ ls) (hgk : IsPHPTailClause n k gk) :
    ∃ extA : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extA ++ ls) ∧ extA.length ≤ 2 * (k + 1) ∧
      ∃ hh₀ ∈ extA ++ ls, IsPHPHoleElim n k ⟨k + 1, by omega⟩ ⟨k, hk⟩ hh₀ := by
  let p₀ : Fin (n + 1) := ⟨k + 1, by omega⟩
  let h₀ : Fin n := ⟨k, hk⟩
  suffices ∀ r ≤ k + 1, ∃ extA : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extA ++ ls) ∧ extA.length ≤ 2 * r ∧
      ∃ d ∈ extA ++ ls, ∀ l ∈ d,
        l = ((p₀, h₀), false) ∨
        (∃ i : Fin (n + 1), r ≤ i.val ∧ i.val ≤ k ∧ l = ((i, h₀), true)) ∨
        (∃ (i : Fin (n + 1)) (j : Fin n), i.val ≤ k ∧ k + 1 ≤ j.val ∧ l = ((i, j), true)) by
    obtain ⟨extA, hpA, hlenA, hh₀, hh₀_mem, hh₀_prop⟩ := this (k + 1) le_rfl
    refine ⟨extA, hpA, hlenA, hh₀, hh₀_mem, fun l hl => ?_⟩
    rcases hh₀_prop l hl with hneg | ⟨i, hri, hik, -⟩ | htail
    · exact Or.inl hneg
    · omega
    · exact Or.inr htail
  intro r hr
  induction r with
  | zero =>
    refine ⟨[], hp, Nat.zero_le _, gk, hgk_mem, fun l hl => ?_⟩
    obtain ⟨i, j, hik, hkj, rfl⟩ := hgk l hl
    by_cases hj : j.val = k
    · exact Or.inr (Or.inl ⟨i, Nat.zero_le _, hik, by rw [show j = h₀ from Fin.ext hj]⟩)
    · exact Or.inr (Or.inr ⟨i, j, hik, by omega, rfl⟩)
  | succ r ih =>
    obtain ⟨extA, hpA, hlenA, d, hd_mem, hd⟩ := ih (by omega)
    let i₀ : Fin (n + 1) := ⟨r, by omega⟩
    by_cases hmem : ((i₀, h₀), true) ∈ d
    · have hi₀_lt : i₀ < p₀ := by simp only [Fin.lt_def, i₀, p₀]; omega
      let ax := holeClause i₀ p₀ h₀
      have hax : ax ∈ pigeonhole (n + 1) n := mem_pigeonhole.2 (Or.inr ⟨i₀, p₀, h₀, hi₀_lt, rfl⟩)
      let d' := d.resolvent ax (i₀, h₀)
      refine ⟨d' :: ax :: extA,
        (hpA.mem hax).resolve (i₀, h₀) (List.mem_cons_of_mem _ hd_mem) List.mem_cons_self
          hmem List.mem_cons_self,
        by simp only [List.length_cons]; omega, d', List.mem_cons_self, fun l hl => ?_⟩
      rcases Clause.mem_resolvent.1 hl with ⟨hld, hne⟩ | ⟨hlax, hne⟩
      · rcases hd l hld with rfl | ⟨i, hri, hik, rfl⟩ | htail
        · exact Or.inl rfl
        · have hir : i.val ≠ r := fun heq => hne (by rw [show i = i₀ from Fin.ext heq])
          exact Or.inr (Or.inl ⟨i, by omega, hik, rfl⟩)
        · exact Or.inr (Or.inr htail)
      · simp only [ax, holeClause, List.mem_cons, List.not_mem_nil, or_false] at hlax
        rcases hlax with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl rfl
    · refine ⟨extA, hpA, by omega, d, hd_mem, fun l hl => ?_⟩
      rcases hd l hl with rfl | ⟨i, hri, hik, rfl⟩ | htail
      · exact Or.inl rfl
      · have hir : i.val ≠ r := fun heq => hmem (by rwa [← show i = i₀ from Fin.ext heq])
        exact Or.inr (Or.inl ⟨i, by omega, hik, rfl⟩)
      · exact Or.inr (Or.inr htail)

private theorem php_sym_mirror_holes (n : ℕ) {k : ℕ} (hk : k < n)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (hp : (pigeonhole (n + 1) n).IsSymProof ls)
    {hh₀ : Clause (Fin (n + 1) × Fin n)} (hh₀_mem : hh₀ ∈ ls)
    (hh₀_elim : IsPHPHoleElim n k ⟨k + 1, by omega⟩ ⟨k, hk⟩ hh₀) :
    ∃ extB : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extB ++ ls) ∧ extB.length ≤ k ∧
      ∀ j : Fin n, j.val ≤ k →
        ∃ hj ∈ extB ++ ls, IsPHPHoleElim n k ⟨k + 1, by omega⟩ j hj := by
  let p₀ : Fin (n + 1) := ⟨k + 1, by omega⟩
  let h₀ : Fin n := ⟨k, hk⟩
  suffices ∀ r ≤ k, ∃ extB : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extB ++ ls) ∧ extB.length ≤ r ∧
      ∀ j : Fin n, j.val < r → ∃ hj ∈ extB ++ ls, IsPHPHoleElim n k p₀ j hj by
    obtain ⟨extB, hpB, hlenB, hcovB⟩ := this k le_rfl
    refine ⟨extB, hpB, hlenB, fun j hj => ?_⟩
    by_cases hlt : j.val < k
    · exact hcovB j hlt
    · exact ⟨hh₀, List.mem_append_right _ hh₀_mem,
        (show j = h₀ from Fin.ext (by dsimp only [h₀]; omega)) ▸ hh₀_elim⟩
  intro r hr
  induction r with
  | zero => exact ⟨[], hp, le_rfl, fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨extB, hpB, hlenB, hcovB⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, by omega⟩
    let π := Equiv.prodCongr (Equiv.refl (Fin (n + 1))) (Equiv.swap j₀ h₀)
    refine ⟨hh₀.relabel π :: extB,
      hpB.sym π (isSymmetry_pigeonhole_prodCongr _ _) (List.mem_append_right _ hh₀_mem),
      by simp only [List.length_cons]; omega, fun j hj => ?_⟩
    by_cases hjr : j.val < r
    · obtain ⟨c, hc_mem, hc⟩ := hcovB j hjr
      exact ⟨c, List.mem_cons_of_mem _ hc_mem, hc⟩
    · have hjeq : j = j₀ := Fin.ext (by dsimp only [j₀]; omega)
      subst hjeq
      refine ⟨hh₀.relabel π, List.mem_cons_self, fun ⟨⟨p, q⟩, b⟩ hl => ?_⟩
      obtain ⟨⟨p', q'⟩, hl₀, heq⟩ := Clause.mem_relabel_iff.1 hl
      simp only [π, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rcases hh₀_elim _ hl₀ with hneg | ⟨i, j', hik, hkj', heq'⟩
      · rcases Prod.mk.inj hneg with ⟨hpq, rfl⟩
        rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
        exact Or.inl (by
          rw [show (⟨k, hk⟩ : Fin n) = h₀ from rfl, Equiv.swap_apply_right])
      · rcases Prod.mk.inj heq' with ⟨hpq, rfl⟩
        rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
        have hqj₀ : q' ≠ j₀ := fun h => by
          have := congrArg Fin.val h; dsimp only [j₀] at this; omega
        have hqh₀ : q' ≠ h₀ := fun h => by
          have := congrArg Fin.val h; dsimp only [h₀] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hqj₀ hqh₀]
        exact Or.inr ⟨p', q', hik, hkj', rfl⟩

private theorem php_sym_resolve_pigeon (n : ℕ) {k : ℕ} (hk : k < n)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (hp : (pigeonhole (n + 1) n).IsSymProof ls)
    (hcov : ∀ j : Fin n, j.val ≤ k →
      ∃ hj ∈ ls, IsPHPHoleElim n k ⟨k + 1, by omega⟩ j hj) :
    ∃ extC : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extC ++ ls) ∧ extC.length ≤ k + 2 ∧
      ∃ gk' ∈ extC ++ ls, IsPHPTailClause n (k + 1) gk' := by
  let p₀ : Fin (n + 1) := ⟨k + 1, by omega⟩
  let pc := pigeonClause n p₀
  have hpBase : (pigeonhole (n + 1) n).IsSymProof (pc :: ls) :=
    hp.mem (mem_pigeonhole.2 (Or.inl ⟨p₀, rfl⟩))
  suffices ∀ r ≤ k + 1, ∃ extC : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extC ++ (pc :: ls)) ∧ extC.length ≤ r ∧
      ∃ d ∈ extC ++ (pc :: ls), ∀ l ∈ d,
        (∃ j : Fin n, r ≤ j.val ∧ j.val ≤ k ∧ l = ((p₀, j), true)) ∨
        (∃ (i : Fin (n + 1)) (j : Fin n), i.val ≤ k + 1 ∧ k + 1 ≤ j.val ∧ l = ((i, j), true)) by
    obtain ⟨extC, hpC, hlenC, gk', hgk'_mem, hgk'⟩ := this (k + 1) le_rfl
    refine ⟨extC ++ [pc], by simpa only [List.append_assoc, List.singleton_append] using hpC,
      by simp only [List.length_append, List.length_singleton]; omega,
      gk', by simpa only [List.append_assoc, List.singleton_append] using hgk'_mem, fun l hl => ?_⟩
    rcases hgk' l hl with ⟨j, hrj, hjk, -⟩ | htail
    · omega
    · exact htail
  intro r hr
  induction r with
  | zero =>
    refine ⟨[], hpBase, le_rfl, pc, List.mem_cons_self, fun l hl => ?_⟩
    simp only [pc, pigeonClause, List.mem_map, List.mem_finRange, true_and] at hl
    obtain ⟨j, rfl⟩ := hl
    by_cases hjk : j.val ≤ k
    · exact Or.inl ⟨j, Nat.zero_le _, hjk, rfl⟩
    · exact Or.inr ⟨p₀, j, le_rfl, by omega, rfl⟩
  | succ r ih =>
    obtain ⟨extC, hpC, hlenC, d, hd_mem, hd⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, by omega⟩
    by_cases hmem : ((p₀, j₀), true) ∈ d
    · obtain ⟨hj, hhj_mem, hhj⟩ := hcov j₀ (by dsimp only [j₀]; omega)
      have hhj_in : hj ∈ extC ++ (pc :: ls) :=
        List.mem_append_right _ (List.mem_cons_of_mem _ hhj_mem)
      by_cases hneg : ((p₀, j₀), false) ∈ hj
      · let d' := d.resolvent hj (p₀, j₀)
        refine ⟨d' :: extC, hpC.resolve (p₀, j₀) hd_mem hhj_in hmem hneg,
          by simp only [List.length_cons]; omega, d', List.mem_cons_self, fun l hl => ?_⟩
        rcases Clause.mem_resolvent.1 hl with ⟨hld, hne⟩ | ⟨hlhj, hne⟩
        · rcases hd l hld with ⟨j, hrj, hjk, rfl⟩ | htail
          · have hjr : j.val ≠ r := fun heq => hne (by rw [show j = j₀ from Fin.ext heq])
            exact Or.inl ⟨j, by omega, hjk, rfl⟩
          · exact Or.inr htail
        · rcases hhj l hlhj with hfalse | ⟨i, j, hik, hkj, rfl⟩
          · exact absurd hfalse hne
          · exact Or.inr ⟨i, j, by omega, hkj, rfl⟩
      · refine ⟨extC, hpC, by omega, hj, hhj_in, fun l hl => ?_⟩
        rcases hhj l hl with hfalse | ⟨i, j, hik, hkj, rfl⟩
        · exact absurd (hfalse ▸ hl) hneg
        · exact Or.inr ⟨i, j, by omega, hkj, rfl⟩
    · refine ⟨extC, hpC, by omega, d, hd_mem, fun l hl => ?_⟩
      rcases hd l hl with ⟨j, hrj, hjk, rfl⟩ | htail
      · have hjr : j.val ≠ r := fun heq => hmem (by rwa [← show j = j₀ from Fin.ext heq])
        exact Or.inl ⟨j, by omega, hjk, rfl⟩
      · exact Or.inr htail

private theorem php_sym_step (n : ℕ) {k : ℕ} (hk : k < n)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (hp : (pigeonhole (n + 1) n).IsSymProof ls)
    {gk : Clause (Fin (n + 1) × Fin n)} (hgk_mem : gk ∈ ls) (hgk : IsPHPTailClause n k gk) :
    ∃ ext : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (ext ++ ls) ∧
      ext.length ≤ 4 * (k + 1) ∧
      ∃ gk' ∈ ext ++ ls, IsPHPTailClause n (k + 1) gk' := by
  obtain ⟨extA, hpA, hlenA, hh₀, hh₀_mem, hh₀_elim⟩ := php_sym_elim_hole n hk hp hgk_mem hgk
  obtain ⟨extB, hpB, hlenB, hcov⟩ := php_sym_mirror_holes n hk hpA hh₀_mem hh₀_elim
  obtain ⟨extC, hpC, hlenC, gk', hgk'_mem, hgk'⟩ := php_sym_resolve_pigeon n hk hpB hcov
  refine ⟨extC ++ (extB ++ extA), by simpa only [List.append_assoc] using hpC, ?_,
    gk', by simpa only [List.append_assoc] using hgk'_mem, hgk'⟩
  simp only [List.length_append]
  omega

/-- **Krishnamurthy (1985) Exact `(2 n² + 2 n + 1)`-Line `SymRes` Refutation of `PHP^{n+1}_n`.** -/
theorem symRefutableInSize_pigeonhole_succ (n : ℕ) :
    (CNF.pigeonhole (n + 1) n).SymRefutableInSize (2 * n ^ 2 + 2 * n + 1) := by
  have hloop : ∀ k ≤ n, ∃ ls : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof ls ∧ ls.length ≤ 2 * k ^ 2 + 2 * k + 1 ∧
      ∃ gk ∈ ls, IsPHPTailClause n k gk := by
    intro k hk
    induction k with
    | zero =>
      let c₀ := pigeonClause n (0 : Fin (n + 1))
      refine ⟨[c₀], IsSymProof.nil.mem (mem_pigeonhole.2 (Or.inl ⟨0, rfl⟩)), by simp,
        c₀, List.mem_cons_self, fun l hl => ?_⟩
      simp only [c₀, pigeonClause, List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨j, rfl⟩ := hl
      exact ⟨0, j, le_rfl, Nat.zero_le _, rfl⟩
    | succ k ih =>
      obtain ⟨ls, hp, hlen, gk, hgk_mem, hgk⟩ := ih (by omega)
      obtain ⟨ext, hp', hlen_ext, gk', hgk'_mem, hgk'⟩ := php_sym_step n hk hp hgk_mem hgk
      refine ⟨ext ++ ls, hp', ?_, gk', hgk'_mem, hgk'⟩
      rw [List.length_append]
      nlinarith
  obtain ⟨ls, hp, hlen, gn, hgn_mem, hgn⟩ := hloop n le_rfl
  have hnil : gn = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    obtain ⟨_, j, -, hnj, -⟩ := hgn l hl
    exact absurd j.isLt (not_lt.2 hnj)
  exact ⟨ls, hp, hnil ▸ hgn_mem, hlen⟩

/-! ### 3. Exact Two-Sided Resolution Width Laws and Tight `2 k`-Pebble `Count₂` Strategy -/

private theorem not_refutableInWidth_zero_of_nil_notMem [DecidableEq V] {φ : CNF V}
    (hφ : [] ∉ φ) : ¬ φ.RefutableInWidth 0 := by
  rintro ⟨ls, hp, hnil, hw⟩
  have hall : ∀ c ∈ ls, c = [] := fun c hc =>
    Clause.eq_nil_of_width_eq_zero (Nat.eq_zero_of_le_zero (hw c hc))
  induction hp with
  | nil => exact List.not_mem_nil hnil
  | @mem _ c _ hc _ =>
    have hc0 := hall c List.mem_cons_self
    exact hφ (hc0 ▸ hc)
  | @resolvent _ c₁ _ v _ h₁ _ hv₁ _ _ =>
    have hc₁0 := hall c₁ (List.mem_cons_of_mem _ h₁)
    rw [hc₁0] at hv₁
    exact List.not_mem_nil hv₁

private theorem not_refutableInWidth_of_eval_narrow [DecidableEq V] {φ : CNF V} {w : ℕ}
    {σ : V → Bool} (hσ : ∀ c ∈ φ, c.width ≤ w → c.eval σ = true) :
    ¬ φ.RefutableInWidth w := by
  have heval : ∀ {ls : List (Clause V)}, φ.IsProof ls →
      (∀ c ∈ ls, c.width ≤ w) → ∀ c ∈ ls, c.eval σ = true := by
    intro ls hp
    induction hp with
    | nil => simp
    | mem _ hc ih =>
      intro hw c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hσ _ hc (hw _ List.mem_cons_self)
      · exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) c' hc'
    | resolvent v _ h₁ h₂ _ _ ih =>
      intro hw c' hc'
      have ih' := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact Clause.eval_resolvent v (ih' _ h₁) (ih' _ h₂)
      · exact ih' c' hc'
  rintro ⟨ls, hp, hnil, hw⟩
  have := heval hp hw [] hnil
  simp at this

private theorem width_le_of_subset_finset [DecidableEq V] {c : Clause V} {S : Finset (Literal V)}
    (h : ∀ l ∈ c, l ∈ S) : c.width ≤ S.card :=
  Finset.card_le_card fun l hl => h l (List.mem_toFinset.1 hl)

/-! #### 3.1 Wide Pigeonhole `PHP^m_n` -/

private def widePigeonholeStrategy (m n : ℕ) :
    DuplicatorStrategy (pigeonhole m (n + 1)) (n + 1) where
  Mem σ d :=
    d.card ≤ n + 1 ∧ ∃ f : Fin m → Fin (n + 1), Set.InjOn f (d.image Prod.fst) ∧
      ∀ x ∈ d, σ x = decide (f x.1 = x.2)
  nonempty := ⟨fun _ => false, ∅, Nat.zero_le _, fun _ => 0, by simp, by simp⟩
  card_le h := h.1
  restrict := by
    rintro σ d e ⟨hcard, f, hf, hσ⟩ hed
    exact ⟨(Finset.card_le_card hed).trans hcard, f,
      hf.mono (Finset.coe_subset.2 (Finset.image_subset_image hed)), fun x hx => hσ x (hed hx)⟩
  extend := by
    rintro σ d ⟨-, f, hf, hσ⟩ hd v
    have hcard' : (insert v d).card ≤ n + 1 := (Finset.card_insert_le v d).trans hd
    by_cases hv : v.1 ∈ d.image Prod.fst
    · refine ⟨fun x => decide (f x.1 = x.2), fun x hx => (hσ x hx).symm, hcard', f, ?_,
        fun _ _ => rfl⟩
      rwa [Finset.image_insert, Finset.insert_eq_of_mem hv]
    · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j ∉ (d.image Prod.fst).image f := by
        by_contra hno
        have hall : ∀ j : Fin (n + 1), j ∈ (d.image Prod.fst).image f := fun j =>
          of_not_not fun hj => hno ⟨j, hj⟩
        have hle := (Finset.card_le_card fun j (_ : j ∈ Finset.univ) => hall j).trans
          (Finset.card_image_le.trans Finset.card_image_le)
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega
      refine ⟨fun x => decide (Function.update f v.1 j x.1 = x.2), fun x hx => ?_, hcard',
        Function.update f v.1 j, ?_, fun _ _ => rfl⟩
      · have hne : x.1 ≠ v.1 := fun he => hv (he ▸ Finset.mem_image_of_mem _ hx)
        dsimp only
        rw [hσ x hx, Function.update_of_ne hne]
      · rw [Finset.image_insert, Finset.coe_insert, Set.injOn_insert (by simpa using hv)]
        have heq : Set.EqOn f (Function.update f v.1 j) ↑(d.image Prod.fst) :=
          fun x hx => (Function.update_of_ne (fun he : x = v.1 =>
            hv (he ▸ Finset.mem_coe.1 hx)) _ _).symm
        refine ⟨hf.congr heq, ?_⟩
        rw [← heq.image_eq, Function.update_self, ← Finset.coe_image, Finset.mem_coe]
        exact hj
  not_falsifies := by
    rintro σ d ⟨-, f, hf, hσ⟩ c hc hfal
    have hfal' := hfal.congr fun x hx => (hσ x hx).symm
    rcases mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
    · have hmem : ((i, f i), true) ∈ pigeonClause (n + 1) i := by
        simp only [pigeonClause, List.mem_map, List.mem_finRange, true_and]
        exact ⟨f i, rfl⟩
      have hf_false := (hfal' _ hmem).2
      simp at hf_false
    · have h₁ := hfal' ((i, j), false) List.mem_cons_self
      have h₂ := hfal' ((i', j), false) (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [ne_eq, decide_eq_false_iff_not, Classical.not_not] at h₁ h₂
      exact hii'.ne (hf (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h₁.1))
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h₂.1)) (h₁.2.trans h₂.2.symm))

private theorem exists_hole_mem_pigeonhole {m n : ℕ} {i p₁ : Fin m} (hne : i ≠ p₁) (j : Fin n) :
    ∃ ax ∈ pigeonhole m n, ax.width ≤ 2 ∧ ((i, j), false) ∈ ax ∧
      ∀ l ∈ ax, l ≠ ((i, j), false) → l = ((p₁, j), false) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨holeClause i p₁ j, mem_pigeonhole.2 (Or.inr ⟨i, p₁, j, hlt, rfl⟩),
      (List.toFinset_card_le _).trans (by simp), List.mem_cons_self, fun l hl hne' => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · exact absurd rfl hne'
    · exact List.mem_singleton.1 hl
  · refine ⟨holeClause p₁ i j, mem_pigeonhole.2 (Or.inr ⟨p₁, i, j, hgt, rfl⟩),
      (List.toFinset_card_le _).trans (by simp),
      List.mem_cons_of_mem _ List.mem_cons_self, fun l hl hne' => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · rfl
    · exact absurd (List.mem_singleton.1 hl) hne'

private theorem php_elim_matched_holes {m n : ℕ} {M : List (Fin m × Fin n)}
    (hnd₂ : (M.map Prod.snd).Nodup) {i : Fin m} (hi : i ∉ M.map Prod.fst) :
    ∃ ls : List (Clause (Fin m × Fin n)),
      (pigeonhole m n).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ max 2 n) ∧
      ∃ d ∈ ls, ∀ l ∈ d,
        (∃ j : Fin n, j ∉ M.map Prod.snd ∧ l = ((i, j), true)) ∨
        l ∈ M.map (fun p => (p, false)) := by
  suffices ∀ (sub : List (Fin m × Fin n)),
      (∀ p ∈ sub, p ∈ M) → (sub.map Prod.snd).Nodup →
      ∃ ls : List (Clause (Fin m × Fin n)),
        (pigeonhole m n).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ max 2 n) ∧
        ∃ d ∈ ls, ∀ l ∈ d,
          (∃ j : Fin n, j ∉ sub.map Prod.snd ∧ l = ((i, j), true)) ∨
          l ∈ sub.map (fun p => (p, false)) from
    this M (fun _ h => h) hnd₂
  intro sub hsubM hnd_sub
  induction sub with
  | nil =>
    refine ⟨[pigeonClause n i], IsProof.nil.mem (mem_pigeonhole.2 (Or.inl ⟨i, rfl⟩)), ?_,
      pigeonClause n i, List.mem_cons_self, fun l hl => ?_⟩
    · intro c hc
      rw [List.mem_singleton.1 hc]
      exact (List.toFinset_card_le _).trans (by simp)
    · simp only [pigeonClause, List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨j, rfl⟩ := hl
      exact Or.inl ⟨j, List.not_mem_nil, rfl⟩
  | cons p pre ih =>
    have hp_in_M : p ∈ M := hsubM p List.mem_cons_self
    have hip : i ≠ p.1 := fun heq => hi (heq ▸ List.mem_map_of_mem hp_in_M)
    have hnd_pre : (pre.map Prod.snd).Nodup :=
      (List.nodup_cons.1 (by simpa only [List.map_cons] using hnd_sub)).2
    obtain ⟨ls₀, hp₀, hw₀, d₀, hd₀_mem, hd₀⟩ :=
      ih (fun q hq => hsubM q (List.mem_cons_of_mem _ hq)) hnd_pre
    by_cases hmem : ((i, p.2), true) ∈ d₀
    · obtain ⟨ax, hax_in, hax_w, hax_neg, hax_other⟩ := exists_hole_mem_pigeonhole hip p.2
      have hp₁ := hp₀.mem hax_in
      let d₁ := d₀.resolvent ax (i, p.2)
      have hd₁_prop : ∀ l ∈ d₁,
          (∃ j : Fin n, j ∉ (p :: pre).map Prod.snd ∧ l = ((i, j), true)) ∨
          l ∈ (p :: pre).map (fun q => (q, false)) := by
        intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨hld, hne⟩ | ⟨hlax, hne⟩
        · rcases hd₀ l hld with ⟨j, hjpre, rfl⟩ | hneg
          · have hjp : j ≠ p.2 := fun heq => hne (by rw [heq])
            refine Or.inl ⟨j, ?_, rfl⟩
            simp only [List.map_cons, List.mem_cons, not_or]
            exact ⟨hjp, hjpre⟩
          · exact Or.inr (List.mem_cons_of_mem _ hneg)
        · rw [hax_other l hlax hne]
          exact Or.inr List.mem_cons_self
      have hd₁_w : d₁.width ≤ max 2 n := by
        let S₁ : Finset (Literal (Fin m × Fin n)) :=
          (Finset.univ.filter (fun j : Fin n => j ∉ (p :: pre).map Prod.snd)).image
            (fun j => ((i, j), true))
        let S₂ : Finset (Literal (Fin m × Fin n)) :=
          ((p :: pre).map (fun q => (q, false))).toFinset
        refine ((width_le_of_subset_finset (S := S₁ ∪ S₂) fun l hl => ?_).trans ?_).trans
          (le_max_right 2 n)
        · rcases hd₁_prop l hl with ⟨j, hj, rfl⟩ | hneg
          · exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))
          · exact Finset.mem_union_right _ (List.mem_toFinset.2 hneg)
        · have hc₁ : S₁.card ≤
              (Finset.univ.filter (fun j : Fin n => j ∉ (p :: pre).map Prod.snd)).card :=
            Finset.card_image_le
          have hc₂ : S₂.card ≤ (p :: pre).length :=
            (List.toFinset_card_le _).trans_eq (List.length_map _)
          have hsub_len : ((p :: pre).map Prod.snd).toFinset.card = (p :: pre).length := by
            rw [List.toFinset_card_of_nodup hnd_sub, List.length_map]
          have hcompl :
              (Finset.univ \ ((p :: pre).map Prod.snd).toFinset).card +
                ((p :: pre).map Prod.snd).toFinset.card = n := by
            have hle_u : ((p :: pre).map Prod.snd).toFinset ⊆ Finset.univ := Finset.subset_univ _
            finset_card
          have heq : Finset.univ.filter (fun j : Fin n => j ∉ (p :: pre).map Prod.snd) =
              Finset.univ \ ((p :: pre).map Prod.snd).toFinset := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
              List.mem_toFinset]
          rw [← heq] at hcompl
          have hunion := Finset.card_union_le S₁ S₂
          omega
      refine ⟨d₁ :: ax :: ls₀,
        hp₁.resolvent (i, p.2) (List.mem_cons_of_mem _ hd₀_mem) List.mem_cons_self hmem hax_neg,
        ?_, d₁, List.mem_cons_self, hd₁_prop⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hd₁_w
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact hax_w.trans (le_max_left 2 n)
        · exact hw₀ c hc
    · refine ⟨ls₀, hp₀, hw₀, d₀, hd₀_mem, fun l hl => ?_⟩
      rcases hd₀ l hl with ⟨j, hjpre, rfl⟩ | hneg
      · have hjp : j ≠ p.2 := fun heq => hmem (heq ▸ hl)
        refine Or.inl ⟨j, ?_, rfl⟩
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨hjp, hjpre⟩
      · exact Or.inr (List.mem_cons_of_mem _ hneg)

private theorem exists_fin_not_mem {n : ℕ} {xs : List (Fin n)} (h : xs.length < n) :
    ∃ x : Fin n, x ∉ xs := by
  by_contra hno
  have hall : ∀ x : Fin n, x ∈ xs.toFinset := fun x =>
    List.mem_toFinset.2 (of_not_not fun hx => hno ⟨x, hx⟩)
  have hcard := (Finset.card_le_card fun x (_ : x ∈ Finset.univ) => hall x).trans
    (List.toFinset_card_le _)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Generic width-preserving elimination of a nodup list of positive variables `var a` (`a ∈ F`)
from a clause `d` using per-variable refutation oracles `horacle`. Shared by both the
`pigeonhole` and `countTwo` matching-induction upper bounds. -/
private theorem resolve_pos_list_width {α : Type*} [DecidableEq V] {φ : CNF V} {W : ℕ}
    {negBag : List (Literal V)} {var : α → V}
    {F : List α} (hFnd : F.Nodup)
    (hinj : ∀ a ∈ F, ∀ b ∈ F, var a = var b → a = b)
    (horacle : ∀ a ∈ F, ∃ ls_a, φ.IsProof ls_a ∧ (∀ c ∈ ls_a, c.width ≤ W) ∧
      ∃ c_a ∈ ls_a, ∀ l ∈ c_a, l = (var a, false) ∨ l ∈ negBag)
    (hwidth : ∀ (a : α) (tail : List α) (c : Clause V),
      (a :: tail).Sublist F →
      (∀ l ∈ c, (∃ b ∈ tail, l = (var b, true)) ∨ l ∈ negBag) → c.width ≤ W)
    {ls : List (Clause V)} (hp : φ.IsProof ls) (hw : ∀ c ∈ ls, c.width ≤ W)
    {d : Clause V} (hd_mem : d ∈ ls)
    (hd : ∀ l ∈ d, (∃ a ∈ F, l = (var a, true)) ∨ l ∈ negBag) :
    ∃ ls' : List (Clause V), φ.IsProof ls' ∧ (∀ c ∈ ls', c.width ≤ W) ∧
      ∃ c ∈ ls', ∀ l ∈ c, l ∈ negBag := by
  induction F generalizing ls d with
  | nil =>
    refine ⟨ls, hp, hw, d, hd_mem, fun l hl => ?_⟩
    rcases hd l hl with ⟨_, ha, -⟩ | hneg
    · exact absurd ha List.not_mem_nil
    · exact hneg
  | cons a tail ih =>
    rw [List.nodup_cons] at hFnd
    have hsub_tail : tail.Sublist (a :: tail) := List.Sublist.cons a (List.Sublist.refl tail)
    have hinj' : ∀ x ∈ tail, ∀ y ∈ tail, var x = var y → x = y := fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have horacle' : ∀ x ∈ tail, _ := fun x hx => horacle x (List.mem_cons_of_mem _ hx)
    have hwidth' : ∀ b t c, (b :: t).Sublist tail → _ := fun b t c hst =>
      hwidth b t c (hst.trans hsub_tail)
    by_cases hmem : (var a, true) ∈ d
    · obtain ⟨ls_a, hp_a, hw_a, ca, hca_mem, hca⟩ := horacle a List.mem_cons_self
      by_cases hca_neg : (var a, false) ∈ ca
      · let d' := d.resolvent ca (var a)
        have hd'_prop : ∀ l ∈ d', (∃ b ∈ tail, l = (var b, true)) ∨ l ∈ negBag := by
          intro l hl
          rcases Clause.mem_resolvent.1 hl with ⟨hld, hne⟩ | ⟨hlca, hne⟩
          · rcases hd l hld with ⟨b, hbF, rfl⟩ | hneg
            · have hba : b ≠ a := fun heq => hne (by rw [heq])
              exact Or.inl ⟨b, (List.mem_cons.1 hbF).resolve_left hba, rfl⟩
            · exact Or.inr hneg
          · exact Or.inr ((hca l hlca).resolve_left hne)
        have hd'_w : d'.width ≤ W := hwidth a tail d' (List.Sublist.refl _) hd'_prop
        have hp_comb : φ.IsProof (d' :: (ls ++ ls_a)) :=
          (hp.append hp_a).resolvent (var a)
            (List.mem_append_left _ hd_mem) (List.mem_append_right _ hca_mem) hmem hca_neg
        have hw_comb : ∀ c ∈ d' :: (ls ++ ls_a), c.width ≤ W := fun c hc =>
          (List.mem_cons.1 hc).elim (· ▸ hd'_w) fun hc' =>
            (List.mem_append.1 hc').elim (hw c) (hw_a c)
        exact ih hFnd.2 hinj' horacle' hwidth' hp_comb hw_comb List.mem_cons_self hd'_prop
      · exact ⟨ls_a, hp_a, hw_a, ca, hca_mem, fun l hl =>
          (hca l hl).resolve_left fun heq => hca_neg (heq ▸ hl)⟩
    · refine ih hFnd.2 hinj' horacle' hwidth' hp hw hd_mem fun l hl => ?_
      rcases hd l hl with ⟨b, hbF, rfl⟩ | hneg
      · have hba : b ≠ a := fun heq => hmem (heq ▸ hl)
        exact Or.inl ⟨b, (List.mem_cons.1 hbF).resolve_left hba, rfl⟩
      · exact Or.inr hneg

private theorem php_matching_refute {m n : ℕ} (hnm : n < m) :
    ∀ rem : ℕ, ∀ M : List (Fin m × Fin n),
      n - M.length = rem → M.length ≤ n →
      (M.map Prod.fst).Nodup → (M.map Prod.snd).Nodup →
      ∃ ls : List (Clause (Fin m × Fin n)),
        (pigeonhole m n).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ max 2 n) ∧
        ∃ c ∈ ls, ∀ l ∈ c, l ∈ M.map (fun p => (p, false)) := by
  intro rem
  induction rem with
  | zero =>
    intro M hrem hMlen _ hnd₂
    have hM_eq : M.length = n := by omega
    obtain ⟨i, hi⟩ := exists_fin_not_mem (xs := M.map Prod.fst)
      (by simp only [List.length_map]; omega)
    obtain ⟨ls, hp, hw, d, hd_mem, hd⟩ := php_elim_matched_holes hnd₂ hi
    have hall_holes : ∀ j : Fin n, j ∈ M.map Prod.snd := by
      have hcard : (M.map Prod.snd).toFinset.card = (Finset.univ : Finset (Fin n)).card := by
        rw [List.toFinset_card_of_nodup hnd₂, List.length_map, hM_eq, Finset.card_univ,
          Fintype.card_fin]
      have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
      intro j
      exact List.mem_toFinset.1 (heq ▸ Finset.mem_univ j)
    refine ⟨ls, hp, hw, d, hd_mem, fun l hl => ?_⟩
    rcases hd l hl with ⟨j, hjnot, -⟩ | hneg
    · exact absurd (hall_holes j) hjnot
    · exact hneg
  | succ rem ih =>
    intro M hrem hMlen hnd₁ hnd₂
    obtain ⟨i, hi⟩ := exists_fin_not_mem (xs := M.map Prod.fst)
      (by simp only [List.length_map]; omega)
    obtain ⟨ls₁, hp₁, hw₁, d₁, hd₁_mem, hd₁⟩ := php_elim_matched_holes hnd₂ hi
    let freeHoles : List (Fin n) := (List.finRange n).filter (· ∉ M.map Prod.snd)
    have hfree_mem : ∀ j, j ∈ freeHoles ↔ j ∉ M.map Prod.snd := fun j => by
      simp [freeHoles]
    have hFnd : freeHoles.Nodup := (List.nodup_finRange n).filter _
    refine resolve_pos_list_width (var := fun j : Fin n => (i, j)) hFnd
      (fun _ _ _ _ h => (Prod.mk.inj h).2) ?_ ?_ hp₁ hw₁ hd₁_mem fun l hl => ?_
    · intro j hj
      obtain ⟨ls_sub, hp_sub, hw_sub, cj, hcj_mem, hcj⟩ :=
        ih ((i, j) :: M) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)
          (by rw [List.map_cons, List.nodup_cons]; exact ⟨hi, hnd₁⟩)
          (by rw [List.map_cons, List.nodup_cons]; exact ⟨(hfree_mem j).1 hj, hnd₂⟩)
      exact ⟨ls_sub, hp_sub, hw_sub, cj, hcj_mem, fun l hl => List.mem_cons.1 (hcj l hl)⟩
    · intro j tail c hsub hc
      let S₁ : Finset (Literal (Fin m × Fin n)) := tail.toFinset.image (fun j' => ((i, j'), true))
      let S₂ : Finset (Literal (Fin m × Fin n)) := (M.map (fun p => (p, false))).toFinset
      refine ((width_le_of_subset_finset (S := S₁ ∪ S₂) fun l hl => ?_).trans ?_).trans
        (le_max_right 2 n)
      · rcases hc l hl with ⟨j', hj't, rfl⟩ | hneg
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hj't))
        · exact Finset.mem_union_right _ (List.mem_toFinset.2 hneg)
      · have hnd_jt : (j :: tail).Nodup := hFnd.sublist hsub
        have hj_notin : j ∉ tail.toFinset := by simpa using (List.nodup_cons.1 hnd_jt).1
        have hdisj : Disjoint (insert j tail.toFinset) (M.map Prod.snd).toFinset := by
          rw [Finset.disjoint_left]
          intro x hx hMx
          have hxF : x ∈ freeHoles := hsub.subset (by simpa using hx)
          exact (hfree_mem x).1 hxF (List.mem_toFinset.1 hMx)
        have hle_n : tail.toFinset.card + 1 + (M.map Prod.snd).toFinset.card ≤ n := by finset_card
        have hM_card : (M.map Prod.snd).toFinset.card = M.length := by
          rw [List.toFinset_card_of_nodup hnd₂, List.length_map]
        have hc₁ : S₁.card ≤ tail.toFinset.card := Finset.card_image_le
        have hc₂ : S₂.card ≤ M.length := (List.toFinset_card_le _).trans_eq (List.length_map _)
        have hunion := Finset.card_union_le S₁ S₂
        omega
    · rcases hd₁ l hl with ⟨j, hjnot, rfl⟩ | hneg
      · exact Or.inl ⟨j, (hfree_mem j).2 hjnot, rfl⟩
      · exact Or.inr hneg

/-- Exact Resolution refutation width of `CNF.pigeonhole m n` for all `n < m`. -/
theorem refutableInWidth_pigeonhole_iff {m n w : ℕ} (hnm : n < m) :
    (CNF.pigeonhole m n).RefutableInWidth w ↔ (if n = 0 then 0 else max 2 n) ≤ w := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte, Nat.zero_le, iff_true]
    have hnil : ([] : Clause (Fin m × Fin 0)) ∈ pigeonhole m 0 :=
      mem_pigeonhole.2 (Or.inl ⟨⟨0, hnm⟩, rfl⟩)
    exact ⟨[[]], IsProof.nil.mem hnil, List.mem_cons_self, fun c hc => by
      rw [List.mem_singleton.1 hc]; exact Nat.zero_le w⟩
  · simp only [hn0, ↓reduceIte]
    constructor
    · intro hw
      have hn_le : n ≤ w := by
        obtain _ | n' := n
        · exact absurd rfl hn0
        · by_contra hlt
          exact (widePigeonholeStrategy m n').not_refutableInWidth (hw.mono (by omega))
      have h2_le : 2 ≤ w := by
        by_contra hlt
        refine not_refutableInWidth_of_eval_narrow (σ := fun _ => true) (fun c hc hcw => ?_)
          (hw.mono (show w ≤ 1 by omega))
        rcases mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
        · rw [eval_pigeonClause]
          exact ⟨⟨0, by omega⟩, rfl⟩
        · exfalso
          have hne : ((i, j), false) ≠ ((i', j), false) := fun h =>
            hii'.ne (Prod.mk.inj (Prod.mk.inj h).1).1
          have hcard : 1 < (holeClause i i' j).width :=
            Finset.one_lt_card.2 ⟨((i, j), false), by simp [holeClause],
              ((i', j), false), by simp [holeClause], hne⟩
          omega
      exact max_le h2_le hn_le
    · intro hw
      obtain ⟨ls, hp, hls_w, c, hc_mem, hc_nil⟩ :=
        php_matching_refute hnm n [] (Nat.sub_zero n) (Nat.zero_le n)
          List.nodup_nil List.nodup_nil
      have hnil : c = [] :=
        List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hc_nil l hl
      exact RefutableInWidth.mono ⟨ls, hp, hnil ▸ hc_mem, hls_w⟩ hw

/-! #### 3.2 Extended Pigeonhole `EPHP^m_n` -/

private theorem IsProof.relabel_of_injective {W : Type*} [DecidableEq V] [DecidableEq W]
    {φ : CNF V} {ls : List (Clause V)} (hp : φ.IsProof ls) {f : V → W} (hf : Function.Injective f) :
    (φ.relabel f).IsProof (ls.map (Clause.relabel f)) := by
  induction hp with
  | nil => exact .nil
  | mem _ hc ih => exact ih.mem (List.mem_map_of_mem hc)
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
    rw [List.map_cons, Clause.relabel_resolvent hf]
    exact ih.resolvent (f v) (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      (Clause.mem_relabel_iff.2 ⟨v, hv₁, rfl⟩) (Clause.mem_relabel_iff.2 ⟨v, hv₂, rfl⟩)

private theorem Clause.width_relabel_of_injective {W : Type*} [DecidableEq V] [DecidableEq W]
    (c : Clause V) {f : V → W} (hf : Function.Injective f) :
    (c.relabel f).width = c.width := by
  have hinj : Function.Injective (Prod.map f (id : Bool → Bool)) := hf.prodMap Function.injective_id
  simp only [Clause.width, Clause.relabel, List.toFinset_map, Finset.card_image_of_injective _ hinj]

private def phpExtPrefClause {m n : ℕ} (i : Fin m) (r : ℕ) (hr : r ≤ n) :
    Clause (PHPExtVar m n) :=
  ((List.finRange n).take r).map (fun j => (.inl (i, j), true)) ++
    [(.inr (i, ⟨r, Nat.lt_succ_of_le hr⟩), true)]

private theorem filter_phpExtPrefClause {m n : ℕ} (i : Fin m) {r : ℕ} (hr : r < n) :
    (phpExtPrefClause i r (Nat.le_of_lt hr)).filter
        (· ≠ (.inr (i, (⟨r, hr⟩ : Fin n).castSucc), true)) =
      ((List.finRange n).take r).map (fun j => (.inl (i, j), true)) := by
  dsimp only [phpExtPrefClause]
  rw [List.filter_append]
  have hleft :
      (((List.finRange n).take r).map
        (fun j => ((.inl (i, j) : PHPExtVar m n), true))).filter
        (· ≠ (.inr (i, (⟨r, hr⟩ : Fin n).castSucc), true)) =
      ((List.finRange n).take r).map (fun j => (.inl (i, j), true)) :=
    List.filter_eq_self.2 fun l hl => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
      simp
  have hright : (⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ : Fin (n + 1)) =
      (⟨r, hr⟩ : Fin n).castSucc := Fin.ext rfl
  rw [hleft, hright]
  simp

private theorem derive_phpExtPrefClause {m n : ℕ} (i : Fin m) :
    ∀ r (hr : r ≤ n - 1),
      ∃ ls : List (Clause (PHPExtVar m n)),
        (pigeonholeExt m n).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ max 3 n) ∧
        phpExtPrefClause i r (by omega) ∈ ls := by
  intro r hr
  induction r with
  | zero =>
    have hs0 : phpStartClause n i ∈ pigeonholeExt m n := mem_pigeonholeExt.2 (Or.inl ⟨i, rfl⟩)
    refine ⟨[phpStartClause n i], IsProof.nil.mem hs0, fun c hc => ?_, List.mem_cons_self⟩
    rw [List.mem_singleton.1 hc]
    exact (width_le_three_of_mem_pigeonholeExt hs0).trans (le_max_left 3 n)
  | succ r ih =>
    obtain ⟨ls₀, hp₀, hw₀, hmem₀⟩ := ih (by omega)
    let jr : Fin n := ⟨r, by omega⟩
    let str := phpStepClause i jr
    have hstr : str ∈ pigeonholeExt m n :=
      mem_pigeonholeExt.2 (Or.inr (Or.inr (Or.inl ⟨i, jr, rfl⟩)))
    have hv₁ : (.inr (i, jr.castSucc), true) ∈ phpExtPrefClause i r (by omega) := by
      simp [phpExtPrefClause, jr, Fin.castSucc]
    let nxt := (phpExtPrefClause i r (by omega)).resolvent str (.inr (i, jr.castSucc))
    have hnxt_eq : nxt = phpExtPrefClause i (r + 1) (by omega) := by
      have hfilt1 : (phpExtPrefClause i r (by omega)).filter
            (· ≠ (.inr (i, jr.castSucc), true)) =
          ((List.finRange n).take r).map (fun j => (.inl (i, j), true)) :=
        filter_phpExtPrefClause i (r := r) (by omega : r < n)
      have hfilt2 : str.filter (· ≠ (.inr (i, jr.castSucc), false)) =
          [(.inl (i, jr), true), (.inr (i, ⟨r + 1, by omega⟩), true)] := by
        have hsucc_eq : jr.succ = ⟨r + 1, by omega⟩ := Fin.ext rfl
        simp only [str, phpStepClause, List.filter_cons, List.filter_nil]
        simp [hsucc_eq]
      have htake : (List.finRange n).take (r + 1) = (List.finRange n).take r ++ [jr] := by
        have hlt_len : r < (List.finRange n).length := by simp only [List.length_finRange]; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hlt_len]
        simp [jr]
      dsimp only [nxt, Clause.resolvent]
      rw [hfilt1, hfilt2]
      simp only [phpExtPrefClause, htake, List.map_append, List.map_singleton,
        List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨nxt :: str :: ls₀,
      (hp₀.mem hstr).resolvent (.inr (i, jr.castSucc)) (List.mem_cons_of_mem _ hmem₀)
        List.mem_cons_self hv₁ List.mem_cons_self, ?_, hnxt_eq ▸ List.mem_cons_self⟩
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [hnxt_eq]
      refine (List.toFinset_card_le _).trans ?_
      simp only [phpExtPrefClause, List.length_append, List.length_map, List.length_take,
        List.length_finRange, List.length_singleton]
      omega
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact (width_le_three_of_mem_pigeonholeExt hstr).trans (le_max_left 3 n)
      · exact hw₀ c hc

private theorem derive_pigeonClause_inl {m n : ℕ} (hn : 1 ≤ n) (i : Fin m) :
    ∃ ls : List (Clause (PHPExtVar m n)),
      (pigeonholeExt m n).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ max 3 n) ∧
      (pigeonClause n i).relabel Sum.inl ∈ ls := by
  obtain ⟨ls₀, hp₀, hw₀, hmem₀⟩ := derive_phpExtPrefClause (m := m) (n := n) i (n - 1) le_rfl
  let jlast : Fin n := ⟨n - 1, by omega⟩
  let st_last := phpStepClause i jlast
  let sp := phpStopClause n i
  have hst_last : st_last ∈ pigeonholeExt m n :=
    mem_pigeonholeExt.2 (Or.inr (Or.inr (Or.inl ⟨i, jlast, rfl⟩)))
  have hsp : sp ∈ pigeonholeExt m n := mem_pigeonholeExt.2 (Or.inr (Or.inl ⟨i, rfl⟩))
  have hsucc_last : jlast.succ = Fin.last n :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_last, jlast]; omega)
  let tail2 := st_last.resolvent sp (.inr (i, Fin.last n))
  have htail2_eq : tail2 = [(.inr (i, jlast.castSucc), false), (.inl (i, jlast), true)] := by
    have hne_cs : jlast.castSucc ≠ Fin.last n := fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last, jlast] at this
      omega
    simp [tail2, st_last, sp, phpStepClause, phpStopClause, Clause.resolvent, hsucc_last, hne_cs]
  have hp₂ : (pigeonholeExt m n).IsProof (tail2 :: sp :: st_last :: ls₀) :=
    ((hp₀.mem hst_last).mem hsp).resolvent (.inr (i, Fin.last n))
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (by simp [st_last, phpStepClause, hsucc_last]) List.mem_cons_self
  let full := (phpExtPrefClause i (n - 1) (by omega)).resolvent tail2 (.inr (i, jlast.castSucc))
  have hfull_eq : full = (pigeonClause n i).relabel Sum.inl := by
    have hfilt1 : (phpExtPrefClause i (n - 1) (by omega)).filter
          (· ≠ (.inr (i, jlast.castSucc), true)) =
        ((List.finRange n).take (n - 1)).map (fun j => (.inl (i, j), true)) :=
      filter_phpExtPrefClause i (r := n - 1) (by omega : n - 1 < n)
    have hfilt2 :
        tail2.filter (· ≠ (.inr (i, jlast.castSucc), false)) = [(.inl (i, jlast), true)] := by
      rw [htail2_eq]
      simp
    have htake : (List.finRange n).take (n - 1) ++ [jlast] = List.finRange n := by
      have h1 : n - 1 + 1 = n := by omega
      have hlt_len : n - 1 < (List.finRange n).length := by simp only [List.length_finRange]; omega
      have ht := List.take_add_one (l := List.finRange n) (i := n - 1)
      rw [List.getElem?_eq_getElem hlt_len, h1, List.take_of_length_le (by simp)] at ht
      simpa [jlast] using ht.symm
    simp only [full, Clause.resolvent, hfilt1, hfilt2, pigeonClause, Clause.relabel,
      List.map_map, Function.comp_def, Prod.map_apply, id_eq]
    rw [← List.map_singleton (f := fun j => ((.inl (i, j) : PHPExtVar m n), true)),
      ← List.map_append, htake]
  have hp₃ := hp₂.resolvent (.inr (i, jlast.castSucc))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem₀)))
    List.mem_cons_self (by simp [phpExtPrefClause, jlast, Fin.castSucc])
    (by rw [htail2_eq]; exact List.mem_cons_self)
  refine ⟨full :: tail2 :: sp :: st_last :: ls₀, hp₃, ?_, hfull_eq ▸ List.mem_cons_self⟩
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · refine (List.toFinset_card_le _).trans ?_
    rw [hfull_eq]
    simp only [Clause.length_relabel, length_pigeonClause]
    exact le_max_right 3 n
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact (List.toFinset_card_le _).trans (by rw [htail2_eq]; simp)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact (width_le_three_of_mem_pigeonholeExt hsp).trans (le_max_left 3 n)
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact (width_le_three_of_mem_pigeonholeExt hst_last).trans (le_max_left 3 n)
        · exact hw₀ c hc

private theorem three_le_of_refutableInWidth_pigeonholeExt {m n w : ℕ} (hn0 : n ≠ 0)
    (hw : (pigeonholeExt m n).RefutableInWidth w) : 3 ≤ w := by
  by_contra hlt
  let σ : PHPExtVar m n → Bool
    | .inl _ => false
    | .inr (_, k) => decide (k.val = 0)
  refine not_refutableInWidth_of_eval_narrow (σ := σ) (fun c hc hcw => ?_)
    (hw.mono (show w ≤ 2 by omega))
  rcases mem_pigeonholeExt.1 hc with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, i', j, -, rfl⟩
  · simp [phpStartClause, Clause.eval, Literal.eval, σ]
  · simp only [phpStopClause, Clause.eval, Literal.eval, σ, List.any_cons, List.any_nil,
      Bool.or_false, Fin.val_last, beq_iff_eq, decide_eq_false_iff_not]
    exact hn0
  · exfalso
    have h12 : ((.inr (i, j.castSucc) : PHPExtVar m n), false) ≠ (.inl (i, j), true) := by simp
    have h13 : ((.inr (i, j.castSucc) : PHPExtVar m n), false) ≠
        (.inr (i, j.succ), true) := by simp
    have h23 : ((.inl (i, j) : PHPExtVar m n), true) ≠ (.inr (i, j.succ), true) := by simp
    have hcard : 2 < (phpStepClause i j).width :=
      Finset.two_lt_card.2 ⟨(.inr (i, j.castSucc), false), by simp [phpStepClause],
        (.inl (i, j), true), by simp [phpStepClause],
        (.inr (i, j.succ), true), by simp [phpStepClause], h12, h13, h23⟩
    omega
  · simp [phpExtHoleClause, Clause.eval, Literal.eval, σ]

private theorem derive_pigeonhole_relabel_inl {m n : ℕ} (hn1 : 1 ≤ n)
    (cs : List (Clause (PHPExtVar m n))) (hcs : ∀ c ∈ cs, c ∈ (pigeonhole m n).relabel Sum.inl) :
    ∃ ls : List (Clause (PHPExtVar m n)),
      (pigeonholeExt m n).IsProof ls ∧ (∀ d ∈ ls, d.width ≤ max 3 n) ∧ ∀ c ∈ cs, c ∈ ls := by
  induction cs with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | cons c cs ih =>
    obtain ⟨ls₀, hp₀, hw₀, hcov₀⟩ := ih fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 (hcs c List.mem_cons_self)
    rcases mem_pigeonhole.1 hc₀ with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
    · obtain ⟨ls₁, hp₁, hw₁, hmem₁⟩ := derive_pigeonClause_inl hn1 i
      refine ⟨ls₁ ++ ls₀, hp₁.append hp₀,
        fun d hd => (List.mem_append.1 hd).elim (hw₁ d) (hw₀ d), fun x hx => ?_⟩
      exact (List.mem_cons.1 hx).elim (· ▸ List.mem_append_left _ hmem₁)
        fun hx' => List.mem_append_right _ (hcov₀ x hx')
    · have hhole : (holeClause i i' j).relabel Sum.inl = phpExtHoleClause i i' j := rfl
      have hmem_ext : phpExtHoleClause i i' j ∈ pigeonholeExt m n :=
        mem_pigeonholeExt.2 (Or.inr (Or.inr (Or.inr ⟨i, i', j, hii', rfl⟩)))
      rw [hhole]
      refine ⟨phpExtHoleClause i i' j :: ls₀, hp₀.mem hmem_ext, fun d hd => ?_, fun x hx => ?_⟩
      · exact (List.mem_cons.1 hd).elim
          (· ▸ (width_le_three_of_mem_pigeonholeExt hmem_ext).trans (le_max_left 3 n)) (hw₀ d)
      · exact (List.mem_cons.1 hx).elim (· ▸ List.mem_cons_self)
          fun hx' => List.mem_cons_of_mem _ (hcov₀ x hx')

/-- Exact Resolution refutation width of `3`-CNF `CNF.pigeonholeExt m n` for all `n < m`. -/
theorem refutableInWidth_pigeonholeExt_iff {m n w : ℕ} (hnm : n < m) :
    (CNF.pigeonholeExt m n).RefutableInWidth w ↔ (if n = 0 then 1 else max 3 n) ≤ w := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte]
    constructor
    · intro hw
      by_contra hlt
      refine not_refutableInWidth_zero_of_nil_notMem (fun hnil => ?_) (hw.mono (by omega))
      rcases mem_pigeonholeExt.1 hnil with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, j, -⟩ | ⟨_, _, j, -⟩
      · cases h
      · cases h
      · exact Fin.elim0 j
      · exact Fin.elim0 j
    · intro hw
      let i₀ : Fin m := ⟨0, hnm⟩
      have hs : phpStartClause 0 i₀ ∈ pigeonholeExt m 0 := mem_pigeonholeExt.2 (Or.inl ⟨i₀, rfl⟩)
      have hp : phpStopClause 0 i₀ ∈ pigeonholeExt m 0 :=
        mem_pigeonholeExt.2 (Or.inr (Or.inl ⟨i₀, rfl⟩))
      have hproof := ((IsProof.nil.mem hs).mem hp).resolvent (.inr (i₀, 0))
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        List.mem_cons_self List.mem_cons_self
      have hres_nil :
          (phpStartClause 0 i₀).resolvent (phpStopClause 0 i₀) (.inr (i₀, 0)) = [] := rfl
      refine RefutableInWidth.mono ⟨_, hproof, hres_nil ▸ List.mem_cons_self, fun c hc => ?_⟩ hw
      rcases List.mem_cons.1 hc with rfl | hc
      · rw [hres_nil, Clause.width_nil]
        exact Nat.zero_le 1
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact (List.toFinset_card_le _).trans (by simp [phpStopClause])
        · rw [List.mem_singleton.1 hc]
          exact (List.toFinset_card_le _).trans (by simp [phpStartClause])
  · simp only [hn0, ↓reduceIte]
    constructor
    · intro hw
      exact max_le (three_le_of_refutableInWidth_pigeonholeExt hn0 hw)
        (le_of_refutableInWidth_pigeonholeExt hw)
    · intro hw
      obtain ⟨ls_base, hp_base, hw_base, hcov_base⟩ :=
        derive_pigeonhole_relabel_inl (by omega) ((pigeonhole m n).relabel Sum.inl) fun _ h => h
      have hw_php : (pigeonhole m n).RefutableInWidth (max 2 n) := by
        rw [refutableInWidth_pigeonhole_iff hnm]
        simp only [hn0, ↓reduceIte, le_rfl]
      obtain ⟨ls_php, hp_php, hnil_php, hw_ls_php⟩ := hw_php
      have hp_rel :
          ((pigeonhole m n).relabel (@Sum.inl _ (Fin m × Fin (n + 1)))).IsProof
            (ls_php.map (Clause.relabel Sum.inl)) :=
        hp_php.relabel_of_injective Sum.inl_injective
      obtain ⟨ls_top, hp_tot, hup, hsub_top⟩ := hp_rel.comp hp_base hcov_base
      have hnil_rel : ([] : Clause (PHPExtVar m n)) ∈ ls_php.map (Clause.relabel Sum.inl) :=
        List.mem_map_of_mem (f := Clause.relabel Sum.inl) hnil_php
      refine RefutableInWidth.mono ⟨ls_top ++ ls_base, hp_tot, hup [] hnil_rel, fun d hd => ?_⟩ hw
      rcases List.mem_append.1 hd with hd_top | hd_base
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 (hsub_top d hd_top)
        rw [Clause.width_relabel_of_injective c₀ Sum.inl_injective]
        exact (hw_ls_php c₀ hc₀).trans (max_le (by omega) (le_max_right 3 n))
      · exact hw_base d hd_base

/-! #### 3.3 Ordering Principle `GT_n` (`CNF.ordering n`) -/

private def wideOrderingStrategy (m : ℕ) :
    DuplicatorStrategy (ordering (m + 2)) (m + 1) where
  Mem σ d :=
    d.card ≤ m + 1 ∧ ∃ r : Fin (m + 2) → ℕ,
      (∀ x ∈ d, σ x = decide (r x.1 < r x.2)) ∧
      ∀ j : Fin (m + 2), ¬ Falsifies σ d (orderingNoMinClause (m + 2) j)
  nonempty := by
    refine ⟨fun _ => false, ∅, Nat.zero_le _, fun _ => 0, by simp, fun j hf => ?_⟩
    obtain ⟨i, hij⟩ : ∃ i : Fin (m + 2), i ≠ j := by
      by_cases hj0 : j.val = 0
      · refine ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩, fun h => ?_⟩
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      · refine ⟨⟨0, Nat.zero_lt_succ (m + 1)⟩, fun h => ?_⟩
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
    have hmem : ((i, j), true) ∈ orderingNoMinClause (m + 2) j := by
      simp only [orderingNoMinClause, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      exact ⟨i, hij, rfl⟩
    exact Finset.notMem_empty _ (hf _ hmem).1
  card_le h := h.1
  restrict := by
    rintro σ d e ⟨hcard, r, hσ, hnf⟩ hed
    exact ⟨(Finset.card_le_card hed).trans hcard, r, fun x hx => hσ x (hed hx),
      fun j hfe => hnf j fun l hl => ⟨hed (hfe l hl).1, (hfe l hl).2⟩⟩
  extend := by
    rintro σ d ⟨-, r, hσ, -⟩ hd v
    let d' := insert v d
    have hcard' : d'.card ≤ m + 1 := (Finset.card_insert_le v d).trans hd
    let τ₀ : Fin (m + 2) × Fin (m + 2) → Bool := fun x => decide (r x.1 < r x.2)
    by_cases hok : ∀ j : Fin (m + 2), ¬ Falsifies τ₀ d' (orderingNoMinClause (m + 2) j)
    · exact ⟨τ₀, fun x hx => (hσ x hx).symm, hcard', r, fun _ _ => rfl, hok⟩
    · have hex : ∃ j₀ : Fin (m + 2), Falsifies τ₀ d' (orderingNoMinClause (m + 2) j₀) := by
        by_contra hno
        exact hok fun j hj => hno ⟨j, hj⟩
      obtain ⟨j₀, hj₀⟩ := hex
      let S₀ : Finset (Fin (m + 2) × Fin (m + 2)) :=
        (Finset.univ.erase j₀).image (fun i => (i, j₀))
      have hS₀_card : S₀.card = m + 1 := by
        have hinj : Function.Injective (fun i : Fin (m + 2) => (i, j₀)) :=
          fun _ _ h => (Prod.mk.inj h).1
        rw [Finset.card_image_of_injective _ hinj,
          Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        rfl
      have hS₀_sub : S₀ ⊆ d' := by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
        have hij₀ : i ≠ j₀ := (Finset.mem_erase.1 hi).1
        have hmem : ((i, j₀), true) ∈ orderingNoMinClause (m + 2) j₀ := by
          simp only [orderingNoMinClause, List.mem_map, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq]
          exact ⟨i, hij₀, rfl⟩
        exact (hj₀ _ hmem).1
      have hd'_eq : d' = S₀ :=
        (Finset.eq_of_subset_of_card_le hS₀_sub (by rw [hS₀_card]; exact hcard')).symm
      have hv_not_d : v ∉ d := fun hvd => by
        have heq : d' = d := Finset.insert_eq_of_mem hvd
        rw [heq] at hd'_eq
        rw [hd'_eq, hS₀_card] at hd
        omega
      have hv_S₀ : v ∈ S₀ := hd'_eq ▸ Finset.mem_insert_self v d
      obtain ⟨a, ha_er, hva⟩ := Finset.mem_image.1 hv_S₀
      have haj₀ : a ≠ j₀ := (Finset.mem_erase.1 ha_er).1
      let r' : Fin (m + 2) → ℕ := fun z => if z = a then 0 else r z + 1
      let τ : Fin (m + 2) × Fin (m + 2) → Bool := fun x => decide (r' x.1 < r' x.2)
      refine ⟨τ, fun x hx => ?_, hcard', r', fun _ _ => rfl, fun j hf => ?_⟩
      · have hx_S₀ : x ∈ S₀ := hd'_eq ▸ Finset.mem_insert_of_mem hx
        obtain ⟨i, hi_er, rfl⟩ := Finset.mem_image.1 hx_S₀
        have hij₀ : i ≠ j₀ := (Finset.mem_erase.1 hi_er).1
        have hia : i ≠ a := fun heq => hv_not_d (hva ▸ heq ▸ hx)
        rw [hσ (i, j₀) hx]
        simp only [τ, r', hia, haj₀.symm, ↓reduceIte, Nat.add_lt_add_iff_right]
      · by_cases hjj₀ : j = j₀
        · subst hjj₀
          have hmem : ((a, j), true) ∈ orderingNoMinClause (m + 2) j := by
            simp only [orderingNoMinClause, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq]
            exact ⟨a, haj₀, rfl⟩
          have hf_false := (hf _ hmem).2
          simp only [τ, r', ↓reduceIte, haj₀.symm] at hf_false
          exact hf_false (decide_eq_true (Nat.zero_lt_succ _))
        · have hmem : ((j₀, j), true) ∈ orderingNoMinClause (m + 2) j := by
            simp only [orderingNoMinClause, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq]
            exact ⟨j₀, Ne.symm hjj₀, rfl⟩
          have hin : (j₀, j) ∈ S₀ := hd'_eq ▸ (hf _ hmem).1
          obtain ⟨i, -, heq⟩ := Finset.mem_image.1 hin
          exact hjj₀ (Prod.mk.inj heq).2.symm
  not_falsifies := by
    rintro σ d ⟨-, r, hσ, hnf⟩ c hc hf
    rcases mem_ordering.1 hc with ⟨j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨i, j, k, -, -, -, rfl⟩
    · exact hnf j hf
    · have hf' := hf.congr fun x hx => (hσ x hx).symm
      have h₁ := (hf' ((i, j), false) List.mem_cons_self).2
      have h₂ := (hf' ((j, i), false) (List.mem_cons_of_mem _ List.mem_cons_self)).2
      simp only [ne_eq, decide_eq_false_iff_not, Classical.not_not] at h₁ h₂
      omega
    · have hf' := hf.congr fun x hx => (hσ x hx).symm
      have h₁ := (hf' ((i, j), false) List.mem_cons_self).2
      have h₂ := (hf' ((j, k), false) (List.mem_cons_of_mem _ List.mem_cons_self)).2
      have h₃ := (hf' ((i, k), true)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
      simp only [ne_eq, decide_eq_false_iff_not, decide_eq_true_eq, Classical.not_not] at h₁ h₂ h₃
      omega

private def IsOrdPred {n : ℕ} (m : ℕ) (j : Fin n) (c : Clause (Fin n × Fin n)) : Prop :=
  ∀ l ∈ c, ∃ i : Fin n, i.val < m ∧ i ≠ j ∧ l = ((i, j), true)

private def ordElimCost : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * (2 * (k + 1) + 1) + ordElimCost k

private theorem ordElimCost_add_le_cube (k : ℕ) : ordElimCost k + (k + 1) ≤ (k + 1) ^ 3 := by
  induction k with
  | zero => simp [ordElimCost]
  | succ k ih =>
    simp only [ordElimCost]
    nlinarith

private theorem card_filter_lt_erase_le {n m : ℕ} (j : Fin n) (hjm : j.val < m) :
    (Finset.univ.filter (fun i : Fin n => i.val < m ∧ i ≠ j)).card + 1 ≤ m := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < m)
  have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hjm⟩
  have heq : Finset.univ.filter (fun i : Fin n => i.val < m ∧ i ≠ j) = S.erase j := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
  rw [heq, Finset.card_erase_add_one hjS]
  let toFinM : {i : Fin n // i ∈ S} → Fin m :=
    fun x => ⟨x.val.val, (Finset.mem_filter.1 x.property).2⟩
  have hinj : Function.Injective toFinM := fun x y h =>
    Subtype.ext (Fin.ext (by simpa only [toFinM] using congrArg Fin.val h))
  have hcard := Fintype.card_le_of_injective toFinM hinj
  simpa only [Fintype.card_coe, Fintype.card_fin] using hcard

/-- Shared width bound `≤ max 3 (n - 1)` for intermediate clauses in `ord_elim_one`. -/
private theorem ord_step_width_le {n m r : ℕ} (hm : m < n) {j : Fin n} (hjm : j.val < m)
    (hr : r ≤ m) {c : Clause (Fin n × Fin n)}
    (hc : ∀ l ∈ c,
      l = ((⟨m, hm⟩, j), false) ∨
      (∃ i : Fin n, i.val < r ∧ i ≠ j ∧ l = ((i, j), true)) ∨
      (∃ i : Fin n, r ≤ i.val ∧ i.val < m ∧ i ≠ j ∧ l = ((i, ⟨m, hm⟩), true))) :
    c.width ≤ max 3 (n - 1) := by
  let e : Fin n := ⟨m, hm⟩
  let U := Finset.univ.filter (fun i : Fin n => i.val < m ∧ i ≠ j)
  let f : Fin n → Literal (Fin n × Fin n) := fun i =>
    if i.val < r then ((i, j), true) else ((i, e), true)
  let S : Finset (Literal (Fin n × Fin n)) := insert ((e, j), false) (U.image f)
  refine ((width_le_of_subset_finset (S := S) fun l hl => ?_).trans ?_).trans
    (le_max_right 3 (n - 1))
  · rcases hc l hl with rfl | ⟨i, hir, hij, rfl⟩ | ⟨i, hri, him, hij, rfl⟩
    · exact Finset.mem_insert_self _ _
    · have hiU : i ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ i, by omega, hij⟩
      exact Finset.mem_insert_of_mem
        (by simpa only [f, hir, ↓reduceIte] using Finset.mem_image_of_mem f hiU)
    · have hiU : i ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ i, him, hij⟩
      have hnot : ¬ i.val < r := by omega
      exact Finset.mem_insert_of_mem
        (by simpa only [f, hnot, ↓reduceIte] using Finset.mem_image_of_mem f hiU)
  · have h1 := Finset.card_insert_le ((e, j), false) (U.image f)
    have h2 : (U.image f).card ≤ U.card := Finset.card_image_le
    have h3 := card_filter_lt_erase_le j hjm
    dsimp only [S, U] at h1 h2 ⊢
    omega

private theorem ord_elim_asym {n : ℕ} {ls : List (Clause (Fin n × Fin n))}
    (hls : (ordering n).IsProof ls) {m : ℕ} (hm : m < n) {j : Fin n} (hjm : j.val < m)
    {ce : Clause (Fin n × Fin n)} (hce_mem : ce ∈ ls) (hce : IsOrdPred (m + 1) ⟨m, hm⟩ ce) :
    ∃ ext₀ : List (Clause (Fin n × Fin n)),
      (ordering n).IsProof (ext₀ ++ ls) ∧ ext₀.length ≤ 2 ∧
      (∀ c ∈ ext₀, c.width ≤ max 3 (n - 1)) ∧
      ∃ d₀ ∈ ext₀ ++ ls, ∀ l ∈ d₀,
        l = ((⟨m, hm⟩, j), false) ∨
        ∃ i : Fin n, i.val < m ∧ i ≠ j ∧ l = ((i, ⟨m, hm⟩), true) := by
  let e : Fin n := ⟨m, hm⟩
  by_cases hje_in : ((j, e), true) ∈ ce
  · let ax := orderingAsymClause j e
    have hax : ax ∈ ordering n := mem_ordering.2 (Or.inr (Or.inl ⟨j, e, hjm, rfl⟩))
    let d₀ := ce.resolvent ax (j, e)
    have hd₀_prop : ∀ l ∈ d₀,
        l = ((e, j), false) ∨ ∃ i : Fin n, i.val < m ∧ i ≠ j ∧ l = ((i, e), true) := by
      intro l hl
      rcases Clause.mem_resolvent.1 hl with ⟨hlce, hne⟩ | ⟨hlax, hne⟩
      · obtain ⟨i, him1, hie, rfl⟩ := hce l hlce
        have him : i.val < m := by
          have : i.val ≠ m := fun h => hie (Fin.ext h)
          omega
        exact Or.inr ⟨i, him, fun h => hne (by rw [h]), rfl⟩
      · simp only [ax, orderingAsymClause, List.mem_cons, List.not_mem_nil, or_false] at hlax
        rcases hlax with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl rfl
    have hd₀_w : d₀.width ≤ max 3 (n - 1) :=
      ord_step_width_le hm hjm (Nat.zero_le m) fun l hl =>
        (hd₀_prop l hl).elim Or.inl fun ⟨i, him, hij, h⟩ =>
          Or.inr (Or.inr ⟨i, Nat.zero_le _, him, hij, h⟩)
    refine ⟨[d₀, ax],
      (hls.mem hax).resolvent (j, e) (List.mem_cons_of_mem _ hce_mem) List.mem_cons_self
        hje_in List.mem_cons_self,
      le_rfl, fun c hc => ?_, d₀, List.mem_cons_self, hd₀_prop⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hd₀_w
    · rw [List.mem_singleton.1 hc]
      exact ((List.toFinset_card_le _).trans (by simp [ax, orderingAsymClause])).trans
        ((show 2 ≤ 3 by decide).trans (le_max_left 3 (n - 1)))
  · refine ⟨[], hls, Nat.zero_le _, by simp, ce, hce_mem, fun l hl => ?_⟩
    obtain ⟨i, him1, hie, rfl⟩ := hce l hl
    have him : i.val < m := by
      have : i.val ≠ m := fun h => hie (Fin.ext h)
      omega
    exact Or.inr ⟨i, him, fun h => hje_in (h ▸ hl), rfl⟩

private theorem ord_elim_trans_loop {n m : ℕ} (hm : m < n) {j : Fin n} (hjm : j.val < m)
    {ls : List (Clause (Fin n × Fin n))} (hp₀ : (ordering n).IsProof ls)
    {d₀ : Clause (Fin n × Fin n)} (hd₀_mem : d₀ ∈ ls)
    (hd₀ : ∀ l ∈ d₀,
      l = ((⟨m, hm⟩, j), false) ∨
      ∃ i : Fin n, i.val < m ∧ i ≠ j ∧ l = ((i, ⟨m, hm⟩), true)) :
    ∀ r ≤ m, ∃ ext₁ : List (Clause (Fin n × Fin n)),
      (ordering n).IsProof (ext₁ ++ ls) ∧
      ext₁.length ≤ 2 * (r - if j.val < r then 1 else 0) ∧
      (∀ c ∈ ext₁, c.width ≤ max 3 (n - 1)) ∧
      ∃ d ∈ ext₁ ++ ls, ∀ l ∈ d,
        l = ((⟨m, hm⟩, j), false) ∨
        (∃ i : Fin n, i.val < r ∧ i ≠ j ∧ l = ((i, j), true)) ∨
        (∃ i : Fin n, r ≤ i.val ∧ i.val < m ∧ i ≠ j ∧ l = ((i, ⟨m, hm⟩), true)) := by
  let e : Fin n := ⟨m, hm⟩
  intro r hr
  induction r with
  | zero =>
    refine ⟨[], hp₀, Nat.zero_le _, by simp, d₀, hd₀_mem, fun l hl => ?_⟩
    exact (hd₀ l hl).elim Or.inl fun ⟨i, him, hij, h⟩ =>
      Or.inr (Or.inr ⟨i, Nat.zero_le _, him, hij, h⟩)
  | succ r ih =>
    obtain ⟨ext₁, hp₁, hlen₁, hw₁, d, hd_mem, hd⟩ := ih (by omega)
    let i₀ : Fin n := ⟨r, by omega⟩
    by_cases hij₀ : i₀ = j
    · have hj_eq_r : j.val = r := by simpa only [i₀] using (congrArg Fin.val hij₀).symm
      refine ⟨ext₁, hp₁, ?_, hw₁, d, hd_mem, fun l hl => ?_⟩
      · have hif1 : ¬ j.val < r := by omega
        have hif2 : j.val < r + 1 := by omega
        simp only [hif1, hif2, ↓reduceIte] at hlen₁ ⊢
        omega
      · rcases hd l hl with rfl | ⟨i, hir, hij, rfl⟩ | ⟨i, hri, him, hij, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i, by omega, hij, rfl⟩)
        · have hir_ne : i.val ≠ r := fun heq => hij (Fin.ext (heq.trans hj_eq_r.symm))
          exact Or.inr (Or.inr ⟨i, by omega, him, hij, rfl⟩)
    · have hj_ne_r : j.val ≠ r := fun heq => hij₀ (Fin.ext heq.symm)
      have hif_eq : (if j.val < r + 1 then 1 else 0) = (if j.val < r then 1 else 0) := by
        by_cases hjr : j.val < r
        · simp only [hjr, show j.val < r + 1 by omega, ↓reduceIte]
        · simp only [hjr, show ¬ j.val < r + 1 by omega, ↓reduceIte]
      by_cases hmem : ((i₀, e), true) ∈ d
      · have hie : i₀ ≠ e := fun h => by
          have := congrArg Fin.val h
          dsimp only [i₀, e] at this
          omega
        have hej_ne : e ≠ j := fun h => by
          have := congrArg Fin.val h
          dsimp only [e] at this
          omega
        let ax := orderingTransClause i₀ e j
        have hax : ax ∈ ordering n :=
          mem_ordering.2 (Or.inr (Or.inr ⟨i₀, e, j, hie, hej_ne, hij₀, rfl⟩))
        let d' := d.resolvent ax (i₀, e)
        have hd'_prop : ∀ l ∈ d',
            l = ((e, j), false) ∨
            (∃ i : Fin n, i.val < r + 1 ∧ i ≠ j ∧ l = ((i, j), true)) ∨
            (∃ i : Fin n, r + 1 ≤ i.val ∧ i.val < m ∧ i ≠ j ∧ l = ((i, e), true)) := by
          intro l hl
          rcases Clause.mem_resolvent.1 hl with ⟨hld, hne⟩ | ⟨hlax, hne⟩
          · rcases hd l hld with rfl | ⟨i, hir, hij, rfl⟩ | ⟨i, hri, him, hij, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨i, by omega, hij, rfl⟩)
            · have hir_ne : i.val ≠ r := fun heq => hne (by rw [show i = i₀ from Fin.ext heq])
              exact Or.inr (Or.inr ⟨i, by omega, him, hij, rfl⟩)
          · simp only [ax, orderingTransClause, List.mem_cons, List.not_mem_nil, or_false] at hlax
            rcases hlax with rfl | rfl | rfl
            · exact absurd rfl hne
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨i₀, by dsimp only [i₀]; omega, hij₀, rfl⟩)
        have hd'_w : d'.width ≤ max 3 (n - 1) := ord_step_width_le hm hjm hr hd'_prop
        refine ⟨d' :: ax :: ext₁,
          (hp₁.mem hax).resolvent (i₀, e) (List.mem_cons_of_mem _ hd_mem) List.mem_cons_self
            hmem List.mem_cons_self, ?_, fun c hc => ?_, d', List.mem_cons_self, hd'_prop⟩
        · simp only [List.length_cons, hif_eq]
          by_cases hjr : j.val < r <;> simp only [hjr, ↓reduceIte] at hlen₁ ⊢ <;> omega
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact hd'_w
          · rcases List.mem_cons.1 hc with rfl | hc
            · exact ((List.toFinset_card_le _).trans
                (by simp [ax, orderingTransClause])).trans (le_max_left 3 (n - 1))
            · exact hw₁ c hc
      · refine ⟨ext₁, hp₁, by rw [hif_eq]; omega, hw₁, d, hd_mem, fun l hl => ?_⟩
        rcases hd l hl with rfl | ⟨i, hir, hij, rfl⟩ | ⟨i, hri, him, hij, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i, by omega, hij, rfl⟩)
        · have hir_ne : i.val ≠ r := fun heq => hmem (by rwa [← show i = i₀ from Fin.ext heq])
          exact Or.inr (Or.inr ⟨i, by omega, him, hij, rfl⟩)

private theorem ord_elim_one {n : ℕ}
    {ls : List (Clause (Fin n × Fin n))} (hls : (ordering n).IsProof ls)
    {m : ℕ} (hm : m < n) {j : Fin n} (hjm : j.val < m)
    {ce cj : Clause (Fin n × Fin n)} (hce_mem : ce ∈ ls) (hce : IsOrdPred (m + 1) ⟨m, hm⟩ ce)
    (hcj_mem : cj ∈ ls) (hcj : IsOrdPred (m + 1) j cj) :
    ∃ ext : List (Clause (Fin n × Fin n)),
      (ordering n).IsProof (ext ++ ls) ∧ ext.length ≤ 2 * m + 1 ∧
      (∀ c ∈ ext, c.width ≤ max 3 (n - 1)) ∧
      ∃ c ∈ ext ++ ls, IsOrdPred m j c := by
  let e : Fin n := ⟨m, hm⟩
  by_cases hej : ((e, j), true) ∈ cj
  · obtain ⟨ext₀, hp₀, hlen₀, hw₀, d₀, hd₀_mem, hd₀⟩ := ord_elim_asym hls hm hjm hce_mem hce
    obtain ⟨ext₁, hp₁, hlen₁, hw₁, dm, hdm_mem, hdm⟩ :=
      ord_elim_trans_loop hm hjm hp₀ hd₀_mem hd₀ m le_rfl
    simp only [hjm, ↓reduceIte] at hlen₁
    have hm_pos : 1 ≤ m := by omega
    by_cases hdm_neg : ((e, j), false) ∈ dm
    · let c_out := cj.resolvent dm (e, j)
      have hcj_in : cj ∈ ext₁ ++ (ext₀ ++ ls) :=
        List.mem_append_right _ (List.mem_append_right _ hcj_mem)
      have hc_out_prop : IsOrdPred m j c_out := by
        intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨hlcj, hne⟩ | ⟨hldm, hne⟩
        · obtain ⟨i, him1, hij, rfl⟩ := hcj l hlcj
          have him : i.val < m := by
            have : i.val ≠ m := fun h => hne (by rw [show i = e from Fin.ext h])
            omega
          exact ⟨i, him, hij, rfl⟩
        · rcases hdm l hldm with rfl | hpred | ⟨i, hmi, him, -⟩
          · exact absurd rfl hne
          · exact hpred
          · omega
      have hc_out_w : c_out.width ≤ max 3 (n - 1) :=
        ord_step_width_le hm hjm le_rfl fun l hl => Or.inr (Or.inl (hc_out_prop l hl))
      refine ⟨c_out :: (ext₁ ++ ext₀),
        by simpa only [List.append_assoc, List.cons_append] using
          hp₁.resolvent (e, j) hcj_in hdm_mem hej hdm_neg,
        by simp only [List.length_cons, List.length_append]; omega,
        fun c hc => (List.mem_cons.1 hc).elim (· ▸ hc_out_w) fun hc' =>
          (List.mem_append.1 hc').elim (hw₁ c) (hw₀ c),
        c_out, List.mem_cons_self, hc_out_prop⟩
    · refine ⟨ext₁ ++ ext₀, by simpa only [List.append_assoc] using hp₁,
        by rw [List.length_append]; omega,
        fun c hc => (List.mem_append.1 hc).elim (hw₁ c) (hw₀ c),
        dm, by simpa only [List.append_assoc] using hdm_mem, fun l hl => ?_⟩
      rcases hdm l hl with rfl | hpred | ⟨i, hmi, him, -⟩
      · exact absurd hl hdm_neg
      · exact hpred
      · omega
  · refine ⟨[], hls, Nat.zero_le _, by simp, cj, hcj_mem, fun l hl => ?_⟩
    obtain ⟨i, him1, hij, rfl⟩ := hcj l hl
    have him : i.val < m := by
      have : i.val ≠ m := fun h => hej (by rwa [← show i = e from Fin.ext h])
      omega
    exact ⟨i, him, hij, rfl⟩

private theorem ordering_refute_two :
    ∃ ls : List (Clause (Fin 2 × Fin 2)),
      (ordering 2).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 2 ^ 3 ∧ ∀ c ∈ ls, c.width ≤ 2 := by
  let c0 := orderingNoMinClause 2 0
  let c1 := orderingNoMinClause 2 1
  let ax := orderingAsymClause (0 : Fin 2) 1
  have hc0 : c0 ∈ ordering 2 := mem_ordering.2 (Or.inl ⟨0, rfl⟩)
  have hc1 : c1 ∈ ordering 2 := mem_ordering.2 (Or.inl ⟨1, rfl⟩)
  have hax : ax ∈ ordering 2 := mem_ordering.2 (Or.inr (Or.inl ⟨0, 1, by decide, rfl⟩))
  let r1 := c1.resolvent ax (0, 1)
  let r2 := c0.resolvent r1 (1, 0)
  have hr1_eq : r1 = [((1, 0), false)] := rfl
  have hr2_eq : r2 = [] := rfl
  have hp2 : (ordering 2).IsProof [r1, ax, c1, c0] :=
    (((IsProof.nil.mem hc0).mem hc1).mem hax).resolvent (0, 1)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
  have hp3 : (ordering 2).IsProof [r2, r1, ax, c1, c0] :=
    hp2.resolvent (1, 0)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      List.mem_cons_self List.mem_cons_self (by rw [hr1_eq]; exact List.mem_cons_self)
  refine ⟨[r2, r1, ax, c1, c0], hp3, hr2_eq ▸ List.mem_cons_self, by decide, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · rw [hr2_eq, Clause.width_nil]
    exact Nat.zero_le 2
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact (List.toFinset_card_le _).trans (by rw [hr1_eq]; decide)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact (List.toFinset_card_le _).trans (by decide)
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact (List.toFinset_card_le _).trans (by decide)
        · rw [List.mem_singleton.1 hc]
          exact (List.toFinset_card_le _).trans (by decide)

private theorem ord_elim_level {n m : ℕ} (hm : m < n)
    {ls : List (Clause (Fin n × Fin n))} (hls : (ordering n).IsProof ls)
    (hprev : ∀ j : Fin n, j.val ≤ m → ∃ c ∈ ls, IsOrdPred (m + 1) j c) :
    ∃ ext : List (Clause (Fin n × Fin n)),
      (ordering n).IsProof (ext ++ ls) ∧ ext.length ≤ m * (2 * m + 1) ∧
      (∀ c ∈ ext, c.width ≤ max 3 (n - 1)) ∧
      ∀ j : Fin n, j.val < m → ∃ c ∈ ext ++ ls, IsOrdPred m j c := by
  obtain ⟨ce, hce_mem, hce⟩ := hprev ⟨m, hm⟩ le_rfl
  suffices ∀ r ≤ m, ∃ ext : List (Clause (Fin n × Fin n)),
      (ordering n).IsProof (ext ++ ls) ∧ ext.length ≤ r * (2 * m + 1) ∧
      (∀ c ∈ ext, c.width ≤ max 3 (n - 1)) ∧
      ∀ j : Fin n, j.val < r → ∃ c ∈ ext ++ ls, IsOrdPred m j c from
    this m le_rfl
  intro r hr
  induction r with
  | zero => exact ⟨[], hls, Nat.zero_le _, by simp, fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨ext₁, hp₁, hlen₁, hw₁, hcov₁⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, by omega⟩
    obtain ⟨cj, hcj_mem, hcj⟩ := hprev j₀ (by dsimp only [j₀]; omega)
    obtain ⟨ext₂, hp₂, hlen₂, hw₂, c', hc'_mem, hc'⟩ :=
      ord_elim_one hp₁ hm (by dsimp only [j₀]; omega)
        (List.mem_append_right _ hce_mem) hce (List.mem_append_right _ hcj_mem) hcj
    refine ⟨ext₂ ++ ext₁, by simpa only [List.append_assoc] using hp₂,
      by rw [List.length_append, Nat.succ_mul]; omega,
      fun c hc => (List.mem_append.1 hc).elim (hw₂ c) (hw₁ c), fun j hj => ?_⟩
    by_cases hjr : j.val < r
    · obtain ⟨c, hc_mem, hc⟩ := hcov₁ j hjr
      exact ⟨c, by rw [List.append_assoc]; exact List.mem_append_right _ hc_mem, hc⟩
    · have hjeq : j = j₀ := Fin.ext (by dsimp only [j₀]; omega)
      exact ⟨c', by simpa only [List.append_assoc] using hc'_mem, hjeq ▸ hc'⟩

private theorem ord_elim_all {n : ℕ} :
    ∀ k : ℕ, k + 1 ≤ n → ∀ {ls : List (Clause (Fin n × Fin n))},
      (ordering n).IsProof ls →
      (∀ j : Fin n, j.val < k + 1 → ∃ c ∈ ls, IsOrdPred (k + 1) j c) →
      ∃ ext : List (Clause (Fin n × Fin n)),
        (ordering n).IsProof (ext ++ ls) ∧ [] ∈ ext ++ ls ∧
        ext.length ≤ ordElimCost k ∧ ∀ c ∈ ext, c.width ≤ max 3 (n - 1) := by
  intro k
  induction k with
  | zero =>
    intro hkn ls hls hprev
    obtain ⟨c, hc_mem, hc⟩ := hprev ⟨0, hkn⟩ (by simp)
    have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
      obtain ⟨i, hi1, hi0, -⟩ := hc l hl
      exact hi0 (Fin.ext (by dsimp only; omega))
    exact ⟨[], hls, hnil ▸ hc_mem, le_rfl, by simp⟩
  | succ k ih =>
    intro hkn ls hls hprev
    obtain ⟨ext₁, hp₁, hlen₁, hw₁, hcov₁⟩ :=
      ord_elim_level (by omega) hls (fun j hj => hprev j (by omega))
    obtain ⟨ext₂, hp₂, hnil₂, hlen₂, hw₂⟩ := ih (by omega) hp₁ hcov₁
    refine ⟨ext₂ ++ ext₁, by simpa only [List.append_assoc] using hp₂,
      by simpa only [List.append_assoc] using hnil₂,
      by rw [List.length_append, ordElimCost]; omega,
      fun c hc => (List.mem_append.1 hc).elim (hw₂ c) (hw₁ c)⟩

private theorem ordering_refute_size_width {n : ℕ} (hn : 1 ≤ n) :
    ∃ ls : List (Clause (Fin n × Fin n)),
      (ordering n).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ n ^ 3 ∧
      ∀ c ∈ ls, c.width ≤ (if n = 1 then 0 else if n = 2 then 2 else max 3 (n - 1)) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have hnil : ([] : Clause (Fin 1 × Fin 1)) ∈ ordering 1 := mem_ordering.2 (Or.inl ⟨0, rfl⟩)
    exact ⟨[[]], IsProof.nil.mem hnil, List.mem_cons_self, by decide, fun c hc => by
      rw [List.mem_singleton.1 hc]; simp⟩
  · rcases eq_or_ne n 2 with rfl | hn2
    · simpa only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using ordering_refute_two
    · simp only [hn1, hn2, ↓reduceIte]
      let init : List (Clause (Fin n × Fin n)) := (List.finRange n).map (orderingNoMinClause n)
      have hinit_p : (ordering n).IsProof init := by
        suffices ∀ (xs : List (Fin n)), (ordering n).IsProof (xs.map (orderingNoMinClause n)) from
          this (List.finRange n)
        intro xs
        induction xs with
        | nil => exact .nil
        | cons j xs ih => exact ih.mem (mem_ordering.2 (Or.inl ⟨j, rfl⟩))
      have hinit_w : ∀ c ∈ init, c.width ≤ max 3 (n - 1) := by
        intro c hc
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
        let S : Finset (Literal (Fin n × Fin n)) :=
          (Finset.univ.erase j).image (fun i => ((i, j), true))
        refine ((width_le_of_subset_finset (S := S) fun l hl => ?_).trans ?_).trans
          (le_max_right 3 (n - 1))
        · simp only [orderingNoMinClause, List.mem_map, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq] at hl
          obtain ⟨i, hij, rfl⟩ := hl
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
        · exact Finset.card_image_le.trans_eq (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin])
      have hcov_init : ∀ j : Fin n, j.val < (n - 1) + 1 →
          ∃ c ∈ init, IsOrdPred ((n - 1) + 1) j c := fun j _ =>
        ⟨orderingNoMinClause n j, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩, fun l hl => by
          simp only [orderingNoMinClause, List.mem_map, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq] at hl
          obtain ⟨i, hij, rfl⟩ := hl
          exact ⟨i, by omega, hij, rfl⟩⟩
      obtain ⟨ext, hp, hnil, hlen, hw_ext⟩ := ord_elim_all (n - 1) (by omega) hinit_p hcov_init
      refine ⟨ext ++ init, hp, hnil, ?_,
        fun c hc => (List.mem_append.1 hc).elim (hw_ext c) (hinit_w c)⟩
      have hcube := ordElimCost_add_le_cube (n - 1)
      have hkn : (n - 1) + 1 = n := by omega
      rw [hkn] at hcube
      have hinit_len : init.length = n := by simp [init]
      rw [List.length_append, hinit_len]
      omega

private theorem three_le_of_refutableInWidth_ordering {n w : ℕ} (hn3 : 3 ≤ n)
    (hw : (ordering n).RefutableInWidth w) : 3 ≤ w := by
  by_contra hlt
  let σ : Fin n × Fin n → Bool := fun p => decide ((p.1.val + 1) % n = p.2.val)
  refine not_refutableInWidth_of_eval_narrow (σ := σ) (fun c hc hcw => ?_)
    (hw.mono (show w ≤ 2 by omega))
  rcases mem_ordering.1 hc with ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩
  · rw [eval_orderingNoMinClause]
    let i : Fin n := ⟨(j.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hival : i.val = if j.val = 0 then n - 1 else j.val - 1 := by
      dsimp only [i]
      split_ifs with hj0
      · rw [hj0, Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [show j.val + n - 1 = (j.val - 1) + n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    refine ⟨i, fun heq => by have := congrArg Fin.val heq; split_ifs at hival <;> omega, ?_⟩
    simp only [σ, decide_eq_true_eq, hival]
    split_ifs with hj0
    · rw [hj0, show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
  · rw [eval_orderingAsymClause]
    by_contra hboth
    have h1 : (i.val + 1) % n = j.val := by
      cases hs : σ (i, j)
      · exact absurd (Or.inl hs) hboth
      · exact of_decide_eq_true hs
    have h2 : (j.val + 1) % n = i.val := by
      cases hs : σ (j, i)
      · exact absurd (Or.inr hs) hboth
      · exact of_decide_eq_true hs
    by_cases hi_last : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi_last] at h1
      by_cases hj_last : j.val + 1 < n
      · rw [Nat.mod_eq_of_lt hj_last] at h2
        omega
      · rw [show j.val + 1 = n by omega, Nat.mod_self] at h2
        omega
    · rw [show i.val + 1 = n by omega, Nat.mod_self] at h1
      rw [← h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h2
      omega
  · exfalso
    have h12 : ((i, j), false) ≠ ((j, k), false) := fun h =>
      hij (Prod.mk.inj (Prod.mk.inj h).1).1
    have h13 : ((i, j), false) ≠ ((i, k), true) := by simp
    have h23 : ((j, k), false) ≠ ((i, k), true) := by simp
    have hcard : 2 < (orderingTransClause i j k).width :=
      Finset.two_lt_card.2 ⟨((i, j), false), by simp [orderingTransClause],
        ((j, k), false), by simp [orderingTransClause],
        ((i, k), true), by simp [orderingTransClause], h12, h13, h23⟩
    omega

/-- **Stålmarck (1996) / Bonet–Galesi (2001) Exact Width and Polynomial `CDCL` on `ordering n`.** -/
theorem refutableInWidth_ordering_iff_and_cdcl {n w : ℕ} (hn : 1 ≤ n) :
    ((CNF.ordering n).RefutableInWidth w ↔
      (if n = 1 then 0 else if n = 2 then 2 else max 3 (n - 1)) ≤ w) ∧
    (CNF.ordering n).CDCLRefutableInSteps ((n ^ 2 + 2) * (n + 1) ^ 4) := by
  obtain ⟨ls_ord, hp_ord, hnil_ord, hlen_ord, hw_ord⟩ := ordering_refute_size_width hn
  refine ⟨⟨fun hw => ?_, fun hw => RefutableInWidth.mono ⟨ls_ord, hp_ord, hnil_ord, hw_ord⟩ hw⟩, ?_⟩
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · rcases eq_or_ne n 2 with rfl | hn2
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        by_contra hlt
        refine not_refutableInWidth_of_eval_narrow (σ := fun _ => true) (fun c hc hcw => ?_)
          (hw.mono (show w ≤ 1 by omega))
        rcases mem_ordering.1 hc with ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, -⟩
        · rw [eval_orderingNoMinClause]
          exact ⟨if j = 0 then 1 else 0, by revert j; decide, rfl⟩
        · exfalso
          have hne : ((i, j), false) ≠ ((j, i), false) := fun h =>
            hij.ne (Prod.mk.inj (Prod.mk.inj h).1).1
          have hcard : 1 < (orderingAsymClause i j).width :=
            Finset.one_lt_card.2 ⟨((i, j), false), by simp [orderingAsymClause],
              ((j, i), false), by simp [orderingAsymClause], hne⟩
          omega
        · exfalso
          have hfalse : ¬ (i ≠ j ∧ j ≠ k ∧ i ≠ k) := by revert i j k; decide
          exact hfalse ⟨hij, hjk, hik⟩
      · have hn3 : 3 ≤ n := by omega
        simp only [hn1, hn2, ↓reduceIte]
        have hnm1 : n - 1 ≤ w := by
          by_contra hlt
          have heq_n : n = (n - 2) + 2 := by omega
          have hw' : (ordering ((n - 2) + 2)).RefutableInWidth (n - 2) := by
            rw [← heq_n]
            exact hw.mono (by omega)
          exact (wideOrderingStrategy (n - 2)).not_refutableInWidth hw'
        exact max_le (three_le_of_refutableInWidth_ordering hn3 hw) hnm1
  · have hw_le_n : ∀ c ∈ ls_ord, c.width ≤ n := fun c hc => by
      have hc_w := hw_ord c hc
      split_ifs at hc_w <;> omega
    obtain ⟨ms, S, hmtr, hnilS, hms_len⟩ := hp_ord.cdclRefutableInSteps_of_width_le hnil_ord hw_le_n
    refine ⟨ms, S, hmtr, hnilS, hms_len.trans ?_⟩
    have hvars : (ordering n).vars.toFinset.card ≤ n ^ 2 :=
      (Finset.card_le_univ (ordering n).vars.toFinset).trans_eq (by simp [← sq])
    have hlen_le : ls_ord.length ≤ (n + 1) ^ 3 :=
      hlen_ord.trans (Nat.pow_le_pow_left (Nat.le_succ n) 3)
    have h1 : ((ordering n).vars.toFinset.card + 2) * (n + 1) ≤ (n ^ 2 + 2) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (Nat.add_le_add_right hvars 2)
    calc ((ordering n).vars.toFinset.card + 2) * (n + 1) * ls_ord.length
        ≤ (n ^ 2 + 2) * (n + 1) * (n + 1) ^ 3 := Nat.mul_le_mul h1 hlen_le
      _ = (n ^ 2 + 2) * (n + 1) ^ 4 := by ring

/-! #### 3.4 Odd-Set Counting Principle `Count₂(2 k + 1)` -/

private def countIncidentEdges {m : ℕ} (u : Fin m) : Finset (CountEdge m) :=
  (Finset.univ.erase u).attach.image fun v =>
    countEdgeOfNe u v.val (Finset.ne_of_mem_erase v.property).symm

private theorem card_countIncidentEdges {m : ℕ} (u : Fin m) :
    (countIncidentEdges u).card = m - 1 := by
  have hinj : Function.Injective (fun v : {v : Fin m // v ∈ Finset.univ.erase u} =>
      countEdgeOfNe u v.val (Finset.ne_of_mem_erase v.property).symm) := by
    intro v₁ v₂ h
    rw [countEdgeOfNe_eq_iff] at h
    rcases h with ⟨-, hv⟩ | ⟨huv₂, -⟩
    · exact Subtype.ext hv
    · exact absurd huv₂.symm (Finset.ne_of_mem_erase v₂.property)
  rw [countIncidentEdges, Finset.card_image_of_injective _ hinj, Finset.card_attach,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

private theorem mem_atLeastOneClause_of_mem_incidentEdges {m : ℕ} {u : Fin m} {e : CountEdge m}
    (he : e ∈ countIncidentEdges u) : (e, true) ∈ atLeastOneClause u := by
  obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.1 he
  have huv : u ≠ v := (Finset.mem_erase.1 hv).1.symm
  simp only [atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and]
  exact ⟨v, by simp [huv]⟩

private theorem not_falsifies_atLeastOne_of_true_mem {k : ℕ} {τ : CountEdge (2 * k + 1) → Bool}
    {d : Finset (CountEdge (2 * k + 1))} (hd : d.card ≤ 2 * k) {et : CountEdge (2 * k + 1)}
    (het_d : et ∈ d) (het_true : τ et = true) (u : Fin (2 * k + 1)) :
    ¬ Falsifies τ d (atLeastOneClause u) := by
  intro hf
  have hsub : countIncidentEdges u ⊆ d := fun e he =>
    (hf _ (mem_atLeastOneClause_of_mem_incidentEdges he)).1
  have heq_set : countIncidentEdges u = d :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_countIncidentEdges]; omega)
  exact (hf _ (mem_atLeastOneClause_of_mem_incidentEdges (heq_set ▸ het_d))).2 het_true

private theorem not_falsifies_atMostOne_of_card_true_le_one {m : ℕ} {σ : CountEdge m → Bool}
    {d : Finset (CountEdge m)} (htrue : (d.filter fun e => σ e = true).card ≤ 1)
    {u v w : Fin m} (hvw : v < w) (huv : u ≠ v) (huw : u ≠ w) :
    ¬ Falsifies σ d (atMostOneClause u v w huv huw) := by
  intro hf
  let e₁ := countEdgeOfNe u v huv
  let e₂ := countEdgeOfNe u w huw
  have h₁ := hf (e₁, false) List.mem_cons_self
  have h₂ := hf (e₂, false) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hne : e₁ ≠ e₂ := fun heq => by
    rw [countEdgeOfNe_eq_iff] at heq
    rcases heq with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hvw.ne rfl
    · exact huw rfl
  have hpair : ({e₁, e₂} : Finset (CountEdge m)) ⊆ d.filter (fun e => σ e = true) := fun x hx =>
    (Finset.mem_insert.1 hx).elim
      (fun h => h ▸ Finset.mem_filter.2 ⟨h₁.1, Bool.eq_true_of_not_eq_false h₁.2⟩)
      (fun h => (Finset.mem_singleton.1 h) ▸
        Finset.mem_filter.2 ⟨h₂.1, Bool.eq_true_of_not_eq_false h₂.2⟩)
  have hcard_pair : ({e₁, e₂} : Finset (CountEdge m)).card = 2 := Finset.card_pair hne
  have hle := (Finset.card_le_card hpair).trans htrue
  omega

/-- Existence of a winning `2 k`-pebble existential Duplicator strategy on `CNF.countTwo (2 k + 1)`
for every `k ≥ 1`. -/
theorem nonempty_duplicatorStrategy_countTwo (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (DuplicatorStrategy (CNF.countTwo (2 * k + 1)) (2 * k)) := by
  let m := 2 * k + 1
  refine ⟨{
    Mem := fun σ d =>
      d.card ≤ 2 * k ∧ (d.filter fun e => σ e = true).card ≤ 1 ∧
      ∀ u : Fin m, ¬ Falsifies σ d (atLeastOneClause u)
    nonempty := by
      refine ⟨fun _ => false, ∅, Nat.zero_le _, by simp, fun u hf => ?_⟩
      obtain ⟨v, huv⟩ : ∃ v : Fin m, u ≠ v := by
        by_cases hu0 : u.val = 0
        · exact ⟨⟨1, by dsimp only [m]; omega⟩, fun h => by
            have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
        · exact ⟨⟨0, by dsimp only [m]; omega⟩, fun h => by
            have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
      have hmem : (countEdgeOfNe u v huv, true) ∈ atLeastOneClause u := by
        simp only [atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨v, by simp [huv]⟩
      exact Finset.notMem_empty _ (hf _ hmem).1
    card_le := fun h => h.1
    restrict := fun ⟨hcard, htrue, hnf⟩ hed =>
      ⟨(Finset.card_le_card hed).trans hcard,
        (Finset.card_le_card (Finset.filter_subset_filter _ hed)).trans htrue,
        fun u hfe => hnf u fun l hl => ⟨hed (hfe l hl).1, (hfe l hl).2⟩⟩
    extend := by
      rintro σ d ⟨hcard, htrue, hnf⟩ hd e₀
      by_cases he₀ : e₀ ∈ d
      · exact ⟨σ, fun _ _ => rfl, by rw [Finset.insert_eq_of_mem he₀]; exact ⟨hcard, htrue, hnf⟩⟩
      · have hcard' : (insert e₀ d).card ≤ 2 * k := (Finset.card_insert_le e₀ d).trans hd
        rcases (d.filter fun e => σ e = true).eq_empty_or_nonempty with hall_false | ⟨et, het⟩
        · let τ := Function.update σ e₀ true
          have hag : ∀ x ∈ d, τ x = σ x := fun x hx =>
            Function.update_of_ne (fun h : x = e₀ => he₀ (h ▸ hx)) _ _
          refine ⟨τ, hag, hcard', ?_,
            not_falsifies_atLeastOne_of_true_mem hcard' (Finset.mem_insert_self e₀ d) (by simp [τ])⟩
          have hfilt : (insert e₀ d).filter (fun e => τ e = true) = {e₀} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨?_, fun h => by subst h; exact ⟨Or.inl rfl, by simp [τ]⟩⟩
            rintro ⟨rfl | hxd, hτx⟩
            · rfl
            · have hmem_f : x ∈ d.filter (fun e => σ e = true) :=
                Finset.mem_filter.2 ⟨hxd, (hag x hxd) ▸ hτx⟩
              rw [hall_false] at hmem_f
              exact absurd hmem_f (Finset.notMem_empty _)
          rw [hfilt, Finset.card_singleton]
        · let τ := Function.update σ e₀ false
          have hag : ∀ x ∈ d, τ x = σ x := fun x hx =>
            Function.update_of_ne (fun h : x = e₀ => he₀ (h ▸ hx)) _ _
          obtain ⟨het_d, het_true⟩ := Finset.mem_filter.1 het
          refine ⟨τ, hag, hcard', ?_,
            not_falsifies_atLeastOne_of_true_mem hcard' (Finset.mem_insert_of_mem het_d)
              (by rw [hag et het_d, het_true])⟩
          have hfilt : (insert e₀ d).filter (fun e => τ e = true) =
              d.filter (fun e => σ e = true) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxd, hτx⟩
              · simp [τ] at hτx
              · exact ⟨hxd, (hag x hxd) ▸ hτx⟩
            · rintro ⟨hxd, hσx⟩
              exact ⟨Or.inr hxd, by rw [hag x hxd, hσx]⟩
          rwa [hfilt]
    not_falsifies := by
      rintro σ d ⟨-, htrue, hnf⟩ c hc
      rcases mem_countTwo.1 hc with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
      · exact hnf u
      · exact not_falsifies_atMostOne_of_card_true_le_one htrue hvw huv huw
  }⟩

private theorem exists_atMostOne_mem_countTwo {m : ℕ} {a b u : Fin m}
    (hab : a ≠ b) (hua : u ≠ a) (hbu : b ≠ u) :
    ∃ ax ∈ countTwo m, ax.width ≤ 2 ∧ (countEdgeOfNe u a hua, false) ∈ ax ∧
      ∀ l ∈ ax, l ≠ (countEdgeOfNe u a hua, false) → l = (countEdgeOfNe a b hab, false) := by
  have hau : a ≠ u := hua.symm
  have hcomm : countEdgeOfNe a u hau = countEdgeOfNe u a hua := countEdgeOfNe_comm hau
  rcases lt_or_gt_of_ne hbu with hlt | hgt
  · refine ⟨atMostOneClause a b u hab hau,
      mem_countTwo.2 (Or.inr ⟨a, b, u, hlt, hab, hau, rfl⟩),
      (List.toFinset_card_le _).trans (by simp [atMostOneClause]),
      by simp [atMostOneClause, hcomm], fun l hl hne => ?_⟩
    simp only [atMostOneClause, hcomm, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rfl
    · exact absurd rfl hne
  · refine ⟨atMostOneClause a u b hau hab,
      mem_countTwo.2 (Or.inr ⟨a, u, b, hgt, hau, hab, rfl⟩),
      (List.toFinset_card_le _).trans (by simp [atMostOneClause]),
      by simp [atMostOneClause, hcomm], fun l hl hne => ?_⟩
    simp only [atMostOneClause, hcomm, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact absurd rfl hne
    · rfl

private def edgeVerts {m : ℕ} (M : List (CountEdge m)) : List (Fin m) :=
  M.flatMap fun e => [e.fst, e.snd]

private theorem length_edgeVerts {m : ℕ} (M : List (CountEdge m)) :
    (edgeVerts M).length = 2 * M.length := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons] at ih ⊢
    omega

private theorem countTwo_width_le_of_avoid {k : ℕ} {u : Fin (2 * k + 1)}
    {avoid : List (Fin (2 * k + 1))} {negE : List (CountEdge (2 * k + 1))}
    {c : Clause (CountEdge (2 * k + 1))}
    (hav_nd : avoid.Nodup) (hu_av : u ∉ avoid) (hneg_le : negE.length ≤ avoid.length)
    (hprop : ∀ l ∈ c,
      (∃ (v : Fin (2 * k + 1)) (huv : u ≠ v),
        v ∉ avoid ∧ l = (countEdgeOfNe u v huv, true)) ∨
      l ∈ negE.map (fun e => (e, false))) :
    c.width ≤ 2 * k := by
  let S₁ : Finset (Literal (CountEdge (2 * k + 1))) :=
    ((Finset.univ.erase u) \ avoid.toFinset).attach.image
      (fun v => (countEdgeOfNe u v.val
        (Finset.ne_of_mem_erase (Finset.mem_sdiff.1 v.property).1).symm, true))
  let S₂ : Finset (Literal (CountEdge (2 * k + 1))) := (negE.map (fun e => (e, false))).toFinset
  refine (width_le_of_subset_finset (S := S₁ ∪ S₂) fun l hl => ?_).trans ?_
  · rcases hprop l hl with ⟨v, huv, hv_not, rfl⟩ | hneg
    · have hv_mem : v ∈ (Finset.univ.erase u) \ avoid.toFinset :=
        Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩,
          by simpa using hv_not⟩
      exact Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, hv_mem⟩))
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 hneg)
  · have hc₁ : S₁.card ≤ ((Finset.univ.erase u) \ avoid.toFinset).card :=
      Finset.card_image_le.trans_eq Finset.card_attach
    have hc₂ : S₂.card ≤ negE.length := (List.toFinset_card_le _).trans_eq (List.length_map _)
    have hav_sub : avoid.toFinset ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.2 ⟨fun hxu => hu_av (hxu ▸ List.mem_toFinset.1 hx), Finset.mem_univ x⟩
    have hcard_av : avoid.toFinset.card = avoid.length := List.toFinset_card_of_nodup hav_nd
    have hcompl : ((Finset.univ.erase u) \ avoid.toFinset).card + avoid.toFinset.card = 2 * k := by
      finset_card
    have hunion := Finset.card_union_le S₁ S₂
    omega

private theorem countTwo_elim_endpoint {k : ℕ} (hk : 1 ≤ k) {u : Fin (2 * k + 1)}
    {p : CountEdge (2 * k + 1)} {pre : List (CountEdge (2 * k + 1))}
    {ls_in : List (Clause (CountEdge (2 * k + 1)))} {d_in : Clause (CountEdge (2 * k + 1))}
    (av_in : List (Fin (2 * k + 1))) (neg_in : List (CountEdge (2 * k + 1)))
    {a b : Fin (2 * k + 1)} (hab' : a ≠ b) (hua' : u ≠ a) (hbu' : b ≠ u)
    (hp_ab : countEdgeOfNe a b hab' = p)
    (hp_in : (countTwo (2 * k + 1)).IsProof ls_in) (hw_in : ∀ c ∈ ls_in, c.width ≤ 2 * k)
    (hd_in : d_in ∈ ls_in)
    (hd_prop : ∀ l ∈ d_in,
      (∃ (v : Fin (2 * k + 1)) (huv : u ≠ v), v ∉ av_in ∧ l = (countEdgeOfNe u v huv, true)) ∨
      l ∈ neg_in.map (fun e => (e, false)))
    (hnd_av : (a :: av_in).Nodup) (hu_av : u ∉ a :: av_in)
    (hlen_av : (p :: pre).length ≤ (a :: av_in).length)
    (hneg_sub : ∀ e ∈ neg_in, e ∈ p :: pre) :
    ∃ ls_out : List (Clause (CountEdge (2 * k + 1))),
      (countTwo (2 * k + 1)).IsProof ls_out ∧ (∀ c ∈ ls_out, c.width ≤ 2 * k) ∧
      ∃ d_out ∈ ls_out, ∀ l ∈ d_out,
        (∃ (v : Fin (2 * k + 1)) (huv : u ≠ v),
          v ∉ a :: av_in ∧ l = (countEdgeOfNe u v huv, true)) ∨
        l ∈ (p :: pre).map (fun e => (e, false)) := by
  by_cases hmem_a : (countEdgeOfNe u a hua', true) ∈ d_in
  · obtain ⟨ax, hax_in, hax_w, hax_neg, hax_other⟩ := exists_atMostOne_mem_countTwo hab' hua' hbu'
    rw [hp_ab] at hax_other
    let d_out := d_in.resolvent ax (countEdgeOfNe u a hua')
    have hd_out_prop : ∀ l ∈ d_out,
        (∃ (v : Fin (2 * k + 1)) (huv : u ≠ v),
          v ∉ a :: av_in ∧ l = (countEdgeOfNe u v huv, true)) ∨
        l ∈ (p :: pre).map (fun e => (e, false)) := by
      intro l hl
      rcases Clause.mem_resolvent.1 hl with ⟨hld, hne⟩ | ⟨hlax, hne⟩
      · rcases hd_prop l hld with ⟨v, huv, hvpre, rfl⟩ | hneg
        · have hva : v ≠ a := fun heq => hne (by subst heq; rfl)
          exact Or.inl ⟨v, huv, List.not_mem_cons_of_ne_of_not_mem hva hvpre, rfl⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hneg
          exact Or.inr (List.mem_map_of_mem (hneg_sub q hq))
      · rw [hax_other l hlax hne]
        exact Or.inr List.mem_cons_self
    have hd_out_w : d_out.width ≤ 2 * k :=
      countTwo_width_le_of_avoid hnd_av hu_av hlen_av hd_out_prop
    refine ⟨d_out :: ax :: ls_in,
      (hp_in.mem hax_in).resolvent _ (List.mem_cons_of_mem _ hd_in) List.mem_cons_self
        hmem_a hax_neg,
      fun c hc => (List.mem_cons.1 hc).elim (· ▸ hd_out_w) fun hc' =>
        (List.mem_cons.1 hc').elim (· ▸ hax_w.trans (by omega)) (hw_in c),
      d_out, List.mem_cons_self, hd_out_prop⟩
  · refine ⟨ls_in, hp_in, hw_in, d_in, hd_in, fun l hl => ?_⟩
    rcases hd_prop l hl with ⟨v, huv, hvpre, rfl⟩ | hneg
    · have hva : v ≠ a := fun heq => hmem_a (by subst heq; exact hl)
      exact Or.inl ⟨v, huv, List.not_mem_cons_of_ne_of_not_mem hva hvpre, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hneg
      exact Or.inr (List.mem_map_of_mem (hneg_sub q hq))

private theorem countTwo_elim_matched {k : ℕ} (hk : 1 ≤ k)
    {M : List (CountEdge (2 * k + 1))} (hnd : (edgeVerts M).Nodup)
    {u : Fin (2 * k + 1)} (hu : u ∉ edgeVerts M) :
    ∃ ls : List (Clause (CountEdge (2 * k + 1))),
      (countTwo (2 * k + 1)).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ 2 * k) ∧
      ∃ d ∈ ls, ∀ l ∈ d,
        (∃ (v : Fin (2 * k + 1)) (huv : u ≠ v),
          v ∉ edgeVerts M ∧ l = (countEdgeOfNe u v huv, true)) ∨
        l ∈ M.map (fun e => (e, false)) := by
  let m := 2 * k + 1
  suffices ∀ (sub : List (CountEdge m)),
      (∀ p ∈ sub, p ∈ M) → (edgeVerts sub).Nodup →
      ∃ ls : List (Clause (CountEdge m)),
        (countTwo m).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ 2 * k) ∧
        ∃ d ∈ ls, ∀ l ∈ d,
          (∃ (v : Fin m) (huv : u ≠ v), v ∉ edgeVerts sub ∧ l = (countEdgeOfNe u v huv, true)) ∨
          l ∈ sub.map (fun e => (e, false)) from
    this M (fun _ h => h) hnd
  intro sub hsubM hnd_sub
  induction sub with
  | nil =>
    refine ⟨[atLeastOneClause u], IsProof.nil.mem (mem_countTwo.2 (Or.inl ⟨u, rfl⟩)), ?_,
      atLeastOneClause u, List.mem_cons_self, fun l hl => ?_⟩
    · intro c hc
      rw [List.mem_singleton.1 hc]
      refine (width_le_of_subset_finset
        (S := (countIncidentEdges u).image (fun e => (e, true))) fun l hl => ?_).trans ?_
      · simp only [atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and] at hl
        obtain ⟨v, hv⟩ := hl
        split_ifs at hv with huv
        rcases Option.some.inj hv with rfl
        have hvu : v ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, hvu⟩))
      · refine Finset.card_image_le.trans ?_
        rw [card_countIncidentEdges]
        omega
    · simp only [atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and] at hl
      obtain ⟨v, hv⟩ := hl
      split_ifs at hv with huv
      rcases Option.some.inj hv with rfl
      exact Or.inl ⟨v, huv, List.not_mem_nil, rfl⟩
  | cons p pre ih =>
    have hnd_flat : (p.fst :: p.snd :: edgeVerts pre).Nodup := hnd_sub
    rw [List.nodup_cons, List.nodup_cons] at hnd_flat
    obtain ⟨ls₀, hp₀, hw₀, d₀, hd₀_mem, hd₀⟩ :=
      ih (fun q hq => hsubM q (List.mem_cons_of_mem _ hq)) hnd_flat.2.2
    have hp_in_M : p ∈ M := hsubM p List.mem_cons_self
    have hua : u ≠ p.fst := fun h =>
      hu (h ▸ List.mem_flatMap.2 ⟨p, hp_in_M, List.mem_cons_self⟩)
    have hub : u ≠ p.snd := fun h =>
      hu (h ▸ List.mem_flatMap.2 ⟨p, hp_in_M, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hab : p.fst ≠ p.snd := p.property.ne
    have hu_not_pre : u ∉ edgeVerts pre := fun h => by
      obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 h
      exact hu (List.mem_flatMap.2 ⟨q, hsubM q (List.mem_cons_of_mem _ hq), hx⟩)
    have hlen_pre := length_edgeVerts pre
    obtain ⟨ls₁, hp₁, hw₁, d₁, hd₁_mem, hd₁⟩ :=
      countTwo_elim_endpoint hk (edgeVerts pre) pre hab hua hub.symm (countEdgeOfNe_edge p)
        hp₀ hw₀ hd₀_mem hd₀
        (List.nodup_cons.2 ⟨fun h => hnd_flat.1 (List.mem_cons_of_mem _ h), hnd_flat.2.2⟩)
        (by simp [hua, hu_not_pre]) (by simp only [List.length_cons, hlen_pre]; omega)
        (fun q hq => List.mem_cons_of_mem _ hq)
    have hnd_ba : (p.snd :: p.fst :: edgeVerts pre).Nodup :=
      List.nodup_cons.2 ⟨fun h => (List.mem_cons.1 h).elim (fun hba => hab hba.symm) hnd_flat.2.1,
        List.nodup_cons.2 ⟨fun h => hnd_flat.1 (List.mem_cons_of_mem _ h), hnd_flat.2.2⟩⟩
    obtain ⟨ls₂, hp₂, hw₂, d₂, hd₂_mem, hd₂⟩ :=
      countTwo_elim_endpoint hk (p.fst :: edgeVerts pre) (p :: pre) hab.symm hub hua.symm
        ((countEdgeOfNe_comm hab).symm.trans (countEdgeOfNe_edge p)) hp₁ hw₁ hd₁_mem hd₁
        hnd_ba (by simp [hub, hua, hu_not_pre]) (by simp only [List.length_cons, hlen_pre]; omega)
        (fun _ h => h)
    refine ⟨ls₂, hp₂, hw₂, d₂, hd₂_mem, fun l hl => ?_⟩
    rcases hd₂ l hl with ⟨v, huv, hvpre, rfl⟩ | hneg
    · refine Or.inl ⟨v, huv, ?_, rfl⟩
      simp only [edgeVerts, List.flatMap_cons, List.cons_append, List.nil_append,
        List.mem_cons, not_or] at hvpre ⊢
      exact ⟨hvpre.2.1, hvpre.1, hvpre.2.2⟩
    · exact Or.inr hneg

private theorem countTwo_full_matching_refute {k : ℕ} (hk : 1 ≤ k)
    {M : List (CountEdge (2 * k + 1))} (hM_eq : M.length = k) (hnd : (edgeVerts M).Nodup) :
    ∃ ls : List (Clause (CountEdge (2 * k + 1))),
      (countTwo (2 * k + 1)).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ 2 * k) ∧
      ∃ c ∈ ls, ∀ l ∈ c, l ∈ M.map (fun e => (e, false)) := by
  let m := 2 * k + 1
  obtain ⟨u, hu⟩ := exists_fin_not_mem (xs := edgeVerts M) (by rw [length_edgeVerts]; omega)
  obtain ⟨ls, hp, hw, d, hd_mem, hd⟩ := countTwo_elim_matched hk hnd hu
  have hall_other : ∀ v : Fin m, u ≠ v → v ∈ edgeVerts M := by
    have hsub : (edgeVerts M).toFinset ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.2 ⟨fun hxu => hu (hxu ▸ List.mem_toFinset.1 hx), Finset.mem_univ x⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup hnd, length_edgeVerts, hM_eq,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega)
    intro v huv
    exact List.mem_toFinset.1 (heq ▸ Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩)
  refine ⟨ls, hp, hw, d, hd_mem, fun l hl => ?_⟩
  rcases hd l hl with ⟨v, huv, hvnot, -⟩ | hneg
  · exact absurd (hall_other v huv) hvnot
  · exact hneg

private theorem countTwo_matching_refute {k : ℕ} (hk : 1 ≤ k) :
    ∀ rem : ℕ, ∀ M : List (CountEdge (2 * k + 1)),
      k - M.length = rem → (edgeVerts M).Nodup →
      ∃ ls : List (Clause (CountEdge (2 * k + 1))),
        (countTwo (2 * k + 1)).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ 2 * k) ∧
        ∃ c ∈ ls, ∀ l ∈ c, l ∈ M.map (fun e => (e, false)) := by
  let m := 2 * k + 1
  intro rem
  induction rem with
  | zero =>
    intro M hrem hnd
    have hM_le : M.length ≤ k := by
      have hcard := (Finset.card_le_univ (edgeVerts M).toFinset).trans_eq (Fintype.card_fin m)
      rw [List.toFinset_card_of_nodup hnd, length_edgeVerts] at hcard
      dsimp only [m] at hcard
      omega
    exact countTwo_full_matching_refute hk (by omega) hnd
  | succ rem ih =>
    intro M hrem hnd
    have hM_lt : M.length < k := by omega
    obtain ⟨u, hu⟩ := exists_fin_not_mem (xs := edgeVerts M) (by rw [length_edgeVerts]; omega)
    obtain ⟨ls₁, hp₁, hw₁, d₁, hd₁_mem, hd₁⟩ := countTwo_elim_matched hk hnd hu
    let freeVerts : List (Fin m) := (List.finRange m).filter (fun v => v ≠ u ∧ v ∉ edgeVerts M)
    have hfree_mem : ∀ v, v ∈ freeVerts ↔ u ≠ v ∧ v ∉ edgeVerts M := fun v => by
      simp [freeVerts, ne_comm]
    have hFnd : freeVerts.attach.Nodup := ((List.nodup_finRange m).filter _).attach
    let var : {v : Fin m // v ∈ freeVerts} → CountEdge m := fun v =>
      countEdgeOfNe u v.val ((hfree_mem v.val).1 v.property).1
    refine resolve_pos_list_width (var := var) hFnd ?_ ?_ ?_ hp₁ hw₁ hd₁_mem fun l hl => ?_
    · intro a _ b _ heq
      rw [countEdgeOfNe_eq_iff] at heq
      rcases heq with ⟨-, hval⟩ | ⟨hu_eq, -⟩
      · exact Subtype.ext hval
      · exact absurd hu_eq ((hfree_mem b.val).1 b.property).1
    · intro v _
      obtain ⟨huv, hv_free⟩ := (hfree_mem v.val).1 v.property
      have hnd_ext : (edgeVerts (var v :: M)).Nodup := by
        have hv_ends : ((var v).fst = u ∧ (var v).snd = v.val) ∨
            ((var v).fst = v.val ∧ (var v).snd = u) := by
          dsimp only [var, countEdgeOfNe]
          split_ifs <;> simp [CountEdge.fst, CountEdge.snd]
        change ((var v).fst :: (var v).snd :: edgeVerts M).Nodup
        rw [List.nodup_cons, List.nodup_cons]
        rcases hv_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact ⟨List.not_mem_cons_of_ne_of_not_mem huv hu, hv_free, hnd⟩
        · rw [h1, h2]
          exact ⟨List.not_mem_cons_of_ne_of_not_mem huv.symm hv_free, hu, hnd⟩
      obtain ⟨ls_sub, hp_sub, hw_sub, cv, hcv_mem, hcv⟩ :=
        ih (var v :: M) (by simp only [List.length_cons]; omega) hnd_ext
      exact ⟨ls_sub, hp_sub, hw_sub, cv, hcv_mem, fun l hl => List.mem_cons.1 (hcv l hl)⟩
    · intro v tail c hsub hc
      let S₁ : Finset (Literal (CountEdge m)) := tail.toFinset.image (fun w => (var w, true))
      let S₂ : Finset (Literal (CountEdge m)) := (M.map (fun e => (e, false))).toFinset
      refine (width_le_of_subset_finset (S := S₁ ∪ S₂) fun l hl => ?_).trans ?_
      · rcases hc l hl with ⟨w, hwt, rfl⟩ | hneg
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hwt))
        · exact Finset.mem_union_right _ (List.mem_toFinset.2 hneg)
      · let T : Finset (Fin m) := tail.toFinset.image Subtype.val
        have hT_card : T.card = tail.toFinset.card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        have hv_notin : v.val ∉ T := by
          have hnd_vt := List.nodup_cons.1 (hFnd.sublist hsub)
          intro hmem
          obtain ⟨w, hwt, hwv⟩ := Finset.mem_image.1 hmem
          exact hnd_vt.1 ((Subtype.ext hwv) ▸ List.mem_toFinset.1 hwt)
        have hu_notin : u ∉ insert v.val T := by
          simp only [Finset.mem_insert, T, Finset.mem_image, List.mem_toFinset, not_or, not_exists,
            not_and]
          exact ⟨((hfree_mem v.val).1 v.property).1, fun w _ hwu =>
            ((hfree_mem w.val).1 w.property).1 hwu.symm⟩
        have hdisj : Disjoint (insert u (insert v.val T)) (edgeVerts M).toFinset := by
          rw [Finset.disjoint_left]
          intro x hx hMx
          have hMx' := List.mem_toFinset.1 hMx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hu hMx'
          · rcases Finset.mem_insert.1 hx with rfl | hxT
            · exact ((hfree_mem v.val).1 v.property).2 hMx'
            · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hxT
              exact ((hfree_mem w.val).1 w.property).2 hMx'
        have hle_m : T.card + 2 + (edgeVerts M).toFinset.card ≤ 2 * k + 1 := by finset_card
        have hM_card : (edgeVerts M).toFinset.card = 2 * M.length := by
          rw [List.toFinset_card_of_nodup hnd, length_edgeVerts]
        have hc₁ : S₁.card ≤ tail.toFinset.card := Finset.card_image_le
        have hc₂ : S₂.card ≤ M.length := (List.toFinset_card_le _).trans_eq (List.length_map _)
        have hunion := Finset.card_union_le S₁ S₂
        omega
    · rcases hd₁ l hl with ⟨v, huv, hvnot, rfl⟩ | hneg
      · exact Or.inl ⟨⟨v, (hfree_mem v).2 ⟨huv, hvnot⟩⟩, List.mem_attach _ _, rfl⟩
      · exact Or.inr hneg

/-- Exact Resolution width `2 * k` of `CNF.countTwo (2 * k + 1)` and `(2 k + 1)`-pebble failure. -/
theorem refutableInWidth_countTwo_iff {k w : ℕ} :
    ((CNF.countTwo (2 * k + 1)).RefutableInWidth w ↔ 2 * k ≤ w) ∧
      (1 ≤ k → ¬ Nonempty (DuplicatorStrategy (CNF.countTwo (2 * k + 1)) (2 * k + 1))) := by
  have hupper : (countTwo (2 * k + 1)).RefutableInWidth (2 * k) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hnil : ([] : Clause (CountEdge 1)) ∈ countTwo 1 :=
        mem_countTwo.2 (Or.inl ⟨0, rfl⟩)
      exact ⟨[[]], IsProof.nil.mem hnil, List.mem_cons_self, fun c hc => by
        rw [List.mem_singleton.1 hc]; simp⟩
    · obtain ⟨ls, hp, hw, c, hc_mem, hc_nil⟩ :=
        countTwo_matching_refute (Nat.one_le_iff_ne_zero.2 hk0) k [] (Nat.sub_zero k)
          List.nodup_nil
      have hnil : c = [] :=
        List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hc_nil l hl
      exact ⟨ls, hp, hnil ▸ hc_mem, hw⟩
  refine ⟨?_, ?_⟩
  · constructor
    · intro hw
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Nat.zero_le w
      · by_contra hlt
        obtain ⟨S⟩ := nonempty_duplicatorStrategy_countTwo k (Nat.one_le_iff_ne_zero.2 hk0)
        have heq_k : 2 * k = (2 * k - 1) + 1 := by omega
        have hS : DuplicatorStrategy (countTwo (2 * k + 1)) ((2 * k - 1) + 1) := heq_k ▸ S
        exact hS.not_refutableInWidth (hw.mono (by omega))
    · exact hupper.mono
  · rintro _ ⟨S⟩
    exact S.not_refutableInWidth hupper

end CNF

end Cslib.Logic.PL
