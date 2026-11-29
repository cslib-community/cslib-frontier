/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.PCP.TwoProverGame

import CslibFrontier.Computability.PCP.ParallelRepetition.CoordinateModel
import CslibFrontier.Computability.PCP.ParallelRepetition.Embedding
import CslibFrontier.Probability.CorrelatedSampling.Embeddability
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.ProductConditioning
import CslibFrontier.Probability.ProductConditioning.SideInformation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Repetition for Projection Games (Answer-Size Independent)

Proves an answer-size-independent exponential parallel repetition bound for finite two-prover
one-round projection games strictly under standard Lean axioms, extending
`Cslib.PCP.ParallelRepetition`:

- `IsProjectionGame G`: for every question pair `(x, y)` and every answer `a` of the first prover,
  there is at most one answer `b` of the second prover accepted by `G`.
- `proj_exists_winProbOn_insert_le`: for a projection game, conditioning on winning `C` leaves a
  free coordinate `j ∉ C` with `Pr[W_{C ∪ {j}}] ≤ Pr[W_C] (v(G) + (27/√2) √(ln(1/Pr[W_C])/(n-#C)))`
  independently of the answer alphabet sizes `|A|, |B|`.
- `proj_value_pow_le_of_value_le`: for every finite projection game `G` with `G.value ≤ 1 - ε`
  (`0 ≤ ε ≤ 1`), `(G.pow n).value ≤ Real.exp (-(ε ^ 2 * n / 3200))` for every `n : ℕ`.
-/

public section

namespace Cslib.PCP.ParallelRepetition

open Finset
open Cslib.PCP Cslib.PCP.ParallelRepetition
open Cslib.Probability.PMF (pi conditionalSnd sideJoint uniformOfFintype dist_map_le)
open Cslib.Probability.CorrelatedSampling
open scoped ENNReal Cslib.Probability.PMF

/-- A two-prover one-round game `G` is a **projection game** if for every question pair `(x, y)`
and every answer `a` of the first prover, at most one answer `b` of the second prover is
accepted. -/
@[expose] def IsProjectionGame {X Y A B : Type*} (G : TwoProverGame X Y A B) : Prop :=
  ∀ x y a b₁ b₂, G.accepts x y a b₁ → G.accepts x y a b₂ → b₁ = b₂

/-- The `m`-fold parallel repetition of a projection game is a projection game. -/
theorem IsProjectionGame.pow {X Y A B : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y A B} (hG : IsProjectionGame G) (m : ℕ) :
    IsProjectionGame (G.pow m) := by
  intro x y a b₁ b₂ h₁ h₂
  funext i
  exact hG (x i) (y i) (a i) (b₁ i) (b₂ i) (h₁ i) (h₂ i)

section ProjectionEmbedding

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Shared variable `S_j = (X_C, Y_C, halves_{-j}, B_C)` carrying ONLY Bob's answers on `C`. -/
@[ext]
private structure ProjShared (X Y B : Type*) {n : ℕ} (C : Finset (Fin n)) (j : {i // i ∉ C}) where
  questions : C → X × Y
  halves : {i : {i // i ∉ C} // i ≠ j} → X ⊕ Y
  bobAnswers : C → B
  deriving Fintype

/-- Extract `ProjShared` from a sample `ω` using Bob's strategy `hb`. -/
private def projShared {n : ℕ} {C : Finset (Fin n)} (hb : (Fin n → Y) → Fin n → B)
    (j : {i // i ∉ C}) (ω : Sample X Y C) : ProjShared X Y B C j :=
  ⟨fun i => ω.2 i, fun i => reveal (ω.1 i.val) (ω.2 i.val), fun i => hb (Prod.snd ∘ ω.2) i⟩

omit [Fintype X] [Fintype Y] [Fintype B] in
private theorem projShared_update {n : ℕ} {C : Finset (Fin n)} (hb : (Fin n → Y) → Fin n → B)
    (j : {i // i ∉ C}) (d : {i // i ∉ C} → Bool) (b : Bool) (q : Fin n → X × Y) :
    projShared hb j (Function.update d j b, q) = projShared hb j (d, q) := by
  simp only [projShared, ProjShared.mk.injEq, true_and, and_true]
  funext i
  rw [Function.update_of_ne i.property]

/-! ### One-sided revealed variables `T_A` (fixing `X^n` and `Y_C, Y_{d=false}`) and `T_B` -/

/-- One-coordinate Alice-side partial reveal: always reveals `x`, and reveals `y` when
`d = false`. -/
private def revealA (d : Bool) (q : X × Y) : X × Option Y :=
  (q.1, if d then none else some q.2)

/-- One-coordinate Bob-side partial reveal: always reveals `y`, and reveals `x` when `d = true`. -/
private def revealB (d : Bool) (q : X × Y) : Y × Option X :=
  (q.2, if d then some q.1 else none)

private noncomputable def revealLawA (G : TwoProverGame X Y A B) : PMF (X × Option Y) :=
  (uniformOfFintype Bool).bind fun d => G.questions.map (revealA d)

private noncomputable def revealLawB (G : TwoProverGame X Y A B) : PMF (Y × Option X) :=
  (uniformOfFintype Bool).bind fun d => G.questions.map (revealB d)

private noncomputable def pairGivenA (G : TwoProverGame X Y A B) : X × Option Y → PMF (X × Y)
  | (x, none) => pairGiven G (.inl x)
  | (x, some y) => PMF.pure (x, y)

private noncomputable def pairGivenB (G : TwoProverGame X Y A B) : Y × Option X → PMF (X × Y)
  | (y, none) => pairGiven G (.inr y)
  | (y, some x) => PMF.pure (x, y)

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem bind_revealA_pair (G : TwoProverGame X Y A B) :
    ((uniformOfFintype Bool).bind fun d => G.questions.map fun q => (revealA d q, q)) =
      (revealLawA G).bind fun r => (pairGivenA G r).map (r, ·) := by
  have hd (d : Bool) : G.questions.map (fun q => (revealA d q, q)) =
      (G.questions.map (revealA d)).bind fun r => (pairGivenA G r).map (r, ·) := by
    cases d
    · rw [PMF.bind_map]
      simp only [revealA, Bool.false_eq_true, ite_false, pairGivenA, PMF.map, PMF.pure_bind,
        Function.comp_def]
    · have h1 : G.questions.map (revealA true) =
          (G.questions.map Prod.fst).map fun x => (x, none) := by
        rw [PMF.map_comp]; rfl
      rw [h1, PMF.bind_map]
      conv_lhs => rw [← Cslib.Probability.PMF.bind_conditionalSnd G.questions]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, revealA, ite_true, pairGivenA,
        pairGiven]
  simp only [hd, revealLawA, PMF.bind_bind]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem bind_revealB_pair (G : TwoProverGame X Y A B) :
    ((uniformOfFintype Bool).bind fun d => G.questions.map fun q => (revealB d q, q)) =
      (revealLawB G).bind fun r => (pairGivenB G r).map (r, ·) := by
  have hd (d : Bool) : G.questions.map (fun q => (revealB d q, q)) =
      (G.questions.map (revealB d)).bind fun r => (pairGivenB G r).map (r, ·) := by
    cases d
    · have h1 : G.questions.map (revealB false) =
          ((G.questions.map Prod.swap).map Prod.fst).map fun y => (y, none) := by
        rw [PMF.map_comp, PMF.map_comp]; rfl
      rw [h1, PMF.bind_map]
      conv_lhs =>
        rw [← PMF.map_id G.questions, ← Prod.swap_swap_eq, ← PMF.map_comp,
          ← Cslib.Probability.PMF.bind_conditionalSnd (G.questions.map Prod.swap)]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, revealB, Bool.false_eq_true,
        ite_false, pairGivenB, pairGiven, Prod.swap_prod_mk]
    · rw [PMF.bind_map]
      simp only [revealB, ite_true, pairGivenB, PMF.map, PMF.pure_bind, Function.comp_def]
  simp only [hd, revealLawB, PMF.bind_bind]

private structure RevealedA (X Y : Type*) {n : ℕ} (C : Finset (Fin n)) where
  questions : C → X × Y
  free : {i // i ∉ C} → X × Option Y
  deriving Fintype

private structure RevealedB (X Y : Type*) {n : ℕ} (C : Finset (Fin n)) where
  questions : C → X × Y
  free : {i // i ∉ C} → Y × Option X
  deriving Fintype

private def revealedA {n : ℕ} (C : Finset (Fin n)) (ω : Sample X Y C) : RevealedA X Y C :=
  ⟨fun i => ω.2 i, fun i => revealA (ω.1 i) (ω.2 i)⟩

private def revealedB {n : ℕ} (C : Finset (Fin n)) (ω : Sample X Y C) : RevealedB X Y C :=
  ⟨fun i => ω.2 i, fun i => revealB (ω.1 i) (ω.2 i)⟩

private def RevealedA.bit {n : ℕ} {C : Finset (Fin n)} (t : RevealedA X Y C)
    (j : {i // i ∉ C}) : Bool :=
  (t.free j).2.isNone

private def RevealedB.bit {n : ℕ} {C : Finset (Fin n)} (t : RevealedB X Y C)
    (j : {i // i ∉ C}) : Bool :=
  (t.free j).2.isSome

private def RevealedA.fullX {n : ℕ} {C : Finset (Fin n)} (t : RevealedA X Y C) : Fin n → X :=
  fun i => if h : i ∈ C then (t.questions ⟨i, h⟩).1 else (t.free ⟨i, h⟩).1

private def RevealedB.fullY {n : ℕ} {C : Finset (Fin n)} (t : RevealedB X Y C) : Fin n → Y :=
  fun i => if h : i ∈ C then (t.questions ⟨i, h⟩).2 else (t.free ⟨i, h⟩).1

omit [Fintype X] [Fintype Y] in
private theorem fullX_revealedA {n : ℕ} {C : Finset (Fin n)} (ω : Sample X Y C) :
    (revealedA C ω).fullX = Prod.fst ∘ ω.2 := by
  funext i; by_cases h : i ∈ C <;> simp [RevealedA.fullX, revealedA, revealA, h]

omit [Fintype X] [Fintype Y] in
private theorem fullY_revealedB {n : ℕ} {C : Finset (Fin n)} (ω : Sample X Y C) :
    (revealedB C ω).fullY = Prod.snd ∘ ω.2 := by
  funext i; by_cases h : i ∈ C <;> simp [RevealedB.fullY, revealedB, revealB, h]

omit [Fintype X] [Fintype Y] in
private theorem bit_revealedA {n : ℕ} {C : Finset (Fin n)} (ω : Sample X Y C) (j : {i // i ∉ C}) :
    (revealedA C ω).bit j = ω.1 j := by
  cases h : ω.1 j <;> simp [RevealedA.bit, revealedA, revealA, h]

omit [Fintype X] [Fintype Y] in
private theorem bit_revealedB {n : ℕ} {C : Finset (Fin n)} (ω : Sample X Y C) (j : {i // i ∉ C}) :
    (revealedB C ω).bit j = ω.1 j := by
  cases h : ω.1 j <;> simp [RevealedB.bit, revealedB, revealB, h]

omit [Fintype A] [Fintype B] in
/-- Under `sampleLaw`, given `revealedA`, the free question pairs are independent and drawn from
`pairGivenA`. -/
private theorem map_sampleLaw_revealedA_pairs (G : TwoProverGame X Y A B) {n : ℕ}
    (C : Finset (Fin n)) :
    (sampleLaw G C).map (fun ω => (revealedA C ω, fun i : {i // i ∉ C} => ω.2 i)) =
      ((sampleLaw G C).map (revealedA C)).bind fun t =>
        (pi fun i => pairGivenA G (t.free i)).map (t, ·) := by
  classical
  have hinner (a : C → X × Y) :
      ((uniformOfFintype ({i // i ∉ C} → Bool)).bind fun d =>
        (pi fun _ : {i // i ∉ C} => G.questions).map fun b =>
          ((⟨a, fun i => revealA (d i) (b i)⟩ : RevealedA X Y C), b)) =
      (pi fun _ : {i // i ∉ C} => revealLawA G).bind fun r =>
        (pi fun i => pairGivenA G (r i)).map fun b => ((⟨a, r⟩ : RevealedA X Y C), b) := by
    have h1 := Cslib.Probability.PMF.pi_bind_pair (fun _ : {i // i ∉ C} => uniformOfFintype Bool)
      (fun _ _ => G.questions)
    have h2 := Cslib.Probability.PMF.pi_bind_pair (fun _ : {i // i ∉ C} => revealLawA G)
      (fun _ => pairGivenA G)
    have h3 := Cslib.Probability.PMF.pi_map
      (fun _ : {i // i ∉ C} => (uniformOfFintype Bool).bind fun c => G.questions.map (c, ·))
      (fun _ cq => (revealA cq.1 cq.2, cq.2))
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, bind_revealA_pair] at h3
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype]
    calc _ = ((pi fun _ : {i // i ∉ C} => uniformOfFintype Bool).bind fun d =>
            (pi fun _ : {i // i ∉ C} => G.questions).map (d, ·)).map
          fun (d, b) => ((⟨a, fun i => revealA (d i) (b i)⟩ : RevealedA X Y C), b) := by
          rw [PMF.map_bind]; simp only [PMF.map_comp, Function.comp_def]
      _ = ((pi fun _ : {i // i ∉ C} => revealLawA G).bind fun r =>
            (pi fun i => pairGivenA G (r i)).map (r, ·)).map
          fun (r, b) => ((⟨a, r⟩ : RevealedA X Y C), b) := by
          rw [← h1, ← h2, h3, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
      _ = _ := by rw [PMF.map_bind]; simp only [PMF.map_comp, Function.comp_def]
  have hsplit (d : {i // i ∉ C} → Bool) :
      (pi fun _ : Fin n => G.questions).map (fun q =>
          (revealedA C (d, q), fun i : {i // i ∉ C} => q i)) =
        (pi fun _ : C => G.questions).bind fun a =>
          (pi fun _ : {i // i ∉ C} => G.questions).map fun b =>
            ((⟨a, fun i => revealA (d i) (b i)⟩ : RevealedA X Y C), b) := by
    have h := congrArg (PMF.map fun (a, b) =>
        ((⟨a, fun i => revealA (d i) (b i)⟩ : RevealedA X Y C), b))
      (Cslib.Probability.PMF.pi_map_piEquivPiSubtypeProd (· ∈ C) fun _ : Fin n => G.questions)
    rw [PMF.map_comp, PMF.map_bind] at h
    simp only [PMF.map_comp, Function.comp_def, Equiv.piEquivPiSubtypeProd_apply] at h
    convert h <;> rfl
  have hmain : (sampleLaw G C).map (fun ω => (revealedA C ω, fun i : {i // i ∉ C} => ω.2 i)) =
      ((pi fun _ : C => G.questions).bind fun a =>
          (pi fun _ : {i // i ∉ C} => revealLawA G).map fun r => (⟨a, r⟩ : RevealedA X Y C)).bind
        fun t => (pi fun i => pairGivenA G (t.free i)).map (t, ·) := by
    rw [sampleLaw, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, hsplit]
    rw [PMF.bind_comm]
    simp only [hinner, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hT := congrArg (PMF.map Prod.fst) hmain
  rw [PMF.map_comp, Cslib.Probability.PMF.map_fst_bind_pair] at hT
  rw [show (sampleLaw G C).map (revealedA C) = _ from hT]
  exact hmain

omit [Fintype A] [Fintype B] in
/-- Under `sampleLaw`, given `revealedB`, the free question pairs are independent and drawn from
`pairGivenB`. -/
private theorem map_sampleLaw_revealedB_pairs (G : TwoProverGame X Y A B) {n : ℕ}
    (C : Finset (Fin n)) :
    (sampleLaw G C).map (fun ω => (revealedB C ω, fun i : {i // i ∉ C} => ω.2 i)) =
      ((sampleLaw G C).map (revealedB C)).bind fun t =>
        (pi fun i => pairGivenB G (t.free i)).map (t, ·) := by
  classical
  have hinner (a : C → X × Y) :
      ((uniformOfFintype ({i // i ∉ C} → Bool)).bind fun d =>
        (pi fun _ : {i // i ∉ C} => G.questions).map fun b =>
          ((⟨a, fun i => revealB (d i) (b i)⟩ : RevealedB X Y C), b)) =
      (pi fun _ : {i // i ∉ C} => revealLawB G).bind fun r =>
        (pi fun i => pairGivenB G (r i)).map fun b => ((⟨a, r⟩ : RevealedB X Y C), b) := by
    have h1 := Cslib.Probability.PMF.pi_bind_pair (fun _ : {i // i ∉ C} => uniformOfFintype Bool)
      (fun _ _ => G.questions)
    have h2 := Cslib.Probability.PMF.pi_bind_pair (fun _ : {i // i ∉ C} => revealLawB G)
      (fun _ => pairGivenB G)
    have h3 := Cslib.Probability.PMF.pi_map
      (fun _ : {i // i ∉ C} => (uniformOfFintype Bool).bind fun c => G.questions.map (c, ·))
      (fun _ cq => (revealB cq.1 cq.2, cq.2))
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, bind_revealB_pair] at h3
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype]
    calc _ = ((pi fun _ : {i // i ∉ C} => uniformOfFintype Bool).bind fun d =>
            (pi fun _ : {i // i ∉ C} => G.questions).map (d, ·)).map
          fun (d, b) => ((⟨a, fun i => revealB (d i) (b i)⟩ : RevealedB X Y C), b) := by
          rw [PMF.map_bind]; simp only [PMF.map_comp, Function.comp_def]
      _ = ((pi fun _ : {i // i ∉ C} => revealLawB G).bind fun r =>
            (pi fun i => pairGivenB G (r i)).map (r, ·)).map
          fun (r, b) => ((⟨a, r⟩ : RevealedB X Y C), b) := by
          rw [← h1, ← h2, h3, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
      _ = _ := by rw [PMF.map_bind]; simp only [PMF.map_comp, Function.comp_def]
  have hsplit (d : {i // i ∉ C} → Bool) :
      (pi fun _ : Fin n => G.questions).map (fun q =>
          (revealedB C (d, q), fun i : {i // i ∉ C} => q i)) =
        (pi fun _ : C => G.questions).bind fun a =>
          (pi fun _ : {i // i ∉ C} => G.questions).map fun b =>
            ((⟨a, fun i => revealB (d i) (b i)⟩ : RevealedB X Y C), b) := by
    have h := congrArg (PMF.map fun (a, b) =>
        ((⟨a, fun i => revealB (d i) (b i)⟩ : RevealedB X Y C), b))
      (Cslib.Probability.PMF.pi_map_piEquivPiSubtypeProd (· ∈ C) fun _ : Fin n => G.questions)
    rw [PMF.map_comp, PMF.map_bind] at h
    simp only [PMF.map_comp, Function.comp_def, Equiv.piEquivPiSubtypeProd_apply] at h
    convert h <;> rfl
  have hmain : (sampleLaw G C).map (fun ω => (revealedB C ω, fun i : {i // i ∉ C} => ω.2 i)) =
      ((pi fun _ : C => G.questions).bind fun a =>
          (pi fun _ : {i // i ∉ C} => revealLawB G).map fun r => (⟨a, r⟩ : RevealedB X Y C)).bind
        fun t => (pi fun i => pairGivenB G (t.free i)).map (t, ·) := by
    rw [sampleLaw, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, hsplit]
    rw [PMF.bind_comm]
    simp only [hinner, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hT := congrArg (PMF.map Prod.fst) hmain
  rw [PMF.map_comp, Cslib.Probability.PMF.map_fst_bind_pair] at hT
  rw [show (sampleLaw G C).map (revealedB C) = _ from hT]
  exact hmain

omit [Fintype A] [Fintype B] in
/-- Answer-size-independent `sideJoint` conditioning bound for `revealedA` (with `V = Unit`). -/
private theorem sum_dist_condLaw_revealedA_le {G : TwoProverGame X Y A B} {n : ℕ}
    {C : Finset (Fin n)} {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∑ j : {i // i ∉ C},
      dist ((condLaw G C ha hb hC).map fun ω => (revealedA C ω, ω.2 j))
        (((condLaw G C ha hb hC).map (revealedA C)).bind fun t =>
          (pairGivenA G (t.free j)).map (t, ·)) ≤
      Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
  classical
  let μ := (sampleLaw G C).map (revealedA C)
  let K : ∀ i : {i // i ∉ C}, RevealedA X Y C → PMF (X × Y) := fun i t => pairGivenA G (t.free i)
  let J : RevealedA X Y C → PMF (({i // i ∉ C} → X × Y) × Unit) :=
    fun t => (pi fun i => K i t).map (·, ())
  let toSide : Sample X Y C → (RevealedA X Y C × Unit) × ({i // i ∉ C} → X × Y) :=
    fun ω => ((revealedA C ω, ()), fun i => ω.2 i)
  have hside : (sampleLaw G C).map toSide = sideJoint μ J := by
    have hcomp : toSide = (fun p : RevealedA X Y C × ({i // i ∉ C} → X × Y) => ((p.1, ()), p.2)) ∘
        fun ω => (revealedA C ω, fun i : {i // i ∉ C} => ω.2 i) := rfl
    rw [hcomp, ← PMF.map_comp, map_sampleLaw_revealedA_pairs, PMF.map_bind, sideJoint]
    simp only [J, K, μ, PMF.map_comp, Function.comp_def]
  let combineA : RevealedA X Y C → ({i // i ∉ C} → X × Y) → Fin n → X × Y :=
    fun t u => (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => X × Y).symm (t.questions, u)
  let W : Set ((RevealedA X Y C × Unit) × ({i // i ∉ C} → X × Y)) :=
    {z | combineA z.1.1 z.2 ∈ winsOnPairs G C ha hb}
  have hpre : toSide ⁻¹' W = winsOnSample G C ha hb := by
    ext ω
    simp only [Set.mem_preimage, W, toSide, combineA, winsOnSample, Set.mem_ofPred_eq]
    have hcomb : (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => X × Y).symm
        (fun i : C => ω.2 i, fun i : {i // i ∉ C} => ω.2 i) = ω.2 :=
      (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => X × Y).symm_apply_apply ω.2
    simp only [revealedA, hcomb]
  have hS : ∃ ω ∈ winsOnSample G C ha hb, ω ∈ (sampleLaw G C).support :=
    exists_mem_winsOnSample_support hC
  have hW : ∃ x ∈ W, x ∈ (sideJoint μ J).support := by
    obtain ⟨ω, hωW, hωS⟩ := hS
    exact ⟨toSide ω, (Set.ext_iff.mp hpre ω).mpr hωW,
      hside ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hωS, rfl⟩⟩
  have hprob : ((sideJoint μ J).toOuterMeasure W).toReal = G.winProbOn ha hb C := by
    rw [← hside, PMF.toOuterMeasure_map_apply, hpre, toOuterMeasure_sampleLaw_winsOnSample]
  have hbound := Cslib.Probability.PMF.sum_dist_filter_sideJoint_le μ K J
    (fun t => by simp only [J, PMF.map_comp]; exact PMF.map_id _) W hW
  rw [hprob, Fintype.card_unit, Nat.cast_one,
    show Fintype.card {i // i ∉ C} = #Cᶜ from by simp [← Finset.mem_compl]] at hbound
  have hfilter : (sideJoint μ J).filter W hW = (condLaw G C ha hb hC).map toSide := by
    have hgen : ∀ (P : PMF _) (hP : (sampleLaw G C).map toSide = P)
        (hPW : ∃ x ∈ W, x ∈ P.support), P.filter W hPW = (condLaw G C ha hb hC).map toSide := by
      rintro _ rfl hPW
      rw [Cslib.Probability.PMF.filter_map _ _ _ _ (hpre ▸ hS)]
      simp only [hpre, condLaw]
    exact hgen (sideJoint μ J) hside hW
  refine (Finset.sum_le_sum fun j _ => ?_).trans hbound
  have hL : (condLaw G C ha hb hC).map (fun ω => (revealedA C ω, ω.2 j)) =
      (((sideJoint μ J).filter W hW).map fun z => (z.1, z.2 j)).map fun ((t, _), u) => (t, u) := by
    rw [hfilter, PMF.map_comp, PMF.map_comp]; rfl
  have hR : (((condLaw G C ha hb hC).map (revealedA C)).bind fun t =>
        (pairGivenA G (t.free j)).map (t, ·)) =
      ((((sideJoint μ J).filter W hW).map Prod.fst).bind fun s => (K j s.1).map (s, ·)).map
        fun ((t, _), u) => (t, u) := by
    rw [hfilter, PMF.map_bind, PMF.map_comp, PMF.bind_map, PMF.bind_map]
    simp only [PMF.map_comp, Function.comp_def, toSide, K]
  rw [hL, hR]
  exact dist_map_le _ _ _

omit [Fintype A] [Fintype B] in
/-- Answer-size-independent `sideJoint` conditioning bound for `revealedB` (with `V = Unit`). -/
private theorem sum_dist_condLaw_revealedB_le {G : TwoProverGame X Y A B} {n : ℕ}
    {C : Finset (Fin n)} {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∑ j : {i // i ∉ C},
      dist ((condLaw G C ha hb hC).map fun ω => (revealedB C ω, ω.2 j))
        (((condLaw G C ha hb hC).map (revealedB C)).bind fun t =>
          (pairGivenB G (t.free j)).map (t, ·)) ≤
      Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
  classical
  let μ := (sampleLaw G C).map (revealedB C)
  let K : ∀ i : {i // i ∉ C}, RevealedB X Y C → PMF (X × Y) := fun i t => pairGivenB G (t.free i)
  let J : RevealedB X Y C → PMF (({i // i ∉ C} → X × Y) × Unit) :=
    fun t => (pi fun i => K i t).map (·, ())
  let toSide : Sample X Y C → (RevealedB X Y C × Unit) × ({i // i ∉ C} → X × Y) :=
    fun ω => ((revealedB C ω, ()), fun i => ω.2 i)
  have hside : (sampleLaw G C).map toSide = sideJoint μ J := by
    have hcomp : toSide = (fun p : RevealedB X Y C × ({i // i ∉ C} → X × Y) => ((p.1, ()), p.2)) ∘
        fun ω => (revealedB C ω, fun i : {i // i ∉ C} => ω.2 i) := rfl
    rw [hcomp, ← PMF.map_comp, map_sampleLaw_revealedB_pairs, PMF.map_bind, sideJoint]
    simp only [J, K, μ, PMF.map_comp, Function.comp_def]
  let combineB : RevealedB X Y C → ({i // i ∉ C} → X × Y) → Fin n → X × Y :=
    fun t u => (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => X × Y).symm (t.questions, u)
  let W : Set ((RevealedB X Y C × Unit) × ({i // i ∉ C} → X × Y)) :=
    {z | combineB z.1.1 z.2 ∈ winsOnPairs G C ha hb}
  have hpre : toSide ⁻¹' W = winsOnSample G C ha hb := by
    ext ω
    simp only [Set.mem_preimage, W, toSide, combineB, winsOnSample, Set.mem_ofPred_eq]
    have hcomb : (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => X × Y).symm
        (fun i : C => ω.2 i, fun i : {i // i ∉ C} => ω.2 i) = ω.2 :=
      (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => X × Y).symm_apply_apply ω.2
    simp only [revealedB, hcomb]
  have hS : ∃ ω ∈ winsOnSample G C ha hb, ω ∈ (sampleLaw G C).support :=
    exists_mem_winsOnSample_support hC
  have hW : ∃ x ∈ W, x ∈ (sideJoint μ J).support := by
    obtain ⟨ω, hωW, hωS⟩ := hS
    exact ⟨toSide ω, (Set.ext_iff.mp hpre ω).mpr hωW,
      hside ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hωS, rfl⟩⟩
  have hprob : ((sideJoint μ J).toOuterMeasure W).toReal = G.winProbOn ha hb C := by
    rw [← hside, PMF.toOuterMeasure_map_apply, hpre, toOuterMeasure_sampleLaw_winsOnSample]
  have hbound := Cslib.Probability.PMF.sum_dist_filter_sideJoint_le μ K J
    (fun t => by simp only [J, PMF.map_comp]; exact PMF.map_id _) W hW
  rw [hprob, Fintype.card_unit, Nat.cast_one,
    show Fintype.card {i // i ∉ C} = #Cᶜ from by simp [← Finset.mem_compl]] at hbound
  have hfilter : (sideJoint μ J).filter W hW = (condLaw G C ha hb hC).map toSide := by
    have hgen : ∀ (P : PMF _) (hP : (sampleLaw G C).map toSide = P)
        (hPW : ∃ x ∈ W, x ∈ P.support), P.filter W hPW = (condLaw G C ha hb hC).map toSide := by
      rintro _ rfl hPW
      rw [Cslib.Probability.PMF.filter_map _ _ _ _ (hpre ▸ hS)]
      simp only [hpre, condLaw]
    exact hgen (sideJoint μ J) hside hW
  refine (Finset.sum_le_sum fun j _ => ?_).trans hbound
  have hL : (condLaw G C ha hb hC).map (fun ω => (revealedB C ω, ω.2 j)) =
      (((sideJoint μ J).filter W hW).map fun z => (z.1, z.2 j)).map fun ((t, _), u) => (t, u) := by
    rw [hfilter, PMF.map_comp, PMF.map_comp]; rfl
  have hR : (((condLaw G C ha hb hC).map (revealedB C)).bind fun t =>
        (pairGivenB G (t.free j)).map (t, ·)) =
      ((((sideJoint μ J).filter W hW).map Prod.fst).bind fun s => (K j s.1).map (s, ·)).map
        fun ((t, _), u) => (t, u) := by
    rw [hfilter, PMF.map_bind, PMF.map_comp, PMF.bind_map, PMF.bind_map]
    simp only [PMF.map_comp, Function.comp_def, toSide, K]
  rw [hL, hR]
  exact dist_map_le _ _ _

omit [Fintype A] in
/-- Alice-side projection bound on `ProjShared` (zero dependence on `|A|` or `|B|`): uses
`IsProjectionGame G` to recover `bobAnswers` deterministically from `revealedA` on `W_C`. -/
private theorem sum_dist_projShared_alice_le [Nonempty B] {G : TwoProverGame X Y A B}
    (hproj : IsProjectionGame G) {n : ℕ} {C : Finset (Fin n)}
    {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∑ j : {i // i ∉ C},
      dist ((condLaw G C ha hb hC).map fun ω => (ω.2 j, projShared hb j ω))
        (((condLaw G C ha hb hC).map fun ω => (reveal true (ω.2 j), projShared hb j ω)).bind
          fun (r, s) => (pairGiven G r).map (·, s)) ≤
      2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
  classical
  let projFn (x : X) (y : Y) (a : A) : B :=
    if h : ∃ b, G.accepts x y a b then h.choose else Classical.arbitrary B
  have hprojFn : ∀ x y a b, G.accepts x y a b → projFn x y a = b := by
    intro x y a b hab
    have hex : ∃ b', G.accepts x y a b' := ⟨b, hab⟩
    simp only [projFn, hex, ↓reduceDIte]
    exact hproj x y a hex.choose b hex.choose_spec hab
  let toProjSharedA (j : {i // i ∉ C}) (t : RevealedA X Y C) : ProjShared X Y B C j :=
    ⟨t.questions,
     fun i => match (t.free i.val).2 with | none => .inl (t.free i.val).1 | some y => .inr y,
     fun i => projFn (t.questions i).1 (t.questions i).2 (ha t.fullX i)⟩
  have hagree : ∀ (j : {i // i ∉ C}) (ω : Sample X Y C), ω ∈ winsOnSample G C ha hb →
      toProjSharedA j (revealedA C ω) = projShared hb j ω := by
    intro j ω hω
    refine ProjShared.ext rfl (funext fun i => ?_) (funext fun i => ?_)
    · cases h : ω.1 i.val <;> simp [toProjSharedA, revealedA, revealA, projShared, reveal, h]
    · simp only [toProjSharedA, projShared, fullX_revealedA]
      exact hprojFn _ _ _ _ (hω i i.property)
  calc ∑ j : {i // i ∉ C},
        dist ((condLaw G C ha hb hC).map fun ω => (ω.2 j, projShared hb j ω))
          (((condLaw G C ha hb hC).map fun ω => (reveal true (ω.2 j), projShared hb j ω)).bind
            fun (r, s) => (pairGiven G r).map (·, s))
      ≤ ∑ j : {i // i ∉ C},
          2 * dist ((condLaw G C ha hb hC).map fun ω => (revealedA C ω, ω.2 j))
            (((condLaw G C ha hb hC).map (revealedA C)).bind fun t =>
              (pairGivenA G (t.free j)).map (t, ·)) := Finset.sum_le_sum fun j _ => ?_
    _ = 2 * ∑ j : {i // i ∉ C},
          dist ((condLaw G C ha hb hC).map fun ω => (revealedA C ω, ω.2 j))
            (((condLaw G C ha hb hC).map (revealedA C)).bind fun t =>
              (pairGivenA G (t.free j)).map (t, ·)) := (Finset.mul_sum ..).symm
    _ ≤ 2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) :=
        mul_le_mul_of_nonneg_left (sum_dist_condLaw_revealedA_le hC) zero_le_two
  -- Single coordinate `j`: condition on `bit j = true` (prob 1/2) and apply data processing.
  set P := condLaw G C ha hb hC
  set κ : RevealedA X Y C → PMF (RevealedA X Y C × (X × Y)) :=
    fun t => (pairGivenA G (t.free j)).map (t, ·)
  set Eμ : Set (RevealedA X Y C) := {t | t.bit j = true}
  set ES : Set (Sample X Y C) := {ω | ω.1 j = true}
  have hpre : revealedA C ⁻¹' Eμ = ES := Set.ext fun ω => by
    simp only [Set.mem_preimage, Eμ, ES, Set.mem_ofPred_eq, bit_revealedA]
  have hhalf : (P.toOuterMeasure ES).toReal = 1 / 2 := toOuterMeasure_condLaw_bit hC j true
  have hES : ∃ ω ∈ ES, ω ∈ P.support :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hhalf]; norm_num)
  have hpre' : (fun ω => (revealedA C ω, ω.2 j)) ⁻¹' Prod.fst ⁻¹' Eμ = ES := hpre
  have hp : ((P.map fun ω => (revealedA C ω, ω.2 j)).toOuterMeasure (Prod.fst ⁻¹' Eμ)).toReal =
      1 / 2 := by rw [PMF.toOuterMeasure_map_apply, hpre']; exact hhalf
  have hq : (((P.map (revealedA C)).bind κ).toOuterMeasure (Prod.fst ⁻¹' Eμ)).toReal = 1 / 2 := by
    rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.map_fst_bind_pair,
      PMF.toOuterMeasure_map_apply, hpre, hhalf]
  have hpE := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hp]; norm_num)
  have hqE := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hq]; norm_num)
  have hμE : ∃ t ∈ Eμ, t ∈ (P.map (revealedA C)).support := by
    obtain ⟨ω, hω, hsupp⟩ := hES
    exact ⟨revealedA C ω, (Set.ext_iff.mp hpre ω).mpr hω,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hsupp, rfl⟩⟩
  have h61 := dist_filter_le_two_mul _ _ _ hp hq hpE hqE
  have hleft : (P.map fun ω => (revealedA C ω, ω.2 j)).filter (Prod.fst ⁻¹' Eμ) hpE =
      (P.filter ES hES).map fun ω => (revealedA C ω, ω.2 j) := by
    rw [Cslib.Probability.PMF.filter_map _ _ _ _ (hpre' ▸ hES)]
    simp only [hpre']
  have hright : ((P.map (revealedA C)).bind κ).filter (Prod.fst ⁻¹' Eμ) hqE =
      ((P.filter ES hES).map (revealedA C)).bind κ := by
    rw [Cslib.Probability.PMF.filter_bind_pair _ _ _ _ hμE,
      Cslib.Probability.PMF.filter_map _ _ _ _ (hpre ▸ hES)]
    simp only [hpre]; rfl
  let Φ : RevealedA X Y C × (X × Y) → (X × Y) × ProjShared X Y B C j :=
    fun (t, u) => (u, toProjSharedA j t)
  have h1 := (dist_map_le _ _ Φ).trans h61
  rw [hleft, hright] at h1
  have hL_supp : ((P.filter ES hES).map fun ω => (revealedA C ω, ω.2 j)).map Φ =
      (P.filter ES hES).map fun ω => (ω.2 j, projShared hb j ω) := by
    rw [PMF.map_comp]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ω hω => ?_
    rw [PMF.support_filter] at hω
    have hWω : ω ∈ winsOnSample G C ha hb := (PMF.support_filter _ ▸ hω.2).1
    simp only [Function.comp_apply, Φ, hagree j ω hWω]
  have hL : ((P.filter ES hES).map fun ω => (revealedA C ω, ω.2 j)).map Φ =
      P.map fun ω => (ω.2 j, projShared hb j ω) := by
    rw [hL_supp]
    exact map_filter_condLaw_bit hC j true (fun ω => (ω.2 j, projShared hb j ω))
      (fun _ _ _ => by simp only [projShared_update]) hES
  have hR : (((P.filter ES hES).map (revealedA C)).bind κ).map Φ =
      (P.map fun ω => (reveal true (ω.2 j), projShared hb j ω)).bind
        fun (r, s) => (pairGiven G r).map (·, s) := by
    rw [PMF.map_bind, PMF.bind_map]
    simp only [Function.comp_def]
    have hcongr : (P.filter ES hES).bind (fun ω => (κ (revealedA C ω)).map Φ) =
        (P.filter ES hES).bind fun ω =>
          (pairGiven G (reveal true (ω.2 j))).map (·, projShared hb j ω) := by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ω hω => ?_
      rw [PMF.support_filter] at hω
      have hbit : ω.1 j = true := hω.1
      have hWω : ω ∈ winsOnSample G C ha hb := (PMF.support_filter _ ▸ hω.2).1
      simp only [κ, PMF.map_comp, Function.comp_def, Φ, hagree j ω hWω]
      simp only [revealedA, revealA, hbit, ite_true, pairGivenA, reveal_true]
    rw [hcongr]
    have hmap : (P.filter ES hES).bind (fun ω =>
          (pairGiven G (reveal true (ω.2 j))).map (·, projShared hb j ω)) =
        ((P.filter ES hES).map fun ω => (reveal true (ω.2 j), projShared hb j ω)).bind
          fun (r, s) => (pairGiven G r).map (·, s) := by
      rw [PMF.bind_map]; rfl
    rw [hmap, map_filter_condLaw_bit hC j true _
      (fun _ _ _ => by simp only [projShared_update]) hES]
  rwa [hL, hR] at h1

omit [Fintype A] in
/-- Bob-side projection bound on `ProjShared` (zero dependence on `|A|` or `|B|`): `bobAnswers` is
directly determined by `revealedB` via `hb`. -/
private theorem sum_dist_projShared_bob_le {G : TwoProverGame X Y A B} {n : ℕ}
    {C : Finset (Fin n)} {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∑ j : {i // i ∉ C},
      dist ((condLaw G C ha hb hC).map fun ω => (ω.2 j, projShared hb j ω))
        (((condLaw G C ha hb hC).map fun ω => (reveal false (ω.2 j), projShared hb j ω)).bind
          fun (r, s) => (pairGiven G r).map (·, s)) ≤
      2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
  classical
  let toProjSharedB (j : {i // i ∉ C}) (t : RevealedB X Y C) : ProjShared X Y B C j :=
    ⟨t.questions,
     fun i => match (t.free i.val).2 with | none => .inr (t.free i.val).1 | some x => .inl x,
     fun i => hb t.fullY i⟩
  have hagree : ∀ (j : {i // i ∉ C}) (ω : Sample X Y C),
      toProjSharedB j (revealedB C ω) = projShared hb j ω := by
    intro j ω
    refine ProjShared.ext rfl (funext fun i => ?_) (funext fun i => ?_)
    · cases h : ω.1 i.val <;> simp [toProjSharedB, revealedB, revealB, projShared, reveal, h]
    · simp only [toProjSharedB, projShared, fullY_revealedB]
  calc ∑ j : {i // i ∉ C},
        dist ((condLaw G C ha hb hC).map fun ω => (ω.2 j, projShared hb j ω))
          (((condLaw G C ha hb hC).map fun ω => (reveal false (ω.2 j), projShared hb j ω)).bind
            fun (r, s) => (pairGiven G r).map (·, s))
      ≤ ∑ j : {i // i ∉ C},
          2 * dist ((condLaw G C ha hb hC).map fun ω => (revealedB C ω, ω.2 j))
            (((condLaw G C ha hb hC).map (revealedB C)).bind fun t =>
              (pairGivenB G (t.free j)).map (t, ·)) := Finset.sum_le_sum fun j _ => ?_
    _ = 2 * ∑ j : {i // i ∉ C},
          dist ((condLaw G C ha hb hC).map fun ω => (revealedB C ω, ω.2 j))
            (((condLaw G C ha hb hC).map (revealedB C)).bind fun t =>
              (pairGivenB G (t.free j)).map (t, ·)) := (Finset.mul_sum ..).symm
    _ ≤ 2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) :=
        mul_le_mul_of_nonneg_left (sum_dist_condLaw_revealedB_le hC) zero_le_two
  set P := condLaw G C ha hb hC
  set κ : RevealedB X Y C → PMF (RevealedB X Y C × (X × Y)) :=
    fun t => (pairGivenB G (t.free j)).map (t, ·)
  set Eμ : Set (RevealedB X Y C) := {t | t.bit j = false}
  set ES : Set (Sample X Y C) := {ω | ω.1 j = false}
  have hpre : revealedB C ⁻¹' Eμ = ES := Set.ext fun ω => by
    simp only [Set.mem_preimage, Eμ, ES, Set.mem_ofPred_eq, bit_revealedB]
  have hhalf : (P.toOuterMeasure ES).toReal = 1 / 2 := toOuterMeasure_condLaw_bit hC j false
  have hES : ∃ ω ∈ ES, ω ∈ P.support :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hhalf]; norm_num)
  have hpre' : (fun ω => (revealedB C ω, ω.2 j)) ⁻¹' Prod.fst ⁻¹' Eμ = ES := hpre
  have hp : ((P.map fun ω => (revealedB C ω, ω.2 j)).toOuterMeasure (Prod.fst ⁻¹' Eμ)).toReal =
      1 / 2 := by rw [PMF.toOuterMeasure_map_apply, hpre']; exact hhalf
  have hq : (((P.map (revealedB C)).bind κ).toOuterMeasure (Prod.fst ⁻¹' Eμ)).toReal = 1 / 2 := by
    rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.map_fst_bind_pair,
      PMF.toOuterMeasure_map_apply, hpre, hhalf]
  have hpE := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hp]; norm_num)
  have hqE := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hq]; norm_num)
  have hμE : ∃ t ∈ Eμ, t ∈ (P.map (revealedB C)).support := by
    obtain ⟨ω, hω, hsupp⟩ := hES
    exact ⟨revealedB C ω, (Set.ext_iff.mp hpre ω).mpr hω,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hsupp, rfl⟩⟩
  have h61 := dist_filter_le_two_mul _ _ _ hp hq hpE hqE
  have hleft : (P.map fun ω => (revealedB C ω, ω.2 j)).filter (Prod.fst ⁻¹' Eμ) hpE =
      (P.filter ES hES).map fun ω => (revealedB C ω, ω.2 j) := by
    rw [Cslib.Probability.PMF.filter_map _ _ _ _ (hpre' ▸ hES)]
    simp only [hpre']
  have hright : ((P.map (revealedB C)).bind κ).filter (Prod.fst ⁻¹' Eμ) hqE =
      ((P.filter ES hES).map (revealedB C)).bind κ := by
    rw [Cslib.Probability.PMF.filter_bind_pair _ _ _ _ hμE,
      Cslib.Probability.PMF.filter_map _ _ _ _ (hpre ▸ hES)]
    simp only [hpre]; rfl
  let Φ : RevealedB X Y C × (X × Y) → (X × Y) × ProjShared X Y B C j :=
    fun (t, u) => (u, toProjSharedB j t)
  have h1 := (dist_map_le _ _ Φ).trans h61
  rw [hleft, hright] at h1
  have hL : ((P.filter ES hES).map fun ω => (revealedB C ω, ω.2 j)).map Φ =
      P.map fun ω => (ω.2 j, projShared hb j ω) := by
    rw [PMF.map_comp]
    have hEq : (Φ ∘ fun ω => (revealedB C ω, ω.2 j)) = fun ω => (ω.2 j, projShared hb j ω) :=
      funext fun ω => by simp only [Function.comp_apply, Φ, hagree]
    rw [hEq]
    exact map_filter_condLaw_bit hC j false (fun ω => (ω.2 j, projShared hb j ω))
      (fun _ _ _ => by simp only [projShared_update]) hES
  have hR : (((P.filter ES hES).map (revealedB C)).bind κ).map Φ =
      (P.map fun ω => (reveal false (ω.2 j), projShared hb j ω)).bind
        fun (r, s) => (pairGiven G r).map (·, s) := by
    rw [PMF.map_bind, PMF.bind_map]
    simp only [Function.comp_def]
    have hcongr : (P.filter ES hES).bind (fun ω => (κ (revealedB C ω)).map Φ) =
        (P.filter ES hES).bind fun ω =>
          (pairGiven G (reveal false (ω.2 j))).map (·, projShared hb j ω) := by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ω hω => ?_
      rw [PMF.support_filter] at hω
      have hbit : ω.1 j = false := hω.1
      simp only [κ, PMF.map_comp, Function.comp_def, Φ, hagree j ω]
      simp only [revealedB, revealB, hbit, Bool.false_eq_true, ite_false, pairGivenB, reveal_false]
    rw [hcongr]
    have hmap : (P.filter ES hES).bind (fun ω =>
          (pairGiven G (reveal false (ω.2 j))).map (·, projShared hb j ω)) =
        ((P.filter ES hES).map fun ω => (reveal false (ω.2 j), projShared hb j ω)).bind
          fun (r, s) => (pairGiven G r).map (·, s) := by
      rw [PMF.bind_map]; rfl
    rw [hmap, map_filter_condLaw_bit hC j false _
      (fun _ _ _ => by simp only [projShared_update]) hES]
  rwa [hL, hR] at h1

/-! ### Stage 2: Exact Product Factorization Given `ProjShared` (Bob's answers only!) -/

private noncomputable def pAliceWeight (G : TwoProverGame X Y A B) : X ⊕ Y → X → ℝ≥0∞
  | .inl x', x => @ite _ (x = x') (Classical.propDecidable _) 1 0
  | .inr y', x => G.questions (x, y')

private noncomputable def pBobWeight (G : TwoProverGame X Y A B) : X ⊕ Y → Y → ℝ≥0∞
  | .inl x', y => G.questions (x', y)
  | .inr y', y => @ite _ (y = y') (Classical.propDecidable _) 1 0

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem pAliceWeight_ne_top (G : TwoProverGame X Y A B) (h : X ⊕ Y) (x : X) :
    pAliceWeight G h x ≠ ∞ := by
  cases h with
  | inl x' => simp only [pAliceWeight]; split_ifs <;> simp
  | inr y' => exact PMF.apply_ne_top _ _

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem pBobWeight_ne_top (G : TwoProverGame X Y A B) (h : X ⊕ Y) (y : Y) :
    pBobWeight G h y ≠ ∞ := by
  cases h with
  | inl x' => exact PMF.apply_ne_top _ _
  | inr y' => simp only [pBobWeight]; split_ifs <;> simp

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem pMul_sum_reveal [DecidableEq X] [DecidableEq Y]
    (G : TwoProverGame X Y A B) (h : X ⊕ Y) (p : X × Y) :
    G.questions p * (∑ b : Bool, if h = reveal b p then (1 : ℝ≥0∞) else 0) =
      pAliceWeight G h p.1 * pBobWeight G h p.2 := by
  classical
  obtain ⟨x, y⟩ := p
  rw [mul_comm, Fintype.sum_bool, reveal_true, reveal_false]
  cases h with
  | inl x' =>
    simp only [pAliceWeight, pBobWeight, Sum.inl.injEq, reduceCtorEq, ite_false, add_zero]
    by_cases hx : x' = x
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  | inr y' =>
    simp only [pAliceWeight, pBobWeight, Sum.inr.injEq, reduceCtorEq, ite_false, zero_add]
    by_cases hy : y' = y
    · subst hy; simp
    · simp [hy, Ne.symm hy]

private noncomputable def pAliceFactor (G : TwoProverGame X Y A B) {n : ℕ} {C : Finset (Fin n)}
    (ha : (Fin n → X) → Fin n → A) (j : {i // i ∉ C}) :
    X × ProjShared X Y B C j → (Fin n → X) → ℝ≥0∞ :=
  fun (x, s) xs =>
    @ite _ (xs j = x ∧ ∀ i : C, (s.questions i).1 = xs i ∧
        G.accepts (s.questions i).1 (s.questions i).2 (ha xs i) (s.bobAnswers i))
      (Classical.propDecidable _)
      (∏ i : {i : {i // i ∉ C} // i ≠ j}, pAliceWeight G (s.halves i) (xs i)) 0

private noncomputable def pBobFactor (G : TwoProverGame X Y A B) {n : ℕ} {C : Finset (Fin n)}
    (hb : (Fin n → Y) → Fin n → B) (j : {i // i ∉ C}) :
    Y × ProjShared X Y B C j → (Fin n → Y) → ℝ≥0∞ :=
  fun (y, t) ys =>
    @ite _ (ys j = y ∧ ∀ i : C, (t.questions i).2 = ys i ∧ t.bobAnswers i = hb ys i)
      (Classical.propDecidable _)
      (∏ i : {i : {i // i ∉ C} // i ≠ j}, pBobWeight G (t.halves i) (ys i)) 0

private noncomputable def pPairFactor (G : TwoProverGame X Y A B) {n : ℕ} {C : Finset (Fin n)}
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) (j : {i // i ∉ C}) :
    X × ProjShared X Y B C j → Y × ProjShared X Y B C j → ℝ≥0∞ :=
  fun (x, s) (y, t) =>
    @ite _ (s = t) (Classical.propDecidable _)
      (2 * (2 ^ #Cᶜ)⁻¹ * (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
        G.questions (x, y) * ∏ i : C, G.questions (s.questions i)) 0

omit [Fintype A] [Fintype B] in
private theorem map_condLaw_projShared_apply {G : TwoProverGame X Y A B} {n : ℕ}
    {C : Finset (Fin n)} {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (j : {i // i ∉ C}) (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support)
    (x : X) (s : ProjShared X Y B C j) (y : Y) (t : ProjShared X Y B C j)
    (xs : Fin n → X) (ys : Fin n → Y) :
    ((condLaw G C ha hb hC).map fun ω =>
      ((((ω.2 j).1, projShared hb j ω), ((ω.2 j).2, projShared hb j ω)),
        (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2))) (((x, s), (y, t)), (xs, ys)) =
      pPairFactor G ha hb j (x, s) (y, t) * pAliceFactor G ha j (x, s) xs *
        pBobFactor G hb j (y, t) ys := by
  classical
  obtain ⟨q, rfl, rfl⟩ : ∃ q : Fin n → X × Y, Prod.fst ∘ q = xs ∧ Prod.snd ∘ q = ys :=
    ⟨fun i => (xs i, ys i), rfl, rfl⟩
  obtain ⟨sq, sh, sb⟩ := s
  have hcond : ∀ d, condLaw G C ha hb hC (d, q) =
      (if q ∈ winsOnPairs G C ha hb then (2 ^ #Cᶜ)⁻¹ * ∏ i, G.questions (q i) else 0) *
        (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ := fun d => by
    rw [condLaw, PMF.filter_apply, Set.indicator_apply, sampleLaw_apply]; rfl
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Prod.mk.injEq]
  refine (Finset.sum_eq_single_of_mem q (Finset.mem_univ _) fun q' _ hq' => ?_).trans ?_
  · refine Finset.sum_eq_zero fun d _ => ite_eq_right ?_
    rintro ⟨-, hxs, hys⟩
    exact hq' (funext fun i => Prod.ext (congrFun hxs i).symm (congrFun hys i).symm)
  simp only [hcond, and_true, pPairFactor, pAliceFactor, pBobFactor, Function.comp_apply]
  by_cases hst : (⟨sq, sh, sb⟩ : ProjShared X Y B C j) = t
  swap
  · rw [ite_eq_right hst, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun d _ => ite_eq_right ?_
    rintro ⟨⟨-, hs⟩, -, ht⟩
    exact hst (hs.trans ht.symm)
  subst hst
  by_cases hB : (q j).2 = y ∧ ∀ i : C, (sq i).2 = (q i).2 ∧ sb i = hb (Prod.snd ∘ q) i
  swap
  · rw [ite_eq_right hB, mul_zero]
    refine Finset.sum_eq_zero fun d _ => ite_eq_right ?_
    rintro ⟨-, rfl, hs⟩
    simp only [projShared, ProjShared.mk.injEq] at hs
    exact hB ⟨rfl, fun i => ⟨congrArg (fun f => (f i).2) hs.1, congrFun hs.2.2 i⟩⟩
  by_cases hA : (q j).1 = x ∧ ∀ i : C, (sq i).1 = (q i).1 ∧
      G.accepts (sq i).1 (sq i).2 (ha (Prod.fst ∘ q) i) (sb i)
  swap
  · rw [ite_eq_right hA, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hcond hW
    · obtain ⟨⟨rfl, hs⟩, -, -⟩ := hcond
      simp only [projShared, ProjShared.mk.injEq] at hs
      exfalso
      apply hA
      refine ⟨rfl, fun i => ⟨congrArg (fun f => (f i).1) hs.1, ?_⟩⟩
      have hsqi : sq i = q i := congrFun hs.1 i
      have hsbi : sb i = hb (Prod.snd ∘ q) i := congrFun hs.2.2 i
      rw [hsqi, hsbi]
      exact hW i i.property
    · exact zero_mul _
    · rfl
  obtain ⟨rfl, hAC⟩ := hA
  obtain ⟨rfl, hBC⟩ := hB
  have hsq : sq = fun i : C => q i := funext fun i => Prod.ext (hAC i).1 (hBC i).1
  have hsb : sb = fun i : C => hb (Prod.snd ∘ q) i := funext fun i => (hBC i).2
  subst hsq hsb
  have hW : q ∈ winsOnPairs G C ha hb := fun i hi => (hAC ⟨i, hi⟩).2
  have hAC' : ∀ i : C, G.accepts (q i).1 (q i).2 (ha (Prod.fst ∘ q) i) (hb (Prod.snd ∘ q) i) :=
    fun i => (hAC i).2
  simp only [ite_true, hW, hAC', true_and, and_self, implies_true]
  -- Now only the sum over bits `d : {i // i ∉ C} → Bool` remains, matching `sh` on `i ≠ j`.
  have hbit_sum :
      ∑ d : {i // i ∉ C} → Bool,
        (if (fun i : {i : {i // i ∉ C} // i ≠ j} => reveal (d i.val) (q i.val)) = sh then
          (2 ^ #Cᶜ)⁻¹ * (∏ i : Fin n, G.questions (q i)) *
            (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹
        else 0) =
      (2 ^ #Cᶜ)⁻¹ * (∏ i : Fin n, G.questions (q i)) *
        (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
        (2 * ∏ i : {i : {i // i ∉ C} // i ≠ j},
          ∑ b : Bool, if sh i = reveal b (q i.val) then (1 : ℝ≥0∞) else 0) := by
    set c := (2 ^ #Cᶜ)⁻¹ * (∏ i : Fin n, G.questions (q i)) *
      (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹
    have hsplit_d :
        ∑ d : {i // i ∉ C} → Bool,
          (if (fun i : {i : {i // i ∉ C} // i ≠ j} =>
            reveal (d i.val) (q i.val)) = sh then c else 0) =
        c * ∑ d : {i // i ∉ C} → Bool,
          if (fun i : {i : {i // i ∉ C} // i ≠ j} => reveal (d i.val) (q i.val)) = sh then
            (1 : ℝ≥0∞) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    rw [hsplit_d]
    congr 1
    let eD : ({i // i ∉ C} → Bool) ≃ Bool × ({i : {i // i ∉ C} // i ≠ j} → Bool) :=
      { toFun := fun d => (d j, fun i => d i.val)
        invFun := fun p i => if h : i = j then p.1 else p.2 ⟨i, h⟩
        left_inv := fun d => funext fun i => by by_cases h : i = j <;> simp [h]
        right_inv := fun ⟨b, f⟩ => Prod.ext (by simp) (funext fun i => by simp [i.property]) }
    rw [← Equiv.sum_comp eD.symm, Fintype.sum_prod_type]
    have hconst : ∀ b : Bool,
        (∑ f : {i : {i // i ∉ C} // i ≠ j} → Bool,
          if (fun i : {i : {i // i ∉ C} // i ≠ j} =>
              reveal (eD.symm (b, f) i.val) (q i.val)) = sh then (1 : ℝ≥0∞) else 0) =
        ∏ i : {i : {i // i ∉ C} // i ≠ j},
          ∑ b' : Bool, if sh i = reveal b' (q i.val) then (1 : ℝ≥0∞) else 0 := by
      intro b
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : (fun i : {i : {i // i ∉ C} // i ≠ j} =>
          reveal (eD.symm (b, f) i.val) (q i.val)) = sh
      · rw [ite_eq_left hf]
        refine (Finset.prod_eq_one fun i _ => ?_).symm
        have hi : reveal (f i) (q i.val) = sh i := by
          have := congrFun hf i
          simpa [eD, i.property] using this
        rw [ite_eq_left hi.symm]
      · rw [ite_eq_right hf]
        have hex : ∃ i : {i : {i // i ∉ C} // i ≠ j}, sh i ≠ reveal (f i) (q i.val) := by
          by_contra h; push Not at h
          apply hf; funext i; simpa [eD, i.property] using (h i).symm
        obtain ⟨i₀, hi₀⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)).symm
    simp only [hconst, Fintype.sum_bool, two_mul]
  have hsum_eq : ∑ d : {i // i ∉ C} → Bool,
        (if (⟨fun i => q i, sh, fun i => hb (Prod.snd ∘ q) i⟩ : ProjShared X Y B C j) =
              projShared hb j (d, q) then
          (2 ^ #Cᶜ)⁻¹ * (∏ i : Fin n, G.questions (q i)) *
            (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹
        else 0) =
      ∑ d : {i // i ∉ C} → Bool,
        (if (fun i : {i : {i // i ∉ C} // i ≠ j} => reveal (d i.val) (q i.val)) = sh then
          (2 ^ #Cᶜ)⁻¹ * (∏ i : Fin n, G.questions (q i)) *
            (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹
        else 0) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    have hiff : ((⟨fun i => q i, sh, fun i => hb (Prod.snd ∘ q) i⟩ : ProjShared X Y B C j) =
            projShared hb j (d, q)) ↔
        (fun i : {i : {i // i ∉ C} // i ≠ j} => reveal (d i.val) (q i.val)) = sh := by
      simp [projShared, ProjShared.mk.injEq, eq_comm]
    by_cases h : (fun i : {i : {i // i ∉ C} // i ≠ j} => reveal (d i.val) (q i.val)) = sh
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
  rw [hsum_eq, hbit_sum]
  -- Split `∏ i : Fin n, G.questions (q i)` into `C`, `{j}`, and `{i ∉ C // i ≠ j}`.
  have hprod_split :
      ∏ i : Fin n, G.questions (q i) =
        G.questions (q j) * (∏ i : C, G.questions (q i)) *
          ∏ i : {i : {i // i ∉ C} // i ≠ j}, G.questions (q i.val) := by
    have h1 := (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => Unit)
    have hCsplit : ∏ i : Fin n, G.questions (q i) =
        (∏ i : C, G.questions (q i)) * ∏ i : {i // i ∉ C}, G.questions (q i) := by
      convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ C) (fun i => G.questions (q i))).symm
    have hjSplit : ∏ i : {i // i ∉ C}, G.questions (q i) =
        G.questions (q j) * ∏ i : {i : {i // i ∉ C} // i ≠ j}, G.questions (q i.val) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i : {i // i ∉ C} => G.questions (q i))
        (Finset.mem_univ j)]
      congr 1
      refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro i _; exact ⟨i.val, Finset.mem_erase.mpr ⟨i.property, Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    rw [hCsplit, hjSplit]; ring
  rw [hprod_split]
  have hprod_mul :
      (∏ i : {i : {i // i ∉ C} // i ≠ j}, G.questions (q i.val)) *
        (∏ i : {i : {i // i ∉ C} // i ≠ j},
          ∑ b : Bool, if sh i = reveal b (q i.val) then (1 : ℝ≥0∞) else 0) =
      (∏ i : {i : {i // i ∉ C} // i ≠ j}, pAliceWeight G (sh i) (q i.val).1) *
        (∏ i : {i : {i // i ∉ C} // i ≠ j}, pBobWeight G (sh i) (q i.val).2) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => pMul_sum_reveal G (sh i) (q i.val)
  calc (2 ^ #Cᶜ)⁻¹ * (G.questions (q j) * (∏ i : C, G.questions (q i)) *
          ∏ i : {i : {i // i ∉ C} // i ≠ j}, G.questions (q i.val)) *
          (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
          (2 * ∏ i : {i : {i // i ∉ C} // i ≠ j},
            ∑ b : Bool, if sh i = reveal b (q i.val) then (1 : ℝ≥0∞) else 0)
      = 2 * (2 ^ #Cᶜ)⁻¹ * (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
          G.questions (q j) * (∏ i : C, G.questions (q i)) *
          ((∏ i : {i : {i // i ∉ C} // i ≠ j}, G.questions (q i.val)) *
            ∏ i : {i : {i // i ∉ C} // i ≠ j},
              ∑ b : Bool, if sh i = reveal b (q i.val) then (1 : ℝ≥0∞) else 0) := by ring
    _ = 2 * (2 ^ #Cᶜ)⁻¹ * (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
          G.questions (q j) * (∏ i : C, G.questions (q i)) *
          ((∏ i : {i : {i // i ∉ C} // i ≠ j}, pAliceWeight G (sh i) (q i.val).1) *
            ∏ i : {i : {i // i ∉ C} // i ≠ j}, pBobWeight G (sh i) (q i.val).2) := by
          rw [hprod_mul]
    _ = _ := by ring

omit [Fintype A] [Fintype B] in
/-- Stage 1 + Stage 2 combined for projection games: answer-size-independent embedding of `G` into
`G.pow n` conditioned on `W_C`. -/
private theorem proj_exists_isEmbeddable_filter_questions [Finite B] [Nonempty B]
    {G : TwoProverGame X Y A B} (hproj : IsProjectionGame G) {n : ℕ} {C : Finset (Fin n)}
    {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∃ ε : {i // i ∉ C} → ℝ,
      (∀ j, IsEmbeddable G.questions
        (((G.pow n).questions.filter (G.winsOn ha hb C) hC).map
          fun (x, y) => ((x j, y j), (x, y))) (ε j)) ∧
      ∑ j, ε j ≤ 27 / Real.sqrt 2 *
        Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C)) := by
  classical
  let _ := Fintype.ofFinite B
  let J (j : {i // i ∉ C}) : PMF ((X × Y) × ProjShared X Y B C j) :=
    (condLaw G C ha hb hC).map fun ω => (ω.2 j, projShared hb j ω)
  let ε₁ (j : {i // i ∉ C}) : ℝ :=
    dist (J j) (withKernel G.questions fun xy => condX (J j) xy.1)
  let ε₂ (j : {i // i ∉ C}) : ℝ :=
    dist (J j) (withKernel G.questions fun xy => condY (J j) xy.2)
  let ε (j : {i // i ∉ C}) : ℝ := 7 * ε₁ j + 2 * ε₂ j
  have hE₁ : ∑ j, ε₁ j ≤ 3 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
    have hpt : ∀ j, ε₁ j ≤
        dist (J j) (((condLaw G C ha hb hC).map fun ω =>
            (reveal true (ω.2 j), projShared hb j ω)).bind fun (r, s) =>
              (pairGiven G r).map (·, s)) +
          dist ((condLaw G C ha hb hC).map fun ω => ω.2 j) G.questions := by
      intro j
      have h := dist_withKernel_condX_le (J j) G.questions
        (fun x => conditionalSnd G.questions x) (bind_pairGiven_inl G)
      have hR : (((J j).map (Prod.map Prod.fst id)).bind fun (x, s) =>
            (conditionalSnd G.questions x).map fun y => ((x, y), s)) =
          ((condLaw G C ha hb hC).map fun ω => (reveal true (ω.2 j), projShared hb j ω)).bind
            fun (r, s) => (pairGiven G r).map (·, s) := by
        simp only [J, PMF.map_comp, PMF.bind_map, Function.comp_def, reveal_true, pairGiven]
        rfl
      have hJ : (J j).map Prod.fst = (condLaw G C ha hb hC).map fun ω => ω.2 j := PMF.map_comp _ _ _
      rw [hR, hJ] at h
      exact h.trans (add_le_add_right (dist_map_le _ _ _) _)
    calc ∑ j, ε₁ j ≤ _ := Finset.sum_le_sum fun j _ => hpt j
      _ = _ := Finset.sum_add_distrib
      _ ≤ 2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) +
            Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) :=
          add_le_add (sum_dist_projShared_alice_le hproj hC) (sum_dist_map_condLaw_pair_le hC)
      _ = _ := by ring
  have hE₂ : ∑ j, ε₂ j ≤ 3 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
    have hpt : ∀ j, ε₂ j ≤
        dist (J j) (((condLaw G C ha hb hC).map fun ω =>
            (reveal false (ω.2 j), projShared hb j ω)).bind fun (r, s) =>
              (pairGiven G r).map (·, s)) +
          dist ((condLaw G C ha hb hC).map fun ω => ω.2 j) G.questions := by
      intro j
      have h := dist_withKernel_condY_le (J j) G.questions
        (fun y => conditionalSnd (G.questions.map Prod.swap) y) (bind_pairGiven_inr G)
      have hR : (((J j).map (Prod.map Prod.snd id)).bind fun (y, s) =>
            (conditionalSnd (G.questions.map Prod.swap) y).map fun x => ((x, y), s)) =
          ((condLaw G C ha hb hC).map fun ω => (reveal false (ω.2 j), projShared hb j ω)).bind
            fun (r, s) => (pairGiven G r).map (·, s) := by
        simp only [J, PMF.map_comp, PMF.bind_map, Function.comp_def, reveal_false, pairGiven]
        rfl
      have hJ : (J j).map Prod.fst = (condLaw G C ha hb hC).map fun ω => ω.2 j := PMF.map_comp _ _ _
      rw [hR, hJ] at h
      exact h.trans (add_le_add_right (dist_map_le _ _ _) _)
    calc ∑ j, ε₂ j ≤ _ := Finset.sum_le_sum fun j _ => hpt j
      _ = _ := Finset.sum_add_distrib
      _ ≤ 2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) +
            Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) :=
          add_le_add (sum_dist_projShared_bob_le hC) (sum_dist_map_condLaw_pair_le hC)
      _ = _ := by ring
  refine ⟨ε, fun j => ?_, ?_⟩
  · -- Stage 1: embed `G.questions` into `(J j).map (z ↦ (z.1, (z.2, z.2)))` with error `ε j`.
    have hstage1 : IsEmbeddable G.questions ((J j).map fun z => (z.1, (z.2, z.2))) (ε j) :=
      isEmbeddable_diag_of_dist_le (J j) G.questions le_rfl le_rfl
    -- Stage 2: exact embedding into full question tuples via product factorization.
    have hstage2 :
        IsEmbeddable
          (((condLaw G C ha hb hC).map fun ω =>
            ((((ω.2 j).1, projShared hb j ω), ((ω.2 j).2, projShared hb j ω)),
              (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2))).map Prod.fst)
          ((condLaw G C ha hb hC).map fun ω =>
            ((((ω.2 j).1, projShared hb j ω), ((ω.2 j).2, projShared hb j ω)),
              (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2))) 0 :=
      isEmbeddable_map_fst_of_apply_eq_mul _ (pPairFactor G ha hb j) (pAliceFactor G ha j)
        (pBobFactor G hb j)
        (fun (x, s) xs => by
          simp only [pAliceFactor]; split_ifs
          · exact ENNReal.prod_ne_top fun _ _ => pAliceWeight_ne_top G _ _
          · exact ENNReal.zero_ne_top)
        (fun (y, t) ys => by
          simp only [pBobFactor]; split_ifs
          · exact ENNReal.prod_ne_top fun _ _ => pBobWeight_ne_top G _ _
          · exact ENNReal.zero_ne_top)
        fun (x, s) (y, t) xs ys => map_condLaw_projShared_apply j hC x s y t xs ys
    have hcomp := hstage1.trans (by
      convert hstage2 using 1
      simp only [J, PMF.map_comp, Function.comp_def])
    rw [add_zero] at hcomp
    have hforget := hcomp.map (fun _ (_, xs) => xs) (fun _ (_, ys) => ys)
    convert hforget using 1
    rw [← map_condLaw_questions hC]
    simp only [PMF.map_comp, Function.comp_def]
  · calc ∑ j, ε j = 7 * ∑ j, ε₁ j + 2 * ∑ j, ε₂ j := by
          simp only [ε, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 7 * (3 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2)) +
            2 * (3 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2)) := by linarith
      _ = 27 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by ring
      _ = 27 / Real.sqrt 2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C)) := by
          rw [Real.sqrt_div (by
            have hle : G.winProbOn ha hb C ≤ 1 := by
              simpa [TwoProverGame.winProbOn_empty] using
                G.winProbOn_anti ha hb (Finset.empty_subset C)
            have hpos : 0 < G.winProbOn ha hb C := by
              rw [← toOuterMeasure_sampleLaw_winsOnSample]
              exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr
                (exists_mem_winsOnSample_support hC)
            have hlog : 0 ≤ Real.log (1 / G.winProbOn ha hb C) :=
              Real.log_nonneg ((one_le_div hpos).mpr hle)
            positivity)]
          ring

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
/-- Answer-size-independent step inequality for projection games: for any proper subset `C ⊊ univ`,
some free coordinate `j ∉ C` satisfies
`Pr[W_{C ∪ {j}}] ≤ Pr[W_C] (v(G) + (27/√2) √(ln(1 / Pr[W_C]) / (n - #C)))`. -/
theorem proj_exists_winProbOn_insert_le [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B]
    {G : TwoProverGame X Y A B} (hproj : IsProjectionGame G) {n : ℕ}
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) {C : Finset (Fin n)}
    (hCu : C ≠ Finset.univ) :
    ∃ j ∉ C, G.winProbOn ha hb (insert j C) ≤ G.winProbOn ha hb C *
      (G.value + 27 / Real.sqrt 2 *
        Real.sqrt (Real.log (1 / G.winProbOn ha hb C) / (n - #C))) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have hne : Cᶜ.Nonempty := (Finset.compl_ne_univ_iff_nonempty Cᶜ).mp (by rwa [compl_compl])
  by_cases hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support
  · obtain ⟨ε, hemb, hsum⟩ := proj_exists_isEmbeddable_filter_questions hproj hC
    have hcard_pos : (0 : ℝ) < (#Cᶜ : ℝ) := by exact_mod_cast hne.card_pos
    have hex_avg : ∃ j : {i // i ∉ C},
        ε j ≤ (27 / Real.sqrt 2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C))) / #Cᶜ := by
      by_contra hall
      push Not at hall
      have hgt := Finset.sum_lt_sum_of_nonempty
        (s := (Finset.univ : Finset {i // i ∉ C}))
        (by obtain ⟨i, hi⟩ := hne; exact ⟨⟨i, Finset.mem_compl.mp hi⟩, Finset.mem_univ _⟩)
        (fun j _ => hall j)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgt
      have hcard_eq : (Fintype.card {i // i ∉ C} : ℝ) = (#Cᶜ : ℝ) := by
        simp [← Finset.mem_compl]
      have hcancel : (#Cᶜ : ℝ) *
          ((27 / Real.sqrt 2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C))) / #Cᶜ) =
          27 / Real.sqrt 2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C)) :=
        mul_div_cancel₀ _ hcard_pos.ne'
      rw [hcard_eq, hcancel] at hgt
      linarith
    obtain ⟨j, hj⟩ := hex_avg
    have hstep := G.winProbOn_insert_le ha hb C j.val hC (hemb j)
    refine ⟨j.val, j.property,
      hstep.trans (mul_le_mul_of_nonneg_left ?_ (G.winProbOn_nonneg ha hb C))⟩
    have hsub : (n : ℝ) - (#C : ℝ) = (#Cᶜ : ℝ) := by
      have h1 := Finset.card_add_card_compl C
      simp only [Fintype.card_fin] at h1
      have : (#C : ℝ) + (#Cᶜ : ℝ) = (n : ℝ) := by exact_mod_cast h1
      linarith
    rw [hsub]
    have hlog_nn : 0 ≤ Real.log (1 / G.winProbOn ha hb C) := by
      have hle : G.winProbOn ha hb C ≤ 1 := by
        simpa [TwoProverGame.winProbOn_empty] using G.winProbOn_anti ha hb (Finset.empty_subset C)
      have hpos : 0 < G.winProbOn ha hb C := by
        rw [← toOuterMeasure_sampleLaw_winsOnSample]
        exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr
          (exists_mem_winsOnSample_support hC)
      exact Real.log_nonneg ((one_le_div hpos).mpr hle)
    have hsqrt_eq : Real.sqrt ((#Cᶜ : ℝ) * Real.log (1 / G.winProbOn ha hb C)) / (#Cᶜ : ℝ) =
        Real.sqrt (Real.log (1 / G.winProbOn ha hb C) / (#Cᶜ : ℝ)) := by
      rw [Real.sqrt_mul hcard_pos.le, Real.sqrt_div hlog_nn]
      have hsq : Real.sqrt (#Cᶜ : ℝ) * Real.sqrt (#Cᶜ : ℝ) = (#Cᶜ : ℝ) :=
        Real.mul_self_sqrt hcard_pos.le
      have hspos : Real.sqrt (#Cᶜ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
      calc Real.sqrt (#Cᶜ : ℝ) * Real.sqrt (Real.log (1 / G.winProbOn ha hb C)) / (#Cᶜ : ℝ)
          = Real.sqrt (#Cᶜ : ℝ) * Real.sqrt (Real.log (1 / G.winProbOn ha hb C)) /
              (Real.sqrt (#Cᶜ : ℝ) * Real.sqrt (#Cᶜ : ℝ)) := by rw [hsq]
        _ = Real.sqrt (Real.log (1 / G.winProbOn ha hb C)) / Real.sqrt (#Cᶜ : ℝ) := by
            field_simp [hspos]
    have hrew : (27 / Real.sqrt 2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C))) / #Cᶜ =
        27 / Real.sqrt 2 * Real.sqrt (Real.log (1 / G.winProbOn ha hb C) / #Cᶜ) := by
      rw [mul_div_assoc, hsqrt_eq]
    linarith
  · -- Zero probability on `C`: both sides vanish.
    obtain ⟨j, hj⟩ := hne
    have hzero : G.winProbOn ha hb C = 0 := by
      rw [TwoProverGame.winProbOn]
      have : ((G.pow n).questions.toOuterMeasure (G.winsOn ha hb C)).toReal = 0 := by
        by_contra hne0
        have hpos : 0 < ((G.pow n).questions.toOuterMeasure (G.winsOn ha hb C)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne0)
        exact hC ((Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos)
      exact this
    have hzero' : G.winProbOn ha hb (insert j C) = 0 :=
      le_antisymm ((G.winProbOn_anti ha hb (Finset.subset_insert j C)).trans hzero.le)
        (G.winProbOn_nonneg ha hb _)
    exact ⟨j, Finset.mem_compl.mp hj, by simp [hzero, hzero']⟩

end ProjectionEmbedding

/-- Answer-size-independent parallel repetition theorem for projection games:
for every finite projection game `G` with `G.value ≤ 1 - ε` (`0 ≤ ε ≤ 1`), for every `n : ℕ`,
`(G.pow n).value ≤ Real.exp (-(ε ^ 2 * n / 3200))`. -/
theorem proj_value_pow_le_of_value_le {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] {G : TwoProverGame X Y A B} (hproj : IsProjectionGame G)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hv : G.value ≤ 1 - ε) (n : ℕ) :
    (G.pow n).value ≤ Real.exp (-(ε ^ 2 * (n : ℝ) / 3200)) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  obtain ⟨ha, hb, hval⟩ := (G.pow n).exists_winProb_eq_value
  rw [← hval]
  -- Handle `n = 0`, `n = 1`, and `ε = 0` directly; for `n ≥ 2` run the greedy coordinate chain.
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_div, neg_zero, Real.exp_zero]
    exact (G.pow n).winProb_le_one ha hb
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero]
      exact (G.pow 0).winProb_le_one ha hb
    · -- `n = 1`: `(G.pow 1).winProb ≤ G.value ≤ 1 - ε ≤ exp(-ε) ≤ exp(-ε² / 3200)`.
      have h1 : (G.pow 1).winProb ha hb ≤ G.value := by
        have hstep := proj_exists_winProbOn_insert_le hproj ha hb (C := ∅)
          (by intro h; have := congrArg Finset.card h; simp at this)
        obtain ⟨j, _, hj⟩ := hstep
        have huniv : insert j (∅ : Finset (Fin 1)) = Finset.univ := by
          ext i; simp [Fin.eq_zero i, Fin.eq_zero j]
        rw [huniv, TwoProverGame.winProbOn_univ, TwoProverGame.winProbOn_empty] at hj
        simpa using hj
      have hexp1 : 1 - ε ≤ Real.exp (-ε) := by
        have := Real.add_one_le_exp (-ε); linarith
      have hexp2 : Real.exp (-ε) ≤ Real.exp (-(ε ^ 2 * ((1 : ℕ) : ℝ) / 3200)) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith)
      exact h1.trans (hv.trans (hexp1.trans hexp2))
  · -- `n ≥ 2`: recursively build `C₀ = ∅ ⊂ C₁ ⊂ ... ⊂ C_M` for `M = n / 2` using the step lemma.
    set M : ℕ := n / 2
    have hM_le : M ≤ n := Nat.div_le_self n 2
    have h2M : 2 * M ≤ n := Nat.mul_div_le n 2
    have hM_ge : (n : ℝ) / 3 ≤ (M : ℝ) := by
      have : n ≤ 3 * M := by omega
      have : (n : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast this
      linarith
    -- Build a chain `C : ℕ → Finset (Fin n)` with `#(C m) = m` for `m ≤ M` and step bound.
    have hchain : ∃ C : ℕ → Finset (Fin n),
        C 0 = ∅ ∧
        (∀ m ≤ M, (C m).card = m) ∧
        (∀ m < M, C m ⊆ C (m + 1)) ∧
        (∀ m < M, G.winProbOn ha hb (C (m + 1)) ≤ G.winProbOn ha hb (C m) *
          (G.value + 27 / Real.sqrt 2 *
            Real.sqrt (Real.log (1 / G.winProbOn ha hb (C m)) / ((n : ℝ) - m)))) := by
      -- Construct by recursion on `m`.
      let step : Finset (Fin n) → Finset (Fin n) := fun S =>
        if h : S ≠ Finset.univ then
          insert (proj_exists_winProbOn_insert_le hproj ha hb h).choose S
        else S
      let C : ℕ → Finset (Fin n) := fun m => Nat.rec ∅ (fun _ S => step S) m
      have hstep_eq (S : Finset (Fin n)) (h : S ≠ Finset.univ) :
          step S = insert (proj_exists_winProbOn_insert_le hproj ha hb h).choose S := by
        dsimp only [step]
        split_ifs
        rfl
      have hcard : ∀ m ≤ M, (C m).card = m := by
        intro m hm
        induction m with
        | zero => simp [C]
        | succ m ih =>
          have hmM : m < M := hm
          have hcm : (C m).card = m := ih hmM.le
          have hne : C m ≠ Finset.univ := by
            intro h; have := congrArg Finset.card h; simp [hcm] at this; omega
          change (step (C m)).card = m + 1
          rw [hstep_eq (C m) hne]
          have hnot : (proj_exists_winProbOn_insert_le hproj ha hb hne).choose ∉ C m :=
            (proj_exists_winProbOn_insert_le hproj ha hb hne).choose_spec.1
          rw [Finset.card_insert_of_notMem hnot, hcm]
      refine ⟨C, rfl, hcard, ?_, ?_⟩
      · intro m hm
        have hcm := hcard m hm.le
        have hne : C m ≠ Finset.univ := by
          intro h; have := congrArg Finset.card h; simp [hcm] at this; omega
        change C m ⊆ step (C m)
        rw [hstep_eq (C m) hne]
        exact Finset.subset_insert _ _
      · intro m hm
        have hcm := hcard m hm.le
        have hne : C m ≠ Finset.univ := by
          intro h; have := congrArg Finset.card h; simp [hcm] at this; omega
        change G.winProbOn ha hb (step (C m)) ≤ _
        rw [hstep_eq (C m) hne]
        have hspec := (proj_exists_winProbOn_insert_le hproj ha hb hne).choose_spec.2
        simpa only [hcm] using hspec
    obtain ⟨C, hC0, hCcard, hCsub, hCstep⟩ := hchain
    let p : ℕ → ℝ := fun m => G.winProbOn ha hb (C m)
    have hp0 : p 0 = 1 := by simp [p, hC0, TwoProverGame.winProbOn_empty]
    have hp_anti : ∀ m₁ m₂, m₁ ≤ m₂ → m₂ ≤ M → p m₂ ≤ p m₁ := by
      intro m₁ m₂ h12 h2M'
      induction h12 with
      | refl => exact le_rfl
      | @step k hk ih =>
        have hkM : k < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) h2M'
        exact (G.winProbOn_anti ha hb (hCsub k hkM)).trans (ih (Nat.le_of_succ_le h2M'))
    have hwin_le_pM : (G.pow n).winProb ha hb ≤ p M := by
      rw [← TwoProverGame.winProbOn_univ]
      exact G.winProbOn_anti ha hb (Finset.subset_univ _)
    -- Case split: either `p M ≤ exp(-ε² n / 3200)` already, or `p m > exp(...)` for all `m ≤ M`.
    by_cases hdone : p M ≤ Real.exp (-(ε ^ 2 * (n : ℝ) / 3200))
    · exact hwin_le_pM.trans hdone
    · push Not at hdone
      have hstep_half : ∀ m < M, p (m + 1) ≤ p m * (1 - ε / 2) := by
        intro m hm
        have hpm_gt : Real.exp (-(ε ^ 2 * (n : ℝ) / 3200)) < p m :=
          hdone.trans_le (hp_anti m M hm.le le_rfl)
        have hpm_pos : 0 < p m := lt_trans (Real.exp_pos _) hpm_gt
        have hlog_lt : Real.log (1 / p m) ≤ ε ^ 2 * (n : ℝ) / 3200 := by
          rw [one_div, Real.log_inv]
          have h1 : -(ε ^ 2 * (n : ℝ) / 3200) < Real.log (p m) := by
            rw [← Real.log_exp (-(ε ^ 2 * (n : ℝ) / 3200))]
            exact Real.log_lt_log (Real.exp_pos _) hpm_gt
          linarith
        have hden : (n : ℝ) / 2 ≤ (n : ℝ) - (m : ℝ) := by
          have hm2 : 2 * m ≤ n := by omega
          have : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm2
          linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hfrac : Real.log (1 / p m) / ((n : ℝ) - (m : ℝ)) ≤ ε ^ 2 / 1600 := by
          have h1 : Real.log (1 / p m) / ((n : ℝ) - (m : ℝ)) ≤
              (ε ^ 2 * (n : ℝ) / 3200) / ((n : ℝ) / 2) :=
            div_le_div₀ (by positivity) hlog_lt (by positivity) hden
          have h2 : (ε ^ 2 * (n : ℝ) / 3200) / ((n : ℝ) / 2) = ε ^ 2 / 1600 := by
            field_simp [hn_pos.ne']; ring
          linarith
        have hsqrt : Real.sqrt (Real.log (1 / p m) / ((n : ℝ) - (m : ℝ))) ≤ ε / 40 := by
          have hsq : Real.sqrt (ε ^ 2 / 1600) = ε / 40 := by
            rw [show ε ^ 2 / 1600 = (ε / 40) ^ 2 by ring, Real.sqrt_sq (by positivity)]
          rw [← hsq]
          exact Real.sqrt_le_sqrt hfrac
        have h27 : 27 / Real.sqrt 2 ≤ 20 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          have hsq2 : (27 : ℝ) ^ 2 ≤ (20 * Real.sqrt 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        have herr : 27 / Real.sqrt 2 *
            Real.sqrt (Real.log (1 / p m) / ((n : ℝ) - (m : ℝ))) ≤ ε / 2 := by
          calc 27 / Real.sqrt 2 * Real.sqrt (Real.log (1 / p m) / ((n : ℝ) - (m : ℝ)))
              ≤ 20 * (ε / 40) := mul_le_mul h27 hsqrt (Real.sqrt_nonneg _) (by norm_num)
            _ = ε / 2 := by ring
        have hst := hCstep m hm
        exact hst.trans (mul_le_mul_of_nonneg_left (by linarith) hpm_pos.le)
      -- By induction, `p M ≤ (1 - ε / 2) ^ M`.
      have hpM_le : p M ≤ (1 - ε / 2) ^ M := by
        have hind : ∀ m ≤ M, p m ≤ (1 - ε / 2) ^ m := by
          intro m hm
          induction m with
          | zero => simp [hp0]
          | succ m ih =>
            have h1 := hstep_half m hm
            have h2 := ih (Nat.le_of_succ_le hm)
            have hnn : 0 ≤ 1 - ε / 2 := by linarith
            calc p (m + 1) ≤ p m * (1 - ε / 2) := h1
              _ ≤ (1 - ε / 2) ^ m * (1 - ε / 2) := mul_le_mul_of_nonneg_right h2 hnn
              _ = (1 - ε / 2) ^ (m + 1) := (pow_succ _ _).symm
        exact hind M le_rfl
      have hpow_exp : (1 - ε / 2) ^ M ≤ Real.exp (-(ε ^ 2 * (n : ℝ) / 3200)) := by
        have h1 : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
          have := Real.add_one_le_exp (-(ε / 2)); linarith
        have h2 : (1 - ε / 2) ^ M ≤ Real.exp (-(ε / 2) * (M : ℝ)) := by
          calc (1 - ε / 2) ^ M ≤ (Real.exp (-(ε / 2))) ^ M :=
                pow_le_pow_left₀ (by linarith) h1 M
            _ = Real.exp ((M : ℝ) * (-(ε / 2))) := (Real.exp_natCast_mul _ _).symm
            _ = Real.exp (-(ε / 2) * (M : ℝ)) := by ring_nf
        refine h2.trans (Real.exp_le_exp.mpr ?_)
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        nlinarith [hM_ge, hε2, hεpos]
      exact hwin_le_pM.trans (hpM_le.trans hpow_exp)

end Cslib.PCP.ParallelRepetition
