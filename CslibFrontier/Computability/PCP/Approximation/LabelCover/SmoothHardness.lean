/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Smooth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import CslibFrontier.Computability.PCP.Encoded.Deloop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-time hardness of smooth, large-image Label Cover

This module certifies polynomial-time compilation of `Cslib.PCP.Encoded.LabelCoverSmooth.reduce`
and composes it with loop removal (`Cslib.PCP.Encoded.Graph.deloop`), parallel repetition
(`Cslib.PCP.Encoded.LabelCoverRepetition.pow`), and `Cslib.Complexity.GapTwoCSP_npHard` to prove
NP-hardness of smooth, large-image Label Cover (`Cslib.Complexity.GapSmoothLabelCover`) for every
soundness `s ∈ (0, 1)`, smoothness `ζ > 0`, and minimum projection image cardinality `minImg`.

1. **Polynomial-time certification**: for each fixed `k`, listing all `k`-tuples of a framed list
   as finite tables (`encPi`) is polynomial-time (`LabelCoverSmooth.isPolyTime_tuples`). For each
   fixed finite alphabet `α`, pair list `pairs`, symbols `a, b`, and smoothness parameter `t`,
   `LabelCoverSmooth.reduce pairs a b t` is polynomial-time from `Graph.encoding encConstraintTable`
   to `Graph.encoding (encPi (encSmoothRight t encA))` (`LabelCoverSmooth.isPolyTime_reduce`),
   matching the input encoding of `LabelCoverRepetition.isPolyTime_pow`.
2. **Smooth, large-image Label Cover hardness**: `GapSmoothLabelCover β γ s ζ minImg` restricts
   `GapLabelCover β γ 1 s` to `ζ`-smooth instances whose edge projections all have image size at
   least `minImg`. Composing `Graph.deloop`, `LabelCoverSmooth.reduce`, and
   `LabelCoverRepetition.pow k` reduces `GapTwoCSP α (1 - ε)` (`0 < ε ≤ 1 / 2`) to
   `GapSmoothLabelCover` with smoothness `1 / (t + 1)`, image size `((|α| ^ 2) ^ t) ^ k`, and
   Holenstein's explicit soundness bound (`polyTimeReducible_GapTwoCSP_GapSmoothLabelCover_pow`).
   Instantiating with `GapTwoCSP_npHard` gives explicit parameter hardness
   (`GapSmoothLabelCover_npHard_pow`) and arbitrary-parameter existential hardness
   (`exists_GapSmoothLabelCover_npHard`).

**Scope.** This module supplies the NP-hard smooth, large-image Label Cover source problem for
Håstad's Theorem 6.5 (perfect-completeness MAX-E3SAT hardness, #8364), with Holenstein's explicit
parallel-repetition constants [Holenstein2009] on top of Dinur's PCP [Dinur2007]; the downstream
MAX-E3SAT reduction is not proved here.

## Main definitions

* `Cslib.PCP.Encoded.LabelCoverSmooth.encSmoothRight`: encoding of right labels
  `(Fin t → α × α) × α` of the smooth incidence graph.
* `Cslib.Complexity.GapSmoothLabelCover`: promise problem for smooth, large-image Label Cover.

## Main results

* `Cslib.PCP.Encoded.LabelCoverSmooth.isPolyTime_tuples`: polynomial-time `k`-tuple enumeration.
* `Cslib.PCP.Encoded.LabelCoverSmooth.isPolyTime_reduce`: polynomial-time smooth incidence
  reduction.
* `Cslib.Complexity.polyTimeReducible_GapTwoCSP_GapSmoothLabelCover_pow`: binary CSP reduces to
  `k`-fold repeated smooth, large-image Label Cover.
* `Cslib.Complexity.GapSmoothLabelCover_npHard_pow`: explicit NP-hardness at smoothness
  `1 / (t + 1)`, image size `(128 ^ (2 * t)) ^ k`, and Holenstein soundness.
* `Cslib.Complexity.exists_GapSmoothLabelCover_npHard`: NP-hardness of
  `GapSmoothLabelCover β γ s ζ minImg` for arbitrary `s ∈ (0, 1)`, `ζ > 0`, and `minImg`.

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001]
* [R. Raz, *A parallel repetition theorem*][Raz1998]
* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
* [I. Dinur, *The PCP theorem by gap amplification*][Dinur2007]
-/

public section

namespace Cslib.PCP.Encoded.LabelCoverSmooth

open Turing.MultiTapeTM ComputableInPolyTime

/-- Encoding of a right label `(z, c) : (Fin t → α × α) × α` of the smooth incidence graph:
the framed `t`-tuple table of symbol pairs (each pair framed on its first component and unframed
on its second), followed by the unframed endpoint symbol `c`. -/
noncomputable abbrev encSmoothRight {α : Type} (t : ℕ) (encA : α ↪ List Bool) :
    (Fin t → α × α) × α ↪ List Bool :=
  encProd (encPi (encProd encA encA)) encA

private theorem isPolyTime_tupleCode {ι : Type} {encIn : ι ↪ List Bool} :
    ∀ (k : ℕ) {f : ι → Fin k → ℕ},
      (∀ i, ComputableInPolyTime (fun x => f x i) encIn encUnary) →
      ComputableInPolyTime (fun x => LabelCoverRepetition.tupleCode k (f x)) encIn encUnary
  | 0, _, _ => const 0
  | k + 1, _, hf =>
    unary_pair.comp ((hf 0).prod (isPolyTime_tupleCode k fun j => hf j.succ))

/-- For each fixed `k`, enumerating all `k`-tuples of entries of a framed list as fixed-length
finite tables (`encPi`) is polynomial-time. -/
@[fun_prop]
theorem isPolyTime_tuples {α : Type} (encA : α ↪ List Bool) :
    ∀ k : ℕ, ComputableInPolyTime (LabelCoverRepetition.tuples (α := α) k)
      (encList encA) (encList (encPi encA))
  | 0 => const [Fin.elim0]
  | k + 1 => by
    have hcons : ComputableInPolyTime (fun p : α × (Fin k → α) => Fin.cons p.1 p.2)
        (encProd encA (encPi encA)) (encPi encA) :=
      pi fun i => Fin.cases (fst encA (encPi encA))
        (fun j => (pi_apply encA j).comp (snd encA (encPi encA))) i
    have ih := isPolyTime_tuples encA k
    change ComputableInPolyTime
      (fun l : List α => l.flatMap fun a => (LabelCoverRepetition.tuples k l).map (Fin.cons a))
      (encList encA) (encList (encPi encA))
    refine flatMapWithInput id' (mapWithInput (ih.comp (fst (encList encA) encA)) ?_)
    exact hcons.comp (((snd (encList encA) encA).comp (fst _ _)).prod (snd _ _))

private theorem isPolyTime_smoothEdge {α : Type} [Fintype α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) (encA : α ↪ List Bool) (j : Fin (t + 1)) (s : Bool) :
    ComputableInPolyTime
      (fun e : Fin (t + 1) → Edge (α → α → Bool) × ℕ => smoothEdge pairs fallback e j s)
      (encPi (encProd (Edge.encoding encConstraintTable) encUnary))
      (Edge.encoding (encPi (encSmoothRight t encA))) := by
  let encE := encProd (Edge.encoding (encConstraintTable (α := α))) encUnary
  have hsrc := isPolyTime_tupleCode (t + 1)
    (f := fun e : Fin (t + 1) → Edge (α → α → Bool) × ℕ => fun i => (e i).2)
    fun i => (snd _ _).comp (pi_apply encE i)
  have hsub := isPolyTime_tupleCode t
    (f := fun e : Fin (t + 1) → Edge (α → α → Bool) × ℕ => fun r => (e (j.succAbove r)).2)
    fun r => (snd _ _).comp (pi_apply encE (j.succAbove r))
  have hej : ComputableInPolyTime
      (fun e : Fin (t + 1) → Edge (α → α → Bool) × ℕ => (e j).1)
      (encPi encE) (Edge.encoding encConstraintTable) := (fst _ _).comp (pi_apply encE j)
  have hend : ComputableInPolyTime
      (fun e : Fin (t + 1) → Edge (α → α → Bool) × ℕ => if s then (e j).1.dst else (e j).1.src)
      (encPi encE) encUnary := by
    cases s
    · exact Edge.encoding_src_polyTime _ hej
    · exact Edge.encoding_dst_polyTime _ hej
  have hdst := unary_pair.comp ((const j.val).prod (unary_pair.comp (hsub.prod hend)))
  have hcon : ComputableInPolyTime
      (fun R : α → α → Bool => fun y : Fin (t + 1) → α × α =>
        (fun r : Fin t => y (j.succAbove r),
          if s then (LabelCoverIncidence.repair pairs fallback R (y j)).2
          else (LabelCoverIncidence.repair pairs fallback R (y j)).1))
      encConstraintTable (encPi (encSmoothRight t encA)) := of_finite _
  exact Edge.encoding_mk_polyTime _ hsrc hdst
    (hcon.comp (Edge.encoding_constraint_polyTime _ hej))

private theorem isPolyTime_smoothIncidence {α : Type} [Fintype α] (pairs : List (α × α))
    (fallback : α × α) (t : ℕ) (encA : α ↪ List Bool) :
    ComputableInPolyTime (smoothIncidence pairs fallback t)
      (Graph.encoding encConstraintTable) (Graph.encoding (encPi (encSmoothRight t encA))) := by
  let encG := Graph.encoding (encConstraintTable (α := α))
  let encE := encProd (Edge.encoding (encConstraintTable (α := α))) encUnary
  have hedges := Graph.encoding_edges_polyTime (encConstraintTable (α := α)) id'
  have hlen : ComputableInPolyTime (fun G : Graph (α → α → Bool) => G.edges.length)
      encG encUnary := (length_list _).comp hedges
  have hc1 := isPolyTime_tupleCode (t + 1)
    (f := fun G : Graph (α → α → Bool) => fun _ => G.edges.length) fun _ => hlen
  have hc2 := isPolyTime_tupleCode t
    (f := fun G : Graph (α → α → Bool) => fun _ => G.edges.length) fun _ => hlen
  have hverts := unary_add.comp
    ((unary_max.comp (hc1.prod (unary_pair.comp
      ((const t).prod (unary_pair.comp (hc2.prod (Graph.encoding_vertices_polyTime _ id'))))))).prod
      (const 1))
  have htuples := (isPolyTime_tuples encE (t + 1)).comp ((zipIdx _).comp hedges)
  have hblock := flatMapConst (List.finRange (t + 1)) fun j _ =>
    (isPolyTime_smoothEdge pairs fallback t encA j false).cons'
      ((isPolyTime_smoothEdge pairs fallback t encA j true).cons' (const []))
  exact Graph.encoding_mk_polyTime _ hverts
    (flatMapWithInput htuples (hblock.comp (snd encG (encPi encE))))

/-- **The smooth, large-image incidence reduction is polynomial-time** for every fixed finite
alphabet `α`, pair list `pairs`, fallback symbols `a, b`, and smoothness parameter `t`, under the
framed graph and finite-table encodings. -/
@[fun_prop]
theorem isPolyTime_reduce {α : Type} [Fintype α] [DecidableEq α] (pairs : List (α × α))
    (a b : α) (t : ℕ) (encA : α ↪ List Bool) :
    ComputableInPolyTime (reduce pairs a b t)
      (Graph.encoding encConstraintTable) (Graph.encoding (encPi (encSmoothRight t encA))) := by
  have htest : ComputableInPolyTime (fun R : α → α → Bool => !(pairs.any fun p => R p.1 p.2))
      encConstraintTable encBool := of_finite _
  have hcond : ComputableInPolyTime
      (fun G : Graph (α → α → Bool) =>
        G.edges.any fun d => !(pairs.any fun p => d.constraint p.1 p.2))
      (Graph.encoding encConstraintTable) encBool :=
    anyWithInput (Graph.encoding_edges_polyTime encConstraintTable id')
      (htest.comp (Edge.encoding_constraint_polyTime encConstraintTable
        (snd (Graph.encoding encConstraintTable) (Edge.encoding encConstraintTable))))
  exact hcond.ite (const _) (isPolyTime_smoothIncidence pairs (a, a) t encA)

end Cslib.PCP.Encoded.LabelCoverSmooth

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- The gap problem of **smooth, large-image Label Cover** with left labels `β`, right labels `γ`,
perfect completeness `1`, soundness `s`, smoothness `ζ`, and minimum projection image cardinality
`minImg`: `GapLabelCover β γ 1 s` restricted to `ζ`-smooth instances in which every edge projection
has image of size at least `minImg`. -/
@[expose] noncomputable def GapSmoothLabelCover (β γ : Type) [Fintype β] [DecidableEq γ]
    (s ζ : ℝ) (minImg : ℕ) : PromiseProblem (Graph (β → γ)) :=
  (GapLabelCover β γ 1 s).restrict
    {g | g.IsSmooth ζ ∧ ∀ d ∈ g.edges, minImg ≤ (Finset.univ.image d.constraint).card}

/-- The yes-instances of `GapSmoothLabelCover` are the satisfiable `ζ`-smooth Label Cover
instances whose edge projections all have image cardinality at least `minImg`. -/
theorem mem_yes_GapSmoothLabelCover {β γ : Type} [Fintype β] [DecidableEq γ] {s ζ : ℝ}
    {minImg : ℕ} {g : Graph (β → γ)} :
    g ∈ (GapSmoothLabelCover β γ s ζ minImg).yes ↔
      (g.toGraph projectionEval).Satisfiable ∧ g.IsSmooth ζ ∧
        ∀ d ∈ g.edges, minImg ≤ (Finset.univ.image d.constraint).card := by
  rw [GapSmoothLabelCover, PromiseProblem.yes_restrict, Set.mem_inter_iff, GapLabelCover,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq, ← ConstraintGraph.unsatVal_eq_zero_iff]
  have := (g.toGraph projectionEval).unsatVal_nonneg
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩⟩

/-- For `s < 1`, the no-instances of `GapSmoothLabelCover` are the `ζ`-smooth, `minImg`-image
Label Cover instances whose satisfaction value `1 - unsatVal` is at most `s`. -/
theorem mem_no_GapSmoothLabelCover {β γ : Type} [Fintype β] [DecidableEq γ] {s ζ : ℝ}
    {minImg : ℕ} (hs : s < 1) {g : Graph (β → γ)} :
    g ∈ (GapSmoothLabelCover β γ s ζ minImg).no ↔
      1 - (g.toGraph projectionEval).unsatVal ≤ s ∧ g.IsSmooth ζ ∧
        ∀ d ∈ g.edges, minImg ≤ (Finset.univ.image d.constraint).card := by
  simp only [GapSmoothLabelCover, PromiseProblem.no_restrict, Set.mem_inter_iff, GapLabelCover,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => (1 : ℝ)) (s := fun _ => s) hs,
    Set.mem_ofPred_eq]

/-- **Binary CSP reduces to repeated smooth, large-image Label Cover.** For a finite alphabet `α`
with two distinct symbols, `0 < ε ≤ 1 / 2`, smoothness parameter `t`, and `k ≥ 1` parallel
repetition rounds, composing loop removal (`Graph.deloop`), smooth incidence
(`LabelCoverSmooth.reduce`), and `k`-fold repetition (`LabelCoverRepetition.pow k`) reduces
`GapTwoCSP α (1 - ε)` to `GapSmoothLabelCover` with smoothness `1 / (t + 1)`, projection image
cardinality at least `((|α| ^ 2) ^ t) ^ k`, and Holenstein soundness
`(1 - (ε / 2)³ / 6000) ^ (k / log₂ (|β₀| · |γ₀|))`. -/
theorem polyTimeReducible_GapTwoCSP_GapSmoothLabelCover_pow {α : Type} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (encA : α ↪ List Bool) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (t : ℕ) {k : ℕ} (hk : 0 < k) :
    PromiseProblem.PolyTimeReducible (Graph.encoding encConstraintTable)
      (Graph.encoding (encPi (encPi (LabelCoverSmooth.encSmoothRight t encA))))
      (GapTwoCSP α (1 - ε))
      (GapSmoothLabelCover
        (Fin k → Fin (t + 1) → α × α)
        (Fin k → (Fin t → α × α) × α)
        ((1 - (ε / 2) ^ 3 / 6000) ^
          ((k : ℝ) / Real.logb 2
            (Fintype.card (Fin (t + 1) → α × α) * Fintype.card ((Fin t → α × α) × α))))
        (1 / ((t : ℝ) + 1))
        (((Fintype.card α ^ 2) ^ t) ^ k)) := by
  let : Nonempty α := ⟨a⟩
  let pairs : List (α × α) := Finset.univ.toList
  have hpairs : ∀ p, p ∈ pairs := fun p => Finset.mem_toList.mpr (Finset.mem_univ p)
  have hcard :
      2 ≤ Fintype.card (Fin (t + 1) → α × α) * Fintype.card ((Fin t → α × α) × α) := by
    have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
    have hpos₁ : 0 < Fintype.card (Fin (t + 1) → α × α) := Fintype.card_pos
    have hpos₂ : 0 < Fintype.card (Fin t → α × α) := Fintype.card_pos
    rw [Fintype.card_prod, ← mul_assoc]
    exact h2.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hpos₁ hpos₂))
  set s := (1 - (ε / 2) ^ 3 / 6000) ^
    ((k : ℝ) / Real.logb 2
      (Fintype.card (Fin (t + 1) → α × α) * Fintype.card ((Fin t → α × α) × α))) with hs
  have hs1 : s < 1 := by
    have hlog : 0 < Real.logb 2
        (Fintype.card (Fin (t + 1) → α × α) * Fintype.card ((Fin t → α × α) × α)) :=
      Real.logb_pos one_lt_two (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hcard)
    have he0 : 0 < (ε / 2) ^ 3 := by positivity
    have he1 : (ε / 2) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [hs]
    exact Real.rpow_lt_one (by linarith) (by linarith) (div_pos (by exact_mod_cast hk) hlog)
  refine ⟨fun g => LabelCoverRepetition.pow k
      (LabelCoverSmooth.reduce pairs a b t (Graph.deloop g)),
    (LabelCoverRepetition.isPolyTime_pow (LabelCoverSmooth.encSmoothRight t encA) k).comp
      ((LabelCoverSmooth.isPolyTime_reduce pairs a b t encA).comp Graph.isPolyTime_deloop),
    fun g hg => ?_, fun g hg => ?_⟩
  · exact mem_yes_GapSmoothLabelCover.mpr
      ⟨LabelCoverRepetition.satisfiable_pow k
        (LabelCoverSmooth.satisfiable_reduce pairs hpairs a b t
          ((Graph.satisfiable_deloop_iff g).mpr (mem_yes_GapTwoCSP.mp hg))),
       LabelCoverRepetition.isSmooth_pow k
        (LabelCoverSmooth.isSmooth_reduce pairs a b t (Graph.deloop g)),
       LabelCoverRepetition.card_image_pow_ge k
        (LabelCoverSmooth.card_image_reduce_ge pairs a b t (Graph.deloop g))⟩
  · have hno := (mem_no_GapTwoCSP (by linarith)).mp hg
    have hgap := LabelCoverSmooth.min_half_unsatVal_le_reduce pairs a b (hpairs (b, b)) hab t
      (Graph.deloop g)
    rw [Graph.unsatVal_deloop] at hgap
    have hε_le : ε / 2 ≤
        ((LabelCoverSmooth.reduce pairs a b t (Graph.deloop g)).toGraph projectionEval).unsatVal :=
      (le_min (by linarith) (by linarith)).trans hgap
    exact (mem_no_GapSmoothLabelCover hs1).mpr
      ⟨LabelCoverRepetition.one_sub_unsatVal_pow_le
        (LabelCoverSmooth.noParallelEdges_reduce pairs a b t (Graph.isLoopless_deloop g))
        hcard hε_le k,
       LabelCoverRepetition.isSmooth_pow k
        (LabelCoverSmooth.isSmooth_reduce pairs a b t (Graph.deloop g)),
       LabelCoverRepetition.card_image_pow_ge k
        (LabelCoverSmooth.card_image_reduce_ge pairs a b t (Graph.deloop g))⟩

/-- **Smooth, large-image Label Cover is NP-hard at explicit Holenstein parameters** for every
`t : ℕ` and `k ≥ 1`: smoothness `1 / (t + 1)`, projection image cardinality at least
`(128 ^ (2 * t)) ^ k`, and soundness `(1 - 1 / (6000 * 2 ^ 186)) ^ (k / (28 * t + 21))`, over
`k`-tuples of the `t`-smooth incidence alphabets built from Dinur's `128`-symbol PCP alphabet
`Bool × (Fin 6 → Bool)` (`GapTwoCSP_npHard`). -/
theorem GapSmoothLabelCover_npHard_pow (t : ℕ) {k : ℕ} (hk : 0 < k) :
    PromiseProblem.NPHard
      (Graph.encoding
        (encPi (encPi (LabelCoverSmooth.encSmoothRight t (encProd encBool (encPi encBool))))))
      (GapSmoothLabelCover
        (Fin k → Fin (t + 1) → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool)))
        (Fin k → (Fin t → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool))) ×
          (Bool × (Fin 6 → Bool)))
        ((1 - 1 / (6000 * 2 ^ 186)) ^ ((k : ℝ) / (28 * (t : ℝ) + 21)))
        (1 / ((t : ℝ) + 1))
        ((128 ^ (2 * t)) ^ k)) := by
  let A := Bool × (Fin 6 → Bool)
  have hred := polyTimeReducible_GapTwoCSP_GapSmoothLabelCover_pow
    (false, fun _ : Fin 6 => false) (true, fun _ : Fin 6 => false)
    (fun h => Bool.noConfusion (congrArg Prod.fst h))
    (encProd encBool (encPi encBool)) (ε := 1 / 2 ^ 61) (by positivity) (by norm_num) t hk
  have hc : Fintype.card A = 2 ^ 7 := by
    simp only [A, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    norm_num
  have hlog :
      Real.logb 2 (Fintype.card (Fin (t + 1) → A × A) * Fintype.card ((Fin t → A × A) × A)) =
        28 * (t : ℝ) + 21 := by
    have hpow_nat :
        Fintype.card (Fin (t + 1) → A × A) * Fintype.card ((Fin t → A × A) × A) =
          2 ^ (28 * t + 21) := by
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, hc, ← pow_add, ← pow_mul]
      congr 1
      ring
    have hpow_real :
        (Fintype.card (Fin (t + 1) → A × A) : ℝ) * (Fintype.card ((Fin t → A × A) × A) : ℝ) =
          (2 : ℝ) ^ (28 * (t : ℝ) + 21) := by
      rw [← Nat.cast_mul, hpow_nat, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [hpow_real, Real.logb_rpow (by norm_num) (by norm_num)]
  have himg : ((Fintype.card A ^ 2) ^ t) ^ k = (128 ^ (2 * t)) ^ k := by
    rw [hc, show (2 ^ 7 : ℕ) = 128 by norm_num, ← pow_mul 128 2 t]
  rw [hlog, himg, show (1 - (1 / 2 ^ 61 / 2 : ℝ) ^ 3 / 6000) = 1 - 1 / (6000 * 2 ^ 186) by
    norm_num] at hred
  convert GapTwoCSP_npHard.trans hred

/-- **Smooth, large-image Label Cover is NP-hard at arbitrarily strong parameters**: for every
soundness `s ∈ (0, 1)`, smoothness `ζ > 0`, and minimum projection image cardinality `minImg : ℕ`,
there exist finite nonempty alphabets `β, γ` with decidable equality and an encoding `encG` such
that `GapSmoothLabelCover β γ s ζ minImg` is NP-hard. -/
theorem exists_GapSmoothLabelCover_npHard {s ζ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hζ : 0 < ζ)
    (minImg : ℕ) :
    ∃ (β γ : Type) (_ : Fintype β) (_ : DecidableEq β) (_ : Nonempty β)
      (_ : Fintype γ) (_ : DecidableEq γ) (_ : Nonempty γ) (encG : γ ↪ List Bool),
      PromiseProblem.NPHard (Graph.encoding (encPi encG))
        (GapSmoothLabelCover β γ s ζ minImg) := by
  let t : ℕ := max (Nat.ceil (1 / ζ)) 1
  have ht1 : 1 ≤ t := le_max_right _ _
  have hζ_le : 1 / ((t : ℝ) + 1) ≤ ζ := by
    have hceil : 1 / ζ ≤ t := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) + 1)]
    have := (div_le_iff₀ hζ).mp hceil
    linarith
  set c : ℝ := 1 - 1 / (6000 * 2 ^ 186) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    norm_num
  have hc1 : c < 1 := by
    rw [hc]
    norm_num
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs hc1
  let m : ℕ := max n minImg + 1
  let k : ℕ := (28 * t + 21) * m
  have hk : 0 < k := by positivity
  have hs_pow : c ^ ((k : ℝ) / (28 * (t : ℝ) + 21)) ≤ s := by
    have hdiv : (k : ℝ) / (28 * (t : ℝ) + 21) = (m : ℝ) := by
      have hden : (28 * (t : ℝ) + 21) ≠ 0 := by positivity
      rw [div_eq_iff hden]
      push_cast [k]
      ring
    rw [hdiv, Real.rpow_natCast]
    exact (pow_le_pow_of_le_one hc0 hc1.le ((le_max_left n minImg).trans (Nat.le_succ _))).trans
      hn.le
  have himg_le : minImg ≤ (128 ^ (2 * t)) ^ k := by
    have hbase : 2 ≤ 128 ^ (2 * t) :=
      (show 2 ≤ 128 ^ 1 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmk : minImg ≤ k :=
      ((le_max_right n minImg).trans (Nat.le_succ _)).trans
        (Nat.le_mul_of_pos_left m (by omega))
    exact hmk.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hbase k))
  let A := Bool × (Fin 6 → Bool)
  refine ⟨Fin k → Fin (t + 1) → A × A, Fin k → (Fin t → A × A) × A,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    encPi (LabelCoverSmooth.encSmoothRight t (encProd encBool (encPi encBool))), ?_⟩
  refine (GapSmoothLabelCover_npHard_pow t hk).mono (fun g hg => ?_) (fun g hg => ?_)
  · obtain ⟨hsat, hsm, himg⟩ := mem_yes_GapSmoothLabelCover.mp hg
    exact mem_yes_GapSmoothLabelCover.mpr
      ⟨hsat, hsm.mono hζ_le, fun d hd => himg_le.trans (himg d hd)⟩
  · have hlt : c ^ ((k : ℝ) / (28 * (t : ℝ) + 21)) < 1 := hs_pow.trans_lt hs1
    obtain ⟨hval, hsm, himg⟩ := (mem_no_GapSmoothLabelCover hlt).mp hg
    exact (mem_no_GapSmoothLabelCover hs1).mpr
      ⟨hval.trans hs_pow, hsm.mono hζ_le, fun d hd => himg_le.trans (himg d hd)⟩

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let β := Fin 2 → Bool × Bool
    let γ := (Fin 1 → Bool × Bool) × Bool
    let P := GapSmoothLabelCover β γ (3 / 4) (1 / 2) 4
    (∃ g ∈ P.yes, g.edges ≠ []) ∧ (∃ g ∈ P.no, g.edges ≠ []) ∧
      ∃ g ∈ (GapLabelCover β γ 1 (3 / 4)).yes, g ∉ P.yes := by
  let pairs : List (Bool × Bool) :=
    [(false, false), (false, true), (true, false), (true, true)]
  have hpairs : ∀ p, p ∈ pairs := by rintro ⟨_ | _, _ | _⟩ <;> simp [pairs]
  let Gyes : Graph (Bool → Bool → Bool) := ⟨2, [⟨0, 1, fun x y => decide (x = y)⟩]⟩
  let Hyes := LabelCoverSmooth.reduce pairs false true 1 Gyes
  let Hno := LabelCoverSmooth.reduce pairs false true 1 (LabelCoverSmooth.badGraph false true)
  let Gconst : Graph ((Fin 2 → Bool × Bool) → (Fin 1 → Bool × Bool) × Bool) :=
    ⟨1, [⟨0, 0, fun _ => (fun _ => (false, false), false)⟩]⟩
  refine ⟨⟨Hyes, ?_, ?_⟩, ⟨Hno, ?_, ?_⟩, ⟨Gconst, ?_, ?_⟩⟩
  · refine mem_yes_GapSmoothLabelCover.mpr ⟨?_, ?_, ?_⟩
    · exact LabelCoverSmooth.satisfiable_reduce pairs hpairs false true 1
        ⟨fun _ => false, fun i => by
          fin_cases i
          rfl⟩
    · have h := LabelCoverSmooth.isSmooth_reduce pairs false true 1 Gyes
      norm_num at h
      exact h
    · simpa using LabelCoverSmooth.card_image_reduce_ge pairs false true 1 Gyes
  · intro hnil
    have hlen := congrArg List.length hnil
    simp [Hyes, LabelCoverSmooth.reduce, LabelCoverSmooth.smoothIncidence, Gyes, pairs] at hlen
  · refine (mem_no_GapSmoothLabelCover (by norm_num)).mpr ⟨?_, ?_, ?_⟩
    · have h := LabelCoverSmooth.min_half_unsatVal_le_reduce pairs false true (by simp [pairs])
        (by decide) 1 (LabelCoverSmooth.badGraph false true)
      rw [LabelCoverSmooth.unsatVal_badGraph false true (by decide)] at h
      norm_num at h
      linarith
    · have h := LabelCoverSmooth.isSmooth_reduce pairs false true 1
        (LabelCoverSmooth.badGraph false true)
      norm_num at h
      exact h
    · simpa using LabelCoverSmooth.card_image_reduce_ge pairs false true 1
        (LabelCoverSmooth.badGraph false true)
  · intro hnil
    have hlen := congrArg List.length hnil
    simp [Hno, LabelCoverSmooth.reduce, LabelCoverSmooth.smoothIncidence,
      LabelCoverSmooth.badGraph, pairs] at hlen
  · rw [GapLabelCover, PromiseProblem.mem_yes_gapMax,
      (ConstraintGraph.unsatVal_eq_zero_iff _).mpr]
    · norm_num
    · exact (satisfiable_toGraph_projectionEval_iff _).mpr
        ⟨fun _ _ => (false, false), fun _ => (fun _ => (false, false), false), fun d hd => by
          simp only [Gconst, List.mem_singleton] at hd
          rw [hd]⟩
  · intro hmem
    have himg := (mem_yes_GapSmoothLabelCover.mp hmem).2.2
      ⟨0, 0, fun _ => (fun _ => (false, false), false)⟩ (by simp [Gconst])
    dsimp only at himg
    have hcard : (Finset.univ.image
        (fun _ : Fin 2 → Bool × Bool => (fun _ : Fin 1 => (false, false), false))).card = 1 := by
      simp [Finset.image_const]
    omega

end Cslib.Complexity
