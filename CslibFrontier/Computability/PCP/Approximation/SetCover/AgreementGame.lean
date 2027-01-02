/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Agreement-soundness projection games and tuple boosting

This module defines executable variable-alphabet bipartite projection games (`ProjGameInstance`),
agreement soundness and list agreement soundness ([Moshkovitz2015], Definitions 4.1–4.2,
Definitions 4.5–4.6, and Lemma 4.7), and the unified `D`-tuple agreement-boosting construction
(`AgreementSampler`, `boostProjGame`, [Moshkovitz2015], Lemma 4.4).

We prove the right-regular edge-count identity `|E| = dR * |B|`
(`ProjGameInstance.card_edges_of_rightRegular`) and exact bi-regular identity
`dL * |A| = |E| = dR * |B|` (`ProjGameInstance.biRegular_card_edges`), correcting the omitted
left-degree factor `D_V` on p. 29 of [DinurSteurer2014] (`arXiv:1305.1979v3`), and verify that
`boostProjGame` preserves well-formedness, right-regularity, bi-regularity, simplicity, and
satisfiability while achieving agreement soundness `η / ε + ε * D * (D - 1) / 2` from soundness
`η` under right-regularity alone.

## Main definitions

* `Cslib.PCP.ProjEdge`, `Cslib.PCP.ProjGameInstance`, `Cslib.PCP.encProjGame`: executable
  variable-alphabet projection games with left-to-right projections `π : Σ_A → Σ_B`.
* `Cslib.PCP.ProjGameInstance.IsRightRegular`, `Cslib.PCP.ProjGameInstance.IsBiRegular`:
  right-regularity and bi-regularity predicates.
* `Cslib.PCP.ProjGameInstance.AgreementSoundness`,
  `Cslib.PCP.ProjGameInstance.ListAgreementSoundness`: total-disagreement soundness on single and
  list assignments.
* `Cslib.PCP.AgreementSampler`, `Cslib.PCP.boostProjGameByTuples`, `Cslib.PCP.boostProjGame`:
  unified `D`-tuple agreement sampler interface and projection-game booster.

## Main results

* `Cslib.PCP.ProjGameInstance.card_edges_of_rightRegular`,
  `Cslib.PCP.ProjGameInstance.biRegular_card_edges`: right-regular and bi-regular edge-count
  identities `dL * |A| = |E| = dR * |B|`.
* `Cslib.PCP.listAgreementSoundness_of_agreementSoundness`: list agreement soundness with `ℓ² δ`
  error ([Moshkovitz2015], Lemma 4.7).
* `Cslib.PCP.boostProjGame_wellFormed`, `Cslib.PCP.boostProjGame_isRightRegular`,
  `Cslib.PCP.boostProjGame_isBiRegular`, `Cslib.PCP.boostProjGame_isSimple`,
  `Cslib.PCP.boostProjGame_satisfiable`: structural preservation lemmas for `boostProjGame`.
* `Cslib.PCP.AgreementSampler.countP_colliding_le`, `Cslib.PCP.boostProjGame_agreementSoundness`:
  partition-collision bound on `AgreementSampler` ([Moshkovitz2015], Lemma 4.3) and agreement
  soundness `η / ε + ε * D * (D - 1) / 2` from projection-game soundness `η`
  ([Moshkovitz2015], Lemma 4.4).

## References

Reuses in-repo encoding, list-counting, and tactic infrastructure by Christian Reitwiessner,
OpenAI, Karn Seth, and Samuel Schlesinger
(`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure`,
`CslibFrontier.Foundations.Data.List.OfFn`, `CslibFrontier.Tactic.LinarithCast`).

* [I. Dinur, D. Steurer, *Analytical approach to parallel repetition*][DinurSteurer2014]
  (arXiv:1305.1979v3, Section 6.2; bi-regular identity corrected from p. 29)
* [D. Moshkovitz, *The projection games conjecture and the NP-hardness of ln n-approximating
  set-cover*][Moshkovitz2015] (ToC 11(7):221–235, Section 4.1, Definitions 4.1–4.2 & 4.5–4.6,
  Lemmas 4.3, 4.4 & 4.7)
-/

public section

open scoped Finset BigOperators
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Cslib.PCP

/-! ### Executable variable-alphabet projection games -/

/-- A directed left-to-right edge `(left, right)` in a projection game together with the projection
table `proj : Σ_A → Σ_B` represented as a list of right-alphabet labels. -/
@[ext]
structure ProjEdge where
  /-- Left vertex index in `[0, numLeft)`. -/
  left : ℕ
  /-- Right vertex index in `[0, numRight)`. -/
  right : ℕ
  /-- Projection table mapping left label `σ` to `proj.getD σ 0`. -/
  proj : List ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of `ProjEdge` with unary vertex labels and binary projection targets. -/
enc_structure encProjEdge : ProjEdge where
  left : encUnary,
  right : encUnary,
  proj : (encList encNat)

attribute [fun_prop] encProjEdge_left_polyTime encProjEdge_right_polyTime
  encProjEdge_proj_polyTime encProjEdge_mk_polyTime

/-- An executable variable-alphabet bipartite projection game `(A, B, E, Σ_A, Σ_B, π)` with
left vertices `[0, numLeft)`, right vertices `[0, numRight)`, and edge list `edges`. -/
@[ext]
structure ProjGameInstance where
  /-- Number of left vertices `|A|`. -/
  numLeft : ℕ
  /-- Number of right vertices `|B|`. -/
  numRight : ℕ
  /-- Left alphabet size `|Σ_A|`. -/
  leftAlphabet : ℕ
  /-- Right alphabet size `|Σ_B|`. -/
  rightAlphabet : ℕ
  /-- List of projection edges. -/
  edges : List ProjEdge
  deriving DecidableEq, Repr

/-- Framed encoding of `ProjGameInstance`: unary vertex counts and left alphabet, binary right
alphabet, and framed edge list. -/
enc_structure encProjGame : ProjGameInstance where
  numLeft : encUnary,
  numRight : encUnary,
  leftAlphabet : encUnary,
  rightAlphabet : encNat,
  edges : (encList encProjEdge)

attribute [fun_prop] encProjGame_numLeft_polyTime encProjGame_numRight_polyTime
  encProjGame_leftAlphabet_polyTime encProjGame_rightAlphabet_polyTime
  encProjGame_edges_polyTime encProjGame_mk_polyTime

namespace ProjGameInstance

/-- Edges incident to right vertex `b`, in the order they appear in `G.edges`. -/
def incEdges (G : ProjGameInstance) (b : ℕ) : List ProjEdge :=
  G.edges.filter fun e => decide (e.right = b)

/-- Defining equation for `ProjGameInstance.incEdges`. -/
@[scoped grind =]
theorem incEdges_eq (G : ProjGameInstance) (b : ℕ) :
    G.incEdges b = G.edges.filter fun e => decide (e.right = b) := by rfl

/-- Edges incident to left vertex `a`, in the order they appear in `G.edges`. -/
def leftEdges (G : ProjGameInstance) (a : ℕ) : List ProjEdge :=
  G.edges.filter fun e => decide (e.left = a)

/-- Defining equation for `ProjGameInstance.leftEdges`. -/
@[scoped grind =]
theorem leftEdges_eq (G : ProjGameInstance) (a : ℕ) :
    G.leftEdges a = G.edges.filter fun e => decide (e.left = a) := by rfl

/-- Left degree of vertex `a`. -/
def degL (G : ProjGameInstance) (a : ℕ) : ℕ := (G.leftEdges a).length

/-- Defining equation for `ProjGameInstance.degL`. -/
@[scoped grind =]
theorem degL_eq (G : ProjGameInstance) (a : ℕ) : G.degL a = (G.leftEdges a).length := by rfl

/-- Right degree of vertex `b`. -/
def degR (G : ProjGameInstance) (b : ℕ) : ℕ := (G.incEdges b).length

/-- Defining equation for `ProjGameInstance.degR`. -/
@[scoped grind =]
theorem degR_eq (G : ProjGameInstance) (b : ℕ) : G.degR b = (G.incEdges b).length := by rfl

/-- Membership characterization for `ProjGameInstance.incEdges`. -/
@[simp, scoped grind =]
theorem mem_incEdges_iff {G : ProjGameInstance} {b : ℕ} {e : ProjEdge} :
    e ∈ G.incEdges b ↔ e ∈ G.edges ∧ e.right = b := by
  simp [incEdges_eq]

/-- Membership characterization for `ProjGameInstance.leftEdges`. -/
@[simp, scoped grind =]
theorem mem_leftEdges_iff {G : ProjGameInstance} {a : ℕ} {e : ProjEdge} :
    e ∈ G.leftEdges a ↔ e ∈ G.edges ∧ e.left = a := by
  simp [leftEdges_eq]

/-- `G` is well-formed when both alphabets are positive, every edge has in-bounds endpoints, and
every projection entry for `σ < G.leftAlphabet` lands below `G.rightAlphabet`. -/
@[expose] def WellFormed (G : ProjGameInstance) : Prop :=
  0 < G.leftAlphabet ∧ 0 < G.rightAlphabet ∧
    ∀ e ∈ G.edges, e.left < G.numLeft ∧ e.right < G.numRight ∧
      ∀ σ < G.leftAlphabet, e.proj.getD σ 0 < G.rightAlphabet

/-- `G` is `dR`-right-regular when every right vertex has degree `dR`. -/
@[expose] def IsRightRegular (G : ProjGameInstance) (dR : ℕ) : Prop :=
  ∀ b < G.numRight, G.degR b = dR

/-- `G` is `(dL, dR)`-bi-regular when every left vertex has degree `dL` and every right vertex has
degree `dR`. -/
@[expose] def IsBiRegular (G : ProjGameInstance) (dL dR : ℕ) : Prop :=
  (∀ a < G.numLeft, G.degL a = dL) ∧ (∀ b < G.numRight, G.degR b = dR)

/-- Every `(dL, dR)`-bi-regular projection game is `dR`-right-regular. -/
theorem IsBiRegular.isRightRegular {G : ProjGameInstance} {dL dR : ℕ}
    (hBi : G.IsBiRegular dL dR) : G.IsRightRegular dR := hBi.2

/-- `G` is simple when no two edges share the same `(left, right)` endpoint pair. -/
@[expose] def IsSimple (G : ProjGameInstance) : Prop :=
  (G.edges.map fun e => (e.left, e.right)).Nodup

/-- In a simple game, the left endpoints of edges incident to any right vertex `b` are pairwise
distinct. -/
theorem IsSimple.nodup_map_left_incEdges {G : ProjGameInstance} (hS : G.IsSimple) (b : ℕ) :
    ((G.incEdges b).map ProjEdge.left).Nodup := by
  have hsub : ((G.incEdges b).map fun e => (e.left, e.right)).Nodup := by
    rw [incEdges_eq]
    exact hS.sublist (List.filter_sublist.map _)
  have hmap : ((G.incEdges b).map fun e => (e.left, e.right)).map Prod.fst =
      (G.incEdges b).map ProjEdge.left := by simp [List.map_map, Function.comp_def]
  rw [← hmap, List.nodup_map_iff_inj_on hsub]
  intro p hp q hq heq
  obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 hp
  obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 hq
  exact Prod.ext heq ((mem_incEdges_iff.1 he₁).2.trans (mem_incEdges_iff.1 he₂).2.symm)

private theorem sum_map_eq_sum_filter {α : Type*} (l : List α) (N : ℕ) (key f : α → ℕ)
    (hkey : ∀ x ∈ l, key x < N) :
    (l.map f).sum =
      ∑ v ∈ Finset.range N, ((l.filter fun x => decide (key x = v)).map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : key x ∈ Finset.range N := Finset.mem_range.2 (hkey x (List.mem_cons_self ..))
    rw [List.map_cons, List.sum_cons, ih fun y hy => hkey y (List.mem_cons_of_mem _ hy)]
    have hsplit : ∀ v ∈ Finset.range N,
        (((x :: xs).filter fun y => decide (key y = v)).map f).sum =
          (if key x = v then f x else 0) + ((xs.filter fun y => decide (key y = v)).map f).sum := by
      intro v _
      by_cases hv : key x = v <;> simp [hv]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [hx, ↓reduceIte]

/-- Double-counting any left-vertex weight `w : ℕ → ℕ` across right-incident and left-incident
edges of a well-formed projection game. -/
theorem sum_incEdges_eq_sum_leftEdges {G : ProjGameInstance} (hWF : G.WellFormed) (w : ℕ → ℕ) :
    ∑ b ∈ Finset.range G.numRight, ((G.incEdges b).map fun e => w e.left).sum =
      ∑ a ∈ Finset.range G.numLeft, G.degL a * w a := by
  have h1 := sum_map_eq_sum_filter G.edges G.numRight ProjEdge.right (fun e => w e.left)
    fun e he => (hWF.2.2 e he).2.1
  have h2 := sum_map_eq_sum_filter G.edges G.numLeft ProjEdge.left (fun e => w e.left)
    fun e he => (hWF.2.2 e he).1
  simp only [incEdges_eq]
  rw [← h1, h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmap : ((G.edges.filter fun e => decide (e.left = a)).map fun e => w e.left) =
      List.replicate (G.degL a) (w a) := by
    rw [degL_eq, leftEdges_eq]
    refine List.eq_replicate_iff.2 ⟨by simp, fun y hy => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    rw [of_decide_eq_true (List.mem_filter.1 he).2]
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem card_edges_of_regular {G : ProjGameInstance} {N d : ℕ} (key : ProjEdge → ℕ)
    (hkey : ∀ e ∈ G.edges, key e < N)
    (hreg : ∀ v < N, (G.edges.filter fun e => decide (key e = v)).length = d) :
    G.edges.length = d * N := by
  have hsum := sum_map_eq_sum_filter G.edges N key (fun _ => 1) hkey
  have hlen : (G.edges.map fun _ => 1).sum = G.edges.length := by
    simp [List.map_const', List.sum_replicate]
  rw [hlen] at hsum
  calc G.edges.length
      = ∑ v ∈ Finset.range N, (G.edges.filter fun e => decide (key e = v)).length :=
        hsum.trans (Finset.sum_congr rfl fun v _ => by simp [List.map_const', List.sum_replicate])
    _ = ∑ _v ∈ Finset.range N, d := Finset.sum_congr rfl fun v hv => hreg v (Finset.mem_range.1 hv)
    _ = d * N := by simp [mul_comm]

/-- Edge-count identity for a well-formed `dR`-right-regular projection game: `|E| = dR * |B|`. -/
theorem card_edges_of_rightRegular {G : ProjGameInstance} {dR : ℕ}
    (hWF : G.WellFormed) (hR : G.IsRightRegular dR) :
    G.edges.length = dR * G.numRight :=
  card_edges_of_regular ProjEdge.right (fun e he => (hWF.2.2 e he).2.1) fun b hb => by
    simpa [degR_eq, incEdges_eq] using hR b hb

/-- **Corrected bi-regular edge-count identity**: in a well-formed `(dL, dR)`-bi-regular projection
game, `dL * |A| = |E| = dR * |B|`. (Fixes the missing `D_V` factor in [DinurSteurer2014], p. 29.) -/
theorem biRegular_card_edges {G : ProjGameInstance} {dL dR : ℕ}
    (hWF : G.WellFormed) (hBi : G.IsBiRegular dL dR) :
    dL * G.numLeft = G.edges.length ∧ G.edges.length = dR * G.numRight :=
  ⟨(card_edges_of_regular ProjEdge.left (fun e he => (hWF.2.2 e he).1) fun a ha => by
      simpa [degL_eq, leftEdges_eq] using hBi.1 a ha).symm,
    G.card_edges_of_rightRegular hWF hBi.isRightRegular⟩

/-- Splitting `countP` over `G.edges` across right vertices `b < G.numRight`. -/
theorem countP_edges_eq_sum_incEdges {G : ProjGameInstance} (hWF : G.WellFormed)
    (p : ProjEdge → Bool) :
    G.edges.countP p = ∑ b ∈ Finset.range G.numRight, (G.incEdges b).countP p := by
  have h := sum_map_eq_sum_filter G.edges G.numRight ProjEdge.right (fun e => (p e).toNat)
    fun e he => (hWF.2.2 e he).2.1
  have hcnt (l : List ProjEdge) : (l.map fun e => (p e).toNat).sum = l.countP p := by
    induction l with
    | nil => simp
    | cons e es ih => cases hp : p e <;> simp [hp, ih, Nat.add_comm]
  simpa only [hcnt, incEdges_eq] using h

/-- A projection game is satisfiable when some pair of valid left/right assignments satisfies every
edge. -/
@[expose] def Satisfiable (G : ProjGameInstance) : Prop :=
  ∃ (φA : ℕ → ℕ) (φB : ℕ → ℕ),
    (∀ a < G.numLeft, φA a < G.leftAlphabet) ∧
    (∀ b < G.numRight, φB b < G.rightAlphabet) ∧
    ∀ e ∈ G.edges, e.proj.getD (φA e.left) 0 = φB e.right

/-- Projection-game soundness bound: every valid assignment pair satisfies at most an `ε` fraction
of edges in `G`. -/
@[expose] def ValueLe (G : ProjGameInstance) (ε : ℝ) : Prop :=
  ∀ (φA : ℕ → ℕ) (φB : ℕ → ℕ),
    (∀ a < G.numLeft, φA a < G.leftAlphabet) →
    (∀ b < G.numRight, φB b < G.rightAlphabet) →
    ((G.edges.countP fun e => decide (e.proj.getD (φA e.left) 0 = φB e.right) : ℕ) : ℝ) ≤
      ε * (G.edges.length : ℝ)

/-! ### Agreement and list agreement soundness ([Moshkovitz2015], Defs 4.1–4.2, 4.5–4.6) -/

/-- Right vertex `b` *totally disagrees* under `φA` when distinct left neighbors of `b` project to
pairwise distinct right labels. -/
@[expose] def TotallyDisagrees (G : ProjGameInstance) (φA : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ e₁ ∈ G.incEdges b, ∀ e₂ ∈ G.incEdges b, e₁.left ≠ e₂.left →
    e₁.proj.getD (φA e₁.left) 0 ≠ e₂.proj.getD (φA e₂.left) 0

/-- `G` has agreement soundness `δ` when every valid left assignment fails total disagreement on at
most a `δ` fraction of right vertices. -/
@[expose] def AgreementSoundness (G : ProjGameInstance) (δ : ℝ) : Prop :=
  open Classical in
  ∀ φA : ℕ → ℕ, (∀ a < G.numLeft, φA a < G.leftAlphabet) →
    ((Finset.univ.filter fun b : Fin G.numRight => ¬ G.TotallyDisagrees φA b.val).card : ℝ) ≤
      δ * (G.numRight : ℝ)

/-- Right vertex `b` *totally disagrees* under a list assignment `L : ℕ → Finset ℕ` when no two
distinct left neighbors of `b` have labels in their lists projecting to the same right label. -/
@[expose] def ListTotallyDisagrees (G : ProjGameInstance) (L : ℕ → Finset ℕ) (b : ℕ) : Prop :=
  ∀ e₁ ∈ G.incEdges b, ∀ e₂ ∈ G.incEdges b, e₁.left ≠ e₂.left →
    ∀ σ₁ ∈ L e₁.left, ∀ σ₂ ∈ L e₂.left, e₁.proj.getD σ₁ 0 ≠ e₂.proj.getD σ₂ 0

/-- `G` has `ℓ`-list agreement soundness `δ` when every list assignment of per-vertex size at most
`ℓ` fails list total disagreement on at most a `δ` fraction of right vertices. -/
@[expose] def ListAgreementSoundness (G : ProjGameInstance) (ℓ : ℕ) (δ : ℝ) : Prop :=
  open Classical in
  ∀ L : ℕ → Finset ℕ,
    (∀ a < G.numLeft, (L a).card ≤ ℓ ∧ ∀ σ ∈ L a, σ < G.leftAlphabet) →
    ((Finset.univ.filter fun b : Fin G.numRight => ¬ G.ListTotallyDisagrees L b.val).card : ℝ) ≤
      δ * (G.numRight : ℝ)

end ProjGameInstance

private theorem card_fiber_two_coords {n ℓ : ℕ} {a₁ a₂ : Fin n} (hne : a₁ ≠ a₂)
    (i₁ i₂ : Fin ℓ) :
    ℓ ^ 2 * (Finset.univ.filter fun ω : Fin n → Fin ℓ => ω a₁ = i₁ ∧ ω a₂ = i₂).card =
      Fintype.card (Fin n → Fin ℓ) := by
  classical
  let F : Fin ℓ × Fin ℓ → Finset (Fin n → Fin ℓ) := fun p =>
    Finset.univ.filter fun ω => ω a₁ = p.1 ∧ ω a₂ = p.2
  have hcard_eq (p : Fin ℓ × Fin ℓ) : (F p).card = (F (i₁, i₂)).card :=
    Finset.card_bij' (fun ω _ => Function.update (Function.update ω a₁ i₁) a₂ i₂)
      (fun ω _ => Function.update (Function.update ω a₁ p.1) a₂ p.2)
      (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hne], by simp⟩)
      (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hne], by simp⟩)
      (fun ω hω => funext fun a => by
        simp only [Function.update_apply]
        split_ifs <;> simp_all [F])
      (fun ω hω => funext fun a => by
        simp only [Function.update_apply]
        split_ifs <;> simp_all [F])
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin ℓ × Fin ℓ))) F := fun _ _ _ _ h =>
    Finset.disjoint_left.2 fun _ hp hq => h <| Prod.ext
      ((Finset.mem_filter.1 hp).2.1.symm.trans (Finset.mem_filter.1 hq).2.1)
      ((Finset.mem_filter.1 hp).2.2.symm.trans (Finset.mem_filter.1 hq).2.2)
  have htot := congrArg Finset.card
    (show (Finset.univ : Finset (Fin n → Fin ℓ)) = Finset.univ.biUnion F by ext ω; simp [F])
  rw [Finset.card_univ, Finset.card_biUnion hdisj] at htot
  simpa [hcard_eq, sq] using htot.symm

private theorem exists_pad_finset {α_max ℓ : ℕ} (hα : 0 < α_max) (S : Finset ℕ)
    (hcard : S.card ≤ ℓ) (hlt : ∀ σ ∈ S, σ < α_max) :
    ∃ f : Fin ℓ → ℕ, (∀ i, f i < α_max) ∧ ∀ σ ∈ S, ∃ i, f i = σ := by
  let e := S.equivFin
  refine ⟨fun i => if h : i.val < S.card then (e.symm ⟨i.val, h⟩).val else 0,
    fun i => by dsimp only; split_ifs with h; exacts [hlt _ (e.symm ⟨i.val, h⟩).property, hα],
    fun σ hσ => ⟨⟨(e ⟨σ, hσ⟩).val, (e ⟨σ, hσ⟩).isLt.trans_le hcard⟩, by simp [(e ⟨σ, hσ⟩).isLt]⟩⟩

/-- **[Moshkovitz2015], Lemma 4.7**: agreement soundness `δ` implies `ℓ`-list agreement soundness
`ℓ² δ` for every `ℓ : ℕ`. -/
theorem listAgreementSoundness_of_agreementSoundness {G : ProjGameInstance} {δ : ℝ} {ℓ : ℕ}
    (hWF : G.WellFormed) (hA : G.AgreementSoundness δ) :
    G.ListAgreementSoundness ℓ ((ℓ : ℝ) ^ 2 * δ) := by
  classical
  intro L hL
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · suffices Finset.univ.filter (fun b : Fin G.numRight => ¬ G.ListTotallyDisagrees L b.val) = ∅ by
      simp [this]
    refine Finset.filter_eq_empty_iff.2 fun b _ => not_not.2 fun e₁ he₁ _ _ _ σ₁ hσ₁ =>
      absurd hσ₁ (by
        rw [Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero
          (hL _ (hWF.2.2 e₁ (ProjGameInstance.mem_incEdges_iff.1 he₁).1).1).1)]
        simp)
  choose pad hpad_lt hpad_surj using fun a (ha : a < G.numLeft) =>
    exists_pad_finset hWF.1 (L a) (hL a ha).1 (hL a ha).2
  let Ω := Fin G.numLeft → Fin ℓ
  let φ : Ω → ℕ → ℕ := fun ω a => if h : a < G.numLeft then pad a h (ω ⟨a, h⟩) else 0
  have hsum_ub : ∑ ω : Ω,
      ((Finset.univ.filter fun b : Fin G.numRight => ¬ G.TotallyDisagrees (φ ω) b.val).card : ℝ) ≤
      (Fintype.card Ω : ℝ) * (δ * (G.numRight : ℝ)) :=
    (Finset.sum_le_sum fun ω _ => hA (φ ω) fun a ha => by
      simpa only [φ, ha, ↓reduceDIte] using hpad_lt a ha _).trans_eq (by simp)
  let Bad := Finset.univ.filter fun b : Fin G.numRight => ¬ G.ListTotallyDisagrees L b.val
  have hbad_lb : ∀ b ∈ Bad, Fintype.card Ω ≤
      ℓ ^ 2 * (Finset.univ.filter fun ω : Ω => ¬ G.TotallyDisagrees (φ ω) b.val).card := by
    intro b hb
    have hnot := (Finset.mem_filter.1 hb).2
    simp only [ProjGameInstance.ListTotallyDisagrees, not_forall, Classical.not_not] at hnot
    obtain ⟨e₁, he₁, e₂, he₂, hne, σ₁, hσ₁, σ₂, hσ₂, heq⟩ := hnot
    have ha₁ := (hWF.2.2 e₁ (ProjGameInstance.mem_incEdges_iff.1 he₁).1).1
    have ha₂ := (hWF.2.2 e₂ (ProjGameInstance.mem_incEdges_iff.1 he₂).1).1
    obtain ⟨i₁, hi₁⟩ := hpad_surj e₁.left ha₁ σ₁ hσ₁
    obtain ⟨i₂, hi₂⟩ := hpad_surj e₂.left ha₂ σ₂ hσ₂
    refine (card_fiber_two_coords (show (⟨e₁.left, ha₁⟩ : Fin G.numLeft) ≠ ⟨e₂.left, ha₂⟩
      from fun h => hne (congrArg Fin.val h)) i₁ i₂).symm.le.trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card fun ω hω => ?_))
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hω).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun htd => htd e₁ he₁ e₂ he₂ hne ?_⟩
    simp only [φ, ha₁, ha₂, ↓reduceDIte, h1, h2, hi₁, hi₂, heq]
  have hnat : Bad.card * Fintype.card Ω ≤ ℓ ^ 2 * ∑ ω : Ω,
      (Finset.univ.filter fun b : Fin G.numRight => ¬ G.TotallyDisagrees (φ ω) b.val).card :=
    calc Bad.card * Fintype.card Ω = ∑ _b ∈ Bad, Fintype.card Ω := by simp
      _ ≤ ∑ b ∈ Bad, ℓ ^ 2 * (Finset.univ.filter fun ω : Ω =>
            ¬ G.TotallyDisagrees (φ ω) b.val).card := Finset.sum_le_sum hbad_lb
      _ ≤ ℓ ^ 2 * ∑ b : Fin G.numRight, (Finset.univ.filter fun ω : Ω =>
            ¬ G.TotallyDisagrees (φ ω) b.val).card := by
          rw [← Finset.mul_sum]
          exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset fun _ _ => Finset.mem_univ _)
      _ = ℓ ^ 2 * ∑ ω : Ω, (Finset.univ.filter fun b : Fin G.numRight =>
            ¬ G.TotallyDisagrees (φ ω) b.val).card := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
  have hcast : (Bad.card : ℝ) * (Fintype.card Ω : ℝ) ≤
      (ℓ : ℝ) ^ 2 * ((Fintype.card Ω : ℝ) * (δ * (G.numRight : ℝ))) :=
    (by rw [← Nat.cast_sum]; exact_mod_cast hnat :
      (Bad.card : ℝ) * (Fintype.card Ω : ℝ) ≤ (ℓ : ℝ) ^ 2 * _).trans
      (mul_le_mul_of_nonneg_left hsum_ub (by positivity))
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    positivity
  nlinarith

/-! ### Unified `AgreementSampler` and projection-game agreement boosting -/

/-- A `D`-tuple agreement sampler on `[0, n)`: a nonempty list of length-`D` duplicate-free tuples
in `[0, n)` with regular single-element degree `leftDeg` and pair-collision degree `pairDeg`
satisfying `pairDeg * n * (n - 1) ≤ D * (D - 1) * tuples.length`. -/
structure AgreementSampler (n D : ℕ) where
  /-- List of length-`D` coordinate tuples in `[0, n)`. -/
  tuples : List (List ℕ)
  /-- Exact number of tuples containing any fixed `i < n`. -/
  leftDeg : ℕ
  /-- Upper bound on the number of tuples containing any distinct pair `i ≠ j < n`. -/
  pairDeg : ℕ
  /-- The sampler has at least one tuple. -/
  tuples_nonempty : 0 < tuples.length
  /-- Every tuple has exact length `D`. -/
  tuple_length : ∀ T ∈ tuples, T.length = D
  /-- Every tuple has pairwise distinct entries. -/
  tuple_nodup : ∀ T ∈ tuples, T.Nodup
  /-- Every entry of every tuple lies in `[0, n)`. -/
  tuple_lt : ∀ T ∈ tuples, ∀ i ∈ T, i < n
  /-- Every coordinate `i < n` belongs to exactly `leftDeg` tuples. -/
  leftDeg_spec : ∀ i < n, tuples.countP (fun T => decide (i ∈ T)) = leftDeg
  /-- Every distinct pair `i ≠ j < n` belongs to at most `pairDeg` tuples. -/
  pairDeg_spec : ∀ i < n, ∀ j < n, i ≠ j →
    tuples.countP (fun T => decide (i ∈ T ∧ j ∈ T)) ≤ pairDeg
  /-- Pair-collision density bound matching uniformly random `D`-subsets of `[0, n)`. -/
  pairDeg_mul_le : pairDeg * n * (n - 1) ≤ D * (D - 1) * tuples.length

/-- Default dummy projection edge used as `List.getD` fallback. -/
def defaultProjEdge : ProjEdge := ⟨0, 0, []⟩

/-- Defining equation for `defaultProjEdge`. -/
@[simp, scoped grind =]
theorem defaultProjEdge_eq : defaultProjEdge = ⟨0, 0, []⟩ := by rfl

/-- Construct the boosted projection game from `G` and an arbitrary tuple list `tuples` by creating
one right vertex `b * tuples.length + idx` for each right vertex `b < G.numRight` and each tuple
`T = tuples[idx]`, connecting it to the edges `(G.incEdges b)[t]` for `t ∈ T`. -/
def boostProjGameByTuples (G : ProjGameInstance) (tuples : List (List ℕ)) : ProjGameInstance where
  numLeft := G.numLeft
  numRight := G.numRight * tuples.length
  leftAlphabet := G.leftAlphabet
  rightAlphabet := G.rightAlphabet
  edges :=
    (List.range G.numRight).flatMap fun b =>
      let inc := G.incEdges b
      tuples.zipIdx.flatMap fun Tidx =>
        Tidx.1.map fun t =>
          let e := inc.getD t defaultProjEdge
          ⟨e.left, b * tuples.length + Tidx.2, e.proj⟩

/-- Defining equation for `boostProjGameByTuples`. -/
theorem boostProjGameByTuples_eq (G : ProjGameInstance) (tuples : List (List ℕ)) :
    boostProjGameByTuples G tuples =
      ⟨G.numLeft, G.numRight * tuples.length, G.leftAlphabet, G.rightAlphabet,
        (List.range G.numRight).flatMap fun b =>
          let inc := G.incEdges b
          tuples.zipIdx.flatMap fun Tidx =>
            Tidx.1.map fun t =>
              let e := inc.getD t defaultProjEdge
              ⟨e.left, b * tuples.length + Tidx.2, e.proj⟩⟩ := by rfl

/-- Left vertex count of `boostProjGameByTuples`. -/
@[simp, scoped grind =]
theorem boostProjGameByTuples_numLeft (G : ProjGameInstance) (tuples : List (List ℕ)) :
    (boostProjGameByTuples G tuples).numLeft = G.numLeft := by rfl

/-- Right vertex count of `boostProjGameByTuples`. -/
@[simp, scoped grind =]
theorem boostProjGameByTuples_numRight (G : ProjGameInstance) (tuples : List (List ℕ)) :
    (boostProjGameByTuples G tuples).numRight = G.numRight * tuples.length := by rfl

/-- Left alphabet size of `boostProjGameByTuples`. -/
@[simp, scoped grind =]
theorem boostProjGameByTuples_leftAlphabet (G : ProjGameInstance) (tuples : List (List ℕ)) :
    (boostProjGameByTuples G tuples).leftAlphabet = G.leftAlphabet := by rfl

/-- Right alphabet size of `boostProjGameByTuples`. -/
@[simp, scoped grind =]
theorem boostProjGameByTuples_rightAlphabet (G : ProjGameInstance) (tuples : List (List ℕ)) :
    (boostProjGameByTuples G tuples).rightAlphabet = G.rightAlphabet := by rfl

/-- Boost `G` using a verified `AgreementSampler n D`. -/
def boostProjGame {n D : ℕ} (G : ProjGameInstance) (H : AgreementSampler n D) : ProjGameInstance :=
  boostProjGameByTuples G H.tuples

/-- Defining equation for `boostProjGame`. -/
@[scoped grind =]
theorem boostProjGame_eq {n D : ℕ} (G : ProjGameInstance) (H : AgreementSampler n D) :
    boostProjGame G H = boostProjGameByTuples G H.tuples := by rfl

private theorem flatMap_range_ite {α : Type*} {n k : ℕ} (hk : k < n) (f : ℕ → List α) :
    (List.range n).flatMap (fun i => if i = k then f i else []) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : n = k
    · subst h
      have hL : (List.range n).flatMap (fun i => if i = n then f i else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro i hi
        simp [(List.mem_range.1 hi).ne]
      simp [hL]
    · simp [ih (by omega), h]

/-- Exact edge list incident to right vertex `b * tuples.length + idx` in
`boostProjGameByTuples`. -/
theorem incEdges_boostProjGameByTuples (G : ProjGameInstance) (tuples : List (List ℕ))
    {b idx : ℕ} (hb : b < G.numRight) (hidx : idx < tuples.length) :
    (boostProjGameByTuples G tuples).incEdges (b * tuples.length + idx) =
      (tuples[idx]'hidx).map fun t =>
        let e := (G.incEdges b).getD t defaultProjEdge
        ⟨e.left, b * tuples.length + idx, e.proj⟩ := by
  have hM : 0 < tuples.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hidx
  have hzip : tuples.zipIdx = (List.range tuples.length).map fun j => (tuples.getD j [], j) := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj' : j < tuples.length := by simpa using hj
    rw [List.getElem_zipIdx, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hj']
    simp
  rw [ProjGameInstance.incEdges_eq, boostProjGameByTuples_eq]
  simp only [List.filter_flatMap, List.filter_map, hzip, List.flatMap_map, Function.comp_def]
  have houter : ∀ b' ∈ List.range G.numRight,
      ((List.range tuples.length).flatMap fun j =>
        ((tuples.getD j []).filter fun _ =>
          decide (b' * tuples.length + j = b * tuples.length + idx)).map fun t =>
            let e := (G.incEdges b').getD t defaultProjEdge
            (⟨e.left, b' * tuples.length + j, e.proj⟩ : ProjEdge)) =
      if b' = b then (tuples[idx]'hidx).map fun t =>
        let e := (G.incEdges b).getD t defaultProjEdge
        (⟨e.left, b * tuples.length + idx, e.proj⟩ : ProjEdge) else [] := by
    intro b' _
    by_cases hbb : b' = b
    · subst hbb
      simp only [↓reduceIte]
      have hinner : ∀ j ∈ List.range tuples.length,
          (((tuples.getD j []).filter fun _ =>
            decide (b' * tuples.length + j = b' * tuples.length + idx)).map fun t =>
              let e := (G.incEdges b').getD t defaultProjEdge
              (⟨e.left, b' * tuples.length + j, e.proj⟩ : ProjEdge)) =
          if j = idx then (tuples[idx]'hidx).map fun t =>
            let e := (G.incEdges b').getD t defaultProjEdge
            (⟨e.left, b' * tuples.length + idx, e.proj⟩ : ProjEdge) else [] := by
        intro j _
        by_cases hji : j = idx
        · subst hji
          rw [List.getD_eq_getElem _ _ hidx]
          simp
        · simp [hji]
      rw [List.flatMap_congr hinner, flatMap_range_ite hidx]
    · simp only [hbb, ↓reduceIte, List.flatMap_eq_nil_iff]
      intro j hj
      have hj' := List.mem_range.1 hj
      have hne : b' * tuples.length + j ≠ b * tuples.length + idx := fun h => by
        have hd := congrArg (· / tuples.length) h
        rw [mul_comm b' _, mul_comm b _, Nat.mul_add_div hM, Nat.mul_add_div hM,
          Nat.div_eq_of_lt hj', Nat.div_eq_of_lt hidx] at hd
        exact hbb (by omega)
      simp [hne]
  rw [List.flatMap_congr houter, flatMap_range_ite hb]

private theorem countP_eq_card_filter_range {α : Type*} (l : List α) (d : α) (p : α → Bool) :
    l.countP p = ((Finset.range l.length).filter fun i => p (l.getD i d)).card := by
  rw [List.countP_eq_card_filter_getElem, Finset.card_filter, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp

private theorem mem_boostProjGameByTuples_edges {G : ProjGameInstance} {tuples : List (List ℕ)}
    {e : ProjEdge} (he : e ∈ (boostProjGameByTuples G tuples).edges) :
    ∃ (b idx : ℕ) (hidx : idx < tuples.length) (t : ℕ),
      b < G.numRight ∧ t ∈ tuples[idx]'hidx ∧
      let e₀ := (G.incEdges b).getD t defaultProjEdge
      e = ⟨e₀.left, b * tuples.length + idx, e₀.proj⟩ := by
  rw [boostProjGameByTuples_eq] at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨b, hb, Tidx, hTidx, t, ht, rfl⟩ := he
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hTidx
  have hidx_lt : idx < tuples.length := by simpa using hidx
  have h1 : Tidx.1 = tuples[idx]'hidx_lt := by simpa using congrArg Prod.fst hget.symm
  have h2 : Tidx.2 = idx := by simpa using congrArg Prod.snd hget.symm
  exact ⟨b, idx, hidx_lt, t, hb, h1 ▸ ht, by simp [h2]⟩

/-- `boostProjGame` preserves well-formedness on any `n`-right-regular projection game. -/
theorem boostProjGame_wellFormed {G : ProjGameInstance} {n D : ℕ}
    (hWF : G.WellFormed) (hR : G.IsRightRegular n) (H : AgreementSampler n D) :
    (boostProjGame G H).WellFormed := by
  refine ⟨hWF.1, hWF.2.1, fun e he => ?_⟩
  obtain ⟨b, idx, hidx, t, hb, ht, rfl⟩ :=
    mem_boostProjGameByTuples_edges (by simpa [boostProjGame_eq] using he)
  have ht_lt : t < (G.incEdges b).length := by
    simpa [ProjGameInstance.degR_eq] using
      (H.tuple_lt _ (List.getElem_mem hidx) t ht).trans_eq (hR b hb).symm
  have he_mem : (G.incEdges b).getD t defaultProjEdge ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ ht_lt]
    exact (ProjGameInstance.mem_incEdges_iff.1 (List.getElem_mem ht_lt)).1
  have hbd := hWF.2.2 _ he_mem
  refine ⟨hbd.1, ?_, hbd.2.2⟩
  calc b * H.tuples.length + idx < b * H.tuples.length + H.tuples.length :=
        Nat.add_lt_add_left hidx _
    _ = (b + 1) * H.tuples.length := by ring
    _ ≤ G.numRight * H.tuples.length := Nat.mul_le_mul_right _ hb

private theorem boostProjGame_countP_incEdges {G : ProjGameInstance} {n D : ℕ}
    (hR : G.IsRightRegular n) (H : AgreementSampler n D) {b a : ℕ} (hb : b < G.numRight) :
    ∑ idx ∈ Finset.range H.tuples.length,
      ((boostProjGame G H).incEdges (b * H.tuples.length + idx)).countP
        (fun e => decide (e.left = a)) =
      ((G.incEdges b).countP fun e => decide (e.left = a)) * H.leftDeg := by
  have hlen_inc : (G.incEdges b).length = n := by simpa [ProjGameInstance.degR_eq] using hR b hb
  have hinner : ∀ idx ∈ Finset.range H.tuples.length,
      ((boostProjGame G H).incEdges (b * H.tuples.length + idx)).countP
        (fun e => decide (e.left = a)) =
      ∑ t ∈ Finset.range n,
        if t ∈ H.tuples.getD idx [] ∧
          ((G.incEdges b).getD t defaultProjEdge).left = a then 1 else 0 := by
    intro idx hidx
    have hidx' := Finset.mem_range.1 hidx
    rw [boostProjGame_eq, incEdges_boostProjGameByTuples G H.tuples hb hidx',
      List.countP_map, List.getD_eq_getElem _ _ hidx', List.countP_eq_length_filter]
    have hnd := H.tuple_nodup _ (List.getElem_mem hidx')
    have hlt := H.tuple_lt _ (List.getElem_mem hidx')
    rw [← List.toFinset_card_of_nodup (hnd.filter _), ← Finset.card_filter]
    congr 1
    ext t
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter,
      Finset.mem_range, decide_eq_true_eq, Function.comp_def]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hlt t h1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hswap : ∀ t ∈ Finset.range n,
      (∑ idx ∈ Finset.range H.tuples.length,
        if t ∈ H.tuples.getD idx [] ∧
          ((G.incEdges b).getD t defaultProjEdge).left = a then 1 else 0) =
      if ((G.incEdges b).getD t defaultProjEdge).left = a then H.leftDeg else 0 := by
    intro t ht
    by_cases he : ((G.incEdges b).getD t defaultProjEdge).left = a
    · simp only [he, and_true, ↓reduceIte]
      have hcnt : H.tuples.countP (fun T => decide (t ∈ T)) =
          ∑ idx ∈ Finset.range H.tuples.length, if t ∈ H.tuples.getD idx [] then 1 else 0 := by
        rw [countP_eq_card_filter_range H.tuples [], Finset.card_filter]
        simp
      rw [← hcnt]
      exact H.leftDeg_spec t (Finset.mem_range.1 ht)
    · simp only [he, and_false, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hswap, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [countP_eq_card_filter_range (G.incEdges b) defaultProjEdge, hlen_inc]
  simp

private theorem sum_range_mul {A B : ℕ} (hB : 0 < B) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (A * B), f k =
      ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, f (a * B + b) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * B + p.2)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      have h1' := Finset.mem_range.1 h1
      have h2' := Finset.mem_range.1 h2
      exact Finset.mem_range.2 (by nlinarith))
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 := Finset.mem_range.1 (Finset.mem_product.1 hp₁).2
      have h2 := Finset.mem_range.1 (Finset.mem_product.1 hp₂).2
      dsimp only at heq
      have hd := congrArg (· / B) heq
      have hm := congrArg (· % B) heq
      rw [mul_comm p₁.1 B, mul_comm p₂.1 B, Nat.mul_add_div hB, Nat.mul_add_div hB,
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] at hd
      rw [mul_comm p₁.1 B, mul_comm p₂.1 B, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
      exact Prod.ext (by omega) (by omega))
    (fun k hk => ⟨(k / B, k % B), Finset.mem_product.2 ⟨Finset.mem_range.2
      ((Nat.div_lt_iff_lt_mul hB).2 (Finset.mem_range.1 hk)), Finset.mem_range.2 (Nat.mod_lt k hB)⟩,
      by dsimp only; rw [mul_comm]; exact Nat.div_add_mod k B⟩)
    (fun _ _ => rfl)

/-- `boostProjGame` produces a `D`-right-regular projection game for any `AgreementSampler n D`. -/
theorem boostProjGame_isRightRegular {G : ProjGameInstance} {n D : ℕ}
    (H : AgreementSampler n D) : (boostProjGame G H).IsRightRegular D := by
  have hM : 0 < H.tuples.length := H.tuples_nonempty
  intro b' hb'
  have hb : b' / H.tuples.length < G.numRight := (Nat.div_lt_iff_lt_mul hM).2 hb'
  have hidx : b' % H.tuples.length < H.tuples.length := Nat.mod_lt b' hM
  have hdecomp : b' / H.tuples.length * H.tuples.length + b' % H.tuples.length = b' := by
    rw [mul_comm]
    exact Nat.div_add_mod b' H.tuples.length
  rw [ProjGameInstance.degR_eq, ← hdecomp, boostProjGame_eq,
    incEdges_boostProjGameByTuples G H.tuples hb hidx, List.length_map]
  exact H.tuple_length _ (List.getElem_mem hidx)

/-- `boostProjGame` preserves bi-regularity with left degree `dL * H.leftDeg` and right degree
`D`. -/
theorem boostProjGame_isBiRegular {G : ProjGameInstance} {dL n D : ℕ}
    (hWF : G.WellFormed) (hBi : G.IsBiRegular dL n) (H : AgreementSampler n D) :
    (boostProjGame G H).IsBiRegular (dL * H.leftDeg) D := by
  have hM : 0 < H.tuples.length := H.tuples_nonempty
  refine ⟨fun a ha => ?_, boostProjGame_isRightRegular H⟩
  rw [ProjGameInstance.degL_eq, ProjGameInstance.leftEdges_eq, ← List.countP_eq_length_filter,
    ProjGameInstance.countP_edges_eq_sum_incEdges
      (boostProjGame_wellFormed hWF hBi.isRightRegular H),
    boostProjGame_eq, boostProjGameByTuples_numRight, ← boostProjGame_eq,
    sum_range_mul hM]
  rw [Finset.sum_congr rfl fun b hb =>
      boostProjGame_countP_incEdges hBi.isRightRegular H (Finset.mem_range.1 hb),
    ← Finset.sum_mul, ← ProjGameInstance.countP_edges_eq_sum_incEdges hWF,
    List.countP_eq_length_filter, ← ProjGameInstance.leftEdges_eq, ← ProjGameInstance.degL_eq,
    hBi.1 a ha]

/-- `boostProjGame` preserves simplicity on any `n`-right-regular projection game. -/
theorem boostProjGame_isSimple {G : ProjGameInstance} {n D : ℕ}
    (hR : G.IsRightRegular n) (hSimp : G.IsSimple)
    (H : AgreementSampler n D) : (boostProjGame G H).IsSimple := by
  have hM : 0 < H.tuples.length := H.tuples_nonempty
  rw [ProjGameInstance.IsSimple, List.nodup_iff_count_le_one]
  intro ⟨a, b'⟩
  by_cases hb' : b' < (boostProjGame G H).numRight
  · have hb : b' / H.tuples.length < G.numRight := (Nat.div_lt_iff_lt_mul hM).2 hb'
    have hidx : b' % H.tuples.length < H.tuples.length := Nat.mod_lt b' hM
    have hdecomp : b' / H.tuples.length * H.tuples.length + b' % H.tuples.length = b' := by
      rw [mul_comm]
      exact Nat.div_add_mod b' H.tuples.length
    have heq : ((boostProjGame G H).edges.map fun e => (e.left, e.right)).count (a, b') =
        (((boostProjGame G H).incEdges b').map ProjEdge.left).count a := by
      simp only [List.count_eq_countP, List.countP_map, ProjGameInstance.incEdges_eq,
        List.countP_filter]
      exact List.countP_congr fun e _ => by simp [Prod.ext_iff, beq_iff_eq]
    rw [heq]
    refine List.nodup_iff_count_le_one.1 ?_ a
    rw [← hdecomp, boostProjGame_eq, incEdges_boostProjGameByTuples G H.tuples hb hidx,
      List.map_map]
    have hndT := H.tuple_nodup _ (List.getElem_mem hidx)
    have hltT := H.tuple_lt _ (List.getElem_mem hidx)
    have hndL := hSimp.nodup_map_left_incEdges (b' / H.tuples.length)
    have hlen : (G.incEdges (b' / H.tuples.length)).length = n := by
      simpa [ProjGameInstance.degR_eq] using hR _ hb
    rw [List.nodup_map_iff_inj_on hndT]
    intro t₁ ht₁ t₂ ht₂ he
    have h1 : t₁ < (G.incEdges (b' / H.tuples.length)).length := hlen.symm ▸ hltT t₁ ht₁
    have h2 : t₂ < (G.incEdges (b' / H.tuples.length)).length := hlen.symm ▸ hltT t₂ ht₂
    dsimp only [Function.comp_def] at he
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at he
    have hfin := (List.nodup_iff_injective_getElem.1 hndL)
      (a₁ := ⟨t₁, by simpa using h1⟩) (a₂ := ⟨t₂, by simpa using h2⟩) (by simpa using he)
    exact congrArg Fin.val hfin
  · have h0 : ((boostProjGame G H).edges.map fun e => (e.left, e.right)).count (a, b') = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨e, he, hpair⟩ := List.mem_map.1 hmem
      obtain ⟨b, idx, hidx, _, hb, _, rfl⟩ :=
        mem_boostProjGameByTuples_edges (by simpa [boostProjGame_eq] using he)
      have hlt : b * H.tuples.length + idx < (boostProjGame G H).numRight := by
        rw [boostProjGame_eq, boostProjGameByTuples_numRight]
        nlinarith
      exact hb' ((Prod.mk.inj hpair).2 ▸ hlt)
    omega

/-- `boostProjGame` preserves satisfiability on any `n`-right-regular projection game. -/
theorem boostProjGame_satisfiable {G : ProjGameInstance} {n D : ℕ}
    (hR : G.IsRightRegular n) (H : AgreementSampler n D) (hSat : G.Satisfiable) :
    (boostProjGame G H).Satisfiable := by
  obtain ⟨φA, φB, hA, hB, hE⟩ := hSat
  have hM : 0 < H.tuples.length := H.tuples_nonempty
  refine ⟨φA, fun b' => φB (b' / H.tuples.length), hA,
    fun b' hb' => hB _ ((Nat.div_lt_iff_lt_mul hM).2 hb'), fun e he => ?_⟩
  obtain ⟨b, idx, hidx, t, hb, ht, rfl⟩ :=
    mem_boostProjGameByTuples_edges (by simpa [boostProjGame_eq] using he)
  have ht_lt : t < (G.incEdges b).length := by
    simpa [ProjGameInstance.degR_eq] using
      (H.tuple_lt _ (List.getElem_mem hidx) t ht).trans_eq (hR b hb).symm
  have he_inc : (G.incEdges b).getD t defaultProjEdge ∈ G.incEdges b := by
    rw [List.getD_eq_getElem _ _ ht_lt]
    exact List.getElem_mem ht_lt
  have he_mem := ProjGameInstance.mem_incEdges_iff.1 he_inc
  have hrhs := hE _ he_mem.1
  rw [he_mem.2] at hrhs
  dsimp only
  rw [mul_comm b _, Nat.mul_add_div hM, Nat.div_eq_of_lt hidx, add_zero]
  exact hrhs

private theorem sum_mul_pred_le_max_mul_pred {α : Type*} {s : Finset α}
    {c : α → ℕ} {M n : ℕ} (hmax : ∀ β ∈ s, c β ≤ M) (hsum : ∑ β ∈ s, c β = n) :
    ∑ β ∈ s, c β * (c β - 1) ≤ M * (n - 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Finset.sum_eq_zero fun β hβ => by
      simp [Finset.sum_eq_zero_iff.1 hsum β hβ]).trans_le (Nat.zero_le _)
  obtain ⟨β₀, hβ₀, hc₀⟩ : ∃ β₀ ∈ s, 1 ≤ c β₀ := by
    by_contra h
    push Not at h
    exact absurd (Finset.sum_eq_zero fun β hβ => Nat.lt_one_iff.1 (h β hβ)) (by omega)
  have hsub : ∑ β ∈ s, (c β - 1) ≤ n - 1 := by
    have hrest := Finset.sum_le_sum fun (β : α) (_ : β ∈ s.erase β₀) => Nat.sub_le (c β) 1
    rw [← Finset.add_sum_erase _ _ hβ₀] at hsum ⊢
    omega
  exact (Finset.sum_le_sum fun β hβ => Nat.mul_le_mul_right _ (hmax β hβ)).trans
    ((Finset.mul_sum ..).symm.le.trans (Nat.mul_le_mul_left M hsub))

private theorem card_collPairs_le {α : Type*} [DecidableEq α] {n : ℕ} (lbl : ℕ → α) :
    let S := (Finset.range n).image lbl
    let cnt := fun β => ((Finset.range n).filter fun t => lbl t = β).card
    ((Finset.range n ×ˢ Finset.range n).filter fun p => p.1 ≠ p.2 ∧ lbl p.1 = lbl p.2).card ≤
      S.sup cnt * (n - 1) := by
  set S := (Finset.range n).image lbl
  set cnt := fun β => ((Finset.range n).filter fun t => lbl t = β).card
  have hsum : ∑ β ∈ S, cnt β = n := by
    simpa [cnt] using (Finset.card_eq_sum_card_fiberwise (f := lbl) (s := Finset.range n)
      (t := S) fun _ ht => Finset.mem_image_of_mem lbl ht).symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => lbl p.1) (t := S)
    fun _ hp => Finset.mem_image_of_mem lbl (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1]
  have hfib (β : α) : ((Finset.range n ×ˢ Finset.range n).filter
      fun p => p.1 ≠ p.2 ∧ lbl p.1 = lbl p.2).filter (fun p => lbl p.1 = β) =
      ((Finset.range n).filter fun t => lbl t = β).offDiag := by
    ext ⟨t₁, t₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    grind
  rw [Finset.sum_congr rfl fun β _ => by rw [hfib β, Finset.offDiag_card, ← Nat.mul_sub_one]]
  exact sum_mul_pred_le_max_mul_pred (fun _ hβ => Finset.le_sup (f := cnt) hβ) hsum

private theorem AgreementSampler.two_mul_countP_colliding_le {α : Type*} [DecidableEq α]
    {n D : ℕ} (H : AgreementSampler n D) (lbl : ℕ → α) :
    let collPairs := (Finset.range n ×ˢ Finset.range n).filter fun p =>
      p.1 ≠ p.2 ∧ lbl p.1 = lbl p.2
    2 * H.tuples.countP (fun T => decide (∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ ≠ t₂ ∧ lbl t₁ = lbl t₂)) ≤
      collPairs.card * H.pairDeg := by
  dsimp only
  set collPairs := (Finset.range n ×ˢ Finset.range n).filter fun p =>
    p.1 ≠ p.2 ∧ lbl p.1 = lbl p.2
  let bad : List ℕ → Bool := fun T => decide (∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ ≠ t₂ ∧ lbl t₁ = lbl t₂)
  have h1 : ∀ idx : Fin H.tuples.length, bad H.tuples[idx.val] = true →
      2 ≤ (collPairs.filter fun p => p.1 ∈ H.tuples[idx.val] ∧ p.2 ∈ H.tuples[idx.val]).card := by
    intro idx hbad
    obtain ⟨t₁, ht₁, t₂, ht₂, htne, heq⟩ := of_decide_eq_true hbad
    have hlt := H.tuple_lt _ (List.getElem_mem idx.isLt)
    refine (Finset.card_pair fun h => htne (Prod.mk.inj h).1).symm.trans_le
      (Finset.card_le_card (s := {(t₁, t₂), (t₂, t₁)}) (Finset.insert_subset_iff.2
        ⟨by simpa [collPairs, hlt t₁ ht₁, hlt t₂ ht₂, htne, ht₁, ht₂] using heq,
         by simpa [collPairs, hlt t₁ ht₁, hlt t₂ ht₂, htne.symm, ht₁, ht₂] using heq.symm⟩))
  rw [List.countP_eq_card_filter_getElem]
  calc 2 * (Finset.univ.filter fun idx : Fin H.tuples.length => bad H.tuples[idx.val] = true).card
      ≤ ∑ idx : Fin H.tuples.length,
          (collPairs.filter fun p => p.1 ∈ H.tuples[idx.val] ∧ p.2 ∈ H.tuples[idx.val]).card := by
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        exact (Finset.sum_le_sum fun idx hidx => h1 idx (Finset.mem_filter.1 hidx).2).trans
          (Finset.sum_le_sum_of_subset fun _ _ => Finset.mem_univ _)
    _ = ∑ p ∈ collPairs, H.tuples.countP (fun T => decide (p.1 ∈ T ∧ p.2 ∈ T)) := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => by simp [List.countP_eq_card_filter_getElem]
    _ ≤ collPairs.card * H.pairDeg :=
        (Finset.sum_le_sum fun p hp => by
          obtain ⟨hprod, hne, _⟩ := Finset.mem_filter.1 hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.1 hprod
          exact H.pairDeg_spec p.1 (Finset.mem_range.1 h1) p.2 (Finset.mem_range.1 h2) hne).trans_eq
          (by simp only [Finset.sum_const, smul_eq_mul])

/-- **[Moshkovitz2015], Lemma 4.3 (partition-collision bound)**: for any `AgreementSampler n D`
and coloring `lbl : ℕ → α` whose color classes in `[0, n)` each have size at most `ε * n`, at
most an `ε * D * (D - 1) / 2` fraction of sampler tuples contain two distinct coordinates of the
same color. -/
theorem AgreementSampler.countP_colliding_le {α : Type*} [DecidableEq α] {n D : ℕ}
    (H : AgreementSampler n D) (lbl : ℕ → α) {ε : ℝ}
    (hmax : ∀ t < n, (((Finset.range n).filter fun s => lbl s = lbl t).card : ℝ) ≤ ε * (n : ℝ)) :
    ((H.tuples.countP fun T =>
        decide (∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ ≠ t₂ ∧ lbl t₁ = lbl t₂) : ℕ) : ℝ) ≤
      (ε * (D : ℝ) * ((D - 1 : ℕ) : ℝ) / 2) * (H.tuples.length : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hD0 : D = 0 := by
      have hnil : H.tuples[0]'H.tuples_nonempty = [] :=
        List.eq_nil_iff_forall_not_mem.2 fun x hx =>
          Nat.not_lt_zero _ (H.tuple_lt _ (List.getElem_mem H.tuples_nonempty) x hx)
      simpa [hnil] using (H.tuple_length _ (List.getElem_mem H.tuples_nonempty)).symm
    have hcnt0 : H.tuples.countP (fun T =>
        decide (∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ ≠ t₂ ∧ lbl t₁ = lbl t₂)) = 0 :=
      List.countP_eq_zero.2 fun T hT h =>
        let ⟨t₁, ht₁, _⟩ := of_decide_eq_true h
        Nat.not_lt_zero _ (H.tuple_lt T hT t₁ ht₁)
    simp [hD0, hcnt0]
  set S := (Finset.range n).image lbl
  set cnt : α → ℕ := fun β => ((Finset.range n).filter fun s => lbl s = β).card
  let M : ℕ := S.sup cnt
  obtain ⟨β₀, hβ₀, hsup⟩ := Finset.exists_mem_eq_sup S
    ((Finset.nonempty_range_iff.2 hn.ne').image lbl) cnt
  obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.1 hβ₀
  have hM_le : (M : ℝ) ≤ ε * (n : ℝ) :=
    (show M = cnt (lbl t₀) from hsup) ▸ hmax t₀ (Finset.mem_range.1 ht₀)
  have h2bad : 2 * ((H.tuples.countP fun T =>
        decide (∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ ≠ t₂ ∧ lbl t₁ = lbl t₂) : ℕ) : ℝ) ≤
      (M : ℝ) * ((n - 1 : ℕ) : ℝ) * (H.pairDeg : ℝ) := by
    exact_mod_cast (H.two_mul_countP_colliding_le lbl).trans
      (Nat.mul_le_mul_right _ (card_collPairs_le lbl))
  have hpd : (H.pairDeg : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤
      (D : ℝ) * ((D - 1 : ℕ) : ℝ) * (H.tuples.length : ℝ) := by exact_mod_cast H.pairDeg_mul_le
  have hε : 0 ≤ ε := by cast_nlinarith
  have hstep : (M : ℝ) * ((n - 1 : ℕ) : ℝ) * (H.pairDeg : ℝ) ≤
      ε * ((D : ℝ) * ((D - 1 : ℕ) : ℝ) * (H.tuples.length : ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le (by positivity))
      (by positivity)).trans
      ((by ring : _ = ε * ((H.pairDeg : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ))).le.trans
        (mul_le_mul_of_nonneg_left hpd hε))
  linarith

private theorem boostProjGame_light_bad_le {G : ProjGameInstance} {n D : ℕ} {ε : ℝ}
    (hWF : G.WellFormed) (hR : G.IsRightRegular n) (H : AgreementSampler n D)
    {φA : ℕ → ℕ} (hφA : ∀ a < G.numLeft, φA a < G.leftAlphabet) {b : ℕ} (hb : b < G.numRight)
    (hlight : ∀ β < G.rightAlphabet,
      (((G.incEdges b).countP fun e => decide (e.proj.getD (φA e.left) 0 = β) : ℕ) : ℝ) ≤
        ε * (n : ℝ)) :
    open Classical in
    ((Finset.univ.filter fun idx : Fin H.tuples.length =>
      ¬ (boostProjGame G H).TotallyDisagrees φA (b * H.tuples.length + idx.val)).card : ℝ) ≤
      (ε * (D : ℝ) * ((D - 1 : ℕ) : ℝ) / 2) * (H.tuples.length : ℝ) := by
  classical
  have hinc_len : (G.incEdges b).length = n := by simpa [ProjGameInstance.degR_eq] using hR b hb
  let lbl : ℕ → ℕ := fun t =>
    ((G.incEdges b).getD t defaultProjEdge).proj.getD
      (φA ((G.incEdges b).getD t defaultProjEdge).left) 0
  have hcard_le : (Finset.univ.filter fun idx : Fin H.tuples.length =>
      ¬ (boostProjGame G H).TotallyDisagrees φA (b * H.tuples.length + idx.val)).card ≤
      H.tuples.countP (fun T => decide (∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ ≠ t₂ ∧ lbl t₁ = lbl t₂)) := by
    rw [List.countP_eq_card_filter_getElem]
    refine Finset.card_le_card fun idx hidx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ProjGameInstance.TotallyDisagrees,
      boostProjGame_eq, incEdges_boostProjGameByTuples G H.tuples hb idx.isLt, not_forall,
      Classical.not_not, List.mem_map, decide_eq_true_eq] at hidx ⊢
    obtain ⟨_, ⟨t₁, ht₁, rfl⟩, _, ⟨t₂, ht₂, rfl⟩, hneL, heq⟩ := hidx
    exact ⟨t₁, ht₁, t₂, ht₂, fun h => hneL (by rw [h]), heq⟩
  refine (Nat.cast_le.2 hcard_le).trans (H.countP_colliding_le lbl fun t ht => ?_)
  have he : (G.incEdges b).getD t defaultProjEdge ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ (hinc_len.symm ▸ ht)]
    exact (ProjGameInstance.mem_incEdges_iff.1 (List.getElem_mem (hinc_len.symm ▸ ht))).1
  rw [show ((Finset.range n).filter fun s => lbl s = lbl t).card =
      (G.incEdges b).countP (fun e => decide (e.proj.getD (φA e.left) 0 = lbl t)) by
    rw [countP_eq_card_filter_range (G.incEdges b) defaultProjEdge, hinc_len]
    simp [lbl]]
  exact hlight (lbl t) ((hWF.2.2 _ he).2.2 _ (hφA _ (hWF.2.2 _ he).1))

private theorem boostProjGame_bad_split {G : ProjGameInstance} {n D : ℕ}
    (H : AgreementSampler n D) (φA : ℕ → ℕ) :
    open Classical in
    (Finset.univ.filter fun b' : Fin (boostProjGame G H).numRight =>
      ¬ (boostProjGame G H).TotallyDisagrees φA b'.val).card =
    ∑ b ∈ Finset.range G.numRight,
      (Finset.univ.filter fun idx : Fin H.tuples.length =>
        ¬ (boostProjGame G H).TotallyDisagrees φA (b * H.tuples.length + idx.val)).card := by
  classical
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun b' =>
      if ¬ (boostProjGame G H).TotallyDisagrees φA b' then 1 else 0),
    boostProjGame_eq, boostProjGameByTuples_numRight, ← boostProjGame_eq,
    sum_range_mul H.tuples_nonempty]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun idx =>
    if ¬ (boostProjGame G H).TotallyDisagrees φA (b * H.tuples.length + idx) then 1 else 0)]

private theorem boostProjGame_heavy_card_le {G : ProjGameInstance} {n : ℕ} {η ε : ℝ}
    (hWF : G.WellFormed) (hR : G.IsRightRegular n) (hn : 1 ≤ n) (hVal : G.ValueLe η) (hε : 0 < ε)
    {φA φB : ℕ → ℕ} (hφA : ∀ a < G.numLeft, φA a < G.leftAlphabet)
    (hφB : ∀ b < G.numRight, φB b < G.rightAlphabet) :
    let cnt : ℕ → ℕ → ℕ := fun b β =>
      (G.incEdges b).countP fun e => decide (e.proj.getD (φA e.left) 0 = β)
    (((Finset.range G.numRight).filter fun b => ε * (n : ℝ) < (cnt b (φB b) : ℝ)).card : ℝ) ≤
      (η / ε) * (G.numRight : ℝ) := by
  let cnt : ℕ → ℕ → ℕ := fun b β =>
    (G.incEdges b).countP fun e => decide (e.proj.getD (φA e.left) 0 = β)
  let Heavy := (Finset.range G.numRight).filter fun b => ε * (n : ℝ) < (cnt b (φB b) : ℝ)
  have hval := hVal φA φB hφA hφB
  rw [ProjGameInstance.countP_edges_eq_sum_incEdges hWF, G.card_edges_of_rightRegular hWF hR,
    Finset.sum_congr rfl fun b _ => List.countP_congr fun e he => by
      rw [(ProjGameInstance.mem_incEdges_iff.1 he).2]] at hval
  have hlb : (Heavy.card : ℝ) * (ε * (n : ℝ)) ≤
      ∑ b ∈ Finset.range G.numRight, (cnt b (φB b) : ℝ) :=
    ((by simp : (Heavy.card : ℝ) * (ε * (n : ℝ)) = ∑ _b ∈ Heavy, (ε * (n : ℝ))).trans_le
      (Finset.sum_le_sum fun _ hb => (Finset.mem_filter.1 hb).2.le)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _)
  have hle : (Heavy.card : ℝ) * (ε * (n : ℝ)) ≤ η * ((n : ℝ) * (G.numRight : ℝ)) := by
    push_cast at hval
    exact hlb.trans hval
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  cast_nlinarith

/-- **[Moshkovitz2015], Lemma 4.4**: boosting an `n`-right-regular projection game with soundness
`η` via any `AgreementSampler n D` achieves agreement soundness `η / ε + ε * D * (D - 1) / 2` for
every `ε > 0`. -/
theorem boostProjGame_agreementSoundness {G : ProjGameInstance} {n D : ℕ} {η ε : ℝ}
    (hWF : G.WellFormed) (hR : G.IsRightRegular n) (hn : 1 ≤ n) (H : AgreementSampler n D)
    (hVal : G.ValueLe η) (hε : 0 < ε) :
    (boostProjGame G H).AgreementSoundness (η / ε + ε * (D : ℝ) * ((D - 1 : ℕ) : ℝ) / 2) := by
  classical
  intro φA hφA
  let cnt : ℕ → ℕ → ℕ := fun b β =>
    (G.incEdges b).countP fun e => decide (e.proj.getD (φA e.left) 0 = β)
  choose φB hφB using fun b (_ : b < G.numRight) =>
    Finset.exists_mem_eq_sup _ (Finset.nonempty_range_iff.2 hWF.2.1.ne') (cnt b)
  let φB' : ℕ → ℕ := fun b => if h : b < G.numRight then φB b h else 0
  let Heavy := (Finset.range G.numRight).filter fun b => ε * (n : ℝ) < (cnt b (φB' b) : ℝ)
  have hHeavy : (Heavy.card : ℝ) ≤ (η / ε) * (G.numRight : ℝ) :=
    boostProjGame_heavy_card_le hWF hR hn hVal hε hφA fun b hb => by
      simpa only [φB', hb, ↓reduceDIte] using Finset.mem_range.1 (hφB b hb).1
  rw [boostProjGame_bad_split H φA, Nat.cast_sum]
  have hterm : ∀ b ∈ Finset.range G.numRight,
      ((Finset.univ.filter fun idx : Fin H.tuples.length =>
        ¬ (boostProjGame G H).TotallyDisagrees φA (b * H.tuples.length + idx.val)).card : ℝ) ≤
      (if b ∈ Heavy then (H.tuples.length : ℝ) else 0) +
        (ε * (D : ℝ) * ((D - 1 : ℕ) : ℝ) / 2) * (H.tuples.length : ℝ) := by
    intro b hb
    by_cases hH : b ∈ Heavy
    · simp only [hH, ↓reduceIte]
      refine (show ((Finset.univ.filter fun idx : Fin H.tuples.length =>
          ¬ (boostProjGame G H).TotallyDisagrees φA (b * H.tuples.length + idx.val)).card : ℝ) ≤
          (H.tuples.length : ℝ) by
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)).trans
        (le_add_of_nonneg_right (by positivity))
    · simp only [hH, ↓reduceIte, zero_add]
      refine boostProjGame_light_bad_le hWF hR H hφA (Finset.mem_range.1 hb) fun β hβ => ?_
      have hle : cnt b β ≤ cnt b (φB' b) := by
        simpa only [φB', Finset.mem_range.1 hb, ↓reduceDIte] using
          (hφB b (Finset.mem_range.1 hb)).2 ▸ Finset.le_sup (Finset.mem_range.2 hβ)
      exact (Nat.cast_le.2 hle).trans
        (by simpa only [Heavy, Finset.mem_filter, hb, true_and, not_lt] using hH)
  calc ∑ b ∈ Finset.range G.numRight, _
      ≤ ∑ b ∈ Finset.range G.numRight,
          ((if b ∈ Heavy then (H.tuples.length : ℝ) else 0) +
            (ε * (D : ℝ) * ((D - 1 : ℕ) : ℝ) / 2) * (H.tuples.length : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (Heavy.card : ℝ) * (H.tuples.length : ℝ) +
          (G.numRight : ℝ) * ((ε * (D : ℝ) * ((D - 1 : ℕ) : ℝ) / 2) * (H.tuples.length : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.filter_subset _ _),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ (η / ε + ε * (D : ℝ) * ((D - 1 : ℕ) : ℝ) / 2) * ((boostProjGame G H).numRight : ℝ) :=
        (add_le_add_left (mul_le_mul_of_nonneg_right hHeavy (Nat.cast_nonneg _)) _).trans_eq (by
          rw [boostProjGame_eq, boostProjGameByTuples_numRight]
          push_cast
          ring)

end Cslib.PCP

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.PCP

-- Non-vacuity check (i): 2-left-vertex `WellFormed` game witnessing both passing and failing
-- `TotallyDisagrees` and both passing (`1 / 2`) and failing (`1 / 4`) `AgreementSoundness`.
private example :
    let G : ProjGameInstance :=
      ⟨2, 2, 2, 2, [⟨0, 0, [0, 1]⟩, ⟨1, 0, [0, 1]⟩, ⟨0, 1, [0, 1]⟩, ⟨1, 1, [1, 0]⟩]⟩
    let φA : ℕ → ℕ := fun a => if a = 0 then 0 else 1
    G.WellFormed ∧ G.TotallyDisagrees φA 0 ∧ ¬ G.TotallyDisagrees φA 1 ∧
      G.AgreementSoundness (1 / 2) ∧ ¬ G.AgreementSoundness (1 / 4) := by
  classical
  let G : ProjGameInstance :=
    ⟨2, 2, 2, 2, [⟨0, 0, [0, 1]⟩, ⟨1, 0, [0, 1]⟩, ⟨0, 1, [0, 1]⟩, ⟨1, 1, [1, 0]⟩]⟩
  have hinc0 : G.incEdges 0 = [⟨0, 0, [0, 1]⟩, ⟨1, 0, [0, 1]⟩] := by
    rw [ProjGameInstance.incEdges_eq]; decide
  have hinc1 : G.incEdges 1 = [⟨0, 1, [0, 1]⟩, ⟨1, 1, [1, 0]⟩] := by
    rw [ProjGameInstance.incEdges_eq]; decide
  have htd0 : ∀ φ, φ 0 < 2 → φ 1 < 2 → φ 0 ≠ φ 1 → G.TotallyDisagrees φ 0 := fun φ h0 h1 hne => by
    intro e₁ he₁ e₂ he₂ hl
    simp only [hinc0, List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
    have h0' : φ 0 = 0 ∨ φ 0 = 1 := by omega
    have h1' : φ 1 = 0 ∨ φ 1 = 1 := by omega
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
      rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;> simp_all
  have htd1 : ∀ φ, φ 0 < 2 → φ 0 = φ 1 → G.TotallyDisagrees φ 1 := fun φ h0 heq => by
    intro e₁ he₁ e₂ he₂ hl
    simp only [hinc1, List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
    have h0' : φ 0 = 0 ∨ φ 0 = 1 := by omega
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
      first | exact absurd rfl hl | (rcases h0' with h0' | h0' <;> simp [← heq, h0'])
  refine ⟨⟨by decide, by decide, fun e he => ?_⟩, htd0 _ (by decide) (by decide) (by decide),
    fun htd => htd ⟨0, 1, [0, 1]⟩ (by rw [hinc1]; simp) ⟨1, 1, [1, 0]⟩ (by rw [hinc1]; simp)
      (by decide) rfl, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, fun σ hσ => by
        dsimp only at hσ
        rcases σ with _ | _ | _ <;> first | decide | omega⟩
  · intro φ hφ
    have h0 := hφ 0 (by decide)
    have h1 := hφ 1 (by decide)
    have ⟨b₀, hb₀⟩ : ∃ b₀ : Fin 2, G.TotallyDisagrees φ b₀.val :=
      if h01 : φ 0 = φ 1 then ⟨⟨1, by decide⟩, htd1 φ h0 h01⟩
      else ⟨⟨0, by decide⟩, htd0 φ h0 h1 h01⟩
    have hsub : (Finset.univ.filter fun b : Fin 2 => ¬ G.TotallyDisagrees φ b.val) ⊆
        Finset.univ.erase b₀ := fun _ hb =>
      Finset.mem_erase.2 ⟨fun h => (Finset.mem_filter.1 hb).2 (h ▸ hb₀), Finset.mem_univ _⟩
    have hcard : (Finset.univ.filter fun b : Fin 2 => ¬ G.TotallyDisagrees φ b.val).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hcr : ((Finset.univ.filter fun b : Fin G.numRight =>
        ¬ G.TotallyDisagrees φ b.val).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hnr : (G.numRight : ℝ) = 2 := by simp [G]
    linarith
  · intro hAS
    have hle := hAS (fun _ => 0) fun _ _ => by decide
    have hfail : ¬ G.TotallyDisagrees (fun _ => 0) 0 := fun htd =>
      htd ⟨0, 0, [0, 1]⟩ (by simp [hinc0]) ⟨1, 0, [0, 1]⟩ (by simp [hinc0]) (by decide) rfl
    have h1 : 1 ≤ (Finset.univ.filter fun b : Fin G.numRight =>
        ¬ G.TotallyDisagrees (fun _ => 0) b.val).card :=
      Finset.card_pos.2 ⟨⟨0, by decide⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfail⟩⟩
    have h1r : (1 : ℝ) ≤ ((Finset.univ.filter fun b : Fin G.numRight =>
        ¬ G.TotallyDisagrees (fun _ => 0) b.val).card : ℝ) := by exact_mod_cast h1
    have hnr : (G.numRight : ℝ) = 2 := by simp [G]
    linarith

-- Concrete ordered-pair `AgreementSampler 100 2` reused across the quantitative non-vacuity checks.
private noncomputable def witnessPairSampler100 : AgreementSampler 100 2 :=
  let S := (Finset.range 100).offDiag
  have hS : S.card = 100 * 99 := by rw [Finset.offDiag_card, Finset.card_range]
  have hcnt (P : List ℕ → Bool) :
      (S.toList.map fun q => [q.1, q.2]).countP P =
        (S.filter fun q => P [q.1, q.2] = true).card := by
    rw [List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((Finset.nodup_toList S).filter _)]
    congr 1; ext q; simp
  { tuples := S.toList.map fun p => [p.1, p.2]
    leftDeg := 2 * 99
    pairDeg := 2
    tuples_nonempty := by simp [hS]
    tuple_length := fun _ hT => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hT; rfl
    tuple_nodup := fun _ hT => by
      obtain ⟨_, hp, rfl⟩ := List.mem_map.1 hT
      simp [(Finset.mem_offDiag.1 (Finset.mem_toList.1 hp)).2.2]
    tuple_lt := fun _ hT i hi => by
      obtain ⟨_, hp, rfl⟩ := List.mem_map.1 hT
      have hp' := Finset.mem_offDiag.1 (Finset.mem_toList.1 hp)
      rcases List.mem_cons.1 hi with rfl | hi
      exacts [Finset.mem_range.1 hp'.1, Finset.mem_range.1 (List.mem_singleton.1 hi ▸ hp'.2.1)]
    leftDeg_spec := fun i hi => by
      rw [hcnt]
      have heq : (S.filter fun q => decide (i ∈ [q.1, q.2]) = true) =
          ({i} ×ˢ (Finset.range 100).erase i) ∪ ((Finset.range 100).erase i ×ˢ {i}) := by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_filter, Finset.mem_offDiag, decide_eq_true_eq, List.mem_cons,
          List.not_mem_nil, or_false, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
          Finset.mem_erase, Finset.mem_range]
        grind
      have hdisj : Disjoint ({i} ×ˢ (Finset.range 100).erase i)
          ((Finset.range 100).erase i ×ˢ {i}) :=
        Finset.disjoint_left.2 fun _ h1 h2 => by
          simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_singleton] at h1 h2
          grind
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
        Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_range.2 hi),
        Finset.card_range]
    pairDeg_spec := fun i _ j _ hij => by
      rw [hcnt]
      refine (Finset.card_le_card (t := {(i, j), (j, i)}) fun q hq => ?_).trans
        (Finset.card_pair fun h => hij (Prod.mk.inj h).1).le
      simp only [Finset.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
        or_false, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hq ⊢
      grind
    pairDeg_mul_le := by simp [hS] }

-- Non-vacuity check (ii): concrete `< 1` evaluation of `AgreementSampler.countP_colliding_le`
-- (`ε = 1 / 100`, bound `1 / 100 < 1`) on `witnessPairSampler100`.
private example :
    ((witnessPairSampler100.tuples.countP fun T =>
        decide (∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ ≠ t₂ ∧ id t₁ = id t₂) : ℕ) : ℝ) ≤
      (1 / 100 : ℝ) * (witnessPairSampler100.tuples.length : ℝ) ∧ (1 / 100 : ℝ) < 1 := by
  have h := witnessPairSampler100.countP_colliding_le id (ε := 1 / 100) fun t ht => by
    have hcard : ((Finset.range 100).filter fun s => s = t).card ≤ 1 :=
      (Finset.card_le_card (t := {t}) fun _ hs => by simpa using (Finset.mem_filter.1 hs).2).trans
        (by simp)
    have hcr : (((Finset.range 100).filter fun s => id s = id t).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    linarith
  refine ⟨?_, by linarith⟩
  convert h using 1
  simp only [Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat]
  ring

-- Non-vacuity check (iii): concrete `< 1` evaluation of `boostProjGame_agreementSoundness`
-- (`δ = 1 / 5 < 1`) and `listAgreementSoundness_of_agreementSoundness` (`ℓ = 2`, `4 / 5 < 1`)
-- on a 100-left-vertex `WellFormed` right-regular simple game with value `1 / 100`.
private example :
    ∃ (G : ProjGameInstance) (H : AgreementSampler 100 2),
      G.WellFormed ∧ G.IsRightRegular 100 ∧ G.IsSimple ∧ G.ValueLe (1 / 100) ∧
      (boostProjGame G H).AgreementSoundness (1 / 5) ∧
      (boostProjGame G H).ListAgreementSoundness 2 (4 / 5) ∧
      (1 / 5 : ℝ) < 1 ∧ (4 / 5 : ℝ) < 1 := by
  let G : ProjGameInstance := ⟨100, 1, 1, 100, (List.range 100).map fun a => ⟨a, 0, [a]⟩⟩
  let H := witnessPairSampler100
  have hWF : G.WellFormed := ⟨by decide, by decide, fun _ he => by
    obtain ⟨_, ha, rfl⟩ := List.mem_map.1 he
    exact ⟨List.mem_range.1 ha, Nat.zero_lt_one, fun _ hσ => by
      simpa [Nat.lt_one_iff.1 hσ] using List.mem_range.1 ha⟩⟩
  have hR : G.IsRightRegular 100 := fun _ hb => by
    rw [Nat.lt_one_iff.1 hb, ProjGameInstance.degR_eq, ProjGameInstance.incEdges_eq]
    simp [G, List.filter_map, Function.comp_def]
  have hSimp : G.IsSimple := by
    simpa [ProjGameInstance.IsSimple, G, List.map_map, Function.comp_def] using
      List.nodup_range.map (f := fun a => (a, 0)) fun _ _ h => (Prod.mk.inj h).1
  have hVal : G.ValueLe (1 / 100) := fun φA φB hA _ => by
    have hcnt : G.edges.countP (fun e => decide (e.proj.getD (φA e.left) 0 = φB e.right)) ≤ 1 := by
      rw [show G.edges.countP (fun e => decide (e.proj.getD (φA e.left) 0 = φB e.right)) =
          (List.range 100).countP (fun a => decide (a = φB 0)) by
        simpa [G, List.countP_map] using List.countP_congr fun a ha => by
          simp [Nat.lt_one_iff.1 (hA a (List.mem_range.1 ha))]]
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      exact (Finset.card_le_card (t := {φB 0}) fun _ ha => by
        simpa using (List.mem_filter.1 (List.mem_toFinset.1 ha)).2).trans (by simp)
    have hcr : ((G.edges.countP fun e =>
        decide (e.proj.getD (φA e.left) 0 = φB e.right) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hcnt
    have hlen : (G.edges.length : ℝ) = 100 := by simp [G]
    linarith
  have hAS : (boostProjGame G H).AgreementSoundness (1 / 5) := by
    convert boostProjGame_agreementSoundness hWF hR (by decide) H hVal (ε := 1 / 10) (by linarith)
      using 1
    simp only [Nat.reduceSub, Nat.cast_one]; ring
  have hLAS : (boostProjGame G H).ListAgreementSoundness 2 (4 / 5) := by
    convert listAgreementSoundness_of_agreementSoundness (ℓ := 2)
      (boostProjGame_wellFormed hWF hR H) hAS using 1
    simp only [Nat.cast_ofNat]; ring
  exact ⟨G, H, hWF, hR, hSimp, hVal, hAS, hLAS, by linarith, by linarith⟩

-- Non-vacuity check (iv): `(2, 1)`-bi-regular projection game with 1 left and 2 right vertices
-- obeys `biRegular_card_edges` (`2 * 1 = 2 = 1 * 2`).
private example :
    let G : ProjGameInstance := ⟨1, 2, 2, 2, [⟨0, 0, [0, 1]⟩, ⟨0, 1, [0, 1]⟩]⟩
    G.edges.length = 2 ∧ G.degL 0 = 2 ∧ G.degR 0 = 1 ∧ G.degR 1 = 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [ProjGameInstance.degL_eq, ProjGameInstance.leftEdges_eq]; decide
  · rw [ProjGameInstance.degR_eq, ProjGameInstance.incEdges_eq]; decide
  · rw [ProjGameInstance.degR_eq, ProjGameInstance.incEdges_eq]; decide

-- Boundary check (v): well-formed multigraph parallel-edge boundary.
-- Two distinct parallel edges from left vertex `0` both projecting `0 ↦ 0` do not cause agreement
-- when left vertex `1` projects `0 ↦ 1`, whereas a contrasting `0 ↦ 0` projection from vertex `1`
-- breaks both `TotallyDisagrees` and `ListTotallyDisagrees`.
private example :
    let e₀ : ProjEdge := ⟨0, 0, [0, 0]⟩
    let e₁ : ProjEdge := ⟨0, 0, [0, 1]⟩
    let G : ProjGameInstance := ⟨2, 1, 2, 2, [e₀, e₁, ⟨1, 0, [1, 1]⟩]⟩
    let G' : ProjGameInstance := ⟨2, 1, 2, 2, [e₀, e₁, ⟨1, 0, [0, 0]⟩]⟩
    let φA : ℕ → ℕ := fun _ => 0
    let L : ℕ → Finset ℕ := fun _ => {0}
    e₀ ≠ e₁ ∧
      G.WellFormed ∧ ¬ G.IsSimple ∧ G.TotallyDisagrees φA 0 ∧ G.ListTotallyDisagrees L 0 ∧
      G'.WellFormed ∧ ¬ G'.IsSimple ∧ ¬ G'.TotallyDisagrees φA 0 ∧
        ¬ G'.ListTotallyDisagrees L 0 := by
  intro e₀ e₁ G G' φA L
  have hinc : G.incEdges 0 = [e₀, e₁, ⟨1, 0, [1, 1]⟩] := by
    rw [ProjGameInstance.incEdges_eq]
    decide
  have hinc' : G'.incEdges 0 = [e₀, e₁, ⟨1, 0, [0, 0]⟩] := by
    rw [ProjGameInstance.incEdges_eq]
    decide
  have htd : G.TotallyDisagrees φA 0 := by
    simp only [ProjGameInstance.TotallyDisagrees, hinc]
    decide
  have hltd : G.ListTotallyDisagrees L 0 := by
    intro a ha b hb hne σ₁ hσ₁ σ₂ hσ₂
    simp only [L, Finset.mem_singleton] at hσ₁ hσ₂
    subst hσ₁ hσ₂
    exact htd a ha b hb hne
  have hntd : ¬ G'.TotallyDisagrees φA 0 := fun h =>
    h e₀ (by simp [hinc']) ⟨1, 0, [0, 0]⟩ (by simp [hinc']) (by decide) rfl
  have hnltd : ¬ G'.ListTotallyDisagrees L 0 := fun h =>
    hntd fun a ha b hb hne =>
      h a ha b hb hne 0 (Finset.mem_singleton_self 0) 0 (Finset.mem_singleton_self 0)
  have hwf : G.WellFormed ∧ G'.WellFormed := by
    simp only [ProjGameInstance.WellFormed, G, G', e₀, e₁]
    decide
  have hns : ¬ G.IsSimple ∧ ¬ G'.IsSimple := by
    simp only [ProjGameInstance.IsSimple, G, G', e₀, e₁]
    decide
  exact ⟨by decide, hwf.1, hns.1, htd, hltd, hwf.2, hns.2, hntd, hnltd⟩

end Cslib.PCP
