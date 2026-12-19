/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.DAP.Games
public import CslibFrontier.Crypto.Protocols.DAP.VIDPF
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Mastic VIDPF Tree-Consistency and Malformed-Input Robustness Reductions

Concrete and uniform strict-PPT L3 security reductions for Mastic VIDPF (`draft-mouris-cfrg-mastic`,
background context; locator not verified; tracking issue `#18410`):

1. **VIDPF Tree-Consistency from Standard CRHF (`CollisionResistant`):**
   - `vidpfProofHashCollisionRed` extracts a colliding pair of encoded per-node proof lists for
     `hProof` whenever a well-formed VIDPF submission passes `H_proof` tag equality (`tag₀ = tag₁`)
     while disagreeing on at least one per-node proof `π₀(q) ≠ π₁(q)`.
   - `vidpfNodeHashCollisionRed` scans `sub.queries` for the first query where both servers share
     equal control bits (`ctrl₀ = ctrl₁`) yet derive distinct pads (`outPad₀ ≠ outPad₁ ∨ proofPad₀ ≠
     proofPad₁`), extracting a direct collision in `hNode` via fixed-length XOR cancellation.
   - Both reductions carry direct uniform strict-PPT efficiency certificates
     (`isPPT_vidpfProofHashCollisionRed`, `isPPT_vidpfNodeHashCollisionRed`), yielding the concrete
     bound (`vidpf_treeConsistency_succProbability_le`) and the asymptotic theorem
     (`vidpf_treeConsistency_negligible_of_crhf`) assuming only standard `CollisionResistant hProof`
     and `CollisionResistant hNode`.
2. **Mastic (`VIDPF + FLP`) Malformed-Input Robustness (`mastic_robustness_le`):**
   - Composes Mastic's deterministic `H_proof` tag agreement check with `VDAF.FLP` soundness
     (`Cslib.Crypto.Protocols.VDAF.FLP.succProbability_verifyGame_le`) to prove
     `(masticVDAF ...).IsRobust (masticValidReport flp) flp.soundnessError`: honest aggregators
     disagree with probability `0`, and any submission whose reconstructed weight violates
     `flp.circuit.Valid` is accepted with probability at most `flp.soundnessError`
     (`(2 * numMul) / (|F| - numMul)`).

## Scope

This module proves the CRHF tree-consistency reduction for word-level VIDPF submissions and the
single-report non-adaptive robustness of `masticVDAF`; single-server PRG privacy for VIDPF lives in
`DAP.VIDPFPrivacy`, and end-to-end DAP confidentiality and anti-replay batch privacy live in
`DAP.Security`.

## Main definitions

* `Cslib.Crypto.Protocols.DAP.vidpfProofHashCollisionRed`,
  `Cslib.Crypto.Protocols.DAP.findNodeHashCollisionPair`,
  `Cslib.Crypto.Protocols.DAP.vidpfNodeHashCollisionRed`: explicit CRHF collision extractors.
* `Cslib.Crypto.Protocols.DAP.masticValidReport`: Mastic report validity predicate requiring the
  reconstructed weight vector `(inShares 0).weightShare + (inShares 1).weightShare` to satisfy
  `flp.circuit.Valid`.

## Main results

* `Cslib.Crypto.Protocols.DAP.isPPT_vidpfProofHashCollisionRed`,
  `Cslib.Crypto.Protocols.DAP.isPPT_vidpfNodeHashCollisionRed`: uniform strict-PPT certificates
  for both CRHF reductions.
* `Cslib.Crypto.Protocols.DAP.vidpf_treeConsistency_succProbability_le`,
  `Cslib.Crypto.Protocols.DAP.vidpf_treeConsistency_negligible_of_crhf`: concrete and asymptotic
  VIDPF tree-consistency reductions from standard `CollisionResistant`.
* `Cslib.Crypto.Protocols.DAP.mastic_robustness_le`: Mastic (`VIDPF + FLP`) malformed-input
  robustness (`VDAF.IsRobust`).

## References

* D. Mouris, C. Patton, N. G. Tsoutsos, *Mastic: Private Weighted Heavy-Hitters and
  Attribute-Based Metrics* (`draft-mouris-cfrg-mastic`, background context; locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 8.1 (collision-resistant hash families).
-/

public section

namespace Cslib.Crypto.Protocols.DAP

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.VDAF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Explicit CRHF Collision Reductions for VIDPF Tree Consistency -/

/-- Explicit CRHF reduction extracting a colliding pair of encoded per-node proof lists for
`hProof` from a VIDPF tree-consistency adversary `A`. -/
@[expose] noncomputable def vidpfProofHashCollisionRed
    (gen : List Bool → List Bool) (hNode : List Bool → List Bool → List Bool) (κ : ℕ → ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission) : CollisionFinder :=
  fun n kProof => do
    let kNode ← BitString.sampleList n
    let sub ← A n kProof kNode
    let p₀ := encList encBits
      (vidpfWordNodeProofList gen hNode kNode (κ n) false sub.seed₀ sub.levels sub.queries)
    let p₁ := encList encBits
      (vidpfWordNodeProofList gen hNode kNode (κ n) true sub.seed₁ sub.levels sub.queries)
    pure (p₀, p₁)

/-- Predicate identifying a query where both servers share equal control bits (`ctrl₀ = ctrl₁`) yet
derive distinct `(outPad, proofPad)` values. -/
@[expose] def isNodePadDivergent (gen : List Bool → List Bool) (κ : ℕ)
    (sub : VIDPFWordSubmission) (q : VIDPFWordQuery) : Bool :=
  let st₀ := vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q
  let st₁ := vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q
  st₀.ctrl == st₁.ctrl &&
    (vidpfWordOutPad gen κ st₀.seed != vidpfWordOutPad gen κ st₁.seed ||
      vidpfWordProofPad gen κ st₀.seed != vidpfWordProofPad gen κ st₁.seed)

/-- Deterministic extractor scanning `sub.queries` for the first query satisfying
`isNodePadDivergent`, returning the two framed `H_node` inputs `(in₀, in₁)`. -/
@[expose] def findNodeHashCollisionPair (gen : List Bool → List Bool) (κ : ℕ)
    (sub : VIDPFWordSubmission) : List Bool × List Bool :=
  match sub.queries.find? (isNodePadDivergent gen κ sub) with
  | none => ([], [])
  | some q =>
    let st₀ := vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q
    let st₁ := vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q
    let pref := q.path.take q.depth
    (encTripleBits (pref, vidpfWordOutPad gen κ st₀.seed, vidpfWordProofPad gen κ st₀.seed),
     encTripleBits (pref, vidpfWordOutPad gen κ st₁.seed, vidpfWordProofPad gen κ st₁.seed))

/-- Explicit CRHF reduction extracting a colliding pair of framed `H_node` inputs from a VIDPF
tree-consistency adversary `A`. -/
@[expose] noncomputable def vidpfNodeHashCollisionRed
    (gen : List Bool → List Bool) (κ : ℕ → ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission) : CollisionFinder :=
  fun n kNode => do
    let kProof ← BitString.sampleList n
    let sub ← A n kProof kNode
    pure (findNodeHashCollisionPair gen (κ n) sub)

/-! ### 2. Strict-PPT Efficiency Certificates for Both CRHF Reductions -/

private theorem length_vidpfWordStep_seed_le (gen : List Bool → List Bool) (κ : ℕ)
    (st : VIDPFWordNode) (cw : VIDPFWordLevelCW) (dir : Bool) :
    (vidpfWordStep gen κ st cw dir).seed.length ≤ κ := by
  dsimp only [vidpfWordStep]
  cases dir <;> cases st.ctrl <;> simp

private theorem vidpfWordStep_polyTime {gen : List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits) :
    ComputableInPolyTime
      (fun p : (ℕ × VIDPFWordNode) × (VIDPFWordLevelCW × Bool) =>
        vidpfWordStep gen p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encVIDPFWordNode) (encProd encVIDPFWordLevelCW encBool))
      encVIDPFWordNode := by
  realize_ppt [vidpfWordStep]

private theorem vidpfWordEvalNode_polyTime {gen : List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits) (b : Bool) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool × List VIDPFWordLevelCW) × VIDPFWordQuery =>
        vidpfWordEvalNode gen x.1.1 b x.1.2.1 x.1.2.2 x.2)
      (encProd (encProd encUnary (encProd encBits (encList encVIDPFWordLevelCW)))
        encVIDPFWordQuery)
      encVIDPFWordNode := by
  let encIn := encProd (encProd encUnary (encProd encBits (encList encVIDPFWordLevelCW)))
    encVIDPFWordQuery
  have hstep := vidpfWordStep_polyTime hgen
  unfold vidpfWordEvalNode
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encUnary)
    (encL := encList (encProd encVIDPFWordLevelCW encBool))
    (encB := encVIDPFWordNode)
    (encA := encProd encVIDPFWordLevelCW encBool)
    (encIn := encIn)
    (par := fun x => x.1.1)
    (list := fun x => (x.1.2.2.take x.2.depth).zip x.2.path)
    (init := fun x => ⟨x.1.2.1, b⟩)
    (step := fun κ st p => vidpfWordStep gen κ st p.1 p.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hstep
    (growth := fun x => 2 * x.1.1 + 2)
    (by
      simpa only [encUnary_apply, List.length_replicate] using
        (by realize_ppt : ComputableInPolyTime (fun x : (ℕ × List Bool × List VIDPFWordLevelCW) ×
          VIDPFWordQuery => 2 * x.1.1 + 2) encIn encUnary).polyBounded_length)
    (fun x st p _ => by
      have hlen := length_vidpfWordStep_seed_le gen x.1.1 st p.1 p.2
      simp only [encVIDPFWordNode_apply, length_encProd, encBits_apply]
      have hb1 : ∀ u : Bool, (encBool u).length = 1 := fun u => by cases u <;> rfl
      simp only [hb1]
      omega)

private theorem vidpfWordNodeProof_polyTime {gen : List Bool → List Bool}
    {hNode : List Bool → List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits) (b : Bool) :
    ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × (List Bool × List VIDPFWordLevelCW)) × VIDPFWordQuery =>
        vidpfWordNodeProof gen hNode x.1.1.2 x.1.1.1 b x.1.2.1 x.1.2.2 x.2)
      (encProd (encProd (encProd encUnary encBits)
          (encProd encBits (encList encVIDPFWordLevelCW)))
        encVIDPFWordQuery)
      encBits := by
  have _ := vidpfWordEvalNode_polyTime hgen b
  realize_ppt [vidpfWordNodeProof, vidpfWordOutPad, vidpfWordProofPad, defaultVIDPFWordLevelCW,
    encTripleBits]

private theorem vidpfWordNodeProofList_polyTime {gen : List Bool → List Bool}
    {hNode : List Bool → List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits) (b : Bool) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool) × VIDPFWordSubmission =>
        vidpfWordNodeProofList gen hNode x.1.2 x.1.1 b
          (if b then x.2.seed₁ else x.2.seed₀) x.2.levels x.2.queries)
      (encProd (encProd encUnary encBits) encVIDPFWordSubmission)
      (encList encBits) := by
  have _ := vidpfWordNodeProof_polyTime hgen hHNode b
  realize_ppt [vidpfWordNodeProofList]

/-- Framed bit-string encoding of a VIDPF tree-consistency adversary's input
`(n, kProof, kNode)`. -/
abbrev encVIDPFAdvInput : (ℕ × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- **Strict-PPT certificate for `vidpfProofHashCollisionRed`**: whenever `gen`, `hNode`, and `κ`
are polynomial-time and `A` is uniform strict PPT, `vidpfProofHashCollisionRed` is a uniform strict
PPT `CollisionFinder`. -/
@[program_certificate]
theorem isPPT_vidpfProofHashCollisionRed
    {gen : List Bool → List Bool} {hNode : List Bool → List Bool → List Bool} {κ : ℕ → ℕ}
    {A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits)
    (hκ : ComputableInPolyTime κ encUnary encUnary)
    (hA : IsPPTOn encVIDPFAdvInput encVIDPFWordSubmission
      (fun p => A p.1 p.2.1 p.2.2)) :
    IsPPT (encProd encBits encBits) (vidpfProofHashCollisionRed gen hNode κ A) := by
  have h0 := vidpfWordNodeProofList_polyTime hgen hHNode false
  have h1 := vidpfWordNodeProofList_polyTime hgen hHNode true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  unfold vidpfProofHashCollisionRed
  realize_ppt

/-- **Strict-PPT certificate for `vidpfNodeHashCollisionRed`**: whenever `gen` and `κ` are
polynomial-time and `A` is uniform strict PPT, `vidpfNodeHashCollisionRed` is a uniform strict PPT
`CollisionFinder`. -/
@[program_certificate]
theorem isPPT_vidpfNodeHashCollisionRed
    {gen : List Bool → List Bool} {κ : ℕ → ℕ}
    {A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hκ : ComputableInPolyTime κ encUnary encUnary)
    (hA : IsPPTOn encVIDPFAdvInput encVIDPFWordSubmission
      (fun p => A p.1 p.2.1 p.2.2)) :
    IsPPT (encProd encBits encBits) (vidpfNodeHashCollisionRed gen κ A) := by
  have _ := vidpfWordEvalNode_polyTime hgen false
  have _ := vidpfWordEvalNode_polyTime hgen true
  have hfind : ComputableInPolyTime
      (fun x : ℕ × VIDPFWordSubmission => findNodeHashCollisionPair gen x.1 x.2)
      (encProd encUnary encVIDPFWordSubmission) (encProd encBits encBits) := by
    realize_ppt [findNodeHashCollisionPair, isNodePadDivergent, vidpfWordOutPad,
      vidpfWordProofPad, encTripleBits]
  unfold vidpfNodeHashCollisionRed
  realize_ppt

/-! ### 3. Concrete and Asymptotic CRHF Tree-Consistency Reduction Theorems -/

private theorem zipWith_xor_cancel :
    ∀ (x c : List Bool), x.length = c.length →
      List.zipWith Bool.xor (List.zipWith Bool.xor x c) c = x
  | [], [], _ => rfl
  | u :: us, v :: vs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zipWith_cons_cons, zipWith_xor_cancel us vs h, List.cons.injEq, and_true]
    cases u <;> cases v <;> rfl

private theorem zipWith_xor_eq_of_eq_length {a b c : List Bool}
    (ha : a.length = c.length) (hb : b.length = c.length)
    (h : List.zipWith xor a c = List.zipWith xor b c) : a = b := by
  have h1 := congrArg (fun l => List.zipWith Bool.xor l c) h
  simpa only [show (xor : Bool → Bool → Bool) = Bool.xor from rfl,
    zipWith_xor_cancel a c ha, zipWith_xor_cancel b c hb] using h1

private theorem vidpfWordTreeInconsistent_implies_collision
    (gen : List Bool → List Bool) (hNode hProof : List Bool → List Bool → List Bool)
    {κ ν n : ℕ} (hNodeLen : ∀ k m, (hNode k m).length = ν)
    (kNode kProof : List Bool) (sub : VIDPFWordSubmission)
    (hinc : vidpfWordTreeInconsistent gen hNode hProof ν kNode kProof κ sub = true) :
    isCollision hProof (fun _ _ => true) n kProof
        (encList encBits (vidpfWordNodeProofList gen hNode kNode κ false sub.seed₀
          sub.levels sub.queries))
        (encList encBits (vidpfWordNodeProofList gen hNode kNode κ true sub.seed₁
          sub.levels sub.queries)) = true ∨
      isCollision hNode (fun _ _ => true) n kNode
        (findNodeHashCollisionPair gen κ sub).1
        (findNodeHashCollisionPair gen κ sub).2 = true := by
  simp only [vidpfWordTreeInconsistent, vidpfWordSubmissionWellFormed, Bool.and_eq_true,
    beq_iff_eq, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hinc
  obtain ⟨⟨⟨hwfCW, hwfQ⟩, htagEq⟩, q0, hq0Mem, hq0Inc⟩ := hinc
  by_cases hproofDiff :
      vidpfWordNodeProofList gen hNode kNode κ false sub.seed₀ sub.levels sub.queries ≠
        vidpfWordNodeProofList gen hNode kNode κ true sub.seed₁ sub.levels sub.queries
  · left
    rw [isCollision_eq_true_iff]
    refine ⟨rfl, rfl, fun heq => hproofDiff ((encList encBits).injective heq), htagEq⟩
  · right
    push Not at hproofDiff
    have hpiEq : ∀ q ∈ sub.queries,
        vidpfWordNodeProof gen hNode kNode κ false sub.seed₀ sub.levels q =
          vidpfWordNodeProof gen hNode kNode κ true sub.seed₁ sub.levels q := by
      intro q hq
      have hzip : ∀ (l : List VIDPFWordQuery) (f g : VIDPFWordQuery → List Bool),
          l.map f = l.map g → ∀ x ∈ l, f x = g x := by
        intro l f g hmap x hx
        induction l with
        | nil => cases hx
        | cons a as ih =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hmap.1
          · exact ih hmap.2 hx'
      exact hzip sub.queries _ _ hproofDiff q hq
    have hdiv0 : isNodePadDivergent gen κ sub q0 = true := by
      simp only [vidpfWordQueryInconsistent, Bool.or_eq_true, bne_iff_ne] at hq0Inc
      rcases hq0Inc with hne | hdiv
      · exact absurd (hpiEq q0 hq0Mem) hne
      · simpa only [isNodePadDivergent, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
          bne_iff_ne] using hdiv
    obtain ⟨q, hfind⟩ : ∃ q, sub.queries.find? (isNodePadDivergent gen κ sub) = some q := by
      cases hf : sub.queries.find? (isNodePadDivergent gen κ sub) with
      | none =>
        have hfalse := List.find?_eq_none.mp hf q0 hq0Mem
        exact absurd hdiv0 (by simpa using hfalse)
      | some q => exact ⟨q, rfl⟩
    have hqMem : q ∈ sub.queries := List.mem_of_find?_eq_some hfind
    have hqDiv : isNodePadDivergent gen κ sub q = true := List.find?_some hfind
    simp only [isNodePadDivergent, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      bne_iff_ne] at hqDiv
    obtain ⟨hctrlEq, hpadDiff⟩ := hqDiv
    have hpi := hpiEq q hqMem
    simp only [vidpfWordNodeProof, hctrlEq] at hpi
    have hdepth := hwfQ q hqMem
    have hlt : q.depth - 1 < sub.levels.length := by omega
    have hcwMem : sub.levels.getD (q.depth - 1) defaultVIDPFWordLevelCW ∈ sub.levels := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact List.getElem_mem hlt
    have hcwLen : (sub.levels.getD (q.depth - 1) defaultVIDPFWordLevelCW).proofCW.length = ν :=
      hwfCW _ hcwMem
    have hhashEq :
        hNode kNode (encTripleBits (q.path.take q.depth,
          vidpfWordOutPad gen κ (vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q).seed,
          vidpfWordProofPad gen κ (vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q).seed)) =
        hNode kNode (encTripleBits (q.path.take q.depth,
          vidpfWordOutPad gen κ (vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).seed,
          vidpfWordProofPad gen κ (vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).seed)) := by
      cases hct : (vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).ctrl
      · simpa only [hct, Bool.false_eq_true, ↓reduceIte] using hpi
      · simp only [hct, ↓reduceIte] at hpi
        exact zipWith_xor_eq_of_eq_length ((hNodeLen _ _).trans hcwLen.symm)
          ((hNodeLen _ _).trans hcwLen.symm) hpi
    have hinNe :
        encTripleBits (q.path.take q.depth,
          vidpfWordOutPad gen κ (vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q).seed,
          vidpfWordProofPad gen κ (vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q).seed) ≠
        encTripleBits (q.path.take q.depth,
          vidpfWordOutPad gen κ (vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).seed,
          vidpfWordProofPad gen κ (vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).seed) := by
      intro heq
      have hpair := encTripleBits.injective heq
      rcases hpadDiff with h1 | h2
      · exact h1 (congrArg (fun x => x.2.1) hpair)
      · exact h2 (congrArg (fun x => x.2.2) hpair)
    simp only [findNodeHashCollisionPair, hfind, isCollision_eq_true_iff]
    exact ⟨trivial, trivial, hinNe, hhashEq⟩

/-- **Concrete CRHF reduction bound for VIDPF tree consistency:** for every adversary `A` and
security parameter `n`, whenever `hNode` has fixed digest length `ν n`, the probability that `A`
breaks VIDPF tree consistency is bounded by the sum of the collision-finding probabilities of
`vidpfProofHashCollisionRed` (against `hProof`) and `vidpfNodeHashCollisionRed` (against `hNode`).
-/
theorem vidpf_treeConsistency_succProbability_le
    (gen : List Bool → List Bool) (hNode hProof : List Bool → List Bool → List Bool)
    (κ ν : ℕ → ℕ) (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission) (n : ℕ)
    (hNodeLen : ∀ k m, (hNode k m).length = ν n) :
    Game.succProbability (vidpfTreeConsistencyGame gen hNode hProof κ ν A n) ≤
      Game.succProbability (ProbComp.eval (collisionGame hProof (fun _ _ => true)
        (vidpfProofHashCollisionRed gen hNode κ A) n)) +
      Game.succProbability (ProbComp.eval (collisionGame hNode (fun _ _ => true)
        (vidpfNodeHashCollisionRed gen κ A) n)) := by
  let μ : PMF (List Bool × List Bool × VIDPFWordSubmission) :=
    ProbComp.eval do
      let kProof ← BitString.sampleList n
      let kNode ← BitString.sampleList n
      let sub ← A n kProof kNode
      pure (kProof, kNode, sub)
  let eInc (t : List Bool × List Bool × VIDPFWordSubmission) : Bool :=
    vidpfWordTreeInconsistent gen hNode hProof (ν n) t.2.1 t.1 (κ n) t.2.2
  let eProof (t : List Bool × List Bool × VIDPFWordSubmission) : Bool :=
    isCollision hProof (fun _ _ => true) n t.1
      (encList encBits (vidpfWordNodeProofList gen hNode t.2.1 (κ n) false
        t.2.2.seed₀ t.2.2.levels t.2.2.queries))
      (encList encBits (vidpfWordNodeProofList gen hNode t.2.1 (κ n) true
        t.2.2.seed₁ t.2.2.levels t.2.2.queries))
  let eNode (t : List Bool × List Bool × VIDPFWordSubmission) : Bool :=
    isCollision hNode (fun _ _ => true) n t.2.1
      (findNodeHashCollisionPair gen (κ n) t.2.2).1
      (findNodeHashCollisionPair gen (κ n) t.2.2).2
  have hG0 : vidpfTreeConsistencyGame gen hNode hProof κ ν A n =
      μ.bind (fun t => PMF.pure (eInc t)) := by
    simp only [vidpfTreeConsistencyGame, μ, eInc, pmf_norm, PMF.bind_bind, PMF.pure_bind]
  have hG1 : ProbComp.eval (collisionGame hProof (fun _ _ => true)
      (vidpfProofHashCollisionRed gen hNode κ A) n) = μ.bind (fun t => PMF.pure (eProof t)) := by
    simp only [collisionGame, vidpfProofHashCollisionRed, μ, eProof, pmf_norm, PMF.bind_bind,
      PMF.pure_bind]
  have hG2 : ProbComp.eval (collisionGame hNode (fun _ _ => true)
      (vidpfNodeHashCollisionRed gen κ A) n) = μ.bind (fun t => PMF.pure (eNode t)) := by
    simp only [collisionGame, vidpfNodeHashCollisionRed, μ, eNode, pmf_norm, PMF.bind_bind,
      PMF.pure_bind]
    rw [PMF.bind_comm]
  have henn : (μ.bind (fun t => PMF.pure (eInc t))) true ≤
      (μ.bind (fun t => PMF.pure (eProof t))) true +
      (μ.bind (fun t => PMF.pure (eNode t))) true := by
    simp only [PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun t => ?_
    rw [← mul_add]
    gcongr
    cases h : eInc t
    · simp
    · rcases vidpfWordTreeInconsistent_implies_collision (n := n) gen hNode hProof hNodeLen
        t.2.1 t.1 t.2.2 h with hp | hn
      · simp [eProof, hp]
      · simp [eNode, hn]
  rw [hG0, hG1, hG2]
  rw [← NNReal.coe_le_coe, NNReal.coe_add, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability]
  have hfin1 : (μ.bind (fun t => PMF.pure (eProof t))) true ≠ ⊤ := PMF.apply_ne_top _ _
  have hfin2 : (μ.bind (fun t => PMF.pure (eNode t))) true ≠ ⊤ := PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_add hfin1 hfin2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) henn

/-- **Asymptotic VIDPF Tree-Consistency Theorem (from standard `CollisionResistant`):**
if `hProof` and `hNode` are collision-resistant hash families (`CollisionResistant`), `gen`,
`hNode`, and `κ` are computable in polynomial time, and `hNode` has fixed digest length `ν n`, then
every uniform strict-PPT adversary `A` has negligible probability of producing a tree-inconsistent
Mastic VIDPF submission that passes `H_proof` verification. -/
theorem vidpf_treeConsistency_negligible_of_crhf
    {gen : List Bool → List Bool} {hNode hProof : List Bool → List Bool → List Bool}
    {κ ν : ℕ → ℕ} (hCRProof : CollisionResistant hProof) (hCRNode : CollisionResistant hNode)
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits)
    (hκ : ComputableInPolyTime κ encUnary encUnary)
    (hNodeLen : ∀ n k m, (hNode k m).length = ν n)
    (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission)
    (hA : IsPPTOn encVIDPFAdvInput encVIDPFWordSubmission
      (fun p => A p.1 p.2.1 p.2.2)) :
    Negligible (fun n =>
      Game.succProbability (vidpfTreeConsistencyGame gen hNode hProof κ ν A n)) := by
  have hneg1 := hCRProof.negligible (vidpfProofHashCollisionRed gen hNode κ A)
    (isPPT_vidpfProofHashCollisionRed hgen hHNode hκ hA)
  have hneg2 := hCRNode.negligible (vidpfNodeHashCollisionRed gen κ A)
    (isPPT_vidpfNodeHashCollisionRed hgen hκ hA)
  exact negligible_of_le (hneg1.add hneg2) fun n =>
    vidpf_treeConsistency_succProbability_le gen hNode hProof κ ν A n (hNodeLen n)

/-! ### 4. Mastic (`VIDPF + FLP`) Single-Report Malformed-Input Robustness -/

section MasticRobustness

variable {F Tag : Type} [Field F] [Fintype F] [DecidableEq F] [DecidableEq Tag]
variable {κ n inputLen numMul ν : ℕ}

/-- Mastic report validity predicate: the reconstructed weight vector
`(inShares 0).weightShare + (inShares 1).weightShare` satisfies the FLP validity circuit. -/
@[expose] def masticValidReport (flp : FLP F inputLen numMul)
    (_aggParam : List (VIDPFQuery n)) (_pubShare : MasticPublicShare F κ n inputLen ν)
    (inShares : Fin 2 → MasticInputShare F κ inputLen numMul) : Prop :=
  flp.circuit.Valid ((inShares 0).weightShare + (inShares 1).weightShare)

/-- **Mastic (`VIDPF + FLP`) Malformed-Input Robustness (`VDAF.IsRobust`):**
against any malicious client submitting arbitrary malformed `(pubShare, inShares)`:
1. Honest aggregators never disagree (`disagreementGame` has success probability `0`).
2. Whenever the reconstructed weight violates `flp.circuit.Valid`, the probability over uniform
   `r ←$ flp.Challenge` that either honest aggregator accepts is at most `flp.soundnessError`
   (`(2 * numMul) / (|F| - numMul)`). -/
theorem mastic_robustness_le
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (proofHash : List (BitString ν) → Tag)
    (flp : FLP F inputLen numMul) :
    (masticVDAF (n := n) prg convert nodeHash proofHash flp).IsRobust
      (masticValidReport flp) flp.soundnessError where
  disagreement_le := by
    intro queries _ pub inShares
    have hconst : ∀ r : flp.Challenge,
        (!((masticVDAF prg convert nodeHash proofHash flp).runPrep r queries () pub
          inShares).consistent) = false := by
      intro r
      have h0b : (decide ((0 : Fin 2) = 1)) = false := by decide
      simp only [VDAF.runPrep, VDAF.runPrepSteps, masticVDAF, VDAF.sequenceFin_some, decide_true,
        h0b]
      by_cases hok : (decide (vidpfTreeTag prg nodeHash proofHash false
            ⟨(inShares 0).vidpfSeed, pub.vidpfPub⟩ queries =
          vidpfTreeTag prg nodeHash proofHash true
            ⟨(inShares 1).vidpfSeed, pub.vidpfPub⟩ queries) &&
          flp.decide r.val (flp.query r.val (inShares 0).weightShare (inShares 0).flpProofShare +
            flp.query r.val (inShares 1).weightShare (inShares 1).flpProofShare)) = true
      · simp only [VDAF.PrepTranscript.consistent, VDAF.PrepTranscript.allAccepted, hok, ↓reduceIte,
          VDAF.PrepStep.toFinish?, Option.isSome_some, implies_true, decide_true, Bool.true_or,
          Bool.not_true]
      · simp only [VDAF.PrepTranscript.consistent, VDAF.PrepTranscript.anyAccepted, hok,
          Bool.false_eq_true, ↓reduceIte, VDAF.PrepStep.toFinish?, Option.isSome_none,
          exists_false, decide_false, Bool.not_false, Bool.or_true, Bool.not_true]
    have hgame : (masticVDAF prg convert nodeHash proofHash flp).disagreementGame queries () pub
        inShares = PMF.pure false := by
      simp only [VDAF.disagreementGame, pmf_norm, hconst, PMF.bind_const]
    simp only [hgame, Game.succProbability_pure_false, zero_le]
  invalidAccept_le := by
    intro queries _ pub inShares hinvalid
    have h0b : (decide ((0 : Fin 2) = 1)) = false := by decide
    have hsum : ∀ r : flp.Challenge,
        flp.query r.val (inShares 0).weightShare (inShares 0).flpProofShare +
        flp.query r.val (inShares 1).weightShare (inShares 1).flpProofShare =
        flp.query r.val ((inShares 0).weightShare + (inShares 1).weightShare)
          ((inShares 0).flpProofShare + (inShares 1).flpProofShare) :=
      fun r => (flp.query_add r.val _ _ _ _).symm
    by_cases htag : decide (vidpfTreeTag prg nodeHash proofHash false
        ⟨(inShares 0).vidpfSeed, pub.vidpfPub⟩ queries =
      vidpfTreeTag prg nodeHash proofHash true
        ⟨(inShares 1).vidpfSeed, pub.vidpfPub⟩ queries) = true
    · have hgame : (masticVDAF prg convert nodeHash proofHash flp).invalidAcceptGame queries () pub
          inShares = flp.verifyGame ((inShares 0).weightShare + (inShares 1).weightShare)
            ((inShares 0).flpProofShare + (inShares 1).flpProofShare) := by
        have hpoint : ∀ r : flp.Challenge,
            ((masticVDAF prg convert nodeHash proofHash flp).runPrep r queries () pub
              inShares).anyAccepted =
              flp.decide r.val (flp.query r.val
                ((inShares 0).weightShare + (inShares 1).weightShare)
                ((inShares 0).flpProofShare + (inShares 1).flpProofShare)) := by
          intro r
          simp only [VDAF.runPrep, VDAF.runPrepSteps, masticVDAF, VDAF.sequenceFin_some,
            decide_true, h0b, htag, Bool.true_and, hsum]
          by_cases hdec : flp.decide r.val (flp.query r.val
              ((inShares 0).weightShare + (inShares 1).weightShare)
              ((inShares 0).flpProofShare + (inShares 1).flpProofShare)) = true
          · simp only [VDAF.PrepTranscript.anyAccepted, hdec, ↓reduceIte, VDAF.PrepStep.toFinish?,
              Option.isSome_some, decide_eq_true_eq]
            exact ⟨0, trivial⟩
          · simp only [VDAF.PrepTranscript.anyAccepted, hdec, Bool.false_eq_true, ↓reduceIte,
              VDAF.PrepStep.toFinish?, Option.isSome_none, exists_false, decide_false]
        simp only [VDAF.invalidAcceptGame, FLP.verifyGame, pmf_norm, hpoint]
        rfl
      rw [hgame]
      exact flp.succProbability_verifyGame_le hinvalid _
    · have hfalse : ∀ r : flp.Challenge,
          ((masticVDAF prg convert nodeHash proofHash flp).runPrep r queries () pub
            inShares).anyAccepted = false := by
        intro r
        have htagF : decide (vidpfTreeTag prg nodeHash proofHash false
            ⟨(inShares 0).vidpfSeed, pub.vidpfPub⟩ queries =
          vidpfTreeTag prg nodeHash proofHash true
            ⟨(inShares 1).vidpfSeed, pub.vidpfPub⟩ queries) = false :=
          Bool.eq_false_iff.mpr htag
        simp only [VDAF.runPrep, VDAF.runPrepSteps, masticVDAF, VDAF.sequenceFin_some,
          decide_true, h0b, htagF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          VDAF.PrepStep.toFinish?, VDAF.PrepTranscript.anyAccepted, Option.isSome_none,
          exists_false, decide_false]
      simp only [VDAF.invalidAcceptGame, pmf_norm, hfalse, PMF.bind_const,
        Game.succProbability_pure_false, zero_le]

end MasticRobustness

end Cslib.Crypto.Protocols.DAP
