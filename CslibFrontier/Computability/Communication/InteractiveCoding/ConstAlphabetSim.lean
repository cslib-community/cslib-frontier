/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.InteractiveCoding.EdgeEncoding
public import CslibFrontier.Computability.Communication.InteractiveCoding.Model
public import CslibFrontier.Computability.Communication.InteractiveCoding.TreeCodePJ
public import CslibFrontier.Foundations.Data.Code.NearestDecoding
public import CslibFrontier.Foundations.Data.Code.TreeCode.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Code.TreeCode.Decoding
import CslibFrontier.Foundations.Data.Code.TreeCode.Existence
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Tactic.Positivity

/-!
# Braverman-Rao Section 5 constant-alphabet `(1/4 - ε)`-resilient simulation

This module formalizes the constant-alphabet interactive coding simulation of Braverman and Rao
[BravermanRao2014, Section 5, Theorem 1] over the 5-symbol delimited alphabet `DelimSym`
(`Γ = {<, 0, 1, >, ∅}`, p. 6), fixing the Section 5.1 (p. 7) carry-over typo `(R, 00)` to the
intended Section 5 pad symbol `DelimSym.pad`.

The simulation engine (`constAlphabetBlockPJ`, `constAlphabetBlockProtocol`) is parameterized by
any block-encoded 5-ary tree code `TC : TreeCode DelimSym (κ → γ)` (`[Fintype κ] [DecidableEq γ]`)
with block relative distance `δ > 0`. For Theorem 1 (`exists_constAlphabet_interactiveCoding`),
`constAlphabetBlockProtocol` is instantiated at `κ = Unit` (unboxing `Unit → Fin q` to `Fin q`),
proving `(1/4 - ε)` resilience and output correctness (`p.run x y` at both parties) for the exact
same constructed `NoisyProtocol` object, while downstream binary block simulations reuse the same
parametric engine verbatim at `κ = Fin b`, `γ = Bool`.

Four Section 5 formalization details and source-scope distinctions relative to the preprint are
recorded here:

* **Grandparent-offset repair in Lemmas 7 and 8 (p. 8):** the preprint writes `t(k - 1)` throughout
  Lemmas 7 and 8, whereas Alice and Bob alternate depths along the protocol path so edge `k`'s
  relative pointer references the same party's grandparent edge `k - 2` and must reach back to the
  grandparent's completion time `t(k - 2)` (including the early-grandparent-transmission case where
  edge `k` or its grandparent finishes early relative to `progressTime`). `delim_lemma7_stall` and
  `delim_lemma8_stride2` repair this via exact per-edge completion indices (`delimFinish`) and a
  unified stride-2 parity-capped telescoping induction (`parityCap`), bounding the even- and
  odd-parity offset sums separately by `r` (total offset sum `≤ 2 * r`).
* **Explicit quantitative constants (bound in structural depth):** where
  [BravermanRao2014, Theorem 1] states asymptotic `O_ε(1)` alphabet size and `O_ε(|π|)` simulation
  length, `exists_constAlphabet_interactiveCoding` proves explicit universal constants
  `q ≤ 2 * 36 ^ (1 / (2 * ε)) + 2` and `C ≤ (6 + 8 * Real.log (8 / ε)) / ε + 4` (independent of
  structural depth `p.depth` and input/output types `X, Y, Z`) with `2 * C * p.depth + C` rounds
  (a round-count bound in structural depth `p.depth`) and
  `Nat.floor ((1 / 4 - ε) * (2 * C * p.depth + C))` adversarial corruptions.
* **Transcript vs. leaf label:** [BravermanRao2014, Section 1.1 and Theorem 1] recover the
  transcript `π(x, y)`. Lean recovers `p.run x y`, the reached leaf's label in `Protocol X Y Z`;
  transcript recovery follows immediately by specializing the leaf-label type `Z` to root-to-leaf
  paths (labeling each leaf with its transcript).
* **Maximum actual communication `|π|` vs. structural depth `p.depth`:**
  [BravermanRao2014, Section 1.1 and Theorem 1] measure `|π|` as the maximum communication over
  actual inputs `(x, y)`. Lean measures rounds against structural tree depth `p.depth`, which may
  count unreachable branches, so the overhead `2 * C * p.depth + C` is explicitly a bound in
  structural depth.

## Main definitions

* `Cslib.Communication.InteractiveCoding.blockCorruptions`: block-coordinate corruption count for
  `Execution (κ → γ) Z (2 * R)`.
* `Cslib.Communication.InteractiveCoding.constAlphabetBlockPJ`, `constAlphabetBlockProtocol`:
  parametric block-tree-code pointer-jumping and protocol simulations.
* `Cslib.Communication.InteractiveCoding.constAlphabetOverhead`: explicit `O((1/η) log(1/η))`
  overhead constant independent of protocol depth and input types.

## Main results

* `Cslib.Communication.InteractiveCoding.constAlphabetBlockPJ_correct`: parametric pointer-jumping
  resilience under `blockCorruptions < (δ / 2) * (1 - η) * (Fintype.card κ * R)`.
* `Cslib.Communication.InteractiveCoding.constAlphabetBlockProtocol_correct`: parametric simulation
  correctness for arbitrary `Cslib.Communication.Protocol`.
* `Cslib.Communication.InteractiveCoding.exists_constAlphabet_interactiveCoding`: Braverman-Rao
  Theorem 1 constant-alphabet `(1/4 - ε)`-resilient simulation [BravermanRao2014, Theorem 1].

## References

* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Section 5, Lemmas 7-8 and Theorem 1 (pp. 6-9).
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Section 2.1
  (v1.3, pp. 12-16).
* [L. J. Schulman, *Deterministic Coding for Interactive Communication*][Schulman1993] and
  [L. J. Schulman, *Coding for Interactive Communication*][Schulman1996].
* In-repo tree-code definitions, decoding, and existence from
  `CslibFrontier.Foundations.Data.Code.TreeCode.Basic`,
  `CslibFrontier.Foundations.Data.Code.NearestDecoding`,
  `CslibFrontier.Foundations.Data.Code.TreeCode.Decoding`, and
  `CslibFrontier.Foundations.Data.Code.TreeCode.Existence` (Samuel Schlesinger), noisy protocol
  model from `CslibFrontier.Computability.Communication.InteractiveCoding.Model` (Samuel
  Schlesinger), delimited encoding from
  `CslibFrontier.Computability.Communication.InteractiveCoding.EdgeEncoding` (Samuel Schlesinger),
  and shared tree-code pointer-jumping combinators from
  `CslibFrontier.Computability.Communication.InteractiveCoding.TreeCodePJ` (Samuel Schlesinger).
-/

public section

namespace Cslib.Communication.InteractiveCoding

open Finset Cslib.Code Cslib.Code.TreeCode

/-! ### Block-coordinate corruption counting -/

section BlockCorruptions

variable {κ γ Z : Type*} [Fintype κ] [DecidableEq γ]

/-- Total corrupted inner coordinates `(t, c)` across a `2 * R`-round execution over block alphabet
`κ → γ` (equals `exec.corruptions` when `κ = Unit`, and total bit flips when `κ = Fin b`). -/
def blockCorruptions {R : ℕ} (exec : Execution (κ → γ) Z (2 * R)) : ℕ :=
  ∑ t : Fin (2 * R), hammingDist (exec.sent t) (exec.received t)

/-- Explicit sum-of-block-Hamming-distances formula for `blockCorruptions`. -/
@[scoped grind =]
theorem blockCorruptions_eq {R : ℕ} (exec : Execution (κ → γ) Z (2 * R)) :
    blockCorruptions exec = ∑ t : Fin (2 * R), hammingDist (exec.sent t) (exec.received t) := by
  rfl

private def blockIntervalCorruptions {R : ℕ} (exec : Execution (κ → γ) Z (2 * R)) (i j : ℕ) : ℕ :=
  intervalCost (fun t => hammingDist (exec.sent t) (exec.received t)) i j

private theorem blockIntervalCorruptions_zero_full {R : ℕ} (exec : Execution (κ → γ) Z (2 * R)) :
    blockIntervalCorruptions exec 0 R = blockCorruptions exec :=
  intervalCost_zero_full _

private theorem hammingDist_uncurry_eq {n : ℕ} (x y : Fin n → κ → γ) :
    hammingDist (Function.uncurry x) (Function.uncurry y) =
      ∑ i : Fin n, hammingDist (x i) (y i) := by
  simp only [hammingDist, Finset.card_filter]
  exact Fintype.sum_prod_type _

private theorem suffixBlockHammingDist_eq_sum_filter {n : ℕ} (x y : Fin n → κ → γ) (j : ℕ) :
    suffixBlockHammingDist x y j =
      ∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val), hammingDist (x i) (y i) := by
  have h1 := suffixBlockHammingDist_prefix_add x y j
  rw [hammingDist_uncurry_eq] at h1
  have h2 : (∑ i ∈ univ.filter (fun i : Fin n => i.val < j), hammingDist (x i) (y i)) +
      (∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val), hammingDist (x i) (y i)) =
      ∑ i : Fin n, hammingDist (x i) (y i) := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact lt_or_ge i.val j
    · rw [disjoint_left]
      intro i h₁ h₂
      have := (mem_filter.mp h₁).2
      have := (mem_filter.mp h₂).2
      omega
  omega

private theorem suffixBlockHammingDist_even_le {R r : ℕ} (hr : r ≤ R)
    (exec : Execution (κ → γ) Z (2 * R)) (j : ℕ) :
    suffixBlockHammingDist (fun s : Fin r => exec.sent ⟨2 * s.val, by omega⟩)
      (fun s : Fin r => exec.received ⟨2 * s.val, by omega⟩) j ≤
      blockIntervalCorruptions exec j r := by
  rw [suffixBlockHammingDist_eq_sum_filter]
  exact sum_suffix_parity_le_intervalCost hr
    (fun t => hammingDist (exec.sent t) (exec.received t)) 0 (by decide) j

private theorem suffixBlockHammingDist_odd_le {R r : ℕ} (hr : r ≤ R)
    (exec : Execution (κ → γ) Z (2 * R)) (j : ℕ) :
    suffixBlockHammingDist (fun s : Fin r => exec.sent ⟨2 * s.val + 1, by omega⟩)
      (fun s : Fin r => exec.received ⟨2 * s.val + 1, by omega⟩) j ≤
      blockIntervalCorruptions exec j r := by
  rw [suffixBlockHammingDist_eq_sum_filter]
  exact sum_suffix_parity_le_intervalCost hr
    (fun t => hammingDist (exec.sent t) (exec.received t)) 1 (by decide) j

end BlockCorruptions

/-! ### Section 5 delimited protocol and single-step invariants -/

section DelimProtocol

private def delimTargetPayload {T : ℕ} (ownSyms : List DelimSym) (e : TreeEdge T) (start : ℕ) :
    Option (List Bool) :=
  if h2 : 2 ≤ e.src.depth then
    let idx := (decodeDelimRecords (T := T) ownSyms).idxOf (some (grandparentEdge e h2))
    if idx < start then some (encodePayload (some (start - 1 - idx)) (edgeStepBits e))
    else none
  else some (encodePayload none (edgeStepBits e))

private def delimNextSym {T : ℕ} (isAlice : Bool) (E_own : Finset (TreeEdge T))
    (ownSyms otherSyms : List DelimSym) : DelimSym :=
  let ownE := decodeDelimEdges (T := T) ownSyms
  let othE := (decodeDelimEdges (T := T) otherSyms).filter (partyPred (!isAlice))
  match findOutgoing E_own (maxVertex (ownE ∪ othE)) with
  | none => .pad
  | some e =>
    match (decodeDelimState (T := T) ownSyms).openBuf with
    | some (start, acc) =>
      match delimTargetPayload ownSyms e start with
      | some target =>
        if target.take acc.length = acc ∧ acc.length ≤ target.length then
          if h : acc.length < target.length then DelimSym.ofBool target[acc.length]
          else .rangle
        else .langle
      | none => .langle
    | none => .langle

private theorem delimNextSym_append_rangle_eq_insert {T : ℕ} {isAlice : Bool}
    {E_own : Finset (TreeEdge T)} {ownSyms otherSyms : List DelimSym} {e : TreeEdge T}
    {start : ℕ} {acc target : List Bool} (hE_par : ∀ e' ∈ E_own, partyPred isAlice e')
    (hsub : decodeDelimEdges (T := T) ownSyms ⊆ E_own)
    (hfind : findOutgoing E_own (maxVertex (decodeDelimEdges (T := T) ownSyms ∪
      (decodeDelimEdges (T := T) otherSyms).filter (partyPred (!isAlice)))) = some e)
    (hopen : (decodeDelimState (T := T) ownSyms).openBuf = some (start, acc))
    (htp : delimTargetPayload ownSyms e start = some target) (hacc : acc = target) :
    decodeDelimEdges (T := T) (ownSyms ++ [.rangle]) =
      insert e (decodeDelimEdges (T := T) ownSyms) := by
  set ownE := decodeDelimEdges (T := T) ownSyms
  set othE := (decodeDelimEdges (T := T) otherSyms).filter (partyPred (!isAlice))
  have hcons : IsConsistent (ownE ∪ othE) :=
    isConsistent_party_union (isConsistent_decodeDelimEdges ownSyms)
      ((isConsistent_decodeDelimEdges otherSyms).subset (filter_subset _ _))
      (fun x hx => hE_par x (hsub hx)) (fun _ hx => (mem_filter.mp hx).2)
  obtain ⟨heE, hesrc⟩ := mem_and_src_of_findOutgoing hfind
  have hfresh : ∀ e' ∈ ownE, e'.src ≠ e.src := fun e' he' =>
    hesrc.symm ▸ maxVertex_no_outgoing hcons (mem_union_left othE he')
  by_cases h2 : 2 ≤ e.src.depth
  · set g := grandparentEdge e h2
    have hg_own : g ∈ ownE := grandparentEdge_mem_own_of_reachable
      (hesrc ▸ reachable_maxVertex _) h2 (hE_par e heE) (fun _ h => (mem_filter.mp h).2)
    set idx := (decodeDelimRecords (T := T) ownSyms).idxOf (some g)
    unfold delimTargetPayload at htp
    rw [dite_eq_left h2] at htp
    dsimp only at htp
    split_ifs at htp with hidx_lt
    · have hlt_s : idx < start := hidx_lt
      have htar := (Option.some.inj htp).symm
      have hidx_recs : idx < (decodeDelimRecords (T := T) ownSyms).length :=
        List.idxOf_lt_length_of_mem (mem_decodeDelimEdges_iff.mp hg_own)
      have hfin := (decodeDelimEdges_append_finish_packet (T := T) (s := ownSyms)
        (start := start) (acc := acc) (rest := []) (relPtr := some (start - 1 - idx))
        (bits := edgeStepBits e) (base := g.dst) (e := e) hopen
        (by rw [List.append_nil, hacc, htar]) (fun h => by cases h)
        (fun l hl => by
          cases Option.some.inj hl
          refine ⟨by omega, g, ?_, rfl⟩
          rw [show start - 1 - (start - 1 - idx) = idx by omega,
            List.getElem?_eq_getElem hidx_recs, List.getElem_idxOf])
        (candidateEdge_grandparent_edgeStepBits e h2) hfresh).2
      simpa using hfin
  · unfold delimTargetPayload at htp
    rw [dite_eq_right h2] at htp
    have hfin := (decodeDelimEdges_append_finish_packet (T := T) (s := ownSyms)
      (start := start) (acc := acc) (rest := []) (relPtr := none)
      (bits := edgeStepBits e) (base := TreeNode.root T) (e := e) hopen
      (by rw [List.append_nil, hacc, (Option.some.inj htp).symm]) (fun _ => rfl)
      (fun _ h => by cases h) (candidateEdge_root_edgeStepBits e (by omega)) hfresh).2
    simpa using hfin

private theorem delimNextSym_step_spec {T : ℕ} {isAlice : Bool} {E_own : Finset (TreeEdge T)}
    {ownSyms otherSyms : List DelimSym} (hE_par : ∀ e ∈ E_own, partyPred isAlice e)
    (hsub : decodeDelimEdges (T := T) ownSyms ⊆ E_own) :
    let sym := delimNextSym isAlice E_own ownSyms otherSyms
    let ownE := decodeDelimEdges (T := T) ownSyms
    let othE := (decodeDelimEdges (T := T) otherSyms).filter (partyPred (!isAlice))
    decodeDelimEdges (T := T) (ownSyms ++ [sym]) ⊆ E_own ∧
      ∀ e, e ∈ decodeDelimEdges (T := T) (ownSyms ++ [sym]) → e ∉ ownE →
        findOutgoing E_own (maxVertex (ownE ∪ othE)) = some e ∧
          ∀ (h2 : 2 ≤ e.src.depth), grandparentEdge e h2 ∈ ownE := by
  intro sym ownE othE
  by_cases hr : sym = .rangle
  · have hr' := hr
    dsimp only [sym, delimNextSym] at hr'
    cases hfind : findOutgoing E_own (maxVertex (ownE ∪ othE)) with
    | none =>
      rw [hfind] at hr'
      cases hr'
    | some e =>
      rw [hfind] at hr'
      dsimp only at hr'
      cases hopen : (decodeDelimState (T := T) ownSyms).openBuf with
      | none =>
        rw [hopen] at hr'
        cases hr'
      | some p =>
        rcases p with ⟨start, acc⟩
        rw [hopen] at hr'
        dsimp only at hr'
        cases htp : delimTargetPayload ownSyms e start with
        | none =>
          rw [htp] at hr'
          cases hr'
        | some target =>
          rw [htp] at hr'
          dsimp only at hr'
          split_ifs at hr' with hpre hlt
          · cases hb : target[acc.length] <;> simp [hb] at hr'
          · have hacc : acc = target := by
              rw [← hpre.1, show acc.length = target.length by omega, List.take_length]
            have hins := delimNextSym_append_rangle_eq_insert hE_par hsub hfind hopen htp hacc
            obtain ⟨heE, hesrc⟩ := mem_and_src_of_findOutgoing hfind
            rw [hr, hins]
            refine ⟨insert_subset heE hsub, fun e' he' hnot => ?_⟩
            obtain rfl : e' = e := (mem_insert.mp he').resolve_right hnot
            exact ⟨rfl, fun h2 => grandparentEdge_mem_own_of_reachable
              (hesrc ▸ reachable_maxVertex _) h2 (hE_par e' heE) (fun _ h => (mem_filter.mp h).2)⟩
  · rw [decodeDelimEdges_append_ne_rangle ownSyms hr]
    exact ⟨hsub, fun _ h1 h2 => (h2 h1).elim⟩

private def delimPartyHistory {κ γ : Type*} {T : ℕ}
    (D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)) (isAlice : Bool)
    (E_own : Finset (TreeEdge T)) : ∀ k, (Fin k → κ → γ) → (Fin k → DelimSym) :=
  iterHistory (delimNextSym isAlice E_own) (fun n r => List.ofFn (D n (Function.uncurry r)))

/-- Parametric Section 5 pointer-jumping protocol over any block tree code
`TC : TreeCode DelimSym (κ → γ)` [BravermanRao2014, Sections 5 & 7]. -/
def constAlphabetBlockPJ {κ γ : Type*} (T R : ℕ) (TC : TreeCode DelimSym (κ → γ))
    (D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)) :
    AlternatingNoisyProtocol (Finset (TreeEdge T)) (Finset (TreeEdge T)) (κ → γ) (TreeNode T) R :=
  treeCodePJ T R TC decodeDelimEdges delimNextSym (fun n r => D n (Function.uncurry r))

/-- Parametric Section 5 simulation of an arbitrary `Protocol X Y Z` over any block tree code
`TC : TreeCode DelimSym (κ → γ)` over an arbitrary finite block index `κ`; Theorem 1
(`exists_constAlphabet_interactiveCoding`) instantiates this protocol at `κ = Unit` (and binary
block simulations instantiate it at `κ = Fin b`). -/
def constAlphabetBlockProtocol {X Y Z κ γ : Type*} (p : Protocol X Y Z) (R : ℕ)
    (TC : TreeCode DelimSym (κ → γ)) (D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)) :
    AlternatingNoisyProtocol X Y (κ → γ) Z R :=
  liftPJProtocol p (constAlphabetBlockPJ (2 * p.depth) R TC D)

end DelimProtocol

/-! ### Consecutive-send completion lemma and corrected Lemmas 7 & 8

In [BravermanRao2014, Section 5, Lemmas 7-8 (p. 8)], the preprint writes `t(k - 1)` throughout the
relative-pointer encoding length and induction step. Because Alice and Bob alternate depths along
the target path `vStar`, the relative pointer for edge `k` points back to the same party's
grandparent edge `k - 2` (not the opponent's edge `k - 1`), so the pointer gap must reach back to
the grandparent's completion time `t(k - 2)` (`delimFinish ... (k - 2)`). Moreover, a party may
finish transmitting the grandparent (or edge `k` itself) early before `progressTime` advances.
Below, `delim_lemma7_stall` uses the exact grandparent completion index
`u_gp = delimFinish ... (k' - 2)` and `delim_lemma8_stride2` tracks even- and odd-parity offset
sums separately via `parityCap` so both the `t(k - 2)` offset and early-transmission cases
telescope cleanly. -/

section DelimAnalysis

private def delimEncLen (l : ℕ) : ℕ :=
  2 * Nat.log 2 (l + 2) + 6

private theorem six_le_delimEncLen (l : ℕ) : 6 ≤ delimEncLen l := by
  unfold delimEncLen
  omega

private theorem edgeStepBits_ne_empty {T : ℕ} (e : TreeEdge T) : edgeStepBits e ≠ .empty := by
  rcases Nat.eq_zero_or_pos e.src.depth with h0 | hpos
  · simp [edgeStepBits_of_depth_zero e h0]
  · simp [edgeStepBits_of_depth_pos e hpos]

private theorem idxOf_decodeDelimRecords_take {T : ℕ} (s : List DelimSym) {r : ℕ}
    {e : TreeEdge T} (he : e ∈ decodeDelimEdges (T := T) (s.take r)) :
    (decodeDelimRecords (T := T) (s.take r)).idxOf (some e) =
      (decodeDelimRecords (T := T) s).idxOf (some e) := by
  rw [decodeDelimRecords_take]
  have hmem : some e ∈ (decodeDelimRecords (T := T) s).take r := by
    rwa [← decodeDelimRecords_take, ← mem_decodeDelimEdges_iff]
  have h := List.idxOf_append_of_mem (l₂ := (decodeDelimRecords (T := T) s).drop r) hmem
  rw [List.take_append_drop] at h
  exact h.symm

private theorem mem_decodeDelimEdges_take_iff_idxOf_lt {T : ℕ} (s : List DelimSym) {r : ℕ}
    (hr : r ≤ s.length) (e : TreeEdge T) :
    e ∈ decodeDelimEdges (T := T) (s.take r) ↔
      (decodeDelimRecords (T := T) s).idxOf (some e) < r := by
  constructor
  · intro he
    rw [← idxOf_decodeDelimRecords_take s he]
    have hlt := List.idxOf_lt_length_of_mem (mem_decodeDelimEdges_iff.mp he)
    simp only [decodeDelimRecords_length, List.length_take] at hlt
    omega
  · intro hlt
    have hlt_len : (decodeDelimRecords (T := T) s).idxOf (some e) <
        (decodeDelimRecords (T := T) s).length := by
      rw [decodeDelimRecords_length]
      omega
    rw [mem_decodeDelimEdges_iff, decodeDelimRecords_take]
    have hget : ((decodeDelimRecords (T := T) s).take r)[
        (decodeDelimRecords (T := T) s).idxOf (some e)]'(by
          rw [List.length_take, decodeDelimRecords_length]
          omega) = some e := by
      rw [List.getElem_take, List.getElem_idxOf hlt_len]
    exact hget ▸ List.getElem_mem _

private theorem grandparentEdge_pathEdge {T : ℕ} {v : TreeNode T} (hv : v.IsLeaf) {j : ℕ}
    (hj : j < T) (h : 2 ≤ (pathEdge v hv j hj).src.depth) :
    grandparentEdge (pathEdge v hv j hj) h =
      pathEdge v hv (j - 2) (Nat.lt_of_le_of_lt (Nat.sub_le j 2) hj) := by
  have hj2 : 2 ≤ j := depth_src_pathEdge v hv j hj ▸ h
  have hdst : (grandparentEdge (pathEdge v hv j hj) h).dst.path =
      (pathEdge v hv (j - 2) (Nat.lt_of_le_of_lt (Nat.sub_le j 2) hj)).dst.path := by
    rw [dst_grandparentEdge, dst_pathEdge, depth_src_pathEdge, src_pathEdge]
    simp [List.take_take, show j - 2 + 1 = j - 1 by omega]
  rw [TreeEdge.path_dst, TreeEdge.path_dst] at hdst
  exact TreeEdge.ext (TreeNode.ext (List.append_inj_left' hdst rfl))
    (List.singleton_injective (List.append_inj_right' hdst rfl))

private theorem delim_decodeEdges_subset_own {κ γ : Type*} {T R : ℕ}
    (D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)) (isAlice : Bool)
    {E_own : Finset (TreeEdge T)} (hE_par : ∀ e ∈ E_own, partyPred isAlice e)
    (recv : Fin R → κ → γ) (r : ℕ) :
    decodeDelimEdges (T := T) ((List.ofFn (delimPartyHistory D isAlice E_own R recv)).take r) ⊆
      E_own :=
  iterHistory_decode_subset decodeDelimEdges decodeDelimEdges_nil _ _
    (fun _ _ _ hs => (delimNextSym_step_spec hE_par hs).1) recv r

private theorem delim_continue_finishes {T : ℕ} {isAlice : Bool} {E_own : Finset (TreeEdge T)}
    (hE_par : ∀ e ∈ E_own, partyPred isAlice e) {ownSyms : List DelimSym} {e : TreeEdge T}
    {r₀ rEnd : ℕ}
    (hgp : ∀ h2 : 2 ≤ e.src.depth,
      grandparentEdge e h2 ∈ decodeDelimEdges (T := T) (ownSyms.take r₀))
    (hstep : ∀ j, r₀ ≤ j → j < rEnd → e ∉ decodeDelimEdges (T := T) (ownSyms.take j) →
      ∃ oth : List DelimSym,
        ownSyms.take (j + 1) = ownSyms.take j ++ [delimNextSym isAlice E_own (ownSyms.take j) oth] ∧
        decodeDelimEdges (T := T) (ownSyms.take j) ⊆ E_own ∧
        findOutgoing E_own (maxVertex (decodeDelimEdges (T := T) (ownSyms.take j) ∪
          (decodeDelimEdges (T := T) oth).filter (partyPred (!isAlice)))) = some e)
    (rem : ℕ) :
    ∀ {j start : ℕ} {acc target : List Bool},
      r₀ ≤ j → j + rem + 1 ≤ rEnd →
      (decodeDelimState (T := T) (ownSyms.take j)).openBuf = some (start, acc) →
      delimTargetPayload (ownSyms.take j) e start = some target →
      target.take acc.length = acc → acc.length ≤ target.length →
      target.length - acc.length = rem →
      e ∈ decodeDelimEdges (T := T) (ownSyms.take (j + rem + 1)) := by
  induction rem with
  | zero =>
    intro j start acc target hj0 hjEnd hopen htp hpre hlen hrem
    by_cases he : e ∈ decodeDelimEdges (T := T) (ownSyms.take j)
    · exact decodeDelimEdges_take_subset ownSyms (by omega) he
    · obtain ⟨oth, htake, hsub, hfind⟩ := hstep j hj0 (by omega) he
      have hsym : delimNextSym isAlice E_own (ownSyms.take j) oth = .rangle := by
        simp only [delimNextSym, hfind, hopen, htp, hpre, hlen, and_self, ↓reduceIte,
          show ¬(acc.length < target.length) by omega, ↓reduceDIte]
      have hacc : acc = target := by
        rw [← hpre, show acc.length = target.length by omega, List.take_length]
      rw [htake, hsym, delimNextSym_append_rangle_eq_insert hE_par hsub hfind hopen htp hacc]
      exact mem_insert_self e _
  | succ rem ih =>
    intro j start acc target hj0 hjEnd hopen htp hpre hlen hrem
    by_cases he : e ∈ decodeDelimEdges (T := T) (ownSyms.take j)
    · exact decodeDelimEdges_take_subset ownSyms (by omega) he
    · obtain ⟨oth, htake, _, hfind⟩ := hstep j hj0 (by omega) he
      have hlt : acc.length < target.length := by omega
      have hsym : delimNextSym isAlice E_own (ownSyms.take j) oth =
          DelimSym.ofBool target[acc.length] := by
        simp only [delimNextSym, hfind, hopen, htp, hpre, hlen, and_self, ↓reduceIte, hlt,
          ↓reduceDIte]
      have hopen' : (decodeDelimState (T := T) (ownSyms.take (j + 1))).openBuf =
          some (start, acc ++ [target[acc.length]]) := by
        rw [htake, hsym, decodeDelimState_append_singleton]
        cases target[acc.length] <;> simp [hopen]
      have htp' : delimTargetPayload (ownSyms.take (j + 1)) e start = some target := by
        unfold delimTargetPayload at htp ⊢
        by_cases h2 : 2 ≤ e.src.depth
        · have hidx_eq :
              (decodeDelimRecords (T := T) (ownSyms.take (j + 1))).idxOf
                  (some (grandparentEdge e h2)) =
                (decodeDelimRecords (T := T) (ownSyms.take j)).idxOf
                  (some (grandparentEdge e h2)) := by
            rw [idxOf_decodeDelimRecords_take ownSyms
                (decodeDelimEdges_take_subset ownSyms (by omega) (hgp h2)),
              idxOf_decodeDelimRecords_take ownSyms
                (decodeDelimEdges_take_subset ownSyms hj0 (hgp h2))]
          rw [dite_eq_left h2] at htp ⊢
          rwa [hidx_eq]
        · simpa [h2] using htp
      have hpre' : target.take (acc ++ [target[acc.length]]).length =
          acc ++ [target[acc.length]] := by
        rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem hlt, hpre]
      have hlen' : (acc ++ [target[acc.length]]).length ≤ target.length := by
        rw [List.length_append, List.length_singleton]
        omega
      have hrem' : target.length - (acc ++ [target[acc.length]]).length = rem := by
        rw [List.length_append, List.length_singleton]
        omega
      have hres := ih (j := j + 1) (start := start) (acc := acc ++ [target[acc.length]])
        (target := target) (by omega) (by omega) hopen' htp' hpre' hlen' hrem'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private theorem delim_target_len_le {T : ℕ} {ownSyms : List DelimSym} {e : TreeEdge T}
    {r₀ rEnd j start : ℕ} {target : List Bool}
    (hgp : ∀ h2 : 2 ≤ e.src.depth,
      grandparentEdge e h2 ∈ decodeDelimEdges (T := T) (ownSyms.take r₀))
    (hj0 : r₀ ≤ j) (hjE : j ≤ rEnd) (hst : start ≤ r₀)
    (htp : delimTargetPayload (ownSyms.take j) e start = some target) :
    target.length + 2 ≤ delimEncLen (rEnd -
      if h2 : 2 ≤ e.src.depth then
        (decodeDelimRecords (T := T) ownSyms).idxOf (some (grandparentEdge e h2)) else 0) := by
  set u_gp := if h2 : 2 ≤ e.src.depth then
      (decodeDelimRecords (T := T) ownSyms).idxOf (some (grandparentEdge e h2)) else 0
  unfold delimTargetPayload at htp
  by_cases h2 : 2 ≤ e.src.depth
  · rw [dite_eq_left h2] at htp
    dsimp only at htp
    split_ifs at htp with hi
    · have hidx_eq : (decodeDelimRecords (T := T) (ownSyms.take j)).idxOf
          (some (grandparentEdge e h2)) = u_gp := by
        simp only [u_gp, dite_eq_left h2]
        exact idxOf_decodeDelimRecords_take ownSyms
          (decodeDelimEdges_take_subset ownSyms hj0 (hgp h2))
      have hlen_eq : target.length + 2 =
          (encodeRelativeEdge (some (start - 1 - u_gp)) (edgeStepBits e)).length := by
        rw [encodeRelativeEdge_of_ne_empty _ (edgeStepBits_ne_empty e), (Option.some.inj htp).symm,
          hidx_eq]
        simp
      rw [hlen_eq]
      have hle := length_encodeRelativeEdge_le (start - 1 - u_gp) (edgeStepBits e)
      have hlog := Nat.log_mono_right (b := 2) (by omega : start - 1 - u_gp + 2 ≤ rEnd - u_gp + 2)
      unfold delimEncLen
      omega
  · rw [dite_eq_right h2] at htp
    have hlen_eq : target.length + 2 = (encodeRelativeEdge none (edgeStepBits e)).length := by
      rw [encodeRelativeEdge_of_ne_empty _ (edgeStepBits_ne_empty e), (Option.some.inj htp).symm]
      simp
    rw [hlen_eq]
    exact (length_encodeRelativeEdge_none_le _).trans (six_le_delimEncLen _)

private theorem delim_consecutive_complete {T : ℕ} {isAlice : Bool} {E_own : Finset (TreeEdge T)}
    (hE_par : ∀ e ∈ E_own, partyPred isAlice e) {ownSyms : List DelimSym} {e : TreeEdge T}
    {r₀ rEnd : ℕ} (hrEnd : rEnd ≤ ownSyms.length)
    (hgp : ∀ h2 : 2 ≤ e.src.depth,
      grandparentEdge e h2 ∈ decodeDelimEdges (T := T) (ownSyms.take r₀))
    (hL : r₀ + delimEncLen (rEnd -
      if h2 : 2 ≤ e.src.depth then
        (decodeDelimRecords (T := T) ownSyms).idxOf (some (grandparentEdge e h2)) else 0) ≤ rEnd)
    (hstep : ∀ j, r₀ ≤ j → j < rEnd → e ∉ decodeDelimEdges (T := T) (ownSyms.take j) →
      ∃ oth : List DelimSym,
        ownSyms.take (j + 1) = ownSyms.take j ++ [delimNextSym isAlice E_own (ownSyms.take j) oth] ∧
        decodeDelimEdges (T := T) (ownSyms.take j) ⊆ E_own ∧
        findOutgoing E_own (maxVertex (decodeDelimEdges (T := T) (ownSyms.take j) ∪
          (decodeDelimEdges (T := T) oth).filter (partyPred (!isAlice)))) = some e) :
    e ∈ decodeDelimEdges (T := T) (ownSyms.take rEnd) := by
  by_cases he0 : e ∈ decodeDelimEdges (T := T) (ownSyms.take r₀)
  · exact decodeDelimEdges_take_subset ownSyms (by omega) he0
  · have h6 := six_le_delimEncLen (rEnd - if h2 : 2 ≤ e.src.depth then
      (decodeDelimRecords (T := T) ownSyms).idxOf (some (grandparentEdge e h2)) else 0)
    obtain ⟨oth0, htake0, _, hfind0⟩ := hstep r₀ le_rfl (by omega) he0
    have hfresh : delimNextSym isAlice E_own (ownSyms.take r₀) oth0 = .langle →
        e ∈ decodeDelimEdges (T := T) (ownSyms.take rEnd) := by
      intro hlang
      have hopen1 : (decodeDelimState (T := T) (ownSyms.take (r₀ + 1))).openBuf =
          some (r₀, []) := by
        rw [htake0, hlang, decodeDelimState_append_langle_openBuf, List.length_take,
          Nat.min_eq_left (by omega : r₀ ≤ ownSyms.length)]
      have htp1 : ∃ target, delimTargetPayload (ownSyms.take (r₀ + 1)) e r₀ = some target := by
        unfold delimTargetPayload
        by_cases h2 : 2 ≤ e.src.depth
        · have hidx_eq := idxOf_decodeDelimRecords_take ownSyms
            (decodeDelimEdges_take_subset ownSyms (Nat.le_succ r₀) (hgp h2))
          have hlt := (mem_decodeDelimEdges_take_iff_idxOf_lt ownSyms (by omega) _).mp (hgp h2)
          rw [dite_eq_left h2, hidx_eq, ite_eq_left hlt]
          exact ⟨_, rfl⟩
        · rw [dite_eq_right h2]
          exact ⟨_, rfl⟩
      obtain ⟨target, htp⟩ := htp1
      have htl := delim_target_len_le (rEnd := rEnd) hgp (Nat.le_succ r₀) (by omega) le_rfl htp
      have hfin := delim_continue_finishes hE_par hgp hstep target.length
        (j := r₀ + 1) (start := r₀) (acc := []) (target := target) (Nat.le_succ r₀)
        (by omega) hopen1 htp rfl (Nat.zero_le _) (by simp)
      exact decodeDelimEdges_take_subset ownSyms (by omega) hfin
    cases hopen : (decodeDelimState (T := T) (ownSyms.take r₀)).openBuf with
    | none => exact hfresh (by simp only [delimNextSym, hfind0, hopen])
    | some p =>
      rcases p with ⟨start, acc⟩
      cases htp : delimTargetPayload (ownSyms.take r₀) e start with
      | none => exact hfresh (by simp only [delimNextSym, hfind0, hopen, htp])
      | some target =>
        by_cases hpre : target.take acc.length = acc ∧ acc.length ≤ target.length
        · have hst : start ≤ r₀ := by
            have := decodeDelimState_openBuf_start_lt _ hopen
            rw [List.length_take, Nat.min_eq_left (by omega : r₀ ≤ ownSyms.length)] at this
            omega
          have htl := delim_target_len_le (rEnd := rEnd) hgp le_rfl (by omega) hst htp
          have hfin := delim_continue_finishes hE_par hgp hstep (target.length - acc.length)
            (j := r₀) (start := start) (acc := acc) (target := target) le_rfl (by omega)
            hopen htp hpre.1 hpre.2 rfl
          exact decodeDelimEdges_take_subset ownSyms (by omega) hfin
        · exact hfresh (by simp only [delimNextSym, hfind0, hopen, htp, hpre, ↓reduceIte])

private def delimFinish {T R : ℕ} (vStar : TreeNode T) (hvLeaf : vStar.IsLeaf)
    (aSyms bSyms : Fin R → DelimSym) (j : ℕ) (hj : j < T) : ℕ :=
  if j % 2 = 0 then
    (decodeDelimRecords (T := T) (List.ofFn aSyms)).idxOf (some (pathEdge vStar hvLeaf j hj))
  else
    (decodeDelimRecords (T := T) (List.ofFn bSyms)).idxOf (some (pathEdge vStar hvLeaf j hj))

private theorem delimFinish_le {T R : ℕ} (vStar : TreeNode T) (hvLeaf : vStar.IsLeaf)
    (aSyms bSyms : Fin R → DelimSym) (j : ℕ) (hj : j < T) :
    delimFinish vStar hvLeaf aSyms bSyms j hj ≤ R := by
  unfold delimFinish
  split_ifs <;> exact (List.idxOf_le_length).trans (by simp)

private theorem mem_iff_delimFinish_lt {T R : ℕ} {vStar : TreeNode T} {hvLeaf : vStar.IsLeaf}
    {aSyms bSyms : Fin R → DelimSym} {r j : ℕ} (hr : r ≤ R) (hj : j < T) :
    (if j % 2 = 0 then
        pathEdge vStar hvLeaf j hj ∈ decodeDelimEdges (T := T) ((List.ofFn aSyms).take r)
      else
        pathEdge vStar hvLeaf j hj ∈ decodeDelimEdges (T := T) ((List.ofFn bSyms).take r)) ↔
      delimFinish vStar hvLeaf aSyms bSyms j hj < r := by
  unfold delimFinish
  split_ifs
  · exact mem_decodeDelimEdges_take_iff_idxOf_lt (List.ofFn aSyms) (by simpa using hr) _
  · exact mem_decodeDelimEdges_take_iff_idxOf_lt (List.ofFn bSyms) (by simpa using hr) _

private theorem delimPartyHistory_idxOf_grandparent_le {κ γ : Type*} {T R : ℕ}
    {D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)} {vStar : TreeNode T} (hvLeaf : vStar.IsLeaf)
    {isAlice : Bool} {E_own : Finset (TreeEdge T)} (hP : ∀ e ∈ E_own, partyPred isAlice e)
    (recv : Fin R → κ → γ) {k' : ℕ} (hk2 : 2 ≤ k') (hkT : k' < T)
    (hlt : (decodeDelimRecords (T := T)
      (List.ofFn (delimPartyHistory D isAlice E_own R recv))).idxOf
        (some (pathEdge vStar hvLeaf k' hkT)) < R) :
    let syms := delimPartyHistory D isAlice E_own R recv
    (decodeDelimRecords (T := T) (List.ofFn syms)).idxOf
        (some (pathEdge vStar hvLeaf (k' - 2) (by omega))) ≤
      (decodeDelimRecords (T := T) (List.ofFn syms)).idxOf
        (some (pathEdge vStar hvLeaf k' hkT)) := by
  intro syms
  set idx := (decodeDelimRecords (T := T) (List.ofFn syms)).idxOf
    (some (pathEdge vStar hvLeaf k' hkT))
  have hnew : pathEdge vStar hvLeaf k' hkT ∈
      decodeDelimEdges (T := T) ((List.ofFn syms).take (idx + 1)) :=
    (mem_decodeDelimEdges_take_iff_idxOf_lt (List.ofFn syms) (by simpa using hlt) _).mpr
      (Nat.lt_succ_self idx)
  have hold : pathEdge vStar hvLeaf k' hkT ∉
      decodeDelimEdges (T := T) ((List.ofFn syms).take idx) := by
    rw [mem_decodeDelimEdges_take_iff_idxOf_lt (List.ofFn syms) (by simpa using hlt.le)]
    exact Nat.lt_irrefl idx
  have hsym : syms ⟨idx, hlt⟩ = delimNextSym isAlice E_own ((List.ofFn syms).take idx)
      (List.ofFn (D idx (Function.uncurry (recv ∘ Fin.castLE hlt.le)))) :=
    iterHistory_apply _ _ recv ⟨idx, hlt⟩
  rw [List.take_succ_eq_append_getElem (by simpa using hlt), List.getElem_ofFn, hsym] at hnew
  have h2 : 2 ≤ (pathEdge vStar hvLeaf k' hkT).src.depth :=
    (depth_src_pathEdge vStar hvLeaf k' hkT).symm ▸ hk2
  have hgp := ((delimNextSym_step_spec hP (delim_decodeEdges_subset_own D isAlice hP recv idx)).2
    _ hnew hold).2 h2
  rw [grandparentEdge_pathEdge hvLeaf hkT h2] at hgp
  exact Nat.le_of_lt ((mem_decodeDelimEdges_take_iff_idxOf_lt (List.ofFn syms)
    (by simpa using hlt.le) _).mp hgp)

private theorem delimFinish_grandparent_le {κ γ : Type*} {T R : ℕ}
    {D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)} (aRecv bRecv : Fin R → κ → γ)
    {E_A E_B : Finset (TreeEdge T)} (hAP : ∀ e ∈ E_A, e.IsAliceEdge)
    (hBP : ∀ e ∈ E_B, e.IsBobEdge) {vStar : TreeNode T} (hvLeaf : vStar.IsLeaf)
    {k' : ℕ} (hk2 : 2 ≤ k') (hkT : k' < T) :
    let aSyms := delimPartyHistory D true E_A R bRecv
    let bSyms := delimPartyHistory D false E_B R aRecv
    delimFinish vStar hvLeaf aSyms bSyms (k' - 2) (by omega) ≤
      delimFinish vStar hvLeaf aSyms bSyms k' hkT := by
  intro aSyms bSyms
  rcases lt_or_ge (delimFinish vStar hvLeaf aSyms bSyms k' hkT) R with huR | huR
  · unfold delimFinish at huR ⊢
    simp only [show ((k' - 2) % 2 = 0) ↔ (k' % 2 = 0) by omega]
    split_ifs at huR ⊢
    · exact delimPartyHistory_idxOf_grandparent_le hvLeaf hAP bRecv hk2 hkT huR
    · exact delimPartyHistory_idxOf_grandparent_le hvLeaf hBP aRecv hk2 hkT huR
  · exact (delimFinish_le vStar hvLeaf aSyms bSyms (k' - 2) (by omega)).trans huR

private theorem delim_party_completes_edge {κ γ : Type*} {T R : ℕ}
    {D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)} {vStar : TreeNode T} {hvLeaf : vStar.IsLeaf}
    {isAlice : Bool} {E_own : Finset (TreeEdge T)} (hC : IsConsistent E_own)
    (hP : ∀ e ∈ E_own, partyPred isAlice e) {ownRecv : Fin R → κ → γ}
    {otherSyms : Fin R → DelimSym} {k' r tPrev u_gp : ℕ} (hkT : k' < T) (hr : r ≤ R)
    (htPrev_le : tPrev ≤ r - delimEncLen (r - u_gp))
    (hgap : tPrev + delimEncLen (r - u_gp) ≤ r) (heK_E : pathEdge vStar hvLeaf k' hkT ∈ E_own)
    (hmis : ∀ (j : ℕ) (hj : j < R), r - delimEncLen (r - u_gp) ≤ j → j < r →
      tPrev ≤ firstMismatch (D j (Function.uncurry (ownRecv ∘ Fin.castLE hj.le)))
        (otherSyms ∘ Fin.castLE hj.le))
    (hownP : ∀ (i : ℕ) (hi : i < k'), partyPred isAlice (pathEdge vStar hvLeaf i (by omega)) →
      pathEdge vStar hvLeaf i (by omega) ∈ decodeDelimEdges (T := T)
        ((List.ofFn (delimPartyHistory D isAlice E_own R ownRecv)).take tPrev))
    (hothP : ∀ (i : ℕ) (hi : i < k'), partyPred (!isAlice) (pathEdge vStar hvLeaf i (by omega)) →
      pathEdge vStar hvLeaf i (by omega) ∈
        decodeDelimEdges (T := T) ((List.ofFn otherSyms).take tPrev))
    (hugp : u_gp = if h2 : 2 ≤ k' then
      (decodeDelimRecords (T := T) (List.ofFn (delimPartyHistory D isAlice E_own R ownRecv))).idxOf
        (some (pathEdge vStar hvLeaf (k' - 2) (by omega))) else 0) :
    pathEdge vStar hvLeaf k' hkT ∈ decodeDelimEdges (T := T)
      ((List.ofFn (delimPartyHistory D isAlice E_own R ownRecv)).take r) := by
  set ownSyms := delimPartyHistory D isAlice E_own R ownRecv
  set L := delimEncLen (r - u_gp)
  have hu_eq : (if h2 : 2 ≤ (pathEdge vStar hvLeaf k' hkT).src.depth then
      (decodeDelimRecords (T := T) (List.ofFn ownSyms)).idxOf
        (some (grandparentEdge (pathEdge vStar hvLeaf k' hkT) h2)) else 0) = u_gp := by
    rw [hugp]
    by_cases h2 : 2 ≤ k'
    · have h2' : 2 ≤ (pathEdge vStar hvLeaf k' hkT).src.depth :=
        (depth_src_pathEdge vStar hvLeaf k' hkT).symm ▸ h2
      rw [dite_eq_left h2', dite_eq_left h2, grandparentEdge_pathEdge hvLeaf hkT h2']
    · rw [dite_eq_right ((depth_src_pathEdge vStar hvLeaf k' hkT).symm ▸ h2), dite_eq_right h2]
  have hLbound : r - L + delimEncLen (r -
      if h2 : 2 ≤ (pathEdge vStar hvLeaf k' hkT).src.depth then
        (decodeDelimRecords (T := T) (List.ofFn ownSyms)).idxOf
          (some (grandparentEdge (pathEdge vStar hvLeaf k' hkT) h2)) else 0) ≤ r := by
    rw [hu_eq]
    omega
  refine delim_consecutive_complete (r₀ := r - L) (rEnd := r) hP (by simpa using hr)
    (fun h2 => ?_) hLbound (fun j hj0 hjr hnot => ?_)
  · have hk2 : 2 ≤ k' := depth_src_pathEdge vStar hvLeaf k' hkT ▸ h2
    rw [grandparentEdge_pathEdge hvLeaf hkT h2]
    have hpar : partyPred isAlice (pathEdge vStar hvLeaf (k' - 2) (by omega)) := by
      have hgp_par := grandparentEdge_isAliceEdge_iff (pathEdge vStar hvLeaf k' hkT) h2
      rw [grandparentEdge_pathEdge hvLeaf hkT h2] at hgp_par
      have heP := hP _ heK_E
      cases isAlice
      · exact (TreeEdge.not_isAliceEdge_iff_isBobEdge _).mp fun ha =>
          (TreeEdge.not_isAliceEdge_iff_isBobEdge _).mpr heP (hgp_par.mp ha)
      · exact hgp_par.mpr heP
    exact decodeDelimEdges_take_subset _ htPrev_le (hownP (k' - 2) (by omega) hpar)
  · have hjR : j < R := lt_of_lt_of_le hjr hr
    set oth := List.ofFn (D j (Function.uncurry (ownRecv ∘ Fin.castLE hjR.le)))
    have htake : (List.ofFn ownSyms).take (j + 1) =
        (List.ofFn ownSyms).take j ++
          [delimNextSym isAlice E_own ((List.ofFn ownSyms).take j) oth] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hjR), List.getElem_ofFn]
      exact congrArg _ (congrArg List.singleton (iterHistory_apply _ _ ownRecv ⟨j, hjR⟩))
    have hsub := delim_decodeEdges_subset_own D isAlice hP ownRecv j
    have hagree : oth.take tPrev = (List.ofFn otherSyms).take tPrev := by
      have h1 := take_ofFn_eq_of_le_firstMismatch (hmis j hjR hj0 hjr)
      have hcast : List.ofFn (otherSyms ∘ Fin.castLE hjR.le) = (List.ofFn otherSyms).take j :=
        Fin.ofFn_take_eq_take_ofFn hjR.le otherSyms
      rw [hcast, List.take_take, Nat.min_eq_left (by omega : tPrev ≤ j)] at h1
      exact h1
    refine ⟨oth, htake, hsub, findOutgoing_maxVertex_eq_pathEdge decodeDelimEdges
      isConsistent_decodeDelimEdges decodeDelimEdges_take_subset hC hP hkT hsub heK_E hnot hagree
      (fun i hi hp => by
        rw [List.take_take, Nat.min_eq_left (by omega : tPrev ≤ j)]
        exact hownP i hi hp)
      hothP⟩

/-- **Corrected Braverman-Rao Lemma 7 (grandparent-offset stall lemma)** [BravermanRao2014,
Section 5, Lemma 7, p. 8].

Repairs the preprint's `t(k - 1)` offset to `t(k - 2)`: since edge `k'`'s relative pointer encodes
the gap back to the same party's grandparent edge `k' - 2`, its packet length bound
`L = delimEncLen (r - u_gp)` must reach back to the grandparent's exact completion index
`u_gp = delimFinish ... (k' - 2)` (covering the early-grandparent-transmission case where `u_gp`
strictly precedes `progressTime ... k'`). If edge `k'` has not completed by round `r` despite
`progressTime ... k' + L ≤ r`, then some round `j ∈ [r - L, r)` has a decoding mismatch before
`progressTime ... k'`. -/
private theorem delim_lemma7_stall {κ γ : Type*} {T R : ℕ}
    {D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)} (aRecv bRecv : Fin R → κ → γ)
    {E_A E_B : Finset (TreeEdge T)} (hAC : IsConsistent E_A) (hBC : IsConsistent E_B)
    (hAP : ∀ e ∈ E_A, e.IsAliceEdge) (hBP : ∀ e ∈ E_B, e.IsBobEdge)
    (hvLeaf : (maxVertex (E_A ∪ E_B)).IsLeaf) {k' r : ℕ} (hkT : k' < T) (hr : r ≤ R) :
    let vStar := maxVertex (E_A ∪ E_B)
    let aSyms := delimPartyHistory D true E_A R bRecv
    let bSyms := delimPartyHistory D false E_B R aRecv
    let u_gp := if h2 : 2 ≤ k' then delimFinish vStar hvLeaf aSyms bSyms (k' - 2) (by omega) else 0
    let L := delimEncLen (r - u_gp)
    r ≤ delimFinish vStar hvLeaf aSyms bSyms k' hkT →
      progressTime decodeDelimEdges vStar hvLeaf aSyms bSyms k' + L ≤ r →
      ∃ (j : ℕ) (hj : j < R), r - L ≤ j ∧ j < r ∧
        min (firstMismatch (D j (Function.uncurry (bRecv ∘ Fin.castLE hj.le)))
              (bSyms ∘ Fin.castLE hj.le))
            (firstMismatch (D j (Function.uncurry (aRecv ∘ Fin.castLE hj.le)))
              (aSyms ∘ Fin.castLE hj.le)) <
          progressTime decodeDelimEdges vStar hvLeaf aSyms bSyms k' := by
  intro vStar aSyms bSyms u_gp L hnotFin hgap
  by_contra hno
  push Not at hno
  obtain ⟨hallA, hallB⟩ := pathEdge_party_mem_of_progressTime decodeDelimEdges_take_subset
    (vStar := vStar) (aStream := aSyms) (bStream := bSyms) hkT.le (by omega) le_rfl
  have hmemP := pathEdge_mem_party_of_reachable hvLeaf (reachable_maxVertex _) hAP hBP hkT
  refine Nat.not_lt_of_ge hnotFin ((mem_iff_delimFinish_lt hr hkT).mp ?_)
  split_ifs with hev
  · exact delim_party_completes_edge (isAlice := true) hAC hAP hkT hr (by omega) hgap
      (hmemP.1 hev) (fun j hj hj0 hjr => (hno j hj hj0 hjr).trans (min_le_left _ _)) hallA hallB
      (dite_congr rfl (fun h2 => ite_eq_left (by omega : (k' - 2) % 2 = 0)) fun _ => rfl)
  · exact delim_party_completes_edge (isAlice := false) hBC hBP hkT hr (by omega) hgap
      (hmemP.2 hev) (fun j hj hj0 hjr => (hno j hj hj0 hjr).trans (min_le_right _ _)) hallB hallA
      (dite_congr rfl (fun h2 => ite_eq_right (by omega : (k' - 2) % 2 ≠ 0)) fun _ => rfl)

private theorem delim_block_lemma4 {κ γ : Type*} [Fintype κ] [DecidableEq γ] {T R : ℕ}
    {TC : TreeCode DelimSym (κ → γ)} {δ : ℝ} (hT : TC.HasBlockDistanceUpTo δ R)
    {D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)}
    (hD : ∀ n, Cslib.BitString.IsNearestDecoder
      (fun u => Function.uncurry (TC.encodeVec (n := n) u)) (D n))
    (ch : CausalChannel (κ → γ) (2 * R)) (E_A E_B : Finset (TreeEdge T)) {r : ℕ} (hr : r ≤ R) :
    let exec := (constAlphabetBlockPJ T R TC D).toNoisyProtocol.run ch E_A E_B
    let aRecv : Fin R → κ → γ := fun s => exec.received ⟨2 * s.val, by omega⟩
    let bRecv : Fin R → κ → γ := fun s => exec.received ⟨2 * s.val + 1, by omega⟩
    let aSyms := delimPartyHistory D true E_A R bRecv
    let bSyms := delimPartyHistory D false E_B R aRecv
    let m := min
      (firstMismatch (D r (Function.uncurry (bRecv ∘ Fin.castLE hr))) (bSyms ∘ Fin.castLE hr))
      (firstMismatch (D r (Function.uncurry (aRecv ∘ Fin.castLE hr))) (aSyms ∘ Fin.castLE hr))
    (δ * (Fintype.card κ : ℝ) / 2) * ((r - m : ℕ) : ℝ) ≤
      (blockIntervalCorruptions exec m r : ℝ) := by
  intro exec aRecv bRecv aSyms bSyms m
  obtain ⟨hEncA, hEncB⟩ := treeCodePJ_sent_eq_encodeVec TC decodeDelimEdges delimNextSym
    (fun n r => D n (Function.uncurry r)) ch E_A E_B
  change (fun s => exec.sent ⟨2 * s.val, by omega⟩) = TC.encodeVec aSyms at hEncA
  change (fun s => exec.sent ⟨2 * s.val + 1, by omega⟩) = TC.encodeVec bSyms at hEncB
  have hT_r : TC.HasBlockDistanceUpTo δ r := fun n hn => hT n (le_trans hn hr)
  have hbound : ∀ (u : Fin r → DelimSym) (recv : Fin r → κ → γ),
      (∀ j, suffixBlockHammingDist (TC.encodeVec u) recv j ≤ blockIntervalCorruptions exec j r) →
      (δ * (Fintype.card κ : ℝ) / 2) *
          ((r - firstMismatch (D r (Function.uncurry recv)) u : ℕ) : ℝ) ≤
        (blockIntervalCorruptions exec
          (firstMismatch (D r (Function.uncurry recv)) u) r : ℝ) := by
    intro u recv hle
    by_cases hne : D r (Function.uncurry recv) ≠ u
    · rw [firstMismatch_eq_of_ne hne]
      have h1 := mul_block_divergenceLen_div_two_le_suffixBlockHammingDist hT_r (hD r) hne
      rw [Function.curry_uncurry] at h1
      have h2 := hle (firstDiff (D r (Function.uncurry recv)) u hne).val
      cast_linarith [h1, h2]
    · rw [firstMismatch_eq_of_eq (not_ne_iff.mp hne)]
      simp
  rcases le_total
      (firstMismatch (D r (Function.uncurry (bRecv ∘ Fin.castLE hr))) (bSyms ∘ Fin.castLE hr))
      (firstMismatch (D r (Function.uncurry (aRecv ∘ Fin.castLE hr))) (aSyms ∘ Fin.castLE hr)) with
    hle | hle
  · rw [show m = firstMismatch (D r (Function.uncurry (bRecv ∘ Fin.castLE hr)))
      (bSyms ∘ Fin.castLE hr) from min_eq_left hle]
    refine hbound _ _ fun j => ?_
    rw [encodeVec_comp_castLE, ← hEncB]
    exact suffixBlockHammingDist_odd_le hr exec j
  · rw [show m = firstMismatch (D r (Function.uncurry (aRecv ∘ Fin.castLE hr)))
      (aSyms ∘ Fin.castLE hr) from min_eq_right hle]
    refine hbound _ _ fun j => ?_
    rw [encodeVec_comp_castLE, ← hEncA]
    exact suffixBlockHammingDist_even_le hr exec j

private def parityCap {T R : ℕ} (vStar : TreeNode T) (hvLeaf : vStar.IsLeaf)
    (aSyms bSyms : Fin R → DelimSym) (k p r : ℕ) (hk : k ≤ T) : ℕ :=
  if h1 : 1 ≤ k ∧ (k - 1) % 2 = p then
    min r (delimFinish vStar hvLeaf aSyms bSyms (k - 1) (by omega))
  else if h2 : 2 ≤ k ∧ (k - 2) % 2 = p then
    min r (delimFinish vStar hvLeaf aSyms bSyms (k - 2) (by omega))
  else 0

private theorem parityCap_le_r {T R : ℕ} (vStar : TreeNode T) (hvLeaf : vStar.IsLeaf)
    (aSyms bSyms : Fin R → DelimSym) (k p r : ℕ) (hk : k ≤ T) :
    parityCap vStar hvLeaf aSyms bSyms k p r hk ≤ r := by
  unfold parityCap
  split_ifs
  · exact min_le_left _ _
  · exact min_le_left _ _
  · exact Nat.zero_le _

private theorem parityCap_mono_r {T R : ℕ} (vStar : TreeNode T) (hvLeaf : vStar.IsLeaf)
    (aSyms bSyms : Fin R → DelimSym) {k p r₁ r₂ : ℕ} (hk : k ≤ T) (hr : r₁ ≤ r₂) :
    parityCap vStar hvLeaf aSyms bSyms k p r₁ hk ≤
      parityCap vStar hvLeaf aSyms bSyms k p r₂ hk := by
  unfold parityCap
  split_ifs
  · exact min_le_min_right _ hr
  · exact min_le_min_right _ hr
  · exact le_rfl

private theorem parityCap_succ_other {T R : ℕ} (vStar : TreeNode T) (hvLeaf : vStar.IsLeaf)
    (aSyms bSyms : Fin R → DelimSym) {k' p r : ℕ} (hk : k' + 1 ≤ T) (hne : k' % 2 ≠ p)
    (hp : p < 2) :
    parityCap vStar hvLeaf aSyms bSyms (k' + 1) p r hk =
      parityCap vStar hvLeaf aSyms bSyms k' p r (Nat.le_of_lt hk) := by
  unfold parityCap
  rw [dite_eq_right (by omega : ¬(1 ≤ k' + 1 ∧ (k' + 1 - 1) % 2 = p))]
  by_cases hk1 : 1 ≤ k'
  · rw [dite_eq_left (by omega : 2 ≤ k' + 1 ∧ (k' + 1 - 2) % 2 = p),
      dite_eq_left (by omega : 1 ≤ k' ∧ (k' - 1) % 2 = p)]
    rfl
  · rw [dite_eq_right (by omega : ¬(2 ≤ k' + 1 ∧ (k' + 1 - 2) % 2 = p)),
      dite_eq_right (by omega : ¬(1 ≤ k' ∧ (k' - 1) % 2 = p)),
      dite_eq_right (by omega : ¬(2 ≤ k' ∧ (k' - 2) % 2 = p))]

private theorem parityCap_same_le_ugp {T R : ℕ} (vStar : TreeNode T) (hvLeaf : vStar.IsLeaf)
    (aSyms bSyms : Fin R → DelimSym) {k' r : ℕ} (hk : k' < T) :
    parityCap vStar hvLeaf aSyms bSyms k' (k' % 2) r hk.le ≤
      if h2 : 2 ≤ k' then delimFinish vStar hvLeaf aSyms bSyms (k' - 2) (by omega) else 0 := by
  unfold parityCap
  rw [dite_eq_right (by omega : ¬(1 ≤ k' ∧ (k' - 1) % 2 = k' % 2))]
  by_cases h2 : 2 ≤ k'
  · rw [dite_eq_left (by omega : 2 ≤ k' ∧ (k' - 2) % 2 = k' % 2), dite_eq_left h2]
    exact min_le_right _ _
  · rw [dite_eq_right (by omega : ¬(2 ≤ k' ∧ (k' - 2) % 2 = k' % 2)), dite_eq_right h2]

private theorem snoc_parity_sum {k' : ℕ} (ℓ₀ : Fin k' → ℕ) (lastVal p : ℕ) :
    (∑ s ∈ univ.filter (fun s : Fin (k' + 1) => s.val % 2 = p),
        Fin.snoc (α := fun _ => ℕ) ℓ₀ lastVal s) =
      (∑ s ∈ univ.filter (fun s : Fin k' => s.val % 2 = p), ℓ₀ s) +
        if k' % 2 = p then lastVal else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private theorem snoc_enc_sum {k' : ℕ} (ℓ₀ : Fin k' → ℕ) (lastVal : ℕ) :
    (∑ s : Fin (k' + 1), (delimEncLen (Fin.snoc (α := fun _ => ℕ) ℓ₀ lastVal s) : ℝ)) =
      (∑ s : Fin k', (delimEncLen (ℓ₀ s) : ℝ)) + (delimEncLen lastVal : ℝ) := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private theorem snoc_caps_of_not_finished {T R : ℕ} {vStar : TreeNode T} {hvLeaf : vStar.IsLeaf}
    {aSyms bSyms : Fin R → DelimSym} {k' r r' p : ℕ} (hk : k' + 1 ≤ T) (hp : p < 2) (hr' : r' ≤ r)
    (hfin : r ≤ delimFinish vStar hvLeaf aSyms bSyms k' hk) (ℓ₀ : Fin k' → ℕ)
    (hprev : (∑ s ∈ univ.filter (fun s : Fin k' => s.val % 2 = p), ℓ₀ s) ≤
      parityCap vStar hvLeaf aSyms bSyms k' p r' (Nat.le_of_lt hk)) :
    let u_gp := if h2 : 2 ≤ k' then delimFinish vStar hvLeaf aSyms bSyms (k' - 2) (by omega) else 0
    (∑ s ∈ univ.filter (fun s : Fin (k' + 1) => s.val % 2 = p),
        Fin.snoc (α := fun _ => ℕ) ℓ₀ (r - u_gp) s) ≤
      parityCap vStar hvLeaf aSyms bSyms (k' + 1) p r hk := by
  intro u_gp
  rw [snoc_parity_sum]
  by_cases hmod : k' % 2 = p
  · rw [ite_eq_left hmod]
    have hcap : parityCap vStar hvLeaf aSyms bSyms (k' + 1) p r hk = r := by
      unfold parityCap
      rw [dite_eq_left ⟨Nat.succ_pos _, hmod⟩]
      exact min_eq_left hfin
    rw [hcap]
    have := hmod ▸ parityCap_same_le_ugp vStar hvLeaf aSyms bSyms (r := r') hk
    have := parityCap_le_r vStar hvLeaf aSyms bSyms k' p r' (Nat.le_of_lt hk)
    omega
  · rw [ite_eq_right hmod, add_zero, parityCap_succ_other vStar hvLeaf aSyms bSyms hk hmod hp]
    exact hprev.trans (parityCap_mono_r vStar hvLeaf aSyms bSyms (Nat.le_of_lt hk) hr')

private theorem snoc_zero_caps_of_gp_le {T R : ℕ} {vStar : TreeNode T} {hvLeaf : vStar.IsLeaf}
    {aSyms bSyms : Fin R → DelimSym} {k' r p : ℕ} (hk : k' + 1 ≤ T) (hp : p < 2)
    (hgp_le : ∀ h2 : 2 ≤ k', delimFinish vStar hvLeaf aSyms bSyms (k' - 2) (by omega) ≤
      delimFinish vStar hvLeaf aSyms bSyms k' hk) (ℓ₀ : Fin k' → ℕ)
    (hprev : (∑ s ∈ univ.filter (fun s : Fin k' => s.val % 2 = p), ℓ₀ s) ≤
      parityCap vStar hvLeaf aSyms bSyms k' p r (Nat.le_of_lt hk)) :
    (∑ s ∈ univ.filter (fun s : Fin (k' + 1) => s.val % 2 = p),
        Fin.snoc (α := fun _ => ℕ) ℓ₀ 0 s) ≤
      parityCap vStar hvLeaf aSyms bSyms (k' + 1) p r hk := by
  rw [snoc_parity_sum]
  split_ifs with hmod
  · rw [add_zero]
    refine hprev.trans ?_
    unfold parityCap
    rw [dite_eq_left (by omega : 1 ≤ k' + 1 ∧ (k' + 1 - 1) % 2 = p),
      dite_eq_right (by omega : ¬(1 ≤ k' ∧ (k' - 1) % 2 = p))]
    split_ifs with h2
    · exact min_le_min_left r (hgp_le h2.1)
    · exact Nat.zero_le _
  · rw [add_zero, parityCap_succ_other vStar hvLeaf aSyms bSyms hk hmod hp]
    exact hprev

/-- **Corrected Braverman-Rao Lemma 8 (stride-2 parity-capped telescoping)** [BravermanRao2014,
Section 5, Lemma 8, p. 8].

Repairs the preprint's `t(k - 1)` induction to `t(k - 2)` and handles the early-grandparent-
transmission / early-completion case cleanly:
* Because edge `k'`'s relative pointer points back to the same party's grandparent edge `k' - 2`,
  each unfinished edge contributes offset `r - u_gp` measured from the grandparent completion index
  `u_gp = delimFinish ... (k' - 2)`, which telescopes against the same-parity cap
  `parityCap ... k' (k' % 2) r' ≤ u_gp` (keeping even- and odd-parity offset sums each `≤ r`, so
  the combined offset sum is `≤ 2 * r`).
* When edge `k'` has already completed early before `r` (`delimFinish ... k' < r`, while still
  `r < progressTime ... k'`), it contributes offset `0` and preserves the parity cap via
  `delimFinish_grandparent_le` (`delimFinish (k' - 2) ≤ delimFinish k'`). -/
private theorem delim_lemma8_stride2 {κ γ : Type*} [Fintype κ] [DecidableEq γ] {T R : ℕ}
    {TC : TreeCode DelimSym (κ → γ)} {δ : ℝ} (hδ : 0 ≤ δ) (hT : TC.HasBlockDistanceUpTo δ R)
    {D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)}
    (hD : ∀ n, Cslib.BitString.IsNearestDecoder
      (fun u => Function.uncurry (TC.encodeVec (n := n) u)) (D n))
    (ch : CausalChannel (κ → γ) (2 * R)) {E_A E_B : Finset (TreeEdge T)}
    (hAC : IsConsistent E_A) (hBC : IsConsistent E_B)
    (hAP : ∀ e ∈ E_A, e.IsAliceEdge) (hBP : ∀ e ∈ E_B, e.IsBobEdge)
    (hvLeaf : (maxVertex (E_A ∪ E_B)).IsLeaf) :
    let exec := (constAlphabetBlockPJ T R TC D).toNoisyProtocol.run ch E_A E_B
    let aRecv : Fin R → κ → γ := fun s => exec.received ⟨2 * s.val, by omega⟩
    let bRecv : Fin R → κ → γ := fun s => exec.received ⟨2 * s.val + 1, by omega⟩
    let aSyms := delimPartyHistory D true E_A R bRecv
    let bSyms := delimPartyHistory D false E_B R aRecv
    let vStar := maxVertex (E_A ∪ E_B)
    ∀ k (hk : k ≤ T), ∀ r ≤ R,
      r = 0 ∨ r < progressTime decodeDelimEdges vStar hvLeaf aSyms bSyms k →
      ∃ ℓ : Fin k → ℕ,
        (∀ p < 2, (∑ s ∈ univ.filter (fun s : Fin k => s.val % 2 = p), ℓ s) ≤
          parityCap vStar hvLeaf aSyms bSyms k p r hk) ∧
        (δ * (Fintype.card κ : ℝ) / 2) * ((r : ℝ) - ∑ s : Fin k, (delimEncLen (ℓ s) : ℝ)) ≤
          (blockIntervalCorruptions exec 0 r : ℝ) := by
  intro exec aRecv bRecv aSyms bSyms vStar k
  induction k with
  | zero =>
    intro _ r _ hlt
    obtain rfl : r = 0 := by simpa using hlt
    exact ⟨Fin.elim0, fun _ _ => by simp, by simp⟩
  | succ k' ih =>
    intro hk r hr hlt
    set β : ℝ := δ * (Fintype.card κ : ℝ) / 2
    have hβ : 0 ≤ β := by positivity
    set u_gp := if h2 : 2 ≤ k' then delimFinish vStar hvLeaf aSyms bSyms (k' - 2) (by omega) else 0
    set L := delimEncLen (r - u_gp)
    by_cases hfin : delimFinish vStar hvLeaf aSyms bSyms k' hk < r
    · have hlt' : r < progressTime decodeDelimEdges vStar hvLeaf aSyms bSyms k' :=
        lt_of_not_ge fun hge => (hlt.resolve_left (by omega)).not_ge
          ((progressTime_le_iff decodeDelimEdges_take_subset hk hr).mpr fun j hj =>
            (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
              ((progressTime_le_iff decodeDelimEdges_take_subset (Nat.le_of_lt hk) hr).mp hge j)
              fun hjeq => hjeq ▸ (mem_iff_delimFinish_lt hr hk).mpr hfin)
      obtain ⟨ℓ₀, hcaps, hcor⟩ := ih (Nat.le_of_lt hk) r hr (Or.inr hlt')
      refine ⟨Fin.snoc (α := fun _ => ℕ) ℓ₀ 0, fun p hp => snoc_zero_caps_of_gp_le hk hp
        (fun h2 => delimFinish_grandparent_le aRecv bRecv hAP hBP hvLeaf h2 hk) ℓ₀ (hcaps p hp),
        ?_⟩
      rw [snoc_enc_sum]
      nlinarith [Nat.cast_nonneg (α := ℝ) (delimEncLen 0)]
    · push Not at hfin
      by_cases hgap : progressTime decodeDelimEdges vStar hvLeaf aSyms bSyms k' + L ≤ r
      · obtain ⟨j, hjR, hjlo, hjhi, hm_lt⟩ :=
          delim_lemma7_stall aRecv bRecv hAC hBC hAP hBP hvLeaf hk hr hfin hgap
        set m := min
          (firstMismatch (D j (Function.uncurry (bRecv ∘ Fin.castLE hjR.le)))
            (bSyms ∘ Fin.castLE hjR.le))
          (firstMismatch (D j (Function.uncurry (aRecv ∘ Fin.castLE hjR.le)))
            (aSyms ∘ Fin.castLE hjR.le))
        have hm_le : m ≤ j := le_trans (min_le_left _ _) (firstMismatch_le _ _)
        obtain ⟨ℓ₀, hcaps, hih⟩ := ih (Nat.le_of_lt hk) m (hm_le.trans hjR.le) (Or.inr hm_lt)
        have hl4 : β * ((j - m : ℕ) : ℝ) ≤ (blockIntervalCorruptions exec m j : ℝ) :=
          delim_block_lemma4 hT hD ch E_A E_B hjR.le
        have hnat : blockIntervalCorruptions exec 0 m + blockIntervalCorruptions exec m j ≤
            blockIntervalCorruptions exec 0 r :=
          intervalCost_add _ (Nat.zero_le m) hm_le ▸ intervalCost_mono_right _ (i := 0) hjhi.le
        refine ⟨Fin.snoc (α := fun _ => ℕ) ℓ₀ (r - u_gp), fun p hp =>
          snoc_caps_of_not_finished hk hp (by omega) hfin ℓ₀ (hcaps p hp), ?_⟩
        rw [snoc_enc_sum]
        rw [Nat.cast_sub hm_le] at hl4
        cast_nlinarith [hih, hl4, hnat, Nat.le_add_of_sub_le hjlo, hβ]
      · set r' := min r (progressTime decodeDelimEdges vStar hvLeaf aSyms bSyms k' - 1)
        obtain ⟨ℓ₀, hcaps, hih⟩ := ih (Nat.le_of_lt hk) r' ((min_le_left _ _).trans hr) (by omega)
        refine ⟨Fin.snoc (α := fun _ => ℕ) ℓ₀ (r - u_gp), fun p hp =>
          snoc_caps_of_not_finished hk hp (min_le_left _ _) hfin ℓ₀ (hcaps p hp), ?_⟩
        rw [snoc_enc_sum]
        have hmono : blockIntervalCorruptions exec 0 r' ≤ blockIntervalCorruptions exec 0 r :=
          intervalCost_mono_right _ (min_le_left _ _)
        cast_nlinarith [hih, hmono, (show r ≤ r' + L by omega), hβ]

/-! ### Supporting-hyperplane log bound and explicit overhead constant `O((1/η) log(1/η))` -/

/-- Explicit per-edge overhead constant `M(η) = ⌈(6 + 8 log(16 / η)) / η⌉ + 1 = O((1/η) log(1/η))`,
independent of protocol depth `d` and input/output types. -/
noncomputable def constAlphabetOverhead (η : ℝ) : ℕ :=
  Nat.ceil ((6 + 8 * Real.log (16 / η)) / η) + 1

/-- Explicit formula for `constAlphabetOverhead η`. -/
@[scoped grind =]
theorem constAlphabetOverhead_eq (η : ℝ) :
    constAlphabetOverhead η = Nat.ceil ((6 + 8 * Real.log (16 / η)) / η) + 1 := by rfl

theorem constAlphabetOverhead_pos (η : ℝ) : 0 < constAlphabetOverhead η := Nat.succ_pos _

/-- Explicit `O((1/η) log(1/η))` upper bound on `constAlphabetOverhead η` for `η ∈ (0, 1)`. -/
theorem constAlphabetOverhead_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (constAlphabetOverhead η : ℝ) ≤ (6 + 8 * Real.log (16 / η)) / η + 2 := by
  unfold constAlphabetOverhead
  have hlog : 0 ≤ Real.log (16 / η) := Real.log_nonneg ((le_div_iff₀ hη0).mpr (by linarith))
  have hceil : (Nat.ceil ((6 + 8 * Real.log (16 / η)) / η) : ℝ) <
      (6 + 8 * Real.log (16 / η)) / η + 1 := Nat.ceil_lt_add_one (by positivity)
  cast_linarith [hceil]

private theorem delimEncLen_le_real_log (l : ℕ) :
    (delimEncLen l : ℝ) ≤ 4 * Real.log ((l : ℝ) + 2) + 6 := by
  unfold delimEncLen
  have hpow : (2 : ℝ) ^ Nat.log 2 (l + 2) ≤ (l : ℝ) + 2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : l + 2 ≠ 0)
  have hlog_le : (Nat.log 2 (l + 2) : ℝ) * Real.log 2 ≤ Real.log ((l : ℝ) + 2) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  cast_nlinarith [hlog_le, hlog2]

private theorem sum_delimEncLen_lt_eta_mul {T R : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hT : 0 < T) (hR : constAlphabetOverhead η * T ≤ R) (ℓ : Fin T → ℕ)
    (hsum : ∑ s : Fin T, ℓ s ≤ 2 * R) :
    ∑ s : Fin T, (delimEncLen (ℓ s) : ℝ) < η * (R : ℝ) := by
  have hsum_le := Finset.sum_le_sum (s := (univ : Finset (Fin T))) fun s _ => (by
    have hlin := Real.log_le_sub_one_of_pos
      (mul_pos (by positivity : 0 < η / 16) (by positivity : (0 : ℝ) < (ℓ s : ℝ) + 2))
    rw [Real.log_mul (by positivity) (by positivity), show η / 16 = (16 / η)⁻¹ by field_simp,
      Real.log_inv, show (16 / η)⁻¹ = η / 16 by field_simp] at hlin
    linarith [delimEncLen_le_real_log (ℓ s)] :
      (delimEncLen (ℓ s) : ℝ) ≤ (4 * Real.log (16 / η) + 3) + (η / 4) * (ℓ s : ℝ))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_le
  have hsumR : ∑ s : Fin T, (ℓ s : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hsum
  have hdiv := (div_le_iff₀ hη0).mp (Nat.le_ceil ((6 + 8 * Real.log (16 / η)) / η))
  have hR' : ((Nat.ceil ((6 + 8 * Real.log (16 / η)) / η) : ℝ) + 1) * (T : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (constAlphabetOverhead_eq η ▸ hR)
  nlinarith [(Nat.cast_pos.mpr hT : (0 : ℝ) < (T : ℝ))]

/-! ### Parametric block-tree-code resilience and Braverman-Rao Theorem 1 -/

/-- **Parametric Section 5 pointer-jumping resilience** [BravermanRao2014, Sections 5 & 7]. -/
theorem constAlphabetBlockPJ_correct {κ γ : Type*} [Fintype κ] [DecidableEq γ] {T R : ℕ}
    {TC : TreeCode DelimSym (κ → γ)} {δ η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hR : constAlphabetOverhead η * T ≤ R) (hT : TC.HasBlockDistanceUpTo δ R)
    {D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)}
    (hD : ∀ n, Cslib.BitString.IsNearestDecoder
      (fun u => Function.uncurry (TC.encodeVec (n := n) u)) (D n))
    (ch : CausalChannel (κ → γ) (2 * R)) {E_A E_B : Finset (TreeEdge T)}
    (hAC : IsConsistent E_A) (hBC : IsConsistent E_B)
    (hAP : ∀ e ∈ E_A, e.IsAliceEdge) (hBP : ∀ e ∈ E_B, e.IsBobEdge)
    (hvLeaf : (maxVertex (E_A ∪ E_B)).IsLeaf)
    (hcor : (blockCorruptions
        ((constAlphabetBlockPJ T R TC D).toNoisyProtocol.run ch E_A E_B) : ℝ) <
      (δ * (Fintype.card κ : ℝ) / 2) * (1 - η) * (R : ℝ)) :
    ((constAlphabetBlockPJ T R TC D).toNoisyProtocol.run ch E_A E_B).aliceOut =
        maxVertex (E_A ∪ E_B) ∧
      ((constAlphabetBlockPJ T R TC D).toNoisyProtocol.run ch E_A E_B).bobOut =
        maxVertex (E_A ∪ E_B) := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · have h0 : ∀ v : TreeNode 0, v = TreeNode.root 0 := fun v =>
      TreeNode.ext ((List.eq_nil_of_length_eq_zero (Nat.le_zero.mp v.length_le)).trans
        (TreeNode.path_root 0).symm)
    exact ⟨(h0 _).trans (h0 _).symm, (h0 _).trans (h0 _).symm⟩
  have hδ : 0 ≤ δ := by_contra fun hlt => by
    have : 0 ≤ (Fintype.card κ : ℝ) * ((1 - η) * (R : ℝ)) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) (blockCorruptions
      ((constAlphabetBlockPJ T R TC D).toNoisyProtocol.run ch E_A E_B))]
  set exec := (constAlphabetBlockPJ T R TC D).toNoisyProtocol.run ch E_A E_B
  let aRecv : Fin R → κ → γ := fun s => exec.received ⟨2 * s.val, by omega⟩
  let bRecv : Fin R → κ → γ := fun s => exec.received ⟨2 * s.val + 1, by omega⟩
  let aSyms := delimPartyHistory D true E_A R bRecv
  let bSyms := delimPartyHistory D false E_B R aRecv
  set mR := min (firstMismatch (D R (Function.uncurry bRecv)) bSyms)
    (firstMismatch (D R (Function.uncurry aRecv)) aSyms)
  have hmR_ge :
      progressTime decodeDelimEdges (maxVertex (E_A ∪ E_B)) hvLeaf aSyms bSyms T ≤ mR := by
    by_contra hlt
    have hmR_le : mR ≤ R := le_trans (min_le_left _ _) (firstMismatch_le _ _)
    obtain ⟨ℓ, hcaps, hl8⟩ := delim_lemma8_stride2 hδ hT hD ch hAC hBC hAP hBP hvLeaf T le_rfl
      mR hmR_le (Or.inr (not_le.mp hlt))
    have hl4 : (δ * (Fintype.card κ : ℝ) / 2) * ((R - mR : ℕ) : ℝ) ≤
        (blockIntervalCorruptions exec mR R : ℝ) := delim_block_lemma4 hT hD ch E_A E_B le_rfl
    have hadd : blockIntervalCorruptions exec 0 mR + blockIntervalCorruptions exec mR R =
        blockCorruptions exec :=
      blockIntervalCorruptions_zero_full exec ▸ intervalCost_add _ (Nat.zero_le mR) hmR_le
    have hlt_enc := sum_delimEncLen_lt_eta_mul hη0 hη1 hTpos hR ℓ (by
      rw [← Finset.sum_fiberwise_of_maps_to (t := range 2) (g := fun s : Fin T => s.val % 2)
        fun s _ => mem_range.mpr (Nat.mod_lt _ (by decide)), Finset.sum_range_succ,
        Finset.sum_range_one]
      have := (hcaps 0 (by decide)).trans (parityCap_le_r _ hvLeaf aSyms bSyms T 0 mR le_rfl)
      have := (hcaps 1 (by decide)).trans (parityCap_le_r _ hvLeaf aSyms bSyms T 1 mR le_rfl)
      omega)
    rw [Nat.cast_sub hmR_le] at hl4
    cast_nlinarith [hl8, hl4, hadd, hcor, hlt_enc,
      (show 0 ≤ δ * (Fintype.card κ : ℝ) / 2 by positivity)]
  exact treeCodePJ_outputs_eq TC decodeDelimEdges isConsistent_decodeDelimEdges
    decodeDelimEdges_take_subset delimNextSym (fun n r => D n (Function.uncurry r)) ch
    hAP hBP hvLeaf (List.take_of_length_le List.length_ofFn.le ▸
      delim_decodeEdges_subset_own D true hAP bRecv R)
    (List.take_of_length_le List.length_ofFn.le ▸
      delim_decodeEdges_subset_own D false hBP aRecv R) hmR_ge

/-- **Parametric Section 5 deterministic protocol simulation correctness** (reused verbatim for
binary block tree codes). -/
theorem constAlphabetBlockProtocol_correct {X Y Z κ γ : Type*} [Fintype κ] [DecidableEq γ]
    (p : Protocol X Y Z) {R : ℕ} {TC : TreeCode DelimSym (κ → γ)} {δ η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hR : constAlphabetOverhead η * (2 * p.depth) ≤ R)
    (hT : TC.HasBlockDistanceUpTo δ R) {D : ∀ n, (Fin n × κ → γ) → (Fin n → DelimSym)}
    (hD : ∀ n, Cslib.BitString.IsNearestDecoder
      (fun u => Function.uncurry (TC.encodeVec (n := n) u)) (D n))
    (ch : CausalChannel (κ → γ) (2 * R)) (x : X) (y : Y)
    (hcor : (blockCorruptions
        ((constAlphabetBlockProtocol p R TC D).toNoisyProtocol.run ch x y) : ℝ) <
      (δ * (Fintype.card κ : ℝ) / 2) * (1 - η) * (R : ℝ)) :
    ((constAlphabetBlockProtocol p R TC D).toNoisyProtocol.run ch x y).aliceOut = p.run x y ∧
      ((constAlphabetBlockProtocol p R TC D).toNoisyProtocol.run ch x y).bobOut = p.run x y := by
  dsimp only [constAlphabetBlockProtocol] at hcor ⊢
  have heq := liftPJProtocol_run_eq p (constAlphabetBlockPJ (2 * p.depth) R TC D) ch x y
  have hcorP : (blockCorruptions
      ((constAlphabetBlockPJ (2 * p.depth) R TC D).toNoisyProtocol.run ch
        (aliceEdgeSet p x) (bobEdgeSet p y)) : ℝ) <
      (δ * (Fintype.card κ : ℝ) / 2) * (1 - η) * (R : ℝ) := by
    simpa only [blockCorruptions_eq, heq.1, heq.2.1] using hcor
  have hpj := constAlphabetBlockPJ_correct hη0 hη1 hR hT hD ch
    (isConsistent_aliceEdgeSet p x) (isConsistent_bobEdgeSet p y)
    (fun _ => isAliceEdge_of_mem_aliceEdgeSet) (fun _ => isBobEdge_of_mem_bobEdgeSet)
    (isLeaf_maxVertex_aliceEdgeSet_union_bobEdgeSet p x y) hcorP
  rw [heq.2.2.1, heq.2.2.2, hpj.1, hpj.2, leafOutput_maxVertex_aliceEdgeSet_union_bobEdgeSet]
  exact ⟨rfl, rfl⟩

end DelimAnalysis

/-! ### Instantiation with M2 constant-alphabet tree codes: Braverman-Rao Theorem 1 -/

section Theorem1

private theorem resilientTo_cast {X Y σ Z : Type*} [DecidableEq σ] {R₁ R₂ : ℕ}
    (h : R₁ = R₂) {P : NoisyProtocol X Y σ Z R₁} {f : X → Y → Z} {b₁ b₂ : ℕ} (hb : b₁ = b₂)
    (hres : P.ResilientTo f b₁) : (h ▸ P).ResilientTo f b₂ := by
  subst h
  subst hb
  exact hres

private def unboxUnitProtocol {X Y Z γ : Type*} {R : ℕ}
    (P : NoisyProtocol X Y (Unit → γ) Z R) : NoisyProtocol X Y γ Z R where
  speaker := P.speaker
  aliceSend t x recv := P.aliceSend t x (fun s _ => recv s) ()
  bobSend t y recv := P.bobSend t y (fun s _ => recv s) ()
  aliceOutput x recv := P.aliceOutput x (fun s _ => recv s)
  bobOutput y recv := P.bobOutput y (fun s _ => recv s)

private theorem unboxUnitProtocol_run {X Y Z γ : Type*} [DecidableEq γ] {R : ℕ}
    (P : NoisyProtocol X Y (Unit → γ) Z (2 * R)) (ch : CausalChannel γ (2 * R)) (x : X) (y : Y) :
    let chU : CausalChannel (Unit → γ) (2 * R) :=
      ⟨fun t sent _ => ch.corrupt t (fun i => sent i ())⟩
    let ex := (unboxUnitProtocol P).run ch x y
    let exU := P.run chU x y
    (∀ t, ex.sent t = exU.sent t ()) ∧ (∀ t, ex.received t = exU.received t ()) ∧
      ex.aliceOut = exU.aliceOut ∧ ex.bobOut = exU.bobOut ∧
      ex.corruptions = blockCorruptions exU := by
  intro chU ex exU
  obtain ⟨hs, hr⟩ := NoisyProtocol.run_eq_of_eq (unboxUnitProtocol P) ch x y
    (sent := fun t => exU.sent t ()) (received := fun t => exU.received t ())
    (fun t => by
      dsimp only [exU]
      rw [NoisyProtocol.run_sent_apply]
      have hsp_eq : (unboxUnitProtocol P).speaker t = P.speaker t := rfl
      by_cases hsp : P.speaker t = true
      · rw [ite_eq_left hsp, ite_eq_left (hsp_eq.trans hsp)]
        exact congrFun (congrArg (P.aliceSend t x) (funext fun _ => funext fun | () => rfl)) ()
      · rw [ite_eq_right hsp, ite_eq_right (fun h => hsp (hsp_eq.symm.trans h))]
        exact congrFun (congrArg (P.bobSend t y) (funext fun _ => funext fun | () => rfl)) ())
    (fun t => congrFun (NoisyProtocol.run_received_apply P chU x y t) ())
  refine ⟨congrFun hs, congrFun hr, ?_, ?_, ?_⟩
  · dsimp only [ex, exU]
    rw [NoisyProtocol.run_aliceOut, NoisyProtocol.run_aliceOut]
    exact congrArg (P.aliceOutput x) (funext fun j => funext fun | () => congrFun hr j.val)
  · dsimp only [ex, exU]
    rw [NoisyProtocol.run_bobOut, NoisyProtocol.run_bobOut]
    exact congrArg (P.bobOutput y) (funext fun j => funext fun | () => congrFun hr j.val)
  · rw [Execution.corruptions_eq, hammingDist, Finset.card_filter, blockCorruptions_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hammingDist, Finset.card_filter, Finset.univ_unique, Finset.sum_singleton,
      congrFun hs t, congrFun hr t]

/-- **Braverman-Rao Theorem 1: constant-alphabet `(1/4 - ε)`-resilient interactive coding**
[BravermanRao2014, Section 1.1 and Section 5, Theorem 1] (strictly implying Schulman's
constant-rate constant-resilience adversarial simulation theorem [Schulman1993], [Schulman1996]).

* **Explicit quantitative constants (bound in structural depth):** where the source states
  asymptotic `O_ε(1)` alphabet size and `O_ε(|π|)` simulation length, this theorem proves explicit
  universal constants `q ≤ 2 * 36 ^ (1 / (2 * ε)) + 2` and
  `C ≤ (6 + 8 * Real.log (8 / ε)) / ε + 4` (independent of structural depth `p.depth` and
  input/output types `X, Y, Z`), compiling every `p : Protocol X Y Z` to a
  `(2 * C * p.depth + C)`-round `NoisyProtocol` over `Fin q` (a linear round overhead bounded in
  **structural depth** `p.depth`) resilient to `Nat.floor ((1 / 4 - ε) * (2 * C * p.depth + C))`
  causal adversarial corruptions.
* **Transcript vs. leaf label (output convention):** [BravermanRao2014, Section 1.1 and Theorem 1]
  recover the transcript `π(x, y)`. Lean recovers `p.run x y`, the reached leaf's label in
  `Protocol X Y Z`. Transcript recovery follows immediately by specializing the leaf-label type `Z`
  to root-to-leaf paths (labeling each leaf of `Protocol X Y Z` with its root-to-leaf transcript).
* **Maximum actual communication `|π|` vs. structural depth `p.depth`:**
  [BravermanRao2014, Section 1.1 and Theorem 1] measure `|π|` as the maximum communication over
  actual inputs `(x, y)`. Lean measures rounds against structural tree depth `p.depth`, which may
  count branches unreachable by any input pair `(x, y)`. Accordingly, the overhead
  `2 * C * p.depth + C` is explicitly a bound in **structural depth** rather than reachable-input
  communication `|π|`.
* **Parametric instantiation:** proved by instantiating the general finite-block simulation
  `constAlphabetBlockProtocol` (over arbitrary `[Fintype κ]`) at `κ = Unit` with a 5-ary tree code
  from `exists_treeCode_constant_alphabet` and unboxing `Unit → Fin q` to `Fin q`, so the same
  constructed `NoisyProtocol` object is proved both resilient and correct (`p.run x y` at both
  parties).
* **Section 5 manuscript repairs:** incorporates the `DelimSym.pad` fix for the Section 5.1 (p. 7)
  `(R, 00)` typo and the `t(k - 1)` to `t(k - 2)` stride-2 grandparent-offset repair in Lemmas 7-8
  (`delim_lemma7_stall`, `delim_lemma8_stride2`). -/
theorem exists_constAlphabet_interactiveCoding {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (q C : ℕ), 0 < q ∧ 0 < C ∧
      (q : ℝ) ≤ 2 * (36 : ℝ) ^ (1 / (2 * ε)) + 2 ∧
      (C : ℝ) ≤ (6 + 8 * Real.log (8 / ε)) / ε + 4 ∧
      ∀ {X Y Z : Type*} (p : Protocol X Y Z),
        ∃ P : NoisyProtocol X Y (Fin q) Z (2 * C * p.depth + C),
          P.ResilientTo p.run (Nat.floor ((1 / 4 - ε) * ((2 * C * p.depth + C : ℕ) : ℝ))) := by
  let δ : ℝ := 1 - 2 * ε
  let η : ℝ := 2 * ε
  obtain ⟨q, TC, hq0, hqub, hTC⟩ :=
    exists_treeCode_constant_alphabet (α := DelimSym) (δ := δ) (by linarith) (by linarith)
  let TCU : TreeCode DelimSym (Unit → Fin q) := ⟨fun hist a _ => TC.edgeLabel hist a⟩
  have hTCU : TCU.HasBlockDistance δ := fun n u v hne => by
    have hEq : hammingDist (Function.uncurry (TCU.encodeVec u))
        (Function.uncurry (TCU.encodeVec v)) = hammingDist (TC.encodeVec u) (TC.encodeVec v) := by
      rw [hammingDist_uncurry_eq, hammingDist, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hammingDist, Finset.card_filter, Finset.univ_unique, Finset.sum_singleton]
      simp [TCU, encodeVec_apply]
    simpa [hEq, Fintype.card_unit] using hTC n u v hne
  choose D hD using fun n =>
    Cslib.BitString.exists_isNearestDecoder (fun u : Fin n → DelimSym =>
      Function.uncurry (TCU.encodeVec u))
  let M : ℕ := constAlphabetOverhead η
  refine ⟨q, 2 * M, hq0, Nat.mul_pos (by decide) (constAlphabetOverhead_pos η), ?_, ?_, ?_⟩
  · rw [DelimSym.card_delimSym] at hqub
    simpa [δ, sub_sub_cancel] using hqub
  · have hM := constAlphabetOverhead_le (η := η) (by linarith) (by linarith)
    have h16 : 16 / η = 8 / ε := by
      dsimp only [η]
      field_simp
      ring
    rw [h16] at hM
    have hmul : 2 * ((6 + 8 * Real.log (8 / ε)) / η + 2) =
        (6 + 8 * Real.log (8 / ε)) / ε + 4 := by
      dsimp only [η]
      field_simp
      ring
    cast_linarith [hM, hmul]
  · intro X Y Z p
    let R : ℕ := M * (2 * p.depth + 1)
    have hrounds : 2 * R = 2 * (2 * M) * p.depth + 2 * M := by
      dsimp only [R]
      ring
    refine ⟨hrounds ▸ unboxUnitProtocol (constAlphabetBlockProtocol p R TCU D).toNoisyProtocol,
      resilientTo_cast hrounds
        (b₁ := Nat.floor ((1 / 4 - ε) * ((2 * R : ℕ) : ℝ))) (by rw [hrounds]) ?_⟩
    intro x y ch hcor
    have hun := unboxUnitProtocol_run (constAlphabetBlockProtocol p R TCU D).toNoisyProtocol ch x y
    rw [hun.2.2.1, hun.2.2.2.1]
    have hRpos : (0 : ℝ) < (R : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (constAlphabetOverhead_pos η) (Nat.succ_pos _))
    have hcorR : (blockCorruptions
        ((constAlphabetBlockProtocol p R TCU D).toNoisyProtocol.run
          ⟨fun t sent _ => ch.corrupt t (fun i => sent i ())⟩ x y) : ℝ) ≤
        (1 / 4 - ε) * ((2 * R : ℕ) : ℝ) :=
      hun.2.2.2.2 ▸ (Nat.cast_le.mpr hcor).trans (Nat.floor_le (by positivity))
    have hstrict : (1 / 4 - ε) * ((2 * R : ℕ) : ℝ) <
        (δ * (Fintype.card Unit : ℝ) / 2) * (1 - η) * (R : ℝ) := by
      simp only [Fintype.card_unit, Nat.cast_one, mul_one, δ, η]
      cast_nlinarith [mul_pos (mul_pos hε0 hε0) hRpos]
    exact constAlphabetBlockProtocol_correct p (by linarith) (by linarith)
      (Nat.mul_le_mul_left M (Nat.le_succ _)) (hTCU.hasBlockDistanceUpTo R) hD _ x y
      (lt_of_le_of_lt hcorR hstrict)

end Theorem1

/-! ### Inline positive and negative boundary witnesses -/

-- Witness 1 (boundary `d = 0` at `ε = 1 / 8`): depth-0 constant protocol compiles with universal
-- constants `q, C > 0` to `C` rounds and succeeds under `⌊C / 8⌋` adversarial corruptions.
private example :
    ∃ (q C : ℕ), 0 < q ∧ 0 < C ∧
      ∃ P : NoisyProtocol Bool Bool (Fin q) Bool C,
        P.ResilientTo (Protocol.output true : Protocol Bool Bool Bool).run
          (Nat.floor ((1 / 8 : ℝ) * (C : ℝ))) := by
  obtain ⟨q, C, hq0, hC0, -, -, hsim⟩ :=
    exists_constAlphabet_interactiveCoding (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨P, hres⟩ := hsim (Protocol.output true : Protocol Bool Bool Bool)
  have h1 : 2 * C * (Protocol.output true : Protocol Bool Bool Bool).depth + C = C := by
    rw [show (Protocol.output true : Protocol Bool Bool Bool).depth = 0 from rfl]
    simp
  refine ⟨q, C, hq0, hC0, h1 ▸ P, resilientTo_cast h1 ?_ hres⟩
  rw [h1, show (1 / 4 - (1 / 8 : ℝ)) = 1 / 8 by norm_num]

-- Witness 2 (concrete non-vacuity at `ε = 1 / 8`, `d = 4`): universal constants `q, C` compile a
-- depth-4 protocol to `9 * C` rounds tolerating a manifestly positive budget `≥ 1` corruptions.
private example :
    let p : Protocol Bool Bool Bool :=
      .alice id (.bob id (.alice id (.bob id (.output false) (.output true)) (.output false))
        (.output false)) (.output false)
    ∃ (q C : ℕ), 0 < q ∧ 0 < C ∧
      1 ≤ Nat.floor ((1 / 8 : ℝ) * ((9 * C : ℕ) : ℝ)) ∧
      ∃ P : NoisyProtocol Bool Bool (Fin q) Bool (9 * C),
        P.ResilientTo p.run (Nat.floor ((1 / 8 : ℝ) * ((9 * C : ℕ) : ℝ))) := by
  intro p
  obtain ⟨q, C, hq0, hC0, -, -, hsim⟩ :=
    exists_constAlphabet_interactiveCoding (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨P, hres⟩ := hsim p
  have h1 : 2 * C * p.depth + C = 9 * C := by
    rw [show p.depth = 4 from rfl]
    omega
  have hbud : 1 ≤ Nat.floor ((1 / 8 : ℝ) * ((9 * C : ℕ) : ℝ)) :=
    Nat.le_floor (by
      have hC1 : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC0
      push_cast
      linarith)
  refine ⟨q, C, hq0, hC0, hbud, h1 ▸ P, resilientTo_cast h1 ?_ hres⟩
  rw [h1, show (1 / 4 - (1 / 8 : ℝ)) = 1 / 8 by norm_num]

end Cslib.Communication.InteractiveCoding
