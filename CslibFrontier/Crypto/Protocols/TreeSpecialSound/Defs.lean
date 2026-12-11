/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Round Protocols, Transcript Trees, and 1-Round `k`-Forking

Formalizes multi-round public-coin interactive protocols (`RoundSpec`, `MultiRoundProtocol`),
generic `(k_1, ..., k_μ)` transcript trees (`TranscriptTree`), standard and relaxed special
soundness predicates (`PredicateSpecialSound`, `RelaxedSpecialSound`), finite product sampling
(`sampleTuple`), and the 1-round `k`-forking lemma (`kForking_prob_ge`).

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.RoundSpec`, `.AllMsgs`, `.AllChals`,
  `.MultiRoundProtocol`: multi-round
  public-coin interactive protocol specification.
* `Cslib.Crypto.Protocols.TreeSpecialSound.TranscriptTree`, `.TranscriptTree.leafCount`,
  `.TranscriptTree.checkAccept`,
  `.TranscriptTree.AllAccept`, `.MultiRoundProtocol.ValidTree`: generic `(k_1, ..., k_μ)`
  transcript trees and verification predicates.
* `Cslib.Crypto.Protocols.TreeSpecialSound.PredicateSpecialSound`, `.RelaxedSpecialSound`:
  constructive extractor-driven
  standard and witness-or-break special soundness definitions.
* `Cslib.Crypto.Protocols.TreeSpecialSound.sampleTuple`, `.kForking`: finite tuple sampler and
  `k`-challenge 1-round
  uniform rewinding sampler.

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.TranscriptTree.leafCount_eq_prod`: leaf count equals
  `ks.prod`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.TranscriptTree.checkAccept_eq_true_iff`: equivalence
  between Boolean check and
  all-path `AllAccept`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.PredicateSpecialSound.to_relaxed`: standard special
  soundness embeds into
  relaxed special soundness.
* `Cslib.Crypto.Protocols.TreeSpecialSound.expect_excess_ge`, `.pow_ge_tangent`: heavy-row excess
  expectation and tangent
  convexity inequalities.
* `Cslib.Crypto.Protocols.TreeSpecialSound.kForking_prob_ge`: 1-round `k`-forking bound `(ε - (k -
  1) / |C|)^k`.

## References

* [T. Attema, S. Fehr, M. Klooß, *Fiat–Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], TCC 2022 (locator not verified).
* J. Bootle, A. Chiesa, P. Chaidos, C. Groth, *Efficient Zero-Knowledge Arguments for Arithmetic
  Circuits in the Discrete Log Setting* (background motivation for tree special soundness).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ## 1. Multi-Round Protocols, `TranscriptTree`, and Special Soundness -/

/-- Specification of one public-coin round: prover message type `Msg` and finite nonempty
challenge space `Chal` with decidable equality. -/
structure RoundSpec where
  /-- Prover message type emitted before the verifier challenge. -/
  Msg : Type
  /-- Verifier challenge type for this round. -/
  Chal : Type
  /-- Finiteness of the round challenge space. -/
  [chalFintype : Fintype Chal]
  /-- Nonemptiness of the round challenge space. -/
  [chalNonempty : Nonempty Chal]
  /-- Decidable equality on challenges (for distinctness and without-replacement scanning). -/
  [chalDecidableEq : DecidableEq Chal]

attribute [instance] RoundSpec.chalFintype RoundSpec.chalNonempty RoundSpec.chalDecidableEq

/-- Tuple of prover messages across a list of protocol rounds. -/
@[expose] def AllMsgs : List RoundSpec → Type
  | [] => PUnit
  | r :: rs => r.Msg × AllMsgs rs

/-- Tuple of verifier challenges across a list of protocol rounds. -/
@[expose] def AllChals : List RoundSpec → Type
  | [] => PUnit
  | r :: rs => r.Chal × AllChals rs

/-- A `μ`-round public-coin interactive protocol on instances `X`. -/
structure MultiRoundProtocol (X : Type) where
  /-- Sequence of public-coin rounds. -/
  rounds : List RoundSpec
  /-- Final prover response type after all challenges. -/
  Resp : Type
  /-- Deterministic verification predicate on `(instance, messages, challenges, response)`. -/
  verify : X → AllMsgs rounds → AllChals rounds → Resp → Bool

/-- Generic `(k_1, ..., k_μ)` transcript tree whose internal nodes store one prover message and
`k_i` distinct challenges, each branching to a subtree for the remaining rounds. -/
inductive TranscriptTree (Resp : Type) : List RoundSpec → List ℕ → Type 1 where
  /-- Leaf storing the final prover response after all rounds. -/
  | leaf (resp : Resp) : TranscriptTree Resp [] []
  /-- Internal round node with `k` pairwise-distinct challenges and child subtrees. -/
  | node {hd : RoundSpec} {tl : List RoundSpec} {k : ℕ} {rest : List ℕ}
      (msg : hd.Msg)
      (chal : Fin k → hd.Chal)
      (inj : Function.Injective chal)
      (children : Fin k → TranscriptTree Resp tl rest) :
      TranscriptTree Resp (hd :: tl) (k :: rest)

/-- Total number of leaves in a `TranscriptTree`. -/
@[expose] def TranscriptTree.leafCount {Resp : Type} :
    {rs : List RoundSpec} → {ks : List ℕ} → TranscriptTree Resp rs ks → ℕ
  | _, _, .leaf _ => 1
  | _, _, .node _ _ _ children => ∑ i, (children i).leafCount

/-- Every `(k_1, ..., k_μ)` transcript tree has exactly `∏ k_i` leaves. -/
theorem TranscriptTree.leafCount_eq_prod {Resp : Type} :
    ∀ {rs : List RoundSpec} {ks : List ℕ} (t : TranscriptTree Resp rs ks),
      t.leafCount = ks.prod
  | _, _, .leaf _ => rfl
  | _, _, .node _ _ _ children => by
    simp only [TranscriptTree.leafCount, List.prod_cons]
    have hEq : (fun i => (children i).leafCount) = fun _ => _ :=
      funext fun i => TranscriptTree.leafCount_eq_prod (children i)
    rw [hEq, Finset.sum_const, Finset.card_fin, smul_eq_mul]

/-- Computable Boolean check that every root-to-leaf path in `t` satisfies predicate `P`. -/
@[expose] def TranscriptTree.checkAccept {Resp : Type} :
    {rs : List RoundSpec} → {ks : List ℕ} →
      (AllMsgs rs → AllChals rs → Resp → Bool) → TranscriptTree Resp rs ks → Bool
  | _, _, P, .leaf resp => P PUnit.unit PUnit.unit resp
  | _, _, P, .node msg chal _ children =>
    Fin.foldl _ (fun acc i =>
      acc && (children i).checkAccept (fun ms cs r => P (msg, ms) (chal i, cs) r)) true

/-- Prop-level predicate asserting that every root-to-leaf transcript in `t` satisfies `P`. -/
@[expose] def TranscriptTree.AllAccept {Resp : Type} :
    {rs : List RoundSpec} → {ks : List ℕ} →
      (AllMsgs rs → AllChals rs → Resp → Bool) → TranscriptTree Resp rs ks → Prop
  | _, _, P, .leaf resp => P PUnit.unit PUnit.unit resp = true
  | _, _, P, .node msg chal _ children =>
    ∀ i, (children i).AllAccept (fun ms cs r => P (msg, ms) (chal i, cs) r)

private theorem fin_foldl_and_eq_true {n : ℕ} (f : Fin n → Bool) (b : Bool) :
    Fin.foldl n (fun acc i => acc && f i) b = true ↔ b = true ∧ ∀ i, f i = true := by
  induction n generalizing b with
  | zero =>
    simp only [Fin.foldl_zero, iff_self_and]
    intro _ i
    exact i.elim0
  | succ n ih =>
    rw [Fin.foldl_succ_last, Bool.and_eq_true, ih (fun i => f i.castSucc), and_assoc,
      Fin.forall_fin_succ']

/-- `TranscriptTree.checkAccept P t = true` holds iff `TranscriptTree.AllAccept P t`. -/
theorem TranscriptTree.checkAccept_eq_true_iff {Resp : Type} :
    ∀ {rs : List RoundSpec} {ks : List ℕ}
      (P : AllMsgs rs → AllChals rs → Resp → Bool) (t : TranscriptTree Resp rs ks),
      t.checkAccept P = true ↔ t.AllAccept P
  | _, _, _, .leaf _ => Iff.rfl
  | _, _, P, .node msg chal _ children => by
    simp only [TranscriptTree.checkAccept, TranscriptTree.AllAccept, fin_foldl_and_eq_true,
      true_and]
    exact forall_congr' fun i =>
      TranscriptTree.checkAccept_eq_true_iff
        (fun ms cs r => P (msg, ms) (chal i, cs) r) (children i)

/-- A `TranscriptTree` is valid for protocol `proto`, branching vector `ks`, and instance `x` when
every root-to-leaf transcript passes `proto.verify x`. -/
@[expose] def MultiRoundProtocol.ValidTree {X : Type} (proto : MultiRoundProtocol X)
    (ks : List ℕ) (x : X) (t : TranscriptTree proto.Resp proto.rounds ks) : Prop :=
  t.AllAccept (proto.verify x)

/-- Constructive `ks`-tree special soundness with explicit deterministic extractor
`extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W` returning a witness `w` for
`R x w` from any valid `(k_1, ..., k_μ)` transcript tree. -/
@[expose] def PredicateSpecialSound {X W : Type} (R : X → W → Prop)
    (proto : MultiRoundProtocol X) (ks : List ℕ)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W) : Prop :=
  ∀ (x : X) (t : TranscriptTree proto.Resp proto.rounds ks),
    proto.ValidTree ks x t → R x (extract x t)

/-- Constructive relaxed `ks`-tree special soundness with explicit extractor
`extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad`: every valid tree
yields either an explicit witness `w` for `R x w` (`.inl w`) or an explicit computational break /
binding collision `b` for `B x b` (`.inr b`), avoiding vacuous existential claims on compressing
commitments. -/
@[expose] def RelaxedSpecialSound {X W Bad : Type} (R : X → W → Prop) (B : X → Bad → Prop)
    (proto : MultiRoundProtocol X) (ks : List ℕ)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad) : Prop :=
  ∀ (x : X) (t : TranscriptTree proto.Resp proto.rounds ks),
    proto.ValidTree ks x t →
      match extract x t with
      | .inl w => R x w
      | .inr b => B x b

/-- Standard constructive special soundness embeds into relaxed special soundness via `Sum.inl`. -/
theorem PredicateSpecialSound.to_relaxed {X W Bad : Type} {R : X → W → Prop} (B : X → Bad → Prop)
    {proto : MultiRoundProtocol X} {ks : List ℕ}
    {extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W}
    (h : PredicateSpecialSound R proto ks extract) :
    RelaxedSpecialSound R B proto ks (fun x t => .inl (extract x t)) :=
  fun x t ht => h x t ht

/-! ## 2. 1-Round `k`-out-of-`N` Heavy-Row Excess and Jensen `k`-Forking Lemmas -/

/-- Excess-mass expectation lower bound: for any score `p : S → ℝ` and threshold `κ : ℝ`,
`E_s[max 0 (p s - κ)] ≥ E_s[p s] - κ`. -/
theorem expect_excess_ge {S : Type*} (first : PMF S) {p : S → ℝ}
    (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∀ s, p s ≤ 1) (κ : ℝ) :
    ∑' s, (first s).toReal * p s - κ ≤ ∑' s, (first s).toReal * max 0 (p s - κ) := by
  have hm := Probability.PMF.summable_toReal first
  have hps : Summable fun s => (first s).toReal * p s :=
    hm.of_nonneg_of_le (fun s => mul_nonneg ENNReal.toReal_nonneg (hp0 s))
      fun s => mul_le_of_le_one_right ENNReal.toReal_nonneg (hp1 s)
  have hsub : Summable fun s => (first s).toReal * (p s - κ) := by
    simp only [mul_sub]
    exact hps.sub (hm.mul_right κ)
  have hκs : Summable fun s => (first s).toReal * max 0 (p s - κ) := by
    refine hm.mul_right (max 0 (1 - κ)) |>.of_nonneg_of_le
      (fun s => mul_nonneg ENNReal.toReal_nonneg (le_max_left _ _)) fun s => ?_
    exact mul_le_mul_of_nonneg_left (max_le (le_max_left _ _)
      (le_trans (sub_le_sub_right (hp1 s) κ) (le_max_right _ _))) ENNReal.toReal_nonneg
  have hmono := Probability.PMF.tsum_toReal_mul_mono_support first hsub hκs
    (fun s _ => le_max_right _ _)
  simp only [mul_sub] at hmono
  rw [hps.tsum_sub (hm.mul_right κ), tsum_mul_right, Probability.PMF.tsum_toReal, one_mul] at hmono
  exact hmono

/-- Elementary tangent inequality `y^k + k * y^(k - 1) * (x - y) ≤ x^k` for `x, y ≥ 0`. -/
theorem pow_ge_tangent (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ^ k + (k : ℝ) * y ^ (k - 1) * (x - y) ≤ x ^ k := by
  cases k with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ m =>
    have hdiff : (m + 1 : ℝ) * y ^ m * (x - y) ≤ x ^ (m + 1) - y ^ (m + 1) := by
      induction m with
      | zero => simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, pow_one, le_refl]
      | succ m ih =>
        have h1 : x * ((m + 1 : ℝ) * y ^ m * (x - y)) ≤ x * (x ^ (m + 1) - y ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left ih hx
        have hstep : (0 : ℝ) ≤ (m + 1 : ℝ) * y ^ m * (x - y) ^ 2 := by positivity
        calc (↑(m + 1) + 1 : ℝ) * y ^ (m + 1) * (x - y)
            ≤ (↑(m + 1) + 1 : ℝ) * y ^ (m + 1) * (x - y) + (m + 1 : ℝ) * y ^ m * (x - y) ^ 2 :=
              le_add_of_nonneg_right hstep
          _ = x * ((m + 1 : ℝ) * y ^ m * (x - y)) + (x - y) * y ^ (m + 1) := by
              push_cast
              ring
          _ ≤ x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1) := by linarith
          _ = x ^ (m + 2) - y ^ (m + 2) := by ring
    simp only [Nat.add_sub_cancel]
    cast_linarith

/-- Finite-length independent PMF product over `Fin n → β` without requiring `[Finite β]`. -/
@[expose] noncomputable def sampleTuple {β : Type*} :
    (n : ℕ) → (Fin n → PMF β) → PMF (Fin n → β)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, p => do
    let head ← p 0
    let tail ← sampleTuple n fun i => p i.succ
    return Fin.cons head tail

/-- Tuple outcomes in the support of `sampleTuple` are coordinatewise support elements. -/
theorem mem_support_sampleTuple_iff {β : Type*} :
    ∀ (n : ℕ) (p : Fin n → PMF β) (f : Fin n → β),
      f ∈ (sampleTuple n p).support ↔ ∀ i, f i ∈ (p i).support
  | 0, _, f => by
    simp only [sampleTuple, PMF.mem_support_pure_iff]
    constructor
    · intro _ i; exact i.elim0
    · intro _; exact funext fun i => i.elim0
  | n + 1, p, f => by
    simp only [sampleTuple, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    constructor
    · rintro ⟨h, hh, t, ht, hEq⟩
      rw [mem_support_sampleTuple_iff n _ t] at ht
      subst hEq
      intro i
      refine Fin.cases hh (fun j => ht j) i
    · intro hf
      refine ⟨f 0, hf 0, Fin.tail f, (mem_support_sampleTuple_iff n _ _).mpr fun j => hf j.succ, ?_⟩
      exact (Fin.cons_self_tail f).symm

/-- Pointwise mapping commutes with `sampleTuple`. -/
theorem sampleTuple_map {β γ : Type*} :
    ∀ (n : ℕ) (p : Fin n → PMF β) (g : β → γ),
      (sampleTuple n p).map (fun f i => g (f i)) = sampleTuple n fun i => (p i).map g
  | 0, _, _ => by
    simp only [sampleTuple, PMF.pure_map]
    congr 1
    exact funext fun i : Fin 0 => i.elim0
  | n + 1, p, g => by
    simp only [sampleTuple, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
    congr 1
    funext h
    rw [← sampleTuple_map n (fun i => p i.succ) g, PMF.bind_map]
    simp only [Function.comp_def]
    congr 1
    funext t
    congr 1
    exact funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- Probability that an independent `Bool` tuple under `sampleTuple` is all `true`. -/
theorem sampleTuple_all_true_toReal :
    ∀ (n : ℕ) (p : Fin n → PMF Bool),
      ((sampleTuple n p) fun _ => true).toReal = ∏ i : Fin n, (p i true).toReal
  | 0, _ => by
    have hconst : (fun _ : Fin 0 => true) = Fin.elim0 := funext fun i => i.elim0
    rw [sampleTuple, hconst, PMF.pure_apply_self, ENNReal.toReal_one, Finset.univ_eq_empty,
      Finset.prod_empty]
  | n + 1, p => by
    simp only [sampleTuple, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      PMF.bind_apply]
    rw [tsum_eq_single true]
    · rw [tsum_eq_single (fun _ : Fin n => true)]
      · have htrue : Fin.cons true (fun _ : Fin n => true) = fun _ : Fin (n + 1) => true :=
          funext fun i => Fin.cases rfl (fun _ => rfl) i
        rw [htrue, PMF.pure_apply_self, mul_one, ENNReal.toReal_mul,
          sampleTuple_all_true_toReal n _, Fin.prod_univ_succ]
      · intro w hw
        have hne : Fin.cons true w ≠ fun _ : Fin (n + 1) => true := fun hEq =>
          hw (funext fun j => by simpa only [Fin.cons_succ] using congrFun hEq j.succ)
        have h0 : (PMF.pure (Fin.cons true w)) (fun _ : Fin (n + 1) => true) = 0 := by
          simp only [PMF.pure_apply, ite_eq_right_iff]
          intro hEq
          exact absurd hEq.symm hne
        rw [h0, mul_zero]
    · intro b hb
      have hne : ∀ w : Fin n → Bool, Fin.cons b w ≠ fun _ => true := fun w hEq =>
        hb (by simpa only [Fin.cons_zero] using congrFun hEq 0)
      have h0 : (∑' i : Fin n → Bool, (sampleTuple n fun i => p i.succ) i *
          PMF.pure (Fin.cons b i) fun x => true) = 0 :=
        tsum_eq_zero_iff.mpr fun w => by
          have hz : (PMF.pure (Fin.cons b w)) (fun _ : Fin (n + 1) => true) = 0 := by
            simp only [PMF.pure_apply, ite_eq_right_iff]
            intro hEq
            exact absurd hEq.symm (hne w)
          rw [hz, mul_zero]
      rw [h0, mul_zero]

/-- 1-round `k`-forking experiment: sample first-round coins/state `s ← first`, `k` uniform
challenges `cs : Fin k → C`, and independent answers `answer s (cs i)`, succeeding when all
challenges are pairwise distinct and all answers return `some`. -/
@[expose] noncomputable def kForking {S C α : Type} [Fintype C] [Nonempty C]
    (k : ℕ) (first : PMF S) (answer : S → C → PMF (Option α)) :
    PMF (Option (S × (Fin k → C) × (Fin k → α))) := do
  let s ← first
  let cs ← PMF.uniformOfFintype (Fin k → C)
  let outs ← sampleTuple k fun i => answer s (cs i)
  return
    letI := Classical.decEq C
    if h : Function.Injective cs ∧ ∀ i, (outs i).isSome then
      some (s, cs, fun i => (outs i).get (h.2 i))
    else
      none

/-- A successful `kForking` sample comes from support elements with injective challenges. -/
theorem mem_support_kForking {S C α : Type} [Fintype C] [Nonempty C] {k : ℕ}
    {first : PMF S} {answer : S → C → PMF (Option α)}
    {s : S} {cs : Fin k → C} {vals : Fin k → α}
    (hmem : some (s, cs, vals) ∈ (kForking k first answer).support) :
    s ∈ first.support ∧ Function.Injective cs ∧ ∀ i, some (vals i) ∈ (answer s (cs i)).support := by
  classical
  unfold kForking at hmem
  supp_cases hmem with ⟨s', hs', cs', outs, houts, hEq⟩
  rw [mem_support_sampleTuple_iff] at houts
  split_ifs at hEq with hcond
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl, rfl⟩
  refine ⟨hs', hcond.1, fun i => ?_⟩
  simpa only [Option.some_get] using houts i

private noncomputable def injProdSum {C : Type*} [Fintype C] [DecidableEq C]
    (q : C → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => ∑ cs : Fin (m + 1) → C, if Function.Injective cs then ∏ i, q (cs i) else 0

private theorem function_injective_cons_iff {C : Type*} [Fintype C] [DecidableEq C]
    {m : ℕ} {cs : Fin (m + 1) → C} (hinj : Function.Injective cs) (c : C) :
    Function.Injective (Fin.cons c cs) ↔ c ∈ Finset.univ \ Finset.univ.image cs := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
  constructor
  · intro hcons i hEq
    have h0 := @hcons 0 i.succ (by simp only [Fin.cons_zero, Fin.cons_succ, hEq])
    exact Fin.succ_ne_zero i h0.symm
  · intro hc i j hEq
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rfl
    · simp only [Fin.cons_zero, Fin.cons_succ] at hEq
      exact False.elim (hc j' hEq.symm)
    · simp only [Fin.cons_zero, Fin.cons_succ] at hEq
      exact False.elim (hc i' hEq)
    · exact congrArg Fin.succ (hinj (by simpa only [Fin.cons_succ] using hEq))

private theorem injProdSum_tail_ge {C : Type*} [Fintype C] [DecidableEq C]
    {m : ℕ} {q : C → ℝ} (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∀ c, q c ≤ 1)
    {cs : Fin (m + 1) → C} (hinj : Function.Injective cs) :
    max 0 ((∑ c : C, q c) - ((m + 1 : ℕ) : ℝ)) ≤
      ∑ c ∈ Finset.univ \ Finset.univ.image cs, q c := by
  apply max_le
  · exact Finset.sum_nonneg fun c _ => hq0 c
  · have hsub := Finset.sum_sdiff (s₁ := Finset.univ.image cs) (s₂ := Finset.univ) (f := q)
      (Finset.subset_univ _)
    have hcard : (Finset.univ.image cs).card = m + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have himg_le : ∑ c ∈ Finset.univ.image cs, q c ≤ ((m + 1 : ℕ) : ℝ) := by
      calc ∑ c ∈ Finset.univ.image cs, q c ≤ ∑ _ ∈ Finset.univ.image cs, (1 : ℝ) :=
            Finset.sum_le_sum fun c _ => hq1 c
        _ = (Finset.univ.image cs).card := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ((m + 1 : ℕ) : ℝ) := by norm_cast
    linarith

private theorem injProdSum_succ_ge {C : Type*} [Fintype C] [DecidableEq C]
    {q : C → ℝ} (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∀ c, q c ≤ 1) (m : ℕ) :
    max 0 ((∑ c : C, q c) - (m : ℝ)) * injProdSum q m ≤ injProdSum q (m + 1) := by
  cases m with
  | zero =>
    simp only [injProdSum, Nat.cast_zero, sub_zero, mul_one]
    rw [max_eq_right (Finset.sum_nonneg fun c _ => hq0 c)]
    let e : (Fin 1 → C) ≃ C :=
      { toFun := fun f => f 0
        invFun := fun c _ => c
        left_inv := fun f => funext fun i => by rw [Fin.eq_zero i]
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_le_sum fun c _ => ?_
    have hinj : Function.Injective (fun _ : Fin 1 => c) := fun i j _ => Subsingleton.elim i j
    change q c ≤ if Function.Injective (fun _ : Fin 1 => c) then ∏ i : Fin 1, q c else 0
    simp only [hinj, ↓reduceIte, Fin.prod_univ_succ, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, le_refl]
  | succ m =>
    simp only [injProdSum]
    let e : (Fin (m + 2) → C) ≃ C × (Fin (m + 1) → C) :=
      { toFun := fun f => (f 0, Fin.tail f)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => Fin.cons_self_tail f
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun cs _ => ?_
    have he : ∀ c' : C, e.symm (c', cs) = Fin.cons c' cs := fun _ => rfl
    by_cases hinj : Function.Injective cs
    · simp only [hinj, ↓reduceIte]
      let img := Finset.univ.image cs
      have hsplit : ∑ c : C, (if Function.Injective (e.symm (c, cs)) then
          ∏ i : Fin (m + 2), q (e.symm (c, cs) i) else 0) =
          (∏ i : Fin (m + 1), q (cs i)) * ∑ c ∈ Finset.univ \ img, q c := by
        simp_rw [he]
        trans ∑ c ∈ Finset.univ \ img, q c * ∏ i : Fin (m + 1), q (cs i)
        · rw [← Finset.sum_subset (s₁ := Finset.univ \ img) (Finset.subset_univ _)]
          · refine Finset.sum_congr rfl fun c hc => ?_
            simp only [(function_injective_cons_iff hinj c).mpr hc, ↓reduceIte,
              Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          · intro c _ hnc
            simp only [mt (function_injective_cons_iff hinj c).mp hnc, ↓reduceIte]
        · rw [← Finset.sum_mul, mul_comm]
      rw [hsplit, mul_comm]
      exact mul_le_mul_of_nonneg_left (injProdSum_tail_ge hq0 hq1 hinj)
        (Finset.prod_nonneg fun i _ => hq0 (cs i))
    · simp only [hinj, ↓reduceIte, mul_zero]
      refine Finset.sum_nonneg fun c _ => ?_
      have hninj : ¬ Function.Injective (Fin.cons c cs) := fun hcons =>
        hinj fun i j hEq => Fin.succ_inj.mp (@hcons i.succ j.succ
          (by simpa only [Fin.cons_succ] using hEq))
      simp only [he c, hninj, ↓reduceIte, le_refl]

private theorem injProdSum_ge_pow {C : Type*} [Fintype C] [DecidableEq C]
    {q : C → ℝ} (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∀ c, q c ≤ 1) :
    ∀ k : ℕ, max 0 ((∑ c : C, q c) - ((k - 1 : ℕ) : ℝ)) ^ k ≤ injProdSum q k
  | 0 => by simp only [injProdSum, pow_zero, le_refl]
  | k + 1 => by
    suffices h : ∀ m ≤ k + 1,
        max 0 ((∑ c : C, q c) - (k : ℝ)) ^ m ≤ injProdSum q m by
      simpa only [Nat.add_sub_cancel] using h (k + 1) le_rfl
    intro m hm
    induction m with
    | zero => simp only [injProdSum, pow_zero, le_refl]
    | succ m ih =>
      have hm_le : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ hm)
      have hfac : max 0 ((∑ c : C, q c) - (k : ℝ)) ≤ max 0 ((∑ c : C, q c) - (m : ℝ)) :=
        max_le_max_left 0 (sub_le_sub_left hm_le _)
      have hbase0 : 0 ≤ max 0 ((∑ c : C, q c) - (k : ℝ)) := le_max_left _ _
      calc max 0 ((∑ c : C, q c) - (k : ℝ)) ^ (m + 1)
          = max 0 ((∑ c : C, q c) - (k : ℝ)) * max 0 ((∑ c : C, q c) - (k : ℝ)) ^ m := by ring
        _ ≤ max 0 ((∑ c : C, q c) - (m : ℝ)) * injProdSum q m :=
            mul_le_mul hfac (ih (Nat.le_of_succ_le hm)) (by positivity) (le_max_left _ _)
        _ ≤ injProdSum q (m + 1) := injProdSum_succ_ge hq0 hq1 m

private theorem injProdSum_nonneg {C : Type*} [Fintype C] [DecidableEq C]
    {q : C → ℝ} (hq0 : ∀ c, 0 ≤ q c) (k : ℕ) : 0 ≤ injProdSum q k := by
  cases k with
  | zero => simp only [injProdSum, zero_le_one]
  | succ k' =>
    refine Finset.sum_nonneg fun cs _ => ?_
    split_ifs
    · exact Finset.prod_nonneg fun i _ => hq0 (cs i)
    · exact le_rfl

private theorem fin_prod_le_one {n : ℕ} {f : Fin n → ℝ}
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : ∏ i, f i ≤ 1 := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty, le_refl]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have hp0 : 0 ≤ ∏ i : Fin n, f i.succ := Finset.prod_nonneg fun i _ => h0 _
    nlinarith [h0 0, h1 0, ih (fun i => h0 i.succ) (fun i => h1 i.succ)]

private theorem injProdSum_le_pow {C : Type*} [Fintype C] [DecidableEq C]
    {q : C → ℝ} (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∀ c, q c ≤ 1) (k : ℕ) :
    injProdSum q k ≤ (Fintype.card C : ℝ) ^ k := by
  cases k with
  | zero => simp only [injProdSum, pow_zero, le_refl]
  | succ k' =>
    calc injProdSum q (k' + 1)
        ≤ ∑ _ : Fin (k' + 1) → C, (1 : ℝ) := by
          refine Finset.sum_le_sum fun cs _ => ?_
          split_ifs
          · exact fin_prod_le_one (fun i => hq0 (cs i)) (fun i => hq1 (cs i))
          · exact zero_le_one
      _ = (Fintype.card C : ℝ) ^ (k' + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow]

private theorem interactive_oneRound_acc_eq {S C α : Type} [Fintype C] [Nonempty C]
    (first : PMF S) (answer : S → C → PMF (Option α)) :
    ((do
        let s ← first
        let c ← PMF.uniformOfFintype C
        let r ← answer s c
        return r.isSome : PMF Bool) true).toReal =
      ∑' s, (first s).toReal *
        ((∑ c : C, ((answer s c).map Option.isSome true).toReal) / Fintype.card C) := by
  have hbind : (do
      let s ← first
      let c ← PMF.uniformOfFintype C
      let r ← answer s c
      return r.isSome : PMF Bool) =
      first.bind fun s => (PMF.uniformOfFintype C).bind fun c =>
        (answer s c).map Option.isSome := by
    simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
    rfl
  rw [hbind, PMF.bind_apply, ENNReal.tsum_toReal_eq (fun s =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine tsum_congr fun s => ?_
  rw [ENNReal.toReal_mul, Probability.PMF.toReal_uniformOfFintype_bind_apply,
    Fintype.expect_eq_sum_div_card]

open Classical in
private theorem kForking_inner_term_eq {S C α : Type} [Fintype C] [Nonempty C]
    (k : ℕ) (answer : S → C → PMF (Option α)) (s : S) (cs : Fin k → C) :
    (((PMF.uniformOfFintype (Fin k → C)) cs).toReal *
      (((sampleTuple k fun i => answer s (cs i)).map fun outs =>
        Option.isSome (if h : Function.Injective cs ∧ ∀ i, (outs i).isSome then
          some (s, cs, fun i => (outs i).get (h.2 i)) else none)) true).toReal) =
    (if Function.Injective cs then
      ∏ i : Fin k, ((answer s (cs i)).map Option.isSome true).toReal else 0) /
      (Fintype.card C : ℝ) ^ k := by
  have hcard : (Fintype.card (Fin k → C) : ℝ) = (Fintype.card C : ℝ) ^ k := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard, inv_mul_eq_div]
  congr 1
  by_cases hinj : Function.Injective cs
  · rw [ite_eq_left_iff.mpr fun h => absurd hinj h]
    have hmap_fn : (fun outs : Fin k → Option α =>
        Option.isSome (if h : Function.Injective cs ∧ ∀ i, (outs i).isSome then
          some (s, cs, fun i => (outs i).get (h.2 i)) else none)) =
        (fun b : Fin k → Bool => decide (∀ i, b i = true)) ∘ (fun outs i => (outs i).isSome) := by
      funext outs
      simp only [Function.comp_def, hinj, true_and]
      split_ifs with h
      · rw [Option.isSome_some, decide_eq_true_eq.mpr h]
      · rw [Option.isSome_none, decide_eq_false_iff_not.mpr h]
    rw [hmap_fn, ← PMF.map_comp, sampleTuple_map]
    have hbool : (((sampleTuple k fun i => (answer s (cs i)).map Option.isSome).map
        fun b : Fin k → Bool => decide (∀ i, b i = true)) true).toReal =
        ((sampleTuple k fun i => (answer s (cs i)).map Option.isSome) fun _ => true).toReal := by
      rw [PMF.map_apply]
      congr 1
      rw [tsum_eq_single (fun _ => true)]
      · simp only [implies_true, decide_true, ↓reduceIte]
      · intro b hb
        have hnex : ¬ ∀ i, b i = true := fun h => hb (funext h)
        simp only [decide_eq_false_iff_not.mpr hnex, Bool.true_eq_false, ↓reduceIte]
    rw [hbool, sampleTuple_all_true_toReal]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hinj]
    have hfalse : (fun outs : Fin k → Option α =>
        Option.isSome (if h : Function.Injective cs ∧ ∀ i, (outs i).isSome then
          some (s, cs, fun i => (outs i).get (h.2 i)) else none)) = fun _ => false := by
      funext outs; simp only [hinj, false_and, ↓reduceDIte, Option.isSome_none]
    have hzero : ((sampleTuple k fun i => answer s (cs i)).map (fun _ => false)) true = 0 := by
      rw [PMF.map_apply]
      simp only [Bool.true_eq_false, ↓reduceIte, tsum_zero]
    rw [hfalse, hzero, ENNReal.toReal_zero]

open Classical in
private theorem kForking_succ_eq_sum {S C α : Type} [Fintype C] [Nonempty C]
    (k : ℕ) (first : PMF S) (answer : S → C → PMF (Option α)) :
    ((kForking k first answer).map Option.isSome true).toReal =
      ∑' s, (first s).toReal *
        (injProdSum (fun c => ((answer s c).map Option.isSome true).toReal) k /
          (Fintype.card C : ℝ) ^ k) := by
  simp only [kForking, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    PMF.map_bind]
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun s =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine tsum_congr fun s => ?_
  rw [ENNReal.toReal_mul]
  congr 1
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun cs _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul, PMF.pure_map]
  have hBindMap : ∀ (p : PMF (Fin k → Option α)) (f : (Fin k → Option α) → Bool),
      (p.bind fun a => PMF.pure (f a)) = p.map f := fun p f => (PMF.bind_pure_comp f p).symm
  simp_rw [hBindMap]
  change (∑ cs : Fin k → C, ((PMF.uniformOfFintype (Fin k → C)) cs).toReal *
      (((sampleTuple k fun i => answer s (cs i)).map fun outs =>
        Option.isSome (if h : Function.Injective cs ∧ ∀ i, (outs i).isSome then
          some (s, cs, fun i => (outs i).get (h.2 i)) else none)) true).toReal) = _
  simp_rw [kForking_inner_term_eq k answer s, ← Finset.sum_div]
  cases k with
  | zero =>
    have hinj0 : Function.Injective (Fin.elim0 : Fin 0 → C) := fun i => i.elim0
    have huniq : Finset.univ = ({Fin.elim0} : Finset (Fin 0 → C)) := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i => i.elim0
    simp only [injProdSum, huniq, Finset.sum_singleton, hinj0, ↓reduceIte, Finset.univ_eq_empty,
      Finset.prod_empty, pow_zero, div_one]
  | succ _ => rfl

private theorem kForking_tan_sum_bound {S : Type} (first : PMF S) (k : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    {g : S → ℝ} (hg0 : ∀ s, 0 ≤ g s) (hg1 : ∀ s, g s ≤ 1)
    (hEx : y ≤ ∑' s, (first s).toReal * g s) :
    y ^ k ≤ ∑' s, (first s).toReal * (g s) ^ k := by
  have hm := Probability.PMF.summable_toReal first
  have hg_sum : Summable fun s => (first s).toReal * g s :=
    hm.mul_right 1 |>.of_nonneg_of_le (fun s => mul_nonneg ENNReal.toReal_nonneg (hg0 s))
      fun s => mul_le_mul_of_nonneg_left (hg1 s) ENNReal.toReal_nonneg
  have hgk_sum : Summable fun s => (first s).toReal * (g s) ^ k :=
    hm.mul_right 1 |>.of_nonneg_of_le
      (fun s => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hg0 s) _))
      fun s => mul_le_mul_of_nonneg_left (pow_le_one₀ (hg0 s) (hg1 s)) ENNReal.toReal_nonneg
  have hrew : (fun s => (first s).toReal * (y ^ k + (k : ℝ) * y ^ (k - 1) * (g s - y))) =
      fun s => (first s).toReal * (y ^ k - (k : ℝ) * y ^ (k - 1) * y) +
        ((k : ℝ) * y ^ (k - 1)) * ((first s).toReal * g s) := by funext s; ring
  have htan_sum : Summable fun s =>
      (first s).toReal * (y ^ k + (k : ℝ) * y ^ (k - 1) * (g s - y)) := by
    rw [hrew]; exact (hm.mul_right _).add (hg_sum.mul_left _)
  calc y ^ k
      ≤ y ^ k + (k : ℝ) * y ^ (k - 1) * ((∑' s, (first s).toReal * g s) - y) := by
        have hpos : 0 ≤ (k : ℝ) * y ^ (k - 1) * ((∑' s, (first s).toReal * g s) - y) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hEx)
        linarith
    _ = ∑' s, (first s).toReal * (y ^ k + (k : ℝ) * y ^ (k - 1) * (g s - y)) := by
        rw [hrew, (hm.mul_right _).tsum_add (hg_sum.mul_left _), tsum_mul_right, tsum_mul_left,
          Probability.PMF.tsum_toReal, one_mul]
        ring
    _ ≤ ∑' s, (first s).toReal * (g s) ^ k :=
        Probability.PMF.tsum_toReal_mul_mono_support first htan_sum hgk_sum fun s _ =>
          pow_ge_tangent k (hg0 s) hy0

/-- **1-round `k`-forking lemma** (Jensen convexity over arbitrary first-stage `PMF S`):
if `1`-round single-run acceptance probability is `ε`, then `kForking` outputs `k` distinct
accepting challenges with probability at least `(ε - (k - 1) / |C|) ^ k` whenever
`ε ≥ (k - 1) / |C|`. -/
theorem kForking_prob_ge {S C α : Type} [Fintype C] [Nonempty C]
    (k : ℕ) (first : PMF S) (answer : S → C → PMF (Option α)) {ε : ℝ}
    (hκ : ((k - 1 : ℕ) : ℝ) / Fintype.card C ≤ ε)
    (hAcc : ε ≤ ((do
      let s ← first
      let c ← PMF.uniformOfFintype C
      let r ← answer s c
      return r.isSome : PMF Bool) true).toReal) :
    (ε - ((k - 1 : ℕ) : ℝ) / Fintype.card C) ^ k ≤
      ((kForking k first answer).map Option.isSome true).toReal := by
  classical
  let N : ℝ := Fintype.card C
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let q : S → C → ℝ := fun s c => ((answer s c).map Option.isSome true).toReal
  have hq0 : ∀ s c, 0 ≤ q s c := fun _ _ => ENNReal.toReal_nonneg
  have hq1 : ∀ s c, q s c ≤ 1 := fun _ _ => Probability.PMF.toReal_apply_le_one _ _
  let qAvg : S → ℝ := fun s => (∑ c : C, q s c) / N
  have hqAvg0 : ∀ s, 0 ≤ qAvg s := fun s =>
    div_nonneg (Finset.sum_nonneg fun c _ => hq0 s c) hNpos.le
  have hqAvg1 : ∀ s, qAvg s ≤ 1 := fun s => by
    rw [div_le_one hNpos]
    calc ∑ c : C, q s c ≤ ∑ _ : C, (1 : ℝ) := Finset.sum_le_sum fun c _ => hq1 s c
      _ = N := by simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  let κ : ℝ := ((k - 1 : ℕ) : ℝ) / N
  let g : S → ℝ := fun s => max 0 (qAvg s - κ)
  have hEx : ε - κ ≤ ∑' s, (first s).toReal * g s := by
    have hex := expect_excess_ge first hqAvg0 hqAvg1 κ
    rw [← interactive_oneRound_acc_eq first answer] at hex
    exact (sub_le_sub_right hAcc κ).trans hex
  have hg1 : ∀ s, g s ≤ 1 := fun s =>
    max_le (by norm_num) (by linarith [hqAvg1 s, div_nonneg (Nat.cast_nonneg (k - 1)) hNpos.le])
  have hm := Probability.PMF.summable_toReal first
  have hgk_sum : Summable fun s => (first s).toReal * (g s) ^ k :=
    hm.mul_right 1 |>.of_nonneg_of_le
      (fun s => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (le_max_left _ _) _))
      fun s => mul_le_mul_of_nonneg_left (pow_le_one₀ (le_max_left _ _) (hg1 s))
        ENNReal.toReal_nonneg
  have hfork_sum : Summable fun s => (first s).toReal * (injProdSum (q s) k / N ^ k) :=
    (hm.mul_right 1).of_nonneg_of_le
      (fun s => mul_nonneg ENNReal.toReal_nonneg
        (div_nonneg (injProdSum_nonneg (hq0 s) k) (pow_nonneg hNpos.le _)))
      fun s => mul_le_mul_of_nonneg_left
        ((div_le_one (pow_pos hNpos _)).mpr (injProdSum_le_pow (hq0 s) (hq1 s) k))
        ENNReal.toReal_nonneg
  have hpt : ∀ s, (g s) ^ k ≤ injProdSum (q s) k / N ^ k := fun s => by
    have hgN : g s = max 0 ((∑ c : C, q s c) - ((k - 1 : ℕ) : ℝ)) / N := by
      simp only [g, qAvg, κ]; rw [← sub_div]
      by_cases h0 : 0 ≤ (∑ c : C, q s c) - ((k - 1 : ℕ) : ℝ)
      · rw [max_eq_right h0, max_eq_right (div_nonneg h0 hNpos.le)]
      · have hle := le_of_not_ge h0
        rw [max_eq_left hle, max_eq_left (div_nonpos_of_nonpos_of_nonneg hle hNpos.le), zero_div]
    rw [hgN, div_pow]
    exact div_le_div_of_nonneg_right (injProdSum_ge_pow (hq0 s) (hq1 s) k)
      (pow_nonneg hNpos.le _)
  calc (ε - κ) ^ k
      ≤ ∑' s, (first s).toReal * (g s) ^ k :=
        kForking_tan_sum_bound first k (sub_nonneg.mpr hκ) (fun _ => le_max_left _ _) hg1 hEx
    _ ≤ ∑' s, (first s).toReal * (injProdSum (q s) k / N ^ k) :=
        Probability.PMF.tsum_toReal_mul_mono_support first hgk_sum hfork_sum fun s _ => hpt s
    _ = ((kForking k first answer).map Option.isSome true).toReal :=
        (kForking_succ_eq_sum k first answer).symm

end Cslib.Crypto.Protocols.TreeSpecialSound
