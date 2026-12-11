/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive-Round Range-Union Compression Barrier

Formalizes transcript consistency, finite-product live-set sampling over `BitString n → Fin D`,
and the core live-set range-union compression theorem (`exists_liveSet_rangeUnion_card_le`)
following [Korten2026Stretch].

## Main definitions

* `Cslib.Complexity.RangeAvoidance.rangeUnionOverLiveSet`: union of `H.rangeSet G` over all
  oracles `G` agreeing with `G₀` outside a live set `P`.
* `Cslib.Complexity.RangeAvoidance.stretchOverhead`, `stretchBound`: depth-overhead constant
  `s(d) = ⌈log₂(4 d + 1)⌉ + 3` and effective output-length bound
  `(m + s(d) + 1) * (N / n') ^ d`.

## Main results

* `Cslib.Complexity.RangeAvoidance.mem_rangeUnionOverLiveSet`: membership characterization of
  `rangeUnionOverLiveSet`.
* `Cslib.Complexity.RangeAvoidance.lt_of_sixteen_mul_pow_le`: strict width bound `n' < n` from
  `16 * max A n * q * 2 ^ n' ≤ 2 ^ n`.
* `Cslib.Complexity.RangeAvoidance.exists_liveSet_rangeUnion_card_le`: existence of a live set `P`
  of size `≥ T` whose range union across all completions agreeing with `G₀` outside `P` has size
  at most `2 ^ (stretchBound m d N n' - 2)`.

## References

* [O. Korten, *Tight Depth Lower Bounds for Stretch Amplification*][Korten2026Stretch]
-/

public section

namespace Cslib.Complexity.RangeAvoidance

open Cslib Finset

@[instance_reducible]
private def fintypeRoundTranscript (m q N : ℕ) :
    ∀ r : ℕ, Fintype (RoundTranscript m q N r)
  | 0 => inferInstanceAs (Fintype (BitString m))
  | r + 1 =>
    let _ : Fintype (RoundTranscript m q N r) := fintypeRoundTranscript m q N r
    inferInstanceAs (Fintype (RoundTranscript m q N r × AnswerBatch q N))

private instance instFintypeRoundTranscript (m q N r : ℕ) :
    Fintype (RoundTranscript m q N r) :=
  fintypeRoundTranscript m q N r

namespace StretchOracleCircuit

variable {n N m M d q : ℕ}

/-- Set of all oracle inputs queried during rounds `0, ..., r - 1` along transcript `σ`. -/
private def prevQueries (H : StretchOracleCircuit n N m M d q) :
    ∀ (r : ℕ), r ≤ d → RoundTranscript m q N r → Finset (BitString n)
  | 0, _, _ => ∅
  | r + 1, hr, (σ, _) =>
    H.prevQueries r (Nat.le_of_succ_le hr) σ ∪ Finset.univ.image (H.roundQueries ⟨r, hr⟩ σ)

/-- Set of fresh oracle inputs queried in round `r` along transcript `σ` that were not queried
in any earlier round `< r`. -/
private def freshQueries (H : StretchOracleCircuit n N m M d q) (r : Fin d)
    (σ : RoundTranscript m q N r.val) : Finset (BitString n) :=
  Finset.univ.image (H.roundQueries r σ) \ H.prevQueries r.val (Nat.le_of_lt r.isLt) σ

/-- Fresh queries in round `r` are disjoint from `prevQueries r σ`. -/
private theorem disjoint_prevQueries_freshQueries (H : StretchOracleCircuit n N m M d q) (r : Fin d)
    (σ : RoundTranscript m q N r.val) :
    Disjoint (H.prevQueries r.val (Nat.le_of_lt r.isLt) σ) (H.freshQueries r σ) :=
  disjoint_sdiff

/-- At most `q` fresh queries are issued in any round. -/
private theorem card_freshQueries_le (H : StretchOracleCircuit n N m M d q) (r : Fin d)
    (σ : RoundTranscript m q N r.val) : (H.freshQueries r σ).card ≤ q := by
  calc (H.freshQueries r σ).card
      ≤ (Finset.univ.image (H.roundQueries r σ)).card := card_le_card sdiff_subset
    _ ≤ (Finset.univ : Finset (Fin q)).card := card_image_le
    _ = q := by simp

/-- Every query issued in round `r` belongs to `prevQueries (r + 1) (σ, a)`. -/
private theorem freshQueries_subset_prevQueries_succ (H : StretchOracleCircuit n N m M d q)
    (r : ℕ) (hr : r + 1 ≤ d) (σ : RoundTranscript m q N r) (a : AnswerBatch q N) :
    H.freshQueries ⟨r, hr⟩ σ ⊆ H.prevQueries (r + 1) hr (σ, a) := by
  intro u hu
  simp only [prevQueries, mem_union]
  exact Or.inr (mem_sdiff.mp hu).1

/-- `prevQueries r σ` is contained in `prevQueries (r + 1) (σ, a)`. -/
private theorem prevQueries_subset_succ (H : StretchOracleCircuit n N m M d q)
    (r : ℕ) (hr : r + 1 ≤ d) (σ : RoundTranscript m q N r) (a : AnswerBatch q N) :
    H.prevQueries r (Nat.le_of_succ_le hr) σ ⊆ H.prevQueries (r + 1) hr (σ, a) := by
  intro u hu
  simp only [prevQueries, mem_union]
  exact Or.inl hu

/-- Two oracles agreeing on all queries in `prevQueries r (H.trace G x r hr)` produce identical
round-`r` transcripts. -/
private theorem trace_eq_of_agrees_on_prevQueries (H : StretchOracleCircuit n N m M d q)
    {G₁ G₂ : OracleFn n N} {x : BitString m} :
    ∀ (r : ℕ) (hr : r ≤ d),
      (∀ u ∈ H.prevQueries r hr (H.trace G₁ x r hr), G₁ u = G₂ u) →
      H.trace G₁ x r hr = H.trace G₂ x r hr
  | 0, _, _ => rfl
  | r + 1, hr, hag => by
    have hprev : ∀ u ∈ H.prevQueries r (Nat.le_of_succ_le hr)
        (H.trace G₁ x r (Nat.le_of_succ_le hr)), G₁ u = G₂ u := fun u hu =>
      hag u (by simp [prevQueries, trace, hu])
    have ih := H.trace_eq_of_agrees_on_prevQueries r (Nat.le_of_succ_le hr) hprev
    simp only [trace, ih]
    refine Prod.ext rfl (funext fun j => ?_)
    have hj : H.roundQueries ⟨r, hr⟩ (H.trace G₁ x r (Nat.le_of_succ_le hr)) j ∈
        H.prevQueries (r + 1) hr (H.trace G₁ x (r + 1) hr) := by
      simp only [trace, prevQueries, mem_union, mem_image, mem_univ, true_and]
      exact Or.inr ⟨j, rfl⟩
    rw [← ih]
    exact hag _ hj

/-- Two oracles producing the same round-`r` transcript must agree on every input in
`prevQueries r σ`. -/
private theorem agrees_on_prevQueries_of_trace_eq (H : StretchOracleCircuit n N m M d q)
    {G₁ G₂ : OracleFn n N} {x : BitString m} :
    ∀ (r : ℕ) (hr : r ≤ d),
      H.trace G₁ x r hr = H.trace G₂ x r hr →
      ∀ u ∈ H.prevQueries r hr (H.trace G₁ x r hr), G₁ u = G₂ u
  | 0, _, _, _, hu => by simp [prevQueries] at hu
  | r + 1, hr, heq, u, hu => by
    simp only [trace] at heq
    have hfst : H.trace G₁ x r (Nat.le_of_succ_le hr) =
        H.trace G₂ x r (Nat.le_of_succ_le hr) := congrArg Prod.fst heq
    have hsnd : (fun j => G₁ (H.roundQueries ⟨r, hr⟩ (H.trace G₁ x r (Nat.le_of_succ_le hr)) j)) =
        (fun j => G₂ (H.roundQueries ⟨r, hr⟩ (H.trace G₂ x r (Nat.le_of_succ_le hr)) j)) :=
      congrArg Prod.snd heq
    simp only [trace, prevQueries, mem_union, mem_image, mem_univ, true_and] at hu
    rcases hu with hu | ⟨j, rfl⟩
    · exact H.agrees_on_prevQueries_of_trace_eq r (Nat.le_of_succ_le hr) hfst u hu
    · have hval := congrFun hsnd j
      simpa only [hfst] using hval

end StretchOracleCircuit

/-! ### Live-Set Agreements, Consistent & Truncated Transcripts -/

/-- The union of `H.rangeSet G` over all oracles `G` agreeing with `G₀` outside the live set `P`. -/
noncomputable def rangeUnionOverLiveSet {n N m M d q : ℕ} (H : StretchOracleCircuit n N m M d q)
    (G₀ : OracleFn n N) (P : Finset (BitString n)) : Finset (BitString M) :=
  letI := Classical.decPred fun y : BitString M =>
    ∃ G : OracleFn n N, AgreesOutside P G₀ G ∧ y ∈ H.rangeSet G
  Finset.univ.filter fun y : BitString M =>
    ∃ G : OracleFn n N, AgreesOutside P G₀ G ∧ y ∈ H.rangeSet G

/-- Membership characterization of `rangeUnionOverLiveSet`. -/
theorem mem_rangeUnionOverLiveSet {n N m M d q : ℕ} {H : StretchOracleCircuit n N m M d q}
    {G₀ : OracleFn n N} {P : Finset (BitString n)} {y : BitString M} :
    y ∈ rangeUnionOverLiveSet H G₀ P ↔
      ∃ G : OracleFn n N, AgreesOutside P G₀ G ∧ y ∈ H.rangeSet G := by
  simp [rangeUnionOverLiveSet]

/-- A round-`r` transcript `σ` is consistent with base oracle `G₀` and live set `P` if some oracle
`G` agreeing with `G₀` outside `P` realizes `σ` on `seedOfTranscript σ`. -/
private def ConsistentTranscript {n N m M d q : ℕ} (H : StretchOracleCircuit n N m M d q)
    (G₀ : OracleFn n N) (P : Finset (BitString n)) (r : ℕ) (hr : r ≤ d)
    (σ : RoundTranscript m q N r) : Prop :=
  ∃ G : OracleFn n N, AgreesOutside P G₀ G ∧ H.trace G (seedOfTranscript σ) r hr = σ

/-- Locality of `ConsistentTranscript`: consistency of `σ` depends only on
`P ∩ H.prevQueries r hr σ`. -/
private theorem consistentTranscript_iff_of_inter_eq {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    {P₁ P₂ : Finset (BitString n)} {r : ℕ} {hr : r ≤ d} {σ : RoundTranscript m q N r}
    (hinter : P₁ ∩ H.prevQueries r hr σ = P₂ ∩ H.prevQueries r hr σ) :
    ConsistentTranscript H G₀ P₁ r hr σ ↔ ConsistentTranscript H G₀ P₂ r hr σ := by
  suffices hdir : ∀ Q₁ Q₂ : Finset (BitString n),
      Q₁ ∩ H.prevQueries r hr σ = Q₂ ∩ H.prevQueries r hr σ →
      ConsistentTranscript H G₀ Q₁ r hr σ → ConsistentTranscript H G₀ Q₂ r hr σ by
    exact ⟨hdir P₁ P₂ hinter, hdir P₂ P₁ hinter.symm⟩
  intro Q₁ Q₂ hQ ⟨G, hGout, hGtr⟩
  classical
  let G' : OracleFn n N := fun u => if u ∈ H.prevQueries r hr σ then G u else G₀ u
  refine ⟨G', ?_, ?_⟩
  · intro u huQ₂
    by_cases huQ : u ∈ H.prevQueries r hr σ
    · simp only [G', huQ, ↓reduceIte]
      have huQ₁ : u ∉ Q₁ := by
        intro hmem
        have h1 : u ∈ Q₁ ∩ H.prevQueries r hr σ := mem_inter.mpr ⟨hmem, huQ⟩
        rw [hQ] at h1
        exact huQ₂ (mem_inter.mp h1).1
      exact hGout u huQ₁
    · simp only [G', huQ, ↓reduceIte]
  · have hag : ∀ u ∈ H.prevQueries r hr (H.trace G (seedOfTranscript σ) r hr), G u = G' u := by
      intro u hu
      rw [hGtr] at hu
      simp only [G', hu, ↓reduceIte]
    rw [← H.trace_eq_of_agrees_on_prevQueries r hr hag, hGtr]

/-- Every consistent round-`(r + 1)` transcript has a consistent round-`r` prefix. -/
private theorem consistentTranscript_fst {n N m M d q : ℕ}
    {H : StretchOracleCircuit n N m M d q} {G₀ : OracleFn n N} {P : Finset (BitString n)}
    {r : ℕ} {hr : r + 1 ≤ d} {σ : RoundTranscript m q N r} {a : AnswerBatch q N}
    (h : ConsistentTranscript H G₀ P (r + 1) hr (σ, a)) :
    ConsistentTranscript H G₀ P r (Nat.le_of_succ_le hr) σ := by
  obtain ⟨G, hGout, hGtr⟩ := h
  exact ⟨G, hGout, congrArg Prod.fst hGtr⟩

/-- Branching bound: a fixed consistent round-`r` transcript `σ` extends to at most
`2 ^ ((H.freshQueries r σ ∩ P).card * N)` consistent round-`(r + 1)` transcripts `(σ, a)`. -/
private theorem card_consistentExtensions_le {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (P : Finset (BitString n))
    (r : ℕ) (hr : r + 1 ≤ d) (σ : RoundTranscript m q N r)
    (hσ : ConsistentTranscript H G₀ P r (Nat.le_of_succ_le hr) σ) :
    letI := Classical.decPred fun a : AnswerBatch q N =>
      ConsistentTranscript H G₀ P (r + 1) hr (σ, a)
    (Finset.univ.filter fun a : AnswerBatch q N =>
        ConsistentTranscript H G₀ P (r + 1) hr (σ, a)).card ≤
      2 ^ ((H.freshQueries ⟨r, hr⟩ σ ∩ P).card * N) := by
  classical
  obtain ⟨G₁, -, hG₁⟩ := hσ
  set F : Finset (BitString n) := H.freshQueries ⟨r, hr⟩ σ ∩ P
  let lift : (F → BitString N) → AnswerBatch q N := fun f j =>
    let u := H.roundQueries ⟨r, hr⟩ σ j
    if hu : u ∈ F then f ⟨u, hu⟩
    else if u ∈ H.prevQueries r (Nat.le_of_succ_le hr) σ then G₁ u
    else G₀ u
  have hsub : (Finset.univ.filter fun a : AnswerBatch q N =>
      ConsistentTranscript H G₀ P (r + 1) hr (σ, a)) ⊆ Finset.univ.image lift := by
    intro a ha
    rw [mem_filter] at ha
    obtain ⟨G, hGout, hGtr⟩ := ha.2
    rw [mem_image]
    refine ⟨fun u => G u.val, mem_univ _, ?_⟩
    funext j
    have hfst : H.trace G (seedOfTranscript σ) r (Nat.le_of_succ_le hr) = σ :=
      congrArg Prod.fst hGtr
    have hsnd : G (H.roundQueries ⟨r, hr⟩ σ j) = a j := by
      have h1 := congrFun (congrArg Prod.snd hGtr) j
      simpa only [StretchOracleCircuit.trace, seedOfTranscript, hfst] using h1
    rw [← hsnd]
    dsimp only [lift]
    set u := H.roundQueries ⟨r, hr⟩ σ j
    by_cases huF : u ∈ F
    · simp only [huF, ↓reduceDIte]
    · simp only [huF, ↓reduceDIte]
      by_cases huprev : u ∈ H.prevQueries r (Nat.le_of_succ_le hr) σ
      · simp only [huprev, ↓reduceIte]
        have heq_tr : H.trace G₁ (seedOfTranscript σ) r (Nat.le_of_succ_le hr) =
            H.trace G (seedOfTranscript σ) r (Nat.le_of_succ_le hr) := hG₁.trans hfst.symm
        exact H.agrees_on_prevQueries_of_trace_eq r (Nat.le_of_succ_le hr) heq_tr u
          (hG₁.symm ▸ huprev)
      · simp only [huprev, ↓reduceIte]
        have huFresh : u ∈ H.freshQueries ⟨r, hr⟩ σ := by
          simp only [StretchOracleCircuit.freshQueries, mem_sdiff, mem_image, mem_univ, true_and]
          exact ⟨⟨j, rfl⟩, huprev⟩
        have huNotP : u ∉ P := fun huP => huF (mem_inter.mpr ⟨huFresh, huP⟩)
        exact (hGout u huNotP).symm
  calc (Finset.univ.filter fun a : AnswerBatch q N =>
          ConsistentTranscript H G₀ P (r + 1) hr (σ, a)).card
      ≤ (Finset.univ.image lift).card := card_le_card hsub
    _ ≤ (Finset.univ : Finset (F → BitString N)).card := card_image_le
    _ = (2 ^ N) ^ F.card := by simp [BitString]
    _ = 2 ^ (F.card * N) := by rw [← pow_mul, Nat.mul_comm]

/-- Truncated consistency: a transcript is consistent with `(G₀, P)` and hits at most `thresh i`
fresh live inputs in every round `i < r`. -/
private def TruncConsistent {n N m M d q : ℕ} (H : StretchOracleCircuit n N m M d q)
    (G₀ : OracleFn n N) (P : Finset (BitString n)) (thresh : Fin d → ℕ) :
    ∀ (r : ℕ), r ≤ d → RoundTranscript m q N r → Prop
  | 0, _, _ => True
  | r + 1, hr, (σ, a) =>
    TruncConsistent H G₀ P thresh r (Nat.le_of_succ_le hr) σ ∧
      ConsistentTranscript H G₀ P (r + 1) hr (σ, a) ∧
      (H.freshQueries ⟨r, hr⟩ σ ∩ P).card ≤ thresh ⟨r, hr⟩

/-- Locality of `TruncConsistent`: it depends only on `P ∩ H.prevQueries r hr σ`. -/
private theorem truncConsistent_iff_of_inter_eq {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (thresh : Fin d → ℕ)
    {P₁ P₂ : Finset (BitString n)} :
    ∀ (r : ℕ) (hr : r ≤ d) (σ : RoundTranscript m q N r),
      P₁ ∩ H.prevQueries r hr σ = P₂ ∩ H.prevQueries r hr σ →
      (TruncConsistent H G₀ P₁ thresh r hr σ ↔ TruncConsistent H G₀ P₂ thresh r hr σ)
  | 0, _, _, _ => Iff.rfl
  | r + 1, hr, (σ, a), hinter => by
    have hsub_inter {S : Finset (BitString n)} (hS : S ⊆ H.prevQueries (r + 1) hr (σ, a)) :
        P₁ ∩ S = P₂ ∩ S := by
      rw [← inter_eq_right.mpr hS, ← inter_assoc, hinter, inter_assoc]
    have hprev_eq := hsub_inter (H.prevQueries_subset_succ r hr σ a)
    have hfresh_eq : H.freshQueries ⟨r, hr⟩ σ ∩ P₁ = H.freshQueries ⟨r, hr⟩ σ ∩ P₂ := by
      rw [inter_comm, inter_comm _ P₂]
      exact hsub_inter (H.freshQueries_subset_prevQueries_succ r hr σ a)
    simp only [TruncConsistent,
      truncConsistent_iff_of_inter_eq H G₀ thresh r (Nat.le_of_succ_le hr) σ hprev_eq,
      consistentTranscript_iff_of_inter_eq H G₀ hinter, hfresh_eq]

/-- Every truncated-consistent transcript is consistent. -/
private theorem truncConsistent_imp_consistent {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (P : Finset (BitString n))
    (thresh : Fin d → ℕ) :
    ∀ (r : ℕ) (hr : r ≤ d) (σ : RoundTranscript m q N r),
      TruncConsistent H G₀ P thresh r hr σ → ConsistentTranscript H G₀ P r hr σ
  | 0, _, _, _ => ⟨G₀, fun _ _ => rfl, rfl⟩
  | _ + 1, _, (_, _), h => h.2.1

/-- If no truncated-consistent transcript ever overflows its round threshold, then every consistent
transcript is truncated-consistent. -/
private theorem consistent_imp_truncConsistent_of_no_overflow {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (P : Finset (BitString n))
    (thresh : Fin d → ℕ)
    (hno : ∀ (r : Fin d) (σ : RoundTranscript m q N r.val),
      TruncConsistent H G₀ P thresh r.val (Nat.le_of_lt r.isLt) σ →
      (H.freshQueries r σ ∩ P).card ≤ thresh r) :
    ∀ (r : ℕ) (hr : r ≤ d) (σ : RoundTranscript m q N r),
      ConsistentTranscript H G₀ P r hr σ → TruncConsistent H G₀ P thresh r hr σ
  | 0, _, _, _ => trivial
  | r + 1, hr, (σ, a), hcon => by
    have hσ := consistent_imp_truncConsistent_of_no_overflow H G₀ P thresh hno r
      (Nat.le_of_succ_le hr) σ (consistentTranscript_fst hcon)
    exact ⟨hσ, hcon, hno ⟨r, hr⟩ σ hσ⟩

/-- Canonical finset of round-`r` truncated-consistent transcripts for `(G₀, P, thresh)`. -/
private noncomputable def truncSet {n N m M d q : ℕ} (H : StretchOracleCircuit n N m M d q)
    (G₀ : OracleFn n N) (P : Finset (BitString n)) (thresh : Fin d → ℕ)
    (r : ℕ) (hr : r ≤ d) : Finset (RoundTranscript m q N r) :=
  letI := Classical.decPred (TruncConsistent H G₀ P thresh r hr)
  Finset.univ.filter (TruncConsistent H G₀ P thresh r hr)

private theorem mem_truncSet {n N m M d q : ℕ} {H : StretchOracleCircuit n N m M d q}
    {G₀ : OracleFn n N} {P : Finset (BitString n)} {thresh : Fin d → ℕ}
    {r : ℕ} {hr : r ≤ d} {σ : RoundTranscript m q N r} :
    σ ∈ truncSet H G₀ P thresh r hr ↔ TruncConsistent H G₀ P thresh r hr σ := by
  simp [truncSet]

/-- Under no-overflow, `rangeUnionOverLiveSet H G₀ P` is covered by the image of `truncSet` at
round `d` under `H.finalOutput`. -/
private theorem card_rangeUnionOverLiveSet_le_truncSet {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (P : Finset (BitString n))
    (thresh : Fin d → ℕ)
    (hno : ∀ (r : Fin d) (σ : RoundTranscript m q N r.val),
      TruncConsistent H G₀ P thresh r.val (Nat.le_of_lt r.isLt) σ →
      (H.freshQueries r σ ∩ P).card ≤ thresh r) :
    (rangeUnionOverLiveSet H G₀ P).card ≤ (truncSet H G₀ P thresh d le_rfl).card := by
  classical
  have hsub : rangeUnionOverLiveSet H G₀ P ⊆
      (truncSet H G₀ P thresh d le_rfl).image H.finalOutput := by
    intro y hy
    obtain ⟨G, hGout, hyG⟩ := mem_rangeUnionOverLiveSet.mp hy
    simp only [StretchOracleCircuit.rangeSet, mem_image, mem_univ, true_and] at hyG
    obtain ⟨x, rfl⟩ := hyG
    refine mem_image.mpr ⟨H.trace G x d le_rfl, mem_truncSet.mpr ?_, rfl⟩
    refine consistent_imp_truncConsistent_of_no_overflow H G₀ P thresh hno d le_rfl _ ?_
    refine ⟨G, hGout, ?_⟩
    rw [H.seedOfTranscript_trace G x d le_rfl]
  exact (card_le_card hsub).trans card_image_le

open scoped Classical in
/-- Deterministic one-round branching bound on `(truncSet H G₀ P thresh (r + 1) hr).card`. -/
private theorem card_truncSet_succ_le {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (P : Finset (BitString n))
    (thresh : Fin d → ℕ) (r : ℕ) (hr : r + 1 ≤ d) :
    (truncSet H G₀ P thresh (r + 1) hr).card ≤
      ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
        if TruncConsistent H G₀ P thresh r (Nat.le_of_succ_le hr) σ ∧
            (H.freshQueries ⟨r, hr⟩ σ ∩ P).card = k
        then 2 ^ (k * N) else 0 := by
  classical
  have hcard_prod :
      (truncSet H G₀ P thresh (r + 1) hr).card =
      ∑ σ : RoundTranscript m q N r,
        (Finset.univ.filter fun a : AnswerBatch q N =>
          TruncConsistent H G₀ P thresh (r + 1) hr (σ, a)).card := by
    rw [truncSet, Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun σ _ => (Finset.card_filter _ _).symm
  rw [hcard_prod]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases hσ : TruncConsistent H G₀ P thresh r (Nat.le_of_succ_le hr) σ ∧
      (H.freshQueries ⟨r, hr⟩ σ ∩ P).card ≤ thresh ⟨r, hr⟩
  · set k := (H.freshQueries ⟨r, hr⟩ σ ∩ P).card
    have hk_mem : k ∈ Finset.range (thresh ⟨r, hr⟩ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hσ.2)
    have hsum_single : (∑ j ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
        if TruncConsistent H G₀ P thresh r (Nat.le_of_succ_le hr) σ ∧ k = j
        then 2 ^ (j * N) else 0) = 2 ^ (k * N) := by
      rw [Finset.sum_eq_single k]
      · simp [hσ.1]
      · intro j _ hjk
        simp [Ne.symm hjk]
      · intro hnk
        exact absurd hk_mem hnk
    rw [hsum_single]
    have hsub : (Finset.univ.filter fun a : AnswerBatch q N =>
          TruncConsistent H G₀ P thresh (r + 1) hr (σ, a)) ⊆
        (Finset.univ.filter fun a : AnswerBatch q N =>
          ConsistentTranscript H G₀ P (r + 1) hr (σ, a)) :=
      fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.2.1⟩
    exact (card_le_card hsub).trans (card_consistentExtensions_le H G₀ P r hr σ
      (truncConsistent_imp_consistent H G₀ P thresh r (Nat.le_of_succ_le hr) σ hσ.1))
  · have hempty : (Finset.univ.filter fun a : AnswerBatch q N =>
        TruncConsistent H G₀ P thresh (r + 1) hr (σ, a)) = ∅ := by
      ext a
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨h1, -, h3⟩
      exact hσ ⟨h1, h3⟩
    rw [hempty, card_empty]
    exact Nat.zero_le _

/-! ### Exact Finite-Product Sampling Over `BitString n → Fin D` -/

section ProductSampling

/-- The sample space `BitString n → Fin D` defining independent `1 / D` live sets. -/
private abbrev SampleSpace (n D : ℕ) : Type :=
  BitString n → Fin D

/-- The live set `P(ω) = {u | ω u = 0}` induced by a sample `ω : BitString n → Fin D`. -/
private def liveSet {n D : ℕ} [NeZero D] (ω : SampleSpace n D) : Finset (BitString n) :=
  Finset.univ.filter fun u => ω u = 0

/-- Single-coordinate splitting bijection: if `Ψ` does not depend on `ω a`, then fixing `ω a = 0`
reduces the count of satisfying samples by an exact factor of `D`. -/
private theorem card_filter_and_apply_zero_mul {n D : ℕ} [NeZero D]
    (Ψ : SampleSpace n D → Prop) [DecidablePred Ψ] (a : BitString n)
    (hdep : ∀ ω₁ ω₂ : SampleSpace n D, (∀ u, u ≠ a → ω₁ u = ω₂ u) → (Ψ ω₁ ↔ Ψ ω₂)) :
    (Finset.univ.filter fun ω : SampleSpace n D => Ψ ω ∧ ω a = 0).card * D =
      (Finset.univ.filter Ψ).card := by
  classical
  have hprod :
      ((Finset.univ.filter fun ω : SampleSpace n D => Ψ ω ∧ ω a = 0) ×ˢ
        (Finset.univ : Finset (Fin D))).card =
      (Finset.univ.filter fun ω : SampleSpace n D => Ψ ω ∧ ω a = 0).card * D := by
    rw [card_product, card_univ, Fintype.card_fin]
  rw [← hprod]
  refine Finset.card_bij (fun p _ => Function.update p.1 a p.2) ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
    exact (hdep p.1 (Function.update p.1 a p.2) fun u hu => by simp [Function.update, hu]).mp hp.1.1
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := by
      have h := congrFun heq a
      simpa only [Function.update_self] using h
    have h1 : p₁.1 = p₂.1 := by
      funext u
      by_cases hu : u = a
      · subst hu
        exact hp₁.1.2.trans hp₂.1.2.symm
      · have h := congrFun heq u
        simpa only [Function.update_of_ne hu] using h
    exact Prod.ext h1 h2
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    refine ⟨(Function.update ω a 0, ω a), ?_, ?_⟩
    · simp only [mem_product, mem_filter, mem_univ, true_and, Function.update_self, and_true]
      exact (hdep ω (Function.update ω a 0) fun u hu => by simp [Function.update, hu]).mp hω
    · funext u
      by_cases hu : u = a
      · subst hu
        simp [Function.update_self]
      · simp [Function.update_of_ne hu]

/-- Exact independence counting lemma: if `Φ` depends only on `A` and `S` is disjoint from `A`,
then requiring `S ⊆ liveSet ω` divides the number of satisfying samples by exactly `D ^ S.card`. -/
private theorem card_filter_subset_liveSet_mul {n D : ℕ} [NeZero D]
    (A S : Finset (BitString n)) (hdisj : Disjoint A S)
    (Φ : SampleSpace n D → Prop) [DecidablePred Φ]
    (hΦ : ∀ ω₁ ω₂ : SampleSpace n D, (∀ u ∈ A, ω₁ u = ω₂ u) → (Φ ω₁ ↔ Φ ω₂)) :
    (Finset.univ.filter fun ω : SampleSpace n D => Φ ω ∧ S ⊆ liveSet ω).card * D ^ S.card =
      (Finset.univ.filter Φ).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S haS ih =>
    have hdisjS : Disjoint A S := Disjoint.mono_right (subset_insert a S) hdisj
    have haA : a ∉ A := fun h => (Finset.disjoint_left.mp hdisj h) (mem_insert_self a S)
    rw [card_insert_of_notMem haS, pow_succ', ← Nat.mul_assoc]
    have hstep :
        (Finset.univ.filter fun ω : SampleSpace n D => Φ ω ∧ insert a S ⊆ liveSet ω).card * D =
        (Finset.univ.filter fun ω : SampleSpace n D => Φ ω ∧ S ⊆ liveSet ω).card := by
      have heq : (Finset.univ.filter fun ω : SampleSpace n D => Φ ω ∧ insert a S ⊆ liveSet ω) =
          (Finset.univ.filter fun ω : SampleSpace n D => (Φ ω ∧ S ⊆ liveSet ω) ∧ ω a = 0) := by
        ext ω
        simp only [mem_filter, mem_univ, true_and, insert_subset_iff]
        have ha_iff : a ∈ liveSet ω ↔ ω a = 0 := by simp [liveSet]
        rw [ha_iff]
        tauto
      rw [heq]
      refine card_filter_and_apply_zero_mul (fun ω => Φ ω ∧ S ⊆ liveSet ω) a fun ω₁ ω₂ hne => ?_
      have h1 : Φ ω₁ ↔ Φ ω₂ := hΦ ω₁ ω₂ fun u huA => hne u fun h => haA (h ▸ huA)
      have h2 : S ⊆ liveSet ω₁ ↔ S ⊆ liveSet ω₂ := by
        simp only [subset_iff, liveSet, mem_filter, mem_univ, true_and]
        exact forall₂_congr fun u huS => by rw [hne u fun h => haS (h ▸ huS)]
      exact and_congr h1 h2
    rw [hstep, ih hdisjS]

/-- Elementary `Nat` binomial bound `a.choose k ≤ a ^ k`. -/
private theorem nat_choose_le_pow (a k : ℕ) : a.choose k ≤ a ^ k := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow a k)

/-- Tail bound for disjoint fresh queries: requiring at least `k` elements of `F₀` (disjoint from
`A`) to lie in `liveSet ω` reduces the count by at least `D ^ k / F₀.card ^ k`. -/
private theorem card_filter_inter_liveSet_ge_mul_le {n D : ℕ} [NeZero D]
    (A F₀ : Finset (BitString n)) (hdisj : Disjoint A F₀) (k : ℕ)
    (Φ : SampleSpace n D → Prop) [DecidablePred Φ]
    (hΦ : ∀ ω₁ ω₂ : SampleSpace n D, (∀ u ∈ A, ω₁ u = ω₂ u) → (Φ ω₁ ↔ Φ ω₂)) :
    (Finset.univ.filter fun ω : SampleSpace n D =>
        Φ ω ∧ k ≤ (F₀ ∩ liveSet ω).card).card * D ^ k ≤
      F₀.card ^ k * (Finset.univ.filter Φ).card := by
  classical
  have hsub : (Finset.univ.filter fun ω : SampleSpace n D =>
        Φ ω ∧ k ≤ (F₀ ∩ liveSet ω).card) ⊆
      (F₀.powersetCard k).biUnion fun S =>
        Finset.univ.filter fun ω : SampleSpace n D => Φ ω ∧ S ⊆ liveSet ω := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hω.2
    refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨hSsub.trans inter_subset_left, hScard⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, hω.1, hSsub.trans inter_subset_right⟩
  have h1 : (Finset.univ.filter fun ω : SampleSpace n D =>
        Φ ω ∧ k ≤ (F₀ ∩ liveSet ω).card).card ≤
      ∑ S ∈ F₀.powersetCard k,
        (Finset.univ.filter fun ω : SampleSpace n D => Φ ω ∧ S ⊆ liveSet ω).card :=
    (card_le_card hsub).trans card_biUnion_le
  calc (Finset.univ.filter fun ω : SampleSpace n D =>
          Φ ω ∧ k ≤ (F₀ ∩ liveSet ω).card).card * D ^ k
      ≤ (∑ S ∈ F₀.powersetCard k,
          (Finset.univ.filter fun ω : SampleSpace n D => Φ ω ∧ S ⊆ liveSet ω).card) * D ^ k :=
        Nat.mul_le_mul_right _ h1
    _ = ∑ S ∈ F₀.powersetCard k,
          (Finset.univ.filter fun ω : SampleSpace n D => Φ ω ∧ S ⊆ liveSet ω).card * D ^ k :=
        Finset.sum_mul ..
    _ = ∑ S ∈ F₀.powersetCard k, (Finset.univ.filter Φ).card := by
        refine Finset.sum_congr rfl fun S hS => ?_
        obtain ⟨hSF, hSk⟩ := mem_powersetCard.mp hS
        rw [← hSk]
        exact card_filter_subset_liveSet_mul A S (Disjoint.mono_right hSF hdisj) Φ hΦ
    _ = F₀.card.choose k * (Finset.univ.filter Φ).card := by
        rw [Finset.sum_const, card_powersetCard, smul_eq_mul]
    _ ≤ F₀.card ^ k * (Finset.univ.filter Φ).card :=
        Nat.mul_le_mul_right _ (nat_choose_le_pow F₀.card k)

/-- Exact total count of live-set sizes across `SampleSpace n D`:
`D * ∑ ω, |liveSet ω| = 2 ^ n * |SampleSpace n D|`. -/
private theorem sum_card_liveSet_mul {n D : ℕ} [NeZero D] :
    (∑ ω : SampleSpace n D, (liveSet ω).card) * D =
      2 ^ n * Fintype.card (SampleSpace n D) := by
  classical
  have hswap : ∑ ω : SampleSpace n D, (liveSet ω).card =
      ∑ u : BitString n, (Finset.univ.filter fun ω : SampleSpace n D => ω u = 0).card := by
    simp only [liveSet, card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.sum_mul]
  have hterm : ∀ u : BitString n,
      (Finset.univ.filter fun ω : SampleSpace n D => ω u = 0).card * D =
        Fintype.card (SampleSpace n D) := by
    intro u
    have h := card_filter_and_apply_zero_mul (n := n) (D := D) (fun _ => True) u
      (fun _ _ _ => Iff.rfl)
    simpa only [true_and, filter_true, card_univ] using h
  simp only [hterm, Finset.sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Second moment of `|liveSet ω|` over `SampleSpace n D`:
`D ^ 2 * ∑ ω, |liveSet ω| ^ 2 = (2 ^ n * D + 2 ^ n * (2 ^ n - 1)) * |SampleSpace n D|`. -/
private theorem sum_sq_card_liveSet_mul {n D : ℕ} [NeZero D] :
    (∑ ω : SampleSpace n D, (liveSet ω).card ^ 2) * D ^ 2 =
      (2 ^ n * D + 2 ^ n * (2 ^ n - 1)) * Fintype.card (SampleSpace n D) := by
  classical
  have hswap : ∑ ω : SampleSpace n D, (liveSet ω).card ^ 2 =
      ∑ u : BitString n, ∑ v : BitString n,
        (Finset.univ.filter fun ω : SampleSpace n D => ω u = 0 ∧ ω v = 0).card := by
    have hsq : ∀ ω : SampleSpace n D, (liveSet ω).card ^ 2 =
        ∑ u : BitString n, ∑ v : BitString n, if ω u = 0 ∧ ω v = 0 then 1 else 0 := by
      intro ω
      rw [sq, liveSet, card_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : ω u = 0 <;> by_cases hv : ω v = 0 <;> simp [hu, hv]
    simp_rw [hsq]
    sum_ring [Finset.card_filter]
  rw [hswap, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  have hpair : ∀ u v : BitString n,
      (Finset.univ.filter fun ω : SampleSpace n D => ω u = 0 ∧ ω v = 0).card * D ^ 2 =
        if u = v then D * Fintype.card (SampleSpace n D)
        else Fintype.card (SampleSpace n D) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, and_self, sq, ← Nat.mul_assoc]
      have h := card_filter_and_apply_zero_mul (n := n) (D := D) (fun _ => True) u
        (fun _ _ _ => Iff.rfl)
      simp only [true_and, filter_true, card_univ] at h
      rw [h, Nat.mul_comm]
    · simp only [huv, ↓reduceIte]
      have hsub := card_filter_subset_liveSet_mul (n := n) (D := D) ∅ {u, v} (by simp)
        (fun _ => True) (fun _ _ _ => Iff.rfl)
      have hcard : ({u, v} : Finset (BitString n)).card = 2 := card_pair huv
      rw [hcard] at hsub
      have heq : (Finset.univ.filter fun ω : SampleSpace n D => ω u = 0 ∧ ω v = 0) =
          (Finset.univ.filter fun ω : SampleSpace n D => True ∧ {u, v} ⊆ liveSet ω) := by
        ext ω
        simp [liveSet, insert_subset_iff]
      simpa only [heq, filter_true, card_univ] using hsub
  simp_rw [hpair]
  have hinner : ∀ u : BitString n,
      (∑ v : BitString n, if u = v then D * Fintype.card (SampleSpace n D)
        else Fintype.card (SampleSpace n D)) =
      D * Fintype.card (SampleSpace n D) + (2 ^ n - 1) * Fintype.card (SampleSpace n D) := by
    intro u
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have h1 : (Finset.univ.filter fun v : BitString n => u = v).card = 1 := by
      have : (Finset.univ.filter fun v : BitString n => u = v) = {u} := by
        ext v
        simp [eq_comm]
      rw [this, card_singleton]
    have h2 : (Finset.univ.filter fun v : BitString n => ¬u = v).card = 2 ^ n - 1 := by
      have htot := card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
        (fun v => u = v)
      rw [h1, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
      omega
    rw [h1, h2, one_mul]
  simp_rw [hinner, Finset.sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  ring

/-- Chebyshev lower bound on `|liveSet ω|`: when `16 * T * D ≤ 2 ^ n` and `1 ≤ T`, at most
`1 / 4` of samples `ω : SampleSpace n D` satisfy `|liveSet ω| < T`. -/
private theorem card_filter_liveSet_lt_le {n D T : ℕ} [NeZero D]
    (hT : 1 ≤ T) (hDT : 16 * T * D ≤ 2 ^ n) :
    ((Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T).card : ℝ) ≤
      (Fintype.card (SampleSpace n D) : ℝ) / 4 := by
  classical
  set Ω := (Fintype.card (SampleSpace n D) : ℝ)
  set μ : ℝ := (2 ^ n : ℝ) / (D : ℝ)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hΩpos : 0 < Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_ge : 16 * (T : ℝ) ≤ μ := by
    rw [le_div_iff₀ hDpos]
    exact_mod_cast hDT
  have hμ_ge16 : 16 ≤ μ := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hsum1 : ∑ ω : SampleSpace n D, ((liveSet ω).card : ℝ) = μ * Ω := by
    have h := congrArg (Nat.cast (R := ℝ)) (sum_card_liveSet_mul (n := n) (D := D))
    push_cast at h
    dsimp only [μ, Ω]
    field_simp [hDpos.ne']
    linarith
  have hsum2 : ∑ ω : SampleSpace n D, ((liveSet ω).card : ℝ) ^ 2 ≤ (μ + μ ^ 2) * Ω := by
    have h := congrArg (Nat.cast (R := ℝ)) (sum_sq_card_liveSet_mul (n := n) (D := D))
    push_cast at h
    have hsub1 : ((2 ^ n - 1 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.sub_le (2 ^ n) 1
    have hle : (∑ ω : SampleSpace n D, ((liveSet ω).card : ℝ) ^ 2) * (D : ℝ) ^ 2 ≤
        ((2 ^ n : ℝ) * (D : ℝ) + (2 ^ n : ℝ) * (2 ^ n : ℝ)) * Ω := by
      rw [h]
      gcongr
    have hD2pos : (0 : ℝ) < (D : ℝ) ^ 2 := sq_pos_of_pos hDpos
    rw [← le_div_iff₀ hD2pos] at hle
    calc ∑ ω : SampleSpace n D, ((liveSet ω).card : ℝ) ^ 2
        ≤ ((2 ^ n : ℝ) * (D : ℝ) + (2 ^ n : ℝ) * (2 ^ n : ℝ)) * Ω / (D : ℝ) ^ 2 := hle
      _ = (μ + μ ^ 2) * Ω := by
          dsimp only [μ]
          field_simp [hDpos.ne']
  have hvar : ∑ ω : SampleSpace n D, (((liveSet ω).card : ℝ) - μ) ^ 2 ≤ μ * Ω := by
    have hexp : ∑ ω : SampleSpace n D, (((liveSet ω).card : ℝ) - μ) ^ 2 =
        (∑ ω : SampleSpace n D, ((liveSet ω).card : ℝ) ^ 2) -
          2 * μ * (∑ ω : SampleSpace n D, ((liveSet ω).card : ℝ)) +
          μ ^ 2 * Ω := by
      sum_ring [sub_sq, Ω]
    rw [hexp, hsum1]
    linarith
  have hmarkov : ((Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T).card : ℝ) *
      (μ / 2) ^ 2 ≤ ∑ ω : SampleSpace n D, (((liveSet ω).card : ℝ) - μ) ^ 2 := by
    refine Finset.card_filter_mul_le_sum Finset.univ _ _ (fun _ _ => sq_nonneg _) fun ω _ hω => ?_
    have hlt : ((liveSet ω).card : ℝ) < (T : ℝ) := by exact_mod_cast hω
    have hdiff : μ / 2 ≤ μ - ((liveSet ω).card : ℝ) := by linarith
    have hsq : (μ / 2) ^ 2 ≤ (μ - ((liveSet ω).card : ℝ)) ^ 2 := sq_le_sq' (by linarith) hdiff
    linarith [show (((liveSet ω).card : ℝ) - μ) ^ 2 = (μ - ((liveSet ω).card : ℝ)) ^ 2 by ring]
  have hcomb : ((Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T).card : ℝ) *
      (μ / 2) ^ 2 ≤ μ * Ω := hmarkov.trans hvar
  have hμpos : 0 < μ := by linarith
  have hsq_ge : 4 * μ ≤ (μ / 2) ^ 2 := by nlinarith
  have hcard_nonneg : (0 : ℝ) ≤
      ((Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T).card : ℝ) :=
    Nat.cast_nonneg _
  nlinarith

/-- Bernoulli geometric-series ratio bound: when `2 * n' + 1 ≤ 2 ^ (N - n')` and `1 ≤ n' < N`,
we have `r / (r - 1) ≤ 2 ^ ((N : ℝ) / n' - 1)` for `r = 2 ^ (N - n')`. -/
private theorem geo_ratio_le_two_rpow {n' N : ℕ} (hn' : 1 ≤ n') (hN : n' < N)
    (hgap : 2 * n' + 1 ≤ 2 ^ (N - n')) :
    let r : ℝ := (2 : ℝ) ^ (N - n')
    r / (r - 1) ≤ (2 : ℝ) ^ ((N : ℝ) / (n' : ℝ) - 1) := by
  intro r
  have hr_ge : 2 * (n' : ℝ) + 1 ≤ r := by
    dsimp only [r]
    exact_mod_cast hgap
  have hn'1 : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
  have hn'pos : (0 : ℝ) < (n' : ℝ) := by linarith
  have hr_pos : 0 < r := by positivity
  have hr1_pos : 0 < r - 1 := by linarith
  have hbern : (1 : ℝ) / 2 ≤ (1 - 1 / r) ^ n' := by
    have h1 : 1 - (n' : ℝ) * (1 / r) ≤ (1 - 1 / r) ^ n' := by
      have h1r : 1 / r ≤ 1 := by
        rw [div_le_one hr_pos]
        linarith
      have h0 := one_add_mul_le_pow (a := -(1 / r)) (by linarith) n'
      have heq : 1 + -(1 / r) = 1 - 1 / r := by ring
      rw [heq] at h0
      linarith
    have h2 : (n' : ℝ) * (1 / r) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have hpow : (r / (r - 1)) ^ n' ≤ 2 := by
    have hinv : (1 - 1 / r) = (r - 1) / r := by field_simp [hr_pos.ne']
    rw [hinv, div_pow] at hbern
    have hrn_pos : 0 < r ^ n' := pow_pos hr_pos n'
    have hr1n_pos : 0 < (r - 1) ^ n' := pow_pos hr1_pos n'
    rw [div_pow, div_le_iff₀ hr1n_pos]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hrn_pos] at hbern
    linarith
  have h2le : (2 : ℝ) ≤ r := by linarith
  have hpow_r : (r / (r - 1)) ^ n' ≤ (2 : ℝ) ^ (N - n') := hpow.trans h2le
  have hgoal_pow : ((r / (r - 1)) ^ (n' : ℝ)) ≤
      ((2 : ℝ) ^ ((N : ℝ) / (n' : ℝ) - 1)) ^ (n' : ℝ) := by
    rw [Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    have hexp : ((N : ℝ) / (n' : ℝ) - 1) * (n' : ℝ) = ((N - n' : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hN)]
      field_simp [hn'pos.ne']
    rw [hexp, Real.rpow_natCast]
    exact hpow_r
  by_contra hlt
  push Not at hlt
  have hstrict := Real.rpow_lt_rpow (by positivity) hlt hn'pos
  linarith

open scoped Classical in
/-- Per-transcript fresh-hit tail bound over `SampleSpace n D`. -/
private theorem card_filter_truncConsistent_fresh_ge_le {n N m M d q D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (thresh : Fin d → ℕ) (r : Fin d) (σ : RoundTranscript m q N r.val) (k : ℕ) :
    ((Finset.univ.filter fun ω : SampleSpace n D =>
        TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
        k ≤ (H.freshQueries r σ ∩ liveSet ω).card).card : ℝ) ≤
      ((Finset.univ.filter fun ω : SampleSpace n D =>
        TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ).card : ℝ) *
        ((q : ℝ) / (D : ℝ)) ^ k := by
  classical
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hnat := card_filter_inter_liveSet_ge_mul_le (n := n) (D := D)
    (H.prevQueries r.val (Nat.le_of_lt r.isLt) σ) (H.freshQueries r σ)
    (H.disjoint_prevQueries_freshQueries r σ) k
    (fun ω => TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ)
    (fun ω₁ ω₂ hne => by
      refine truncConsistent_iff_of_inter_eq H G₀ thresh r.val (Nat.le_of_lt r.isLt) σ ?_
      ext u
      simp only [mem_inter, liveSet, mem_filter, mem_univ, true_and]
      exact and_congr_left fun hu => by rw [hne u hu])
  have hfq : (H.freshQueries r σ).card ^ k ≤ q ^ k :=
    Nat.pow_le_pow_left (H.card_freshQueries_le r σ) k
  have hcast : ((Finset.univ.filter fun ω : SampleSpace n D =>
        TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
        k ≤ (H.freshQueries r σ ∩ liveSet ω).card).card : ℝ) * (D : ℝ) ^ k ≤
      (q : ℝ) ^ k * ((Finset.univ.filter fun ω : SampleSpace n D =>
        TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ).card : ℝ) := by
    exact_mod_cast (hnat.trans (Nat.mul_le_mul_right _ hfq))
  have hDk_pos : (0 : ℝ) < (D : ℝ) ^ k := pow_pos hDpos k
  rw [div_pow, mul_div_assoc', le_div_iff₀ hDk_pos]
  rw [mul_comm ((q : ℝ) ^ k)] at hcast
  exact hcast

open scoped Classical in
/-- Double-counting swap between transcripts `σ` and live-set samples `ω`. -/
private theorem sum_card_truncConsistent_eq_sum_card_truncSet {n N m M d q D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (thresh : Fin d → ℕ) (r : ℕ) (hr : r ≤ d) :
    (∑ σ : RoundTranscript m q N r,
      ((Finset.univ.filter fun ω : SampleSpace n D =>
        TruncConsistent H G₀ (liveSet ω) thresh r hr σ).card : ℝ)) =
      ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh r hr).card : ℕ) : ℝ) := by
  classical
  norm_cast
  simp only [truncSet, card_filter]
  exact Finset.sum_comm

/-- One-step truncated transcript count expectation bound over `SampleSpace n D`. -/
private theorem sum_truncSet_succ_le {n N m M d q D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (thresh : Fin d → ℕ) (r : ℕ) (hr : r + 1 ≤ d) :
    ((∑ ω : SampleSpace n D, (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card : ℕ) : ℝ) ≤
      ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr)).card : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1), (((q : ℝ) * (2 : ℝ) ^ N) / (D : ℝ)) ^ k := by
  classical
  have hlhs_le :
      (∑ ω : SampleSpace n D, (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card) ≤
      ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
        (Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
          k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card * 2 ^ (k * N) := by
    calc (∑ ω : SampleSpace n D, (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card)
        ≤ ∑ ω : SampleSpace n D, ∑ σ : RoundTranscript m q N r,
            ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
              if TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
                  (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card = k
              then 2 ^ (k * N) else 0 :=
          Finset.sum_le_sum fun ω _ => card_truncSet_succ_le H G₀ (liveSet ω) thresh r hr
      _ = ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
            (Finset.univ.filter fun ω : SampleSpace n D =>
              TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
              (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card = k).card * 2 ^ (k * N) := by
          sum_ring [Finset.card_filter, ite_mul, one_mul, zero_mul]
      _ ≤ ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
            (Finset.univ.filter fun ω : SampleSpace n D =>
              TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
              k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card * 2 ^ (k * N) := by
          refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun k _ => ?_
          refine Nat.mul_le_mul_right _ (card_le_card fun ω hω => ?_)
          simp only [mem_filter, mem_univ, true_and] at hω ⊢
          exact ⟨hω.1, le_of_eq hω.2.symm⟩
  have hreal_term (σ : RoundTranscript m q N r) (k : ℕ) :
      (((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
          k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card * 2 ^ (k * N) : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card : ℝ) *
        (((q : ℝ) * (2 : ℝ) ^ N) / (D : ℝ)) ^ k := by
    have hdiv := card_filter_truncConsistent_fresh_ge_le (D := D) H G₀ thresh ⟨r, hr⟩ σ k
    have hpow_eq : ((2 ^ (k * N) : ℕ) : ℝ) = ((2 : ℝ) ^ N) ^ k := by
      rw [Nat.mul_comm k N, pow_mul]
      push_cast
      rfl
    rw [Nat.cast_mul, hpow_eq]
    calc _ ≤ ((Finset.univ.filter fun ω : SampleSpace n D =>
              TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card : ℝ) *
              ((q : ℝ) / (D : ℝ)) ^ k * ((2 : ℝ) ^ N) ^ k :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = _ := by
          rw [div_pow, div_pow, mul_pow]
          ring
  have hcast_lhs : ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card : ℕ) : ℝ) ≤
      ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
        (((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
          k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card * 2 ^ (k * N) : ℕ) : ℝ) := by
    exact_mod_cast hlhs_le
  calc ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card : ℕ) : ℝ)
      ≤ ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
          ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card : ℝ) *
            (((q : ℝ) * (2 : ℝ) ^ N) / (D : ℝ)) ^ k :=
        hcast_lhs.trans (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun k _ => hreal_term σ k)
    _ = (∑ σ : RoundTranscript m q N r,
          ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card : ℝ)) *
          ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1), (((q : ℝ) * (2 : ℝ) ^ N) / (D : ℝ)) ^ k := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by rw [sum_card_truncConsistent_eq_sum_card_truncSet]

/-- Canonical finset of samples `ω` overflowing at round `r`. -/
private noncomputable def overflowSet {n N m M d q D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (thresh : Fin d → ℕ) (r : Fin d) : Finset (SampleSpace n D) :=
  letI := Classical.decPred fun ω : SampleSpace n D =>
    ∃ σ : RoundTranscript m q N r.val,
      TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
      thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card
  Finset.univ.filter fun ω : SampleSpace n D =>
    ∃ σ : RoundTranscript m q N r.val,
      TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
      thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card

private theorem mem_overflowSet {n N m M d q D : ℕ} [NeZero D]
    {H : StretchOracleCircuit n N m M d q} {G₀ : OracleFn n N}
    {thresh : Fin d → ℕ} {r : Fin d} {ω : SampleSpace n D} :
    ω ∈ overflowSet (D := D) H G₀ thresh r ↔
      ∃ σ : RoundTranscript m q N r.val,
        TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
        thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card := by
  simp [overflowSet]

/-- Overflow count bound at round `r`: the number of samples `ω` admitting a truncated-consistent
round-`r` transcript with `≥ thresh r + 1` fresh live queries is bounded by
`(q / D) ^ (thresh r + 1)` times the total count of truncated-consistent round-`r` transcripts. -/
private theorem card_overflowSet_le {n N m M d q D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (thresh : Fin d → ℕ) (r : Fin d) :
    ((overflowSet (D := D) H G₀ thresh r).card : ℝ) ≤
      ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt)).card : ℕ) : ℝ) *
        ((q : ℝ) / (D : ℝ)) ^ (thresh r + 1) := by
  classical
  have hsub : overflowSet (D := D) H G₀ thresh r ⊆
      (Finset.univ : Finset (RoundTranscript m q N r.val)).biUnion fun σ =>
        Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
          thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card := by
    intro ω hω
    obtain ⟨σ, hσ1, hσ2⟩ := mem_overflowSet.mp hω
    exact mem_biUnion.mpr ⟨σ, mem_univ _, mem_filter.mpr ⟨mem_univ _, hσ1, hσ2⟩⟩
  have h1 : (overflowSet (D := D) H G₀ thresh r).card ≤
      ∑ σ : RoundTranscript m q N r.val,
        (Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
          thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card).card :=
    (card_le_card hsub).trans card_biUnion_le
  calc ((overflowSet (D := D) H G₀ thresh r).card : ℝ)
      ≤ ∑ σ : RoundTranscript m q N r.val,
          ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
            thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ σ : RoundTranscript m q N r.val,
          ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ).card : ℝ) *
            ((q : ℝ) / (D : ℝ)) ^ (thresh r + 1) :=
        Finset.sum_le_sum fun σ _ =>
          card_filter_truncConsistent_fresh_ge_le (D := D) H G₀ thresh r σ (thresh r + 1)
    _ = _ := by rw [← Finset.sum_mul, sum_card_truncConsistent_eq_sum_card_truncSet]

end ProductSampling

/-! ### Core Live-Set Range-Union Compression Theorem -/

/-- Additive depth-overhead constant `s(d) = ⌈log₂(4 d + 1)⌉ + 3` used in the live-set compression
bound. -/
@[expose] def stretchOverhead (d : ℕ) : ℕ :=
  Nat.clog 2 (4 * d + 1) + 3

/-- The effective upper bound `(m + stretchOverhead d + 1) * (N / n') ^ d` on the output length `M`
of a `d`-round stretch amplifier with effective input width `n'`. -/
@[expose] noncomputable def stretchBound (m d N n' : ℕ) : ℝ :=
  ((m + stretchOverhead d + 1 : ℕ) : ℝ) * ((N : ℝ) / (n' : ℝ)) ^ d

/-- Strict width bound `n' < n` from the live-set sampling inequality
`16 * max A n * q * 2 ^ n' ≤ 2 ^ n`. -/
theorem lt_of_sixteen_mul_pow_le {n n' q A : ℕ} (hq : 1 ≤ q) (hA : 1 ≤ A)
    (hD_le : 16 * max A n * q * 2 ^ n' ≤ 2 ^ n) : n' < n := by
  by_contra hge
  push Not at hge
  have hpow : 2 ^ n ≤ 2 ^ n' := Nat.pow_le_pow_right (by decide) hge
  have hmax1 : 1 ≤ max A n := le_trans hA (le_max_left A n)
  have hmul : 16 * 2 ^ n' ≤ 16 * max A n * q * 2 ^ n' :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have h2pos : 0 < 2 ^ n' := Nat.two_pow_pos n'
  omega

/-- **Core Live-Set Range-Union Compression Theorem** ([Korten2026Stretch]):
For every `d`-round adaptive oracle circuit `H : StretchOracleCircuit n N m M d q` (`q ≥ 1`,
`n < N`, seed length `m`, output length `M`), every base oracle `G₀ : OracleFn n N`, and every
live-set size `T ≥ 1` and effective width `n' ≥ 1` satisfying `16 * max T n * q * 2 ^ n' ≤ 2 ^ n`,
there exists a live set `P ⊆ BitString n` of cardinality at least `T` such that the union of
`H.rangeSet G` over all completions `G` agreeing with `G₀` outside `P` has cardinality at most
`2 ^ (stretchBound m d N n' - 2)`. -/
theorem exists_liveSet_rangeUnion_card_le {n N m M d q T n' : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (hq : 1 ≤ q) (hT : 1 ≤ T) (hn' : 1 ≤ n') (hnN : n < N)
    (hD_le : 16 * max T n * q * 2 ^ n' ≤ 2 ^ n) :
    ∃ P : Finset (BitString n),
      T ≤ P.card ∧
      ((rangeUnionOverLiveSet H G₀ P).card : ℝ) ≤
        (2 : ℝ) ^ (stretchBound m d N n' - 2) := by
  classical
  set D : ℕ := q * 2 ^ n'
  have hDpos_nat : 0 < D := Nat.mul_pos hq (Nat.two_pow_pos n')
  have : NeZero D := ⟨Nat.ne_of_gt hDpos_nat⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos_nat
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hn'pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'
  have hn'_lt_n : n' < n := lt_of_sixteen_mul_pow_le hq hT hD_le
  have hn'N : n' < N := lt_trans hn'_lt_n hnN
  have hgap : 2 * n' + 1 ≤ 2 ^ (N - n') := by
    have h1 : 16 * n * 2 ^ n' ≤ 2 ^ n := by
      calc 16 * n * 2 ^ n'
          ≤ 16 * max T n * 2 ^ n' :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right T n))
        _ ≤ 16 * max T n * q * 2 ^ n' :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hq)
        _ ≤ 2 ^ n := hD_le
    have h2 : 16 * n ≤ 2 ^ (n - n') := by
      rw [← Nat.mul_le_mul_right_iff (Nat.two_pow_pos n'), ← pow_add,
        Nat.sub_add_cancel (le_of_lt hn'_lt_n)]
      exact h1
    have h3 : 2 ^ (n - n') ≤ 2 ^ (N - n') := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set s : ℕ := stretchOverhead d
  set α : ℝ := (N : ℝ) / (n' : ℝ)
  have hα_ge1 : 1 ≤ α := by
    rw [one_le_div hn'pos]
    exact_mod_cast le_of_lt hn'N
  let B : ℕ → ℝ := fun r => ((m + s + 1 : ℕ) : ℝ) * α ^ r - ((s + 1 : ℕ) : ℝ)
  have hB0 : B 0 = (m : ℝ) := by
    simp only [B, pow_zero, mul_one]
    push_cast
    ring
  have hBs_nonneg : ∀ r : ℕ, 0 ≤ B r + (s : ℝ) := by
    intro r
    have hpow1 : (1 : ℝ) ≤ α ^ r := one_le_pow₀ hα_ge1
    have hms : (1 : ℝ) ≤ ((m + s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + s + 1)
    dsimp only [B]
    push_cast
    nlinarith
  let thresh : Fin d → ℕ := fun r => Nat.floor ((B r.val + (s : ℝ)) / (n' : ℝ))
  set Ω : ℝ := (Fintype.card (SampleSpace n D) : ℝ)
  have hΩpos : 0 < Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_bound : ∀ (r : ℕ) (hr : r ≤ d),
      ((∑ ω : SampleSpace n D, (truncSet H G₀ (liveSet ω) thresh r hr).card : ℕ) : ℝ) ≤
        Ω * (2 : ℝ) ^ (B r) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [hB0, Real.rpow_natCast]
      have hcard : ∀ ω : SampleSpace n D,
          (truncSet H G₀ (liveSet ω) thresh 0 (Nat.zero_le d)).card = 2 ^ m := by
        intro ω
        have heq : truncSet H G₀ (liveSet ω) thresh 0 (Nat.zero_le d) = Finset.univ := by
          ext x
          exact ⟨fun _ => mem_univ _, fun _ => mem_truncSet.mpr trivial⟩
        rw [heq, Finset.card_univ]
        change Fintype.card (BitString m) = 2 ^ m
        simp [BitString]
      simp_rw [hcard, Finset.sum_const, card_univ, smul_eq_mul]
      push_cast
      dsimp only [Ω]
      ring_nf
      exact le_rfl
    | succ r ih =>
      intro hr
      have hprev := ih (Nat.le_of_succ_le hr)
      have hstep := sum_truncSet_succ_le (D := D) H G₀ thresh r hr
      set rg : ℝ := (2 : ℝ) ^ (N - n')
      have hratio : ((q : ℝ) * (2 : ℝ) ^ N) / (D : ℝ) = rg := by
        dsimp only [D, rg]
        push_cast
        have hN_eq : N = (N - n') + n' := (Nat.sub_add_cancel (le_of_lt hn'N)).symm
        conv_lhs => rw [hN_eq, pow_add]
        field_simp [hqpos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) n').ne']
      simp_rw [hratio] at hstep
      have hrg_gt1 : 1 < rg := by
        have h1 : 2 ≤ 2 ^ (N - n') :=
          le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : (2 : ℝ) ≤ rg := by
          dsimp only [rg]
          exact_mod_cast h1
        linarith
      have hgeo : ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1), rg ^ k ≤
          (rg / (rg - 1)) * rg ^ thresh ⟨r, hr⟩ := by
        rw [geom_sum_eq hrg_gt1.ne']
        have hrg1_pos : 0 < rg - 1 := by linarith
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hrg1_pos, pow_succ']
        linarith
      have hbernoulli : rg / (rg - 1) ≤ (2 : ℝ) ^ (α - 1) :=
        geo_ratio_le_two_rpow hn' hn'N hgap
      have hthresh_le : (thresh ⟨r, hr⟩ : ℝ) ≤ (B r + (s : ℝ)) / (n' : ℝ) :=
        Nat.floor_le (div_nonneg (hBs_nonneg r) hn'pos.le)
      have hpow_thresh : rg ^ thresh ⟨r, hr⟩ ≤ (2 : ℝ) ^ ((B r + (s : ℝ)) * (α - 1)) := by
        have h1 : rg ^ thresh ⟨r, hr⟩ = (2 : ℝ) ^ (((N - n') * thresh ⟨r, hr⟩ : ℕ) : ℝ) := by
          dsimp only [rg]
          rw [← pow_mul, Real.rpow_natCast]
        rw [h1]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        push_cast
        rw [Nat.cast_sub (le_of_lt hn'N)]
        have hα1 : (N : ℝ) - (n' : ℝ) = (n' : ℝ) * (α - 1) := by
          dsimp only [α]
          field_simp [hn'pos.ne']
        rw [hα1]
        have hα1_nonneg : 0 ≤ α - 1 := by linarith
        calc (n' : ℝ) * (α - 1) * (thresh ⟨r, hr⟩ : ℝ)
            ≤ (n' : ℝ) * (α - 1) * ((B r + (s : ℝ)) / (n' : ℝ)) :=
              mul_le_mul_of_nonneg_left hthresh_le (mul_nonneg hn'pos.le hα1_nonneg)
          _ = (B r + (s : ℝ)) * (α - 1) := by field_simp [hn'pos.ne']
      have hsum_le : ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1), rg ^ k ≤
          (2 : ℝ) ^ ((B r + (s : ℝ) + 1) * (α - 1)) := by
        calc ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1), rg ^ k
            ≤ (rg / (rg - 1)) * rg ^ thresh ⟨r, hr⟩ := hgeo
          _ ≤ (2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ ((B r + (s : ℝ)) * (α - 1)) :=
              mul_le_mul hbernoulli hpow_thresh (by positivity) (by positivity)
          _ = (2 : ℝ) ^ ((α - 1) + (B r + (s : ℝ)) * (α - 1)) :=
              (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
          _ = (2 : ℝ) ^ ((B r + (s : ℝ) + 1) * (α - 1)) := by ring_nf
      have hBr_succ : B r + (B r + (s : ℝ) + 1) * (α - 1) = B (r + 1) := by
        dsimp only [B]
        push_cast
        rw [pow_succ]
        ring
      calc ((∑ ω : SampleSpace n D,
            (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card : ℕ) : ℝ)
          ≤ ((∑ ω : SampleSpace n D,
            (truncSet H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr)).card : ℕ) : ℝ) *
              ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1), rg ^ k := hstep
        _ ≤ (Ω * (2 : ℝ) ^ (B r)) * (2 : ℝ) ^ ((B r + (s : ℝ) + 1) * (α - 1)) :=
            mul_le_mul hprev hsum_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = Ω * ((2 : ℝ) ^ (B r) * (2 : ℝ) ^ ((B r + (s : ℝ) + 1) * (α - 1))) := by ring
        _ = Ω * (2 : ℝ) ^ (B r + (B r + (s : ℝ) + 1) * (α - 1)) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = Ω * (2 : ℝ) ^ (B (r + 1)) := by rw [hBr_succ]
  -- Bad Event 1: `|liveSet ω| < T`, cardinality ≤ `Ω / 4`.
  let badSize : Finset (SampleSpace n D) :=
    Finset.univ.filter fun ω => (liveSet ω).card < T
  have hDT : 16 * T * D ≤ 2 ^ n := by
    calc 16 * T * D
        = 16 * T * q * 2 ^ n' := by
          dsimp only [D]
          ring
      _ ≤ 16 * max T n * q * 2 ^ n' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left T n)))
      _ ≤ 2 ^ n := hD_le
  have hbad1 : (badSize.card : ℝ) ≤ Ω / 4 := card_filter_liveSet_lt_le hT hDT
  -- Bad Event 2: some round `r < d` overflows `thresh r`, cardinality `< Ω / 4`.
  let badOver : Finset (SampleSpace n D) :=
    (Finset.univ : Finset (Fin d)).biUnion fun r => overflowSet (D := D) H G₀ thresh r
  have hbad2 : (badOver.card : ℝ) < Ω / 4 := by
    have hle_sum : (badOver.card : ℝ) ≤
        ∑ r : Fin d, ((overflowSet (D := D) H G₀ thresh r).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hround : ∀ r : Fin d,
        ((overflowSet (D := D) H G₀ thresh r).card : ℝ) ≤ Ω * (2 : ℝ) ^ (-(s : ℝ)) := by
      intro r
      have ho := card_overflowSet_le (D := D) H G₀ thresh r
      have he := hexp_bound r.val (Nat.le_of_lt r.isLt)
      have hqD : ((q : ℝ) / (D : ℝ)) ^ (thresh r + 1) =
          (2 : ℝ) ^ (-((n' * (thresh r + 1) : ℕ) : ℝ)) := by
        dsimp only [D]
        have hqD1 : (q : ℝ) / ((q * 2 ^ n' : ℕ) : ℝ) = ((2 : ℝ) ^ n')⁻¹ := by
          push_cast
          field_simp [hqpos.ne']
        rw [hqD1, inv_pow, ← pow_mul, ← Real.rpow_natCast,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have hlt_floor : (B r.val + (s : ℝ)) / (n' : ℝ) < (thresh r : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hmul_floor : B r.val + (s : ℝ) < ((n' * (thresh r + 1) : ℕ) : ℝ) := by
        push_cast
        rw [div_lt_iff₀ hn'pos] at hlt_floor
        linarith
      calc ((overflowSet (D := D) H G₀ thresh r).card : ℝ)
          ≤ (Ω * (2 : ℝ) ^ (B r.val)) * ((q : ℝ) / (D : ℝ)) ^ (thresh r + 1) :=
            ho.trans (mul_le_mul_of_nonneg_right he (by positivity))
        _ = Ω * ((2 : ℝ) ^ (B r.val) * (2 : ℝ) ^ (-((n' * (thresh r + 1) : ℕ) : ℝ))) := by
            rw [hqD]
            ring
        _ = Ω * (2 : ℝ) ^ (B r.val + -((n' * (thresh r + 1) : ℕ) : ℝ)) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ ≤ Ω * (2 : ℝ) ^ (-(s : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hΩpos.le
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    have hsum_le : (badOver.card : ℝ) ≤ (d : ℝ) * (Ω * (2 : ℝ) ^ (-(s : ℝ))) := by
      calc (badOver.card : ℝ)
          ≤ ∑ _r : Fin d, Ω * (2 : ℝ) ^ (-(s : ℝ)) :=
            hle_sum.trans (Finset.sum_le_sum fun r _ => hround r)
        _ = (d : ℝ) * (Ω * (2 : ℝ) ^ (-(s : ℝ))) := by
            rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4d_lt : (4 * d : ℝ) < (2 : ℝ) ^ (s : ℝ) := by
      rw [Real.rpow_natCast]
      have h1 : 4 * d + 1 ≤ 2 ^ Nat.clog 2 (4 * d + 1) := Nat.le_pow_clog (by decide) _
      have h2 : 4 * d < 2 ^ s := by
        dsimp only [s, stretchOverhead]
        rw [pow_add]
        omega
      exact_mod_cast h2
    have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ (s : ℝ) := by positivity
    have hinv : (d : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) < 1 / 4 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
        div_lt_div_iff₀ h2s_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    calc (badOver.card : ℝ)
        ≤ (d : ℝ) * (Ω * (2 : ℝ) ^ (-(s : ℝ))) := hsum_le
      _ = Ω * ((d : ℝ) * (2 : ℝ) ^ (-(s : ℝ))) := by ring
      _ < Ω * (1 / 4) := mul_lt_mul_of_pos_left hinv hΩpos
      _ = Ω / 4 := by ring
  -- Bad Event 3: `|truncSet d (liveSet ω)| > 4 * 2 ^ (B d)`, cardinality ≤ `Ω / 4`.
  let badCard : Finset (SampleSpace n D) :=
    Finset.univ.filter fun ω =>
      4 * (2 : ℝ) ^ (B d) < ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ)
  have hbad3 : (badCard.card : ℝ) ≤ Ω / 4 := by
    have h2Bpos : 0 < (2 : ℝ) ^ (B d) := by positivity
    have hmarkov : (badCard.card : ℝ) * (4 * (2 : ℝ) ^ (B d)) ≤ Ω * (2 : ℝ) ^ (B d) := by
      have h1 := Finset.card_filter_mul_le_sum (Finset.univ : Finset (SampleSpace n D))
        (fun ω => 4 * (2 : ℝ) ^ (B d) < ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ))
        (fun ω => ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (fun _ _ h => le_of_lt h)
      have hcast : (∑ ω : SampleSpace n D,
            ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ)) =
          ((∑ ω : SampleSpace n D,
            (truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℕ) : ℝ) := by
        norm_cast
      exact h1.trans (hcast ▸ hexp_bound d le_rfl)
    nlinarith
  -- Union bound: `|badSize ∪ badOver ∪ badCard| < Ω`, so a good sample `ω` exists.
  have hunion_lt : ((badSize ∪ badOver ∪ badCard).card : ℝ) < Ω := by
    have h1 : (badSize ∪ badOver ∪ badCard).card ≤ badSize.card + badOver.card + badCard.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h1r : ((badSize ∪ badOver ∪ badCard).card : ℝ) ≤
        (badSize.card : ℝ) + (badOver.card : ℝ) + (badCard.card : ℝ) := by exact_mod_cast h1
    linarith
  have hunion_lt_nat : (badSize ∪ badOver ∪ badCard).card <
      (Finset.univ : Finset (SampleSpace n D)).card := by
    rw [card_univ]
    dsimp only [Ω] at hunion_lt
    exact_mod_cast hunion_lt
  obtain ⟨ω, -, hω_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt_nat
  have hω_size : T ≤ (liveSet ω).card := by
    by_contra hlt
    push Not at hlt
    exact hω_not (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hlt⟩)))
  have hω_no : ∀ (r : Fin d) (σ : RoundTranscript m q N r.val),
      TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ →
      (H.freshQueries r σ ∩ liveSet ω).card ≤ thresh r := by
    intro r σ hσ
    by_contra hgt
    push Not at hgt
    exact hω_not (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨r, mem_univ _, mem_overflowSet.mpr ⟨σ, hσ, hgt⟩⟩)))
  have hω_card : ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ) ≤ 4 * (2 : ℝ) ^ (B d) := by
    by_contra hgt
    push Not at hgt
    exact hω_not (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hgt⟩))
  refine ⟨liveSet ω, hω_size, ?_⟩
  have hcov : ((rangeUnionOverLiveSet H G₀ (liveSet ω)).card : ℝ) ≤
      ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ) := by
    exact_mod_cast card_rangeUnionOverLiveSet_le_truncSet H G₀ (liveSet ω) thresh hω_no
  have h4B : 4 * (2 : ℝ) ^ (B d) ≤ (2 : ℝ) ^ (stretchBound m d N n' - 2) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    dsimp only [B, stretchBound, α, s]
    have hs3 : (3 : ℝ) ≤ (stretchOverhead d : ℝ) := by
      have : 3 ≤ stretchOverhead d := by
        dsimp only [stretchOverhead]
        omega
      exact_mod_cast this
    push_cast
    linarith
  exact (hcov.trans hω_card).trans h4B

end Cslib.Complexity.RangeAvoidance
