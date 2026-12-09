/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Black-Box Depth Lower Bounds for Stretch Amplification in Range Avoidance

This module formalizes the adaptive-depth range-union compression barrier and its black-box
`FP^{NP}` Range Avoidance stretch-amplification depth lower bounds following [Korten2026Stretch].

## Source-to-Lean parameter mapping

Relative to [Korten2026Stretch]:
* Base expanding oracle `G : {0,1}^n → {0,1}^N` (`n < N`) is `G : OracleFn n N`.
* Adaptive `d`-round stretch-amplifying oracle circuit mapping `{0,1}^m → {0,1}^M` with `q`
  parallel oracle queries per round is `H : StretchOracleCircuit n N m M d q`.
* Adaptive `T`-query `FP^{NP^G}` Range Avoidance reduction querying witness-width-`w` `NP^G`
  predicates is `R : BitString M → NPOracleTree n N w T`.
* Live-set size lower bound (`T` in the core compression theorem, `T * w + 1` in the `NPOracleTree`
  diagonalization) and effective compressed input width `n'` satisfy
  `16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n`.

## Proof architecture

1. **Adaptive-round oracle circuits (`StretchOracleCircuit`):**
   A `d`-round computation maintains a recursive transcript `RoundTranscript m q N r` recording the
   `m`-bit seed and the `r` batches of `q` oracle answers received so far. In round `r < d`,
   `roundQueries` issues `q` parallel queries in `BitString n` determined by the current transcript;
   after round `d`, `finalOutput` outputs a string in `BitString M`.
2. **Exact live-set consistency and truncated transcript counting (`ConsistentTranscript`,
   `TruncConsistent`):**
   Given a base oracle `G₀ : OracleFn n N` and a subset `P : Finset (BitString n)` of live inputs,
   a transcript `σ` is consistent with `(G₀, P)` if it arises from some completion `G` agreeing with
   `G₀` outside `P`. Crucially:
   * `ConsistentTranscript` and `TruncConsistent` at round `r` depend only on
     `P ∩ prevQueries r σ`, which is disjoint from `freshQueries r σ`.
   * Each consistent round-`r` transcript branches to at most `2 ^ (k * N)` consistent
     round-`(r + 1)` transcripts when `k = (freshQueries r σ ∩ P).card`.
3. **Random live-set product sampling (`liveSet` over `BitString n → Fin D`):**
   Sampling `ω : BitString n → Fin D` uniformly puts each input in `P(ω) = {u | ω u = 0}`
   independently with exact probability `1 / D`, without measure theory. Truncating fresh hits in
   round `r` at `thresh r = ⌊(B r + s) / n'⌋` where
   `B r = (m + s + 1) * (N / n') ^ r - (s + 1)` and `D = q * 2 ^ n'` yields the exact telescoping
   recurrence `E (r + 1) ≤ 2 ^ B (r + 1)` via Bernoulli's inequality on the geometric-series factor,
   while Markov and Chebyshev bounds jointly guarantee a live set `P` of size at least `T` whose
   range union across all completions `G` agreeing with `G₀` outside `P` has size at most
   `2 ^ ((m + s + 1) * (N / n') ^ d - 2)` (`exists_liveSet_rangeUnion_card_le`).
4. **Black-box Range Avoidance (`FP^{NP}`) depth lower bounds:**
   * Oracle diagonalization (`exists_oracle_defeating_npOracleReduction`) and general stretch bound
     (`avoid_stretch_depth_lb`, `avoid_stretch_depth_lb_explicit`): any `H` admitting a valid
     `NPOracleTree` Range Avoidance reduction obeys
     `M < (m + ⌈log₂(4 d + 1)⌉ + 4) * (N / n') ^ d`.
   * Composed parameter-regime corollaries:
     - Minimal stretch (`N = n + 1`, `M ≥ 2 * m`): `n' < 4 * d * (n + 1 - n')`
       (`avoid_depth_lb_minimal_stretch`), giving `d = Ω(n / log(n q T w))`.
     - Doubling stretch (`N = 2 * n`, `M ≥ m ^ 2`): `m < 2 ^ (2 * d + 1)` and `Nat.log 2 m ≤ 2 * d`
       (`avoid_depth_lb_doubling_stretch`, an arithmetic specialization of `avoid_stretch_depth_lb`;
       no formalized depth-`d` doubling circuit in this file inhabits `M ≥ m ^ 2`, as the
       formalized doubling witnesses below cover only `d ≤ 2`).
   * **Comparison with trivial counting:** Trivial counting yields
     `M ≤ m + min (T * w + 1) (d * q) * N`. `avoid_stretch_depth_lb` and trivial counting are
     incomparable: in the small-depth / multi-query regime (e.g., at `n = 64, N = 65, m = 256,
     d = 1, q = T = 4, w = 1, n' = 52`), `avoid_stretch_depth_lb` proves `M ≤ 328` versus the
     trivial counting bound `516` (`256 + 4 * 65`), while the concrete witness
     `parallelStretchCircuit 4 64 65` realizes `M = 260`; conversely, when `q = 1` and `d` is
     large (e.g., `iteratedMinimalStretchCircuit 64 64`), trivial counting (`M ≤ 4224`) is
     sharper than `stretchBound`.
5. **Concrete upper-bound witnesses with certified `NPOracleTree` reductions:**
   * `d = 1` parallel stretch (`parallelStretchCircuit`: `k * n → k * N`, `q = k`).
   * `d = 2` two-round doubling composition (`ggmTwoRoundCircuit`: `n → 4 * n`, `q = 2`).
   * `d`-round linear-depth minimal-stretch composition (`iteratedMinimalStretchCircuit`:
     `n → d + n`, `q = 1`, giving `n → 2 * n` at `d = n`).
   Note that for minimal stretch `n → 2 * n`, the proved `d = n` witness leaves a `Θ(log n)` gap
   against our proved `Ω(n / log(n q T w))` lower bound; general depth-`d` doubling composition and
   the `O(n / log n)` minimal-stretch upper bound from [Korten2026Stretch] are not formalized here.

## Scope note

This module formalizes the finite adaptive-query range-union compression barrier, black-box
`FP^{NP}` Range Avoidance depth lower bounds, and concrete `d = 1`, `d = 2`, and `d = n`
oracle-circuit witnesses with certified `NPOracleTree` reductions. Cryptographic PRG/PRF
bounded-adversary reductions, matching `O(n / log n)` minimal-stretch upper bounds, general
depth-`d` doubling composition, relativized Turing-machine oracle separations, and
bounded-arithmetic `S¹₂` consequences from [Korten2026Stretch] are not formalized here.

## References

* [O. Korten, *Tight Depth Lower Bounds for Stretch Amplification*][Korten2026Stretch]
-/

public section

namespace Cslib.Complexity.RangeAvoidance

open Cslib Finset

/-! ### Part 1: Adaptive-Round Black-Box Oracle Circuits -/

/-- A base expanding oracle function mapping `n`-bit inputs to `N`-bit outputs. -/
abbrev OracleFn (n N : ℕ) : Type :=
  BitString n → BitString N

/-- A parallel batch of `q` queries to an `n`-bit-input oracle. -/
abbrev QueryBatch (q n : ℕ) : Type :=
  Fin q → BitString n

/-- A parallel batch of `q` answers from an `N`-bit-output oracle. -/
abbrev AnswerBatch (q N : ℕ) : Type :=
  Fin q → BitString N

/-- Transcript after `r` rounds of `q` parallel `N`-bit oracle answers, starting from an `m`-bit
seed. Defining this recursively avoids dependent casts across round indices. -/
abbrev RoundTranscript (m q N : ℕ) : ℕ → Type
  | 0 => BitString m
  | r + 1 => RoundTranscript m q N r × AnswerBatch q N

/-- A `d`-round adaptive black-box oracle circuit mapping `BitString m → BitString M` by making
`q` parallel queries per round to an oracle `G : OracleFn n N`.

Unlike `Cslib.Circuits.Boolean.SpectralLowerBound.AdaptiveOracleCircuit` (which models sequential
1-bit oracle queries with an explicit non-oracle `B₂` gate-size budget), `StretchOracleCircuit`
tracks only multi-round adaptive query depth `d` and parallel batch width `q` for an arbitrary
expanding oracle `G : BitString n → BitString N`, placing no computational bound on the query
selection or final post-processing maps. -/
structure StretchOracleCircuit (n N m M d q : ℕ) where
  /-- The `q` parallel queries issued in round `r`, determined by the seed and all oracle answers
  from rounds `0, ..., r - 1`. -/
  roundQueries : ∀ r : Fin d, RoundTranscript m q N r.val → QueryBatch q n
  /-- The final `M`-bit output computed from the full `d`-round transcript. -/
  finalOutput : RoundTranscript m q N d → BitString M

/-- Extract the initial `m`-bit seed from a round-`r` transcript. -/
@[expose] def seedOfTranscript {m q N : ℕ} : ∀ {r : ℕ}, RoundTranscript m q N r → BitString m
  | 0, x => x
  | _ + 1, (σ, _) => seedOfTranscript σ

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

/-- The round-`r` transcript produced when running `H` with oracle `G` on seed `x`. -/
@[expose] def trace (H : StretchOracleCircuit n N m M d q) (G : OracleFn n N)
    (x : BitString m) : ∀ r : ℕ, r ≤ d → RoundTranscript m q N r
  | 0, _ => x
  | r + 1, hr =>
    let σ := H.trace G x r (Nat.le_of_succ_le hr)
    (σ, fun j => G (H.roundQueries ⟨r, hr⟩ σ j))

/-- Evaluate the adaptive oracle circuit `H` with oracle `G` on seed `x`. -/
@[expose] def eval (H : StretchOracleCircuit n N m M d q) (G : OracleFn n N)
    (x : BitString m) : BitString M :=
  H.finalOutput (H.trace G x d le_rfl)

/-- The finite range of `H.eval G` inside `BitString M`. -/
@[expose] def rangeSet (H : StretchOracleCircuit n N m M d q) (G : OracleFn n N) :
    Finset (BitString M) :=
  Finset.univ.image (H.eval G)

/-- The seed extracted from `H.trace G x r hr` is `x`. -/
theorem seedOfTranscript_trace (H : StretchOracleCircuit n N m M d q) (G : OracleFn n N)
    (x : BitString m) : ∀ (r : ℕ) (hr : r ≤ d), seedOfTranscript (H.trace G x r hr) = x
  | 0, _ => rfl
  | r + 1, hr => H.seedOfTranscript_trace G x r (Nat.le_of_succ_le hr)

/-- Set of all oracle inputs queried during rounds `0, ..., r - 1` along transcript `σ`. -/
def prevQueries (H : StretchOracleCircuit n N m M d q) :
    ∀ (r : ℕ), r ≤ d → RoundTranscript m q N r → Finset (BitString n)
  | 0, _, _ => ∅
  | r + 1, hr, (σ, _) =>
    H.prevQueries r (Nat.le_of_succ_le hr) σ ∪ Finset.univ.image (H.roundQueries ⟨r, hr⟩ σ)

/-- Set of fresh oracle inputs queried in round `r` along transcript `σ` that were not queried
in any earlier round `< r`. -/
def freshQueries (H : StretchOracleCircuit n N m M d q) (r : Fin d)
    (σ : RoundTranscript m q N r.val) : Finset (BitString n) :=
  Finset.univ.image (H.roundQueries r σ) \ H.prevQueries r.val (Nat.le_of_lt r.isLt) σ

/-- Fresh queries in round `r` are disjoint from `prevQueries r σ`. -/
theorem disjoint_prevQueries_freshQueries (H : StretchOracleCircuit n N m M d q) (r : Fin d)
    (σ : RoundTranscript m q N r.val) :
    Disjoint (H.prevQueries r.val (Nat.le_of_lt r.isLt) σ) (H.freshQueries r σ) :=
  disjoint_sdiff

/-- At most `q` fresh queries are issued in any round. -/
theorem card_freshQueries_le (H : StretchOracleCircuit n N m M d q) (r : Fin d)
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
theorem trace_eq_of_agrees_on_prevQueries (H : StretchOracleCircuit n N m M d q)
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
theorem agrees_on_prevQueries_of_trace_eq (H : StretchOracleCircuit n N m M d q)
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

/-! ### Part 2: Live-Set Agreements, Consistent & Truncated Transcripts -/

/-- Two oracle functions `G₀` and `G` agree on every input outside the live set `P`. -/
@[expose] def AgreesOutside {n N : ℕ} (P : Finset (BitString n)) (G₀ G : OracleFn n N) : Prop :=
  ∀ u : BitString n, u ∉ P → G u = G₀ u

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
def ConsistentTranscript {n N m M d q : ℕ} (H : StretchOracleCircuit n N m M d q)
    (G₀ : OracleFn n N) (P : Finset (BitString n)) (r : ℕ) (hr : r ≤ d)
    (σ : RoundTranscript m q N r) : Prop :=
  ∃ G : OracleFn n N, AgreesOutside P G₀ G ∧ H.trace G (seedOfTranscript σ) r hr = σ

/-- Locality of `ConsistentTranscript`: consistency of `σ` depends only on
`P ∩ H.prevQueries r hr σ`. -/
theorem consistentTranscript_iff_of_inter_eq {n N m M d q : ℕ}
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
theorem card_consistentExtensions_le {n N m M d q : ℕ}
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
def TruncConsistent {n N m M d q : ℕ} (H : StretchOracleCircuit n N m M d q)
    (G₀ : OracleFn n N) (P : Finset (BitString n)) (thresh : Fin d → ℕ) :
    ∀ (r : ℕ), r ≤ d → RoundTranscript m q N r → Prop
  | 0, _, _ => True
  | r + 1, hr, (σ, a) =>
    TruncConsistent H G₀ P thresh r (Nat.le_of_succ_le hr) σ ∧
      ConsistentTranscript H G₀ P (r + 1) hr (σ, a) ∧
      (H.freshQueries ⟨r, hr⟩ σ ∩ P).card ≤ thresh ⟨r, hr⟩

/-- Locality of `TruncConsistent`: it depends only on `P ∩ H.prevQueries r hr σ`. -/
theorem truncConsistent_iff_of_inter_eq {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (thresh : Fin d → ℕ)
    {P₁ P₂ : Finset (BitString n)} :
    ∀ (r : ℕ) (hr : r ≤ d) (σ : RoundTranscript m q N r),
      P₁ ∩ H.prevQueries r hr σ = P₂ ∩ H.prevQueries r hr σ →
      (TruncConsistent H G₀ P₁ thresh r hr σ ↔ TruncConsistent H G₀ P₂ thresh r hr σ)
  | 0, _, _, _ => Iff.rfl
  | r + 1, hr, (σ, a), hinter => by
    have hprev_eq : P₁ ∩ H.prevQueries r (Nat.le_of_succ_le hr) σ =
        P₂ ∩ H.prevQueries r (Nat.le_of_succ_le hr) σ := by
      ext u
      constructor <;> intro hu
      · obtain ⟨huP, huQ⟩ := mem_inter.mp hu
        have h1 : u ∈ P₁ ∩ H.prevQueries (r + 1) hr (σ, a) :=
          mem_inter.mpr ⟨huP, H.prevQueries_subset_succ r hr σ a huQ⟩
        rw [hinter] at h1
        exact mem_inter.mpr ⟨(mem_inter.mp h1).1, huQ⟩
      · obtain ⟨huP, huQ⟩ := mem_inter.mp hu
        have h1 : u ∈ P₂ ∩ H.prevQueries (r + 1) hr (σ, a) :=
          mem_inter.mpr ⟨huP, H.prevQueries_subset_succ r hr σ a huQ⟩
        rw [← hinter] at h1
        exact mem_inter.mpr ⟨(mem_inter.mp h1).1, huQ⟩
    have hfresh_eq : H.freshQueries ⟨r, hr⟩ σ ∩ P₁ = H.freshQueries ⟨r, hr⟩ σ ∩ P₂ := by
      ext u
      constructor <;> intro hu
      · obtain ⟨huF, huP⟩ := mem_inter.mp hu
        have h1 : u ∈ P₁ ∩ H.prevQueries (r + 1) hr (σ, a) :=
          mem_inter.mpr ⟨huP, H.freshQueries_subset_prevQueries_succ r hr σ a huF⟩
        rw [hinter] at h1
        exact mem_inter.mpr ⟨huF, (mem_inter.mp h1).1⟩
      · obtain ⟨huF, huP⟩ := mem_inter.mp hu
        have h1 : u ∈ P₂ ∩ H.prevQueries (r + 1) hr (σ, a) :=
          mem_inter.mpr ⟨huP, H.freshQueries_subset_prevQueries_succ r hr σ a huF⟩
        rw [← hinter] at h1
        exact mem_inter.mpr ⟨huF, (mem_inter.mp h1).1⟩
    simp only [TruncConsistent,
      truncConsistent_iff_of_inter_eq H G₀ thresh r (Nat.le_of_succ_le hr) σ hprev_eq,
      consistentTranscript_iff_of_inter_eq H G₀ hinter, hfresh_eq]

/-- Every truncated-consistent transcript is consistent. -/
theorem truncConsistent_imp_consistent {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (P : Finset (BitString n))
    (thresh : Fin d → ℕ) :
    ∀ (r : ℕ) (hr : r ≤ d) (σ : RoundTranscript m q N r),
      TruncConsistent H G₀ P thresh r hr σ → ConsistentTranscript H G₀ P r hr σ
  | 0, _, _, _ => ⟨G₀, fun _ _ => rfl, rfl⟩
  | _ + 1, _, (_, _), h => h.2.1

/-- If no truncated-consistent transcript ever overflows its round threshold, then every consistent
transcript is truncated-consistent. -/
theorem consistent_imp_truncConsistent_of_no_overflow {n N m M d q : ℕ}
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

/-! ### Part 3: Exact Finite-Product Sampling Over `BitString n → Fin D` -/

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
      · subst hu; exact hp₁.1.2.trans hp₂.1.2.symm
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
      · subst hu; simp [Function.update_self]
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
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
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
      have : (Finset.univ.filter fun v : BitString n => u = v) = {u} := by ext v; simp [eq_comm]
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
      have : ∀ ω : SampleSpace n D, (((liveSet ω).card : ℝ) - μ) ^ 2 =
          ((liveSet ω).card : ℝ) ^ 2 - 2 * μ * ((liveSet ω).card : ℝ) + μ ^ 2 := fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, card_univ, nsmul_eq_mul]
      dsimp only [Ω]
      ring
    rw [hexp, hsum1]
    linarith
  have hmarkov : ((Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T).card : ℝ) *
      (μ / 2) ^ 2 ≤ ∑ ω : SampleSpace n D, (((liveSet ω).card : ℝ) - μ) ^ 2 := by
    calc ((Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T).card : ℝ) *
            (μ / 2) ^ 2
        = ∑ _ω ∈ Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T,
            (μ / 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T,
            (((liveSet ω).card : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hlt : ((liveSet ω).card : ℝ) < (T : ℝ) := by
            exact_mod_cast (mem_filter.mp hω).2
          have hdiff : μ / 2 ≤ μ - ((liveSet ω).card : ℝ) := by linarith
          have hsq : (μ / 2) ^ 2 ≤ (μ - ((liveSet ω).card : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith) hdiff
          linarith [show (((liveSet ω).card : ℝ) - μ) ^ 2 =
            (μ - ((liveSet ω).card : ℝ)) ^ 2 by ring]
      _ ≤ ∑ ω : SampleSpace n D, (((liveSet ω).card : ℝ) - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hcomb : ((Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T).card : ℝ) *
      (μ / 2) ^ 2 ≤ μ * Ω := hmarkov.trans hvar
  have hμpos : 0 < μ := by linarith
  have hsq_ge : 4 * μ ≤ (μ / 2) ^ 2 := by nlinarith
  have hcard_nonneg : (0 : ℝ) ≤
      ((Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T).card : ℝ) :=
    Nat.cast_nonneg _
  nlinarith

/-! ### Part 4: Core Live-Set Range-Union Compression Theorem -/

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
      have h0 := one_add_mul_le_pow (a := -(1 / r)) (by
        have : 1 / r ≤ 1 := by rw [div_le_one hr_pos]; linarith
        linarith) n'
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

/-- One-step truncated transcript count expectation bound over `SampleSpace n D`. -/
private theorem sum_truncSet_succ_le {n N m M d q D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (thresh : Fin d → ℕ) (r : ℕ) (hr : r + 1 ≤ d) :
    ((∑ ω : SampleSpace n D, (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card : ℕ) : ℝ) ≤
      ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr)).card : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1), (((q : ℝ) * (2 : ℝ) ^ N) / (D : ℝ)) ^ k := by
  classical
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hlhs_le :
      (∑ ω : SampleSpace n D, (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card) ≤
      ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
        (Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
          k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card * 2 ^ (k * N) := by
    have hstep_ω : ∀ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card ≤
        ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
          if TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
              (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card = k
          then 2 ^ (k * N) else 0 := by
      intro ω
      have hcard_prod :
          (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card =
          ∑ σ : RoundTranscript m q N r,
            (Finset.univ.filter fun a : AnswerBatch q N =>
              TruncConsistent H G₀ (liveSet ω) thresh (r + 1) hr (σ, a)).card := by
        have h1 : (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card =
            ∑ p : RoundTranscript m q N r × AnswerBatch q N,
              if TruncConsistent H G₀ (liveSet ω) thresh (r + 1) hr p then 1 else 0 := by
          rw [truncSet, Finset.card_filter]
        rw [h1, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.card_filter]
      rw [hcard_prod]
      refine Finset.sum_le_sum fun σ _ => ?_
      by_cases hσ : TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
          (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card ≤ thresh ⟨r, hr⟩
      · set k := (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card
        have hk_mem : k ∈ Finset.range (thresh ⟨r, hr⟩ + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hσ.2)
        have hsum_single : (∑ j ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
            if TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧ k = j
            then 2 ^ (j * N) else 0) = 2 ^ (k * N) := by
          rw [Finset.sum_eq_single k]
          · simp [hσ.1]
          · intro j _ hjk; simp [Ne.symm hjk]
          · intro hnk; exact absurd hk_mem hnk
        rw [hsum_single]
        have hsub : (Finset.univ.filter fun a : AnswerBatch q N =>
              TruncConsistent H G₀ (liveSet ω) thresh (r + 1) hr (σ, a)) ⊆
            (Finset.univ.filter fun a : AnswerBatch q N =>
              ConsistentTranscript H G₀ (liveSet ω) (r + 1) hr (σ, a)) :=
          fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.2.1⟩
        exact (card_le_card hsub).trans (card_consistentExtensions_le H G₀ (liveSet ω) r hr σ
          (truncConsistent_imp_consistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ hσ.1))
      · have hempty : (Finset.univ.filter fun a : AnswerBatch q N =>
            TruncConsistent H G₀ (liveSet ω) thresh (r + 1) hr (σ, a)) = ∅ := by
          ext a
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨h1, -, h3⟩
          exact hσ ⟨h1, h3⟩
        rw [hempty, card_empty]
        exact Nat.zero_le _
    calc (∑ ω : SampleSpace n D, (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card)
        ≤ ∑ ω : SampleSpace n D, ∑ σ : RoundTranscript m q N r,
            ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
              if TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
                  (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card = k
              then 2 ^ (k * N) else 0 := Finset.sum_le_sum fun ω _ => hstep_ω ω
      _ = ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
            (Finset.univ.filter fun ω : SampleSpace n D =>
              TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
              (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card = k).card * 2 ^ (k * N) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            smul_eq_mul]
      _ ≤ ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
            (Finset.univ.filter fun ω : SampleSpace n D =>
              TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
              k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card * 2 ^ (k * N) := by
          refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun k _ => ?_
          refine Nat.mul_le_mul_right _ (card_le_card fun ω hω => ?_)
          simp only [mem_filter, mem_univ, true_and] at hω ⊢
          exact ⟨hω.1, le_of_eq hω.2.symm⟩
  have hreal_term : ∀ (σ : RoundTranscript m q N r) (k : ℕ),
      (((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
          k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card * 2 ^ (k * N) : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card : ℝ) *
        (((q : ℝ) * (2 : ℝ) ^ N) / (D : ℝ)) ^ k := by
    intro σ k
    have hnat := card_filter_inter_liveSet_ge_mul_le (n := n) (D := D)
      (H.prevQueries r (Nat.le_of_succ_le hr) σ) (H.freshQueries ⟨r, hr⟩ σ)
      (H.disjoint_prevQueries_freshQueries ⟨r, hr⟩ σ) k
      (fun ω => TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ)
      (fun ω₁ ω₂ hne => by
        refine truncConsistent_iff_of_inter_eq H G₀ thresh r (Nat.le_of_succ_le hr) σ ?_
        ext u
        simp only [mem_inter, liveSet, mem_filter, mem_univ, true_and]
        exact and_congr_left fun hu => by rw [hne u hu])
    have hfq : (H.freshQueries ⟨r, hr⟩ σ).card ^ k ≤ q ^ k :=
      Nat.pow_le_pow_left (H.card_freshQueries_le ⟨r, hr⟩ σ) k
    have hnat' : (Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
          k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card * D ^ k ≤
        q ^ k * (Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card :=
      hnat.trans (Nat.mul_le_mul_right _ hfq)
    have hcast : ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
          k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card : ℝ) * (D : ℝ) ^ k ≤
        (q : ℝ) ^ k * ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card : ℝ) := by
      exact_mod_cast hnat'
    have hDk_pos : (0 : ℝ) < (D : ℝ) ^ k := pow_pos hDpos k
    have hdiv : ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
          k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card : ℝ) ≤
        ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card : ℝ) *
        ((q : ℝ) / (D : ℝ)) ^ k := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ hDk_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N) ^ k)
    have hpow_eq : ((2 ^ (k * N) : ℕ) : ℝ) = ((2 : ℝ) ^ N) ^ k := by
      rw [Nat.mul_comm k N, pow_mul]
      push_cast
      rfl
    rw [Nat.cast_mul, hpow_eq]
    calc ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
            k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card : ℝ) * ((2 : ℝ) ^ N) ^ k
        ≤ ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card : ℝ) *
            ((q : ℝ) / (D : ℝ)) ^ k * ((2 : ℝ) ^ N) ^ k := hmul
      _ = ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card : ℝ) *
            (((q : ℝ) * (2 : ℝ) ^ N) / (D : ℝ)) ^ k := by
          rw [div_pow, div_pow, mul_pow]; ring
  have hcast_lhs : ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card : ℕ) : ℝ) ≤
      ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
        (((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
          k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card * 2 ^ (k * N) : ℕ) : ℝ) := by
    exact_mod_cast hlhs_le
  have hswap_rhs :
      (∑ σ : RoundTranscript m q N r,
        ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card : ℝ)) =
      ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr)).card : ℕ) : ℝ) := by
    norm_cast
    simp only [truncSet, card_filter]
    exact Finset.sum_comm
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
    _ = _ := by rw [hswap_rhs]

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
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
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
  have h2 : ∀ σ : RoundTranscript m q N r.val,
      ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
          thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card).card : ℝ) ≤
      ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ).card : ℝ) *
        ((q : ℝ) / (D : ℝ)) ^ (thresh r + 1) := by
    intro σ
    have hnat := card_filter_inter_liveSet_ge_mul_le (n := n) (D := D)
      (H.prevQueries r.val (Nat.le_of_lt r.isLt) σ) (H.freshQueries r σ)
      (H.disjoint_prevQueries_freshQueries r σ) (thresh r + 1)
      (fun ω => TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ)
      (fun ω₁ ω₂ hne => by
        refine truncConsistent_iff_of_inter_eq H G₀ thresh r.val (Nat.le_of_lt r.isLt) σ ?_
        ext u
        simp only [mem_inter, liveSet, mem_filter, mem_univ, true_and]
        exact and_congr_left fun hu => by rw [hne u hu])
    have hfq : (H.freshQueries r σ).card ^ (thresh r + 1) ≤ q ^ (thresh r + 1) :=
      Nat.pow_le_pow_left (H.card_freshQueries_le r σ) _
    have hcast : ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
          thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card).card : ℝ) *
          (D : ℝ) ^ (thresh r + 1) ≤
        (q : ℝ) ^ (thresh r + 1) * ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ).card : ℝ) := by
      exact_mod_cast (hnat.trans (Nat.mul_le_mul_right _ hfq))
    have hDk_pos : (0 : ℝ) < (D : ℝ) ^ (thresh r + 1) := pow_pos hDpos _
    rw [div_pow, mul_div_assoc', le_div_iff₀ hDk_pos]
    linarith
  have hswap :
      (∑ σ : RoundTranscript m q N r.val,
        ((Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ).card : ℝ)) =
      ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt)).card : ℕ) : ℝ) := by
    norm_cast
    simp only [truncSet, card_filter]
    exact Finset.sum_comm
  calc ((overflowSet (D := D) H G₀ thresh r).card : ℝ)
      ≤ ∑ σ : RoundTranscript m q N r.val,
          ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
            thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ σ : RoundTranscript m q N r.val,
          ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ).card : ℝ) *
            ((q : ℝ) / (D : ℝ)) ^ (thresh r + 1) := Finset.sum_le_sum fun σ _ => h2 σ
    _ = _ := by rw [← Finset.sum_mul, hswap]

end ProductSampling

/-- Additive depth-overhead constant `s(d) = ⌈log₂(4 d + 1)⌉ + 3` used in the live-set compression
bound. -/
@[expose] def stretchOverhead (d : ℕ) : ℕ :=
  Nat.clog 2 (4 * d + 1) + 3

/-- The effective upper bound `(m + stretchOverhead d + 1) * (N / n') ^ d` on the output length `M`
of a `d`-round stretch amplifier with effective input width `n'`. -/
@[expose] noncomputable def stretchBound (m d N n' : ℕ) : ℝ :=
  ((m + stretchOverhead d + 1 : ℕ) : ℝ) * ((N : ℝ) / (n' : ℝ)) ^ d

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
  -- Derive `n' < n < N` and `2 * n' + 1 ≤ 2 ^ (N - n')` from `hD_le`.
  have hn'_lt_n : n' < n := by
    by_contra hge
    push Not at hge
    have hpow : 2 ^ n ≤ 2 ^ n' := Nat.pow_le_pow_right (by decide) hge
    have hmax1 : 1 ≤ max T n := le_trans hT (le_max_left T n)
    have hmul : 16 * max T n * q * 2 ^ n' ≥ 16 * 2 ^ n' := by
      have : 16 ≤ 16 * max T n * q := by nlinarith
      exact Nat.mul_le_mul_right _ this
    have h2pos : 0 < 2 ^ n' := Nat.two_pow_pos n'
    omega
  have hn'N : n' < N := lt_trans hn'_lt_n hnN
  have hgap : 2 * n' + 1 ≤ 2 ^ (N - n') := by
    have h1 : 16 * n * 2 ^ n' ≤ 2 ^ n := by
      calc 16 * n * 2 ^ n'
          ≤ 16 * max T n * 2 ^ n' := by gcongr; exact le_max_right T n
        _ ≤ 16 * max T n * q * 2 ^ n' := by
            have : 16 * max T n ≤ 16 * max T n * q := Nat.le_mul_of_pos_right _ hq
            exact Nat.mul_le_mul_right _ this
        _ ≤ 2 ^ n := hD_le
    have h2 : 16 * n ≤ 2 ^ (n - n') := by
      rw [← Nat.mul_le_mul_right_iff (Nat.two_pow_pos n'), ← pow_add,
        Nat.sub_add_cancel (le_of_lt hn'_lt_n)]
      exact h1
    have h3 : 2 ^ (n - n') ≤ 2 ^ (N - n') := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Define exponent budget `B r = (m + s + 1) * α ^ r - (s + 1)` and thresholds `thresh r`.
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
  -- Exact telescoping expectation bound: `∑ ω, |truncSet r| ≤ |Ω| * 2 ^ (B r)`.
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
        have h1 : 2 ≤ 2 ^ (N - n') := by
          have : 1 ≤ N - n' := by omega
          exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) this)
        have h2 : (2 : ℝ) ≤ rg := by dsimp only [rg]; exact_mod_cast h1
        linarith
      have hgeo : ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1), rg ^ k ≤
          (rg / (rg - 1)) * rg ^ thresh ⟨r, hr⟩ := by
        rw [geom_sum_eq hrg_gt1.ne']
        have hrg1_pos : 0 < rg - 1 := by linarith
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hrg1_pos]
        rw [pow_succ']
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
          dsimp only [α]; field_simp [hn'pos.ne']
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
        = 16 * T * q * 2 ^ n' := by dsimp only [D]; ring
      _ ≤ 16 * max T n * q * 2 ^ n' := by gcongr; exact le_max_left T n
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
            rw [hqD]; ring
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
      calc (badCard.card : ℝ) * (4 * (2 : ℝ) ^ (B d))
          = ∑ _ω ∈ badCard, (4 * (2 : ℝ) ^ (B d)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ badCard, ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ) :=
            Finset.sum_le_sum fun ω hω => le_of_lt (mem_filter.mp hω).2
        _ ≤ ∑ ω : SampleSpace n D, ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
        _ = ((∑ ω : SampleSpace n D,
              (truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℕ) : ℝ) := by
            norm_cast
        _ ≤ Ω * (2 : ℝ) ^ (B d) := hexp_bound d le_rfl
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
      have : 3 ≤ stretchOverhead d := by dsimp only [stretchOverhead]; omega
      exact_mod_cast this
    push_cast
    linarith
  exact (hcov.trans hω_card).trans h4B

/-! ### Part 5: Arithmetic Parameter-Regime Helpers -/

/-- Helper relating `Nat.clog 2` to the live-set sampling inequality
`16 * max T n * q * 2 ^ n' ≤ 2 ^ n`. -/
theorem liveSet_budget_of_clog_lt {n q T : ℕ}
    (h : Nat.clog 2 (16 * max T n * q) < n) :
    1 ≤ n - Nat.clog 2 (16 * max T n * q) ∧
      16 * max T n * q * 2 ^ (n - Nat.clog 2 (16 * max T n * q)) ≤ 2 ^ n := by
  refine ⟨by omega, ?_⟩
  have hclog : 16 * max T n * q ≤ 2 ^ Nat.clog 2 (16 * max T n * q) :=
    Nat.le_pow_clog (by decide) _
  calc 16 * max T n * q * 2 ^ (n - Nat.clog 2 (16 * max T n * q))
      ≤ 2 ^ Nat.clog 2 (16 * max T n * q) * 2 ^ (n - Nat.clog 2 (16 * max T n * q)) :=
        Nat.mul_le_mul_right _ hclog
    _ = 2 ^ (Nat.clog 2 (16 * max T n * q) + (n - Nat.clog 2 (16 * max T n * q))) :=
        (pow_add 2 _ _).symm
    _ = 2 ^ n := by rw [Nat.add_sub_cancel' (le_of_lt h)]

/-- Pure arithmetic helper deriving `n' < 4 * d * (n + 1 - n')` from the stretch inequality
`(M : ℝ) < stretchBound m d (n + 1) n'` in the minimal-stretch (`N = n + 1`, `2 * m ≤ M`) regime.
See `avoid_depth_lb_minimal_stretch` for the composed Range Avoidance depth lower bound. -/
theorem depth_lb_minimal_stretch_of_lt_stretchBound {n m M d n' : ℕ}
    (hm : 1 ≤ m) (hM : 2 * m ≤ M) (hov : 2 * (stretchOverhead d + 1) ≤ m)
    (hn' : 1 ≤ n') (hn'_le : n' ≤ n)
    (hbound : (M : ℝ) < stretchBound m d (n + 1) n') :
    n' < 4 * d * (n + 1 - n') := by
  have hn'pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfactor : ((m + stretchOverhead d + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) := by
    have h1 : 2 * (m + stretchOverhead d + 1) ≤ 3 * m := by omega
    have h2 : (2 : ℝ) * ((m + stretchOverhead d + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast h1
    linarith
  have hMreal : 2 * (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpow_gt : (4 / 3 : ℝ) < (((n + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d := by
    dsimp only [stretchBound] at hbound
    have hpow_nonneg : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d := by positivity
    have h1 : 2 * (m : ℝ) < (3 / 2 : ℝ) * (m : ℝ) * (((n + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d := by
      have h2 := mul_le_mul_of_nonneg_right hfactor hpow_nonneg
      linarith
    nlinarith
  have hstep_le : ((n + 1 : ℕ) : ℝ) / (n' : ℝ) ≤
      Real.exp (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ)) := by
    have heq : ((n + 1 : ℕ) : ℝ) / (n' : ℝ) = ((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : n' ≤ n + 1)]
      field_simp [hn'pos.ne']
      ring
    rw [heq]
    exact Real.add_one_le_exp _
  have hpow_exp : (((n + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d ≤
      Real.exp ((d : ℝ) * (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ))) := by
    calc (((n + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d
        ≤ (Real.exp (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ))) ^ d :=
          pow_le_pow_left₀ (by positivity) hstep_le d
      _ = Real.exp ((d : ℝ) * (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ))) := by
          rw [← Real.exp_natCast_mul]
  have hexp_gt : (4 / 3 : ℝ) < Real.exp ((d : ℝ) * (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ))) :=
    lt_of_lt_of_le hpow_gt hpow_exp
  have hlog_lt : Real.log (4 / 3 : ℝ) < (d : ℝ) * (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ)) := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 4 / 3) hexp_gt
    rwa [Real.log_exp] at h
  have hlog43 : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := by
    have he1 : Real.exp 1 < (4 / 3 : ℝ) ^ (4 : ℕ) := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) he1
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hreal_final : (n' : ℝ) < 4 * (d : ℝ) * ((n + 1 - n' : ℕ) : ℝ) := by
    have hlt : (1 / 4 : ℝ) < (d : ℝ) * (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ)) :=
      lt_trans hlog43 hlog_lt
    rw [mul_div_assoc', lt_div_iff₀ hn'pos] at hlt
    linarith
  exact_mod_cast hreal_final

/-- Pure arithmetic helper deriving `m < 2 ^ (2 * d + 1)` and `Nat.log 2 m ≤ 2 * d` from the
stretch inequality `(M : ℝ) < stretchBound m d (2 * n) n'` in the doubling-stretch
(`N = 2 * n`, `m ^ 2 ≤ M`) regime. See `avoid_depth_lb_doubling_stretch` for the composed Range
Avoidance depth lower bound. -/
theorem depth_lb_doubling_stretch_of_lt_stretchBound {n m M d n' : ℕ}
    (hm : 1 ≤ m) (hM : m ^ 2 ≤ M) (hov : stretchOverhead d + 1 ≤ m)
    (hn' : 1 ≤ n') (hn'_half : n ≤ 2 * n')
    (hbound : (M : ℝ) < stretchBound m d (2 * n) n') :
    m < 2 ^ (2 * d + 1) ∧ Nat.log 2 m ≤ 2 * d := by
  have hn'pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hratio : ((2 * n : ℕ) : ℝ) / (n' : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hn'pos]
    have h1 : 2 * n ≤ 4 * n' := by omega
    have h2 : ((2 * n : ℕ) : ℝ) ≤ 4 * (n' : ℝ) := by exact_mod_cast h1
    linarith
  have hfactor : ((m + stretchOverhead d + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have h1 : m + stretchOverhead d + 1 ≤ 2 * m := by omega
    exact_mod_cast h1
  have hMreal : (m : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hM
  have hlt_real : (m : ℝ) ^ 2 < 2 * (m : ℝ) * (4 : ℝ) ^ d := by
    dsimp only [stretchBound] at hbound
    have hpow : (((2 * n : ℕ) : ℝ) / (n' : ℝ)) ^ d ≤ (4 : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) hratio d
    have h1 : ((m + stretchOverhead d + 1 : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) / (n' : ℝ)) ^ d ≤
        (2 * (m : ℝ)) * (4 : ℝ) ^ d :=
      mul_le_mul hfactor hpow (by positivity) (by positivity)
    linarith
  have hm_lt_real : (m : ℝ) < (2 : ℝ) * (4 : ℝ) ^ d := by nlinarith
  have hm_lt_nat : m < 2 * 4 ^ d := by exact_mod_cast hm_lt_real
  have hpow_eq : 2 * 4 ^ d = 2 ^ (2 * d + 1) := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4, ← pow_mul, pow_succ']
  rw [hpow_eq] at hm_lt_nat
  refine ⟨hm_lt_nat, ?_⟩
  have hlt_log := Nat.log_lt_of_lt_pow (by omega : m ≠ 0) hm_lt_nat
  omega

/-! ### Part 6: Black-Box `Avoid` / `FP^{NP}` Depth Lower Bounds -/

/-- An oracle predicate `φ : OracleFn n N → Bool` has **witness query-width at most `w`** if every
accepting oracle `G` admits a certificate set `W` of at most `w` oracle inputs whose values lock
`φ G' = true`. Every nondeterministic oracle query running in time `w` satisfies this property. -/
@[expose] def HasWitnessWidth {n N : ℕ} (w : ℕ) (φ : OracleFn n N → Bool) : Prop :=
  ∀ G : OracleFn n N, φ G = true →
    ∃ W : Finset (BitString n), W.card ≤ w ∧
      ∀ G' : OracleFn n N, (∀ u ∈ W, G' u = G u) → φ G' = true

/-- An adaptive `t`-query `FP^{NP^G}` decision tree making sequential queries to witness-width-`w`
`NP^G` predicates and outputting a candidate non-range string in `BitString N`. -/
inductive NPOracleTree (n N w : ℕ) : ℕ → Type
  /-- Halt and output the candidate string `z : BitString N`. -/
  | output (z : BitString N) : NPOracleTree n N w 0
  /-- Issue a witness-width-`w` `NP^G` query `φ` and branch adaptively on the Boolean answer. -/
  | query {t : ℕ} (φ : OracleFn n N → Bool) (hφ : HasWitnessWidth w φ)
      (onTrue onFalse : NPOracleTree n N w t) : NPOracleTree n N w (t + 1)

namespace NPOracleTree

/-- Evaluate an `NPOracleTree` relative to oracle `G : OracleFn n N`. -/
@[expose] def eval {n N w : ℕ} (G : OracleFn n N) : ∀ {t : ℕ}, NPOracleTree n N w t → BitString N
  | 0, output z => z
  | _ + 1, query φ _ onTrue onFalse =>
    if φ G then eval G onTrue else eval G onFalse

/-- Reindex the query-depth parameter of an `NPOracleTree` along an equality `t₁ = t₂`. -/
@[expose] def castDepth {n N w t₁ t₂ : ℕ} (h : t₁ = t₂) (tree : NPOracleTree n N w t₁) :
    NPOracleTree n N w t₂ :=
  h ▸ tree

/-- Reindexing depth does not alter `NPOracleTree.eval`. -/
theorem eval_castDepth {n N w t₁ t₂ : ℕ} (G : OracleFn n N) (h : t₁ = t₂)
    (tree : NPOracleTree n N w t₁) : (tree.castDepth h).eval G = tree.eval G := by
  subst h
  rfl

/-- Constant `k`-query `NPOracleTree` always outputting `z : BitString N` (using dummy queries of
witness-width `0 ≤ w`). -/
@[expose] def constTree {n N w : ℕ} : ∀ (k : ℕ), BitString N → NPOracleTree n N w k
  | 0, z => output z
  | k + 1, z =>
    query (fun _ => true) (fun _ _ => ⟨∅, by simp, fun _ _ => rfl⟩) (constTree k z) (constTree k z)

/-- `constTree k z` always evaluates to `z`. -/
theorem eval_constTree {n N w : ℕ} (G : OracleFn n N) (k : ℕ) (z : BitString N) :
    (constTree (n := n) (w := w) k z).eval G = z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (if true then (constTree (n := n) (w := w) k z).eval G
      else (constTree (n := n) (w := w) k z).eval G) = z
    simpa only [↓reduceIte] using ih

/-- **Adaptive `NP^G` Witness-Locking Lemma:**
On any live set `P` of size at least `t * w + 1`, a `t`-query witness-width-`w` `NPOracleTree` can
be locked to a single constant output `z` by fixing at most `t * w` entries of `P`, leaving a
nonempty live subset `P' ⊆ P` (`1 ≤ P'.card`) whose values remain completely free. -/
theorem exists_locked_eval {n N w : ℕ} :
    ∀ {t : ℕ} (tree : NPOracleTree n N w t) (G₀ : OracleFn n N) (P : Finset (BitString n)),
      t * w + 1 ≤ P.card →
      ∃ (P' : Finset (BitString n)) (G₁ : OracleFn n N) (z : BitString N),
        P' ⊆ P ∧ 1 ≤ P'.card ∧ AgreesOutside P G₀ G₁ ∧
        ∀ G : OracleFn n N, AgreesOutside P' G₁ G → tree.eval G = z
  | 0, output z, G₀, P, hP =>
    ⟨P, G₀, z, Subset.rfl, by simpa using hP, fun _ _ => rfl, fun _ _ => rfl⟩
  | t + 1, query φ hφ onTrue onFalse, G₀, P, hP => by
    classical
    by_cases hex : ∃ G : OracleFn n N, AgreesOutside P G₀ G ∧ φ G = true
    · obtain ⟨G, hGout, hGtrue⟩ := hex
      obtain ⟨W, hWcard, hWlock⟩ := hφ G hGtrue
      let Pnext : Finset (BitString n) := P \ W
      let Gnext : OracleFn n N := fun u => if u ∈ W then G u else G₀ u
      have hPnext_card : t * w + 1 ≤ Pnext.card := by
        have hs : P.card - W.card ≤ (P \ W).card := le_card_sdiff W P
        have hstep : (t + 1) * w = t * w + w := by ring
        dsimp only [Pnext]
        omega
      obtain ⟨P', G₁, z, hP'sub, hP'1, hG₁out, heval⟩ :=
        exists_locked_eval onTrue Gnext Pnext hPnext_card
      refine ⟨P', G₁, z, hP'sub.trans sdiff_subset, hP'1, ?_, fun G' hG' => ?_⟩
      · intro u huNotP
        have huNotPnext : u ∉ Pnext := fun h => huNotP (sdiff_subset h)
        rw [hG₁out u huNotPnext]
        dsimp only [Gnext]
        by_cases huW : u ∈ W
        · simp only [huW, ↓reduceIte]
          exact hGout u huNotP
        · simp only [huW, ↓reduceIte]
      · have hφG' : φ G' = true := by
          refine hWlock G' fun u huW => ?_
          have huNotPnext : u ∉ Pnext := fun h => (mem_sdiff.mp h).2 huW
          have huNotP' : u ∉ P' := fun h => huNotPnext (hP'sub h)
          rw [hG' u huNotP', hG₁out u huNotPnext]
          simp [Gnext, huW]
        simp only [eval, hφG', ↓reduceIte]
        exact heval G' hG'
    · push Not at hex
      have hP_le : t * w + 1 ≤ P.card := by
        have hstep : (t + 1) * w = t * w + w := by ring
        omega
      obtain ⟨P', G₁, z, hP'sub, hP'1, hG₁out, heval⟩ :=
        exists_locked_eval onFalse G₀ P hP_le
      refine ⟨P', G₁, z, hP'sub, hP'1, hG₁out, fun G' hG' => ?_⟩
      have hG'out : AgreesOutside P G₀ G' := fun u huNotP => by
        have huNotP' : u ∉ P' := fun h => huNotP (hP'sub h)
        rw [hG' u huNotP', hG₁out u huNotP]
      have hφG' : φ G' = false := Bool.eq_false_iff.mpr (hex G' hG'out)
      simp only [eval, hφG', Bool.false_eq_true, ↓reduceIte]
      exact heval G' hG'

end NPOracleTree

/-- **Oracle Diagonalization Defeating Any Black-Box `FP^{NP}` Range-Avoidance Stretch Reduction**
([Korten2026Stretch]):
For a `d`-round `StretchOracleCircuit n N m M d q` `H` (`q ≥ 1`, `n < N`, oracle
`G : OracleFn n N`) and an adaptive `T`-query witness-width-`w` `NP^G` reduction
`R : BitString M → NPOracleTree n N w T`, whenever `stretchBound m d N n' ≤ M` and
`16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n` (`1 ≤ n'`), there exist an oracle `G : OracleFn n N`
and a valid non-range string `y ∉ H.rangeSet G` such that `(R y).eval G` lies in `Set.range G` (so
`R` fails to solve Range Avoidance for `G`). -/
theorem exists_oracle_defeating_npOracleReduction {n N m M d q T w n' : ℕ}
    (H : StretchOracleCircuit n N m M d q)
    (R : BitString M → NPOracleTree n N w T)
    (hq : 1 ≤ q) (hn' : 1 ≤ n') (hnN : n < N)
    (hD_le : 16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n)
    (hM : stretchBound m d N n' ≤ (M : ℝ)) :
    ∃ (G : OracleFn n N) (y : BitString M),
      y ∉ H.rangeSet G ∧ ∃ u : BitString n, G u = (R y).eval G := by
  let G₀ : OracleFn n N := fun _ _ => false
  obtain ⟨P, hPcard, hUcard⟩ := exists_liveSet_rangeUnion_card_le H G₀ hq
    (Nat.succ_pos _) hn' hnN hD_le
  have hU_lt : (rangeUnionOverLiveSet H G₀ P).card < (Finset.univ : Finset (BitString M)).card := by
    have h1 : (2 : ℝ) ^ (stretchBound m d N n' - 2) ≤ (2 : ℝ) ^ ((M : ℝ) - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    have h2 : (2 : ℝ) ^ ((M : ℝ) - 2) = (2 : ℝ) ^ M / 4 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      norm_num
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hlt_real : ((rangeUnionOverLiveSet H G₀ P).card : ℝ) < (2 : ℝ) ^ M := by
      have hle : ((rangeUnionOverLiveSet H G₀ P).card : ℝ) ≤ (2 : ℝ) ^ M / 4 :=
        hUcard.trans (h1.trans_eq h2)
      linarith
    have hlt_nat : (rangeUnionOverLiveSet H G₀ P).card < 2 ^ M := by exact_mod_cast hlt_real
    simpa [BitString] using hlt_nat
  obtain ⟨y, -, hyNotU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt
  obtain ⟨P', G₁, z, hP'sub, hP'1, hG₁out, heval⟩ :=
    (R y).exists_locked_eval G₀ P hPcard
  obtain ⟨uStar, huStar⟩ := Finset.card_pos.mp hP'1
  let Gstar : OracleFn n N := Function.update G₁ uStar z
  have hGstar_out_P' : AgreesOutside P' G₁ Gstar := fun u huNotP' => by
    have hne : u ≠ uStar := fun h => huNotP' (h ▸ huStar)
    simp [Gstar, Function.update_of_ne hne]
  have hGstar_out_P : AgreesOutside P G₀ Gstar := fun u huNotP => by
    have huNotP' : u ∉ P' := fun h => huNotP (hP'sub h)
    rw [hGstar_out_P' u huNotP', hG₁out u huNotP]
  refine ⟨Gstar, y, ?_, uStar, ?_⟩
  · intro hyG
    exact hyNotU (mem_rangeUnionOverLiveSet.mpr ⟨Gstar, hGstar_out_P, hyG⟩)
  · rw [heval Gstar hGstar_out_P']
    simp [Gstar]

/-- **Black-Box Range Avoidance Depth Lower Bound (`FP^{NP}` Reductions)**
([Korten2026Stretch]):
If a `d`-round `StretchOracleCircuit n N m M d q` `H` (`q ≥ 1`, `n < N`) admits a valid black-box
`FP^{NP}` reduction `R : BitString M → NPOracleTree n N w T` mapping every non-range string
`y ∉ H.rangeSet G` to a non-range string `(R y).eval G ∉ Set.range G` for every oracle
`G : OracleFn n N`, then `(M : ℝ) < stretchBound m d N n'` for every effective width `n' ≥ 1` with
`16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n`. -/
theorem avoid_stretch_depth_lb {n N m M d q T w n' : ℕ}
    (H : StretchOracleCircuit n N m M d q)
    (R : BitString M → NPOracleTree n N w T)
    (hq : 1 ≤ q) (hn' : 1 ≤ n') (hnN : n < N)
    (hD_le : 16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n)
    (hvalid : ∀ (G : OracleFn n N) (y : BitString M),
      y ∉ H.rangeSet G → ∀ u : BitString n, G u ≠ (R y).eval G) :
    (M : ℝ) < stretchBound m d N n' := by
  by_contra hge
  push Not at hge
  obtain ⟨G, y, hyNot, u, hu⟩ :=
    exists_oracle_defeating_npOracleReduction H R hq hn' hnN hD_le hge
  exact hvalid G y hyNot u hu

/-- Explicit logarithmic-slack form of `avoid_stretch_depth_lb` ([Korten2026Stretch]), instantiating
`n' = n - ⌈log₂(16 * max (T * w + 1) n * q)⌉` for `H : StretchOracleCircuit n N m M d q` and
`R : BitString M → NPOracleTree n N w T`. -/
theorem avoid_stretch_depth_lb_explicit {n N m M d q T w : ℕ}
    (H : StretchOracleCircuit n N m M d q)
    (R : BitString M → NPOracleTree n N w T)
    (hq : 1 ≤ q) (hnN : n < N)
    (hclog : Nat.clog 2 (16 * max (T * w + 1) n * q) < n)
    (hvalid : ∀ (G : OracleFn n N) (y : BitString M),
      y ∉ H.rangeSet G → ∀ u : BitString n, G u ≠ (R y).eval G) :
    (M : ℝ) < stretchBound m d N (n - Nat.clog 2 (16 * max (T * w + 1) n * q)) := by
  obtain ⟨hn', hD_le⟩ := liveSet_budget_of_clog_lt hclog
  exact avoid_stretch_depth_lb H R hq hn' hnN hD_le hvalid

/-- **Black-Box Range Avoidance Depth Lower Bound for Minimal Stretch (`N = n + 1`, `M ≥ 2 * m`)**
([Korten2026Stretch]):
If a `d`-round `StretchOracleCircuit n (n + 1) m M d q` `H` (`q ≥ 1`, `m ≥ 1`, `2 * m ≤ M`,
`2 * (stretchOverhead d + 1) ≤ m`) admits a valid black-box `FP^{NP}` reduction
`R : BitString M → NPOracleTree n (n + 1) w T` relative to every minimal-stretch oracle
`G : OracleFn n (n + 1)`, then `n' < 4 * d * (n + 1 - n')` for every `n' ≥ 1` satisfying
`16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n`. Choosing `n' = n - O(log(n * q * T * w))` yields
`d = Ω(n / log(n * q * T * w))`. -/
theorem avoid_depth_lb_minimal_stretch {n m M d q T w n' : ℕ}
    (H : StretchOracleCircuit n (n + 1) m M d q)
    (R : BitString M → NPOracleTree n (n + 1) w T)
    (hq : 1 ≤ q) (hm : 1 ≤ m) (hM : 2 * m ≤ M)
    (hov : 2 * (stretchOverhead d + 1) ≤ m)
    (hn' : 1 ≤ n')
    (hD_le : 16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n)
    (hvalid : ∀ (G : OracleFn n (n + 1)) (y : BitString M),
      y ∉ H.rangeSet G → ∀ u : BitString n, G u ≠ (R y).eval G) :
    n' < 4 * d * (n + 1 - n') := by
  have hn'_le : n' ≤ n := by
    by_contra hgt
    push Not at hgt
    have hpow : 2 ^ n ≤ 2 ^ n' := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
    have hmax1 : 1 ≤ max (T * w + 1) n := le_trans (Nat.succ_pos _) (le_max_left _ _)
    have hmul : 16 * 2 ^ n' ≤ 16 * max (T * w + 1) n * q * 2 ^ n' := by
      have : 16 ≤ 16 * max (T * w + 1) n * q := by nlinarith
      exact Nat.mul_le_mul_right _ this
    have h2pos : 0 < 2 ^ n' := Nat.two_pow_pos n'
    omega
  exact depth_lb_minimal_stretch_of_lt_stretchBound hm hM hov hn' hn'_le
    (avoid_stretch_depth_lb H R hq hn' (Nat.lt_succ_self n) hD_le hvalid)

/-- Doubling-stretch specialization (`N = 2 * n`, `M ≥ m ^ 2`) of `avoid_stretch_depth_lb`
([Korten2026Stretch]):
if a `d`-round `StretchOracleCircuit n (2 * n) m M d q` `H` (`q ≥ 1`, `n ≥ 1`, `m ≥ 1`, `m ^ 2 ≤ M`,
`stretchOverhead d + 1 ≤ m`) admits a valid black-box `FP^{NP}` reduction
`R : BitString M → NPOracleTree n (2 * n) w T` relative to every doubling oracle
`G : OracleFn n (2 * n)`, then `m < 2 ^ (2 * d + 1)` and `Nat.log 2 m ≤ 2 * d` whenever
`1 ≤ n'`, `n ≤ 2 * n'`, and `16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n`.
Note: no formalized circuit in this file inhabits the `m ^ 2 ≤ M` regime (formalized doubling
witnesses below cover only `d ≤ 2`). -/
theorem avoid_depth_lb_doubling_stretch {n m M d q T w n' : ℕ}
    (H : StretchOracleCircuit n (2 * n) m M d q)
    (R : BitString M → NPOracleTree n (2 * n) w T)
    (hq : 1 ≤ q) (hn : 1 ≤ n) (hm : 1 ≤ m) (hM : m ^ 2 ≤ M)
    (hov : stretchOverhead d + 1 ≤ m)
    (hn' : 1 ≤ n') (hn'_half : n ≤ 2 * n')
    (hD_le : 16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n)
    (hvalid : ∀ (G : OracleFn n (2 * n)) (y : BitString M),
      y ∉ H.rangeSet G → ∀ u : BitString n, G u ≠ (R y).eval G) :
    m < 2 ^ (2 * d + 1) ∧ Nat.log 2 m ≤ 2 * d :=
  depth_lb_doubling_stretch_of_lt_stretchBound hm hM hov hn' hn'_half
    (avoid_stretch_depth_lb H R hq hn' (by omega) hD_le hvalid)

/-! ### Part 7: Concrete Explicit Constructions & Certified `NPOracleTree` Reductions -/

/-- Check existence of a `G`-preimage of `z`: a witness-width-`1` `NP^G` query. -/
private noncomputable def hasPreimageQuery {n N : ℕ} (z : BitString N) (G : OracleFn n N) : Bool :=
  letI := Classical.dec (∃ u : BitString n, G u = z)
  decide (∃ u : BitString n, G u = z)

private theorem hasWitnessWidth_hasPreimageQuery {n N : ℕ} (z : BitString N) :
    HasWitnessWidth 1 (hasPreimageQuery (n := n) z) := by
  classical
  intro G hG
  simp only [hasPreimageQuery, decide_eq_true_eq] at hG
  obtain ⟨u, hu⟩ := hG
  refine ⟨{u}, by simp, fun G' hG' => ?_⟩
  simp only [hasPreimageQuery, decide_eq_true_eq]
  exact ⟨u, (hG' u (mem_singleton_self u)).trans hu⟩

/-- Check existence of a `G`-preimage of `z` extending prefix `p : Fin k → Bool` with next bit
`true`: a witness-width-`1` `NP^G` query. -/
private noncomputable def prefixBitQuery {n N k : ℕ} (hk : k < n) (z : BitString N)
    (p : Fin k → Bool) (G : OracleFn n N) : Bool :=
  letI := Classical.dec (∃ u : BitString n, G u = z ∧
    (∀ j : Fin k, u ⟨j.val, lt_trans j.isLt hk⟩ = p j) ∧ u ⟨k, hk⟩ = true)
  decide (∃ u : BitString n, G u = z ∧
    (∀ j : Fin k, u ⟨j.val, lt_trans j.isLt hk⟩ = p j) ∧ u ⟨k, hk⟩ = true)

private theorem hasWitnessWidth_prefixBitQuery {n N k : ℕ} (hk : k < n) (z : BitString N)
    (p : Fin k → Bool) : HasWitnessWidth 1 (prefixBitQuery hk z p) := by
  classical
  intro G hG
  simp only [prefixBitQuery, decide_eq_true_eq] at hG
  obtain ⟨u, hu, hp, hbit⟩ := hG
  refine ⟨{u}, by simp, fun G' hG' => ?_⟩
  simp only [prefixBitQuery, decide_eq_true_eq]
  exact ⟨u, (hG' u (mem_singleton_self u)).trans hu, hp, hbit⟩

/-- Bit-by-bit `NP^G` binary search recovering a full `n`-bit preimage of `z` from a length-`k`
prefix `p` in `n - k` queries of witness-width `1`, then passing it to `cont`. -/
private noncomputable def recoverPreimageLoop {n N t : ℕ} (z : BitString N)
    (cont : BitString n → NPOracleTree n N 1 t) :
    ∀ (rem k : ℕ), k + rem = n → (Fin k → Bool) → NPOracleTree n N 1 (t + rem)
  | 0, k, hk, p => cont (fun j => p ⟨j.val, by omega⟩)
  | rem + 1, k, hk, p =>
    have hkn : k < n := by omega
    NPOracleTree.query (prefixBitQuery hkn z p) (hasWitnessWidth_prefixBitQuery hkn z p)
      (recoverPreimageLoop z cont rem (k + 1) (by omega) (Fin.snoc p true))
      (recoverPreimageLoop z cont rem (k + 1) (by omega) (Fin.snoc p false))

private theorem eval_recoverPreimageLoop {n N t : ℕ} (G : OracleFn n N) (z : BitString N)
    (cont : BitString n → NPOracleTree n N 1 t) :
    ∀ (rem k : ℕ) (hk : k + rem = n) (p : Fin k → Bool),
      (∃ u : BitString n, G u = z ∧ ∀ j : Fin k, u ⟨j.val, by omega⟩ = p j) →
      ∃ u : BitString n, G u = z ∧
        (recoverPreimageLoop z cont rem k hk p).eval G = (cont u).eval G
  | 0, k, hk, p, ⟨u, hu, hp⟩ => by
    have heq : (fun j : Fin n => p ⟨j.val, by omega⟩) = u := by
      funext j
      exact (hp ⟨j.val, by omega⟩).symm
    refine ⟨u, hu, ?_⟩
    simp only [recoverPreimageLoop, heq]
  | rem + 1, k, hk, p, ⟨u, hu, hp⟩ => by
    classical
    have hkn : k < n := by omega
    simp only [recoverPreimageLoop, NPOracleTree.eval]
    by_cases hq : prefixBitQuery hkn z p G = true
    · simp only [hq, ↓reduceIte]
      simp only [prefixBitQuery, decide_eq_true_eq] at hq
      obtain ⟨u', hu', hp', hbit'⟩ := hq
      exact eval_recoverPreimageLoop G z cont rem (k + 1) (by omega) (Fin.snoc p true)
        ⟨u', hu', Fin.lastCases (by simpa only [Fin.snoc_last, Fin.val_last] using hbit')
          fun i => by simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hp' i⟩
    · have hqfalse : prefixBitQuery hkn z p G = false := Bool.eq_false_iff.mpr hq
      simp only [hqfalse, Bool.false_eq_true, ↓reduceIte]
      have hubit : u ⟨k, hkn⟩ = false := by
        by_contra hne
        have htrue : u ⟨k, hkn⟩ = true := by cases h : u ⟨k, hkn⟩ <;> simp_all
        apply hq
        simp only [prefixBitQuery, decide_eq_true_eq]
        exact ⟨u, hu, fun j => hp j, htrue⟩
      exact eval_recoverPreimageLoop G z cont rem (k + 1) (by omega) (Fin.snoc p false)
        ⟨u, hu, Fin.lastCases (by simpa only [Fin.snoc_last, Fin.val_last] using hubit)
          fun i => by simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hp i⟩

/-- Reusable `(n + 1)`-query witness-width-`1` preimage search tree: if `z ∉ Set.range G`, it
outputs `z`; otherwise it recovers some `u` with `G u = z` and runs `cont u`. -/
noncomputable def preimageSearchTree {n N t : ℕ} (z : BitString N)
    (cont : BitString n → NPOracleTree n N 1 t) : NPOracleTree n N 1 (t + n + 1) :=
  NPOracleTree.query (hasPreimageQuery z) (hasWitnessWidth_hasPreimageQuery z)
    (recoverPreimageLoop z cont n 0 (Nat.zero_add n) Fin.elim0)
    (NPOracleTree.constTree (t + n) z)

/-- Soundness of `preimageSearchTree`: outputs `z` if `z` has no `G`-preimage, or continues with a
verified preimage `u` (`G u = z`). -/
theorem preimageSearchTree_eval {n N t : ℕ} (G : OracleFn n N) (z : BitString N)
    (cont : BitString n → NPOracleTree n N 1 t) :
    ((∀ u : BitString n, G u ≠ z) → (preimageSearchTree z cont).eval G = z) ∧
    ((∃ u : BitString n, G u = z) →
      ∃ u : BitString n, G u = z ∧ (preimageSearchTree z cont).eval G = (cont u).eval G) := by
  classical
  constructor
  · intro hno
    have hq : hasPreimageQuery z G = false := by
      simp only [hasPreimageQuery, decide_eq_false_iff_not]
      rintro ⟨u, hu⟩
      exact hno u hu
    simp only [preimageSearchTree, NPOracleTree.eval, hq, Bool.false_eq_true, ↓reduceIte,
      NPOracleTree.eval_constTree]
  · intro hex
    have hq : hasPreimageQuery z G = true := by
      simp only [hasPreimageQuery, decide_eq_true_eq]
      exact hex
    simp only [preimageSearchTree, NPOracleTree.eval, hq, ↓reduceIte]
    obtain ⟨u, hu⟩ := hex
    exact eval_recoverPreimageLoop G z cont n 0 (Nat.zero_add n) Fin.elim0
      ⟨u, hu, fun j => Fin.elim0 j⟩

/-! #### Witness 1: `d = 1` Parallel Stretch (`k * n → k * N`, `M = m * (N / n)`) -/

/-- **`d = 1` Parallel Stretch Amplifier:** splits `k * n` bits into `k` blocks of `n` bits via
`BitString.block`, queries `G` in `d = 1` parallel round (`q = k`), and concatenates the answers
via `BitString.blocksEquiv.symm` to output `k * N = m * (N / n)` bits. -/
@[expose] def parallelStretchCircuit (k n N : ℕ) :
    StretchOracleCircuit n N (k * n) (k * N) 1 k where
  roundQueries r := match r with
    | ⟨0, _⟩ => fun x i => BitString.block x i
  finalOutput σ := BitString.blocksEquiv.symm σ.2

/-- Exact block-wise evaluation formula for `parallelStretchCircuit`. -/
theorem parallelStretchCircuit_eval (k n N : ℕ) (G : OracleFn n N) (x : BitString (k * n)) :
    (parallelStretchCircuit k n N).eval G x =
      BitString.blocksEquiv.symm fun i => G (BitString.block x i) :=
  rfl

/-- Helper building the `k`-query `NPOracleTree` testing each block `BitString.block y i` for
membership in `Set.range G`. -/
private noncomputable def parallelAvoidLoop {n N : ℕ} :
    ∀ (k : ℕ), BitString (k * N) → NPOracleTree n N 1 k
  | 0, _ => NPOracleTree.output (fun _ => false)
  | k + 1, y =>
    let z : BitString N := BitString.block y ⟨k, Nat.lt_succ_self k⟩
    let rest : BitString (k * N) :=
      BitString.blocksEquiv.symm fun i : Fin k => BitString.block y i.castSucc
    NPOracleTree.query (hasPreimageQuery z) (hasWitnessWidth_hasPreimageQuery z)
      (parallelAvoidLoop k rest)
      (NPOracleTree.constTree k z)

/-- Certified `k`-query witness-width-`1` `NPOracleTree` avoidance reduction for
`parallelStretchCircuit`. -/
noncomputable def parallelStretchAvoidReduction (k n N : ℕ) (y : BitString (k * N)) :
    NPOracleTree n N 1 k :=
  parallelAvoidLoop k y

private theorem parallelAvoidLoop_sound {n N : ℕ} (G : OracleFn n N) :
    ∀ (k : ℕ) (y : BitString (k * N)),
      (∃ i : Fin k, ∀ u : BitString n, G u ≠ BitString.block y i) →
      ∀ u : BitString n, G u ≠ (parallelAvoidLoop k y).eval G
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | k + 1, y, ⟨i, hi⟩ => by
    classical
    simp only [parallelAvoidLoop, NPOracleTree.eval]
    set z : BitString N := BitString.block y ⟨k, Nat.lt_succ_self k⟩
    by_cases hz : hasPreimageQuery z G = true
    · simp only [hz, ↓reduceIte]
      simp only [hasPreimageQuery, decide_eq_true_eq] at hz
      obtain ⟨u0, hu0⟩ := hz
      have hik : i.val < k := by
        by_contra hge
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
        exact hi u0 (heq ▸ hu0)
      refine parallelAvoidLoop_sound G k _ ⟨⟨i.val, hik⟩, fun u => ?_⟩
      have hcast : (⟨i.val, hik⟩ : Fin k).castSucc = i := Fin.ext rfl
      simpa only [BitString.block_blocksEquiv_symm, hcast] using hi u
    · have hz_false : hasPreimageQuery z G = false := Bool.eq_false_iff.mpr hz
      simp only [hz_false, Bool.false_eq_true, ↓reduceIte, NPOracleTree.eval_constTree]
      simp only [hasPreimageQuery, decide_eq_false_iff_not] at hz_false
      intro u hu
      exact hz_false ⟨u, hu⟩

/-- **Soundness of `parallelStretchAvoidReduction`:** for every `G` and every non-range string
`y ∉ (parallelStretchCircuit k n N).rangeSet G`, the `k`-query `NP^G` reduction outputs a certified
non-range string of `G`. -/
theorem parallelStretchAvoidReduction_sound (k n N : ℕ) (G : OracleFn n N)
    (y : BitString (k * N)) (hy : y ∉ (parallelStretchCircuit k n N).rangeSet G) :
    ∀ u : BitString n, G u ≠ (parallelStretchAvoidReduction k n N y).eval G := by
  refine parallelAvoidLoop_sound G k y ?_
  by_contra hall
  push Not at hall
  choose pre hpre using hall
  have hx : (parallelStretchCircuit k n N).eval G (BitString.blocksEquiv.symm pre) = y := by
    rw [parallelStretchCircuit_eval]
    have hfn : (fun i => G (BitString.block (BitString.blocksEquiv.symm pre) i)) =
        BitString.block y := by
      funext i
      rw [BitString.block_blocksEquiv_symm, hpre i]
    rw [hfn, BitString.blocksEquiv_symm_block]
  exact hy (mem_image.mpr ⟨BitString.blocksEquiv.symm pre, mem_univ _, hx⟩)

/-! #### Witness 2: `d = 2` Two-Round GGM Composition (`n → 4 * n`, `M = m * (N / n) ^ 2`) -/

/-- Split a `2 * n`-bit string into its left and right `n`-bit halves using `BitString.block`. -/
@[expose] def splitHalf {n : ℕ} (z : BitString (2 * n)) : BitString n × BitString n :=
  (BitString.block z ⟨0, by decide⟩, BitString.block z ⟨1, by decide⟩)

/-- Join two `n`-bit halves into a `2 * n`-bit string using `BitString.blocksEquiv.symm`. -/
@[expose] def joinHalf {n : ℕ} (a b : BitString n) : BitString (2 * n) :=
  BitString.blocksEquiv.symm fun i : Fin 2 => if i.val = 0 then a else b

theorem splitHalf_joinHalf {n : ℕ} (a b : BitString n) :
    splitHalf (joinHalf a b) = (a, b) := by
  simp only [splitHalf, joinHalf, BitString.block_blocksEquiv_symm]
  rfl

theorem joinHalf_splitHalf {n : ℕ} (z : BitString (2 * n)) :
    joinHalf (splitHalf z).1 (splitHalf z).2 = z := by
  have hfn : (fun i : Fin 2 => if i.val = 0 then (splitHalf z).1 else (splitHalf z).2) =
      BitString.block z := by
    funext i
    fin_cases i <;> rfl
  simp only [joinHalf, hfn, BitString.blocksEquiv_symm_block]

/-- **`d = 2` Two-Round GGM Stretch Amplifier:** maps `n → 4 * n` in `d = 2` adaptive rounds
(`q = 2`) using a doubling oracle `G : BitString n → BitString (2 * n)`, achieving
`M = m * (N / n) ^ 2`. -/
@[expose] def ggmTwoRoundCircuit (n : ℕ) : StretchOracleCircuit n (2 * n) n (2 * (2 * n)) 2 2 where
  roundQueries r := match r with
    | ⟨0, _⟩ => fun x _ => x
    | ⟨1, _⟩ => fun σ j =>
      let halves := splitHalf (σ.2 ⟨0, by decide⟩)
      if j.val = 0 then halves.1 else halves.2
  finalOutput σ := joinHalf (σ.2 ⟨0, by decide⟩) (σ.2 ⟨1, by decide⟩)

/-- Exact evaluation formula for `ggmTwoRoundCircuit`. -/
theorem ggmTwoRoundCircuit_eval (n : ℕ) (G : OracleFn n (2 * n)) (x : BitString n) :
    (ggmTwoRoundCircuit n).eval G x =
      joinHalf (G (splitHalf (G x)).1) (G (splitHalf (G x)).2) :=
  rfl

/-- Certified `(2 * n + 2)`-query witness-width-`1` `NPOracleTree` avoidance reduction for
`ggmTwoRoundCircuit`: inverts both `2 * n`-bit halves via `preimageSearchTree`, and if both invert
to `(u₀, u₁)`, outputs `joinHalf u₀ u₁`. -/
noncomputable def ggmTwoRoundAvoidReduction (n : ℕ) (y : BitString (2 * (2 * n))) :
    NPOracleTree n (2 * n) 1 (0 + n + 1 + n + 1) :=
  let h := splitHalf y
  preimageSearchTree h.1 fun u₀ =>
    preimageSearchTree h.2 fun u₁ =>
      NPOracleTree.output (joinHalf u₀ u₁)

/-- **Soundness of `ggmTwoRoundAvoidReduction`:** for every `G : BitString n → BitString (2 * n)`
and every `y ∉ (ggmTwoRoundCircuit n).rangeSet G`, the reduction outputs a certified non-range
string of `G`. -/
theorem ggmTwoRoundAvoidReduction_sound (n : ℕ) (G : OracleFn n (2 * n))
    (y : BitString (2 * (2 * n))) (hy : y ∉ (ggmTwoRoundCircuit n).rangeSet G) :
    ∀ u : BitString n, G u ≠ (ggmTwoRoundAvoidReduction n y).eval G := by
  dsimp only [ggmTwoRoundAvoidReduction]
  set h := splitHalf y
  by_cases h1 : ∃ u₀ : BitString n, G u₀ = h.1
  · obtain ⟨u₀, hu₀, heq1⟩ := (preimageSearchTree_eval G h.1 _).2 h1
    rw [heq1]
    by_cases h2 : ∃ u₁ : BitString n, G u₁ = h.2
    · obtain ⟨u₁, hu₁, heq2⟩ := (preimageSearchTree_eval G h.2 _).2 h2
      rw [heq2]
      simp only [NPOracleTree.eval]
      intro x hx
      apply hy
      refine mem_image.mpr ⟨x, mem_univ _, ?_⟩
      rw [ggmTwoRoundCircuit_eval, hx, splitHalf_joinHalf, hu₀, hu₁]
      exact joinHalf_splitHalf y
    · push Not at h2
      rw [(preimageSearchTree_eval G h.2 _).1 h2]
      exact h2
  · push Not at h1
    rw [(preimageSearchTree_eval G h.1 _).1 h1]
    exact h1

/-! #### Witness 3: Linear-Depth Minimal-Stretch Composition (`n → d + n` in `d` rounds) -/

/-- Extract the current `n`-bit state and the `r` emitted bits from a round-`r` transcript of the
iterated minimal-stretch circuit (`q = 1`, `N = n + 1`). -/
private def minimalState {n : ℕ} : ∀ {r : ℕ}, RoundTranscript n 1 (n + 1) r → BitString n
  | 0, x => x
  | _ + 1, (_, a) => fun i => a 0 i.succ

/-- Extract the `r` bits emitted during rounds `0, ..., r - 1` of the iterated minimal-stretch
circuit. -/
private def minimalEmitted {n : ℕ} : ∀ {r : ℕ}, RoundTranscript n 1 (n + 1) r → BitString r
  | 0, _ => Fin.elim0
  | _ + 1, (σ, a) => Fin.snoc (minimalEmitted σ) (a 0 0)

/-- Split a `(d + n)`-bit output string into the `d` emitted bits and final `n`-bit state. -/
private def splitMinimalOut {n d : ℕ} (y : BitString (d + n)) : BitString d × BitString n :=
  (fun i => y ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d n)⟩,
   fun j => y ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩)

/-- Join `d` emitted bits and an `n`-bit state into a `(d + n)`-bit output string. -/
private def joinMinimalOut {n d : ℕ} (b : BitString d) (s : BitString n) : BitString (d + n) :=
  fun idx => if h : idx.val < d then b ⟨idx.val, h⟩ else s ⟨idx.val - d, by omega⟩

/-- **Linear-Depth Minimal-Stretch Composition:**
Iterates `G : BitString n → BitString (n + 1)` for `d` sequential rounds (`q = 1`), emitting one
bit per round and mapping `BitString n → BitString (d + n)`. At `d = n`, this achieves `n → 2 * n`
stretch in `d = n` rounds (leaving a `Θ(log n)` gap against the `Ω(n / log(n * q * T * w))` lower
bound in `avoid_depth_lb_minimal_stretch`). -/
def iteratedMinimalStretchCircuit (n d : ℕ) :
    StretchOracleCircuit n (n + 1) n (d + n) d 1 where
  roundQueries _ σ _ := minimalState σ
  finalOutput σ := joinMinimalOut (minimalEmitted σ) (minimalState σ)

/-- Recursive `d`-step specification of `iteratedMinimalStretchCircuit.eval`. -/
private def iteratedMinimalEval (n : ℕ) (G : OracleFn n (n + 1)) :
    ∀ (d : ℕ), BitString n → BitString d × BitString n
  | 0, x => (Fin.elim0, x)
  | d + 1, x =>
    let p := iteratedMinimalEval n G d x
    (Fin.snoc p.1 (G p.2 0), fun i => G p.2 i.succ)

private theorem trace_iteratedMinimalStretchCircuit (n d : ℕ) (G : OracleFn n (n + 1))
    (x : BitString n) :
    ∀ (r : ℕ) (hr : r ≤ d),
      (minimalEmitted ((iteratedMinimalStretchCircuit n d).trace G x r hr),
       minimalState ((iteratedMinimalStretchCircuit n d).trace G x r hr)) =
        iteratedMinimalEval n G r x
  | 0, _ => rfl
  | r + 1, hr => by
    have ih := trace_iteratedMinimalStretchCircuit n d G x r (Nat.le_of_succ_le hr)
    have h1 : minimalEmitted
        ((iteratedMinimalStretchCircuit n d).trace G x r (Nat.le_of_succ_le hr)) =
        (iteratedMinimalEval n G r x).1 := congrArg Prod.fst ih
    have h2 : minimalState
        ((iteratedMinimalStretchCircuit n d).trace G x r (Nat.le_of_succ_le hr)) =
        (iteratedMinimalEval n G r x).2 := congrArg Prod.snd ih
    change (Fin.snoc (α := fun _ => Bool)
        (minimalEmitted ((iteratedMinimalStretchCircuit n d).trace G x r (Nat.le_of_succ_le hr)))
        (G (minimalState ((iteratedMinimalStretchCircuit n d).trace G x r (Nat.le_of_succ_le hr)))
          0),
      fun i : Fin n =>
        G (minimalState ((iteratedMinimalStretchCircuit n d).trace G x r (Nat.le_of_succ_le hr)))
          i.succ) =
      (Fin.snoc (α := fun _ => Bool) (iteratedMinimalEval n G r x).1
          (G (iteratedMinimalEval n G r x).2 0),
        fun i : Fin n => G (iteratedMinimalEval n G r x).2 i.succ)
    rw [h1, h2]

private theorem eval_iteratedMinimalStretchCircuit (n d : ℕ) (G : OracleFn n (n + 1))
    (x : BitString n) :
    (iteratedMinimalStretchCircuit n d).eval G x =
      joinMinimalOut (iteratedMinimalEval n G d x).1 (iteratedMinimalEval n G d x).2 := by
  have h := trace_iteratedMinimalStretchCircuit n d G x d le_rfl
  have h1 : minimalEmitted ((iteratedMinimalStretchCircuit n d).trace G x d le_rfl) =
      (iteratedMinimalEval n G d x).1 := congrArg Prod.fst h
  have h2 : minimalState ((iteratedMinimalStretchCircuit n d).trace G x d le_rfl) =
      (iteratedMinimalEval n G d x).2 := congrArg Prod.snd h
  change joinMinimalOut
      (minimalEmitted ((iteratedMinimalStretchCircuit n d).trace G x d le_rfl))
      (minimalState ((iteratedMinimalStretchCircuit n d).trace G x d le_rfl)) =
    joinMinimalOut (iteratedMinimalEval n G d x).1 (iteratedMinimalEval n G d x).2
  rw [h1, h2]

/-- Build the `d * (n + 1)`-query witness-width-`1` pullback reduction for
`iteratedMinimalStretchCircuit`. -/
private noncomputable def minimalPullbackLoop (n : ℕ) :
    ∀ (d : ℕ), BitString d → BitString n → NPOracleTree n (n + 1) 1 (d * (n + 1))
  | 0, _, _ => NPOracleTree.castDepth (Nat.zero_mul (n + 1)).symm
      (NPOracleTree.output (fun _ => false))
  | d + 1, b, s =>
    let z : BitString (n + 1) := Fin.cons (b ⟨d, Nat.lt_succ_self d⟩) s
    let bPrev : BitString d := fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    NPOracleTree.castDepth (by ring : d * (n + 1) + n + 1 = (d + 1) * (n + 1))
      (preimageSearchTree z fun u => minimalPullbackLoop n d bPrev u)

/-- Certified `d * (n + 1)`-query witness-width-`1` `NPOracleTree` avoidance reduction for
`iteratedMinimalStretchCircuit n d`. -/
noncomputable def iteratedMinimalStretchAvoidReduction (n d : ℕ) (y : BitString (d + n)) :
    NPOracleTree n (n + 1) 1 (d * (n + 1)) :=
  let p := splitMinimalOut y
  minimalPullbackLoop n d p.1 p.2

private theorem minimalPullbackLoop_sound (n : ℕ) (G : OracleFn n (n + 1)) :
    ∀ (d : ℕ) (b : BitString d) (s : BitString n),
      (∀ x : BitString n, iteratedMinimalEval n G d x ≠ (b, s)) →
      ∀ u : BitString n, G u ≠ (minimalPullbackLoop n d b s).eval G
  | 0, b, s, hno => by
    exfalso
    refine hno s ?_
    refine Prod.ext ?_ rfl
    funext i
    exact Fin.elim0 i
  | d + 1, b, s, hno => by
    simp only [minimalPullbackLoop, NPOracleTree.eval_castDepth]
    set z : BitString (n + 1) := Fin.cons (b ⟨d, Nat.lt_succ_self d⟩) s
    set bPrev : BitString d := fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    by_cases hex : ∃ u : BitString n, G u = z
    · obtain ⟨u, hu, heq⟩ := (preimageSearchTree_eval G z _).2 hex
      rw [heq]
      refine minimalPullbackLoop_sound n G d bPrev u fun x hx => hno x ?_
      simp only [iteratedMinimalEval, hx]
      refine Prod.ext ?_ ?_
      · funext j
        refine Fin.lastCases ?_ (fun i => by simp only [Fin.snoc_castSucc, bPrev]; rfl) j
        simp only [Fin.snoc_last, hu, z, Fin.cons_zero]; rfl
      · funext i
        rw [hu]
        rfl
    · push Not at hex
      rw [(preimageSearchTree_eval G z _).1 hex]
      exact hex

/-- **Soundness of `iteratedMinimalStretchAvoidReduction`:** for every
`G : BitString n → BitString (n + 1)` and every
`y ∉ (iteratedMinimalStretchCircuit n d).rangeSet G`, the reduction outputs a certified non-range
string of `G`. -/
theorem iteratedMinimalStretchAvoidReduction_sound (n d : ℕ) (G : OracleFn n (n + 1))
    (y : BitString (d + n)) (hy : y ∉ (iteratedMinimalStretchCircuit n d).rangeSet G) :
    ∀ u : BitString n, G u ≠ (iteratedMinimalStretchAvoidReduction n d y).eval G := by
  refine minimalPullbackLoop_sound n G d (splitMinimalOut y).1 (splitMinimalOut y).2 fun x hx => ?_
  apply hy
  refine mem_image.mpr ⟨x, mem_univ _, ?_⟩
  rw [eval_iteratedMinimalStretchCircuit, congrArg Prod.fst hx, congrArg Prod.snd hx]
  funext idx
  dsimp only [joinMinimalOut, splitMinimalOut]
  by_cases h : idx.val < d
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp only; omega)

end Cslib.Complexity.RangeAvoidance
