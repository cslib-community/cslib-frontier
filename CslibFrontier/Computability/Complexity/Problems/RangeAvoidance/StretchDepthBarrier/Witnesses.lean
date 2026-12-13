/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier.Model
public import CslibFrontier.Foundations.Data.BitString.Block

/-!
# Explicit Stretch-Amplification Circuits and Certified `NPOracleTree` Reductions

Constructs three concrete `StretchOracleCircuit` witnesses with certified `NPOracleTree` Range
Avoidance reductions (builds independently of `Compression` and `LowerBounds`):

1. `d = 1` parallel stretch (`parallelStretchCircuit`: `k * n → k * N`, `q = k`).
2. `d = 2` two-round GGM doubling composition (`ggmTwoRoundCircuit`: `n → 4 * n`, `q = 2`).
3. Linear-depth minimal-stretch composition (`iteratedMinimalStretchCircuit`: `n → d + n`, `q = 1`).

## Main definitions

* `Cslib.Complexity.RangeAvoidance.parallelStretchCircuit`, `parallelStretchAvoidReduction`:
  `d = 1` parallel block stretch amplifier and `k`-query reduction.
* `Cslib.Complexity.RangeAvoidance.splitHalf`, `joinHalf`, `ggmTwoRoundCircuit`,
  `ggmTwoRoundAvoidReduction`: `d = 2` GGM stretch amplifier and `(2 * n + 2)`-query reduction.
* `Cslib.Complexity.RangeAvoidance.iteratedMinimalStretchCircuit`,
  `iteratedMinimalStretchAvoidReduction`: `d`-round minimal-stretch amplifier and
  `d * (n + 1)`-query pullback reduction.

## Main results

* `Cslib.Complexity.RangeAvoidance.parallelStretchAvoidReduction_sound`
* `Cslib.Complexity.RangeAvoidance.ggmTwoRoundAvoidReduction_sound`
* `Cslib.Complexity.RangeAvoidance.iteratedMinimalStretchAvoidReduction_sound`

## References

* [O. Korten, *Tight Depth Lower Bounds for Stretch Amplification*][Korten2026Stretch]
-/

public section

namespace Cslib.Complexity.RangeAvoidance

open Cslib Finset

/-! ### Reusable Witness-Width-`1` Preimage Search -/

/-- Check existence of a `G`-preimage of `z` satisfying predicate `P`: a witness-width-`1`
`NP^G` query. -/
private noncomputable def existsPreimageQuery {n N : ℕ} (P : BitString n → Prop)
    (z : BitString N) (G : OracleFn n N) : Bool :=
  letI := Classical.dec (∃ u : BitString n, G u = z ∧ P u)
  decide (∃ u : BitString n, G u = z ∧ P u)

private theorem hasWitnessWidth_existsPreimageQuery {n N : ℕ} (P : BitString n → Prop)
    (z : BitString N) : HasWitnessWidth 1 (existsPreimageQuery P z) := by
  classical
  intro G hG
  simp only [existsPreimageQuery, decide_eq_true_eq] at hG
  obtain ⟨u, hu, hP⟩ := hG
  refine ⟨{u}, by simp, fun G' hG' => ?_⟩
  simp only [existsPreimageQuery, decide_eq_true_eq]
  exact ⟨u, (hG' u (mem_singleton_self u)).trans hu, hP⟩

private noncomputable abbrev hasPreimageQuery {n N : ℕ} (z : BitString N) :
    OracleFn n N → Bool :=
  existsPreimageQuery (fun _ => True) z

private noncomputable abbrev prefixBitQuery {n N k : ℕ} (hk : k < n) (z : BitString N)
    (p : Fin k → Bool) : OracleFn n N → Bool :=
  existsPreimageQuery
    (fun u => (∀ j : Fin k, u ⟨j.val, lt_trans j.isLt hk⟩ = p j) ∧ u ⟨k, hk⟩ = true) z

/-- Bit-by-bit `NP^G` binary search recovering a full `n`-bit preimage of `z` from a length-`k`
prefix `p` in `n - k` queries of witness-width `1`, then passing it to `cont`. -/
private noncomputable def recoverPreimageLoop {n N t : ℕ} (z : BitString N)
    (cont : BitString n → NPOracleTree n N 1 t) :
    ∀ (rem k : ℕ), k + rem = n → (Fin k → Bool) → NPOracleTree n N 1 (t + rem)
  | 0, k, hk, p => cont (fun j => p ⟨j.val, by omega⟩)
  | rem + 1, k, hk, p =>
    have hkn : k < n := by omega
    NPOracleTree.query (prefixBitQuery hkn z p) (hasWitnessWidth_existsPreimageQuery _ z)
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
      simp only [prefixBitQuery, existsPreimageQuery, decide_eq_true_eq] at hq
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
        simp only [prefixBitQuery, existsPreimageQuery, decide_eq_true_eq]
        exact ⟨u, hu, fun j => hp j, htrue⟩
      exact eval_recoverPreimageLoop G z cont rem (k + 1) (by omega) (Fin.snoc p false)
        ⟨u, hu, Fin.lastCases (by simpa only [Fin.snoc_last, Fin.val_last] using hubit)
          fun i => by simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hp i⟩

/-- Reusable `(n + 1)`-query witness-width-`1` preimage search tree: if `z ∉ Set.range G`, it
outputs `z`; otherwise it recovers some `u` with `G u = z` and runs `cont u`. -/
private noncomputable def preimageSearchTree {n N t : ℕ} (z : BitString N)
    (cont : BitString n → NPOracleTree n N 1 t) : NPOracleTree n N 1 (t + n + 1) :=
  NPOracleTree.query (hasPreimageQuery z) (hasWitnessWidth_existsPreimageQuery _ z)
    (recoverPreimageLoop z cont n 0 (Nat.zero_add n) Fin.elim0)
    (NPOracleTree.constTree (t + n) z)

/-- Soundness of `preimageSearchTree`: outputs `z` if `z` has no `G`-preimage, or continues with a
verified preimage `u` (`G u = z`). -/
private theorem preimageSearchTree_eval {n N t : ℕ} (G : OracleFn n N) (z : BitString N)
    (cont : BitString n → NPOracleTree n N 1 t) :
    ((∀ u : BitString n, G u ≠ z) → (preimageSearchTree z cont).eval G = z) ∧
    ((∃ u : BitString n, G u = z) →
      ∃ u : BitString n, G u = z ∧ (preimageSearchTree z cont).eval G = (cont u).eval G) := by
  classical
  constructor
  · intro hno
    have hq : hasPreimageQuery z G = false := by
      simp only [hasPreimageQuery, existsPreimageQuery, decide_eq_false_iff_not]
      rintro ⟨u, hu, -⟩
      exact hno u hu
    simp only [preimageSearchTree, NPOracleTree.eval, hq, Bool.false_eq_true, ↓reduceIte,
      NPOracleTree.eval_constTree]
  · intro hex
    obtain ⟨u, hu⟩ := hex
    have hq : hasPreimageQuery z G = true := by
      simp only [hasPreimageQuery, existsPreimageQuery, decide_eq_true_eq]
      exact ⟨u, hu, trivial⟩
    simp only [preimageSearchTree, NPOracleTree.eval, hq, ↓reduceIte]
    exact eval_recoverPreimageLoop G z cont n 0 (Nat.zero_add n) Fin.elim0
      ⟨u, hu, fun j => Fin.elim0 j⟩

/-! ### Witness 1: `d = 1` Parallel Stretch (`k * n → k * N`, `M = m * (N / n)`) -/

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
    NPOracleTree.query (hasPreimageQuery z) (hasWitnessWidth_existsPreimageQuery _ z)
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
      simp only [hasPreimageQuery, existsPreimageQuery, decide_eq_true_eq] at hz
      obtain ⟨u0, hu0, -⟩ := hz
      have hik : i.val < k := by
        by_contra hge
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by
          dsimp only
          have := i.isLt
          omega)
        exact hi u0 (heq ▸ hu0)
      refine parallelAvoidLoop_sound G k _ ⟨⟨i.val, hik⟩, fun u => ?_⟩
      have hcast : (⟨i.val, hik⟩ : Fin k).castSucc = i := Fin.ext rfl
      simpa only [BitString.block_blocksEquiv_symm, hcast] using hi u
    · have hz_false : hasPreimageQuery z G = false := Bool.eq_false_iff.mpr hz
      simp only [hz_false, Bool.false_eq_true, ↓reduceIte, NPOracleTree.eval_constTree]
      simp only [hasPreimageQuery, existsPreimageQuery, decide_eq_false_iff_not] at hz_false
      intro u hu
      exact hz_false ⟨u, hu, trivial⟩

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

/-! ### Witness 2: `d = 2` Two-Round GGM Composition (`n → 4 * n`, `M = m * (N / n) ^ 2`) -/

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
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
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

/-! ### Witness 3: Linear-Depth Minimal-Stretch Composition (`n → d + n` in `d` rounds) -/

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
    NPOracleTree.castDepth
      ((Nat.add_assoc (d * (n + 1)) n 1).trans (Nat.succ_mul d (n + 1)).symm)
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
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.snoc_last, hu, z, Fin.cons_zero]
          rfl
        · simp only [Fin.snoc_castSucc, bPrev]
          rfl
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
    exact Fin.ext (by
      dsimp only
      omega)

end Cslib.Complexity.RangeAvoidance
