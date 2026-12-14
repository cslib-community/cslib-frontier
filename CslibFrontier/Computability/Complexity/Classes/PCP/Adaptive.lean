/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.PCP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Adaptive PCP verifiers and constant-query equivalence

Unlike a non-adaptive `Cslib.Complexity.PCPVerifier`, which determines its entire list of proof
positions from the instance and random string alone, an **adaptive** PCP verifier
(`Cslib.Complexity.AdaptivePCPVerifier`) selects each query position as a function of the instance,
the random string, and the proof bits returned by all earlier queries, and may stop querying early
by returning `none`.

Every non-adaptive verifier embeds directly as an adaptive verifier with the same randomness,
query count, and acceptance behavior (`Cslib.Complexity.PCPVerifier.toAdaptive`), giving
`PCP r q enc ⊆ AdaptivePCP r q enc` (`Cslib.Complexity.PCP_subset_AdaptivePCP`). Conversely, an
adaptive verifier making at most a constant number `d` of queries can be simulated non-adaptively
by querying all `2 ^ d - 1` nodes of its depth-`d` binary query tree upfront and tracing the
adaptive path during the verdict (`Cslib.Complexity.AdaptivePCPVerifier.toNonAdaptive`,
[Arora and Barak, Chapter 11, Remark 11.7][AroraBarak09]). Consequently, adaptive and non-adaptive
`PCP` coincide for every constant query bound `q`:
`AdaptivePCP r (fun _ => q) enc = PCP r (fun _ => q) enc`
(`Cslib.Complexity.AdaptivePCP_const_eq_PCP`).

For super-constant query bounds, adaptive and non-adaptive verifiers differ in effective proof
length (`(2 ^ q - 1) * 2 ^ r` vs `2 ^ r * q`, see
`CslibFrontier/Computability/Complexity/Classes/PCP/ProofLocations.lean`) and in the
polynomial-query oracle model (`Cslib.Complexity.PCPPoly` in
`CslibFrontier/Computability/Complexity/Classes/PCP/Oracle.lean`).

## Main definitions

* `Cslib.Complexity.AdaptivePCPVerifier`, with `AdaptivePCPVerifier.runAnswers`,
  `AdaptivePCPVerifier.answers`, `AdaptivePCPVerifier.accepts`, `AdaptivePCPVerifier.acceptCount`,
  and `AdaptivePCPVerifier.PolyTime`.
* `Cslib.Complexity.IsAdaptivePCPVerifier`, `Cslib.Complexity.AdaptivePCP`.
* `Cslib.Complexity.PCPVerifier.toAdaptive`: embedding a non-adaptive verifier into the adaptive
  model.
* `Cslib.Complexity.AdaptivePCPVerifier.queryTreePrefixes`,
  `Cslib.Complexity.AdaptivePCPVerifier.traceAnswers`,
  `Cslib.Complexity.AdaptivePCPVerifier.toNonAdaptive`: depth-`d` non-adaptive tree simulation of
  an adaptive verifier.

## Main results

* `Cslib.Complexity.PCP_subset_AdaptivePCP`: `PCP r q enc ⊆ AdaptivePCP r q enc` for all `r, q`.
* `Cslib.Complexity.AdaptivePCP_const_subset_PCP`:
  `AdaptivePCP r (fun _ => q) enc ⊆ PCP r (fun _ => q) enc` for every constant `q`.
* `Cslib.Complexity.AdaptivePCP_const_eq_PCP`:
  `AdaptivePCP r (fun _ => q) enc = PCP r (fun _ => q) enc` for every constant `q`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Chapter 11,
  Remark 11.7][AroraBarak09]
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*,
  Exercise 9.15][Goldreich2007DraftR5]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- An adaptive verifier of probabilistically checkable proofs for instances of type `α`: each
proof position queried may depend on the instance, the random string, and the proof bits read by
earlier queries, and the verifier may stop querying early by returning `none`. -/
structure AdaptivePCPVerifier (α : Type*) where
  /-- The number of random bits used on an instance. -/
  coins : α → ℕ
  /-- A cap on the number of adaptive query steps executed on an instance and random string. -/
  queryLimit : α × List Bool → ℕ
  /-- The next proof position to query, or `none` to stop querying and proceed to `verdict`, given
  the instance, random string, and proof bits read so far. -/
  nextQuery : PCPVerdictInput α → Option ℕ
  /-- The verdict on the instance, random string, and the proof bits collected across all queries
  made. -/
  verdict : PCPVerdictInput α → Bool

namespace AdaptivePCPVerifier

section Semantics

variable {α : Type*}

/-- Execute up to `k` adaptive query steps on instance `a`, proof `π`, and random string `ρ`,
returning the list of proof bits read so far. Once `nextQuery` returns `none`, further steps leave
the collected answers unchanged. -/
def runAnswers (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    let prev := V.runAnswers a π ρ k
    if prev.length = k then
      match V.nextQuery ⟨a, ρ, prev⟩ with
      | none => prev
      | some pos => prev ++ [π.getD pos false]
    else
      prev

/-- Zero query steps return no proof bits. -/
@[simp, scoped grind =]
theorem runAnswers_zero (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) :
    V.runAnswers a π ρ 0 = [] := rfl

/-- Unfolding one step of `runAnswers`. -/
theorem runAnswers_succ (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) (k : ℕ) :
    V.runAnswers a π ρ (k + 1) =
      let prev := V.runAnswers a π ρ k
      if prev.length = k then
        match V.nextQuery ⟨a, ρ, prev⟩ with
        | none => prev
        | some pos => prev ++ [π.getD pos false]
      else
        prev := rfl

/-- Executing `k` adaptive steps reads at most `k` proof bits. -/
theorem length_runAnswers_le (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) (k : ℕ) :
    (V.runAnswers a π ρ k).length ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [runAnswers_succ]
    dsimp only
    split_ifs with hlen
    · cases V.nextQuery ⟨a, ρ, V.runAnswers a π ρ k⟩ <;> simp [hlen]
    · omega

scoped grind_pattern length_runAnswers_le => (V.runAnswers a π ρ k).length

/-- The number of proof bits read is monotone in the step count. -/
theorem length_runAnswers_mono (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool)
    {k m : ℕ} (h : k ≤ m) :
    (V.runAnswers a π ρ k).length ≤ (V.runAnswers a π ρ m).length := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [runAnswers_succ]
    dsimp only
    split_ifs with hlen
    · cases V.nextQuery ⟨a, ρ, V.runAnswers a π ρ m⟩ <;> simp
    · exact le_rfl

/-- Once an adaptive verifier has stopped early (fewer than `k` bits read after `k` steps),
additional steps do not change the collected answers. -/
theorem runAnswers_eq_of_length_lt (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool)
    {k m : ℕ} (hlt : (V.runAnswers a π ρ k).length < k) (hkm : k ≤ m) :
    V.runAnswers a π ρ m = V.runAnswers a π ρ k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [runAnswers_succ, ih]
    have hne : (V.runAnswers a π ρ k).length ≠ m := by omega
    simp [hne]

/-- If an adaptive run of `m` steps makes at most `d` queries, then truncating the step limit to
`min d m` produces the exact same answer list. -/
theorem runAnswers_eq_of_length_le (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool)
    {d m : ℕ} (hle : (V.runAnswers a π ρ m).length ≤ d) :
    V.runAnswers a π ρ m = V.runAnswers a π ρ (min d m) := by
  by_cases hdm : m ≤ d
  · rw [Nat.min_eq_right hdm]
  · rw [Nat.min_eq_left (Nat.le_of_not_ge hdm)]
    have hlt_or_eq : (V.runAnswers a π ρ d).length < d ∨ (V.runAnswers a π ρ d).length = d :=
      Nat.lt_or_eq_of_le (V.length_runAnswers_le a π ρ d)
    rcases hlt_or_eq with hlt | heq
    · exact V.runAnswers_eq_of_length_lt a π ρ hlt (Nat.le_of_not_ge hdm)
    · cases hq : V.nextQuery ⟨a, ρ, V.runAnswers a π ρ d⟩ with
      | none =>
        have hstep : V.runAnswers a π ρ (d + 1) = V.runAnswers a π ρ d := by
          simp [runAnswers_succ, heq, hq]
        have hlt' : (V.runAnswers a π ρ (d + 1)).length < d + 1 := by
          rw [hstep, heq]
          exact Nat.lt_succ_self d
        rw [V.runAnswers_eq_of_length_lt a π ρ hlt' (Nat.succ_le_of_lt (Nat.lt_of_not_ge hdm)),
          hstep]
      | some pos =>
        have hstep_len : (V.runAnswers a π ρ (d + 1)).length = d + 1 := by
          simp [runAnswers_succ, heq, hq]
        have hmono : (V.runAnswers a π ρ (d + 1)).length ≤ (V.runAnswers a π ρ m).length :=
          V.length_runAnswers_mono a π ρ (Nat.succ_le_of_lt (Nat.lt_of_not_ge hdm))
        omega

/-- The list of proof bits queried by `V` on instance `a`, proof `π`, and random string `ρ`. -/
def answers (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) : List Bool :=
  V.runAnswers a π ρ (V.queryLimit (a, ρ))

/-- The verdict of `V` on instance `a`, proof `π`, and random string `ρ`. -/
def accepts (V : AdaptivePCPVerifier α) (a : α) (π ρ : List Bool) : Bool :=
  V.verdict ⟨a, ρ, V.answers a π ρ⟩

/-- The number of random strings of length `V.coins a` on which `V` accepts `(a, π)`. -/
def acceptCount (V : AdaptivePCPVerifier α) (a : α) (π : List Bool) : ℕ :=
  (Finset.univ.filter fun ρ : Fin (V.coins a) → Bool => V.accepts a π (List.ofFn ρ) = true).card

/-- At most all `2 ^ V.coins a` random strings are accepted. -/
theorem acceptCount_le_two_pow (V : AdaptivePCPVerifier α) (a : α) (π : List Bool) :
    V.acceptCount a π ≤ 2 ^ V.coins a :=
  (Finset.card_filter_le _ _).trans (by simp)

scoped grind_pattern acceptCount_le_two_pow => V.acceptCount a π

end Semantics

section PolyTime

variable {α : Type}

/-- An adaptive PCP verifier is polynomial-time with respect to `enc` when its coin count (unary),
step limit (unary), next-query function (optional binary address), and verdict are computable in
polynomial time. -/
structure PolyTime (enc : α ↪ List Bool) (V : AdaptivePCPVerifier α) : Prop where
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins : ComputableInPolyTime V.coins enc encUnary
  /-- The query step limit is computable in polynomial time, in unary. -/
  queryLimit : ComputableInPolyTime V.queryLimit (encProd enc encBits) encUnary
  /-- The next queried proof position (or `none` to stop) is computable in polynomial time, in
  binary. -/
  nextQuery : ComputableInPolyTime V.nextQuery (encPCPVerdictInput enc) (encSilentOption encNat)
  /-- The verdict is computable in polynomial time. -/
  verdict : ComputableInPolyTime V.verdict (encPCPVerdictInput enc) encBool

/-- Every polynomial-time adaptive PCP verifier uses at most polynomially many random bits in the
encoded instance length. -/
theorem PolyTime.exists_coins_le_poly {enc : α ↪ List Bool} {V : AdaptivePCPVerifier α}
    (hV : V.PolyTime enc) : ∃ c d : ℕ, ∀ a, V.coins a ≤ c * ((enc a).length + 1) ^ d := by
  simpa only [encUnary_apply, List.length_replicate] using hV.coins.polyBounded_length.exists_le

end PolyTime

end AdaptivePCPVerifier

section AdaptiveSpec

variable {α : Type*}

/-- `V` is an adaptive PCP verifier for `A` using at most `r n` random bits and at most `q n`
queries on instances of encoded length `n`. -/
structure IsAdaptivePCPVerifier (enc : α ↪ List Bool) (r q : ℕ → ℕ)
    (V : AdaptivePCPVerifier α) (A : Set α) : Prop where
  /-- At most `r n` random bits on an instance whose encoding has length `n`. -/
  coins_le : ∀ a, V.coins a ≤ r (enc a).length
  /-- At most `q n` queries on an instance whose encoding has length `n`, for every proof and every
  valid random string. -/
  length_answers_le :
    ∀ a (π ρ : List Bool), ρ.length = V.coins a → (V.answers a π ρ).length ≤ q (enc a).length
  /-- Completeness: every member of `A` has a proof accepted for every random string. -/
  complete :
    ∀ a ∈ A, ∃ π : List Bool, ∀ ρ : List Bool, ρ.length = V.coins a → V.accepts a π ρ = true
  /-- Soundness: on a non-member, every proof is accepted for at most half of the random
  strings. -/
  sound : ∀ a ∉ A, ∀ π : List Bool, 2 * V.acceptCount a π ≤ 2 ^ V.coins a

variable {enc : α ↪ List Bool}

/-- Weakening the randomness bound preserves `IsAdaptivePCPVerifier`. -/
theorem IsAdaptivePCPVerifier.mono_randomness {r r' q : ℕ → ℕ} {V : AdaptivePCPVerifier α}
    {A : Set α} (hr : ∀ n, r n ≤ r' n) (h : IsAdaptivePCPVerifier enc r q V A) :
    IsAdaptivePCPVerifier enc r' q V A :=
  { h with coins_le a := (h.coins_le a).trans (hr _) }

/-- Weakening the query bound preserves `IsAdaptivePCPVerifier`. -/
theorem IsAdaptivePCPVerifier.mono_queries {r q q' : ℕ → ℕ} {V : AdaptivePCPVerifier α} {A : Set α}
    (hq : ∀ n, q n ≤ q' n) (h : IsAdaptivePCPVerifier enc r q V A) :
    IsAdaptivePCPVerifier enc r q' V A :=
  { h with length_answers_le a π ρ hρ := (h.length_answers_le a π ρ hρ).trans (hq _) }

end AdaptiveSpec

section AdaptiveClass

variable {α : Type}

/-- The adaptive class `AdaptivePCP(r, q)` with respect to the encoding `enc` of instances: the
problems with a polynomial-time adaptive verifier using `O(r n)` random bits and `O(q n)` queries
on instances whose encoding has length `n`. -/
def AdaptivePCP (r q : ℕ → ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (V : AdaptivePCPVerifier α) (c d : ℕ), V.PolyTime enc ∧
    IsAdaptivePCPVerifier enc (fun n => c * r n) (fun n => d * q n) V A}

variable {enc : α ↪ List Bool}

/-- Characterization of membership in `AdaptivePCP r q enc`. -/
theorem mem_AdaptivePCP {r q : ℕ → ℕ} {A : Set α} : A ∈ AdaptivePCP r q enc ↔
    ∃ (V : AdaptivePCPVerifier α) (c d : ℕ), V.PolyTime enc ∧
      IsAdaptivePCPVerifier enc (fun n => c * r n) (fun n => d * q n) V A :=
  Iff.rfl

/-- More randomness gives a larger adaptive PCP class. -/
theorem AdaptivePCP_mono_randomness {r r' q : ℕ → ℕ} (hr : ∀ n, r n ≤ r' n) :
    AdaptivePCP r q enc ⊆ AdaptivePCP r' q enc :=
  fun _ ⟨V, c, d, hV, h⟩ => ⟨V, c, d, hV, h.mono_randomness fun n => Nat.mul_le_mul_left c (hr n)⟩

/-- More queries give a larger adaptive PCP class. -/
theorem AdaptivePCP_mono_queries {r q q' : ℕ → ℕ} (hq : ∀ n, q n ≤ q' n) :
    AdaptivePCP r q enc ⊆ AdaptivePCP r q' enc :=
  fun _ ⟨V, c, d, hV, h⟩ => ⟨V, c, d, hV, h.mono_queries fun n => Nat.mul_le_mul_left d (hq n)⟩

end AdaptiveClass

/-! ### Embedding non-adaptive verifiers into adaptive verifiers -/

namespace PCPVerifier

section ToAdaptive

variable {α : Type*}

/-- View a non-adaptive PCP verifier as an adaptive PCP verifier that asks its precomputed queries
in order. -/
def toAdaptive (V : PCPVerifier α) : AdaptivePCPVerifier α where
  coins := V.coins
  queryLimit p := (V.queries p).length
  nextQuery x := (V.queries (x.input, x.random))[x.answers.length]?
  verdict := V.verdict

/-- `V.toAdaptive` uses the same coin count as `V`. -/
@[simp, scoped grind =]
theorem coins_toAdaptive (V : PCPVerifier α) (a : α) : V.toAdaptive.coins a = V.coins a := rfl

/-- `V.toAdaptive` executes `(V.queries p).length` query steps. -/
@[simp, scoped grind =]
theorem queryLimit_toAdaptive (V : PCPVerifier α) (p : α × List Bool) :
    V.toAdaptive.queryLimit p = (V.queries p).length := rfl

/-- `V.toAdaptive` asks for the next entry of `V.queries`. -/
@[simp, scoped grind =]
theorem nextQuery_toAdaptive (V : PCPVerifier α) (x : PCPVerdictInput α) :
    V.toAdaptive.nextQuery x = (V.queries (x.input, x.random))[x.answers.length]? := rfl

/-- `V.toAdaptive` applies the same verdict function as `V`. -/
@[simp, scoped grind =]
theorem verdict_toAdaptive (V : PCPVerifier α) (x : PCPVerdictInput α) :
    V.toAdaptive.verdict x = V.verdict x := rfl

/-- After `k ≤ (V.queries (a, ρ)).length` steps, `V.toAdaptive` has read the answers to the first
`k` positions of `V.queries (a, ρ)`. -/
theorem runAnswers_toAdaptive (V : PCPVerifier α) (a : α) (π ρ : List Bool) {k : ℕ}
    (hk : k ≤ (V.queries (a, ρ)).length) :
    V.toAdaptive.runAnswers a π ρ k = answers π ((V.queries (a, ρ)).take k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < (V.queries (a, ρ)).length := Nat.lt_of_succ_le hk
    rw [AdaptivePCPVerifier.runAnswers_succ, ih (Nat.le_of_lt hk')]
    have hlen : (answers π ((V.queries (a, ρ)).take k)).length = k := by
      simp [Nat.le_of_lt hk']
    simp only [hlen, ↓reduceIte, nextQuery_toAdaptive, List.getElem?_eq_getElem hk']
    rw [List.take_succ_eq_append_getElem hk', answers_append, answers_cons, answers_nil]

/-- `V.toAdaptive` reads the exact same answer list as `V`. -/
@[simp, scoped grind =]
theorem answers_toAdaptive (V : PCPVerifier α) (a : α) (π ρ : List Bool) :
    V.toAdaptive.answers a π ρ = answers π (V.queries (a, ρ)) := by
  rw [AdaptivePCPVerifier.answers, queryLimit_toAdaptive, V.runAnswers_toAdaptive a π ρ le_rfl,
    List.take_length]

/-- `V.toAdaptive` accepts the exact same `(a, π, ρ)` triples as `V`. -/
@[simp, scoped grind =]
theorem accepts_toAdaptive (V : PCPVerifier α) (a : α) (π ρ : List Bool) :
    V.toAdaptive.accepts a π ρ = V.accepts a π ρ := by
  simp [AdaptivePCPVerifier.accepts, PCPVerifier.accepts]

/-- `V.toAdaptive` has the exact same acceptance count as `V`. -/
@[simp, scoped grind =]
theorem acceptCount_toAdaptive (V : PCPVerifier α) (a : α) (π : List Bool) :
    V.toAdaptive.acceptCount a π = V.acceptCount a π := by
  unfold AdaptivePCPVerifier.acceptCount PCPVerifier.acceptCount
  change (Finset.univ.filter fun ρ : Fin (V.coins a) → Bool =>
      V.toAdaptive.accepts a π (List.ofFn ρ) = true).card = _
  congr 1
  ext ρ
  simp

end ToAdaptive

/-- Embedding a polynomial-time non-adaptive verifier yields a polynomial-time adaptive verifier. -/
theorem PolyTime.toAdaptive {α : Type} {enc : α ↪ List Bool} {V : PCPVerifier α}
    (hV : V.PolyTime enc) : V.toAdaptive.PolyTime enc where
  coins := hV.coins
  queryLimit := (ComputableInPolyTime.length_list encNat).comp hV.queries
  nextQuery := by
    have hq : ComputableInPolyTime
        (fun x : PCPVerdictInput α => V.queries (x.input, x.random))
        (encPCPVerdictInput enc) (encList encNat) :=
      hV.queries.comp ((encPCPVerdictInput_input_polyTime enc .id').prod
        (encPCPVerdictInput_random_polyTime enc .id'))
    have hlen : ComputableInPolyTime (fun x : PCPVerdictInput α => x.answers.length)
        (encPCPVerdictInput enc) encUnary :=
      (ComputableInPolyTime.length_bits).comp (encPCPVerdictInput_answers_polyTime enc .id')
    exact ComputableInPolyTime.getElem? hq hlen
  verdict := hV.verdict

end PCPVerifier

/-- Every non-adaptive PCP verifier specification transfers verbatim to `V.toAdaptive`. -/
theorem IsPCPVerifier.toAdaptive {α : Type*} {enc : α ↪ List Bool} {r q : ℕ → ℕ}
    {V : PCPVerifier α} {A : Set α} (h : IsPCPVerifier enc r q V A) :
    IsAdaptivePCPVerifier enc r q V.toAdaptive A where
  coins_le := h.coins_le
  length_answers_le a π ρ hρ := by simpa using h.length_queries_le a ρ hρ
  complete a ha := by simpa using h.complete a ha
  sound a ha π := by simpa using h.sound a ha π

/-- Every non-adaptive PCP language is an adaptive PCP language with the same randomness and query
bounds. -/
theorem PCP_subset_AdaptivePCP {α : Type} {enc : α ↪ List Bool} (r q : ℕ → ℕ) :
    PCP r q enc ⊆ AdaptivePCP r q enc :=
  fun _ ⟨V, c, d, hV, h⟩ => ⟨V.toAdaptive, c, d, hV.toAdaptive, h.toAdaptive⟩

/-! ### Simulating constant-query adaptive verifiers non-adaptively -/

namespace AdaptivePCPVerifier

/-- All binary answer prefixes of length strictly less than `d`, ordered by length. These index the
`2 ^ d - 1` internal nodes of the depth-`d` binary adaptive query tree. -/
def queryTreePrefixes (d : ℕ) : List (List Bool) :=
  (List.range d).flatMap BitString.enumList

/-- There are `2 ^ d - 1` binary prefixes of length `< d`. -/
@[simp, scoped grind =]
theorem length_queryTreePrefixes (d : ℕ) : (queryTreePrefixes d).length = 2 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [queryTreePrefixes, List.range_succ, List.flatMap_append, List.length_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, BitString.length_enumList] at ih ⊢
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [ih, pow_succ]
    omega

/-- A bitstring belongs to `queryTreePrefixes d` if and only if its length is strictly less than
`d`. -/
@[simp, scoped grind =]
theorem mem_queryTreePrefixes {d : ℕ} {u : List Bool} :
    u ∈ queryTreePrefixes d ↔ u.length < d := by
  simp [queryTreePrefixes, BitString.mem_enumList]

section ToNonAdaptive

variable {α : Type*}

/-- Replay up to `k` adaptive steps of `V` using a precomputed answer table `ans` indexed by
`queryTreePrefixes d`. -/
def traceAnswers (V : AdaptivePCPVerifier α) (d : ℕ) (a : α) (ρ ans : List Bool) :
    ℕ → List Bool
  | 0 => []
  | k + 1 =>
    let prev := V.traceAnswers d a ρ ans k
    if decide (prev.length = k) && decide (k < V.queryLimit (a, ρ)) &&
        (V.nextQuery ⟨a, ρ, prev⟩).isSome then
      prev ++ [ans.getD ((queryTreePrefixes d).idxOf prev) false]
    else
      prev

/-- Simulate an adaptive PCP verifier non-adaptively up to `d` queries by querying all `2 ^ d - 1`
nodes of its depth-`d` binary query tree upfront and tracing the adaptive path during `verdict`. -/
def toNonAdaptive (V : AdaptivePCPVerifier α) (d : ℕ) : PCPVerifier α where
  coins := V.coins
  queries p := (queryTreePrefixes d).map fun u => (V.nextQuery ⟨p.1, p.2, u⟩).getD 0
  verdict x := V.verdict ⟨x.input, x.random, V.traceAnswers d x.input x.random x.answers d⟩

/-- The non-adaptive tree simulation preserves the coin count. -/
@[simp, scoped grind =]
theorem coins_toNonAdaptive (V : AdaptivePCPVerifier α) (d : ℕ) (a : α) :
    (V.toNonAdaptive d).coins a = V.coins a := rfl

/-- The depth-`d` non-adaptive tree simulation always issues `2 ^ d - 1` queries. -/
@[simp, scoped grind =]
theorem length_queries_toNonAdaptive (V : AdaptivePCPVerifier α) (d : ℕ) (p : α × List Bool) :
    ((V.toNonAdaptive d).queries p).length = 2 ^ d - 1 := by
  simp [toNonAdaptive]

/-- For every `k ≤ d`, tracing `k` steps on the tree answers of `V.toNonAdaptive d` recovers
`V.runAnswers a π ρ (min k (V.queryLimit (a, ρ)))`. -/
theorem traceAnswers_answers_toNonAdaptive (V : AdaptivePCPVerifier α) (d : ℕ) (a : α)
    (π ρ : List Bool) {k : ℕ} (hk : k ≤ d) :
    V.traceAnswers d a ρ (PCPVerifier.answers π ((V.toNonAdaptive d).queries (a, ρ))) k =
      V.runAnswers a π ρ (min k (V.queryLimit (a, ρ))) := by
  induction k with
  | zero => simp [traceAnswers]
  | succ k ih =>
    have hkd : k < d := Nat.lt_of_succ_le hk
    rw [traceAnswers, ih (Nat.le_of_lt hkd)]
    by_cases hlim : k < V.queryLimit (a, ρ)
    · have hmink : min k (V.queryLimit (a, ρ)) = k := Nat.min_eq_left (Nat.le_of_lt hlim)
      have hminS : min (k + 1) (V.queryLimit (a, ρ)) = k + 1 := Nat.min_eq_left hlim
      rw [hmink, hminS, runAnswers_succ]
      by_cases hlen : (V.runAnswers a π ρ k).length = k
      · have hmem : V.runAnswers a π ρ k ∈ queryTreePrefixes d :=
          mem_queryTreePrefixes.mpr (by omega)
        have hidx_lt : (queryTreePrefixes d).idxOf (V.runAnswers a π ρ k) <
            (queryTreePrefixes d).length := List.idxOf_lt_length_iff.mpr hmem
        have hget : (queryTreePrefixes d)[(queryTreePrefixes d).idxOf (V.runAnswers a π ρ k)] =
            V.runAnswers a π ρ k := List.getElem_idxOf hidx_lt
        cases hq : V.nextQuery ⟨a, ρ, V.runAnswers a π ρ k⟩ with
        | none =>
          simp [hlen, hlim, hq]
        | some pos =>
          have hq_len : (queryTreePrefixes d).idxOf (V.runAnswers a π ρ k) <
              ((V.toNonAdaptive d).queries (a, ρ)).length := by
            simpa [toNonAdaptive] using hidx_lt
          have hans :
              (PCPVerifier.answers π ((V.toNonAdaptive d).queries (a, ρ))).getD
                  ((queryTreePrefixes d).idxOf (V.runAnswers a π ρ k)) false =
                π.getD pos false := by
            rw [PCPVerifier.getD_answers π _ hq_len]
            simp [toNonAdaptive, hget, hq]
          simp only [hlen, hlim, hq, decide_true, Bool.and_self, Option.isSome_some, ↓reduceIte,
            hans]
      · simp [hlen]
    · have hmink : min k (V.queryLimit (a, ρ)) = V.queryLimit (a, ρ) :=
        Nat.min_eq_right (Nat.le_of_not_lt hlim)
      have hminS : min (k + 1) (V.queryLimit (a, ρ)) = V.queryLimit (a, ρ) :=
        Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_lt hlim))
      simp [hlim, hmink, hminS]

/-- Whenever `V` makes at most `d` queries on `(a, π, ρ)`, its depth-`d` non-adaptive simulation
computes the exact same verdict. -/
theorem accepts_toNonAdaptive_of_length_le (V : AdaptivePCPVerifier α) (d : ℕ) (a : α)
    (π ρ : List Bool) (h : (V.answers a π ρ).length ≤ d) :
    (V.toNonAdaptive d).accepts a π ρ = V.accepts a π ρ := by
  change V.verdict ⟨a, ρ,
      V.traceAnswers d a ρ (PCPVerifier.answers π ((V.toNonAdaptive d).queries (a, ρ))) d⟩ =
    V.verdict ⟨a, ρ, V.answers a π ρ⟩
  rw [V.traceAnswers_answers_toNonAdaptive d a π ρ le_rfl,
    ← V.runAnswers_eq_of_length_le a π ρ h, answers]

end ToNonAdaptive

section ToNonAdaptivePolyTime

variable {α : Type}

private theorem polyTime_traceAnswers {enc : α ↪ List Bool} {V : AdaptivePCPVerifier α}
    (hV : V.PolyTime enc) (d k : ℕ) :
    ComputableInPolyTime
      (fun x : PCPVerdictInput α => V.traceAnswers d x.input x.random x.answers k)
      (encPCPVerdictInput enc) encBits := by
  induction k with
  | zero =>
    exact ComputableInPolyTime.const []
  | succ k ih =>
    have hprev_len : ComputableInPolyTime
        (fun x : PCPVerdictInput α => (V.traceAnswers d x.input x.random x.answers k).length)
        (encPCPVerdictInput enc) encUnary :=
      ComputableInPolyTime.length_bits.comp ih
    have heq_k : ComputableInPolyTime
        (fun x : PCPVerdictInput α =>
          decide ((V.traceAnswers d x.input x.random x.answers k).length = k))
        (encPCPVerdictInput enc) encBool := by
      have _ := hprev_len
      polytime
    have hlim : ComputableInPolyTime
        (fun x : PCPVerdictInput α => V.queryLimit (x.input, x.random))
        (encPCPVerdictInput enc) encUnary :=
      hV.queryLimit.comp ((encPCPVerdictInput_input_polyTime enc .id').prod
        (encPCPVerdictInput_random_polyTime enc .id'))
    have hlt_lim : ComputableInPolyTime
        (fun x : PCPVerdictInput α => decide (k < V.queryLimit (x.input, x.random)))
        (encPCPVerdictInput enc) encBool := by
      have _ := hlim
      polytime
    have hnext : ComputableInPolyTime
        (fun x : PCPVerdictInput α =>
          V.nextQuery ⟨x.input, x.random, V.traceAnswers d x.input x.random x.answers k⟩)
        (encPCPVerdictInput enc) (encSilentOption encNat) :=
      hV.nextQuery.comp (encPCPVerdictInput_mk_polyTime enc
        (encPCPVerdictInput_input_polyTime enc .id')
        (encPCPVerdictInput_random_polyTime enc .id')
        ih)
    have hsome : ComputableInPolyTime
        (fun x : PCPVerdictInput α =>
          (V.nextQuery ⟨x.input, x.random, V.traceAnswers d x.input x.random x.answers k⟩).isSome)
        (encPCPVerdictInput enc) encBool :=
      ComputableInPolyTime.optionIsSome hnext
    have hcond : ComputableInPolyTime
        (fun x : PCPVerdictInput α =>
          decide ((V.traceAnswers d x.input x.random x.answers k).length = k) &&
          decide (k < V.queryLimit (x.input, x.random)) &&
          (V.nextQuery ⟨x.input, x.random, V.traceAnswers d x.input x.random x.answers k⟩).isSome)
        (encPCPVerdictInput enc) encBool :=
      (heq_k.bool_and' hlt_lim).bool_and' hsome
    have hidx : ComputableInPolyTime
        (fun x : PCPVerdictInput α =>
          (queryTreePrefixes d).idxOf (V.traceAnswers d x.input x.random x.answers k))
        (encPCPVerdictInput enc) encUnary :=
      (ComputableInPolyTime.idxOfWithInput (ComputableInPolyTime.const (queryTreePrefixes d))
        ih).of_enc_eq fun x => by
        congr 1
        simp only [List.idxOf]
        congr 1
        funext y
        simp
    have hbit : ComputableInPolyTime
        (fun x : PCPVerdictInput α =>
          x.answers.getD
            ((queryTreePrefixes d).idxOf (V.traceAnswers d x.input x.random x.answers k)) false)
        (encPCPVerdictInput enc) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (encPCPVerdictInput_answers_polyTime enc .id') hidx
        false
    have hthen : ComputableInPolyTime
        (fun x : PCPVerdictInput α =>
          V.traceAnswers d x.input x.random x.answers k ++
            [x.answers.getD
              ((queryTreePrefixes d).idxOf (V.traceAnswers d x.input x.random x.answers k)) false])
        (encPCPVerdictInput enc) encBits :=
      ComputableInPolyTime.bitsAppend ih
        (ComputableInPolyTime.bitsCons hbit (ComputableInPolyTime.const []))
    exact (hcond.ite hthen ih).of_enc_eq fun x => by simp only [traceAnswers]

/-- For any fixed constant query depth `d`, the non-adaptive tree simulation `V.toNonAdaptive d`
preserves polynomial-time computability. -/
theorem PolyTime.toNonAdaptive {enc : α ↪ List Bool} {V : AdaptivePCPVerifier α}
    (hV : V.PolyTime enc) (d : ℕ) : (V.toNonAdaptive d).PolyTime enc where
  coins := hV.coins
  queries := by
    have hq : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool => V.nextQuery ⟨q.1.1, q.1.2, q.2⟩)
        (encProd (encProd enc encBits) encBits) (encSilentOption encNat) :=
      hV.nextQuery.comp (encPCPVerdictInput_mk_polyTime enc
        (ComputableInPolyTime.fst' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
    have hnode : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool => (V.nextQuery ⟨q.1.1, q.1.2, q.2⟩).getD 0)
        (encProd (encProd enc encBits) encBits) encNat :=
      (ComputableInPolyTime.optionGetD encNat).comp (hq.prod (ComputableInPolyTime.const 0))
    exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.const (queryTreePrefixes d)) hnode
  verdict :=
    hV.verdict.comp (encPCPVerdictInput_mk_polyTime enc
      (encPCPVerdictInput_input_polyTime enc .id')
      (encPCPVerdictInput_random_polyTime enc .id')
      (polyTime_traceAnswers hV d d))

end ToNonAdaptivePolyTime

end AdaptivePCPVerifier

/-- Every adaptive PCP verifier with a constant query bound `d` induces a non-adaptive verifier
with the same randomness bound and at most `2 ^ d - 1` queries. -/
theorem IsAdaptivePCPVerifier.toNonAdaptive {α : Type*} {enc : α ↪ List Bool} {r : ℕ → ℕ} {d : ℕ}
    {V : AdaptivePCPVerifier α} {A : Set α}
    (h : IsAdaptivePCPVerifier enc r (fun _ => d) V A) :
    IsPCPVerifier enc r (fun _ => 2 ^ d - 1) (V.toNonAdaptive d) A where
  coins_le := h.coins_le
  length_queries_le a ρ _ := by simp
  complete a ha := by
    obtain ⟨π, hπ⟩ := h.complete a ha
    refine ⟨π, fun ρ hρ => ?_⟩
    rw [V.accepts_toNonAdaptive_of_length_le d a π ρ (h.length_answers_le a π ρ hρ)]
    exact hπ ρ hρ
  sound a ha π := by
    have hcnt : (V.toNonAdaptive d).acceptCount a π = V.acceptCount a π := by
      unfold PCPVerifier.acceptCount AdaptivePCPVerifier.acceptCount
      change (Finset.univ.filter fun ρ : Fin (V.coins a) → Bool =>
          (V.toNonAdaptive d).accepts a π (List.ofFn ρ) = true).card = _
      congr 1
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [V.accepts_toNonAdaptive_of_length_le d a π (List.ofFn ρ)
        (h.length_answers_le a π (List.ofFn ρ) List.length_ofFn)]
    rw [hcnt, AdaptivePCPVerifier.coins_toNonAdaptive]
    exact h.sound a ha π

/-- Any adaptive PCP with a constant query bound `q` can be simulated non-adaptively with the same
randomness bound and constant query bound `q` (absorbing `2 ^ (d * q) - 1` into the multiplicative
constant). -/
theorem AdaptivePCP_const_subset_PCP {α : Type} {enc : α ↪ List Bool} (r : ℕ → ℕ) (q : ℕ) :
    AdaptivePCP r (fun _ => q) enc ⊆ PCP r (fun _ => q) enc := by
  rintro A ⟨V, c, d, hV, hpcp⟩
  refine ⟨V.toNonAdaptive (d * q), c, 2 ^ (d * q) - 1, hV.toNonAdaptive (d * q), ?_⟩
  refine hpcp.toNonAdaptive.mono_queries fun _ => ?_
  cases q with
  | zero => simp
  | succ q => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos q)

/-- **Arora and Barak, Chapter 11, Remark 11.7:** for every randomness bound `r` and every constant
query bound `q`, adaptive and non-adaptive `PCP` coincide. -/
theorem AdaptivePCP_const_eq_PCP {α : Type} {enc : α ↪ List Bool} (r : ℕ → ℕ) (q : ℕ) :
    AdaptivePCP r (fun _ => q) enc = PCP r (fun _ => q) enc :=
  Set.Subset.antisymm (AdaptivePCP_const_subset_PCP r q) (PCP_subset_AdaptivePCP r (fun _ => q))

end Cslib.Complexity
