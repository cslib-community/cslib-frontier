/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# The classes PCP(r, q)

A probabilistically checkable proof system for a problem `A` [Arora and Safra][AroraSafra1998],
[Arora and Barak, Chapter 11][AroraBarak09] is a verifier that, on an instance `a`, reads a random
string `ρ`, computes from `a` and `ρ` a list of positions in a proof `π`, reads the bits of `π` at
those positions, and accepts or rejects. Every member of `A` has a proof that is accepted for every
random string (completeness), and for a non-member every proof is rejected for at least half of the
random strings (soundness).

## Non-adaptivity

A verifier (`PCPVerifier`, also aliased as `NonAdaptivePCPVerifier`) consists of three functions:
the number of random bits it uses on an instance, the positions it queries, and its verdict on a
`PCPVerdictInput` holding the instance, the random string, and the proof bits read. It is
**non-adaptive**, as in Arora and Barak: all queried positions depend only on the instance and the
random string, never on earlier proof bits. A proof is a finite string, and a position past its end
reads as `false`.

For the **adaptive** counterpart, where each query position may depend on previously read proof
bits, see `Cslib.Complexity.AdaptivePCPVerifier` and `Cslib.Complexity.AdaptivePCP` in
`CslibFrontier/Computability/Complexity/Classes/PCP/Adaptive.lean` (which proves that adaptive and
non-adaptive `PCP` coincide for every constant query bound `q`,
`Cslib.Complexity.AdaptivePCP_const_eq_PCP`), and `Cslib.Complexity.PCPPoly` in
`CslibFrontier/Computability/Complexity/Classes/PCP/Oracle.lean` for the polynomial-query
proof-oracle model.

## Efficiency and resource bounds

The verifier is polynomial-time (`PCPVerifier.PolyTime`) when all three functions are computable
in polynomial time, with the number of random bits in unary, queried positions in binary, and the
verdict taking `PCPVerdictInput α` under `encPCPVerdictInput enc`. Encoding the coin count in unary
enforces that a polynomial-time verifier can toss at most `poly(|enc a|)` coins even when `r` is
superpolynomial, so `queries` and `verdict` (whose time is measured in the length of `(a, ρ)` and
the bits read) always run in time polynomial in the length of the encoded instance.

`PCP r q enc` (aliased as `NonAdaptivePCP r q enc`) follows Arora and Barak in allowing
multiplicative constant factors: a problem is in it when, for some constants `c` and `d`, a
polynomial-time verifier uses at most `c * r n` random bits and at most `d * q n` queries on
instances whose encoding has length `n`. The verifier computes the number of random bits it uses
itself, and `r` only bounds it. (If the verifier were handed exactly `c * r n` random bits, an
uncomputable `r` could smuggle information into the length of the random string and put undecidable
problems into the class.)

Using `c * r n` and `d * q n` (without an additive constant) intentionally preserves exact
zero-coin and zero-query semantics: `PCP(0, q)` forces `V.coins a = 0` on every instance
(`IsPCPVerifier.coins_eq_zero`), and `PCP(r, 0)` forces `V.queries (a, ρ) = []`
(`IsPCPVerifier.queries_eq_nil`). At the individual-verifier level, `r = Nat.log 2` vanishes at
`n = 0, 1`, so any verifier satisfying `IsPCPVerifier enc (fun n => c * Nat.log 2 n) q V A` must
use zero coins on instances of encoded length at most `1` (`IsPCPVerifier.coins_eq_zero_of_log`);
for this reason concrete verifier statements (`PCP_log_subset_NP`, `NP_eq_PCP_log`, `PCP_zero_log`)
write `fun n => Nat.log 2 n + 1`. At the class level, finitely many short instances can be decided
directly with zero coins and zero queries, so
`PCP (Nat.log 2) q enc = PCP (fun n => Nat.log 2 n + 1) q enc`
(`PCP_log_eq_PCP_log_add_one`) and `PCP r (Nat.log 2) enc = PCP r (fun n => Nat.log 2 n + 1) enc`
(`PCP_queries_log_eq_log_add_one`).

The PCP theorem, `NP = PCP(log n, 1)`, is proved as `Cslib.Complexity.NP_eq_PCP_log` in
`Computability/PCP/Completeness`, whose module documentation outlines the proof and names its
stages in `Cslib.PCP`.

## Main definitions

* `Cslib.Complexity.PCPVerdictInput`, with `enc_structure` encoding `encPCPVerdictInput`.
* `Cslib.Complexity.PCPVerifier` (aliased as `Cslib.Complexity.NonAdaptivePCPVerifier`), with
  `PCPVerifier.answers`, `PCPVerifier.accepts`, `PCPVerifier.acceptCount`, and
  `PCPVerifier.PolyTime`.
* `Cslib.Complexity.IsPCPVerifier` (aliased as `Cslib.Complexity.IsNonAdaptivePCPVerifier`): the
  bounds on random bits and queries, completeness and soundness.
* `Cslib.Complexity.PCP` (aliased as `Cslib.Complexity.NonAdaptivePCP`).

## Main results

* `Cslib.Complexity.PCP_mono_randomness`, `Cslib.Complexity.PCP_mono_queries`,
  `Cslib.Complexity.PCP_mono_of_eventually_le`: monotonicity in randomness and queries (including
  ignoring finitely many short input lengths).
* `Cslib.Complexity.IsPCPVerifier.coins_eq_zero`, `Cslib.Complexity.IsPCPVerifier.queries_eq_nil`,
  `Cslib.Complexity.IsPCPVerifier.coins_eq_zero_of_log`: exact zero-resource semantics and the
  `n ≤ 1` boundary of `Nat.log 2`.
* `Cslib.Complexity.PCP_log_eq_PCP_log_add_one`,
  `Cslib.Complexity.PCP_queries_log_eq_log_add_one`: class-level equivalence of `Nat.log 2` and
  `fun n => Nat.log 2 n + 1`.

## References

* [S. Arora, S. Safra, *Probabilistic checking of proofs*][AroraSafra1998]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Input to a PCP verifier's verdict function: the problem instance, the verifier's random
string, and the proof bits read at the queried positions. -/
@[ext]
structure PCPVerdictInput (α : Type*) where
  /-- The problem instance. -/
  input : α
  /-- The verifier's random string. -/
  random : List Bool
  /-- The proof bits read at the queried positions. -/
  answers : List Bool

section VerdictEncoding

variable {α : Type}

-- `enc_structure` invokes pair-projection/constructor certificates (`PairEncoding`,
-- `ComputableInPolyTime.prod`), which currently require paired components to share universe `Type`.
/-- The encoding of a PCP verdict input: the framed instance, the framed random string, then the
queried proof bits. -/
enc_structure encPCPVerdictInput (enc : α ↪ List Bool) : PCPVerdictInput α where
  input : enc, random : encBits, answers : encBits

end VerdictEncoding

/-- A non-adaptive verifier of probabilistically checkable proofs for instances of type `α`: all
queried positions are computed from the instance and the random string before any proof bits are
read. -/
structure PCPVerifier (α : Type*) where
  /-- The number of random bits used on an instance. -/
  coins : α → ℕ
  /-- The positions of the proof read on an instance and a random string. -/
  queries : α × List Bool → List ℕ
  /-- The verdict on an instance, a random string, and the bits read at the queried positions. -/
  verdict : PCPVerdictInput α → Bool

/-- Explicit synonym emphasizing that `PCPVerifier` is non-adaptive. -/
abbrev NonAdaptivePCPVerifier (α : Type*) := PCPVerifier α

namespace PCPVerifier

section Semantics

variable {α : Type*}

/-- The bits of the proof `π` at the positions `is`; a position past the end of `π` reads as
`false`. -/
def answers (π : List Bool) (is : List ℕ) : List Bool := is.map fun i => π.getD i false

/-- Reading no positions returns the empty answer list. -/
@[simp, scoped grind =]
theorem answers_nil (π : List Bool) : answers π [] = [] := rfl

/-- Reading a cons of positions reads the head position followed by the tail positions. -/
@[simp, scoped grind =]
theorem answers_cons (π : List Bool) (i : ℕ) (is : List ℕ) :
    answers π (i :: is) = π.getD i false :: answers π is := rfl

/-- Reading concatenated position lists concatenates their answer lists. -/
@[simp, scoped grind =]
theorem answers_append (π : List Bool) (is js : List ℕ) :
    answers π (is ++ js) = answers π is ++ answers π js :=
  List.map_append

/-- The number of bits read equals the number of queried positions. -/
@[simp, scoped grind =]
theorem length_answers (π : List Bool) (is : List ℕ) : (answers π is).length = is.length :=
  List.length_map _

/-- Looking up an in-bounds entry of `answers π is` returns the bit of `π` at the corresponding
queried position. -/
@[scoped grind =]
theorem getD_answers (π : List Bool) (is : List ℕ) {j : ℕ} (hj : j < is.length) :
    (answers π is).getD j false = π.getD is[j] false := by
  simp [answers, List.getD_eq_getElem?_getD, hj]

/-- Reading every position of a proof below its length recovers the proof. -/
@[simp, scoped grind =]
theorem answers_range_length (π : List Bool) : answers π (List.range π.length) = π := by
  apply List.ext_getElem (by simp [answers])
  intro i _ h
  simp [answers, List.getElem?_eq_getElem h]

/-- The verdict of `V` on the instance `a` with the proof `π` and the random string `ρ`. -/
def accepts (V : PCPVerifier α) (a : α) (π ρ : List Bool) : Bool :=
  V.verdict ⟨a, ρ, answers π (V.queries (a, ρ))⟩

/-- The number of random strings of length `V.coins a` on which `V` accepts `(a, π)`. -/
def acceptCount (V : PCPVerifier α) (a : α) (π : List Bool) : ℕ :=
  (Finset.univ.filter fun ρ : Fin (V.coins a) → Bool => V.accepts a π (List.ofFn ρ) = true).card

/-- At universe `Type`, `V.acceptCount a π` is definitionally equal to
`Cslib.Complexity.acceptCount` applied to `V.accepts`. -/
theorem acceptCount_eq_complexityAcceptCount {α : Type} (V : PCPVerifier α) (a : α)
    (π : List Bool) :
    V.acceptCount a π =
      Cslib.Complexity.acceptCount (fun x => V.accepts x.1 π x.2) a (V.coins a) :=
  rfl

/-- Two verifiers with the same coin count and acceptance predicate on `(a, π)` have the same
acceptance count. -/
theorem acceptCount_congr {V W : PCPVerifier α} {a : α} {π : List Bool}
    (hcoins : V.coins a = W.coins a)
    (hacc : ∀ ρ : List Bool, ρ.length = V.coins a → V.accepts a π ρ = W.accepts a π ρ) :
    V.acceptCount a π = W.acceptCount a π := by
  have aux : ∀ {n₁ n₂ : ℕ} (_ : n₁ = n₂) {f g : List Bool → Bool},
      (∀ ρ, ρ.length = n₁ → f ρ = g ρ) →
      (Finset.univ.filter fun ρ : Fin n₁ → Bool => f (List.ofFn ρ) = true).card =
        (Finset.univ.filter fun ρ : Fin n₂ → Bool => g (List.ofFn ρ) = true).card := by
    rintro _ _ rfl f g h
    congr 1
    ext ρ
    simp [h (List.ofFn ρ) List.length_ofFn]
  exact aux hcoins hacc

/-- At most all `2 ^ V.coins a` random strings are accepted. -/
theorem acceptCount_le_two_pow (V : PCPVerifier α) (a : α) (π : List Bool) :
    V.acceptCount a π ≤ 2 ^ V.coins a :=
  (Finset.card_filter_le _ _).trans (by simp)

scoped grind_pattern acceptCount_le_two_pow => V.acceptCount a π

/-- With zero random bits, `V.acceptCount` is `1` if `V` accepts on `[]` and `0` otherwise. -/
theorem acceptCount_of_coins_eq_zero {V : PCPVerifier α} {a : α} (h : V.coins a = 0)
    (π : List Bool) :
    V.acceptCount a π = if V.accepts a π [] = true then 1 else 0 := by
  unfold acceptCount
  rw [h, Finset.univ_unique, Finset.filter_singleton]
  split_ifs with h₁ h₂ h₂ <;> simp_all

/-- Every random string of length `V.coins a` is accepted if and only if `V.acceptCount a π`
equals `2 ^ V.coins a`. -/
theorem acceptCount_eq_two_pow_iff (V : PCPVerifier α) (a : α) (π : List Bool) :
    V.acceptCount a π = 2 ^ V.coins a ↔
      ∀ ρ : List Bool, ρ.length = V.coins a → V.accepts a π ρ = true := by
  have hcard : (Finset.univ : Finset (Fin (V.coins a) → Bool)).card = 2 ^ V.coins a := by simp
  rw [acceptCount, ← hcard, Finset.card_filter_eq_iff]
  constructor
  · intro h ρ hρ
    have hof : List.ofFn (fun i : Fin (V.coins a) => ρ[i.val]'(hρ.symm ▸ i.isLt)) = ρ :=
      List.ext_getElem (by simp [hρ]) (by simp)
    simpa only [hof] using h (fun i => ρ[i.val]'(hρ.symm ▸ i.isLt)) (Finset.mem_univ _)
  · intro h w _
    exact h (List.ofFn w) List.length_ofFn

end Semantics

section PolyTime

variable {α : Type}

/-- A verifier is polynomial-time, with respect to the encoding `enc` of instances, when its
number of random bits (in unary), its queried positions (in binary) and its verdict (on
`PCPVerdictInput α` encoded by `encPCPVerdictInput enc`) are computable in polynomial time.
Measuring `coins` in unary ensures `V.coins a ≤ poly(|enc a|)`, so the combined input `(a, ρ)` to
`queries` and `verdict` has length polynomial in `|enc a|`. -/
structure PolyTime (enc : α ↪ List Bool) (V : PCPVerifier α) : Prop where
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins : ComputableInPolyTime V.coins enc encUnary
  /-- The queried positions are computable in polynomial time, in binary. -/
  queries : ComputableInPolyTime V.queries (encProd enc encBits) (encList encNat)
  /-- The verdict is computable in polynomial time. -/
  verdict : ComputableInPolyTime V.verdict (encPCPVerdictInput enc) encBool

/-- Every polynomial-time PCP verifier uses at most polynomially many random bits in the encoded
instance length, regardless of the external randomness parameter `r`. -/
theorem PolyTime.exists_coins_le_poly {enc : α ↪ List Bool} {V : PCPVerifier α}
    (hV : V.PolyTime enc) : ∃ c d : ℕ, ∀ a, V.coins a ≤ c * ((enc a).length + 1) ^ d := by
  simpa only [encUnary_apply, List.length_replicate] using hV.coins.polyBounded_length.exists_le

end PolyTime

end PCPVerifier

section VerifierSpec

variable {α : Type*}

/-- `V` is a non-adaptive verifier for `A` using at most `r n` random bits and at most `q n`
queries on instances whose encoding has length `n`: every member of `A` has a proof that is
accepted for every random string, and for every non-member, every proof is accepted for at most half
of the random strings. The random strings on an instance `a` are those of length `V.coins a`. -/
structure IsPCPVerifier (enc : α ↪ List Bool) (r q : ℕ → ℕ) (V : PCPVerifier α) (A : Set α) :
    Prop where
  /-- At most `r n` random bits on an instance whose encoding has length `n`. -/
  coins_le : ∀ a, V.coins a ≤ r (enc a).length
  /-- At most `q n` queries on an instance whose encoding has length `n`. -/
  length_queries_le :
    ∀ a (ρ : List Bool), ρ.length = V.coins a → (V.queries (a, ρ)).length ≤ q (enc a).length
  /-- Completeness: every member of `A` has a proof accepted for every random string. -/
  complete :
    ∀ a ∈ A, ∃ π : List Bool, ∀ ρ : List Bool, ρ.length = V.coins a → V.accepts a π ρ = true
  /-- Soundness: on a non-member, every proof is accepted for at most half of the random
  strings. -/
  sound : ∀ a ∉ A, ∀ π : List Bool, 2 * V.acceptCount a π ≤ 2 ^ V.coins a

/-- Explicit synonym emphasizing that `IsPCPVerifier` specifies a non-adaptive PCP verifier. -/
abbrev IsNonAdaptivePCPVerifier (enc : α ↪ List Bool) (r q : ℕ → ℕ) (V : PCPVerifier α)
    (A : Set α) : Prop :=
  IsPCPVerifier enc r q V A

variable {enc : α ↪ List Bool}

/-- Weakening the randomness bound preserves `IsPCPVerifier`. -/
theorem IsPCPVerifier.mono_randomness {r r' q : ℕ → ℕ} {V : PCPVerifier α} {A : Set α}
    (hr : ∀ n, r n ≤ r' n) (h : IsPCPVerifier enc r q V A) : IsPCPVerifier enc r' q V A :=
  { h with coins_le a := (h.coins_le a).trans (hr _) }

/-- Weakening the query bound preserves `IsPCPVerifier`. -/
theorem IsPCPVerifier.mono_queries {r q q' : ℕ → ℕ} {V : PCPVerifier α} {A : Set α}
    (hq : ∀ n, q n ≤ q' n) (h : IsPCPVerifier enc r q V A) : IsPCPVerifier enc r q' V A :=
  { h with length_queries_le a ρ hρ := (h.length_queries_le a ρ hρ).trans (hq _) }

/-- Exact zero-coin semantics: any verifier with randomness bound `fun _ => c * 0` uses zero random
bits on every instance. -/
theorem IsPCPVerifier.coins_eq_zero {c : ℕ} {q : ℕ → ℕ} {V : PCPVerifier α} {A : Set α}
    (h : IsPCPVerifier enc (fun _ => c * 0) q V A) (a : α) : V.coins a = 0 := by
  simpa using h.coins_le a

/-- Exact zero-query semantics: any verifier with query bound `fun _ => d * 0` makes no queries on
any valid random string. -/
theorem IsPCPVerifier.queries_eq_nil {d : ℕ} {r : ℕ → ℕ} {V : PCPVerifier α} {A : Set α}
    (h : IsPCPVerifier enc r (fun _ => d * 0) V A) (a : α) {ρ : List Bool}
    (hρ : ρ.length = V.coins a) : V.queries (a, ρ) = [] := by
  simpa using h.length_queries_le a ρ hρ

/-- Because `Nat.log 2 n = 0` for `n ≤ 1`, any individual verifier satisfying the multiplicative
bound `fun n => c * Nat.log 2 n` is forced to use zero coins on instances of encoded length at most
`1`. Concrete verifier constructions therefore usually state bounds with `fun n => Nat.log 2 n + 1`,
although the classes `PCP (Nat.log 2) q enc` and `PCP (fun n => Nat.log 2 n + 1) q enc` coincide
(`PCP_log_eq_PCP_log_add_one`). -/
theorem IsPCPVerifier.coins_eq_zero_of_log {c : ℕ} {q : ℕ → ℕ} {V : PCPVerifier α} {A : Set α}
    (h : IsPCPVerifier enc (fun n => c * Nat.log 2 n) q V A) {a : α}
    (hlen : (enc a).length ≤ 1) : V.coins a = 0 := by
  have hlog : Nat.log 2 (enc a).length = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
  simpa [hlog] using h.coins_le a

end VerifierSpec

section ComplexityClass

variable {α : Type}

/-- The non-adaptive class `PCP(r, q)` with respect to the encoding `enc` of instances: the
problems with a polynomial-time non-adaptive verifier using `O(r n)` random bits and `O(q n)`
queries on instances whose encoding has length `n` [Arora and Safra][AroraSafra1998],
[Arora and Barak, Chapter 11][AroraBarak09].

Multiplicative constants `c * r n` and `d * q n` preserve exact zero-coin (`PCP(0, q)`) and
zero-query (`PCP(r, 0)`) semantics while still allowing finitely many short inputs to be decided
directly (`PCP_mono_of_eventually_le`, `PCP_log_eq_PCP_log_add_one`). -/
def PCP (r q : ℕ → ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (V : PCPVerifier α) (c d : ℕ), V.PolyTime enc ∧
    IsPCPVerifier enc (fun n => c * r n) (fun n => d * q n) V A}

/-- Explicit synonym emphasizing that `PCP` is the non-adaptive PCP class. -/
abbrev NonAdaptivePCP (r q : ℕ → ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  PCP r q enc

variable {enc : α ↪ List Bool}

/-- Characterization of membership in `PCP r q enc`. -/
theorem mem_PCP {r q : ℕ → ℕ} {A : Set α} : A ∈ PCP r q enc ↔
    ∃ (V : PCPVerifier α) (c d : ℕ), V.PolyTime enc ∧
      IsPCPVerifier enc (fun n => c * r n) (fun n => d * q n) V A :=
  Iff.rfl

/-- More randomness gives a larger class. -/
theorem PCP_mono_randomness {r r' q : ℕ → ℕ} (hr : ∀ n, r n ≤ r' n) :
    PCP r q enc ⊆ PCP r' q enc :=
  fun _ ⟨V, c, d, hV, h⟩ => ⟨V, c, d, hV, h.mono_randomness fun n => Nat.mul_le_mul_left c (hr n)⟩

/-- More queries give a larger class. -/
theorem PCP_mono_queries {r q q' : ℕ → ℕ} (hq : ∀ n, q n ≤ q' n) : PCP r q enc ⊆ PCP r q' enc :=
  fun _ ⟨V, c, d, hV, h⟩ => ⟨V, c, d, hV, h.mono_queries fun n => Nat.mul_le_mul_left d (hq n)⟩

/-- Scaling the randomness bound by a positive constant does not change `PCP`. -/
theorem PCP_mul_left_randomness {c : ℕ} (hc : 0 < c) (r q : ℕ → ℕ) :
    PCP (fun n => c * r n) q enc = PCP r q enc := by
  refine Set.Subset.antisymm ?_
    (PCP_mono_randomness fun n => Nat.le_mul_of_pos_left (r n) hc)
  rintro A ⟨V, c', d, hV, h⟩
  refine ⟨V, c' * c, d, hV, ?_⟩
  simpa only [Nat.mul_assoc] using h

/-- Scaling the query bound by a positive constant does not change `PCP`. -/
theorem PCP_mul_left_queries {d : ℕ} (hd : 0 < d) (r q : ℕ → ℕ) :
    PCP r (fun n => d * q n) enc = PCP r q enc := by
  refine Set.Subset.antisymm ?_
    (PCP_mono_queries fun n => Nat.le_mul_of_pos_left (q n) hd)
  rintro A ⟨V, c, d', hV, h⟩
  refine ⟨V, c, d' * d, hV, ?_⟩
  simpa only [Nat.mul_assoc] using h

private theorem polyTime_decide_mem_constList (L : List (List Bool)) :
    ComputableInPolyTime (fun w : List Bool => decide (w ∈ L)) encBits encBool := by
  induction L with
  | nil =>
    exact (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) false).of_enc_eq
      fun _ => by simp
  | cons u L ih =>
    have hhead : ComputableInPolyTime (fun w : List Bool => w == u) encBits encBool := by
      polytime
    exact (hhead.bool_or' ih).of_enc_eq fun w => by
      congr 1
      by_cases hw : w = u <;> simp [hw]

/-- Randomness and query bounds only matter for sufficiently long encoded inputs: finitely many
short instances (`(enc a).length < N`) can be decided directly with zero coins and zero queries. -/
theorem PCP_mono_of_eventually_le {r r' q q' : ℕ → ℕ} (N : ℕ)
    (hr : ∀ n, N ≤ n → r n ≤ r' n) (hq : ∀ n, N ≤ n → q n ≤ q' n) :
    PCP r q enc ⊆ PCP r' q' enc := by
  classical
  rintro A ⟨V, c, d, hV, hpcp⟩
  let shortWords : List (List Bool) :=
    ((List.range N).flatMap BitString.enumList).filter fun w => decide (∃ a ∈ A, enc a = w)
  have hshort_iff (a : α) (hlen : (enc a).length < N) :
      decide (enc a ∈ shortWords) = true ↔ a ∈ A := by
    simp only [shortWords, decide_eq_true_eq, List.mem_filter, List.mem_flatMap, List.mem_range,
      BitString.mem_enumList]
    constructor
    · rintro ⟨-, a', ha', heq⟩
      exact (enc.injective heq) ▸ ha'
    · intro ha
      exact ⟨⟨(enc a).length, hlen, rfl⟩, a, ha, rfl⟩
  let V' : PCPVerifier α :=
    { coins a := if (enc a).length < N then 0 else V.coins a
      queries p := if (enc p.1).length < N then [] else V.queries p
      verdict x :=
        if (enc x.input).length < N then decide (enc x.input ∈ shortWords) else V.verdict x }
  have henc : ComputableInPolyTime (fun a : α => enc a) enc encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hlt : ComputableInPolyTime (fun a : α => decide ((enc a).length < N)) enc encBool := by
    polytime
  have hV' : V'.PolyTime enc := by
    refine ⟨?_, ?_, ?_⟩
    · exact (hlt.ite (.const 0) hV.coins).of_enc_eq fun a => by
        by_cases h : (enc a).length < N <;> simp [V', h]
    · have hltP : ComputableInPolyTime (fun p : α × List Bool => decide ((enc p.1).length < N))
          (encProd enc encBits) encBool := hlt.comp (.fst _ _)
      exact (hltP.ite (.const []) hV.queries).of_enc_eq fun p => by
        by_cases h : (enc p.1).length < N <;> simp [V', h]
    · have hltV :
          ComputableInPolyTime (fun x : PCPVerdictInput α => decide ((enc x.input).length < N))
            (encPCPVerdictInput enc) encBool :=
        hlt.comp (encPCPVerdictInput_input_polyTime enc .id')
      have hshortV : ComputableInPolyTime
          (fun x : PCPVerdictInput α => decide (enc x.input ∈ shortWords))
          (encPCPVerdictInput enc) encBool :=
        (polyTime_decide_mem_constList shortWords).comp
          (henc.comp (encPCPVerdictInput_input_polyTime enc .id'))
      exact (hltV.ite hshortV hV.verdict).of_enc_eq fun x => by
        by_cases h : (enc x.input).length < N <;> simp [V', h]
  refine ⟨V', c, d, hV', ?_, ?_, ?_, ?_⟩
  · intro a
    by_cases h : (enc a).length < N
    · simp [V', h]
    · simp only [V', h, ↓reduceIte]
      exact (hpcp.coins_le a).trans (Nat.mul_le_mul_left c (hr _ (Nat.le_of_not_lt h)))
  · intro a ρ hρ
    by_cases h : (enc a).length < N
    · simp [V', h]
    · simp only [V', h, ↓reduceIte] at hρ ⊢
      exact (hpcp.length_queries_le a ρ hρ).trans
        (Nat.mul_le_mul_left d (hq _ (Nat.le_of_not_lt h)))
  · intro a ha
    by_cases h : (enc a).length < N
    · refine ⟨[], fun ρ _ => ?_⟩
      simp only [PCPVerifier.accepts, V', h, ↓reduceIte]
      exact (hshort_iff a h).mpr ha
    · obtain ⟨π, hπ⟩ := hpcp.complete a ha
      refine ⟨π, fun ρ hρ => ?_⟩
      simp only [PCPVerifier.accepts, V', h, ↓reduceIte] at hρ ⊢
      exact hπ ρ hρ
  · intro a ha π
    by_cases h : (enc a).length < N
    · have hc0 : V'.coins a = 0 := by simp [V', h]
      have hrej : V'.accepts a π [] = false := by
        simp only [PCPVerifier.accepts, V', h, ↓reduceIte]
        exact Bool.eq_false_iff.mpr fun ht => ha ((hshort_iff a h).mp ht)
      rw [V'.acceptCount_of_coins_eq_zero hc0, hc0, hrej]
      simp
    · have hcoins : V'.coins a = V.coins a := by simp [V', h]
      have hacc (ρ : List Bool) : V'.accepts a π ρ = V.accepts a π ρ := by
        simp [PCPVerifier.accepts, V', h]
      have hcnt : V'.acceptCount a π = V.acceptCount a π :=
        PCPVerifier.acceptCount_congr hcoins fun ρ _ => hacc ρ
      rw [hcnt, hcoins]
      exact hpcp.sound a ha π

/-- Although `Nat.log 2 n = 0` at `n = 0, 1` forces individual verifiers with bound
`c * Nat.log 2 n` to use zero coins on instances of length `≤ 1`
(`IsPCPVerifier.coins_eq_zero_of_log`), at the class level
`PCP (Nat.log 2) q enc = PCP (fun n => Nat.log 2 n + 1) q enc` because finitely many short inputs
can be decided directly with zero coins and zero queries. -/
theorem PCP_log_eq_PCP_log_add_one (q : ℕ → ℕ) :
    PCP (Nat.log 2) q enc = PCP (fun n => Nat.log 2 n + 1) q enc := by
  refine Set.Subset.antisymm (PCP_mono_randomness fun _ => Nat.le_succ _) ?_
  rw [← PCP_mul_left_randomness (c := 2) (by decide) (Nat.log 2) q]
  refine PCP_mono_of_eventually_le 2 (fun n hn => ?_) (fun _ _ => le_rfl)
  have h1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  omega

/-- Class-level equivalence of `Nat.log 2` and `fun n => Nat.log 2 n + 1` in the query bound. -/
theorem PCP_queries_log_eq_log_add_one (r : ℕ → ℕ) :
    PCP r (Nat.log 2) enc = PCP r (fun n => Nat.log 2 n + 1) enc := by
  refine Set.Subset.antisymm (PCP_mono_queries fun _ => Nat.le_succ _) ?_
  rw [← PCP_mul_left_queries (d := 2) (by decide) r (Nat.log 2)]
  refine PCP_mono_of_eventually_le 2 (fun _ _ => le_rfl) (fun n hn => ?_)
  have h1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  omega

end ComplexityClass

end Cslib.Complexity
