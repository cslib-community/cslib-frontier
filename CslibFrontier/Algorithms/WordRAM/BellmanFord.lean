/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.BellmanFord.Basic
public import CslibFrontier.Algorithms.WordRAM.CSR
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Signed.Comparison
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.Fold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Bellman–Ford algorithm on the word RAM

Single-source shortest paths with possibly negative integer edge weights, and detection of
reachable negative cycles, implemented on the standard-basis word RAM
(`Cslib.WordRAM.Basis.standard`) in `O(|V|(|V| + |E|))` instructions
[Bellman][Bellman1958] [Cormen et al., Section 24.1][CLRS2009].

## Representation

An instance (`Cslib.Algorithms.WordRAM.BellmanFord.Instance`) is a directed multigraph on `Fin n`
with adjacency lists `adj : Fin n → List (Fin n × ℤ)` and source `source : Fin n`. Its input word
list (`Instance.encode`) mirrors `Cslib.Algorithms.Dijkstra.ListInstance.encode`: `n`, `source`,
the `n + 1` cumulative edge offsets `offset 0, …, offset n`, and the `m` edges in vertex order as
pairs `(target, Signed.encode weight)` using the width-independent sign-and-magnitude code
`Cslib.WordRAM.Signed.encode`.

Because `Signed.encode z` is never `1` (`encode_ne_one`), tentative distances in `WithTop ℤ` are
stored in one word each (`encodeDist`): `1` for `⊤` and `Signed.encode z` for a finite weight
`z : ℤ`. Signed addition and comparison are executed by `Cslib.WordRAM.Signed.add` and
`Cslib.WordRAM.Signed.less` using ordinary unsigned word instructions.

The program (`Cslib.Algorithms.WordRAM.BellmanFord.program`) writes the tentative distance array at
addresses `[outBase + 1, outBase + 1 + n)` just past the input, runs `n - 1` edge-relaxation
rounds followed by the negative-cycle check pass, writes the output header (`n` if no reachable
negative cycle exists, `0` otherwise) at `outBase`, and halts returning `outBase`. Under the list
output convention `Cslib.WordRAM.ExecutesList`, the output list (`answerWords G`) is `[]` when a
negative cycle is reachable from `source` and `[encodeDist (d 0), …, encodeDist (d (n - 1))]` for
the shortest-path distances `d` otherwise.

## Word-size condition

Across `n - 1` sequential rounds of `m` edge relaxations with edge magnitudes at most
`M = G.maxAbsWeight`, every finite intermediate distance has magnitude at most `(n - 1) m M`, and
every candidate sum `a + c` has magnitude at most `(n m + 1) M`. The envelope
`G.wordBound = 8 * (n + 1) * (m + 2) * (M + 2)` covers input length and words, memory addresses,
and the two extra sign/overflow bits required by `Cslib.WordRAM.Signed.exec_add`.

## Main definitions

* `Cslib.Algorithms.WordRAM.BellmanFord.Instance`: weighted digraph on `Fin n` with integer edge
  weights and source vertex.
* `Cslib.Algorithms.WordRAM.BellmanFord.Instance.encode`,
  `Cslib.Algorithms.WordRAM.BellmanFord.Instance.wordBound`: input word list and word-size envelope.
* `Cslib.Algorithms.WordRAM.BellmanFord.encodeDist`,
  `Cslib.Algorithms.WordRAM.BellmanFord.decodeDist`: single-word encoding of `WithTop ℤ`.
* `Cslib.Algorithms.WordRAM.BellmanFord.answerWords`,
  `Cslib.Algorithms.WordRAM.BellmanFord.decodeAnswer`: output word list and decoder back to
  `Option (Fin G.n → WithTop ℤ)`.
* `Cslib.Algorithms.WordRAM.BellmanFord.Reg.outBase`: output-list header register.
* `Cslib.Algorithms.WordRAM.BellmanFord.solver`,
  `Cslib.Algorithms.WordRAM.BellmanFord.program`: structured and flat word-RAM programs.

## Main results

* `Cslib.Algorithms.WordRAM.BellmanFord.decodeDist_encodeDist`,
  `Cslib.Algorithms.WordRAM.BellmanFord.decodeAnswer_answerWords`: lossless decoding of distances
  and outputs.
* `Cslib.Algorithms.WordRAM.BellmanFord.answerWords_eq_nil_iff`,
  `Cslib.Algorithms.WordRAM.BellmanFord.isShortestDist_of_answerWords_ne_nil`: negative-cycle
  characterization and shortest-path correctness of `answerWords`.
* `Cslib.Algorithms.WordRAM.BellmanFord.solver_spec`,
  `Cslib.Algorithms.WordRAM.BellmanFord.program_spec`,
  `Cslib.Algorithms.WordRAM.BellmanFord.computesListInTime_program`: execution within
  `64 * n * (n + m)` instructions at every word width `w` with `Fits w G.wordBound`.
* `Cslib.Algorithms.WordRAM.BellmanFord.not_readsWidth_program`,
  `Cslib.Algorithms.WordRAM.BellmanFord.isRandFree_program`: width-independence and determinism
  certificates for `program`.

## References

* [R. Bellman, *On a routing problem*][Bellman1958]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009]
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.BellmanFord

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.Lean.BellmanFord

/-! ### Single-word encoding of `WithTop ℤ` -/

/-- No integer has sign-and-magnitude code `1`: nonnegative integers have even codes and negative
integers have codes at least `3`. -/
theorem encode_ne_one (z : ℤ) : Signed.encode z ≠ 1 := by
  unfold Signed.encode
  split_ifs with h
  · have : 1 ≤ z.natAbs := Int.natAbs_pos.2 (by omega)
    omega
  · omega

/-- Single-word encoding of `WithTop ℤ`: `1` for `⊤` and `Signed.encode z` for `(z : ℤ)`. -/
def encodeDist : WithTop ℤ → ℕ
  | ⊤ => 1
  | (z : ℤ) => Signed.encode z

/-- Decode a word produced by `encodeDist` back to `WithTop ℤ`. -/
def decodeDist (x : ℕ) : WithTop ℤ :=
  if x = 1 then ⊤ else (Signed.decode x : WithTop ℤ)

@[simp]
theorem encodeDist_top : encodeDist ⊤ = 1 := rfl

@[simp]
theorem encodeDist_coe (z : ℤ) : encodeDist (z : WithTop ℤ) = Signed.encode z := rfl

@[simp]
theorem encodeDist_eq_one_iff (d : WithTop ℤ) : encodeDist d = 1 ↔ d = ⊤ := by
  cases d with
  | top => simp
  | coe z => simp [encode_ne_one z]

@[simp]
theorem decodeDist_encodeDist (d : WithTop ℤ) : decodeDist (encodeDist d) = d := by
  cases d with
  | top => simp [decodeDist]
  | coe z => simp [decodeDist, encode_ne_one z]

theorem encodeDist_injective : Function.Injective encodeDist :=
  Function.LeftInverse.injective decodeDist_encodeDist

/-! ### Problem instances and word encoding -/

/-- A single-source shortest-path instance on `Fin n` with signed integer edge weights. Parallel
edges and self-loops are permitted. -/
structure Instance where
  /-- Number of vertices. -/
  n : ℕ
  /-- Adjacency lists of `(target, weight)` pairs. -/
  adj : Fin n → List (Fin n × ℤ)
  /-- Source vertex. -/
  source : Fin n

namespace Instance

variable (G : Instance)

theorem n_pos : 0 < G.n := Fin.pos G.source

/-- Total number of directed edge entries across all adjacency lists. -/
def m : ℕ := CSR.m G.n G.adj

/-- Maximum absolute edge weight across all edges (`0` when `m = 0`). -/
def maxAbsWeight : ℕ :=
  Finset.univ.sup fun u => ((G.adj u).map (Int.natAbs ∘ Prod.snd)).foldr max 0

theorem natAbs_le_maxAbsWeight {u : Fin G.n} {e : Fin G.n × ℤ} (he : e ∈ G.adj u) :
    e.2.natAbs ≤ G.maxAbsWeight := by
  have hmem : e.2.natAbs ∈ (G.adj u).map (Int.natAbs ∘ Prod.snd) :=
    List.mem_map.2 ⟨e, he, rfl⟩
  have h1 : e.2.natAbs ≤ ((G.adj u).map (Int.natAbs ∘ Prod.snd)).foldr max 0 :=
    List.le_max_of_le hmem le_rfl
  exact h1.trans (Finset.le_sup
    (f := fun u => ((G.adj u).map (Int.natAbs ∘ Prod.snd)).foldr max 0) (Finset.mem_univ u))

/-- Cumulative number of edges leaving vertices `< u`. -/
def offset (u : ℕ) : ℕ :=
  CSR.offset G.n G.adj u

/-- Word-list encoding of `G`: `n`, `source`, the `n + 1` offsets `offset 0, …, offset n`, and
then all edges in vertex order as two words `(target, Signed.encode weight)`. -/
def encode : List ℕ :=
  CSR.encode G.n G.source G.adj Signed.encode

/-- First memory address past the input in `State.init G.encode`, used as the output-list header. -/
def outAddrBase : ℕ := G.n + 2 * G.m + 4

/-- Base address of the `n`-word tentative distance table (`outAddrBase + 1`). -/
private abbrev distAddrBase : ℕ := G.outAddrBase + 1

/-- Word-size envelope covering input length and words, memory addresses, and intermediate signed
path weights of magnitude at most `(n * m + 1) * maxAbsWeight`. -/
def wordBound : ℕ := 8 * (G.n + 1) * (G.m + 2) * (G.maxAbsWeight + 2)

private theorem offset_add_lt_m (u : Fin G.n) {i : ℕ} (hi : i < (G.adj u).length) :
    G.offset u + i < G.m :=
  CSR.offset_add_lt_m G.n G.adj u hi

/-- The encoded input has `n + 2 * m + 3` words. -/
theorem encode_length : G.encode.length = G.n + 2 * G.m + 3 :=
  CSR.encode_length G.n G.source G.adj Signed.encode

theorem offset_succ {u : ℕ} (hu : u < G.n) :
    G.offset (u + 1) = G.offset u + (G.adj ⟨u, hu⟩).length :=
  CSR.offset_succ G.n G.adj hu

theorem offset_n : G.offset G.n = G.m :=
  CSR.offset_n G.n G.adj

theorem offset_mono {u v : ℕ} (h : u ≤ v) : G.offset u ≤ G.offset v :=
  CSR.offset_mono G.n G.adj h

theorem init_len {r : ℕ} : (Data.init G.encode : Data r).mem 0 = G.n + 2 * G.m + 3 :=
  CSR.init_len G.n G.source G.adj Signed.encode

theorem init_n {r : ℕ} : (Data.init G.encode : Data r).mem 1 = G.n :=
  CSR.init_n G.n G.source G.adj Signed.encode

theorem init_source {r : ℕ} : (Data.init G.encode : Data r).mem 2 = G.source :=
  CSR.init_source G.n G.source G.adj Signed.encode

theorem init_offset {r : ℕ} {u : ℕ} (hu : u ≤ G.n) :
    (Data.init G.encode : Data r).mem (3 + u) = G.offset u := by
  rw [Nat.add_comm 3 u]
  exact CSR.init_offset G.n G.source G.adj Signed.encode hu

private theorem le_wordBound_linear {x : ℕ} (hx : x ≤ 2 * G.n + 2 * G.m + 32) :
    x ≤ G.wordBound := by
  have h1 : 2 * G.n + 2 * G.m + 32 ≤ 16 * (G.n + 1) * (G.m + 2) := by nlinarith
  have h2 : 16 * (G.n + 1) * (G.m + 2) = 8 * (G.n + 1) * (G.m + 2) * 2 := by ring
  have h3 : 8 * (G.n + 1) * (G.m + 2) * 2 ≤ G.wordBound := by
    unfold wordBound
    exact Nat.mul_le_mul_left _ (by omega)
  omega

private theorem fits_of_linear {w x : ℕ} (hfit : Fits w G.wordBound)
    (hx : x ≤ 2 * G.n + 2 * G.m + 32) : Fits w x :=
  hfit.of_le (G.le_wordBound_linear hx)

theorem init_target {r : ℕ} (u : Fin G.n) {i : ℕ} (hi : i < (G.adj u).length) :
    (Data.init G.encode : Data r).mem ((G.n + 4) + 2 * (G.offset u + i)) =
      ((G.adj u)[i].1 : ℕ) := by
  rw [show (G.n + 4) + 2 * (G.offset u + i) = 2 * (G.offset u + i) + G.n + 4 by ring]
  exact CSR.init_target G.n G.source G.adj Signed.encode u hi

theorem init_weight {r : ℕ} (u : Fin G.n) {i : ℕ} (hi : i < (G.adj u).length) :
    (Data.init G.encode : Data r).mem ((G.n + 4) + 2 * (G.offset u + i) + 1) =
      Signed.encode (G.adj u)[i].2 := by
  rw [show (G.n + 4) + 2 * (G.offset u + i) + 1 = 2 * (G.offset u + i) + G.n + 5 by ring]
  exact CSR.init_weight G.n G.source G.adj Signed.encode u hi

/-- Whenever `G.wordBound` fits in `w` bits, the encoded input words fit in `w` bits. -/
theorem inputFits_encode {w : ℕ} (hfit : Fits w G.wordBound) : InputFits w G.encode := by
  refine CSR.inputFits_encode G.n G.source G.adj Signed.encode
    (G.le_wordBound_linear (by change G.n + 2 * G.m + 3 ≤ _; omega)) (fun u e he => ?_) hfit
  have henc := Signed.encode_le_two_mul_add_one (G.natAbs_le_maxAbsWeight he)
  have h2 : 8 * (G.maxAbsWeight + 2) ≤ G.wordBound := by
    unfold wordBound
    have : 8 ≤ 8 * (G.n + 1) * (G.m + 2) := by nlinarith
    exact Nat.mul_le_mul_right _ this
  omega

end Instance

/-! ### Output specification -/

/-- Output word list of Bellman–Ford on `G`: `[]` when a negative cycle is reachable from
`G.source`, and `[encodeDist (d 0), …, encodeDist (d (n - 1))]` otherwise. -/
def answerWords (G : Instance) : List ℕ :=
  match bellmanFord G.adj (List.finRange G.n) G.source with
  | none => []
  | some d => (List.finRange G.n).map fun v => encodeDist (d v)

/-- Decode the output word list of `program` back to `Option (Fin G.n → WithTop ℤ)`. -/
def decodeAnswer (G : Instance) (ws : List ℕ) : Option (Fin G.n → WithTop ℤ) :=
  if ws.isEmpty then none
  else some fun v => decodeDist (ws.getD v.val 1)

theorem length_answerWords_le (G : Instance) : (answerWords G).length ≤ G.n := by
  unfold answerWords
  split <;> simp

/-- Decoding `answerWords G` recovers `bellmanFord G.adj (List.finRange G.n) G.source` exactly. -/
@[simp]
theorem decodeAnswer_answerWords (G : Instance) :
    decodeAnswer G (answerWords G) = bellmanFord G.adj (List.finRange G.n) G.source := by
  unfold decodeAnswer answerWords
  cases hbf : bellmanFord G.adj (List.finRange G.n) G.source with
  | none => rfl
  | some d =>
    have hne : ((List.finRange G.n).map fun v => encodeDist (d v)) ≠ [] :=
      List.ne_nil_of_length_pos (by simp [G.n_pos])
    simp only [Bool.eq_false_iff.mpr (mt List.isEmpty_iff.mp hne), Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq]
    funext v
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp : v.val < (List.finRange G.n).length),
      List.getElem_finRange]
    simp

/-- `answerWords G` is empty if and only if a negative cycle is reachable from `G.source`. -/
theorem answerWords_eq_nil_iff (G : Instance) :
    answerWords G = [] ↔ NegCycleReachable G.adj G.source := by
  rw [← bellmanFord_eq_none_iff (vs := List.finRange G.n) List.mem_finRange]
  unfold answerWords
  cases bellmanFord G.adj (List.finRange G.n) G.source with
  | none => simp
  | some d => exact iff_of_false (List.ne_nil_of_length_pos (by simp [G.n_pos])) (by simp)

/-- When `answerWords G ≠ []`, entry `v` decodes to the shortest-path weight from `G.source` to
`v`. -/
theorem isShortestDist_of_answerWords_ne_nil {G : Instance} (h : answerWords G ≠ [])
    (v : Fin G.n) :
    IsShortestDist G.adj G.source v (decodeDist ((answerWords G).getD v.val 1)) := by
  unfold answerWords at h ⊢
  cases hbf : bellmanFord G.adj (List.finRange G.n) G.source with
  | none => exact absurd (by simp [hbf]) h
  | some d =>
    have hv : v.val < (List.finRange G.n).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hv,
      List.getElem_finRange]
    simpa using isShortestDist_of_bellmanFord_eq_some List.mem_finRange hbf v

end Cslib.Algorithms.WordRAM.BellmanFord

end

public section

namespace Cslib.Algorithms.WordRAM.BellmanFord

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.Lean.BellmanFord

/-! ### Magnitude envelope of intermediate Bellman–Ford estimates -/

/-- Every finite estimate in `d` has absolute value at most `B`. -/
private def MagBounded {V : Type*} (B : ℕ) (d : V → WithTop ℤ) : Prop :=
  ∀ v (z : ℤ), d v = z → z.natAbs ≤ B

private theorem MagBounded.mono {V : Type*} {B₁ B₂ : ℕ} {d : V → WithTop ℤ}
    (hd : MagBounded B₁ d) (hle : B₁ ≤ B₂) : MagBounded B₂ d :=
  fun v z hv => (hd v z hv).trans hle

private theorem magBounded_init {V : Type*} [DecidableEq V] (s : V) :
    MagBounded 0 (init (W := ℤ) s) := by
  intro v z hv
  by_cases hvs : v = s
  · subst hvs
    simp only [init, Function.update_self, WithTop.zero_eq_coe] at hv
    subst hv
    simp
  · simp [init, hvs] at hv

private theorem magBounded_relax {V : Type*} [DecidableEq V] {B M : ℕ} {d : V → WithTop ℤ}
    (hd : MagBounded B d) (u v : V) {c : ℤ} (hc : c.natAbs ≤ M) :
    MagBounded (B + M) (relax d u v c) := by
  intro x z hx
  unfold relax at hx
  split_ifs at hx with hlt
  · by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self] at hx
      cases hdu : d u with
      | top =>
        rw [hdu, WithTop.top_add] at hx
        exact absurd hx WithTop.top_ne_coe
      | coe a =>
        rw [hdu, ← WithTop.coe_add, WithTop.coe_eq_coe] at hx
        subst hx
        have ha := hd u a hdu
        have htri := Int.natAbs_add_le a c
        omega
    · rw [Function.update_of_ne hxv] at hx
      have hz := hd x z hx
      omega
  · have hz := hd x z hx
    omega

private theorem magBounded_scan {V : Type*} [DecidableEq V] {M : ℕ} (u : V) :
    ∀ (es : List (V × ℤ)) {B : ℕ} {d : V → WithTop ℤ},
      (∀ e ∈ es, e.2.natAbs ≤ M) → MagBounded B d →
      MagBounded (B + es.length * M) (es.foldl (fun d e => relax d u e.1 e.2) d)
  | [], B, d, _, hd => by simpa using hd
  | e :: es, B, d, hes, hd => by
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm]
    exact magBounded_scan u es (fun e' he' => hes e' (List.mem_cons_of_mem e he'))
      (magBounded_relax hd u e.1 (hes e List.mem_cons_self))

private theorem magBounded_round_list (G : Instance) :
    ∀ (us : List (Fin G.n)) {B : ℕ} {d : Fin G.n → WithTop ℤ},
      MagBounded B d →
      MagBounded (B + (us.map fun u => (G.adj u).length).sum * G.maxAbsWeight)
        (us.foldl (fun d u => (G.adj u).foldl (fun d e => relax d u e.1 e.2) d) d)
  | [], B, d, hd => by simpa using hd
  | u :: us, B, d, hd => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, Nat.add_mul, ← Nat.add_assoc]
    exact magBounded_round_list G us
      (magBounded_scan u (G.adj u) (fun _ he => G.natAbs_le_maxAbsWeight he) hd)

private theorem sum_adj_length (G : Instance) :
    ((List.finRange G.n).map fun u => (G.adj u).length).sum = G.m := by
  rw [← Fin.sum_univ_def]
  rfl

private theorem magBounded_round (G : Instance) {B : ℕ} {d : Fin G.n → WithTop ℤ}
    (hd : MagBounded B d) :
    MagBounded (B + G.m * G.maxAbsWeight)
      (Lean.BellmanFord.round G.adj (List.finRange G.n) d) := by
  simpa only [Lean.BellmanFord.round, sum_adj_length G] using
    magBounded_round_list G (List.finRange G.n) hd

private theorem magBounded_iterate_round (G : Instance) :
    ∀ (k : ℕ) {B : ℕ} {d : Fin G.n → WithTop ℤ},
      MagBounded B d →
      MagBounded (B + k * (G.m * G.maxAbsWeight))
        ((Lean.BellmanFord.round G.adj (List.finRange G.n))^[k] d)
  | 0, B, d, hd => by simpa using hd
  | k + 1, B, d, hd => by
    rw [Function.iterate_succ_apply, Nat.succ_mul, Nat.add_comm (k * _), ← Nat.add_assoc]
    exact magBounded_iterate_round G k (magBounded_round G hd)

private theorem signed_fits_of_wordBound {G : Instance} {w : ℕ} (hfit : Fits w G.wordBound) :
    GenericRAM.Signed.Fits (w - 2) (((G.n * G.m + 1) * G.maxAbsWeight : ℕ) : ℤ) := by
  have hw32 : 32 < 2 ^ w := hfit.of_le (G.le_wordBound_linear (by omega))
  have hw5 : 5 < w := by
    by_contra hle
    have hpow : 2 ^ w ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h0 : (0 : ℤ) ≤ 2 ^ (w - 2 - 1) := by positivity
  refine ⟨by omega, by omega, ?_⟩
  set B : ℕ := (G.n * G.m + 1) * G.maxAbsWeight
  have hnm : G.n * G.m + 1 ≤ (G.n + 1) * (G.m + 2) := by nlinarith
  have hB1 : B + 1 ≤ (G.n + 1) * (G.m + 2) * (G.maxAbsWeight + 2) := by
    have := Nat.mul_le_mul_right G.maxAbsWeight hnm
    dsimp only [B]
    nlinarith
  have hlt8 : 8 * (B + 1) < 2 ^ w := hfit.of_le (by
    unfold Instance.wordBound
    have := Nat.mul_le_mul_left 8 hB1
    linarith)
  have hpow : 2 ^ w = 8 * 2 ^ (w - 2 - 1) := by
    have hw_eq : w = (w - 2 - 1) + 3 := by omega
    conv_lhs => rw [hw_eq, pow_add]
    ring
  exact_mod_cast (by omega : B < 2 ^ (w - 2 - 1))

/-! ### Registers and structured Word-RAM program -/

namespace Reg

/-- Constant `0` (`= encodeDist (0 : WithTop ℤ)`). -/
private abbrev cZero : Fin (21 + 9) := ⟨9, by decide⟩
/-- Constant `1` (`= encodeDist ⊤`). -/
private abbrev cOne : Fin (21 + 9) := ⟨10, by decide⟩
/-- Constant `2`. -/
private abbrev cTwo : Fin (21 + 9) := ⟨11, by decide⟩
/-- Constant `3` (base of the offset array). -/
private abbrev cThree : Fin (21 + 9) := ⟨12, by decide⟩
/-- Vertex count `n`. -/
private abbrev nv : Fin (21 + 9) := ⟨13, by decide⟩
/-- Source vertex `source`. -/
private abbrev src : Fin (21 + 9) := ⟨14, by decide⟩
/-- Base address `n + 4` of the edge array. -/
private abbrev ebase : Fin (21 + 9) := ⟨15, by decide⟩
/-- Output-list header address `outAddrBase`. -/
abbrev outBase : Fin (21 + 9) := ⟨16, by decide⟩
/-- Distance-table base address `distAddrBase = outAddrBase + 1`. -/
private abbrev dbase : Fin (21 + 9) := ⟨17, by decide⟩
/-- Round index `0 .. n - 1`. -/
private abbrev rnd : Fin (21 + 9) := ⟨18, by decide⟩
/-- Round limit `n - 1`. -/
private abbrev rndLim : Fin (21 + 9) := ⟨19, by decide⟩
/-- Current vertex `u`. -/
private abbrev u : Fin (21 + 9) := ⟨20, by decide⟩
/-- Current edge cursor `j`. -/
private abbrev j : Fin (21 + 9) := ⟨21, by decide⟩
/-- End of `u`'s edges `offset (u + 1)`. -/
private abbrev jEnd : Fin (21 + 9) := ⟨22, by decide⟩
/-- Encoded tentative distance `encodeDist (d u)`. -/
private abbrev du : Fin (21 + 9) := ⟨23, by decide⟩
/-- Current edge target `v`. -/
private abbrev vReg : Fin (21 + 9) := ⟨24, by decide⟩
/-- Encoded edge weight `Signed.encode c`. -/
private abbrev wc : Fin (21 + 9) := ⟨25, by decide⟩
/-- Encoded tentative distance `encodeDist (d v)`. -/
private abbrev dv : Fin (21 + 9) := ⟨26, by decide⟩
/-- Encoded candidate weight `Signed.encode (a + c)`. -/
private abbrev sumReg : Fin (21 + 9) := ⟨27, by decide⟩
/-- Scratch memory address. -/
private abbrev addr : Fin (21 + 9) := ⟨28, by decide⟩
/-- Check-pass accumulator (`1` if all edges so far satisfy `d v ≤ d u + c`, `0` otherwise). -/
private abbrev ok : Fin (21 + 9) := ⟨29, by decide⟩

end Reg

open Reg

/-- Initialize constants, dimensions, and base addresses from `State.init G.encode`. -/
private def setupCode : Code .standard (21 + 9) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3;
  outBase ← *cZero; outBase ← outBase + cOne; dbase ← outBase + cOne;
  nv ← *cOne; src ← *cTwo;
  ebase ← nv + cThree; ebase ← ebase + cOne ]

/-- Body setting `mem[dbase + u] := 1` (`⊤`). -/
private def initBody : Code .standard (21 + 9) := ram[
  addr ← dbase + u; *addr ← cOne; u ← u + cOne ]

/-- Initialize `d` to `0` at `src` and `⊤` elsewhere. -/
private def initCode : Code .standard (21 + 9) := ram[
  u ← cZero;
  ⟪.loop (.lt u nv) initBody⟫;
  addr ← dbase + src; *addr ← cZero ]

/-- Test whether edge `j` out of `u` strictly improves `d v`, setting `Signed.result` to
`(decide (d u + c < d v)).toNat`, `vReg` to `v`, and (when improving) `sumReg` to
`encodeDist (d u + c)` without modifying memory. -/
private def testImproveCode : Code .standard (21 + 9) := ram[
  addr ← dbase + u; du ← *addr;
  addr ← cTwo * j; addr ← ebase + addr; vReg ← *addr;
  addr ← addr + cOne; wc ← *addr;
  if du = cOne then [ result ← cZero ]
  else [
    left ← du; right ← wc; ⟪Signed.add⟫; sumReg ← result;
    addr ← dbase + vReg; dv ← *addr;
    if dv = cOne then [ result ← cOne ]
    else [
      left ← sumReg; right ← dv; ⟪Signed.less⟫ ] ] ]

/-- Relax edge `j` out of `u`. -/
private def relaxEdgeCode : Code .standard (21 + 9) :=
  testImproveCode.seq (ram[
    if result = cOne then [ addr ← dbase + vReg; *addr ← sumReg ] else [ dv ← dv ] ])

/-- Loop over edges `j ∈ [offset u, offset (u + 1))` relaxing out-edges of `u`. -/
private def relaxEdgeLoop : Code .standard (21 + 9) :=
  .loop (.lt j jEnd) (ram[ ⟪relaxEdgeCode⟫; j ← j + cOne ])

/-- Load `[offset u, offset (u + 1))` into `[j, jEnd)`. -/
private def scanVertexPrep : Code .standard (21 + 9) := ram[
  addr ← cThree + u; j ← *addr; addr ← addr + cOne; jEnd ← *addr ]

/-- Scan all out-edges of vertex `u` in a relaxation round. -/
private def scanVertexCode : Code .standard (21 + 9) :=
  scanVertexPrep.seq relaxEdgeLoop

/-- One full Bellman–Ford relaxation round over `u = 0, …, n - 1`. -/
private def roundCode : Code .standard (21 + 9) :=
  (ram[ u ← cZero ]).seq (.loop (.lt u nv) (scanVertexCode.seq (ram[ u ← u + cOne ])))

/-- Execute `n - 1` relaxation rounds. -/
private def roundsCode : Code .standard (21 + 9) :=
  (ram[ rndLim ← nv - cOne; rnd ← cZero ]).seq
    (.loop (.lt rnd rndLim) (roundCode.seq (ram[ rnd ← rnd + cOne ])))

/-- Check whether edge `j` out of `u` can still be relaxed, clearing `ok` if `d u + c < d v`. -/
private def checkEdgeCode : Code .standard (21 + 9) :=
  testImproveCode.seq (ram[ if result = cOne then [ ok ← cZero ] else [ dv ← dv ] ])

/-- Loop checking edges `j ∈ [offset u, offset (u + 1))` out of `u`. -/
private def checkEdgeLoop : Code .standard (21 + 9) :=
  .loop (.lt j jEnd) (ram[ ⟪checkEdgeCode⟫; j ← j + cOne ])

/-- Scan all out-edges of `u` during the negative-cycle check. -/
private def checkVertexCode : Code .standard (21 + 9) :=
  scanVertexPrep.seq checkEdgeLoop

/-- Negative-cycle check pass over all vertices and edges. -/
private def checkCode : Code .standard (21 + 9) :=
  (ram[ ok ← cOne; u ← cZero ]).seq
    (.loop (.lt u nv) (checkVertexCode.seq (ram[ u ← u + cOne ])))

/-- Write output length header (`nv` on `ok = 1`, `0` on `ok = 0`) at `outBase`. -/
private def finishCode : Code .standard (21 + 9) := ram[
  if ok = cOne then [ *outBase ← nv ] else [ *outBase ← cZero ] ]

/-- Complete structured Bellman–Ford solver leaving output header address in `outBase`. -/
def solver : Code .standard (21 + 9) := ram[
  ⟪setupCode⟫; ⟪initCode⟫; ⟪roundsCode⟫; ⟪checkCode⟫; ⟪finishCode⟫ ]

/-- Flat Word-RAM Bellman–Ford program returning `answerWords G` via `ExecutesList`. -/
def program : Program .standard (21 + 9) := solver.program outBase

/-! ### Machine state invariants and step specifications -/

/-- Fixed registers and untouched input memory `[0, G.outAddrBase)` maintained throughout execution
after `setupCode`. -/
private structure CtxInv (G : Instance) (x : Data (21 + 9)) : Prop where
  czero : x.regs cZero = 0
  cone : x.regs cOne = 1
  ctwo : x.regs cTwo = 2
  cthree : x.regs cThree = 3
  hnv : x.regs nv = G.n
  hsrc : x.regs src = G.source
  hebase : x.regs ebase = G.n + 4
  houtBase : x.regs outBase = G.outAddrBase
  hdbase : x.regs dbase = G.distAddrBase
  mem_input : ∀ a < G.outAddrBase, x.mem a = (Data.init G.encode : Data (21 + 9)).mem a

/-- Memory cells `[G.distAddrBase, G.distAddrBase + G.n)` represent `d : Fin G.n → WithTop ℤ`. -/
private def DistRep (G : Instance) (d : Fin G.n → WithTop ℤ) (mem : ℕ → ℕ) : Prop :=
  ∀ v : Fin G.n, mem (G.distAddrBase + v.val) = encodeDist (d v)

private theorem CtxInv.offset_eq {G : Instance} {x : Data (21 + 9)} (hx : CtxInv G x)
    {u₀ : ℕ} (hu₀ : u₀ ≤ G.n) : x.mem (3 + u₀) = G.offset u₀ := by
  rw [hx.mem_input (3 + u₀) (by unfold Instance.outAddrBase; omega)]
  exact G.init_offset hu₀

private theorem CtxInv.target_eq {G : Instance} {x : Data (21 + 9)} (hx : CtxInv G x)
    (u₀ : Fin G.n) {i : ℕ} (hi : i < (G.adj u₀).length) :
    x.mem ((G.n + 4) + 2 * (G.offset u₀ + i)) = ((G.adj u₀)[i].1 : ℕ) := by
  have hlt := G.offset_add_lt_m u₀ hi
  rw [hx.mem_input _ (by unfold Instance.outAddrBase; omega)]
  exact G.init_target u₀ hi

private theorem CtxInv.weight_eq {G : Instance} {x : Data (21 + 9)} (hx : CtxInv G x)
    (u₀ : Fin G.n) {i : ℕ} (hi : i < (G.adj u₀).length) :
    x.mem ((G.n + 4) + 2 * (G.offset u₀ + i) + 1) = Signed.encode (G.adj u₀)[i].2 := by
  have hlt := G.offset_add_lt_m u₀ hi
  rw [hx.mem_input _ (by unfold Instance.outAddrBase; omega)]
  exact G.init_weight u₀ hi

private theorem distRep_update {G : Instance} {d : Fin G.n → WithTop ℤ} {mem : ℕ → ℕ}
    (hd : DistRep G d mem) (v : Fin G.n) (val : WithTop ℤ) :
    DistRep G (Function.update d v val)
      (Function.update mem (G.distAddrBase + v.val) (encodeDist val)) := by
  intro x
  by_cases hxv : x = v
  · subst hxv
    simp
  · rw [Function.update_of_ne (fun heq => hxv (Fin.ext (by omega))), Function.update_of_ne hxv]
    exact hd x

/-- `setupCode` establishes `CtxInv G` in `11` instructions without modifying memory. -/
private theorem setupCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ y, ExecWithin w setupCode (Data.init G.encode) y 11 ∧ CtxInv G y := by
  have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
  wram_exec [setupCode, Data.init_regs, G.init_len, G.init_n, G.init_source]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp [Instance.outAddrBase, Nat.add_assoc],
    by wram_simp [Instance.distAddrBase, Instance.outAddrBase, Nat.add_assoc], fun _ _ => rfl⟩

/-- `initCode` initializes `DistRep G (init G.source)` in at most `5 * G.n + 5` instructions. -/
private theorem initCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    {x : Data (21 + 9)} (hx : CtxInv G x) :
    ∃ y, ExecWithin w initCode x y (5 * G.n + 5) ∧ CtxInv G y ∧
      DistRep G (init G.source) y.mem := by
  have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
  have hout : G.outAddrBase = G.n + 2 * G.m + 4 := rfl
  have hdist : G.distAddrBase = G.n + 2 * G.m + 5 := rfl
  refine WP.exists_execWithin ?_
  unfold initCode
  wram_exec *
  let P (k : ℕ) (y : Data (21 + 9)) : Prop :=
    CtxInv G y ∧ ∀ i < k, y.mem (G.distAddrBase + i) = 1
  refine WP.loop_count (N := G.n) (T := 3) P (by decide) (by wram_simp *)
    (by wram_simp [Nat.zero_le]) ?_ ?_ ?_
  · exact ⟨by struct_frame, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  · intro k hk v m hu_k ⟨hyc, hym⟩
    wram_simp at hu_k
    wram_exec * [initBody, hu_k]
    refine ⟨by wram_simp [hu_k], by struct_frame hyc, fun i hi => ?_⟩
    rw [Data.set_mem, Data.write_mem, Data.set_mem, Data.havoc_mem]
    by_cases hik : i = k
    · subst hik
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]
      simpa only [Data.havoc_mem] using hym i (by omega)
  · intro v m _ ⟨hyc, hym⟩
    have hsrc_lt := G.source.isLt
    wram_exec *
    refine ⟨by struct_frame hyc, fun v₀ => ?_⟩
    rw [Data.write_mem, Data.set_mem, Data.havoc_mem]
    by_cases hvs : v₀ = G.source
    · subst hvs
      simp only [init, Function.update_self]
      rfl
    · rw [Function.update_of_ne (fun h => hvs (Fin.ext (by omega))),
        ← Data.havoc_mem initBody (x.set u 0) v m, hym v₀.val v₀.isLt]
      simp [init, hvs]

/-- `testImproveCode` decides `d u₀ + c₀ < d v₀` in at most `44` instructions without modifying
memory. -/
private theorem testImproveCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    (u₀ : Fin G.n) {i : ℕ} (hi : i < (G.adj u₀).length) {d : Fin G.n → WithTop ℤ}
    (hd_mag : MagBounded (G.n * G.m * G.maxAbsWeight) d) {x : Data (21 + 9)} (hx : CtxInv G x)
    (hd : DistRep G d x.mem) (hu : x.regs u = u₀.val) (hj : x.regs j = G.offset u₀ + i) :
    ∃ y, ExecWithin w testImproveCode x y 44 ∧ y.mem = x.mem ∧
      y.regs Signed.result =
        (decide (d u₀ + (G.adj u₀)[i].2 < d (G.adj u₀)[i].1)).toNat ∧
      y.regs vReg = (G.adj u₀)[i].1.val ∧
      (d u₀ + (G.adj u₀)[i].2 < d (G.adj u₀)[i].1 →
        y.regs sumReg = encodeDist (d u₀ + (G.adj u₀)[i].2)) := by
  have hSfit := signed_fits_of_wordBound hfit
  have hw1 := hSfit.1
  have hw_eq : (w - 2) + 2 = w := by omega
  have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
  have hdist : G.distAddrBase = G.n + 2 * G.m + 5 := rfl
  set v₀ := (G.adj u₀)[i].1
  set c₀ := (G.adj u₀)[i].2
  have hj_lt := G.offset_add_lt_m u₀ hi
  have htarget_mem : x.mem ((G.n + 4) + 2 * (G.offset u₀ + i)) = v₀.val := hx.target_eq u₀ hi
  have hweight_mem : x.mem ((G.n + 4) + 2 * (G.offset u₀ + i) + 1) = Signed.encode c₀ :=
    hx.weight_eq u₀ hi
  cases hdu : d u₀ with
  | top =>
    have hnot : ¬ (⊤ : WithTop ℤ) + (c₀ : WithTop ℤ) < d v₀ :=
      WithTop.top_add (c₀ : WithTop ℤ) ▸ not_top_lt
    wram_exec * [testImproveCode, hd u₀, hdu, encodeDist_top, htarget_mem, hweight_mem]
    refine ⟨rfl, ?_, by wram_simp, fun h => absurd h hnot⟩
    rw [decide_eq_false hnot]
    wram_simp
    rfl
  | coe a =>
    have ha_sfit : GenericRAM.Signed.Fits (w - 2) a := hSfit.of_natAbs_le
      ((hd_mag u₀ a hdu).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have hc_sfit : GenericRAM.Signed.Fits (w - 2) c₀ := hSfit.of_natAbs_le (by
      have hc := G.natAbs_le_maxAbsWeight (List.getElem_mem hi)
      calc c₀.natAbs ≤ 1 * G.maxAbsWeight := by simpa using hc
        _ ≤ (G.n * G.m + 1) * G.maxAbsWeight := Nat.mul_le_mul_right _ (by omega))
    wram_exec * [testImproveCode, hd u₀, hdu, encodeDist_coe, htarget_mem, hweight_mem,
      encode_ne_one a]
    wram_call (by simpa only [hw_eq] using
      Signed.exec_add ha_sfit hc_sfit _ (by wram_simp) (by wram_simp)) framed [Signed.Frame]
      with v₁ m₁ ⟨hy₁_res, rfl, -⟩
    dsimp only [GenericRAM.Signed.Arithmetic.eval] at hy₁_res
    cases hdv : d v₀ with
    | top =>
      wram_exec * [hy₁_res, hd v₀, hdv, encodeDist_top]
      refine ⟨by wram_simp, ?_, by wram_simp *,
        fun _ => by wram_simp [← WithTop.coe_add, encodeDist_coe]⟩
      rw [← WithTop.coe_add, decide_eq_true (WithTop.coe_lt_top _)]
      wram_simp
      rfl
    | coe b =>
      wram_exec * [hy₁_res, hd v₀, hdv, encodeDist_coe, encode_ne_one b]
      wram_call (Signed.exec_less (a := a + c₀) (b := b) (by fits) _ (by wram_simp) (by wram_simp))
        framed [Signed.Frame] with v₂ m₂ ⟨hy₂_res, rfl, -⟩
      refine ⟨rfl, ?_, fun _ => by rw [← WithTop.coe_add, encodeDist_coe]⟩
      rw [hy₂_res]
      by_cases hlt : a + c₀ < b <;> simp [hlt, ← WithTop.coe_add]

/-- `relaxEdgeCode` executes a single `relax` step in at most `47` instructions. -/
private theorem relaxEdgeCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    (u₀ : Fin G.n) {i : ℕ} (hi : i < (G.adj u₀).length) {d : Fin G.n → WithTop ℤ}
    (hd_mag : MagBounded (G.n * G.m * G.maxAbsWeight) d) {x : Data (21 + 9)} (hx : CtxInv G x)
    (hd : DistRep G d x.mem) (hu : x.regs u = u₀.val) (hj : x.regs j = G.offset u₀ + i) :
    ∃ y, ExecWithin w relaxEdgeCode x y 47 ∧ CtxInv G y ∧
      DistRep G (relax d u₀ (G.adj u₀)[i].1 (G.adj u₀)[i].2) y.mem := by
  refine WP.exists_execWithin ?_
  unfold relaxEdgeCode
  refine WP.seq ?_
  wram_call (testImproveCode_spec G hfit u₀ hi hd_mag hx hd hu hj) framed
    with v m ⟨rfl, hres, hv, hsum⟩
  set v₀ := (G.adj u₀)[i].1
  set c₀ := (G.adj u₀)[i].2
  by_cases himp : d u₀ + c₀ < d v₀
  · have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
    have hout : G.outAddrBase = G.n + 2 * G.m + 4 := rfl
    have hdist : G.distAddrBase = G.n + 2 * G.m + 5 := rfl
    have hres1 : v Signed.result = 1 := by simpa [himp] using hres
    have hsum' := hsum himp
    wram_exec * [hres1, hv, hsum']
    refine ⟨by struct_frame hx, ?_⟩
    simpa only [relax, himp, ↓reduceIte, Data.write_mem, Data.set_mem, Data.havoc_mem] using
      distRep_update hd v₀ (d u₀ + c₀)
  · have hres0 : v Signed.result = 0 := by simpa [himp] using hres
    wram_exec * [hres0]
    exact ⟨by struct_frame, by simpa only [relax, himp, ↓reduceIte, Data.set_mem,
      Data.havoc_mem] using hd⟩

/-- Shared inner edge loop over `j ∈ [offset u₀, offset u₀ + |adj u₀|)` running `edgeCode`. -/
private theorem edgeLoop_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    (u₀ : Fin G.n) (edgeCode : Code .standard (21 + 9))
    (hpres_j : edgeCode.Preserves j) (hpres_jEnd : edgeCode.Preserves jEnd)
    (hpres_u : edgeCode.Preserves u)
    (P : ℕ → (ℕ → ℕ) → ℕ → Prop)
    (hstep : ∀ i < (G.adj u₀).length, ∀ z : Data (21 + 9),
      CtxInv G z → z.regs u = u₀.val → z.regs j = G.offset u₀ + i → P i z.mem (z.regs ok) →
      ∃ y, ExecWithin w edgeCode z y 47 ∧ CtxInv G y ∧ P (i + 1) y.mem (y.regs ok))
    {x : Data (21 + 9)} (hx : CtxInv G x) (hu : x.regs u = u₀.val)
    (hj : x.regs j = G.offset u₀) (hjEnd : x.regs jEnd = G.offset u₀ + (G.adj u₀).length)
    (hP0 : P 0 x.mem (x.regs ok)) :
    ∃ y, ExecWithin w (.loop (.lt j jEnd) (ram[ ⟪edgeCode⟫; j ← j + cOne ]))
        x y (50 * (G.adj u₀).length + 2) ∧ CtxInv G y ∧ P (G.adj u₀).length y.mem (y.regs ok) := by
  have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
  refine WP.exists_execWithin ?_
  let I (k : ℕ) (z : Data (21 + 9)) : Prop :=
    G.offset u₀ ≤ k ∧ CtxInv G z ∧ P (k - G.offset u₀) z.mem (z.regs ok)
  refine WP.loop_count (N := G.offset u₀ + (G.adj u₀).length) (T := 48) I
    ⟨hpres_jEnd, by decide⟩ hjEnd (by omega) ?_ ?_ ?_
  · dsimp only [I]
    rw [hj, Nat.sub_self]
    exact ⟨le_rfl, hx, hP0⟩
  · intro k hk v m hj_k ⟨hk_ge, hctx, hPi⟩
    set i := k - G.offset u₀
    have hi : i < (G.adj u₀).length := by omega
    have hk_eq : k = G.offset u₀ + i := by omega
    have hpres_u' : (edgeCode.seq (ram[ j ← j + cOne ])).Preserves u := ⟨hpres_u, by decide⟩
    have hz_u : (Data.havoc (edgeCode.seq (ram[ j ← j + cOne ])) x v m).regs u = u₀.val := by
      rw [Data.havoc_regs_of_preserves hpres_u', hu]
    wram_call (hstep i hi _ hctx hz_u (hj_k.trans hk_eq) hPi) with y ⟨hy_ctx, hy_P⟩
    have hy_j : y.regs j = k := (‹ExecWithin w edgeCode _ y 47›.regs_eq hpres_j).trans hj_k
    have hj_lt_m := G.offset_add_lt_m u₀ hi
    wram_exec * [hy_j]
    refine ⟨by wram_simp, by omega, by struct_frame hy_ctx, ?_⟩
    rw [show k + 1 - G.offset u₀ = i + 1 by omega]
    simpa only [Data.set_mem, Data.set_regs_of_ne (by decide : ok ≠ j)] using hy_P
  · intro v m _ ⟨_, hctx, hP⟩
    rw [hj, Nat.add_sub_cancel_left]
    exact ⟨by omega, hctx, by simpa only [Nat.add_sub_cancel_left] using hP⟩

/-- Shared outer vertex loop over `u = 0, …, G.n - 1` running `scanVertexPrep.seq edgeLoop`. -/
private theorem vertexLoop_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    (edgeLoop : Code .standard (21 + 9)) (hpres_u : edgeLoop.Preserves u) {α : Type*}
    (Inv : List (Fin G.n) → α → (ℕ → ℕ) → ℕ → Prop) (step : α → Fin G.n → α)
    (hstep : ∀ (u₀ : Fin G.n) (us : List (Fin G.n)) (a : α) (s₁ : Data (21 + 9)),
      CtxInv G s₁ → s₁.regs u = u₀.val →
      s₁.regs j = G.offset u₀ → s₁.regs jEnd = G.offset u₀ + (G.adj u₀).length →
      Inv (u₀ :: us) a s₁.mem (s₁.regs ok) →
      ∃ s₂, ExecWithin w edgeLoop s₁ s₂ (50 * (G.adj u₀).length + 2) ∧
        CtxInv G s₂ ∧ Inv us (step a u₀) s₂.mem (s₂.regs ok))
    (a₀ : α) (x₀ : Data (21 + 9))
    (hx₀ : CtxInv G x₀) (hu₀ : x₀.regs u = 0)
    (hInv₀ : Inv (List.finRange G.n) a₀ x₀.mem (x₀.regs ok)) :
    ∃ y, ExecWithin w (.loop (.lt u nv) ((scanVertexPrep.seq edgeLoop).seq (ram[ u ← u + cOne ])))
        x₀ y (9 * G.n + 50 * G.m + 2) ∧
      CtxInv G y ∧ Inv [] ((List.finRange G.n).foldl step a₀) y.mem (y.regs ok) := by
  have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
  refine WP.exists_execWithin ?_
  let I (rest : List (Fin G.n)) (y : Data (21 + 9)) : Prop :=
    ∃ k a, k + rest.length = G.n ∧ rest = (List.finRange G.n).drop k ∧
      rest.foldl step a = (List.finRange G.n).foldl step a₀ ∧
      CtxInv G y ∧ y.regs u = k ∧ Inv rest a y.mem (y.regs ok)
  refine WP.loop_list I (fun u₀ => 7 + 50 * (G.adj u₀).length) (List.finRange G.n) ?_ ?_ ?_ ?_
  · exact ⟨0, a₀, by simp, by simp, rfl, hx₀, hu₀, hInv₀⟩
  · rintro v m ⟨k, _, hk, _, _, hy_ctx, hy_u, _⟩
    simp only [Cond.holds_lt, hy_u, hy_ctx.hnv, List.length_nil, Nat.add_zero] at hk ⊢
    omega
  · rintro u₀ us v m ⟨k, a, hk, hdrop, hfold, hy_ctx, hy_u, hy_inv⟩
    set y := Data.havoc ((scanVertexPrep.seq edgeLoop).seq (ram[ u ← u + cOne ])) x₀ v m
    have hk_lt : k < G.n := by
      simp only [List.length_cons] at hk
      omega
    have hk_next : k + 1 + us.length = G.n := by
      simp only [List.length_cons] at hk
      omega
    have hdrop' := List.drop_eq_getElem_cons (i := k) (l := List.finRange G.n) (by simp [hk_lt])
    rw [hdrop', List.getElem_finRange, Fin.cast_mk] at hdrop
    obtain ⟨rfl, rfl⟩ := List.cons.inj hdrop
    refine ⟨by simpa only [Cond.holds_lt, hy_u, hy_ctx.hnv] using hk_lt, ?_⟩
    have hoff0 : y.mem (3 + k) = G.offset k := hy_ctx.offset_eq hk_lt.le
    have hoff1 : y.mem (3 + k + 1) = G.offset k + (G.adj ⟨k, hk_lt⟩).length := by
      rw [show 3 + k + 1 = 3 + (k + 1) by omega,
        hy_ctx.offset_eq (Nat.succ_le_of_lt hk_lt), G.offset_succ hk_lt]
    refine WP.seq (WP.seq ?_)
    wram_exec * [scanVertexPrep, hy_u, hoff0, hoff1]
    wram_call (hstep ⟨k, hk_lt⟩ ((List.finRange G.n).drop (k + 1)) a _ (by struct_frame hy_ctx)
      (by wram_simp [hy_u]) (by wram_simp) (by wram_simp) (by wram_simp [hy_inv]))
      with s₂ ⟨hs₂_ctx, hs₂_inv⟩
    have hs₂_u : s₂.regs u = k := by
      have := ‹ExecWithin w edgeLoop _ s₂ _›.regs_eq hpres_u
      wram_simp [hy_u] at this
      exact this
    wram_exec * [hs₂_u]
    refine ⟨k + 1, step a ⟨k, hk_lt⟩, hk_next, rfl, by simpa only [List.foldl_cons] using hfold,
      by struct_frame hs₂_ctx, by wram_simp,
      by simpa only [Data.set_mem, Data.set_regs_of_ne (by decide : ok ≠ u)] using hs₂_inv⟩
  · rintro v m ⟨_, a, _, _, hfold, hy_ctx, _, hy_inv⟩
    refine ⟨?_, hy_ctx, by rwa [← hfold]⟩
    simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
      List.sum_map_mul_left, List.length_finRange, sum_adj_length G]
    omega

/-- `roundCode` executes one complete `round` in at most `9 * G.n + 50 * G.m + 3` instructions. -/
private theorem roundCode_spec (G : Instance) {w B : ℕ} (hfit : Fits w G.wordBound)
    (hB : B + G.m * G.maxAbsWeight ≤ G.n * G.m * G.maxAbsWeight)
    {d : Fin G.n → WithTop ℤ} (hd_mag : MagBounded B d)
    {x : Data (21 + 9)} (hx : CtxInv G x) (hd : DistRep G d x.mem) :
    ∃ y, ExecWithin w roundCode x y (9 * G.n + 50 * G.m + 3) ∧ CtxInv G y ∧
      DistRep G (Lean.BellmanFord.round G.adj (List.finRange G.n) d) y.mem := by
  refine WP.exists_execWithin ?_
  unfold roundCode scanVertexCode
  wram_exec *
  wram_call (vertexLoop_spec G hfit relaxEdgeLoop (by decide)
    (fun us d₀ mem _ => ∃ B₀, B₀ + (us.map fun v => (G.adj v).length).sum * G.maxAbsWeight ≤
      G.n * G.m * G.maxAbsWeight ∧ MagBounded B₀ d₀ ∧ DistRep G d₀ mem)
    (fun d u => (G.adj u).foldl (fun d e => relax d u e.1 e.2) d)
    (fun u₀ us d₀ s₁ hs₁_ctx hs₁_u hs₁_j hs₁_jEnd ⟨B₀, hB₀, hd₀_mag, hd₀⟩ => by
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, ← Nat.add_assoc] at hB₀
      obtain ⟨s₂, hs₂_ex, hs₂_ctx, hs₂_d⟩ := edgeLoop_spec G hfit u₀ relaxEdgeCode
        (by decide) (by decide) (by decide)
        (fun i mem _ =>
          DistRep G (((G.adj u₀).take i).foldl (fun d e => relax d u₀ e.1 e.2) d₀) mem)
        (fun i hi z hz_ctx hz_u hz_j hdz => by
          have hBi : B₀ + i * G.maxAbsWeight ≤ G.n * G.m * G.maxAbsWeight := by
            have := Nat.mul_le_mul_right G.maxAbsWeight (le_of_lt hi)
            omega
          have hmag : MagBounded (B₀ + i * G.maxAbsWeight)
              (((G.adj u₀).take i).foldl (fun d e => relax d u₀ e.1 e.2) d₀) := by
            simpa only [List.length_take, Nat.min_eq_left (le_of_lt hi)] using
              magBounded_scan u₀ ((G.adj u₀).take i)
                (fun _ he => G.natAbs_le_maxAbsWeight (List.mem_of_mem_take he)) hd₀_mag
          obtain ⟨y, hy_ex, hy_ctx, hy_d⟩ :=
            relaxEdgeCode_spec G hfit u₀ hi (hmag.mono hBi) hz_ctx hdz hz_u hz_j
          refine ⟨y, hy_ex, hy_ctx, ?_⟩
          simpa only [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons,
            List.foldl_nil] using hy_d)
        hs₁_ctx hs₁_u hs₁_j hs₁_jEnd hd₀
      exact ⟨s₂, hs₂_ex, hs₂_ctx, B₀ + (G.adj u₀).length * G.maxAbsWeight, hB₀,
        magBounded_scan u₀ (G.adj u₀) (fun _ he => G.natAbs_le_maxAbsWeight he) hd₀_mag,
        by simpa only [List.take_length] using hs₂_d⟩)
    d _ (by struct_frame) (by wram_simp) ⟨B, by rwa [sum_adj_length G], hd_mag, hd⟩)
    with y ⟨hy_ctx, _, _, _, hy_d⟩
  exact ⟨by omega, hy_ctx, hy_d⟩

/-- `roundsCode` executes `G.n - 1` relaxation rounds, computing `distances`. -/
private theorem roundsCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    {x : Data (21 + 9)} (hx : CtxInv G x) (hd : DistRep G (init G.source) x.mem) :
    ∃ y, ExecWithin w roundsCode x y ((G.n - 1) * (9 * G.n + 50 * G.m + 6) + 4) ∧
      CtxInv G y ∧ DistRep G (distances G.adj (List.finRange G.n) G.source) y.mem := by
  have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
  refine WP.exists_execWithin ?_
  unfold roundsCode
  wram_exec *
  let I (k : ℕ) (z : Data (21 + 9)) : Prop :=
    CtxInv G z ∧
      DistRep G ((Lean.BellmanFord.round G.adj (List.finRange G.n))^[k] (init G.source)) z.mem
  refine WP.loop_count (N := G.n - 1) (T := 9 * G.n + 50 * G.m + 4) I (by decide)
    (by wram_simp) (by wram_simp [Nat.zero_le]) ?_ ?_ ?_
  · exact ⟨by struct_frame, hd⟩
  · intro k hk v m hrnd ⟨hz_ctx, hz_d⟩
    have hBk : k * (G.m * G.maxAbsWeight) + G.m * G.maxAbsWeight ≤
        G.n * G.m * G.maxAbsWeight := by
      calc k * (G.m * G.maxAbsWeight) + G.m * G.maxAbsWeight
          = (k + 1) * (G.m * G.maxAbsWeight) := by ring
        _ ≤ G.n * (G.m * G.maxAbsWeight) := Nat.mul_le_mul_right _ (by omega)
        _ = G.n * G.m * G.maxAbsWeight := by ring
    have hd_mag : MagBounded (k * (G.m * G.maxAbsWeight))
        ((Lean.BellmanFord.round G.adj (List.finRange G.n))^[k] (init G.source)) := by
      simpa only [Nat.zero_add] using magBounded_iterate_round G k (magBounded_init G.source)
    refine WP.seq ?_
    wram_call (roundCode_spec G hfit hBk hd_mag hz_ctx hz_d) framed with v₁ m₁ ⟨hctx₁, hd₁⟩
    wram_exec * [hrnd]
    refine ⟨by wram_simp *, by struct_frame hctx₁, ?_⟩
    simpa only [Function.iterate_succ_apply', Data.set_mem, Data.havoc_mem] using hd₁
  · intro v m _ ⟨hz_ctx, hz_d⟩
    refine ⟨?_, hz_ctx, by simpa only [distances, List.length_finRange] using hz_d⟩
    wram_simp [Nat.sub_zero, Nat.add_assoc]
    omega

/-- `checkEdgeCode` tests `d v ≤ d u + c` without writing memory. -/
private theorem checkEdgeCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    (u₀ : Fin G.n) {i : ℕ} (hi : i < (G.adj u₀).length) {d : Fin G.n → WithTop ℤ}
    (hd_mag : MagBounded (G.n * G.m * G.maxAbsWeight) d) (b₀ : Bool)
    {x : Data (21 + 9)} (hx : CtxInv G x) (hd : DistRep G d x.mem)
    (hu : x.regs u = u₀.val) (hj : x.regs j = G.offset u₀ + i) (hok : x.regs ok = b₀.toNat) :
    ∃ y, ExecWithin w checkEdgeCode x y 47 ∧ y.mem = x.mem ∧
      y.regs ok = (b₀ && decide (d (G.adj u₀)[i].1 ≤ d u₀ + (G.adj u₀)[i].2)).toNat := by
  refine WP.exists_execWithin ?_
  unfold checkEdgeCode
  refine WP.seq ?_
  wram_call (testImproveCode_spec G hfit u₀ hi hd_mag hx hd hu hj) framed
    with v m ⟨rfl, hres, -, -⟩
  set v₀ := (G.adj u₀)[i].1
  set c₀ := (G.adj u₀)[i].2
  by_cases himp : d u₀ + c₀ < d v₀
  · have hres1 : v Signed.result = 1 := by simpa [himp] using hres
    wram_exec * [hres1]
    refine ⟨by wram_simp, ?_⟩
    rw [decide_eq_false (not_le.2 himp), Bool.and_false]
    wram_simp
    rfl
  · have hres0 : v Signed.result = 0 := by simpa [himp] using hres
    wram_exec * [hres0]
    refine ⟨by wram_simp, ?_⟩
    rw [decide_eq_true (not_lt.1 himp), Bool.and_true]
    wram_simp *

/-- `checkCode` computes `check G.adj (List.finRange G.n) d` in `ok` without writing memory. -/
private theorem checkCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    {d : Fin G.n → WithTop ℤ} (hd_mag : MagBounded (G.n * G.m * G.maxAbsWeight) d)
    {x : Data (21 + 9)} (hx : CtxInv G x) (hd : DistRep G d x.mem) :
    ∃ y, ExecWithin w checkCode x y (9 * G.n + 50 * G.m + 4) ∧ y.mem = x.mem ∧
      y.regs ok = (check G.adj (List.finRange G.n) d).toNat := by
  refine WP.exists_execWithin ?_
  unfold checkCode checkVertexCode
  wram_exec *
  wram_call (vertexLoop_spec G hfit checkEdgeLoop (by decide) (α := Bool)
    (fun _ b₀ mem okVal => mem = x.mem ∧ okVal = b₀.toNat)
    (fun b₀ u₀ => b₀ && (G.adj u₀).all fun e => decide (d e.1 ≤ d u₀ + e.2))
    (fun u₀ _ b₀ s₁ hs₁_ctx hs₁_u hs₁_j hs₁_jEnd ⟨hs₁_mem, hs₁_ok⟩ => by
      obtain ⟨s₂, hs₂_ex, hs₂_ctx, hs₂_mem, hs₂_ok⟩ := edgeLoop_spec G hfit u₀ checkEdgeCode
        (by decide) (by decide) (by decide)
        (fun i mem okVal => mem = x.mem ∧
          okVal = (b₀ && ((G.adj u₀).take i).all fun e => decide (d e.1 ≤ d u₀ + e.2)).toNat)
        (fun i hi z hz_ctx hz_u hz_j ⟨hz_mem, hz_ok⟩ => by
          obtain ⟨y, hy_ex, hy_mem, hy_ok⟩ := checkEdgeCode_spec G hfit u₀ hi hd_mag _
            hz_ctx (hz_mem ▸ hd) hz_u hz_j hz_ok
          refine ⟨y, hy_ex, by struct_frame, hy_mem.trans hz_mem, ?_⟩
          simpa only [List.take_succ_eq_append_getElem hi, List.all_append, List.all_cons,
            List.all_nil, Bool.and_true, ← Bool.and_assoc] using hy_ok)
        hs₁_ctx hs₁_u hs₁_j hs₁_jEnd ⟨hs₁_mem, by simpa using hs₁_ok⟩
      exact ⟨s₂, hs₂_ex, hs₂_ctx, hs₂_mem, by simpa only [List.take_length] using hs₂_ok⟩)
    true _ (by struct_frame) (by wram_simp) ⟨rfl, rfl⟩)
    with y ⟨_, hy_mem, hy_ok⟩
  exact ⟨by omega, hy_mem, by simpa only [foldl_and_eq_and_all, Bool.true_and, check] using hy_ok⟩

/-! ### Main Word-RAM theorems -/

/-- Structured execution of `solver` leaves `outAddrBase` in `outBase` and `answerWords G` in
`outputList y.mem outAddrBase` within `64 * G.n * (G.n + G.m) - 1` instructions. -/
theorem solver_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ y, ExecWithin w solver (Data.init G.encode) y (64 * G.n * (G.n + G.m) - 1) ∧
      y.regs outBase = G.outAddrBase ∧ outputList y.mem (y.regs outBase) = answerWords G := by
  refine WP.exists_execWithin ?_
  unfold solver
  wram_call (setupCode_spec G hfit) with y₁ hy₁_ctx
  wram_call (initCode_spec G hfit hy₁_ctx) with y₂ ⟨hy₂_ctx, hy₂_d⟩
  wram_call (roundsCode_spec G hfit hy₂_ctx hy₂_d) with y₃ ⟨hy₃_ctx, hy₃_d⟩
  set dStar := distances G.adj (List.finRange G.n) G.source
  have hdStar_mag : MagBounded (G.n * G.m * G.maxAbsWeight) dStar := by
    have hmag : MagBounded ((G.n - 1) * (G.m * G.maxAbsWeight)) dStar := by
      simpa only [dStar, distances, List.length_finRange, Nat.zero_add] using
        magBounded_iterate_round G (G.n - 1) (magBounded_init G.source)
    refine hmag.mono ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  refine WP.seq ?_
  wram_call (checkCode_spec G hfit hdStar_mag hy₃_ctx hy₃_d) framed
    with v₄ m₄ ⟨rfl, hy₄_ok⟩
  have htime : 11 + (5 * G.n + 5 + ((G.n - 1) * (9 * G.n + 50 * G.m + 6) + 4 +
      (9 * G.n + 50 * G.m + 4 + 3))) ≤ 64 * G.n * (G.n + G.m) - 1 := by
    have hn1 : 1 ≤ G.n := G.n_pos
    have hmul : (G.n - 1) * (9 * G.n + 50 * G.m + 6) + (9 * G.n + 50 * G.m + 6) =
        G.n * (9 * G.n + 50 * G.m + 6) := by
      rw [← Nat.add_one_mul, show G.n - 1 + 1 = G.n by omega]
    have hquad : 11 + (5 * G.n + 5 + ((G.n - 1) * (9 * G.n + 50 * G.m + 6) + 4 +
        (9 * G.n + 50 * G.m + 4 + 3))) + 1 ≤ 64 * G.n * (G.n + G.m) := by
      nlinarith
    omega
  cases hchk : check G.adj (List.finRange G.n) dStar
  · have hok0 : v₄ ok = 0 := by simpa [hchk] using hy₄_ok
    wram_exec * [finishCode, hok0]
    refine ⟨by wram_simp *, ?_⟩
    rw [Data.write_regs, Data.havoc_regs_of_preserves (by decide), hy₃_ctx.houtBase,
      outputList_eq_iff]
    refine ⟨?_, by simpa [answerWords, bellmanFord, dStar, hchk] using Block.holdsList_nil _ _⟩
    rw [Data.write_mem_self]
    simp [answerWords, bellmanFord, dStar, hchk]
  · have hok1 : v₄ ok = 1 := by simpa [hchk] using hy₄_ok
    wram_exec * [finishCode, hok1]
    refine ⟨by wram_simp *, ?_⟩
    rw [Data.write_regs, Data.havoc_regs_of_preserves (by decide), hy₃_ctx.houtBase,
      outputList_eq_iff]
    have hans : answerWords G = (List.finRange G.n).map fun v => encodeDist (dStar v) := by
      simp [answerWords, bellmanFord, dStar, hchk]
    rw [hans]
    refine ⟨by simp, fun i => ?_⟩
    have hi_lt : i.val < G.n := by simpa using i.isLt
    dsimp only [Block.read]
    rw [Data.write_mem_of_ne (by omega), Data.havoc_mem]
    simpa using hy₃_d ⟨i.val, hi_lt⟩

/-- **Bellman–Ford on the word RAM (`O(|V|(|V| + |E|))`).** At every word width `w` with
`Fits w G.wordBound`, `program` halts within `64 * G.n * (G.n + G.m)` instructions (including the
final `halt`) and outputs `answerWords G`: `[]` if and only if a negative cycle is reachable from
`G.source`, and the encoded shortest-path distances `[encodeDist (d 0), …, encodeDist (d (n - 1))]`
otherwise. -/
theorem program_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ steps ≤ 64 * G.n * (G.n + G.m),
      ExecutesList w program (State.init G.encode) (answerWords G) steps := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hyout, hylist⟩ := solver_spec G hfit
  have hlen := length_answerWords_le G
  have hpos : 1 ≤ 64 * G.n * (G.n + G.m) := by
    have := G.n_pos
    nlinarith
  have hfit_out : Fits w (y.regs outBase + (outputList y.mem (y.regs outBase)).length) := by
    rw [hylist, hyout]
    exact G.fits_of_linear hfit (by unfold Instance.outAddrBase; omega)
  refine ⟨steps + 1, by omega, ?_⟩
  have hex := hexec.executesList outBase hfit_out
  rwa [hylist] at hex

/-- Fixed-program `Program.ComputesListInTime` certificate for Word-RAM Bellman–Ford. -/
theorem computesListInTime_program :
    program.ComputesListInTime (fun _ G => G.encode)
      (fun G _ => 64 * G.n * (G.n + G.m))
      (fun G w => Fits w G.wordBound)
      answerWords := by
  intro G w hfit _
  obtain ⟨steps, hle, hex⟩ := program_spec G hfit
  exact ⟨steps, hex, hle⟩

/-- `program` does not read the word width (`width%`). -/
theorem not_readsWidth_program : ¬ program.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `program` is deterministic (`rand`-free). -/
theorem isRandFree_program : program.IsRandFree := by
  rw [program, Code.isRandFree_program]
  decide +kernel

end Cslib.Algorithms.WordRAM.BellmanFord
