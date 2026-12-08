/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# The Involution (`Lonely`) Characterization and Completeness Theorem for `PPA`

On a positive-dimensional Boolean hypercube `{0, 1} ^ n` (`1 ≤ n`), every involution fixing the
distinguished vertex `0 ^ n` has an even total number of vertices and therefore must possess a
second fixed point (or, for an arbitrary candidate map `I`, a vertex `u` with `I (I u) ≠ u`)
[Papadimitriou1994PPAD; BeameEtAl1998]. Building on `Cslib.Complexity.PPA`, `leafRel`,
`SearchReducible`, and uniform circuit compilation from
`CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness`, this module proves
the polynomial-time equivalence between the degree-`≤ 2` parity (`Leaf`) and unpaired-involution
(`Lonely`) formulations of `PPA`:

* **From `Lonely` to `Leaf` (`lonelyRel_searchReducible_leafRel`, `lonelyRel_mem_PPA`,
  `exists_lonely`, `isTotalSearch_lonelyRel`):** doubling `{0, 1} ^ n` to `{0, 1} ^ (n + 1)` with a
  fixed-point-free bit-flip matching gives a polynomial-time search reduction from `lonelyRel` to
  `leafRel`, placing every uniform positive-dimensional polynomial-time involution family in `PPA`.
* **From `Leaf` to `Lonely` (`leafRel_searchReducible_lonelyRel`, `mem_PPA_iff_lonely`):** pairing
  the incident darts of each degree-`≤ 2` hypercube vertex and swapping the distinguished leaf dart
  into `0 ^ m` gives the converse polynomial-time search reduction, characterizing `PPA` as the
  exact class of `FNP` relations search-reducible to uniform polynomial-time positive-dimensional
  involution families.
* **Circuit `Lonely` is `PPA`-complete (`Lonely`, `Lonely_mem_PPA`,
  `lonelyRel_searchReducible_Lonely`, `Lonely_searchComplete`):** compiling uniform polynomial-time
  involution families into Boolean circuits establishes `SearchComplete @PPA encLonely Lonely`.

## Main definitions

* `Cslib.Complexity.isLonelyPartner`, `Cslib.Complexity.lonelyRel`: involution-partner predicate
  and parameterized `Lonely` search relation.
* `Cslib.Complexity.encLonely`, `Cslib.Complexity.Lonely`: canonical circuit-presented `Lonely`
  search problem over `(k, cI) : ℕ × CircuitCode` (bit-width `k + 1 ≥ 1`).

## Main results

* `Cslib.Complexity.exists_lonely`, `Cslib.Complexity.isTotalSearch_lonelyRel`,
  `Cslib.Complexity.lonelyRel_mem_PPA`: totality and `PPA` membership of `lonelyRel`.
* `Cslib.Complexity.lonelyRel_searchReducible_leafRel`,
  `Cslib.Complexity.leafRel_searchReducible_lonelyRel`: mutual polynomial-time search reductions
  between `lonelyRel` and `leafRel`.
* `Cslib.Complexity.mem_PPA_iff_lonely`: involution characterization of `PPA`.
* `Cslib.Complexity.Lonely_mem_PPA`, `Cslib.Complexity.Lonely_searchComplete`: `PPA`-completeness of
  circuit `Lonely` under `SearchReducible`.

## References

* [P. Beame, S. Cook, J. Edmonds, R. Impagliazzo, T. Pitassi, *The Relative Complexity of NP Search
  Problems*][BeameEtAl1998].
* [C. H. Papadimitriou, *On the Complexity of the Parity Argument and Other Inefficient Proofs of
  Existence*][Papadimitriou1994PPAD].
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

section Lonely

variable {α : Type}

/-- Flip the leading bit of a nonempty bit string, fixing `[]`. -/
private def flipHead : List Bool → List Bool
  | [] => []
  | b :: t => (!b) :: t

@[local simp]
private theorem length_flipHead (u : List Bool) : (flipHead u).length = u.length := by
  cases u <;> rfl

private theorem flipHead_flipHead (u : List Bool) : flipHead (flipHead u) = u := by
  cases u with
  | nil => rfl
  | cons b t => simp [flipHead]

private theorem flipHead_ne_self {u : List Bool} (hu : u ≠ []) : flipHead u ≠ u := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons b t =>
    intro h
    have hb : (!b) = b := (List.cons.inj h).1
    cases b <;> cases hb

private theorem flipHead_eq_ite (u : List Bool) :
    flipHead u = if u.isEmpty then [] else (!u.headD false) :: u.tail := by
  cases u <;> rfl

private theorem computableInPolyTime_flipHead {encIn : α ↪ List Bool} {u : α → List Bool}
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun a => flipHead (u a)) encIn encBits := by
  simp_rw [flipHead_eq_ite]
  exact ComputableInPolyTime.ite (by fun_prop) (.const []) (by fun_prop)

/-- Whether `u` is paired by `I (a, ·)` with a distinct involutive partner `I (a, u)`. -/
@[expose] def isLonelyPartner (I : α × List Bool → List Bool) (a : α) (u : List Bool) : Bool :=
  decide (I (a, u) ≠ u ∧ I (a, I (a, u)) = u)

@[fun_prop]
theorem computableInPolyTime_isLonelyPartner {enc : α ↪ List Bool}
    {I : α × List Bool → List Bool}
    (hI : ComputableInPolyTime I (encProd enc encBits) encBits) :
    ComputableInPolyTime (fun x : α × List Bool => isLonelyPartner I x.1 x.2)
      (encProd enc encBits) encBool := by
  unfold isLonelyPartner
  have hfst := fst enc encBits
  have hsnd := snd enc encBits
  have hII : ComputableInPolyTime (fun x : α × List Bool => I (x.1, I x))
      (encProd enc encBits) encBits := hI.comp (hfst.prod hI)
  have hne : ComputableInPolyTime (fun x : α × List Bool => decide (I x ≠ x.2))
      (encProd enc encBits) encBool :=
    (ComputableInPolyTime.bool_not.comp (decide_eq' hI hsnd)).of_enc_eq fun x => by
      by_cases h : I x = x.2 <;> simp [h]
  have heq : ComputableInPolyTime (fun x : α × List Bool => decide (I (x.1, I x) = x.2))
      (encProd enc encBits) encBool := decide_eq' hII hsnd
  exact (bool_and' hne heq).of_enc_eq fun x => by
    by_cases h1 : I x = x.2 <;> by_cases h2 : I (x.1, I x) = x.2 <;> simp [h1, h2]

/-- The involution (`Lonely`) search relation on `{0, 1} ^ (n a)`: a vertex `u` of length `n a`
is a solution if either `u = 0 ^ (n a)` has a distinct involutive partner or `u ≠ 0 ^ (n a)` is a
fixed point (or fails involution). -/
@[expose] def lonelyRel (n : α → ℕ) (I : α × List Bool → List Bool) (a : α)
    (u : List Bool) : Prop :=
  u.length = n a ∧ (isLonelyPartner I a u == decide (u = zeroVertex (n a))) = true

/-- First neighbor map on `{0, 1} ^ (n a + 1)` reducing `lonelyRel` to `leafRel`:
the `false`-layer runs `I`, and the `true`-layer runs the fixed-point-free matching `flipHead`. -/
private def lonelyToLeafN₁ (I : α × List Bool → List Bool) (p : α × List Bool) : List Bool :=
  if !p.2.headD false then
    false :: I (p.1, p.2.tail)
  else
    true :: flipHead p.2.tail

/-- Second neighbor map on `{0, 1} ^ (n a + 1)` reducing `lonelyRel` to `leafRel`:
pairs `false :: u` with `true :: u` for every `u`. -/
private def lonelyToLeafN₂ (p : α × List Bool) : List Bool :=
  (!p.2.headD false) :: p.2.tail

private theorem length_lonelyToLeafN₁ {n : α → ℕ} {I : α × List Bool → List Bool} {a : α}
    {w : List Bool}
    (hI : ∀ u, u.length = n a → (I (a, u)).length = n a) (hw : w.length = n a + 1) :
    (lonelyToLeafN₁ I (a, w)).length = n a + 1 := by
  have htail : w.tail.length = n a := by simp [hw]
  unfold lonelyToLeafN₁
  split_ifs <;> simp [htail, hI _ htail]

private theorem length_lonelyToLeafN₂ {n : α → ℕ} {a : α} {w : List Bool}
    (hw : w.length = n a + 1) :
    (lonelyToLeafN₂ (a, w)).length = n a + 1 := by
  have htail : w.tail.length = n a := by simp [hw]
  simp [lonelyToLeafN₂, htail]

/-- Any `leafRel` solution of the doubled involution graph `(lonelyToLeafN₁ I, lonelyToLeafN₂)`
has its tail solving `lonelyRel n I`. -/
private theorem lonelyRel_tail_of_leafRel {n : α → ℕ} {I : α × List Bool → List Bool} {a : α}
    {w : List Bool} (hn : 1 ≤ n a)
    (h : leafRel (fun a => n a + 1) (lonelyToLeafN₁ I) lonelyToLeafN₂ a w) :
    lonelyRel n I a w.tail := by
  obtain ⟨hwlen, hleaf⟩ := h
  rcases w with _ | ⟨b, u⟩
  · simp at hwlen
  have hulen : u.length = n a := by simpa using hwlen
  have hN₂_edge : undirectedEdge (lonelyToLeafN₁ I) lonelyToLeafN₂ a (b :: u)
      (lonelyToLeafN₂ (a, b :: u)) = true := by
    simp only [lonelyToLeafN₂, List.headD_cons, List.tail_cons, undirectedEdge, decide_eq_true_eq]
    refine ⟨?_, Or.inr trivial, Or.inr (by simp)⟩
    intro heq
    have hb := (List.cons.inj heq).1
    cases b <;> cases hb
  have hN₂_ne_N₁ : lonelyToLeafN₂ (a, b :: u) ≠ lonelyToLeafN₁ I (a, b :: u) := by
    cases b <;> simp [lonelyToLeafN₁, lonelyToLeafN₂]
  have hodd : hasOddDegree (lonelyToLeafN₁ I) lonelyToLeafN₂ a (b :: u) =
      !undirectedEdge (lonelyToLeafN₁ I) lonelyToLeafN₂ a (b :: u)
        (lonelyToLeafN₁ I (a, b :: u)) := by
    unfold hasOddDegree
    rw [hN₂_edge, decide_eq_true hN₂_ne_N₁]
    cases undirectedEdge (lonelyToLeafN₁ I) lonelyToLeafN₂ a (b :: u)
        (lonelyToLeafN₁ I (a, b :: u)) <;> rfl
  rw [hodd, show zeroVertex (n a + 1) = false :: zeroVertex (n a) from rfl] at hleaf
  cases b with
  | true =>
    have hu_ne : u ≠ [] := by
      intro hnil
      rw [hnil] at hulen
      simp at hulen
      omega
    have hN₁_edge : undirectedEdge (lonelyToLeafN₁ I) lonelyToLeafN₂ a (true :: u)
        (lonelyToLeafN₁ I (a, true :: u)) = true := by
      simp only [lonelyToLeafN₁, lonelyToLeafN₂, List.headD_cons, List.tail_cons, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, undirectedEdge, decide_eq_true_eq]
      exact ⟨fun heq => flipHead_ne_self hu_ne (List.cons.inj heq).2.symm,
        Or.inl trivial, Or.inl (by simp [flipHead_flipHead])⟩
    simp [hN₁_edge] at hleaf
  | false =>
    have hN₁_edge : undirectedEdge (lonelyToLeafN₁ I) lonelyToLeafN₂ a (false :: u)
        (lonelyToLeafN₁ I (a, false :: u)) = isLonelyPartner I a u := by
      simp only [lonelyToLeafN₁, lonelyToLeafN₂, List.headD_cons, List.tail_cons, Bool.not_false,
        ↓reduceIte, undirectedEdge, isLonelyPartner, decide_eq_decide]
      constructor
      · rintro ⟨hne, -, hback⟩
        refine ⟨fun h => hne (congrArg (List.cons false) h.symm), ?_⟩
        rcases hback with h1 | h2
        · exact (List.cons.inj h1).2
        · exact absurd (List.cons.inj h2).1 (by decide)
      · rintro ⟨hne, hinv⟩
        exact ⟨fun h => hne (List.cons.inj h).2.symm, Or.inl trivial,
          Or.inl (congrArg (List.cons false) hinv)⟩
    rw [hN₁_edge] at hleaf
    refine ⟨hulen, ?_⟩
    by_cases huz : u = zeroVertex (n a)
    · subst huz
      simpa using hleaf
    · have hne : (false :: u) ≠ (false :: zeroVertex (n a)) := fun h => huz (List.cons.inj h).2
      simpa [huz, hne] using hleaf

/-- **Finite involution principle**: on `{0, 1} ^ (n a)` with `1 ≤ n a`, every length-preserving
map `I (a, ·)` has a `lonelyRel` witness. -/
theorem exists_lonely {n : α → ℕ} {I : α × List Bool → List Bool} {a : α}
    (hn : 1 ≤ n a) (hI : ∀ u, u.length = n a → (I (a, u)).length = n a) :
    ∃ u, lonelyRel n I a u := by
  obtain ⟨w, hw⟩ := exists_leaf (n := fun a => n a + 1) (N₁ := lonelyToLeafN₁ I)
    (N₂ := lonelyToLeafN₂) (a := a)
    (fun _ hu => length_lonelyToLeafN₁ hI hu)
    (fun _ hu => length_lonelyToLeafN₂ hu)
  exact ⟨w.tail, lonelyRel_tail_of_leafRel hn hw⟩

/-- `lonelyRel` is total whenever the dimension is positive and `I` preserves bit-width. -/
theorem isTotalSearch_lonelyRel {n : α → ℕ} {I : α × List Bool → List Bool}
    (hn : ∀ a, 1 ≤ n a) (hI : PreservesWidth n I) : IsTotalSearch (lonelyRel n I) :=
  fun a => exists_lonely (hn a) (hI a)

/-- A uniform polynomial-time involution family defines an `FNP` relation. -/
theorem lonelyRel_mem_FNP {enc : α ↪ List Bool} {n : α → ℕ} {I : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hI : ComputableInPolyTime I (encProd enc encBits) encBits) :
    lonelyRel n I ∈ FNP enc := by
  obtain ⟨p, hp⟩ := (polyBounded hn).exists_polynomial
  refine ⟨⟨p, fun a u h => h.1 ▸ hp a⟩,
    fun x => decide (x.2.length = n x.1) &&
      (isLonelyPartner I x.1 x.2 == decide (x.2 = zeroVertex (n x.1))),
    ?_, fun a u => ?_⟩
  · have hlen : ComputableInPolyTime (fun x : α × List Bool => decide (x.2.length = n x.1))
        (encProd enc encBits) encBool :=
      decide_eq' (length_bits.comp (snd enc encBits)) (hn.comp (fst enc encBits))
    have hlp := computableInPolyTime_isLonelyPartner hI
    have hz : ComputableInPolyTime (fun x : α × List Bool => decide (x.2 = zeroVertex (n x.1)))
        (encProd enc encBits) encBool :=
      decide_eq' (snd enc encBits)
        (computableInPolyTime_zeroVertex_comp (hn.comp (fst enc encBits)))
    exact bool_and' hlen ((decide_eq' hlp hz).of_enc_eq fun x => by
      cases isLonelyPartner I x.1 x.2 <;> cases decide (x.2 = zeroVertex (n x.1)) <;> rfl)
  · simp [lonelyRel]

/-- A uniform polynomial-time involution family on positive-dimensional cubes is in `TFNP`. -/
theorem lonelyRel_mem_TFNP {enc : α ↪ List Bool} {n : α → ℕ} {I : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hI : ComputableInPolyTime I (encProd enc encBits) encBits)
    (hpos : ∀ a, 1 ≤ n a) (hI_len : PreservesWidth n I) : lonelyRel n I ∈ TFNP enc :=
  ⟨lonelyRel_mem_FNP hn hI, isTotalSearch_lonelyRel hpos hI_len⟩

/-- Every uniform polynomial-time positive-dimensional involution family search-reduces to a
uniform polynomial-time `leafRel` family. -/
theorem lonelyRel_searchReducible_leafRel {enc : α ↪ List Bool} {n : α → ℕ}
    {I : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hI : ComputableInPolyTime I (encProd enc encBits) encBits)
    (hpos : ∀ a, 1 ≤ n a) (hI_len : PreservesWidth n I) :
    ∃ (m : α → ℕ) (N₁ N₂ : α × List Bool → List Bool),
      ComputableInPolyTime m enc encUnary ∧
      ComputableInPolyTime N₁ (encProd enc encBits) encBits ∧
      ComputableInPolyTime N₂ (encProd enc encBits) encBits ∧
      PreservesWidth m N₁ ∧ PreservesWidth m N₂ ∧
      SearchReducible enc enc (lonelyRel n I) (leafRel m N₁ N₂) := by
  have hn' : ComputableInPolyTime (fun a => n a + 1) enc encUnary := by fun_prop
  have hN₁ : ComputableInPolyTime (lonelyToLeafN₁ I) (encProd enc encBits) encBits := by
    unfold lonelyToLeafN₁
    have hc : ComputableInPolyTime (fun p : α × List Bool => !p.2.headD false)
        (encProd enc encBits) encBool := by fun_prop
    have hyes : ComputableInPolyTime (fun p : α × List Bool => false :: I (p.1, p.2.tail))
        (encProd enc encBits) encBits := by fun_prop
    have hno : ComputableInPolyTime (fun p : α × List Bool => true :: flipHead p.2.tail)
        (encProd enc encBits) encBits :=
      bitsCons (const true) (computableInPolyTime_flipHead (bitsTail.comp (snd enc encBits)))
    exact hc.ite hyes hno
  have hN₂ : ComputableInPolyTime (lonelyToLeafN₂ (α := α)) (encProd enc encBits) encBits := by
    unfold lonelyToLeafN₂
    fun_prop
  refine ⟨fun a => n a + 1, lonelyToLeafN₁ I, lonelyToLeafN₂, hn', hN₁, hN₂,
    fun a _ hw => length_lonelyToLeafN₁ (hI_len a) hw, fun _ _ hw => length_lonelyToLeafN₂ hw, ?_⟩
  exact .of_isTotalSearch
    (isTotalSearch_leafRel
      (fun a _ hw => length_lonelyToLeafN₁ (hI_len a) hw)
      (fun _ _ hw => length_lonelyToLeafN₂ hw))
    ComputableInPolyTime.id' (g := fun p => p.2.tail)
    (ComputableInPolyTime.bitsTail.comp (.snd enc encBits))
    fun a _ hw => lonelyRel_tail_of_leafRel (hpos a) hw

/-- Every uniform polynomial-time positive-dimensional involution family is in `PPA`. -/
theorem lonelyRel_mem_PPA {enc : α ↪ List Bool} {n : α → ℕ} {I : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hI : ComputableInPolyTime I (encProd enc encBits) encBits)
    (hpos : ∀ a, 1 ≤ n a) (hI_len : PreservesWidth n I) : lonelyRel n I ∈ PPA enc := by
  obtain ⟨m, N₁, N₂, hm, hN₁, hN₂, hN₁_len, hN₂_len, hred⟩ :=
    lonelyRel_searchReducible_leafRel hn hI hpos hI_len
  exact mem_PPA.mpr ⟨lonelyRel_mem_FNP hn hI, m, N₁, N₂, hm, hN₁, hN₂, hN₁_len, hN₂_len, hred⟩

/-! #### Converse reduction: `Leaf` to `Lonely` via dart pairing -/

/-- Dart involution on pairs `(u, v)` of `n`-bit vertices of an undirected degree-`≤ 2` graph:
diagonal pairs `(u, u)` flip their leading bit, non-edge pairs `(u, v)` swap to `(v, u)`, and
each directed edge `(u, v)` pairs with the other incident edge `(u, w)` at `u` when `deg(u) = 2`
or fixes `(u, v)` when `deg(u) = 1`. -/
private def leafDartInv (N₁ N₂ : α × List Bool → List Bool) (a : α) (u v : List Bool) :
    List Bool × List Bool :=
  if u = v then
    (flipHead u, flipHead u)
  else if !undirectedEdge N₁ N₂ a u v then
    (v, u)
  else
    let w := if N₁ (a, u) = v then N₂ (a, u) else N₁ (a, u)
    if undirectedEdge N₁ N₂ a u w && decide (w ≠ v) then (u, w) else (u, v)

/-- The unique incident neighbor of an odd-degree vertex `u` in `(N₁, N₂)`. -/
private def uniqueNeighbor (N₁ N₂ : α × List Bool → List Bool) (a : α)
    (u : List Bool) : List Bool :=
  if undirectedEdge N₁ N₂ a u (N₁ (a, u)) then N₁ (a, u) else N₂ (a, u)

/-- Transposition swapping two fixed bit strings `x` and `y`. -/
private def swapBits (x y z : List Bool) : List Bool :=
  if z = x then y else if z = y then x else z

private theorem swapBits_invol (x y z : List Bool) : swapBits x y (swapBits x y z) = z := by
  unfold swapBits
  by_cases hzx : z = x
  · subst hzx
    by_cases hxy : y = z
    · simp [hxy]
    · simp [hxy]
  · by_cases hzy : z = y
    · subst hzy
      simp [hzx]
    · simp [hzx, hzy]

private theorem swapBits_left (x y : List Bool) : swapBits x y x = y := by
  simp [swapBits]

private theorem swapBits_right (x y : List Bool) : swapBits x y y = x := by
  unfold swapBits
  by_cases h : y = x <;> simp [h]

private theorem length_swapBits {k : ℕ} {x y z : List Bool}
    (hx : x.length = k) (hy : y.length = k) (hz : z.length = k) :
    (swapBits x y z).length = k := by
  unfold swapBits
  split_ifs <;> assumption

private theorem uniqueNeighbor_spec {N₁ N₂ : α × List Bool → List Bool} {a : α} {u : List Bool}
    (hodd : hasOddDegree N₁ N₂ a u = true) :
    undirectedEdge N₁ N₂ a u (uniqueNeighbor N₁ N₂ a u) = true ∧
      ∀ v, undirectedEdge N₁ N₂ a u v = true → v = uniqueNeighbor N₁ N₂ a u := by
  unfold hasOddDegree at hodd
  unfold uniqueNeighbor
  cases h1 : undirectedEdge N₁ N₂ a u (N₁ (a, u))
  · simp only [h1, Bool.false_bne, Bool.and_eq_true, decide_eq_true_eq] at hodd
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hodd.1, fun v hv => ?_⟩
    rcases eq_or_eq_of_undirectedEdge hv with rfl | rfl
    · simp [h1] at hv
    · rfl
  · simp only [h1, Bool.true_bne, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, not_not] at hodd
    simp only [↓reduceIte]
    refine ⟨h1, fun v hv => ?_⟩
    rcases eq_or_eq_of_undirectedEdge hv with rfl | rfl
    · rfl
    · rcases hodd with h2 | heq
      · simp [h2] at hv
      · exact heq

private theorem leafDartInv_invol {N₁ N₂ : α × List Bool → List Bool} {a : α}
    {u v : List Bool} :
    let r := leafDartInv N₁ N₂ a u v
    leafDartInv N₁ N₂ a r.1 r.2 = (u, v) := by
  dsimp only
  unfold leafDartInv
  by_cases huv : u = v
  · subst huv
    simp [flipHead_flipHead]
  · simp only [huv, ↓reduceIte]
    cases he : undirectedEdge N₁ N₂ a u v
    · simp only [Bool.not_false, ↓reduceIte]
      have hne : v ≠ u := Ne.symm huv
      have he' : undirectedEdge N₁ N₂ a v u = false := by
        rw [undirectedEdge_comm, he]
      simp [hne, he']
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set w := if N₁ (a, u) = v then N₂ (a, u) else N₁ (a, u) with hw_def
      by_cases hcond : (undirectedEdge N₁ N₂ a u w && decide (w ≠ v)) = true
      · simp only [hcond, ↓reduceIte]
        have hcond' := hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
        obtain ⟨huw, hwv⟩ := hcond'
        have hunew : u ≠ w := fun h => by
          rw [← h] at huw
          simp at huw
        have hw' : (if N₁ (a, u) = w then N₂ (a, u) else N₁ (a, u)) = v := by
          rcases eq_or_eq_of_undirectedEdge he with hv1 | hv2
          · have hne1 : N₁ (a, u) ≠ w := fun h => hwv (hv1 ▸ h.symm)
            simp [hne1, hv1]
          · by_cases h12 : N₁ (a, u) = N₂ (a, u)
            · have : w = v := by simp [hw_def, hv2, h12]
              exact (hwv this).elim
            · have hw_eq : w = N₁ (a, u) := by simp [hw_def, hv2, h12]
              simp [hw_eq, hv2]
        simp only [hunew, ↓reduceIte, huw, Bool.not_true, Bool.false_eq_true]
        rw [hw']
        simp [he, hwv.symm]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, huv, he, Bool.not_true]
        simp only [← hw_def, hcond, Bool.false_eq_true, ↓reduceIte]

private theorem leafDartInv_fixed_iff {N₁ N₂ : α × List Bool → List Bool} {a : α}
    {u v : List Bool} (hu : u ≠ []) :
    leafDartInv N₁ N₂ a u v = (u, v) ↔
      undirectedEdge N₁ N₂ a u v = true ∧ hasOddDegree N₁ N₂ a u = true := by
  unfold leafDartInv
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, Prod.mk.injEq, and_self, undirectedEdge_self, Bool.false_eq_true,
      false_and, iff_false]
    exact flipHead_ne_self hu
  · simp only [huv, ↓reduceIte]
    cases he : undirectedEdge N₁ N₂ a u v
    · simp only [Bool.not_false, ↓reduceIte, Prod.mk.injEq, Bool.false_eq_true, false_and,
        iff_false]
      exact fun h => huv h.2
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      set w := if N₁ (a, u) = v then N₂ (a, u) else N₁ (a, u) with hw_def
      have hlhs : (if (undirectedEdge N₁ N₂ a u w && decide (w ≠ v)) = true then (u, w)
            else (u, v)) = (u, v) ↔
          (undirectedEdge N₁ N₂ a u w && decide (w ≠ v)) = false := by
        cases hc : undirectedEdge N₁ N₂ a u w && decide (w ≠ v)
        · simp
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp [hc.2]
      rw [hlhs]
      unfold hasOddDegree
      rcases eq_or_eq_of_undirectedEdge he with rfl | rfl
      · have hw_eq : w = N₂ (a, u) := by simp [hw_def]
        rw [hw_eq, he]
        cases undirectedEdge N₁ N₂ a u (N₂ (a, u)) && decide (N₂ (a, u) ≠ N₁ (a, u)) <;> simp
      · by_cases h12 : N₁ (a, u) = N₂ (a, u)
        · rw [h12] at hw_def ⊢
          have hw_eq : w = N₂ (a, u) := by simp [hw_def]
          rw [hw_eq, he]
          simp
        · have hw_eq : w = N₁ (a, u) := by simp [hw_def, h12]
          have h21 : N₂ (a, u) ≠ N₁ (a, u) := Ne.symm h12
          rw [hw_eq, he]
          simp [h12, h21]

private theorem length_leafDartInv {n : α → ℕ} {N₁ N₂ : α × List Bool → List Bool} {a : α}
    (hN₁ : ∀ u, u.length = n a → (N₁ (a, u)).length = n a)
    (hN₂ : ∀ u, u.length = n a → (N₂ (a, u)).length = n a)
    {u v : List Bool} (hu : u.length = n a) (hv : v.length = n a) :
    (leafDartInv N₁ N₂ a u v).1.length = n a ∧ (leafDartInv N₁ N₂ a u v).2.length = n a := by
  unfold leafDartInv
  by_cases h1 : u = v
  · rw [ite_eq_left h1]
    exact ⟨by simp [hu], by simp [hu]⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (!undirectedEdge N₁ N₂ a u v) = true
    · rw [ite_eq_left h2]
      exact ⟨hv, hu⟩
    · rw [ite_eq_right h2]
      set w := if N₁ (a, u) = v then N₂ (a, u) else N₁ (a, u)
      have hw_len : w.length = n a := by
        unfold w
        split_ifs
        · exact hN₂ u hu
        · exact hN₁ u hu
      change (if (undirectedEdge N₁ N₂ a u w && decide (w ≠ v)) = true
          then (u, w) else (u, v)).1.length = n a ∧
        (if (undirectedEdge N₁ N₂ a u w && decide (w ≠ v)) = true
          then (u, w) else (u, v)).2.length = n a
      split_ifs
      · exact ⟨hu, hw_len⟩
      · exact ⟨hu, hv⟩

/-- Bit-width of the involution instance reducing `leafRel n N₁ N₂` to `lonelyRel`. -/
private def leafToLonelyWidth (n : α → ℕ) (a : α) : ℕ :=
  if n a = 0 then 1 else 2 * n a

/-- Involution map on `{0, 1} ^ (leafToLonelyWidth n a)` reducing `leafRel n N₁ N₂` to
`lonelyRel`. When `n a ≥ 1` and `0 ^ (n a)` has odd degree with unique neighbor `v₀`, this is the
dart involution conjugated by the transposition swapping `0 ^ (2 * n a)` with `0 ^ (n a) ++ v₀`. -/
private def leafToLonelyMap (n : α → ℕ) (N₁ N₂ : α × List Bool → List Bool)
    (p : α × List Bool) :
    List Bool :=
  let a := p.1
  let w := p.2
  let k := n a
  let z := zeroVertex k
  if decide (k = 0) || !hasOddDegree N₁ N₂ a z then
    w
  else
    let p₀ := z ++ z
    let p₁ := z ++ uniqueNeighbor N₁ N₂ a z
    let s := swapBits p₀ p₁ w
    let r := leafDartInv N₁ N₂ a (s.take k) (s.drop k)
    swapBits p₀ p₁ (r.1 ++ r.2)

/-- Solution recovery map for reducing `leafRel n N₁ N₂` to `lonelyRel`. -/
private def leafFromLonelyWitness (n : α → ℕ) (N₁ N₂ : α × List Bool → List Bool)
    (p : α × List Bool) :
    List Bool :=
  let a := p.1
  let w := p.2
  let k := n a
  let z := zeroVertex k
  if decide (k = 0) || !hasOddDegree N₁ N₂ a z then
    z
  else
    let p₀ := z ++ z
    let p₁ := z ++ uniqueNeighbor N₁ N₂ a z
    (swapBits p₀ p₁ w).take k

private theorem length_leafToLonelyMap {n : α → ℕ} {N₁ N₂ : α × List Bool → List Bool} {a : α}
    (hN₁ : ∀ u, u.length = n a → (N₁ (a, u)).length = n a)
    (hN₂ : ∀ u, u.length = n a → (N₂ (a, u)).length = n a)
    {w : List Bool} (hw : w.length = leafToLonelyWidth n a) :
    (leafToLonelyMap n N₁ N₂ (a, w)).length = leafToLonelyWidth n a := by
  unfold leafToLonelyMap
  dsimp only
  split_ifs with htriv
  · exact hw
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or,
      Bool.not_eq_false] at htriv
    obtain ⟨hk0, hodd⟩ := htriv
    have hwidth : leafToLonelyWidth n a = 2 * n a := by simp [leafToLonelyWidth, hk0]
    rw [hwidth] at hw ⊢
    have hv₀_len : (uniqueNeighbor N₁ N₂ a (zeroVertex (n a))).length = n a := by
      unfold uniqueNeighbor
      split_ifs
      · exact hN₁ _ (length_zeroVertex _)
      · exact hN₂ _ (length_zeroVertex _)
    have hp₀_len : (zeroVertex (n a) ++ zeroVertex (n a)).length = 2 * n a := by
      simp [Nat.two_mul]
    have hp₁_len : (zeroVertex (n a) ++ uniqueNeighbor N₁ N₂ a (zeroVertex (n a))).length =
        2 * n a := by
      simp [hv₀_len, Nat.two_mul]
    have hs_len : (swapBits (zeroVertex (n a) ++ zeroVertex (n a))
        (zeroVertex (n a) ++ uniqueNeighbor N₁ N₂ a (zeroVertex (n a))) w).length = 2 * n a :=
      length_swapBits hp₀_len hp₁_len hw
    have ht_len : ((swapBits (zeroVertex (n a) ++ zeroVertex (n a))
        (zeroVertex (n a) ++ uniqueNeighbor N₁ N₂ a (zeroVertex (n a))) w).take (n a)).length =
        n a := by
      simp only [List.length_take, hs_len]; omega
    have hd_len : ((swapBits (zeroVertex (n a) ++ zeroVertex (n a))
        (zeroVertex (n a) ++ uniqueNeighbor N₁ N₂ a (zeroVertex (n a))) w).drop (n a)).length =
        n a := by
      simp only [List.length_drop, hs_len]; omega
    have hr := length_leafDartInv hN₁ hN₂ ht_len hd_len
    exact length_swapBits hp₀_len hp₁_len (by simp [hr.1, hr.2, Nat.two_mul])

/-- In the nontrivial case (`n a ≠ 0` and `0 ^ (n a)` of odd degree), `leafToLonelyMap` is a true
involution on `{0, 1} ^ (2 * n a)` fixing `0 ^ (2 * n a)`. -/
private theorem leafToLonelyMap_invol_and_zero {n : α → ℕ} {N₁ N₂ : α × List Bool → List Bool}
    {a : α} (hN₁ : ∀ u, u.length = n a → (N₁ (a, u)).length = n a)
    (hN₂ : ∀ u, u.length = n a → (N₂ (a, u)).length = n a) (hk0 : n a ≠ 0)
    (hodd_z : hasOddDegree N₁ N₂ a (zeroVertex (n a)) = true) :
    (∀ x, x.length = 2 * n a →
      leafToLonelyMap n N₁ N₂ (a, leafToLonelyMap n N₁ N₂ (a, x)) = x) ∧
    leafToLonelyMap n N₁ N₂ (a, zeroVertex (n a) ++ zeroVertex (n a)) =
      zeroVertex (n a) ++ zeroVertex (n a) := by
  set z := zeroVertex (n a)
  set v₀ := uniqueNeighbor N₁ N₂ a z
  set p₀ := z ++ z
  set p₁ := z ++ v₀
  have hv₀_len : v₀.length = n a := by
    unfold v₀ uniqueNeighbor; split_ifs <;> [exact hN₁ _ (length_zeroVertex _);
      exact hN₂ _ (length_zeroVertex _)]
  have hp₀_len : p₀.length = 2 * n a := by simp [p₀, z, Nat.two_mul]
  have hp₁_len : p₁.length = 2 * n a := by simp [p₁, z, hv₀_len, Nat.two_mul]
  have htriv : (decide (n a = 0) || !hasOddDegree N₁ N₂ a z) = false := by simp [hk0, hodd_z]
  have hmap (x : List Bool) : leafToLonelyMap n N₁ N₂ (a, x) =
      let s := swapBits p₀ p₁ x
      let r := leafDartInv N₁ N₂ a (s.take (n a)) (s.drop (n a))
      swapBits p₀ p₁ (r.1 ++ r.2) := by
    unfold leafToLonelyMap; simp only [htriv, Bool.false_eq_true, ↓reduceIte, z, v₀, p₀, p₁]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [hmap, hmap]; dsimp only; rw [swapBits_invol]
    set s := swapBits p₀ p₁ x
    have hs : s.length = 2 * n a := length_swapBits hp₀_len hp₁_len hx
    have ht : (s.take (n a)).length = n a := by simp only [List.length_take, hs]; omega
    have hd : (s.drop (n a)).length = n a := by simp only [List.length_drop, hs]; omega
    have hr := length_leafDartInv hN₁ hN₂ ht hd
    rw [List.take_left' hr.1, List.drop_left' hr.1]
    have hinv := leafDartInv_invol (N₁ := N₁) (N₂ := N₂) (a := a)
      (u := s.take (n a)) (v := s.drop (n a))
    dsimp only at hinv
    rw [hinv, List.take_append_drop, swapBits_invol]
  · have hz_ne : z ≠ [] := fun hnil => hk0 (by simpa [z, hnil] using (length_zeroVertex (n a)).symm)
    rw [hmap]; dsimp only
    rw [swapBits_left, List.take_left' (length_zeroVertex (n a)),
      List.drop_left' (length_zeroVertex (n a)),
      (leafDartInv_fixed_iff hz_ne).2 ⟨(uniqueNeighbor_spec hodd_z).1, hodd_z⟩]
    exact swapBits_right p₀ p₁

/-- Soundness of the dart-involution reduction from `leafRel` to `lonelyRel`. -/
private theorem leafRel_of_lonelyRel {n : α → ℕ} {N₁ N₂ : α × List Bool → List Bool} {a : α}
    (hN₁ : ∀ u, u.length = n a → (N₁ (a, u)).length = n a)
    (hN₂ : ∀ u, u.length = n a → (N₂ (a, u)).length = n a) {w : List Bool}
    (hw : lonelyRel (leafToLonelyWidth n) (leafToLonelyMap n N₁ N₂) a w) :
    leafRel n N₁ N₂ a (leafFromLonelyWitness n N₁ N₂ (a, w)) := by
  dsimp only [leafFromLonelyWitness]
  set z := zeroVertex (n a)
  by_cases htriv : (decide (n a = 0) || !hasOddDegree N₁ N₂ a z) = true
  · simp only [htriv, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htriv
    rcases htriv with hk0 | heven
    · have hz_nil : z = [] := by simp [z, zeroVertex, hk0]
      have h1 : N₁ (a, z) = z :=
        List.eq_nil_of_length_eq_zero (by rw [hN₁ z (length_zeroVertex _), hk0]) ▸ hz_nil.symm
      have h2 : N₂ (a, z) = z :=
        List.eq_nil_of_length_eq_zero (by rw [hN₂ z (length_zeroVertex _), hk0]) ▸ hz_nil.symm
      exact ⟨length_zeroVertex _, by simp [z, hasOddDegree, h1, h2]⟩
    · exact ⟨length_zeroVertex _, by simp [z, heven]⟩
  · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or,
      Bool.not_eq_false] at htriv
    obtain ⟨hk0, hodd_z⟩ := htriv
    obtain ⟨hmap_invol, hmap_p₀⟩ := leafToLonelyMap_invol_and_zero hN₁ hN₂ hk0 hodd_z
    set v₀ := uniqueNeighbor N₁ N₂ a z
    set p₀ := z ++ z
    set p₁ := z ++ v₀
    have hv₀_len : v₀.length = n a := by
      unfold v₀ uniqueNeighbor
      split_ifs
      · exact hN₁ _ (length_zeroVertex _)
      · exact hN₂ _ (length_zeroVertex _)
    have hp₀_eq : p₀ = zeroVertex (2 * n a) := by
      simp only [p₀, z, zeroVertex, Nat.two_mul, List.replicate_append_replicate]
    obtain ⟨hwlen, hlon⟩ := hw
    rw [show leafToLonelyWidth n a = 2 * n a by simp [leafToLonelyWidth, hk0]] at hwlen hlon
    rw [← hp₀_eq] at hlon
    have hw_ne_p₀ : w ≠ p₀ := by
      rintro rfl
      simp [isLonelyPartner, hmap_p₀] at hlon
    have hw_fix : leafToLonelyMap n N₁ N₂ (a, w) = w := by
      have hnp : isLonelyPartner (leafToLonelyMap n N₁ N₂) a w = false := by
        simpa [hw_ne_p₀] using hlon
      simp only [isLonelyPartner, decide_eq_false_iff_not, not_and_or, not_not] at hnp
      exact hnp.resolve_right (not_not.mpr (hmap_invol w hwlen))
    set s := swapBits p₀ p₁ w
    set u := s.take (n a)
    set v := s.drop (n a)
    have hs_len : s.length = 2 * n a :=
      length_swapBits (by simp [hp₀_eq]) (by simp [p₁, z, hv₀_len, Nat.two_mul]) hwlen
    have hu_len : u.length = n a := by
      rw [List.length_take, hs_len]
      omega
    have hv_len : v.length = n a := by
      rw [List.length_drop, hs_len]
      omega
    have htf : (decide (n a = 0) || !hasOddDegree N₁ N₂ a z) = false := by simp [hk0, hodd_z]
    have hr_eq : (leafDartInv N₁ N₂ a u v).1 ++ (leafDartInv N₁ N₂ a u v).2 = s := by
      have h1 : swapBits p₀ p₁
          ((leafDartInv N₁ N₂ a u v).1 ++ (leafDartInv N₁ N₂ a u v).2) = w := by
        simpa only [leafToLonelyMap, htf, Bool.false_eq_true, ↓reduceIte, z, v₀, p₀, p₁,
          s, u, v] using hw_fix
      simpa only [swapBits_invol] using congrArg (swapBits p₀ p₁) h1
    have hr_len := length_leafDartInv hN₁ hN₂ hu_len hv_len
    have hr_pair : leafDartInv N₁ N₂ a u v = (u, v) := Prod.ext
      (by simpa only [List.take_left' hr_len.1] using congrArg (List.take (n a)) hr_eq)
      (by simpa only [List.drop_left' hr_len.1] using congrArg (List.drop (n a)) hr_eq)
    have hu_ne : u ≠ [] := fun h => hk0 (by simpa [h] using hu_len.symm)
    obtain ⟨huv_edge, hu_odd⟩ := (leafDartInv_fixed_iff hu_ne).1 hr_pair
    have hu_ne_z : u ≠ z := fun huz => hw_ne_p₀ <| by
      have hs_eq : s = p₁ := by
        rw [← List.take_append_drop (n a) s, show s.take (n a) = u from rfl,
          show s.drop (n a) = v from rfl, huz, (uniqueNeighbor_spec hodd_z).2 v (huz ▸ huv_edge)]
      simpa only [s, swapBits_invol, swapBits_right] using congrArg (swapBits p₀ p₁) hs_eq
    exact ⟨hu_len, by simp [z, hu_odd, hu_ne_z]⟩

private theorem computableInPolyTime_swapBits {enc : α ↪ List Bool}
    {x y z : α → List Bool}
    (hx : ComputableInPolyTime x enc encBits)
    (hy : ComputableInPolyTime y enc encBits)
    (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime (fun a => swapBits (x a) (y a) (z a)) enc encBits := by
  unfold swapBits
  exact (decide_eq' hz hx).ite_decide hy ((decide_eq' hz hy).ite_decide hx hz)

private theorem computableInPolyTime_uniqueNeighbor {enc : α ↪ List Bool}
    {N₁ N₂ : α × List Bool → List Bool} {u : α → List Bool}
    (hN₁ : ComputableInPolyTime N₁ (encProd enc encBits) encBits)
    (hN₂ : ComputableInPolyTime N₂ (encProd enc encBits) encBits)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => uniqueNeighbor N₁ N₂ a (u a)) enc encBits := by
  unfold uniqueNeighbor
  have h1 : ComputableInPolyTime (fun a => N₁ (a, u a)) enc encBits := hN₁.comp (id'.prod hu)
  have h2 : ComputableInPolyTime (fun a => N₂ (a, u a)) enc encBits := hN₂.comp (id'.prod hu)
  have hc : ComputableInPolyTime
      (fun a => undirectedEdge N₁ N₂ a (u a) (N₁ (a, u a))) enc encBool :=
    (computableInPolyTime_undirectedEdge hN₁ hN₂ (snd enc encBits) hN₁).comp (id'.prod hu)
  exact hc.ite h1 h2

private theorem computableInPolyTime_undirectedEdge_comp {enc : α ↪ List Bool}
    {N₁ N₂ : α × List Bool → List Bool} {u v : α → List Bool}
    (hN₁ : ComputableInPolyTime N₁ (encProd enc encBits) encBits)
    (hN₂ : ComputableInPolyTime N₂ (encProd enc encBits) encBits)
    (hu : ComputableInPolyTime u enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a => undirectedEdge N₁ N₂ a (u a) (v a)) enc encBool := by
  unfold undirectedEdge
  have hne : ComputableInPolyTime (fun a => decide (u a ≠ v a)) enc encBool :=
    (bool_not.comp (decide_eq' hu hv)).of_enc_eq fun a => by
      dsimp only [Function.comp_apply]
      by_cases h : u a = v a <;> simp [h]
  have hhasNbr : ∀ {p q : α → List Bool},
      ComputableInPolyTime p enc encBits → ComputableInPolyTime q enc encBits →
      ComputableInPolyTime (fun a => decide (N₁ (a, p a) = q a ∨ N₂ (a, p a) = q a))
        enc encBool := fun {p q} hp hq =>
    (bool_or' (decide_eq' (hN₁.comp (id'.prod hp)) hq)
      (decide_eq' (hN₂.comp (id'.prod hp)) hq)).of_enc_eq fun a => by
        by_cases h1 : N₁ (a, p a) = q a <;> by_cases h2 : N₂ (a, p a) = q a <;> simp [h1, h2]
  exact (bool_and' hne (bool_and' (hhasNbr hu hv) (hhasNbr hv hu))).of_enc_eq fun a => by
    by_cases h1 : u a ≠ v a <;>
      by_cases h2 : N₁ (a, u a) = v a ∨ N₂ (a, u a) = v a <;>
      by_cases h3 : N₁ (a, v a) = u a ∨ N₂ (a, v a) = u a <;>
      simp [h1, h2, h3]

private theorem computableInPolyTime_leafDartInv {enc : α ↪ List Bool}
    {N₁ N₂ : α × List Bool → List Bool} {u v : α → List Bool}
    (hN₁ : ComputableInPolyTime N₁ (encProd enc encBits) encBits)
    (hN₂ : ComputableInPolyTime N₂ (encProd enc encBits) encBits)
    (hu : ComputableInPolyTime u enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a => leafDartInv N₁ N₂ a (u a) (v a)) enc
      (encProd encBits encBits) := by
  unfold leafDartInv
  have hflip : ComputableInPolyTime (fun a => flipHead (u a)) enc encBits :=
    computableInPolyTime_flipHead hu
  have hedge_uv := computableInPolyTime_undirectedEdge_comp hN₁ hN₂ hu hv
  have h1u : ComputableInPolyTime (fun a => N₁ (a, u a)) enc encBits := hN₁.comp (id'.prod hu)
  have h2u : ComputableInPolyTime (fun a => N₂ (a, u a)) enc encBits := hN₂.comp (id'.prod hu)
  have hw : ComputableInPolyTime
      (fun a => if N₁ (a, u a) = v a then N₂ (a, u a) else N₁ (a, u a)) enc encBits :=
    (decide_eq' h1u hv).ite_decide h2u h1u
  have hedge_uw := computableInPolyTime_undirectedEdge_comp hN₁ hN₂ hu hw
  have hwv_ne : ComputableInPolyTime
      (fun a => decide ((if N₁ (a, u a) = v a then N₂ (a, u a) else N₁ (a, u a)) ≠ v a))
      enc encBool :=
    (bool_not.comp (decide_eq' hw hv)).of_enc_eq fun a => by
      dsimp only [Function.comp_apply]
      generalize (if N₁ (a, u a) = v a then N₂ (a, u a) else N₁ (a, u a)) = wa
      generalize v a = va
      by_cases h : wa = va <;> simp [h]
  exact (decide_eq' hu hv).ite_decide (hflip.prod hflip)
    ((bool_not.comp hedge_uv).ite (hv.prod hu)
      ((bool_and' hedge_uw hwv_ne).ite (hu.prod hw) (hu.prod hv)))

/-- Every uniform polynomial-time `leafRel` family search-reduces to a uniform polynomial-time
positive-dimensional `lonelyRel` family. -/
theorem leafRel_searchReducible_lonelyRel {enc : α ↪ List Bool} {n : α → ℕ}
    {N₁ N₂ : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hN₁ : ComputableInPolyTime N₁ (encProd enc encBits) encBits)
    (hN₂ : ComputableInPolyTime N₂ (encProd enc encBits) encBits)
    (hN₁_len : PreservesWidth n N₁) (hN₂_len : PreservesWidth n N₂) :
    ∃ (m : α → ℕ) (I : α × List Bool → List Bool),
      ComputableInPolyTime m enc encUnary ∧
      ComputableInPolyTime I (encProd enc encBits) encBits ∧
      (∀ a, 1 ≤ m a) ∧ PreservesWidth m I ∧
      SearchReducible enc enc (leafRel n N₁ N₂) (lonelyRel m I) := by
  have hwidth_pt : ComputableInPolyTime (leafToLonelyWidth n) enc encUnary := by
    unfold leafToLonelyWidth
    exact (decide_eq' hn (const 0)).ite_decide (const 1) (unary_mul' (const 2) hn)
  have hpos : ∀ a, 1 ≤ leafToLonelyWidth n a := fun a => by
    unfold leafToLonelyWidth; split_ifs <;> omega
  have hlen : PreservesWidth (leafToLonelyWidth n) (leafToLonelyMap n N₁ N₂) :=
    fun a _ hw => length_leafToLonelyMap (hN₁_len a) (hN₂_len a) hw
  have hfst := fst enc encBits
  have hsnd := snd enc encBits
  have hk : ComputableInPolyTime (fun p : α × List Bool => n p.1) (encProd enc encBits) encUnary :=
    hn.comp hfst
  have hz : ComputableInPolyTime (fun p : α × List Bool => zeroVertex (n p.1))
      (encProd enc encBits) encBits := computableInPolyTime_zeroVertex_comp hk
  have hodd_z : ComputableInPolyTime
      (fun p : α × List Bool => hasOddDegree N₁ N₂ p.1 (zeroVertex (n p.1)))
      (encProd enc encBits) encBool :=
    (computableInPolyTime_hasOddDegree hN₁ hN₂).comp (hfst.prod hz)
  have hcond : ComputableInPolyTime
      (fun p : α × List Bool => decide (n p.1 = 0) || !hasOddDegree N₁ N₂ p.1 (zeroVertex (n p.1)))
      (encProd enc encBits) encBool :=
    bool_or' (decide_eq' hk (const 0)) (bool_not.comp hodd_z)
  have hp₀ : ComputableInPolyTime
      (fun p : α × List Bool => zeroVertex (n p.1) ++ zeroVertex (n p.1))
      (encProd enc encBits) encBits := bitsAppend hz hz
  have hv₀ : ComputableInPolyTime
      (fun p : α × List Bool => uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1)))
      (encProd enc encBits) encBits :=
    (computableInPolyTime_uniqueNeighbor hN₁ hN₂
      (computableInPolyTime_zeroVertex_comp hn)).comp hfst
  have hp₁ : ComputableInPolyTime
      (fun p : α × List Bool =>
        zeroVertex (n p.1) ++ uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1)))
      (encProd enc encBits) encBits := bitsAppend hz hv₀
  have hswap : ComputableInPolyTime
      (fun p : α × List Bool =>
        swapBits (zeroVertex (n p.1) ++ zeroVertex (n p.1))
          (zeroVertex (n p.1) ++ uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1))) p.2)
      (encProd enc encBits) encBits := computableInPolyTime_swapBits hp₀ hp₁ hsnd
  have htake : ComputableInPolyTime (fun p : α × List Bool =>
      (swapBits (zeroVertex (n p.1) ++ zeroVertex (n p.1))
        (zeroVertex (n p.1) ++ uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1))) p.2).take (n p.1))
      (encProd enc encBits) encBits := by fun_prop
  have hdrop : ComputableInPolyTime (fun p : α × List Bool =>
      (swapBits (zeroVertex (n p.1) ++ zeroVertex (n p.1))
        (zeroVertex (n p.1) ++ uniqueNeighbor N₁ N₂ p.1 (zeroVertex (n p.1))) p.2).drop (n p.1))
      (encProd enc encBits) encBits := by fun_prop
  have hlift {N : α × List Bool → List Bool}
      (hN : ComputableInPolyTime N (encProd enc encBits) encBits) :
      ComputableInPolyTime (fun q : (α × List Bool) × List Bool => N (q.1.1, q.2))
        (encProd (encProd enc encBits) encBits) encBits :=
    hN.comp ((hfst.comp (fst _ _)).prod (snd _ _))
  have hdart := (computableInPolyTime_leafDartInv (enc := encProd enc encBits)
    (hlift hN₁) (hlift hN₂) htake hdrop).of_enc_eq fun _ => rfl
  have hmap_pt : ComputableInPolyTime (leafToLonelyMap n N₁ N₂) (encProd enc encBits) encBits := by
    unfold leafToLonelyMap
    exact hcond.ite hsnd
      (computableInPolyTime_swapBits hp₀ hp₁ (bitsAppend hdart.fst' hdart.snd'))
  have hrec_pt : ComputableInPolyTime (leafFromLonelyWitness n N₁ N₂)
      (encProd enc encBits) encBits := by
    unfold leafFromLonelyWitness
    exact hcond.ite hz htake
  exact ⟨leafToLonelyWidth n, leafToLonelyMap n N₁ N₂, hwidth_pt, hmap_pt, hpos, hlen,
    .of_isTotalSearch (isTotalSearch_lonelyRel hpos hlen) id' hrec_pt
      fun a _ hw => leafRel_of_lonelyRel (hN₁_len a) (hN₂_len a) hw⟩

/-- **`PPA` characterization by involutions**: an `FNP` relation belongs to `PPA` if and only if
it search-reduces to a uniform polynomial-time positive-dimensional involution family. -/
theorem mem_PPA_iff_lonely {enc : α ↪ List Bool} {R : α → List Bool → Prop} :
    R ∈ PPA enc ↔ R ∈ FNP enc ∧
      ∃ (n : α → ℕ) (I : α × List Bool → List Bool),
        ComputableInPolyTime n enc encUnary ∧
        ComputableInPolyTime I (encProd enc encBits) encBits ∧
        (∀ a, 1 ≤ n a) ∧ PreservesWidth n I ∧
        SearchReducible enc enc R (lonelyRel n I) := by
  constructor
  · rintro ⟨hR, n, N₁, N₂, hn, hN₁, hN₂, hN₁_len, hN₂_len, hred⟩
    obtain ⟨m, I, hm, hI, hpos, hI_len, hleaf⟩ :=
      leafRel_searchReducible_lonelyRel hn hN₁ hN₂ hN₁_len hN₂_len
    exact ⟨hR, m, I, hm, hI, hpos, hI_len, hred.trans hleaf⟩
  · rintro ⟨hR, n, I, hn, hI, hpos, hI_len, hred⟩
    exact hred.mem_PPA hR (lonelyRel_mem_PPA hn hI hpos hI_len)

/-! #### Canonical circuit-presented `Lonely` problem and `PPA`-completeness -/

/-- Encoding of `Lonely` instances `(k, cI)`: dimension offset `k` in unary (representing bit-width
`k + 1 ≥ 1`) and involution circuit code `cI`. -/
abbrev encLonely : (ℕ × CircuitCode) ↪ List Bool := encProd encUnary encCode

/-- **Circuit `Lonely` (`PPA`)**: given `(k, cI)`, find a `(k + 1)`-bit witness for the involution
circuit `evalCircuitCode (k + 1) cI`. -/
@[expose] def Lonely : (ℕ × CircuitCode) → List Bool → Prop :=
  lonelyRel (fun a => a.1 + 1) fun
    | ((k, cI), u) => evalCircuitCode (k + 1) cI u

theorem isTotalSearch_Lonely : IsTotalSearch Lonely :=
  isTotalSearch_lonelyRel (fun _ => Nat.succ_pos _) fun _ _ _ => length_evalCircuitCode _ _ _

/-- Circuit `Lonely` is in `PPA`. -/
theorem Lonely_mem_PPA : Lonely ∈ PPA encLonely := by
  have heval : ComputableInPolyTime
      (fun p : (ℕ × CircuitCode) × List Bool =>
        match p with | ((k, cI), u) => evalCircuitCode (k + 1) cI u)
      (encProd encLonely encBits) encBits := by
    have hfst := fst encLonely encBits
    refine (computableInPolyTime_evalCircuitCode (unary_add' hfst.fst' (const 1)) hfst.snd'
      (snd encLonely encBits)).of_enc_eq ?_
    rintro ⟨⟨k, cI⟩, u⟩
    rfl
  exact lonelyRel_mem_PPA (by fun_prop) heval (fun _ => Nat.succ_pos _)
    fun _ _ _ => length_evalCircuitCode _ _ _

/-- Every uniform polynomial-time positive-dimensional involution family compiles to circuit
`Lonely`. -/
theorem lonelyRel_searchReducible_Lonely {enc : α ↪ List Bool} {n : α → ℕ}
    {I : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hI : ComputableInPolyTime I (encProd enc encBits) encBits)
    (hpos : ∀ a, 1 ≤ n a) (hI_len : PreservesWidth n I) :
    SearchReducible enc encLonely (lonelyRel n I) Lonely := by
  obtain ⟨code, hcode, hsem⟩ := exists_uniformCircuitCodes hn hn hI hI_len
  have hk : ComputableInPolyTime (fun a => n a - 1) enc encUnary :=
    unary_sub.comp (hn.prod (const 1))
  refine .of_isTotalSearch isTotalSearch_Lonely (hk.prod hcode) (snd enc encBits) fun a u hw => ?_
  have hna : n a - 1 + 1 = n a := Nat.sub_add_cancel (hpos a)
  change u.length = n a - 1 + 1 ∧
    (isLonelyPartner (fun | ((k, cI), v) => evalCircuitCode (k + 1) cI v)
      (n a - 1, code a) u == decide (u = zeroVertex (n a - 1 + 1))) = true at hw
  obtain ⟨hulen, hpar⟩ := hw
  rw [hna] at hulen hpar
  have heval (v : List Bool) (hv : v.length = n a) :
      evalCircuitCode (n a - 1 + 1) (code a) v = I (a, v) := by
    rw [hna, evalCircuitCode, hsem a v hv, padBits_of_length_eq (hI_len a v hv)]
  have hpartner :
      isLonelyPartner (fun | ((k, cI), v) => evalCircuitCode (k + 1) cI v) (n a - 1, code a) u =
        isLonelyPartner I a u := by
    unfold isLonelyPartner
    simp only [heval u hulen, heval (I (a, u)) (hI_len a u hulen)]
  exact ⟨hulen, by rwa [hpartner] at hpar⟩

/-- **Circuit `Lonely` is `PPA`-complete** under polynomial-time search reductions. -/
theorem Lonely_searchComplete : SearchComplete @PPA encLonely Lonely := by
  refine ⟨Lonely_mem_PPA, fun _ enc R hR => ?_⟩
  obtain ⟨-, n, I, hn, hI, hpos, hI_len, hred⟩ := mem_PPA_iff_lonely.mp hR
  exact hred.trans (lonelyRel_searchReducible_Lonely hn hI hpos hI_len)

end Lonely


end Cslib.Complexity
