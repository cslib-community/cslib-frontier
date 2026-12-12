/-
Copyright (c) 2026 viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: viniciusdepadua
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.RE
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.Primrec.List

/-!
# Kleene's tree

There is a computable infinite binary tree with no computable infinite path. Equivalently, there is
a nonempty `Π⁰₁` class in Cantor space with no computable member. This is the failure of the
recursive version of König's lemma, [Odifreddi1989] Proposition V.5.25 (p. 506), which Odifreddi
attributes to Kleene [Kleene1952]; `Π⁰₁` classes are defined there as the sets of infinite
branches of infinite recursive binary trees (Definition V.5.24).

*Source mapping.* Odifreddi builds, for disjoint r.e. sets `A` and `B`, the tree `T_{A,B}` of
strings `x` that are correct up to stage `ln(x)`: for every `i` below the length, `i ∈ A_s` forces
`(x)_i = 1` and `i ∈ B_s` forces `(x)_i = 0`. `Nat.Partrec.Code.kleeneTree` is `T_{A,B}` for
`A = {e | φ_e(e) = 0}` and `B = {e | φ_e(e) = 1}`, with stage-`s` approximations given by
convergence within `s` steps. Odifreddi concludes from the recursive inseparability of `A` and `B`;
the proof here diagonalizes directly, which is the same argument unfolded.

Write `φ_e` for the partial function computed by the code `Denumerable.ofNat Code e`. The tree
`Nat.Partrec.Code.kleeneTree` consists of the finite Boolean strings `σ` that disagree, at every
position `e < |σ|`, with the value `φ_e(e)` whenever that value is `0` or `1` and the computation
has converged within `|σ|` steps (`Nat.Partrec.Code.evaln`). Booleans are read as numbers by
`false = 0` and `true = 1`. A computable path `x : ℕ → Bool` would be `φ_e` for some `e`, and then
`φ_e(e)` converges to the value of `x e`, so a long enough prefix of `x` agrees with `φ_e(e)` at
position `e` and leaves the tree.

Relation to compactness, in prose only: `{x : ℕ → ℕ | ∀ n, x n ≤ 1}` is Cantor space, which is
compact, so the tree, being infinite and finitely branching, has an infinite path by König's
lemma. By the main theorem that path is not computable, so König's lemma and the compactness of
Cantor space do not hold effectively for computable trees.

## Main definitions

* `Nat.Partrec.Code.kleeneTree`: the tree, as a set of finite Boolean strings.

## Main results

* `Nat.Partrec.Code.computablePred_mem_kleeneTree`: membership in the tree is computable.
* `Nat.Partrec.Code.kleeneTree_mono`: the tree is closed under prefixes.
* `Nat.Partrec.Code.exists_mem_kleeneTree_length_eq`: the tree has a node of every length.
* `Nat.Partrec.Code.exists_ofFn_notMem_kleeneTree`: no computable path stays in the tree.
* `Nat.Partrec.Code.exists_computable_tree_without_computable_path`: the packaged statement.

## Implementation notes

Only the unrelativized `Nat.Partrec.Code` of Mathlib is used. Membership is stated with the
stage-bounded evaluator `evaln`, whose graph is primitive recursive
(`Nat.Partrec.Code.primrec_evaln`), so that no oracle is needed to decide it.
-/

public section

namespace Nat.Partrec.Code

/-- The Kleene tree: the finite Boolean strings `σ` such that, for every `e < |σ|` for which
`φ_e(e)` converges within `|σ|` steps to the value `v`, the entry `σ[e]` disagrees with `v`; that
is, `σ[e] = true` if `v = 0` and `σ[e] = false` if `v = 1`. Other values of `v` impose no
condition. -/
def kleeneTree : Set (List Bool) :=
  {σ | ∀ e < σ.length, ∀ v, evaln σ.length (Denumerable.ofNat Code e) e = some v →
    (v = 0 → σ[e]? = some true) ∧ (v = 1 → σ[e]? = some false)}

/-- The tree is closed under prefixes: a prefix of a node is a node. -/
theorem kleeneTree_mono {σ τ : List Bool} (h : σ <+: τ) (hτ : τ ∈ kleeneTree) :
    σ ∈ kleeneTree := by
  obtain ⟨u, rfl⟩ := h
  intro e he v hv
  have hlt : e < (σ ++ u).length := by simp only [List.length_append]; omega
  have hv' := hτ e hlt v (evaln_mono (by simp only [List.length_append]; omega) hv)
  simpa only [List.getElem?_append_left he] using hv'

/-- The tree has a node of every length: the string recording, for each `e < k`, whether
`φ_e(e)` converges to `0` within `k` steps. -/
theorem exists_mem_kleeneTree_length_eq (k : ℕ) : ∃ σ ∈ kleeneTree, σ.length = k := by
  refine ⟨List.ofFn fun i : Fin k => decide (evaln k (Denumerable.ofNat Code i) i = some 0), ?_,
    by simp⟩
  intro e he v hv
  simp only [List.length_ofFn] at he hv
  simp only [List.getElem?_ofFn, hv, he]
  rcases v with - | - | v
  · simp
  · simp
  · simp

/-- Membership in the Kleene tree, with the value `v` of `φ_e(e)` substituted. -/
private theorem mem_kleeneTree_iff {σ : List Bool} : σ ∈ kleeneTree ↔ ∀ e < σ.length,
    (evaln σ.length (Denumerable.ofNat Code e) e = some 0 → σ[e]? = some true) ∧
      (evaln σ.length (Denumerable.ofNat Code e) e = some 1 → σ[e]? = some false) := by
  refine forall₂_congr fun e _ => ⟨fun h => ⟨fun h0 => (h 0 h0).1 rfl, fun h1 => (h 1 h1).2 rfl⟩,
    fun h v hv => ⟨fun h0 => h.1 (h0 ▸ hv), fun h1 => h.2 (h1 ▸ hv)⟩⟩

/-- Membership in the Kleene tree is computable. -/
theorem computablePred_mem_kleeneTree : _root_.ComputablePred (· ∈ kleeneTree) := by
  have hev : _root_.Primrec fun x : List Bool × ℕ =>
      evaln x.1.length (Denumerable.ofNat Code x.2) x.2 :=
    primrec_evaln.comp <| ((_root_.Primrec.list_length.comp _root_.Primrec.fst).pair
      (_root_.Primrec.ofNat Code |>.comp _root_.Primrec.snd)).pair _root_.Primrec.snd
  have heq {β : Type} [Primcodable β] [DecidableEq β] {f : List Bool × ℕ → β}
      (hf : _root_.Primrec f) (b : β) : _root_.ComputablePred fun x => f x = b :=
    (_root_.Primrec.eq.comp hf (_root_.Primrec.const b)).computablePred
  have hget := _root_.Primrec.list_getElem? (α := Bool)
  refine (ComputablePred.forall_lt ?_ Computable.list_length).of_eq fun σ => mem_kleeneTree_iff.symm
  exact Cslib.ForMathlib.ComputablePred.and
    ((heq hev (some 0)).imp (heq hget (some true)))
    ((heq hev (some 1)).imp (heq hget (some false)))

/-- **No computable path stays in the Kleene tree.** Every computable `x : ℕ → Bool` has a prefix
outside `kleeneTree`. If `x` is computable, then `x = φ_e` (as numbers) for some `e`, so `φ_e(e)`
converges to the number `x e`; a prefix of `x` longer than `e` and than the stage at which this
converges contradicts the tree condition at position `e`. -/
theorem exists_ofFn_notMem_kleeneTree (x : ℕ → Bool) (hx : Computable x) :
    ∃ k, (List.ofFn fun i : Fin k => x i) ∉ kleeneTree := by
  have hg : Computable fun n => (x n).toNat :=
    (Computable.cond hx (Computable.const 1) (Computable.const 0)).of_eq fun n => by
      cases x n <;> rfl
  obtain ⟨c, hc⟩ := exists_code.1 hg.partrec
  have hmem : (x (Encodable.encode c)).toNat ∈ eval c (Encodable.encode c) := by
    rw [hc]; simp
  obtain ⟨s, hs⟩ := evaln_complete.1 hmem
  refine ⟨max (Encodable.encode c + 1) s, fun h => ?_⟩
  have hk : Encodable.encode c < max (Encodable.encode c + 1) s :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have := h (Encodable.encode c) (by simpa only [List.length_ofFn] using hk)
    (x (Encodable.encode c)).toNat
    (by
      simp only [List.length_ofFn, Denumerable.ofNat_encode]
      exact evaln_mono (le_max_right _ _) hs)
  simp only [List.getElem?_ofFn, hk] at this
  cases hb : x (Encodable.encode c) <;> simp [hb] at this

/-- **Kleene's tree.** There is a computable, prefix-closed, infinite binary tree `T` (it has a
node of every length) with no computable infinite path: every computable `x : ℕ → Bool` has a
prefix outside `T`. This is [Odifreddi1989] Proposition V.5.25; the witness is `kleeneTree`. -/
theorem exists_computable_tree_without_computable_path :
    ∃ T : Set (List Bool), _root_.ComputablePred (· ∈ T) ∧
      (∀ σ τ : List Bool, σ <+: τ → τ ∈ T → σ ∈ T) ∧ (∀ k, ∃ σ ∈ T, σ.length = k) ∧
      ∀ x : ℕ → Bool, Computable x → ∃ k, (List.ofFn fun i : Fin k => x i) ∉ T :=
  ⟨kleeneTree, computablePred_mem_kleeneTree, fun _ _ => kleeneTree_mono,
    exists_mem_kleeneTree_length_eq, exists_ofFn_notMem_kleeneTree⟩

end Nat.Partrec.Code
