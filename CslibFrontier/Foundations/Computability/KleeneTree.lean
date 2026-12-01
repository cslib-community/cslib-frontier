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

@[expose] public section

namespace Nat.Partrec.Code

/-- The Kleene tree: the finite Boolean strings `σ` such that, for every `e < |σ|` for which
`φ_e(e)` converges within `|σ|` steps to the value `v`, the entry `σ[e]` disagrees with `v`; that
is, `σ[e] = true` if `v = 0` and `σ[e] = false` if `v = 1`. Other values of `v` impose no
condition. This is the classical Kleene tree, the source locator is not verified. -/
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

/-- Membership in the Kleene tree is computable. -/
theorem computablePred_mem_kleeneTree : _root_.ComputablePred (· ∈ kleeneTree) := by
  let chk : List Bool → ℕ → Bool := fun σ e =>
    match evaln σ.length (Denumerable.ofNat Code e) e with
    | .none => true
    | .some v => (!(v == 0) || σ[e]? == some true) && (!(v == 1) || σ[e]? == some false)
  have hchk : _root_.Primrec₂ chk := by
    have hev : _root_.Primrec₂ fun (σ : List Bool) (e : ℕ) =>
        evaln σ.length (Denumerable.ofNat Code e) e :=
      primrec_evaln.comp <|
        ((_root_.Primrec.list_length.comp _root_.Primrec.fst).pair
          (_root_.Primrec.ofNat Code |>.comp _root_.Primrec.snd)).pair _root_.Primrec.snd
    have hget : _root_.Primrec₂ fun (σ : List Bool) (e : ℕ) => σ[e]? :=
      _root_.Primrec.list_getElem?
    have hbody : _root_.Primrec₂ fun (p : List Bool × ℕ) (v : ℕ) =>
        (!(v == 0) || p.1[p.2]? == some true) && (!(v == 1) || p.1[p.2]? == some false) := by
      have hg : _root_.Primrec fun q : (List Bool × ℕ) × ℕ => q.1.1[q.1.2]? :=
        hget.comp (_root_.Primrec.fst.comp _root_.Primrec.fst)
          (_root_.Primrec.snd.comp _root_.Primrec.fst)
      refine _root_.Primrec.and.comp ?_ ?_
      · exact _root_.Primrec.or.comp
          (_root_.Primrec.not.comp (_root_.Primrec.beq.comp _root_.Primrec.snd
            (_root_.Primrec.const 0)))
          ((_root_.Primrec.beq.comp hg (_root_.Primrec.const (some true))).of_eq
            fun q => by rcases q.1.1[q.1.2]? with _ | _ | _ <;> rfl)
      · exact _root_.Primrec.or.comp
          (_root_.Primrec.not.comp (_root_.Primrec.beq.comp _root_.Primrec.snd
            (_root_.Primrec.const 1)))
          ((_root_.Primrec.beq.comp hg (_root_.Primrec.const (some false))).of_eq
            fun q => by rcases q.1.1[q.1.2]? with _ | _ | _ <;> rfl)
    refine (_root_.Primrec.option_casesOn hev (_root_.Primrec.const true) hbody).of_eq ?_
    rintro ⟨σ, e⟩
    simp only [chk]
    cases evaln σ.length (Denumerable.ofNat Code e) e <;> rfl
  have hall : _root_.Primrec fun σ : List Bool => (List.range σ.length).all (chk σ) :=
    _root_.Primrec.list_all (_root_.Primrec.list_range.comp _root_.Primrec.list_length) hchk
  refine _root_.ComputablePred.computable_iff.2 ⟨_, hall.to_comp, funext fun σ => propext ?_⟩
  simp only [List.all_eq_true, List.mem_range, kleeneTree, Set.mem_ofPred_eq]
  refine forall_congr' fun e => forall_congr' fun he => ?_
  simp only [chk]
  cases h : evaln σ.length (Denumerable.ofNat Code e) e with
  | none => simp
  | some v =>
    simp only [Option.some.injEq, forall_eq']
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      beq_iff_eq, imp_iff_not_or]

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
prefix outside `T`. This is the classical Kleene tree, the source locator is not verified; the
witness is `kleeneTree`. -/
theorem exists_computable_tree_without_computable_path :
    ∃ T : Set (List Bool), _root_.ComputablePred (· ∈ T) ∧
      (∀ σ τ : List Bool, σ <+: τ → τ ∈ T → σ ∈ T) ∧ (∀ k, ∃ σ ∈ T, σ.length = k) ∧
      ∀ x : ℕ → Bool, Computable x → ∃ k, (List.ofFn fun i : Fin k => x i) ∉ T :=
  ⟨kleeneTree, computablePred_mem_kleeneTree, fun _ _ => kleeneTree_mono,
    exists_mem_kleeneTree_length_eq, exists_ofFn_notMem_kleeneTree⟩

end Nat.Partrec.Code
